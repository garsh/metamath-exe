#pragma once

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <functional>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

namespace mm {

// Fast non-cryptographic mixing hashers for open-addressed flat hash tables.
namespace flat_hash_detail {

inline uint64_t splitmix64(uint64_t x) noexcept {
  x += 0x9e3779b97f4a7c15ULL;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}

// Fast 64-bit hash for short/medium ASCII Metamath labels & tokens.
inline uint64_t hashBytes(const char* data, std::size_t len) noexcept {
  // wyhash-inspired folded multiply mix (zero UB, handles all lengths).
  constexpr uint64_t kSeed = 0xa0761d6478bd642fULL;
  constexpr uint64_t kSecret = 0xe7037ed1a0b428dbULL;
  auto mix = [](uint64_t a, uint64_t b) noexcept -> uint64_t {
    __uint128_t r = static_cast<__uint128_t>(a) * static_cast<__uint128_t>(b);
    return static_cast<uint64_t>(r) ^ static_cast<uint64_t>(r >> 64);
  };
  auto read8 = [](const char* p) noexcept -> uint64_t {
    uint64_t v;
    std::memcpy(&v, p, 8);
    return v;
  };
  auto read4 = [](const char* p) noexcept -> uint64_t {
    uint32_t v;
    std::memcpy(&v, p, 4);
    return v;
  };

  uint64_t a = 0, b = 0;
  if (len <= 16) {
    if (len >= 4) {
      a = (read4(data) << 32) | read4(data + ((len >> 3) << 2));
      b = (read4(data + len - 4) << 32) | read4(data + len - 4 - ((len >> 3) << 2));
    } else if (len > 0) {
      a = (static_cast<uint64_t>(static_cast<unsigned char>(data[0])) << 16) |
          (static_cast<uint64_t>(static_cast<unsigned char>(data[len >> 1])) << 8) |
          static_cast<uint64_t>(static_cast<unsigned char>(data[len - 1]));
      b = 0;
    }
  } else {
    uint64_t h = kSeed ^ len;
    std::size_t i = 0;
    while (i + 16 <= len) {
      h = mix(read8(data + i) ^ kSecret, read8(data + i + 8) ^ h);
      i += 16;
    }
    a = read8(data + len - 16);
    b = read8(data + len - 8);
    return mix(a ^ kSecret, b ^ h) ^ len;
  }
  return mix(kSecret ^ len, mix(a ^ kSeed, b ^ kSecret));
}

template <typename K>
struct DefaultHash {
  uint64_t operator()(const K& k) const noexcept {
    if constexpr (std::is_integral_v<K>) {
      return splitmix64(static_cast<uint64_t>(k));
    } else {
      return splitmix64(static_cast<uint64_t>(std::hash<K>{}(k)));
    }
  }
};

struct FlatStringHash {
  using is_transparent = void;
  uint64_t operator()(std::string_view sv) const noexcept {
    return hashBytes(sv.data(), sv.size());
  }
  uint64_t operator()(const std::string& s) const noexcept {
    return hashBytes(s.data(), s.size());
  }
  uint64_t operator()(const char* s) const noexcept {
    return hashBytes(s, std::strlen(s));
  }
};

struct FlatStringEq {
  using is_transparent = void;
  bool operator()(std::string_view a, std::string_view b) const noexcept {
    return a == b;
  }
};

// Control byte values:
//   0x80 = empty
//   0xFE = deleted (only if erase() is ever called)
//   0x00..0x7F = occupied, storing top 7 bits of hash (H2 fingerprint)
constexpr uint8_t kEmpty = 0x80;
constexpr uint8_t kDeleted = 0xFE;

inline uint8_t h2(uint64_t hash) noexcept {
  return static_cast<uint8_t>((hash >> 57) & 0x7Fu);
}

inline std::size_t nextPow2(std::size_t n) noexcept {
  std::size_t cap = 8;
  while (cap < n) cap <<= 1;
  return cap;
}

}  // namespace flat_hash_detail

// Compact open-addressed hash map with 1-byte H2 fingerprints, contiguous
// slot storage, and zero per-entry heap allocations.
// Supports transparent lookup when Hash/Eq define is_transparent.
// Note: like SwissTable, insertion may rehash and invalidate references/iterators.
template <typename K, typename V,
          typename Hash = std::conditional_t<std::is_same_v<K, std::string>,
                                             flat_hash_detail::FlatStringHash,
                                             flat_hash_detail::DefaultHash<K>>,
          typename Eq = std::conditional_t<std::is_same_v<K, std::string>,
                                           flat_hash_detail::FlatStringEq,
                                           std::equal_to<K>>>
class FlatHashMap {
 public:
  using key_type = K;
  using mapped_type = V;
  using value_type = std::pair<K, V>;

  struct Slot {
    value_type kv;
  };

  class iterator {
   public:
    using difference_type = std::ptrdiff_t;
    using value_type = std::pair<K, V>;
    using pointer = value_type*;
    using reference = value_type&;
    using iterator_category = std::forward_iterator_tag;

    iterator() = default;
    iterator(FlatHashMap* m, std::size_t idx) noexcept : map_(m), idx_(idx) { skipEmpty(); }

    reference operator*() const noexcept { return map_->slots_[idx_].kv; }
    pointer operator->() const noexcept { return &map_->slots_[idx_].kv; }
    iterator& operator++() noexcept {
      ++idx_;
      skipEmpty();
      return *this;
    }
    iterator operator++(int) noexcept {
      iterator tmp = *this;
      ++(*this);
      return tmp;
    }
    bool operator==(const iterator& o) const noexcept { return map_ == o.map_ && idx_ == o.idx_; }
    bool operator!=(const iterator& o) const noexcept { return !(*this == o); }

   private:
    void skipEmpty() noexcept {
      if (!map_) return;
      const std::size_t cap = map_->ctrl_.size();
      while (idx_ < cap && map_->ctrl_[idx_] >= 0x80u) ++idx_;
    }
    FlatHashMap* map_ = nullptr;
    std::size_t idx_ = 0;
  };

  class const_iterator {
   public:
    using difference_type = std::ptrdiff_t;
    using value_type = const std::pair<K, V>;
    using pointer = const value_type*;
    using reference = const value_type&;
    using iterator_category = std::forward_iterator_tag;

    const_iterator() = default;
    const_iterator(const FlatHashMap* m, std::size_t idx) noexcept : map_(m), idx_(idx) {
      skipEmpty();
    }
    const_iterator(iterator it) noexcept : map_(it.map_), idx_(it.idx_) {}

    reference operator*() const noexcept { return map_->slots_[idx_].kv; }
    pointer operator->() const noexcept { return &map_->slots_[idx_].kv; }
    const_iterator& operator++() noexcept {
      ++idx_;
      skipEmpty();
      return *this;
    }
    const_iterator operator++(int) noexcept {
      const_iterator tmp = *this;
      ++(*this);
      return tmp;
    }
    bool operator==(const const_iterator& o) const noexcept {
      return map_ == o.map_ && idx_ == o.idx_;
    }
    bool operator!=(const const_iterator& o) const noexcept { return !(*this == o); }

   private:
    void skipEmpty() noexcept {
      if (!map_) return;
      const std::size_t cap = map_->ctrl_.size();
      while (idx_ < cap && map_->ctrl_[idx_] >= 0x80u) ++idx_;
    }
    const FlatHashMap* map_ = nullptr;
    std::size_t idx_ = 0;
  };

  FlatHashMap() = default;
  FlatHashMap(const FlatHashMap& other)
      : ctrl_(other.ctrl_), slots_(other.slots_), size_(other.size_), growthLeft_(other.growthLeft_) {}
  FlatHashMap& operator=(const FlatHashMap& other) {
    if (this != &other) {
      ctrl_ = other.ctrl_;
      slots_ = other.slots_;
      size_ = other.size_;
      growthLeft_ = other.growthLeft_;
    }
    return *this;
  }
  FlatHashMap(FlatHashMap&&) noexcept = default;
  FlatHashMap& operator=(FlatHashMap&&) noexcept = default;
  ~FlatHashMap() = default;

  bool empty() const noexcept { return size_ == 0; }
  std::size_t size() const noexcept { return size_; }
  std::size_t bucket_count() const noexcept { return ctrl_.size(); }

  iterator begin() noexcept { return iterator(this, 0); }
  iterator end() noexcept { return iterator(this, ctrl_.size()); }
  const_iterator begin() const noexcept { return const_iterator(this, 0); }
  const_iterator end() const noexcept { return const_iterator(this, ctrl_.size()); }
  const_iterator cbegin() const noexcept { return begin(); }
  const_iterator cend() const noexcept { return end(); }

  void clear() noexcept {
    if (!ctrl_.empty()) {
      if (size_ > 0) {
        if constexpr (!std::is_trivially_destructible_v<K> || !std::is_trivially_destructible_v<V>) {
          // Release owned strings/vectors stored in occupied slots without freeing slots_ capacity.
          for (std::size_t i = 0; i < ctrl_.size(); ++i) {
            if (ctrl_[i] < 0x80u) {
              slots_[i].kv.first = K{};
              slots_[i].kv.second = V{};
            }
          }
        }
        std::memset(ctrl_.data(), flat_hash_detail::kEmpty, ctrl_.size());
        size_ = 0;
        growthLeft_ = maxLoad(ctrl_.size());
      }
    }
  }

  // Fast clear for reused maps with non-empty capacity: resets only occupied slots.
  void clearFast() noexcept {
    if (size_ == 0) return;
    if (!ctrl_.empty()) {
      if constexpr (!std::is_trivially_destructible_v<K> || !std::is_trivially_destructible_v<V>) {
        for (std::size_t i = 0; i < ctrl_.size(); ++i) {
          if (ctrl_[i] < 0x80u) {
            slots_[i].kv.first = K{};
            slots_[i].kv.second = V{};
          }
        }
      }
      std::memset(ctrl_.data(), flat_hash_detail::kEmpty, ctrl_.size());
      size_ = 0;
      growthLeft_ = maxLoad(ctrl_.size());
    }
  }

  void reserve(std::size_t count) {
    if (count == 0) return;
    const std::size_t minCap = (count * 10 + 6) / 7;  // load factor <= 0.70
    if (minCap <= ctrl_.size()) return;
    rehash(flat_hash_detail::nextPow2(minCap));
  }

  template <typename KeyLike>
  iterator find(const KeyLike& key) noexcept {
    const std::size_t cap = ctrl_.size();
    if (cap == 0) return end();
    const uint64_t h = Hash{}(key);
    const uint8_t fp = flat_hash_detail::h2(h);
    const std::size_t mask = cap - 1;
    std::size_t idx = static_cast<std::size_t>(h) & mask;
    std::size_t step = 0;
    while (true) {
      const uint8_t c = ctrl_[idx];
      if (c == fp && Eq{}(slots_[idx].kv.first, key)) {
        return iterator(this, idx);
      }
      if (c == flat_hash_detail::kEmpty) return end();
      ++step;
      idx = (idx + step) & mask;
    }
  }

  template <typename KeyLike>
  const_iterator find(const KeyLike& key) const noexcept {
    const std::size_t cap = ctrl_.size();
    if (cap == 0) return end();
    const uint64_t h = Hash{}(key);
    const uint8_t fp = flat_hash_detail::h2(h);
    const std::size_t mask = cap - 1;
    std::size_t idx = static_cast<std::size_t>(h) & mask;
    std::size_t step = 0;
    while (true) {
      const uint8_t c = ctrl_[idx];
      if (c == fp && Eq{}(slots_[idx].kv.first, key)) {
        return const_iterator(this, idx);
      }
      if (c == flat_hash_detail::kEmpty) return end();
      ++step;
      idx = (idx + step) & mask;
    }
  }

  template <typename KeyLike>
  bool contains(const KeyLike& key) const noexcept {
    return find(key) != end();
  }

  template <typename KeyLike>
  std::size_t count(const KeyLike& key) const noexcept {
    return find(key) != end() ? 1u : 0u;
  }

  template <typename KeyArg, typename... ValArgs>
  std::pair<iterator, bool> try_emplace(KeyArg&& key, ValArgs&&... args) {
    ensureCapacity();
    const uint64_t h = Hash{}(key);
    const uint8_t fp = flat_hash_detail::h2(h);
    const std::size_t mask = ctrl_.size() - 1;
    std::size_t idx = static_cast<std::size_t>(h) & mask;
    std::size_t firstTomb = ctrl_.size();
    std::size_t step = 0;
    while (true) {
      const uint8_t c = ctrl_[idx];
      if (c == fp && Eq{}(slots_[idx].kv.first, key)) {
        return {iterator(this, idx), false};
      }
      if (c == flat_hash_detail::kEmpty) {
        const std::size_t dst = (firstTomb != ctrl_.size()) ? firstTomb : idx;
        if (firstTomb == ctrl_.size()) --growthLeft_;
        ctrl_[dst] = fp;
        slots_[dst].kv.first = std::forward<KeyArg>(key);
        if constexpr (sizeof...(ValArgs) == 0) {
          slots_[dst].kv.second = V{};
        } else {
          slots_[dst].kv.second = V(std::forward<ValArgs>(args)...);
        }
        ++size_;
        return {iterator(this, dst), true};
      }
      if (c == flat_hash_detail::kDeleted && firstTomb == ctrl_.size()) {
        firstTomb = idx;
      }
      ++step;
      idx = (idx + step) & mask;
    }
  }

  template <typename KeyArg, typename ValArg>
  std::pair<iterator, bool> emplace(KeyArg&& key, ValArg&& val) {
    return try_emplace(std::forward<KeyArg>(key), std::forward<ValArg>(val));
  }

  template <typename KeyArg>
  V& operator[](KeyArg&& key) {
    auto [it, inserted] = try_emplace(std::forward<KeyArg>(key));
    return it->second;
  }

  template <typename KeyArg, typename ValArg>
  std::pair<iterator, bool> insert_or_assign(KeyArg&& key, ValArg&& val) {
    auto [it, inserted] = try_emplace(std::forward<KeyArg>(key), std::forward<ValArg>(val));
    if (!inserted) it->second = std::forward<ValArg>(val);
    return {it, inserted};
  }

  template <typename KeyLike>
  bool erase(const KeyLike& key) noexcept {
    auto it = find(key);
    if (it == end()) return false;
    const std::size_t idx = it.idx_;
    ctrl_[idx] = flat_hash_detail::kDeleted;
    if constexpr (!std::is_trivially_destructible_v<K> || !std::is_trivially_destructible_v<V>) {
      slots_[idx].kv.first = K{};
      slots_[idx].kv.second = V{};
    }
    --size_;
    return true;
  }

 private:
  static std::size_t maxLoad(std::size_t cap) noexcept {
    return (cap * 7) / 10;
  }

  void ensureCapacity() {
    if (ctrl_.empty()) {
      rehash(16);
    } else if (growthLeft_ == 0) {
      rehash(size_ * 2 >= maxLoad(ctrl_.size()) ? ctrl_.size() * 2 : ctrl_.size());
    }
  }

  void rehash(std::size_t newCap) {
    newCap = flat_hash_detail::nextPow2(newCap);
    std::vector<uint8_t> newCtrl(newCap, flat_hash_detail::kEmpty);
    std::vector<Slot> newSlots(newCap);
    const std::size_t mask = newCap - 1;

    for (std::size_t i = 0; i < ctrl_.size(); ++i) {
      if (ctrl_[i] >= 0x80u) continue;
      const uint64_t h = Hash{}(slots_[i].kv.first);
      const uint8_t fp = flat_hash_detail::h2(h);
      std::size_t idx = static_cast<std::size_t>(h) & mask;
      std::size_t step = 0;
      while (newCtrl[idx] != flat_hash_detail::kEmpty) {
        ++step;
        idx = (idx + step) & mask;
      }
      newCtrl[idx] = fp;
      newSlots[idx].kv = std::move(slots_[i].kv);
    }

    ctrl_.swap(newCtrl);
    slots_.swap(newSlots);
    growthLeft_ = maxLoad(newCap) - size_;
  }

  std::vector<uint8_t> ctrl_;
  std::vector<Slot> slots_;
  std::size_t size_ = 0;
  std::size_t growthLeft_ = 0;
};

}  // namespace mm
