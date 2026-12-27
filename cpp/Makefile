# Makefile for modernized C++20 Metamath (cpp/)

CXX      ?= g++
CXXFLAGS_BASE := -std=c++20 -Wall -Wextra -pthread
CXXFLAGS_REL  := $(CXXFLAGS_BASE) -O3 -flto -DNDEBUG -funroll-loops -finline-functions -fomit-frame-pointer
CXXFLAGS_TEST := $(CXXFLAGS_BASE) -O2 -DTEST_ENABLE
CXXFLAGS_SAN  := $(CXXFLAGS_BASE) -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer

LDFLAGS_SAN   := -fsanitize=address,undefined

BUILD_REL  := build
BUILD_TEST := build-test
BUILD_SAN  := build-san

TARGET_REL  := metamath-cpp
TARGET_TEST := metamath-cpp-test
TARGET_SAN  := metamath-cpp-san

# Library sources (all .cpp in src/ except main.cpp)
LIB_SRCS := $(filter-out src/main.cpp,$(wildcard src/*.cpp))
MAIN_SRC := src/main.cpp
TEST_SRC := tests/unit_tests.cpp

REL_OBJS  := $(patsubst src/%.cpp,$(BUILD_REL)/%.o,$(LIB_SRCS) $(MAIN_SRC))
TEST_OBJS := $(patsubst src/%.cpp,$(BUILD_TEST)/%.o,$(LIB_SRCS)) $(BUILD_TEST)/unit_tests.o
SAN_OBJS  := $(patsubst src/%.cpp,$(BUILD_SAN)/%.o,$(LIB_SRCS) $(MAIN_SRC))

DEPFLAGS = -MMD -MP

.PHONY: all test san clean compdb

all: $(TARGET_REL)

test: $(TARGET_TEST)

san: $(TARGET_SAN)

$(TARGET_REL): $(REL_OBJS)
	$(CXX) $(CXXFLAGS_REL) -o $@ $^

$(TARGET_TEST): $(TEST_OBJS)
	$(CXX) $(CXXFLAGS_TEST) -o $@ $^

$(TARGET_SAN): $(SAN_OBJS)
	$(CXX) $(CXXFLAGS_SAN) $(LDFLAGS_SAN) -o $@ $^

$(BUILD_REL)/%.o: src/%.cpp
	@mkdir -p $(BUILD_REL)
	$(CXX) $(CXXFLAGS_REL) $(DEPFLAGS) -Isrc -c -o $@ $<

$(BUILD_TEST)/%.o: src/%.cpp
	@mkdir -p $(BUILD_TEST)
	$(CXX) $(CXXFLAGS_TEST) $(DEPFLAGS) -Isrc -c -o $@ $<

$(BUILD_TEST)/unit_tests.o: $(TEST_SRC)
	@mkdir -p $(BUILD_TEST)
	$(CXX) $(CXXFLAGS_TEST) $(DEPFLAGS) -Isrc -c -o $@ $<

$(BUILD_SAN)/%.o: src/%.cpp
	@mkdir -p $(BUILD_SAN)
	$(CXX) $(CXXFLAGS_SAN) $(DEPFLAGS) -Isrc -c -o $@ $<

compdb:
	bear -- $(MAKE) -B all test

clean:
	rm -rf $(BUILD_REL) $(BUILD_TEST) $(BUILD_SAN) $(TARGET_REL) $(TARGET_TEST) $(TARGET_SAN)

-include $(REL_OBJS:.o=.d) $(TEST_OBJS:.o=.d) $(SAN_OBJS:.o=.d)
