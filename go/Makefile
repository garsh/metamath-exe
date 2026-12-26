GO ?= go

.PHONY: all metamath-go test vet clean

all: metamath-go

metamath-go:
	$(GO) build -o metamath-go ./cmd/metamath

test:
	$(GO) test -v ./...

vet:
	$(GO) vet ./...

clean:
	rm -f metamath-go
