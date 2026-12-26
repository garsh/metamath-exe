package main

import (
	"os"

	"metamath-go/internal/mm"
)

func main() {
	os.Exit(mm.Run(os.Args))
}
