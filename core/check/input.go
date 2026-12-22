package main

import "regexp"

func must(err error) {
	if err != nil {
		panic(Bad{err.Error()})
	}
}

var symbolName = regexp.MustCompile("^[a-zA-Z_][a-zA-Z_0-9]{0,254}$")
