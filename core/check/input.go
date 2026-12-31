package main

import "regexp"

func must(err error) {
	if err != nil {
		panic(Bad{err.Error()})
	}
}

var symbolName = regexp.MustCompile("^[a-zA-Z_][a-zA-Z_0-9]{0,254}$")
var linkName = regexp.MustCompile(`^[a-zA-Z_][a-zA-Z_0-9]*(\.[a-zA-Z_0-9]+)*$`)

func linkedName(name string) bool {
	return len(name) <= 255 && linkName.MatchString(name)
}
