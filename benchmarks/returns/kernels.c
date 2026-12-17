#include "returns.h"

size_t returns_reduce(size_t x) {
    return x % 256;
}

size_t returns_narrow(size_t x) {
    return returns_reduce(x) % 256;
}

size_t returns_bucket(size_t x) {
    return returns_reduce(x) / 256;
}

size_t returns_pair(size_t x, size_t y) {
    size_t a = returns_narrow(x);
    size_t b = returns_reduce(y);
    return a + b % 256;
}
