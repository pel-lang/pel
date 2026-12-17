#include "conversions.h"

int32_t conversions_extend8(size_t x) {
    return (int8_t)x;
}

int32_t conversions_extend16(size_t x) {
    return (int16_t)x;
}

size_t conversions_bits8(size_t x) {
    return (uint32_t)(int8_t)x;
}

size_t conversions_bits16(size_t x) {
    return (uint32_t)(int16_t)x;
}

size_t conversions_low8(int32_t x) {
    return (uint8_t)x;
}

size_t conversions_low16(int32_t x) {
    return (uint16_t)x;
}

int32_t conversions_plus8(size_t x) {
    return (int8_t)x + 1;
}

int32_t conversions_minus16(size_t x) {
    return (int16_t)x - 7;
}

int32_t conversions_next8(size_t x) {
    return (int8_t)(x + 1);
}

int32_t conversions_prev16(size_t x) {
    return (int16_t)(x - 1);
}

int32_t conversions_checked8(int32_t x) {
    return x;
}

int32_t conversions_checked16(int32_t x) {
    return x;
}

int32_t conversions_bump8(int32_t x) {
    return x + 1;
}

int32_t conversions_bump16(int32_t x) {
    return x + 1;
}
