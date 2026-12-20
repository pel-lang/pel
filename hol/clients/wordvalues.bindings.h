#ifndef PEL_WORDVALUES_H
#define PEL_WORDVALUES_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error Pel values require little endian
#endif
#ifdef __cplusplus
#define PEL_WORDVALUES_LAYOUT static_assert
#else
#define PEL_WORDVALUES_LAYOUT _Static_assert
#endif
PEL_WORDVALUES_LAYOUT(sizeof(size_t) == 8, "Pel word size");
typedef struct {
    uint32_t field_value;
    uint32_t field_status;
} Pel_wordvalues_Value_Reply;
PEL_WORDVALUES_LAYOUT(sizeof(Pel_wordvalues_Value_Reply) == 8, "Pel size");
PEL_WORDVALUES_LAYOUT(offsetof(Pel_wordvalues_Value_Reply, field_value) == 0, "Pel offset");
PEL_WORDVALUES_LAYOUT(offsetof(Pel_wordvalues_Value_Reply, field_status) == 4, "Pel offset");
#ifdef __cplusplus
PEL_WORDVALUES_LAYOUT(alignof(Pel_wordvalues_Value_Reply) == 4, "Pel alignment");
#else
PEL_WORDVALUES_LAYOUT(_Alignof(Pel_wordvalues_Value_Reply) == 4, "Pel alignment");
#endif
typedef struct {
    size_t field_start;
    size_t field_limit;
} Pel_wordvalues_Value_Window;
PEL_WORDVALUES_LAYOUT(sizeof(Pel_wordvalues_Value_Window) == 16, "Pel size");
PEL_WORDVALUES_LAYOUT(offsetof(Pel_wordvalues_Value_Window, field_start) == 0, "Pel offset");
PEL_WORDVALUES_LAYOUT(offsetof(Pel_wordvalues_Value_Window, field_limit) == 8, "Pel offset");
#ifdef __cplusplus
PEL_WORDVALUES_LAYOUT(alignof(Pel_wordvalues_Value_Window) == 8, "Pel alignment");
#else
PEL_WORDVALUES_LAYOUT(_Alignof(Pel_wordvalues_Value_Window) == 8, "Pel alignment");
#endif
#undef PEL_WORDVALUES_LAYOUT
size_t wordvalues_fits(const uint8_t *a0, size_t n0, Pel_wordvalues_Value_Window a1, Pel_wordvalues_Value_Window a2);
Pel_wordvalues_Value_Reply wordvalues_readbe(const uint8_t *a0, size_t n0, Pel_wordvalues_Value_Window a1);
Pel_wordvalues_Value_Reply wordvalues_readle(const uint8_t *a0, size_t n0, Pel_wordvalues_Value_Window a1);
Pel_wordvalues_Value_Reply wordvalues_writebe(uint8_t *a0, size_t n0, Pel_wordvalues_Value_Window a1, size_t a2);
Pel_wordvalues_Value_Reply wordvalues_writele(uint8_t *a0, size_t n0, Pel_wordvalues_Value_Window a1, size_t a2);
typedef Pel_wordvalues_Value_Reply (*Pel_wordvalues_Callback_Read)(const uint8_t *a0, size_t n0, Pel_wordvalues_Value_Window a1);
static inline Pel_wordvalues_Callback_Read Pel_wordvalues_Callback_Read_get(size_t index) {
    switch (index) {
        case 0: return wordvalues_readbe;
        case 1: return wordvalues_readle;
        default: return (Pel_wordvalues_Callback_Read)0;
    }
}
typedef Pel_wordvalues_Value_Reply (*Pel_wordvalues_Callback_Write)(uint8_t *a0, size_t n0, Pel_wordvalues_Value_Window a1, size_t a2);
static inline Pel_wordvalues_Callback_Write Pel_wordvalues_Callback_Write_get(size_t index) {
    switch (index) {
        case 0: return wordvalues_writebe;
        case 1: return wordvalues_writele;
        default: return (Pel_wordvalues_Callback_Write)0;
    }
}
#ifdef __cplusplus
}
#endif
#endif
