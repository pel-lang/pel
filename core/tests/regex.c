#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct { uint64_t x, y; } Two;
enum { OK, INVALID, UNSUPPORTED, FULL, DEEP };
enum { PROGRAM = 6000, WORK = 60000, SPACE = 1 << 20, LONG = 3000 };

Two regex_parse(uint32_t *prog, uint64_t size, uint32_t *work, uint64_t room, const uint8_t *pattern,
                uint64_t length, uint64_t flags);
Two regex_search(const uint32_t *prog, uint64_t size, uint32_t *work, uint64_t room, const uint8_t *text,
                 uint64_t length, uint64_t from);
uint64_t regex_groups(const uint32_t *prog, uint64_t size, uint32_t *work, uint64_t room,
                      const uint8_t *text, uint64_t length, uint64_t *slots, uint64_t count);

uint64_t regex_open(const uint32_t *prog, uint64_t size, uint32_t *work, uint64_t room);
Two regex_find(uint32_t *work, uint64_t room, const uint8_t *text, uint64_t length, uint64_t from);
Two regex_first(uint32_t *work, uint64_t room, const uint8_t *text, uint64_t length, uint64_t from);

typedef struct {
    const char *pattern;
    unsigned flags;
    const char *text;
    int slots[8];
    unsigned groups;
} Row;

static const Row rows[] = {
    {"abc", 0, "xxabcabc", {2, 5}, 1},
    {"a|ab", 0, "ab", {0, 1}, 1},
    {"ab|a", 0, "ab", {0, 2}, 1},
    {"(a|ab)(c|bcd)", 0, "abcd", {0, 4, 0, 1, 1, 4}, 3},
    {"a*", 0, "baaa", {0, 0}, 1},
    {"a+", 0, "baaa", {1, 4}, 1},
    {"a+?", 0, "baaa", {1, 2}, 1},
    {"(a*)(a*)", 0, "aaa", {0, 3, 0, 3, 3, 3}, 3},
    {"(a*?)(a*)", 0, "aaa", {0, 3, 0, 0, 0, 3}, 3},
    {"a{2,3}", 0, "aaaa", {0, 3}, 1},
    {"a{2,3}?", 0, "aaaa", {0, 2}, 1},
    {"a{2,}b", 0, "abaaab", {2, 6}, 1},
    {"(a{0,2}){3}", 0, "aaaaa", {0, 5, 4, 5}, 2},
    {"x{0}y", 0, "xy", {1, 2}, 1},
    {"[a-c]+", 0, "xxabcd", {2, 5}, 1},
    {"[^a-c]+", 0, "abxyzc", {2, 5}, 1},
    {"[]a]+", 0, "x]a]", {1, 4}, 1},
    {"[a-]+", 0, "b-a-c", {1, 4}, 1},
    {"[\\d_]+", 0, "ab1_2c", {2, 5}, 1},
    {"[[:upper:]][[:lower:]]*", 0, "the Holmes", {4, 10}, 1},
    {"\\w+@\\w+\\.com", 0, "mail bob@site.com now", {5, 17}, 1},
    {"\\bfoo\\b", 0, "food foo", {5, 8}, 1},
    {"\\Boo", 0, "oo foo", {4, 6}, 1},
    {"^b", 0, "a\nb", {-1, -1}, 1},
    {"^b", 2, "a\nb", {2, 3}, 1},
    {"a$", 0, "a\nb", {-1, -1}, 1},
    {"a$", 2, "a\nb", {0, 1}, 1},
    {"\\Aa\\z", 2, "a\na", {-1, -1}, 1},
    {"a.b", 0, "a\nb", {-1, -1}, 1},
    {"a.b", 4, "a\nb", {0, 3}, 1},
    {"(?s)a.b", 0, "a\nb", {0, 3}, 1},
    {"(?s:a.b)", 0, "a\nb", {0, 3}, 1},
    {"sherlock", 1, "The SherLock", {4, 12}, 1},
    {"(?i:a)b", 0, "AB Ab", {3, 5}, 1},
    {"[^a]", 1, "aAb", {2, 3}, 1},
    {"\303\251+", 0, "e\303\251\303\251", {1, 5}, 1},
    {"\\x41\\x{42}", 0, "xAB", {1, 3}, 1},
    {"(a*)*", 0, "b", {0, 0, 0, 0}, 2},
    {"(a|b)*", 0, "abab", {0, 4, 3, 4}, 2},
    {"(a*)+", 0, "aab", {0, 2, 0, 2}, 2},
    {"(|a)+", 0, "aaa", {0, 0, 0, 0}, 2},
    {"(a|b*)*", 0, "abba", {0, 4, 3, 4}, 2},
    {"(?:(a)|b)*", 0, "ab", {0, 2, 0, 1}, 2},
    {"((a)|(b))+", 0, "ab", {0, 2, 1, 2, 0, 1, 1, 2}, 4},
    {"(?:)", 0, "", {0, 0}, 1},
    {"", 0, "a", {0, 0}, 1},
    {"[^\\x00-\\xff]", 0, "a", {-1, -1}, 1},
    {"(x+x+)+y", 0, "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx", {-1, -1}, 2},
    {"(a|aa)+$", 0, "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab", {-1, -1}, 2},
    {"(?P<year>\\d{4})-(?P<month>\\d\\d)", 0, "on 2026-12-24", {3, 10, 3, 7, 8, 10}, 3},
    {"(.*)c(.*)", 0, "abcacbc", {0, 7, 0, 6, 7, 7}, 3},
    {"(.*?)c(.*?)$", 0, "abcacbc", {0, 7, 0, 2, 3, 7}, 3},
    {"a|b|cd|ef", 0, "xefcd", {1, 3}, 1},
    {"(?:a?){20}a{20}", 0, "aaaaaaaaaaaaaaaaaaaa", {0, 20}, 1},
    {"\\$\\d+\\.\\d\\d", 0, "cost $12.50.", {5, 11}, 1},
    {"[\\w.+-]+@[\\w-]+\\.[\\w.-]+", 0, "<a.b+c@d-e.org>", {1, 14}, 1},
    {"$^", 0, "", {0, 0}, 1},
    {"\\b", 0, "  a", {2, 2}, 1},
};

static const struct { const char *pattern; int reply, place; } refused[] = {
    {"a(b", INVALID, 3}, {"a)b", INVALID, 1}, {"*a", INVALID, 0}, {"a|*", INVALID, 2}, {"[a", INVALID, 0},
    {"[b-a]", INVALID, 1}, {"a{2", INVALID, 1}, {"a{3,2}", INVALID, 1}, {"a{,2}", INVALID, 1}, {"\\", INVALID, 0},
    {"\\x4", INVALID, 0}, {"(?i)*", INVALID, 4}, {"[\\d-z]", INVALID, 3}, {"(a)\\1", UNSUPPORTED, 3},
    {"(?=a)", UNSUPPORTED, 0}, {"(?<!a)", UNSUPPORTED, 0}, {"[a&&b]", UNSUPPORTED, 2}, {"[a[b]]", UNSUPPORTED, 2},
    {"[é]", UNSUPPORTED, 1}, {"((a{1000}){1000}){1000}", FULL, 23}, {"((((){60000}){60000}){60000}){60000}", FULL, 36},
    {"a{65535}", FULL, 1},
};

static uint8_t *space(size_t size) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE), whole = (size + page - 1) / page * page;
    uint8_t *p = mmap(NULL, whole + 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (p == MAP_FAILED || mprotect(p, page, PROT_NONE) || mprotect(p + page + whole, page, PROT_NONE)) exit(2);
    return p + page + whole;
}

static uint32_t *program, *work;
static uint8_t *pattern_end, *text_end;

static Two parse(const char *pattern, unsigned flags, size_t size, size_t room) {
    size_t n = strlen(pattern);
    memcpy(pattern_end - n, pattern, n);
    return regex_parse(program - size, size, work - room, room, pattern_end - n, n, flags);
}

static uint64_t seed = 88172645463325252u;
static size_t draw(size_t n) {
    seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17;
    return (size_t)(seed * 2685821657736338717u >> 32) % n;
}

static uint32_t *cache;

static size_t compare(const char *pattern, uint32_t *p, size_t size, const uint8_t *text, size_t n, size_t room) {
    size_t count = 0;
    if (regex_open(p, size, cache - room, room)) exit(printf("%s: not opened\n", pattern));
    for (size_t from = 0; from <= n && count < 40; count++) {
        Two slow = regex_search(p, size, work - WORK, WORK, text, n, from);
        Two fast = regex_find(cache - room, room, text, n, from);
        Two first = regex_first(cache - room, room, text, n, from);
        if (slow.x != fast.x || slow.y != fast.y)
            exit(printf("%s: %lld %lld, not %lld %lld\n", pattern, (long long)fast.x, (long long)fast.y,
                        (long long)slow.x, (long long)slow.y));
        if ((first.x == UINT64_MAX) != (slow.x == UINT64_MAX)) exit(printf("%s: first\n", pattern));
        if (slow.x == UINT64_MAX) break;
        if (first.x < slow.x || first.x > slow.y) exit(printf("%s: first %lld\n", pattern, (long long)first.x));
        from = slow.y > from ? slow.y : from + 1;
    }
    return count;
}

static size_t check(const Row *row) {
    size_t n = strlen(row->text);
    uint8_t *text = text_end - n;
    memcpy(text, row->text, n);
    Two made = parse(row->pattern, row->flags, PROGRAM, WORK);
    if ((uint8_t)made.x != OK) exit(printf("%s: reply %u\n", row->pattern, (unsigned)made.x));
    uint32_t *p = program - PROGRAM;
    Two found = regex_search(p, made.y, work - WORK, WORK, text, n, 0);
    size_t least = regex_open(p, made.y, cache - 100, 100), count = 0;
    if (least <= 100 || least > WORK) exit(printf("%s: needs %zu\n", row->pattern, least));
    count += compare(row->pattern, p, made.y, text, n, WORK);
    for (int k = 0; k < 8; k++) {
        static const char *const letters[] = {"abcd", "ab1_2 -\n", "sherlockSHERLOCK \nabcdefxy.@$0123456789\"", "a"};
        const char *set = letters[k % 4];
        size_t size = draw(LONG), room = k < 4 ? least + draw(200) : WORK;
        uint8_t *big = text_end - size;
        for (size_t j = 0; j < size; j++) big[j] = (uint8_t)set[draw(strlen(set))];
        count += compare(row->pattern, p, made.y, big, size, room);
    }
    memcpy(text, row->text, n);
    if (row->slots[0] < 0) {
        if (found.x != UINT64_MAX || found.y) exit(printf("%s: found\n", row->pattern));
        return count;
    }
    if (found.x != (uint64_t)row->slots[0] || found.y != (uint64_t)row->slots[1])
        exit(printf("%s: %lld %lld\n", row->pattern, (long long)found.x, (long long)found.y));
    uint64_t slots[8] = {found.x, found.y};
    if (regex_groups(p, made.y, work - WORK, WORK, text, n, slots, 2 * row->groups) != 1)
        exit(printf("%s: no groups\n", row->pattern));
    for (unsigned k = 0; k < 2 * row->groups; k++)
        if (slots[k] != (uint64_t)row->slots[k]) exit(printf("%s: slot %u\n", row->pattern, k));
    return count;
}

int main(void) {
    program = (uint32_t *)space(4 * PROGRAM), work = (uint32_t *)space(4 * WORK);
    pattern_end = space(SPACE), text_end = space(SPACE), cache = (uint32_t *)space(4 * WORK);
    size_t count = sizeof rows / sizeof *rows, matches = 0;
    for (size_t k = 0; k < count; k++) matches += check(rows + k);
    for (size_t k = 0; k < sizeof refused / sizeof *refused; k++) {
        Two r = parse(refused[k].pattern, 0, PROGRAM, WORK);
        if ((int)(uint8_t)r.x != refused[k].reply || (int)r.y != refused[k].place)
            exit(printf("%s: reply %u at %u\n", refused[k].pattern, (unsigned)(uint8_t)r.x, (unsigned)r.y));
    }
    char deep[300] = {0};
    memset(deep, '(', 101);
    if ((uint8_t)parse(deep, 0, PROGRAM, WORK).x != DEEP) return 1;
    memset(deep + 100, ')', 100);
    if ((uint8_t)parse(deep, 0, PROGRAM, WORK).x != OK) return 1;
    size_t full = 0;
    for (size_t size = 0; size < 2600; size++) {
        for (size_t k = 0; k < 2; k++) {
            unsigned reply = (uint8_t)parse("(a|[bdf]{3,9}?|\\bc$)+", 0, k ? size : PROGRAM, k ? WORK : size).x;
            if (reply != OK && reply != FULL) return 1;
            full += reply == FULL;
        }
    }
    memset(text_end - 200000, 'a', 200000);
    Two made = parse("(a*)*b|(a|aa)+c|(?:a?){30}a{30}d", 0, PROGRAM, WORK);
    if ((uint8_t)made.x != OK) return 1;
    Two found = regex_search(program - PROGRAM, made.y, work - WORK, WORK, text_end - 200000, 200000, 0);
    if (found.x != UINT64_MAX || found.y) return 1;
    if (compare("long", program - PROGRAM, made.y, text_end - 200000, 200000, WORK)) return 1;
    uint8_t *many = text_end - SPACE;
    for (size_t k = 0; k < SPACE; k++) many[k] = k % 2 ? '\n' : '-';
    made = parse("\\d{4}-\\d{2}-\\d{2}", 0, PROGRAM, WORK);
    if (regex_open(program - PROGRAM, made.y, cache - WORK, WORK)) return 1;
    found = regex_find(cache - WORK, WORK, many, SPACE, 0);
    if (found.x != UINT64_MAX || found.y) return 1;
    memset(text_end - 200000, 'a', 200000);
    for (size_t room = 0; room < 1200; room++) {
        made = parse("(a|b)+c", 0, PROGRAM, WORK);
        found = regex_search(program - PROGRAM, made.y, work - room, room, text_end - 9, 9, 0);
        if (found.x != UINT64_MAX || (found.y == 0 && room < 100)) return 1;
    }
    printf("%zu patterns, %zu equal matches, %zu times too little room\n", count, matches, full);
}
