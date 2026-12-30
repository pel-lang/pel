#undef pel_free

typedef struct { W value, status; } Result;
extern Result decode_fresh(const uint8_t *, W, W);
extern W decode_into(const uint8_t *, W, W, uint32_t *, W);
extern W encode_into(const W *, W, W, uint8_t *, W);
extern W off_by_one(const uint8_t *, W);
extern Result local_view(const uint8_t *, W, W);
extern Result changed(W, W);
extern Result dynamic(const uint8_t *, W, W);
extern Result moved_offset(const uint8_t *, W, W);
extern Result declared(const uint8_t *, W);

static uint8_t released[128];

void pel_free(void *p) {
    size_t n = current(p)->bytes;
    require(n <= sizeof released);
    memcpy(released, p, n);
    host_free(p);
}

static void decode(const uint8_t *src, W n, W skip) {
    W count = n < skip ? 0 : (n - skip) / 4;
    W sum = 0;
    uint32_t expected[32] = {0}, out[32];
    for (W i = 0; i < count; ++i) {
        const uint8_t *p = src + skip + 4*i;
        expected[i] = p[0] | p[1] << 8 | p[2] << 16 | (uint32_t)p[3] << 24;
        sum += expected[i];
    }
    reset(0);
    Result r = decode_fresh(src, n, skip);
    require(r.status == (skip > n ? 75 : 0) && r.value == sum);
    require(attempts == (count != 0) && releases == attempts);
    require(!attempts || (sizes[0] == 4*count && !memcmp(released, expected, 4*count)));
    clean();
    if (count) {
        reset(1);
        r = decode_fresh(src, n, skip);
        require(r.status == 12 && !r.value && attempts == 1 && !releases);
        clean();
    }
    for (W cap = 0; cap <= count + 1; ++cap) {
        memset(out, 0x55, sizeof out);
        W status = skip > n ? 75 : cap < count ? 34 : 0;
        require(decode_into(src, n, skip, out, cap) == status);
        for (W j = 0; j < 32; ++j)
            require(out[j] == (j < cap && j < count ? expected[j] : 0x55555555));
    }
    sum = 0;
    if (skip <= n) {
        for (W i = skip; i + 3 <= n; i += 3)
            sum += src[i] + 256 * src[i+1] + src[i+2];
    }
    r = local_view(src, n, skip);
    require(r.status == (skip > n ? 34 : 0) && r.value == sum);
}

static void encode(W align, W n, W skip) {
    W src[40];
    uint8_t out[128], expected[128];
    W count = n < skip ? 0 : (n - skip) / 3;
    for (W mode = 0; mode < 3; ++mode) {
        memset(out, 0x5a, sizeof out);
        memset(expected, 0x5a, sizeof expected);
        W bound = mode == 1 ? count / 2 : count;
        for (W i = 0; i < count; ++i)
            src[i] = mode == 2 && i == count / 2 ? 65536 : 257 * i + 256;
        W status = skip > n ? 75 : 0;
        for (W i = 0; i < count; ++i) {
            if (i == bound || src[i] > 65535) { status = 34; break; }
            W at = align + skip + 3 * i;
            expected[at] = src[i] >> 8;
            expected[at+1] = src[i];
        }
        require(encode_into(src, bound, skip, out + align, n) == status);
        require(!memcmp(out, expected, sizeof out));
    }
}

int main(void) {
    uint8_t data[128];
    for (W i = 0; i < sizeof data; ++i) data[i] = 43*i + 57;
    for (W align = 0; align < 8; ++align) {
        for (W n = 0; n <= 96; ++n) {
            W shifts[] = {0, 1, 5, 12, n, n + 1, UINT64_MAX};
            for (W i = 0; i < sizeof shifts / sizeof *shifts; ++i) {
                decode(data + align, n, shifts[i]);
                encode(align, n, shifts[i]);
            }
        }
    }
    reset(0);
    require(off_by_one(data, 12) == 34 && releases == 1 && sizes[0] == 12);
    require(!memcmp(released, data + 1, 8) && !memcmp(released + 8, (uint8_t[4]){0}, 4));
    clean();
    for (W m = 0; m < 17; ++m) {
        reset(0);
        Result r = changed(12, m);
        require(!r.value && r.status == (m < 12 ? 34 : 0));
        clean();
    }
    require(dynamic(data, 12, 0).status == 33);
    require(dynamic(data, 12, 3).status == 34);
    require(dynamic(data, 12, 4).status == 0);
    require(moved_offset(data, 12, 0).status == 0);
    require(moved_offset(data, 12, 1).status == 34);
    require(moved_offset(data, 12, UINT64_MAX).status == 75);
    memset(data, 0, 16);
    data[1] = 2;
    data[10] = 2;
    data[14] = 3;
    require(declared(data+1, 7).status == 34);
    require(declared(data+1, 13).status == 22);
    Result r = declared(data+1, 14);
    require(!r.status && r.value == 515);
    memset(data+1, 0xff, 8);
    require(declared(data+1, 14).status == 75);
    return 0;
}
