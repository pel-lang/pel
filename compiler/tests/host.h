#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <sys/types.h>

#define require(x) do { if (!(x)) { fprintf(stderr,"line %d failed %s\n", __LINE__, #x); exit(1); } } while (0)

typedef struct {
    void *base;
    size_t bytes;
} Allocation;

static Allocation active[128];
static size_t live, attempts, failed, high, moved, releases, outstanding, failed_unchanged;
static size_t sizes[256], release_order[256];
static uint8_t from[180000], to[180010];
static size_t pos, end, written, read_size, write_size, writes, reads;
static int io_mode;
static size_t first_write;

static void reset(size_t fail) {
    require(live==0 && outstanding==0);
    attempts=high=moved=releases=failed_unchanged=0;
    failed=fail;
    pos=written=writes=reads=end=io_mode=first_write=0;
    read_size=write_size=65536;
}

static Allocation *current(void *old) {
    for(size_t i=0;i<sizeof active/sizeof *active;i++) if (active[i].base==old) return &active[i];
    require(0);
    return NULL;
}

void *pel_realloc(void *old,size_t n) {
    require(n>0 && attempts<256);
    Allocation *item=current(old);
    size_t prior=item->bytes;
    sizes[attempts++]=n;
    if (attempts==failed) {
        if (old) failed_unchanged=prior;
        return NULL;
    }
    require(n<8000000);
    uint8_t *base=malloc(n);
    require(base!=NULL);
    memset(base, 0xb6, n);
    if(old) {
        size_t keep=prior<n?prior:n;
        memcpy(base,old,keep);
        moved+=keep;
        memset(old, 0xa9, prior);
        free(old);
    } else {
        live++;
    }
    outstanding=outstanding-prior+n;
    if (outstanding>high) high=outstanding;
    *item=(Allocation){base,n};
    return base;
}

void pel_free(void *p) {
    require(p && live && releases<256);
    Allocation *item=current(p);
    require(item->bytes);
    release_order[releases++]=item->bytes;
    outstanding-=item->bytes;
    memset(p,0xa9,item->bytes);
    free(p);
    *item=(Allocation){0};
    live--;
}

ssize_t pel_read(int fd,void *dest,size_t n) {
    require(fd==0 && n>0 && ++reads<600000);
    if(io_mode==1 && (reads==1||reads==4)) {errno=EINTR;return -1;}
    if(io_mode==2 && reads==2) {errno=EIO;return -1;}
    if(io_mode==3) return (ssize_t)(n+1);
    if(end-pos<n) n=end-pos;
    if(n>read_size)n=read_size;
    memcpy(dest,from+pos,n);
    pos+=n;
    return (ssize_t)n;
}

ssize_t pel_write(int fd,const void *src,size_t n) {
    require(fd==1 && n>0 && ++writes<600000);
    if(io_mode==1 && (writes==1||writes==8)){errno=EINTR;return -1;}
    if(io_mode==4 && writes==2){errno=EPIPE;return -1;}
    if(io_mode==5) return 0;
    if(io_mode==6) return (ssize_t)(n+1);
    if(n>write_size)n=write_size;
    if (writes==1) first_write=n;
    require(n<=sizeof to-written);
    memcpy(to+written,src,n);
    written+=n;
    return (ssize_t)n;
}

static void clean(void) {
    require(live==0 && outstanding==0);
    for(size_t i=0;i<sizeof active/sizeof *active;i++)require(active[i].base==NULL && active[i].bytes==0);
}
