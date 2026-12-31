/* Public format only: streaming 16-lane E2M1, U = 512 E4M3. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#ifdef WITH_ASAN
#ifndef __SANITIZE_ADDRESS__
#error ASan_required
#endif
#include <sanitizer/asan_interface.h>
#endif

static int mask(const uint8_t *p, unsigned k) {
    return 1 - 2*((p[k/8]>>(k%8)) & 1);
}

static int parity(unsigned x) {
    x ^= x >> 2;
    x ^= x >> 1;
    return 1 - 2*(int)(x&1u);
}

static int unpack(const uint8_t *v,int32_t *y) {
    if (v[0]>=2 || v[5]>126 || v[6]>126) return 0;
    for (unsigned j=0;j<16;j++) y[j]=0;
    for (unsigned i=0;i<16;i++) {
        unsigned n=(v[7+(i>>1)]>>((i&1)*4))&15;
        unsigned k=n&7, hi=k/2;
        int j=(int)(hi ? (2+(k&1))<<(hi-1) : k);
        unsigned s=v[5+(i>=8)];
        int u=(int)(s>=8 ? (8+(s%8))<<(s/8-1) : s);
        int32_t a=(n<8?j:-j)*u*mask(v+3,i);
        if (v[0]==0) {
            y[i]=4*a;
        } else {
            for (unsigned row=0;row<16;row++) y[row]+=a*parity(i&row);
        }
    }
    for (unsigned j=0;j<16;j++) y[j]*=mask(v+1,j);
    return 1;
}

int main(void) {
    uint8_t p[30]={0};
#ifdef WITH_ASAN
    if (__asan_address_is_poisoned(p) || !__asan_address_is_poisoned(p+sizeof p)) return 4;
#endif
    for (;;) {
        size_t n=fread(p,1,sizeof p,stdin);
        if (!n) break;
        if (n!=sizeof p) return 2;
        int32_t x[16],y[16];
        if (!unpack(p,x) || !unpack(p+15,y)) {
            puts("ERR");
            continue;
        }
        int64_t sum=0;
        for (int i=0;i<16;i++) sum+=((int64_t)x[i])*y[i];
        printf("%" PRId64,sum);
        for (int i=0;i<16;i++) printf(" %" PRId32,x[i]);
        for (int i=0;i<16;i++) printf(" %" PRId32,y[i]);
        putchar(10);
    }
    return ferror(stdin) || fflush(stdout) || ferror(stdout) ? 3 : 0;
}
