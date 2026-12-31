/* C99, inputs in units of 1/1024. Outputs nonnegative E4M3 + 16 E2M1 nibbles.
   The score is exact on this grid. The caller need not supply dot-product inputs.
   Output is left untouched on an out-of-domain row. */
#include <stdint.h>
#include "policy.h"

static int magnitude(int16_t x) {
    return x < 0 ? -(int)x : x;
}

int encode16(const int16_t x[16], uint8_t out[9]) {
    int peak=0, runner=0;
    for (int i=0;i<16;i++) {
        int t=magnitude(x[i]);
        if (t>=peak) { runner=peak; peak=t; }
        else if (t>runner) runner=t;
    }
    if (peak<4096 || peak>=8192) return -1;
    unsigned id=leaf(peak,runner);
    uint32_t best=UINT32_MAX;
    const uint8_t *p=options[id];
    static const int c[]={0,1,2,3,4,6,8,12};
    for (int k=0;k<4 && p[k];k++) {
        int b=p[k], u=(8+b%8)<<(b/8-1);
        uint32_t sum=0;
        uint8_t q[8]={0};
        for (int i=0;i<16;i++) {
            int t=magnitude(x[i]), j=0;
            while (j<7 && 2*t>u*(c[j]+c[j+1])) ++j;
            int diff=t-u*c[j];
            sum+=(uint32_t)(diff*diff);
            unsigned n=(unsigned)j + (x[i]<0 && j ? 8u : 0u);
            q[i/2]|=(uint8_t)(n<<(4*(i%2)));
        }
        if (sum<best) {
            best=sum;
            out[0]=(uint8_t)b;
            for (int i=0;i<8;i++) out[i+1]=q[i];
        }
    }
    return (int)id;
}

#ifdef CHECK_STREAM
#include <stdio.h>
int main(void) {
    int16_t v[16];
    uint8_t data[9];
    for (;;) {
        size_t n=fread(v,1,sizeof v,stdin);
        if (!n) break;
        if (n!=sizeof v) return 2;
        for (int k=0;k<9;k++) data[k]=255;
        int key=encode16(v,data);
        if (key<0) {
            for (int k=0;k<9;k++) if (data[k]!=255) return 4;
            puts("ERR");
        } else {
            printf("%d ",key);
            for (int k=0;k<9;k++) printf("%02x",(unsigned)data[k]);
            putchar(10);
        }
    }
    return ferror(stdin) || fflush(stdout) || ferror(stdout) ? 3 : 0;
}
#endif
