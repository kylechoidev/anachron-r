#include <stdint.h>
#include <string.h>
typedef struct {
  union { uint32_t r[8]; uint16_t x[16]; uint8_t b[32]; } g;   /* little-endian host assumed */
  uint32_t eip, flags; uint8_t *mem; uint32_t wlog[16]; int nw; } CPU;
static inline int parity8(uint32_t v){v&=0xff;v^=v>>4;v^=v>>2;v^=v>>1;return (int)(v&1);}
enum{CF=1,PF=4,AF=16,ZF=64,SF=128,DF=1024,OF=2048};
#define F(x) ((c->flags&(x))!=0)
#define FSBASE 0x200000u      /* where native/pass.c puts the thread block */
#ifndef MASK
#define MASK 0x3ffffffu     /* guest address space: 64 MB; a build may define a larger 2^n-1 */
#endif
#ifdef FASTMEM          /* little-endian host: whole-word accesses, no write log (only difftest32 reads it) */
static inline uint8_t rd8(CPU*c,uint32_t a){return c->mem[a&MASK];}
static inline uint16_t rd16(CPU*c,uint32_t a){uint16_t v;memcpy(&v,c->mem+(a&MASK),2);return v;}
static inline uint32_t rd32(CPU*c,uint32_t a){uint32_t v;memcpy(&v,c->mem+(a&MASK),4);return v;}
static inline void wr8(CPU*c,uint32_t a,uint8_t v){c->mem[a&MASK]=v;}
static inline void wr16(CPU*c,uint32_t a,uint16_t v){memcpy(c->mem+(a&MASK),&v,2);}
static inline void wr32(CPU*c,uint32_t a,uint32_t v){memcpy(c->mem+(a&MASK),&v,4);}
#else
static inline uint8_t rd8(CPU*c,uint32_t a){return c->mem[a&MASK];}
static inline uint16_t rd16(CPU*c,uint32_t a){return rd8(c,a)|rd8(c,a+1)<<8;}
static inline uint32_t rd32(CPU*c,uint32_t a){return rd16(c,a)|(uint32_t)rd16(c,a+2)<<16;}
static inline void wr8(CPU*c,uint32_t a,uint8_t v){c->mem[a&MASK]=v;if(c->nw<16)c->wlog[c->nw++]=a&MASK;}
static inline void wr16(CPU*c,uint32_t a,uint16_t v){wr8(c,a,v);wr8(c,a+1,v>>8);}
static inline void wr32(CPU*c,uint32_t a,uint32_t v){wr16(c,a,v);wr16(c,a+2,v>>16);}
#endif
static inline void push32(CPU*c,uint32_t v){c->g.r[4]-=4;wr32(c,c->g.r[4],v);}
static inline uint32_t pop32(CPU*c){uint32_t v=rd32(c,c->g.r[4]);c->g.r[4]+=4;return v;}
static inline void setf(CPU*c,int f,int on){if(on)c->flags|=f;else c->flags&=~f;}
static inline void szp(CPU*c,uint64_t r,int w){uint64_t m=(1ull<<w)-1;setf(c,ZF,!(r&m));setf(c,SF,(r>>(w-1))&1);
  setf(c,PF,!parity8((uint32_t)r));}
#define ALU(w,T,S) \
static inline T addc##w(CPU*c,uint64_t a,uint64_t b,int ci){uint64_t r=a+b+ci;szp(c,r,w);setf(c,CF,r>>w&1); \
  setf(c,AF,(a^b^r)&16);setf(c,OF,(~(a^b)&(a^r))>>(w-1)&1);return r;} \
static inline T subb##w(CPU*c,uint64_t a,uint64_t b,int bi){uint64_t r=a-b-bi;szp(c,r,w);setf(c,CF,a<b+bi); \
  setf(c,AF,(a^b^r)&16);setf(c,OF,((a^b)&(a^r))>>(w-1)&1);return r;} \
static inline T logic##w(CPU*c,T r){szp(c,r,w);c->flags&=~(CF|OF|AF);return r;} \
static inline T alu_add##w(CPU*c,T a,T b){return addc##w(c,a,b,0);} \
static inline T alu_adc##w(CPU*c,T a,T b){return addc##w(c,a,b,F(CF));} \
static inline T alu_sub##w(CPU*c,T a,T b){return subb##w(c,a,b,0);} \
static inline T alu_sbb##w(CPU*c,T a,T b){return subb##w(c,a,b,F(CF));} \
static inline T alu_and##w(CPU*c,T a,T b){return logic##w(c,a&b);} \
static inline T alu_or##w(CPU*c,T a,T b){return logic##w(c,a|b);} \
static inline T alu_xor##w(CPU*c,T a,T b){return logic##w(c,a^b);} \
static inline T alu_inc##w(CPU*c,T a){int k=F(CF);T r=addc##w(c,a,1,0);setf(c,CF,k);return r;} \
static inline T alu_dec##w(CPU*c,T a){int k=F(CF);T r=subb##w(c,a,1,0);setf(c,CF,k);return r;} \
static inline T alu_neg##w(CPU*c,T a){return subb##w(c,0,a,0);} \
static inline T alu_shl##w(CPU*c,T a,uint32_t n){n&=31;if(!n)return a;uint64_t r=(uint64_t)a<<n;szp(c,r,w); \
  setf(c,CF,r>>w&1);setf(c,OF,((r>>(w-1))^(r>>w))&1);return r;} \
static inline T alu_shr##w(CPU*c,T a,uint32_t n){n&=31;if(!n)return a;uint64_t r=(uint64_t)a>>n;szp(c,r,w); \
  setf(c,CF,(uint64_t)a>>(n-1)&1);setf(c,OF,a>>(w-1)&1);return r;} \
static inline T alu_sar##w(CPU*c,T a,uint32_t n){n&=31;if(!n)return a;int64_t s=(S)a;uint64_t r=s>>n;szp(c,r,w); \
  setf(c,CF,s>>(n-1)&1);setf(c,OF,0);return r;} \
static inline T alu_imul##w(CPU*c,T a,T b){int64_t r=(int64_t)(S)a*(S)b;setf(c,CF,r!=(S)r);setf(c,OF,r!=(S)r);return r;}
ALU(8,uint8_t,int8_t) ALU(16,uint16_t,int16_t) ALU(32,uint32_t,int32_t)
#define ROT(w,T) \
static inline T alu_rol##w(CPU*c,T a,uint32_t n){n&=31;if(!n)return a;uint32_t k=n%w;T r=k?(T)((a<<k)|(a>>(w-k))):a; \
  setf(c,CF,r&1);setf(c,OF,((r>>(w-1))^r)&1);return r;} \
static inline T alu_ror##w(CPU*c,T a,uint32_t n){n&=31;if(!n)return a;uint32_t k=n%w;T r=k?(T)((a>>k)|(a<<(w-k))):a; \
  setf(c,CF,(r>>(w-1))&1);setf(c,OF,((r>>(w-1))^(r>>(w-2)))&1);return r;} \
static inline T alu_rcl##w(CPU*c,T a,uint32_t n){n&=31;n%=w+1;T r=a;while(n--){int o=(r>>(w-1))&1;r=(T)((r<<1)|F(CF));setf(c,CF,o);} \
  setf(c,OF,((r>>(w-1))&1)^F(CF));return r;} \
static inline T alu_rcr##w(CPU*c,T a,uint32_t n){n&=31;n%=w+1;T r=a;setf(c,OF,((r>>(w-1))&1)^F(CF));while(n--){int o=r&1; \
  r=(T)((r>>1)|((T)F(CF)<<(w-1)));setf(c,CF,o);}return r;}
ROT(8,uint8_t) ROT(16,uint16_t) ROT(32,uint32_t)
/* mul/div on AL:AH, AX:DX or EAX:EDX */
static inline uint64_t acc_get(CPU*c,int w){if(w==8)return c->g.x[0];if(w==16)return c->g.x[0]|(uint32_t)c->g.x[4]<<16;
  return c->g.r[0]|(uint64_t)c->g.r[2]<<32;}
static inline void acc_put(CPU*c,int w,uint64_t v){if(w==8)c->g.x[0]=(uint16_t)v;else if(w==16){c->g.x[0]=(uint16_t)v;c->g.x[4]=(uint16_t)(v>>16);}
  else{c->g.r[0]=(uint32_t)v;c->g.r[2]=(uint32_t)(v>>32);}}
#define MD(w,T,S) \
static inline void wide_mul##w(CPU*c,T v){uint64_t r=(uint64_t)(T)c->g.r[0]*v;acc_put(c,w,r);setf(c,CF,(r>>w)!=0);setf(c,OF,(r>>w)!=0);} \
static inline void wide_imul##w(CPU*c,T v){int64_t r=(int64_t)(S)c->g.r[0]*(S)v;acc_put(c,w,(uint64_t)r);setf(c,CF,r!=(S)r);setf(c,OF,r!=(S)r);} \
static inline int wide_div##w(CPU*c,T v){uint64_t a=acc_get(c,w),q;if(!v)return 0;q=a/v;if(q>(T)-1)return 0; \
  acc_put(c,w,(uint64_t)(T)q|(uint64_t)(T)(a%v)<<w);return 1;} \
static inline int wide_idiv##w(CPU*c,T v){uint64_t u=acc_get(c,w);int64_t a=w==8?(int16_t)u:w==16?(int32_t)u:(int64_t)u,q,d=(S)v; \
  if(!d||(d==-1&&a==INT64_MIN))return 0;q=a/d;if(q!=(S)q)return 0;acc_put(c,w,(uint64_t)(T)q|(uint64_t)(T)(a%d)<<w);return 1;}
MD(8,uint8_t,int8_t) MD(16,uint16_t,int16_t) MD(32,uint32_t,int32_t)
/* string instructions: rep 0 = none, 1 = rep/repe, 2 = repne. ES and DS are flat. */
#define STR(w,T,RD,WR) \
static inline void str_movs##w(CPU*c,int rep){int d=F(DF)?-(w/8):w/8;while(!rep||c->g.r[1]){WR(c,c->g.r[7],RD(c,c->g.r[6])); \
  c->g.r[6]+=d;c->g.r[7]+=d;if(!rep)break;c->g.r[1]--;}} \
static inline void str_stos##w(CPU*c,int rep){int d=F(DF)?-(w/8):w/8;while(!rep||c->g.r[1]){WR(c,c->g.r[7],(T)c->g.r[0]); \
  c->g.r[7]+=d;if(!rep)break;c->g.r[1]--;}} \
static inline void str_lods##w(CPU*c,int rep){int d=F(DF)?-(w/8):w/8;while(!rep||c->g.r[1]){T v=RD(c,c->g.r[6]);memcpy(&c->g.r[0],&v,w/8); \
  c->g.r[6]+=d;if(!rep)break;c->g.r[1]--;}} \
static inline void str_cmps##w(CPU*c,int rep){int d=F(DF)?-(w/8):w/8;while(!rep||c->g.r[1]){alu_sub##w(c,RD(c,c->g.r[6]),RD(c,c->g.r[7])); \
  c->g.r[6]+=d;c->g.r[7]+=d;if(!rep)break;c->g.r[1]--;if((rep==1)!=F(ZF))break;}} \
static inline void str_scas##w(CPU*c,int rep){int d=F(DF)?-(w/8):w/8;while(!rep||c->g.r[1]){alu_sub##w(c,(T)c->g.r[0],RD(c,c->g.r[7])); \
  c->g.r[7]+=d;if(!rep)break;c->g.r[1]--;if((rep==1)!=F(ZF))break;}}
STR(8,uint8_t,rd8,wr8) STR(16,uint16_t,rd16,wr16) STR(32,uint32_t,rd32,wr32)
/* bit scan, double-precision shifts, bit test/modify, byte swap */
static inline uint16_t alu_bsf16(CPU*c,uint16_t d,uint16_t s){szp(c,s,16);c->flags&=~(CF|OF|AF);return s?(uint16_t)__builtin_ctz((uint32_t)s):d;}
static inline uint32_t alu_bsf32(CPU*c,uint32_t d,uint32_t s){szp(c,s,32);c->flags&=~(CF|OF|AF);return s?(uint32_t)__builtin_ctz(s):d;}
static inline uint16_t alu_bsr16(CPU*c,uint16_t d,uint16_t s){szp(c,s,16);c->flags&=~(CF|OF|AF);return s?(uint16_t)(31-__builtin_clz((uint32_t)s)):d;}
static inline uint32_t alu_bsr32(CPU*c,uint32_t d,uint32_t s){szp(c,s,32);c->flags&=~(CF|OF|AF);return s?(uint32_t)(31-__builtin_clz(s)):d;}
static inline uint16_t alu_shld16(CPU*c,uint16_t d,uint16_t s,uint32_t n){n&=31;if(!n)return d;
  uint64_t w=((uint64_t)d<<32)|((uint64_t)s<<16)|d;uint16_t r=(uint16_t)((w<<n)>>32);int cf=(int)((w>>(48-n))&1);
  szp(c,r,16);setf(c,CF,cf);setf(c,OF,((r>>15)^cf)&1);return r;}
static inline uint16_t alu_shrd16(CPU*c,uint16_t d,uint16_t s,uint32_t n){n&=31;if(!n)return d;
  uint64_t w=((uint64_t)d<<32)|((uint64_t)s<<16)|d;uint16_t r=(uint16_t)(w>>n);int cf=(int)((w>>(n-1))&1);
  szp(c,r,16);setf(c,CF,cf);setf(c,OF,((r>>15)^(r>>14))&1);return r;}
static inline uint32_t alu_shld32(CPU*c,uint32_t d,uint32_t s,uint32_t n){n&=31;if(!n)return d;
  uint64_t w=((uint64_t)d<<32)|s;uint32_t r=(uint32_t)((w<<n)>>32);int cf=(int)((w>>(64-n))&1);
  szp(c,r,32);setf(c,CF,cf);setf(c,OF,((r>>31)^cf)&1);return r;}
static inline uint32_t alu_shrd32(CPU*c,uint32_t d,uint32_t s,uint32_t n){n&=31;if(!n)return d;
  uint64_t w=((uint64_t)s<<32)|d;uint32_t r=(uint32_t)(w>>n);int cf=(int)((w>>(n-1))&1);
  szp(c,r,32);setf(c,CF,cf);setf(c,OF,((r>>31)^(r>>30))&1);return r;}
static inline uint32_t alu_bt_reg(CPU*c,uint32_t v,uint32_t bit,int w,int op){
  uint32_t m=1u<<(bit&(uint32_t)(w-1));setf(c,CF,(v&m)!=0);
  return op==1?(v|m):op==2?(v&~m):op==3?(v^m):v;}
static inline void alu_bt_mem16(CPU*c,uint32_t a,int32_t idx,int is_imm,int op){
  uint32_t bit=(uint32_t)idx&15u;
  if(!is_imm){int32_t s=(int16_t)idx;a+=(uint32_t)(((s-(int32_t)bit)/16)*2);}
  uint16_t v=rd16(c,a),m=(uint16_t)(1u<<bit);setf(c,CF,(v&m)!=0);
  if(op)wr16(c,a,(uint16_t)(op==1?(v|m):op==2?(v&~m):(v^m)));}
static inline void alu_bt_mem32(CPU*c,uint32_t a,int32_t idx,int is_imm,int op){
  uint32_t bit=(uint32_t)idx&31u;
  if(!is_imm){int64_t s=(int32_t)idx;a+=(uint32_t)(((s-(int64_t)bit)/32)*4);}
  uint32_t v=rd32(c,a),m=1u<<bit;setf(c,CF,(v&m)!=0);
  if(op)wr32(c,a,op==1?(v|m):op==2?(v&~m):(v^m));}
static inline uint32_t alu_bswap32(uint32_t v){return (v>>24)|((v>>8)&0xff00u)|((v<<8)&0xff0000u)|(v<<24);}
