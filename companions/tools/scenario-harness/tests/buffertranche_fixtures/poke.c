/* Test-only attacker program for the G2 experiment: copies its instruction data to offset 0 of account 0's data.
   Account 0 must be writable and owned by this program. No other behaviour. */
typedef unsigned char u8; typedef unsigned long long u64;
u64 entrypoint(const u8 *in) {
  u64 n = *(const u64 *)in;
  if (n < 1) return 1;
  u64 dlen = *(const u64 *)(in + 8 + 80);
  const u8 *data = in + 8 + 88;
  u8 *d = (u8 *)data;
  const u8 *p = data + dlen + 10240;
  p = (const u8 *)(((u64)p + 7) & ~7ULL);
  p += 8;
  u64 ilen = *(const u64 *)p;
  const u8 *ix = p + 8;
  if (ilen > dlen) return 2;
  for (u64 i = 0; i < ilen; i++) d[i] = ix[i];
  return 0;
}
