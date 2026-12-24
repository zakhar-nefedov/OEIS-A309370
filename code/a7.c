#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
static int perm[720][64], np;
static uint8_t used[4096];
static int A[64], T, best;
static long long nodes;

static void make_perms(void) {
  for (int c = 0; c < 46656; c++) {
    int p[6], t = c, s = 0;
    for (int i = 0; i < 6; i++) { p[i] = t % 6; t /= 6; s |= 1 << p[i]; }
    if (s != 63) continue;
    for (int x = 0; x < 64; x++) {
      int y = 0;
      for (int i = 0; i < 6; i++) if (x >> i & 1) y |= 1 << p[i];
      perm[np][x] = y;
    }
    np++;
  }
}

static int elements(u64 m, int *e) {
  int k = 0;
  for (; m; m &= m - 1) e[k++] = __builtin_ctzll(m);
  return k;
}

static int sum_key(int a, int b) { return (a & b) << 6 | (a | b); }
static int diff_key(int a, int b) { return (a & ~b) << 6 | (b & ~a); }

static u64 canon(u64 m) {
  int e[64], k = elements(m, e);
  u64 min = ~0ULL;
  for (int a = 0; a < k; a++)
    for (int q = 0; q < np; q++) {
      u64 im = 0;
      for (int j = 0; j < k && im < min; j++) im |= 1ULL << perm[q][e[j] ^ e[a]];
      if (im < min) min = im;
    }
  return min;
}

static u64 compatible(u64 m) {
  static uint8_t sum[4096];
  int e[64], k = elements(m, e);
  u64 c = 0;
  memset(sum, 0, sizeof sum);
  for (int i = 0; i < k; i++)
    for (int j = 0; j < i; j++) {
      if (sum[sum_key(e[i], e[j])]) { puts("not Sidon"); exit(1); }
      sum[sum_key(e[i], e[j])] = 1;
    }
  for (int v = 0; v < 64; v++) {
    int ok = !(m >> v & 1);
    for (int j = 0; j < k && ok; j++) ok = !sum[sum_key(e[j], v)];
    if (ok) c |= 1ULL << v;
  }
  return c;
}

static int stabiliser(u64 m) {
  int e[64], k = elements(m, e), st = 0;
  for (int q = 0; q < np; q++)
    for (int i = 0; i < k; i++) {
      int t = perm[q][e[0]] ^ e[i], ok = 1;
      for (int j = 0; j < k && ok; j++) ok = m >> (perm[q][e[j]] ^ t) & 1;
      st += ok;
    }
  return st;
}
static int cmp(const void *a, const void *b) {
  u64 x = *(const u64 *)a, y = *(const u64 *)b;
  return x < y ? -1 : x > y;
}

static u64 *load(const char *name, long *cnt) {
  FILE *f = fopen(name, "rb");
  if (!f) { perror(name); exit(1); }
  fseek(f, 0, SEEK_END);
  *cnt = ftell(f) / 8;
  rewind(f);
  u64 *buf = malloc(8 * *cnt + 8);
  if (fread(buf, 8, *cnt, f) != (size_t)*cnt) exit(1);
  fclose(f);
  return buf;
}

static void classify(int target, const char *in, const char *out) {
  long cnt = 1, k = 0, cap = 1 << 20, u = 0;
  u64 one = 1, *lev = strcmp(in, "-") ? load(in, &cnt) : &one, *res = malloc(8 * cap);
  for (long r = 0; r < cnt; r++)
    for (u64 c = compatible(lev[r]); c; c &= c - 1) {
      u64 m = lev[r] | (c & -c);
      if (__builtin_popcountll(m) + __builtin_popcountll(compatible(m)) < target) continue;
      if (k == cap) res = realloc(res, 8 * (cap *= 2));
      res[k++] = canon(m);
    }
  qsort(res, k, 8, cmp);
  for (long i = 0; i < k; i++) if (!u || res[i] != res[u - 1]) res[u++] = res[i];
  FILE *f = fopen(out, "wb");
  fwrite(res, 8, u, f);
  fclose(f);
  printf("%s: %ld classes from %ld\n", out, u, cnt);
}

static void count(const char *in) {
  long cnt, size = 0;
  long long sets = 0, ext = 0;
  u64 *lev = load(in, &cnt);
  for (long r = 0; r < cnt; r++) {
    long long orbit = 46080 / stabiliser(lev[r]);
    sets += orbit;
    ext += orbit * __builtin_popcountll(compatible(lev[r]));
    size = __builtin_popcountll(lev[r]);
  }
  printf("%s: size %ld, sets %lld, predicted next %lld remainder %lld\n",
         in, size, sets, ext / (size + 1), ext % (size + 1));
}

static int dfs(int k, u64 c) {
  nodes++;
  if (k > best) best = k;
  if (k == T) return 1;
  while (c) {
    if (k + __builtin_popcountll(c) < T) return 0;
    int v = __builtin_ctzll(c);
    u64 nc = 0;
    c &= c - 1;
    for (int j = 0; j < k; j++) used[diff_key(A[j], v)] = used[diff_key(v, A[j])] = 1;
    A[k] = v;
    for (u64 t = c; t; t &= t - 1) {
      int w = __builtin_ctzll(t), ok = 1;
      for (int j = 0; j <= k && ok; j++) ok = !used[diff_key(A[j], w)];
      if (ok) nc |= 1ULL << w;
    }
    int r = dfs(k + 1, nc);
    for (int j = 0; j < k; j++) used[diff_key(A[j], v)] = used[diff_key(v, A[j])] = 0;
    if (r) return 1;
  }
  return 0;
}

static void extend(int K, const char *in) {
  long cnt, found = 0;
  int top = 0;
  u64 *lev = load(in, &cnt);
  for (long r = 0; r < cnt; r++) {
    int e[64], k = elements(lev[r], e);
    memset(used, 0, sizeof used);
    for (int x = 0; x < k; x++) for (int y = 0; y < k; y++) if (x != y) used[diff_key(e[x], e[y])] = 1;
    T = K - k;
    best = 0;
    if (dfs(0, ~0ULL)) {
      found++;
      printf("B =");
      for (int x = 0; x < k; x++) printf(" %d", e[x]);
      printf("; A =");
      for (int x = 0; x < T; x++) printf(" %d", A[x]);
      puts("");
    }
    if (best > top) top = best;
  }
  printf("%s: K=%d, %ld classes, %ld extend, max |A| = %d, %lld nodes\n", in, K, cnt, found, top, nodes);
}

int main(int ac, char **av) {
  make_perms();
  if (ac == 5 && !strcmp(av[1], "classify")) classify(atoi(av[2]), av[3], av[4]);
  else if (ac == 3 && !strcmp(av[1], "count")) count(av[2]);
  else if (ac == 4 && !strcmp(av[1], "extend")) extend(atoi(av[2]), av[3]);
  else { puts("usage: a7 classify TARGET IN OUT | a7 count IN | a7 extend K IN"); return 2; }
  return 0;
}
