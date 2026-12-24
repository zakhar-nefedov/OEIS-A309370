/* Section 5.4, "Brute force": count the Sidon sets of size TARGET in {0,1}^6 that contain 0,
   without symmetry reduction. Sets are built in increasing order; a branch is cut when its size
   plus the number of remaining compatible points is below TARGET.
   Usage: ./count15 [TARGET]   (default 15). Also reports whether any set of size TARGET+1 exists. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t u64;
static int S[64], TARGET = 15;
static uint8_t used[4096];
static long long count[66], nodes;
static inline int key(int a, int b) { return (a & b) << 6 | (a | b); }
static void dfs(int k, u64 cand) {
  nodes++;
  count[k]++;
  while (cand) {
    if (k + __builtin_popcountll(cand) < TARGET) return;
    int v = __builtin_ctzll(cand);
    cand &= cand - 1;
    for (int j = 0; j < k; j++) used[key(S[j], v)] = 1;
    S[k] = v;
    u64 nc = 0;
    for (u64 t = cand; t; t &= t - 1) {
      int w = __builtin_ctzll(t), ok = 1;
      for (int j = 0; j <= k && ok; j++) ok = !used[key(S[j], w)];
      if (ok) nc |= 1ULL << w;
    }
    dfs(k + 1, nc);
    for (int j = 0; j < k; j++) used[key(S[j], v)] = 0;
  }
}
int main(int argc, char **argv) {
  if (argc > 1) TARGET = atoi(argv[1]);
  S[0] = 0;
  dfs(1, ~1ULL);  /* every nonzero point is compatible with {0} */
  printf("Sidon %d-sets in {0,1}^6 containing 0: %lld\n", TARGET, count[TARGET]);
  printf("Sidon %d-sets in {0,1}^6 containing 0: %lld\n", TARGET + 1, count[TARGET + 1]);
  printf("search nodes: %lld\n", nodes);
  return 0;
}
