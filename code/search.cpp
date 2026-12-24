#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u32;
typedef uint64_t u64;
typedef vector<int> VI;

static u64 rs = 88172645463325252ULL;
static u64 rnd() { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (rs * 0x2545F4914F6CDD1DULL) >> 11; }
static double unif() { return ((rnd() & 0xffffffffffULL) + 1) / 1099511627777.0; }
static double now() {
  static auto t0 = chrono::steady_clock::now();
  return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}

static int n;
static u32 M;

struct Gen {
  VI p; u32 t = 0;
  u32 act(u32 x) const {
    u32 y = 0;
    for (int i = 0; i < n; i++) if (x >> i & 1) y |= 1u << p[i];
    if (y >> n & 1) y = ~y & (M - 1);
    return y ^ t;
  }
};

struct Group {
  vector<Gen> gens; string name;
  VI orb; vector<u32> pts, st; vector<int8_t> use; int norb = 0;
  bool build(int maxorbit) {
    orb.assign(M, -1); pts.clear(); st.clear();
    for (u32 x = 0; x < M; x++) if (orb[x] < 0) {
      size_t b = pts.size(); int id = st.size();
      st.push_back(b); orb[x] = id; pts.push_back(x);
      for (size_t i = b; i < pts.size(); i++) for (auto& g : gens) {
        u32 y = g.act(pts[i]);
        if (orb[y] < 0) { orb[y] = id; pts.push_back(y); }
      }
      if (pts.size() - b > (size_t)maxorbit) return false;
    }
    norb = st.size(); st.push_back(M); use.assign(norb, -1);
    return true;
  }
  double avg() const { return (double)M / norb; }
  int len(int o) const { return st[o + 1] - st[o]; }
  const u32* at(int o) const { return &pts[st[o]]; }
  bool usable(int o) {
    if (use[o] >= 0) return use[o];
    const u32* w = at(o); int s = len(o); bool ok = true;
    for (int i = 1; i < s && ok; i++) for (int j = 1; j < s && ok; j++) if (j != i) {
      u32 v = w[i] ^ w[0], u = w[j] ^ w[0];
      if (!(u & ~v) && orb[v ^ w[j]] == o) ok = false;
    }
    use[o] = ok;
    return ok;
  }
};

struct Table {
  static constexpr u64 E = ~0ULL;
  vector<u64> s; int lg = 0; u64 mask = 0; size_t cnt = 0;
  Table() { init(16); }
  void init(int l) { lg = l; s.assign(1ULL << l, E); mask = (1ULL << l) - 1; cnt = 0; }
  static u64 key(u32 a, u32 b) { return (u64)(a & b) << 32 | (a | b); }
  static u64 key(u64 e) { return key(e >> 32, (u32)e); }
  u64 home(u64 k) const { k ^= k >> 29; return (k * 0x9E3779B97F4A7C15ULL) >> (64 - lg); }
  u64 slot(u64 k) const { u64 i = home(k); while (s[i] != E && key(s[i]) != k) i = (i + 1) & mask; return i; }
  u64 find(u64 k) const { return s[slot(k)]; }
  void put(u64 e) {
    u64 i = slot(key(e));
    if (s[i] != E) { fprintf(stderr, "internal error: duplicate sum\n"); exit(3); }
    s[i] = e; cnt++;
  }
  void insert(u32 a, u32 b) {
    if (cnt * 10 > (mask + 1) * 6) { vector<u64> old; old.swap(s); init(lg + 1); for (u64 e : old) if (e != E) put(e); }
    put((u64)a << 32 | b);
  }
  void erase(u32 a, u32 b) {
    u64 i = slot(key(a, b));
    for (u64 j = (i + 1) & mask; s[j] != E; j = (j + 1) & mask)
      if (((j - home(key(s[j]))) & mask) >= ((j - i) & mask)) { s[i] = s[j]; i = j; }
    s[i] = E; cnt--;
  }
};

struct State {
  Group& G; Table T; VI orbs, pos; vector<char> in; size_t K = 0;
  State(Group& g) : G(g), pos(g.norb, -1), in(M, 0) {}
  template <class F> void pairs(int o, F f) {
    const u32* w = G.at(o); int s = G.len(o);
    for (int P : orbs) for (int j = 0; j < G.len(P); j++) for (int i = 0; i < s; i++) f(w[i], G.at(P)[j]);
    for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) f(w[i], w[j]);
  }
  void mark(int o, char v) { for (int i = 0; i < G.len(o); i++) in[G.at(o)[i]] = v; }
  void insert(int o) {
    pairs(o, [&](u32 a, u32 b) { T.insert(a, b); });
    pos[o] = orbs.size(); orbs.push_back(o); mark(o, 1); K += G.len(o);
  }
  void remove(int o) {
    int p = pos[o]; pos[orbs.back()] = p; orbs[p] = orbs.back(); orbs.pop_back(); pos[o] = -1;
    mark(o, 0); K -= G.len(o);
    pairs(o, [&](u32 a, u32 b) { T.erase(a, b); });
  }
};

static VI anneal(Group& G, double secs, size_t& bestK) {
  State S(G); VI best; bestK = 0;
  double start = now(), T0 = 0.35 * G.avg(), T1 = 0.07 * G.avg(), T = T0;
  VI mark(G.norb, 0), cnt(G.norb, 0), evict; vector<u32> U; vector<array<int, 3>> C;
  int tick = 0;
  for (long it = 0;; it++) {
    if (!(it & 63)) { double f = (now() - start) / secs; if (f >= 1) break; T = T0 + (T1 - T0) * f; }
    int o = rnd() % G.norb;
    if (S.pos[o] >= 0 || !G.usable(o)) continue;
    const u32* w = G.at(o); int sz = G.len(o); u32 a0 = w[0];
    double lim = sz - T * log(unif()), loss = 0;
    size_t cap = 40 + 3 * (size_t)lim;
    U.clear(); for (int k = 1; k < sz; k++) U.push_back(w[k] ^ a0);
    tick++; C.clear(); evict.clear(); bool reject = false;
    int no = S.orbs.size(), off = no ? rnd() % no : 0;
    for (int r = 0; r < no && !reject; r++) {
      int P = S.orbs[(r + off) % no], lp = G.len(P); const u32* q = G.at(P); bool forced = false;
      for (int j = 0; j < lp && !forced; j++) {
        u32 b = q[j], v = b ^ a0; u64 e = S.T.find(Table::key(a0, b));
        if (e != Table::E) {
          int x = G.orb[e >> 32], y = G.orb[(u32)e];
          if (x == P && y == P) { forced = true; break; }
          C.push_back({P, x, y});
        }
        for (u32 u : U) {
          if ((u & ~v) && (v & ~u)) continue;
          u32 c = u ^ b; int x = G.orb[c];
          if (x == o || (S.in[c] && x == P)) { forced = true; break; }
          if (S.in[c]) C.push_back({P, x, x});
        }
      }
      if (forced) { mark[P] = tick; evict.push_back(P); loss += lp; }
      reject = loss > lim || C.size() > cap;
    }
    auto prune = [&] {
      C.erase(remove_if(C.begin(), C.end(), [&](const array<int, 3>& t) {
        return mark[t[0]] == tick || mark[t[1]] == tick || mark[t[2]] == tick; }), C.end());
    };
    prune();
    while (!C.empty() && !reject) {
      for (auto& t : C) { cnt[t[0]]++; if (t[1] != t[0]) cnt[t[1]]++; if (t[2] != t[1] && t[2] != t[0]) cnt[t [2]]++; }
      double bv = -1; int bo = -1;
      for (auto& t : C) for (int x : t) {
        double val = cnt[x] * (1 + 0.3 * unif()) / G.len(x);
        if (val > bv) { bv = val; bo = x; }
      }
      for (auto& t : C) for (int x : t) cnt[x] = 0;
      mark[bo] = tick; evict.push_back(bo); loss += G.len(bo);
      reject = loss > lim;
      prune();
    }
    if (reject) continue;
    for (int x : evict) S.remove(x);
    S.insert(o);
    if (S.K > bestK) { bestK = S.K; best = S.orbs; }
  }
  return best;
}

static void report(const Group& G, const VI& orbs) {
  vector<u32> S, reps; vector<u64> k;
  for (int o : orbs) { reps.push_back(G.at(o)[0]); S.insert(S.end(), G.at(o), G.at(o) + G.len(o)); }
  sort(S.begin(), S.end()); sort(reps.begin(), reps.end());
  for (size_t a = 0; a < S.size(); a++) for (size_t b = a + 1; b < S.size(); b++) k.push_back(Table::key(S[a], S[b]));
  sort(k.begin(), k.end());
  if (adjacent_find(k.begin(), k.end()) != k.end()) { fprintf(stderr, "internal error: not Sidon\n"); exit(1); }
  printf("group: %s\nrepresentatives:", G.name.c_str());
  for (u32 x : reps) printf(" %u", x);
  printf("\nn = %d, size %zu\n", n, S.size());
  for (size_t i = 0; i < S.size(); i++) printf("%s%u", i ? ", " : "", S[i]);
  puts("\n"); fflush(stdout);
}

static Group parse(const string& spec) {
  Group G; G.name = spec; stringstream ss(spec); string part, tok;
  while (getline(ss, part, ';')) {
    stringstream s2(part); Gen g;
    while (s2 >> tok) { if (tok.rfind("t=", 0) == 0) g.t = stoul(tok.substr(2)) & (M - 1); else g.p.push_back(stoi(tok)); }
    VI c = g.p; sort(c.begin(), c.end());
    bool ok = (int)c.size() == n + 1;
    for (int i = 0; ok && i <= n; i++) ok = c[i] == i;
    if (!ok) { fprintf(stderr, "bad permutation\n"); exit(2); }
    G.gens.push_back(g);
  }
  return G;
}

static Group random_group(int maxorbit, double minavg) {
  for (;;) {
    Group G; VI cyc, st, id(n + 1); int left = n + 1, off = 0; bool equal = rnd() % 3 == 0;
    while (left) {
      int k = 1 + rnd() % left;
      if (equal && !cyc.empty() && left >= cyc.back() && rnd() % 4) k = cyc.back();
      cyc.push_back(k); left -= k;
    }
    sort(cyc.rbegin(), cyc.rend());
    if (cyc[0] == 1) continue;
    iota(id.begin(), id.end(), 0);
    Gen g{id, 0};
    for (int k : cyc) { st.push_back(off); for (int j = 0; j < k; j++) g.p[off + j] = off + (j + 1) % k; off += k; }
    if (rnd() % 3 == 0) g.t = rnd() & (M - 1);
    G.gens.push_back(g);
    for (int e = rnd() % 3; e > 0; e--) {
      int a = 1 + rnd() % cyc[0]; Gen h{id, 0}; bool ok = true;
      VI to(cyc.size()); iota(to.begin(), to.end(), 0);
      if (rnd() & 1) for (size_t i = 0; i + 1 < cyc.size(); i++) if (cyc[i] == cyc[i + 1] && (rnd() & 1)) swap(to[i], to[i + 1]);
      for (size_t c = 0; c < cyc.size() && ok; c++) {
        int k = cyc[c], b = rnd() % k; ok = __gcd(a, k) == 1;
        for (int j = 0; j < k && ok; j++) h.p[st[c] + j] = st[to[c]] + (a * j + b) % k;
      }
      if (!ok) continue;
      if (rnd() % 4 == 0) h.t = rnd() & (M - 1);
      G.gens.push_back(h);
    }
    if (!G.build(maxorbit) || G.avg() < minavg) continue;
    for (auto& h : G.gens) {
      if (!G.name.empty()) G.name += " ; ";
      for (int x : h.p) G.name += to_string(x) + " ";
      G.name += "t=" + to_string(h.t);
    }
    return G;
  }
}

int main(int argc, char** argv) {
  if (argc < 6 || (string(argv[4]) == "random" && argc < 7)) {
    fprintf(stderr, "usage: search n seconds seed restarts \"generators\"\n       search n seconds seed random maxorbit minavg\n");
    return 2;
  }
  n = atoi(argv[1]); double TL = atof(argv[2]); M = 1u << n;
  if (n < 2 || n > 24) return 2;
  rs ^= (u64)atoll(argv[3]) * 0x9E3779B97F4A7C15ULL;
  for (int i = 0; i < 30; i++) rnd();
  now(); size_t record = 0, k;
  auto run = [&](Group& G, double secs) { VI b = anneal(G, secs, k); if (k > record) { record = k; report(G, b); } return k; };
  if (string(argv[4]) != "random") {
    Group G = parse(argv[5]); G.build(M);
    fprintf(stderr, "orbits=%d avg=%.1f\n", G.norb, G.avg());
    for (int r = 0, R = atoi(argv[4]); r < R; r++) fprintf(stderr, "restart %zu\n", run(G, (TL - now()) / (R - r)));
    return 0;
  }
  vector<pair<size_t, Group>> pool;
  auto better = [](const pair<size_t, Group>& a, const pair<size_t, Group>& b) { return a.first > b.first; };
  double slice = n <= 9 ? 0.15 : n <= 11 ? 0.35 : 0.7;
  while (now() < 0.55 * TL) {
    Group G = random_group(atoi(argv[5]), max(1.8, atof(argv[6])));
    size_t s = run(G, slice); pool.push_back({s, G});
    stable_sort(pool.begin(), pool.end(), better);
    if (pool.size() > 12) pool.pop_back();
  }
  for (size_t i = 0; i < pool.size(); i++) run(pool[i].second, (TL - now()) / (pool.size() - i));
}
