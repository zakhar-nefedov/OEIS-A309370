/-!
# A Sidon subset of {0,1}^11 of size 99 (OEIS A309370: a(11) ≥ 99)

A vector in {0,1}^11 is encoded by a natural number x < 2^11; its i-th coordinate is
`bit x i`. Vectors are added coordinatewise as integers.
Only core Lean 4 is used (no Mathlib).
-/

/-- The 99 vectors, as integers whose binary digits are the coordinates. -/
def S : List Nat := [
  1074, 764, 1294, 1024, 24, 429, 772, 193, 213, 1627, 867, 742, 1688, 984, 1966, 1831, 1300,
  375, 1603, 719, 505, 1055, 1848, 2047, 1276, 31, 1159, 1523, 790, 1572, 492, 1932, 677,
  1456, 552, 935, 693, 878, 425, 1736, 858, 1341, 1939, 446, 122, 1329, 905, 1646, 234, 112,
  850, 1698, 1785, 1359, 395, 1564, 1380, 1162, 861, 1207, 468, 362, 726, 1916, 1107, 613,
  1991, 1081, 587, 1794, 6, 1356, 1478, 12, 1694, 818, 333, 1497, 666, 724, 1857, 3, 1545,
  1093, 979, 17, 1232, 309, 557, 945, 1649, 1190, 1128, 1251, 363, 699, 182, 1409, 386]

/-- Coordinate `i` of the vector encoded by `x`. -/
def bit (x i : Nat) : Nat := if x.testBit i then 1 else 0

/-! ## Computable certificate -/

/-- The pair sum a + b is determined by (a AND b, a OR b); pack these into one number. -/
def key (a b : Nat) : Nat := (a &&& b) * 2048 + (a ||| b)

/-- All pairs (a, b) of elements of S with a < b. -/
def pairs : List (Nat × Nat) :=
  S.flatMap fun a => (S.filter (fun b => decide (a < b))).map fun b => (a, b)

/-- Binary search tree of keys already seen. -/
inductive T where
  | leaf : T
  | node : T → Nat → T → T

/-- Search for `x` along the path an insertion of `x` would take. -/
def T.contains : T → Nat → Bool
  | .leaf, _ => false
  | .node l k r, x => if x = k then true else if x < k then l.contains x else r.contains x

/-- Insert `x` as a new leaf (no rebalancing). -/
def T.insert : T → Nat → T
  | .leaf, x => .node .leaf x .leaf
  | .node l k r, x => if x < k then .node (l.insert x) k r else .node l k (r.insert x)

/-- Distinctness check: each key must be absent from the tree of earlier keys. -/
def check : List Nat → T → Bool
  | [], _ => true
  | k :: ks, t => !(t.contains k) && check ks (t.insert k)

theorem S_bound : ∀ x ∈ S, x < 2 ^ 11 := by decide +kernel
theorem S_length : S.length = 99 := by decide +kernel
theorem S_nodup : S.Nodup := by decide +kernel

/-! The keys are split by residue mod 8 so each kernel check stays small in memory. -/

/-- The pairs whose key is `r` mod 8. -/
def chunk (r : Nat) : List (Nat × Nat) :=
  pairs.filter fun p => decide (key p.1 p.2 % 8 = r)

theorem cert0 : check ((chunk 0).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert1 : check ((chunk 1).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert2 : check ((chunk 2).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert3 : check ((chunk 3).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert4 : check ((chunk 4).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert5 : check ((chunk 5).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert6 : check ((chunk 6).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert7 : check ((chunk 7).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel

theorem certificate (r : Nat) (h : r < 8) :
    check ((chunk r).map fun p => key p.1 p.2) .leaf = true := by
  match r, h with
  | 0, _ => exact cert0
  | 1, _ => exact cert1
  | 2, _ => exact cert2
  | 3, _ => exact cert3
  | 4, _ => exact cert4
  | 5, _ => exact cert5
  | 6, _ => exact cert6
  | 7, _ => exact cert7
  | _ + 8, h => exact absurd h (by omega)

/-! ## Soundness of the check -/

/-- Insertion adds exactly the inserted key; no search-tree invariant is needed. -/
theorem contains_insert (t : T) (k x : Nat) :
    (t.insert k).contains x = (decide (x = k) || t.contains x) := by
  induction t with
  | leaf => by_cases h : x = k <;> simp [T.insert, T.contains, h]
  | node l k' r ihl ihr =>
    by_cases hk : k < k'
    · simp only [T.insert, hk, ite_true, T.contains, ihl]
      by_cases h1 : x = k' <;> by_cases h2 : x < k' <;> by_cases h3 : x = k <;>
        simp [h1, h2, h3] <;> omega
    · simp only [T.insert, hk, ite_false, T.contains, ihr]
      by_cases h1 : x = k' <;> by_cases h2 : x < k' <;> by_cases h3 : x = k <;>
        simp [h1, h2, h3] <;> omega

theorem check_sound : ∀ (l : List Nat) (t : T), check l t = true →
    l.Nodup ∧ ∀ k ∈ l, t.contains k = false := by
  intro l
  induction l with
  | nil => intro t _; exact ⟨List.nodup_nil, by simp⟩
  | cons k ks ih =>
    intro t h
    simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hk, hrest⟩ := h
    obtain ⟨hnd, hall⟩ := ih _ hrest
    refine ⟨List.nodup_cons.2 ⟨?_, hnd⟩, ?_⟩
    · intro hmem
      have := hall k hmem
      simp [contains_insert] at this
    · intro j hj
      cases hj with
      | head => exact hk
      | tail _ hj' =>
        have := hall j hj'
        simp only [contains_insert, Bool.or_eq_false_iff] at this
        exact this.2

theorem inj_of_nodup_map {α β} (f : α → β) : ∀ (l : List α), (l.map f).Nodup →
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  intro l
  induction l with
  | nil => intro _ x hx; cases hx
  | cons a t ih =>
    intro hnd x hx y hy hxy
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hna, hnd⟩ := hnd
    cases hx with
    | head =>
      cases hy with
      | head => rfl
      | tail _ hy => exact absurd (hxy ▸ List.mem_map_of_mem hy) hna
    | tail _ hx =>
      cases hy with
      | head => exact absurd (hxy ▸ List.mem_map_of_mem hx) hna
      | tail _ hy => exact ih hnd x hx y hy hxy

theorem mem_pairs (a b : Nat) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) : (a, b) ∈ pairs := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩

theorem key_comm (a b : Nat) : key a b = key b a := by
  simp [key, Nat.and_comm, Nat.or_comm]

theorem pairs_inj (x y u v : Nat) (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hxy : x < y) (huv : u < v) (hk : key x y = key u v) : x = u ∧ y = v := by
  have hnd := (check_sound _ .leaf (certificate (key x y % 8) (Nat.mod_lt _ (by decide)))).1
  have h1 : (x, y) ∈ chunk (key x y % 8) :=
    List.mem_filter.2 ⟨mem_pairs x y hx hy hxy, decide_eq_true rfl⟩
  have h2 : (u, v) ∈ chunk (key x y % 8) :=
    List.mem_filter.2 ⟨mem_pairs u v hu hv huv, decide_eq_true (by rw [hk])⟩
  have := inj_of_nodup_map (fun p : Nat × Nat => key p.1 p.2) _ hnd (x, y) h1 (u, v) h2 hk
  simp only [Prod.mk.injEq] at this
  exact this

/-! ## From coordinatewise sums to AND / OR -/

theorem testBit_high (x i : Nat) (hx : x < 2 ^ 11) (hi : ¬ i < 11) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

theorem and_or_of_sum (a b c d : Nat) (ha : a < 2 ^ 11) (hb : b < 2 ^ 11)
    (hc : c < 2 ^ 11) (hd : d < 2 ^ 11)
    (h : ∀ i < 11, bit a i + bit b i = bit c i + bit d i) :
    a &&& b = c &&& d ∧ a ||| b = c ||| d := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
  all_goals
    by_cases hi : i < 11
    · have := h i hi
      revert this
      simp only [bit, Nat.testBit_and, Nat.testBit_or]
      cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;>
        decide
    · simp [Nat.testBit_and, Nat.testBit_or, testBit_high _ _ ha hi, testBit_high _ _ hb hi,
        testBit_high _ _ hc hi, testBit_high _ _ hd hi]

theorem eq_of_and_eq_or (c d : Nat) (h : c &&& d = c ||| d) : c = d := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_or] at this
  cases hc : c.testBit i <;> cases hd : d.testBit i <;> simp_all

/-! ## Main theorem -/

/-- **S is a Sidon set**: if a + b = c + d coordinatewise (as integers) with
a, b, c, d ∈ S, then {a, b} = {c, d}. -/
theorem S_sidon : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    (∀ i < 11, bit a i + bit b i = bit c i + bit d i) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  intro a ha b hb c hc d hd h
  obtain ⟨hand, hor⟩ :=
    and_or_of_sum a b c d (S_bound a ha) (S_bound b hb) (S_bound c hc) (S_bound d hd) h
  have hk : key a b = key c d := by simp [key, hand, hor]
  by_cases hab : a = b
  · subst hab
    have hcd : c = d := eq_of_and_eq_or c d (by rw [← hand, ← hor, Nat.and_self, Nat.or_self])
    subst hcd
    have : a = c := by rw [← Nat.and_self a, ← Nat.and_self c]; exact hand
    left; exact ⟨this, this⟩
  · have hcd : c ≠ d := by
      intro hcd; subst hcd
      exact hab (eq_of_and_eq_or a b (by rw [hand, hor, Nat.and_self, Nat.or_self]))
    rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hcd with h2 | h2
    · have := pairs_inj a b c d ha hb hc hd h1 h2 hk; omega
    · have := pairs_inj a b d c ha hb hd hc h1 h2 (by rw [hk, key_comm]); omega
    · have := pairs_inj b a c d hb ha hc hd h1 h2 (by rw [key_comm, hk]); omega
    · have := pairs_inj b a d c hb ha hd hc h1 h2 (by rw [key_comm, hk, key_comm]); omega

/-- Main result: {0,1}^11 contains a Sidon set of size 99. -/
theorem a11_ge_99 : ∃ T : List Nat, T.length = 99 ∧ T.Nodup ∧ (∀ x ∈ T, x < 2 ^ 11) ∧
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      (∀ i < 11, bit a i + bit b i = bit c i + bit d i) → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  ⟨S, S_length, S_nodup, S_bound, S_sidon⟩

#print axioms a11_ge_99
