/-!
# A Sidon subset of {0,1}^13 of size 186 (OEIS A309370: a(13) ≥ 186)

A vector in {0,1}^13 is encoded by a natural number x < 2^13; its i-th coordinate is
`bit x i`. Vectors are added coordinatewise as integers.
Only core Lean 4 is used (no Mathlib).
-/

/-- The 186 vectors, as integers whose binary digits are the coordinates. -/
def S : List Nat := [
  979, 4926, 147, 7452, 4104, 1436, 4452, 665, 893, 6701, 4589, 6083, 3040, 1089, 2700, 4370,
  6351, 3690, 3571, 5575, 5062, 2821, 6730, 6476, 5296, 5514, 4189, 785, 806, 6815, 5163, 622,
  7295, 4674, 6567, 2352, 5459, 4376, 5334, 3570, 5923, 4325, 6196, 7826, 21, 5131, 1925, 2589,
  1655, 2457, 3648, 6993, 6497, 2872, 6458, 8016, 8000, 4024, 3438, 5185, 2859, 3766, 6959,
  5721, 3112, 2387, 5012, 4450, 7597, 7302, 2155, 5981, 234, 7734, 3227, 376, 5577, 5282, 4606,
  1786, 6863, 2893, 6395, 1369, 397, 8072, 7715, 3361, 5678, 4537, 5685, 1226, 5861, 4289, 2033,
  224, 6788, 1702, 5006, 7384, 6223, 3757, 4874, 2890, 7945, 7647, 6337, 7245, 2128, 619, 7893,
  2737, 3068, 7796, 6, 2919, 4151, 3478, 4847, 7531, 2295, 1893, 5518, 2025, 5783, 2710, 232,
  1136, 7974, 1391, 2631, 7059, 172, 1720, 7856, 1869, 523, 4184, 3779, 3255, 1803, 3745, 7900,
  428, 1550, 5429, 3924, 5718, 5045, 3450, 386, 6517, 7421, 2545, 6292, 6883, 3336, 3166, 2191,
  6612, 3808, 7034, 1045, 3460, 8162, 6423, 4595, 5567, 5793, 960, 5051, 3770, 3635, 6824, 2050,
  8075, 729, 1334, 4786, 6249, 6011, 5248, 941, 1503, 1796, 1022]

/-- Coordinate `i` of the vector encoded by `x`. -/
def bit (x i : Nat) : Nat := if x.testBit i then 1 else 0

/-! ## Computable certificate -/

/-- The pair sum a + b is determined by (a AND b, a OR b); pack these into one number. -/
def key (a b : Nat) : Nat := (a &&& b) * 8192 + (a ||| b)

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

theorem S_bound : ∀ x ∈ S, x < 2 ^ 13 := by decide +kernel
theorem S_length : S.length = 186 := by decide +kernel
theorem S_nodup : S.Nodup := by decide +kernel
/-! The keys are split by residue mod 16 so each kernel check stays small in memory. -/

/-- The pairs whose key is `r` mod 16. -/
def chunk (r : Nat) : List (Nat × Nat) :=
  pairs.filter fun p => decide (key p.1 p.2 % 16 = r)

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
theorem cert8 : check ((chunk 8).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert9 : check ((chunk 9).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert10 : check ((chunk 10).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert11 : check ((chunk 11).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert12 : check ((chunk 12).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert13 : check ((chunk 13).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert14 : check ((chunk 14).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel
theorem cert15 : check ((chunk 15).map fun p => key p.1 p.2) .leaf = true := by
  decide +kernel

theorem certificate (r : Nat) (h : r < 16) :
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
  | 8, _ => exact cert8
  | 9, _ => exact cert9
  | 10, _ => exact cert10
  | 11, _ => exact cert11
  | 12, _ => exact cert12
  | 13, _ => exact cert13
  | 14, _ => exact cert14
  | 15, _ => exact cert15
  | _ + 16, h => exact absurd h (by omega)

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
  have hnd := (check_sound _ .leaf (certificate (key x y % 16) (Nat.mod_lt _ (by decide)))).1
  have h1 : (x, y) ∈ chunk (key x y % 16) :=
    List.mem_filter.2 ⟨mem_pairs x y hx hy hxy, decide_eq_true rfl⟩
  have h2 : (u, v) ∈ chunk (key x y % 16) :=
    List.mem_filter.2 ⟨mem_pairs u v hu hv huv, decide_eq_true (by rw [hk])⟩
  have := inj_of_nodup_map (fun p : Nat × Nat => key p.1 p.2) _ hnd (x, y) h1 (u, v) h2 hk
  simp only [Prod.mk.injEq] at this
  exact this

/-! ## From coordinatewise sums to AND / OR -/

theorem testBit_high (x i : Nat) (hx : x < 2 ^ 13) (hi : ¬ i < 13) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

theorem and_or_of_sum (a b c d : Nat) (ha : a < 2 ^ 13) (hb : b < 2 ^ 13)
    (hc : c < 2 ^ 13) (hd : d < 2 ^ 13)
    (h : ∀ i < 13, bit a i + bit b i = bit c i + bit d i) :
    a &&& b = c &&& d ∧ a ||| b = c ||| d := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
  all_goals
    by_cases hi : i < 13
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
    (∀ i < 13, bit a i + bit b i = bit c i + bit d i) →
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

/-- Main result: {0,1}^13 contains a Sidon set of size 186. -/
theorem a13_ge_186 : ∃ T : List Nat, T.length = 186 ∧ T.Nodup ∧ (∀ x ∈ T, x < 2 ^ 13) ∧
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      (∀ i < 13, bit a i + bit b i = bit c i + bit d i) → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  ⟨S, S_length, S_nodup, S_bound, S_sidon⟩

#print axioms a13_ge_186
