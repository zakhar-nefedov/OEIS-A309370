/-!
# A Sidon subset of {0,1}^10 of size 67  (OEIS A309370: a(10) ≥ 67)

A vector in {0,1}^10 is encoded by a natural number x < 2^10; its i-th coordinate is
`bit x i`. Vectors are added coordinatewise as integers.
Only core Lean 4 is used (no Mathlib).
-/

/-- The 67 vectors, as integers whose binary digits are the coordinates. -/
def S : List Nat := [1, 841, 478, 755, 558, 236, 692, 528, 549, 732, 593, 258, 963, 931, 250, 262, 737, 618, 134, 570, 542, 383, 96, 394, 876, 240, 909, 253, 882, 315, 329, 195, 615, 482, 465, 682, 489, 476, 912, 409, 779, 167, 966, 41, 304, 924, 84, 356, 662, 951, 173, 583, 892, 557, 91, 296, 653, 958, 263, 219, 311, 53, 197, 953, 718, 891, 18]

/-- Coordinate `i` of the vector encoded by `x`. -/
def bit (x i : Nat) : Nat := if x.testBit i then 1 else 0

/-! ## Computable certificate -/

/-- The pair sum a + b is determined by (a AND b, a OR b); pack these into one number. -/
def key (a b : Nat) : Nat := (a &&& b) * 1024 + (a ||| b)

/-- All pairs (a, b) of elements of S with a < b. -/
def pairs : List (Nat × Nat) :=
  S.flatMap fun a => (S.filter (fun b => decide (a < b))).map fun b => (a, b)

/-- Linear-time distinctness check using a bitmask `m` of keys already seen. -/
def fresh : List Nat → Nat → Bool
  | [], _ => true
  | k :: ks, m => !(m.testBit k) && fresh ks (m ||| 2 ^ k)

theorem S_bound : ∀ x ∈ S, x < 2 ^ 10 := by decide +kernel

theorem S_length : S.length = 67 := by decide +kernel

theorem S_nodup : S.Nodup := by decide +kernel

theorem certificate : fresh (pairs.map fun p => key p.1 p.2) 0 = true := by decide +kernel

/-! ## Soundness of the check -/

theorem fresh_sound : ∀ (l : List Nat) (m : Nat), fresh l m = true →
    l.Nodup ∧ ∀ k ∈ l, m.testBit k = false := by
  intro l
  induction l with
  | nil => intro m _; exact ⟨List.nodup_nil, by simp⟩
  | cons k ks ih =>
    intro m h
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hk, hrest⟩ := h
    obtain ⟨hnd, hall⟩ := ih _ hrest
    refine ⟨List.nodup_cons.2 ⟨?_, hnd⟩, ?_⟩
    · intro hmem
      have := hall k hmem
      simp [Nat.testBit_or, Nat.testBit_two_pow_self] at this
    · intro j hj
      cases hj with
      | head => exact hk
      | tail _ hj' =>
        have := hall j hj'
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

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
  have hnd := (fresh_sound _ 0 certificate).1
  have := inj_of_nodup_map (fun p : Nat × Nat => key p.1 p.2) pairs hnd
    (x, y) (mem_pairs x y hx hy hxy) (u, v) (mem_pairs u v hu hv huv) hk
  simp only [Prod.mk.injEq] at this
  exact this

/-! ## From coordinatewise sums to AND / OR -/

theorem testBit_high (x i : Nat) (hx : x < 2 ^ 10) (hi : ¬ i < 10) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

theorem and_or_of_sum (a b c d : Nat) (ha : a < 2 ^ 10) (hb : b < 2 ^ 10)
    (hc : c < 2 ^ 10) (hd : d < 2 ^ 10)
    (h : ∀ i < 10, bit a i + bit b i = bit c i + bit d i) :
    a &&& b = c &&& d ∧ a ||| b = c ||| d := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
  all_goals
    by_cases hi : i < 10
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
    (∀ i < 10, bit a i + bit b i = bit c i + bit d i) →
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

/-- Main result: {0,1}^10 contains a Sidon set of size 67. -/
theorem a10_ge_67 : ∃ T : List Nat, T.length = 67 ∧ T.Nodup ∧ (∀ x ∈ T, x < 2 ^ 10) ∧
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      (∀ i < 10, bit a i + bit b i = bit c i + bit d i) → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  ⟨S, S_length, S_nodup, S_bound, S_sidon⟩

#print axioms a10_ge_67
