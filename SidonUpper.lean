/-!
# Upper bounds for Sidon subsets of {0,1}^n (OEIS A309370)

For n = 2..13 we prove `a(n) ≤ b` with
  b = 3, 5, 7, 12, 17, 25, 38, 59, 91, 146, 215, 316.

Method (a Delsarte-type linear programming bound):
* Delsarte inequalities: for every k, Σ_{x,y ∈ S} K_k(|x ⊕ y|) ≥ 0, since the left side is a
  sum of squares of character sums. Here K_k(|u|) is computed as the k-th coefficient of
  Π_{i<n} (1 + (-1)^{u_i} t), so no closed form for Krawtchouk polynomials is needed.
* Sidon caps: for u ≠ 0, the number of ordered pairs (x, y) ∈ S² with x ⊕ y = u is at most
  2^{|u|} (distinct differences) and at most 2 · 2^{n-|u|} (distinct sums).
* A certificate P = Σ c_k K_k with c_k ≥ 0 and a constant λ such that
  λ K² + Σ_u max(0, P(u) - λ) · cap(u) < 0 rules out a Sidon set of size K.

Only core Lean 4 is used (no Mathlib); all numerical checks use `decide +kernel`.
-/

/-! ## Finite sums over lists -/

def lsum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + lsum l f

section
variable {α β : Type}

theorem lsum_nil (f : α → Int) : lsum [] f = 0 := rfl
theorem lsum_cons (a : α) (l : List α) (f : α → Int) : lsum (a :: l) f = f a + lsum l f := rfl

theorem lsum_congr (l : List α) (f g : α → Int) (h : ∀ a ∈ l, f a = g a) : lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [lsum_cons, lsum_cons, h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem lsum_zero (l : List α) : lsum l (fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [lsum_cons, ih]; rfl

theorem lsum_append (l₁ l₂ : List α) (f : α → Int) : lsum (l₁ ++ l₂) f = lsum l₁ f + lsum l₂ f := by
  induction l₁ with
  | nil => simp [lsum_nil]
  | cons a t ih => rw [List.cons_append, lsum_cons, lsum_cons, ih, Int.add_assoc]

theorem lsum_map (l : List β) (g : β → α) (f : α → Int) : lsum (l.map g) f = lsum l (fun b => f (g b)) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, lsum_cons, lsum_cons, ih]

theorem lsum_add (l : List α) (f g : α → Int) : lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [lsum_cons, lsum_cons, lsum_cons, ih]; omega

theorem lsum_mul_left (l : List α) (c : Int) (f : α → Int) : lsum l (fun a => c * f a) = c * lsum l f := by
  induction l with
  | nil => simp [lsum_nil]
  | cons a t ih => rw [lsum_cons, lsum_cons, ih, Int.mul_add]

theorem lsum_mul_right (l : List α) (c : Int) (f : α → Int) : lsum l (fun a => f a * c) = lsum l f * c := by
  rw [Int.mul_comm, ← lsum_mul_left]; exact lsum_congr _ _ _ (fun _ _ => Int.mul_comm _ _)

theorem lsum_const (l : List α) (c : Int) : lsum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [lsum_nil]
  | cons a t ih => rw [lsum_cons, ih, List.length_cons, Int.natCast_add, Int.add_mul]; simp; omega

theorem lsum_le (l : List α) (f g : α → Int) (h : ∀ a ∈ l, f a ≤ g a) : lsum l f ≤ lsum l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a t ih =>
    rw [lsum_cons, lsum_cons]
    exact Int.add_le_add (h a (List.mem_cons_self ..)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem lsum_nonneg (l : List α) (f : α → Int) (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ lsum l f := by
  have := lsum_le l (fun _ => 0) f h; rwa [lsum_zero] at this

theorem lsum_swap (l : List α) (m : List β) (f : α → β → Int) :
    lsum l (fun a => lsum m (fun b => f a b)) = lsum m (fun b => lsum l (fun a => f a b)) := by
  induction l with
  | nil => rw [lsum_nil]; exact (lsum_zero m).symm
  | cons a t ih => rw [lsum_cons, ih, ← lsum_add]; rfl

/-- Counting with indicators. -/
theorem lsum_ind_filter (l : List α) (p : α → Bool) :
    lsum l (fun a => if p a then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [lsum_cons, ih, List.filter_cons]
    cases p a <;> simp; omega
end

theorem sq_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

/-! ## Delsarte inequalities via sums of squares -/

/-- The kernel `(x, y) ↦ Σ_{f ∈ F} f x · f y`. -/
def kF (F : List (Nat → Int)) (x y : Nat) : Int := lsum F (fun f => f x * f y)

theorem kF_sum_nonneg (F : List (Nat → Int)) (S : List Nat) :
    0 ≤ lsum S (fun x => lsum S (fun y => kF F x y)) := by
  unfold kF
  have h1 : (lsum S fun x => lsum S fun y => lsum F fun f => f x * f y)
      = lsum S (fun x => lsum F (fun f => lsum S fun y => f x * f y)) :=
    lsum_congr _ _ _ (fun x _ => lsum_swap S F (fun y f => f x * f y))
  rw [h1, lsum_swap]
  apply lsum_nonneg
  intro f _
  have h2 : (lsum S fun x => lsum S fun y => f x * f y) = lsum S f * lsum S f := by
    rw [← lsum_mul_right]
    exact lsum_congr _ _ _ (fun x _ => lsum_mul_left S (f x) f)
  rw [h2]; exact sq_nonneg' _

/-- Coordinate character: `(-1)^{x_i}`. -/
def sg (i x : Nat) : Int := if x.testBit i then -1 else 1
/-- `(-1)^{u_i}`. -/
def vv (u i : Nat) : Int := if u.testBit i then -1 else 1

theorem sg_mul (i x y : Nat) : sg i x * sg i y = vv (x ^^^ y) i := by
  unfold sg vv; rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> rfl

/-- Multiply a polynomial (coefficient list) by `1 + a t`. -/
def step (a : Int) : Int → List Int → List Int
  | p, [] => [a * p]
  | p, c :: cs => (c + a * p) :: step a c cs

theorem step_getD (a p : Int) (cs : List Int) (k : Nat) :
    (step a p cs).getD k 0 = cs.getD k 0 + a * (p :: cs).getD k 0 := by
  induction cs generalizing p k with
  | nil => cases k <;> simp [step]
  | cons c cs ih =>
    cases k with
    | zero => simp [step]
    | succ k => simp only [step, List.getD_cons_succ]; exact ih c k

/-- Coefficients of `Π_{i<m} (1 + (-1)^{u_i} t)`; the `k`-th is the Krawtchouk value `K_k(|u|)`. -/
def Ev (u : Nat) : Nat → List Int
  | 0 => [1]
  | i + 1 => step (vv u i) 0 (Ev u i)

def ee (u i k : Nat) : Int := (Ev u i).getD k 0

/-- Feature lists: all products of `k` distinct coordinate characters among the first `i`. -/
def Fs : Nat → Nat → List (Nat → Int)
  | 0, 0 => [fun _ => 1]
  | 0, _ + 1 => []
  | i + 1, 0 => Fs i 0
  | i + 1, k + 1 => Fs i (k + 1) ++ (Fs i k).map (fun f x => sg i x * f x)

theorem kF_Fs (i k x y : Nat) : kF (Fs i k) x y = ee (x ^^^ y) i k := by
  induction i generalizing k with
  | zero => cases k <;> rfl
  | succ i ih =>
    cases k with
    | zero =>
      show kF (Fs i 0) x y = _
      rw [ih]; unfold ee; simp only [Ev]; rw [step_getD]; simp
    | succ k =>
      show kF (Fs i (k+1) ++ (Fs i k).map (fun f x => sg i x * f x)) x y = _
      unfold kF; rw [lsum_append, lsum_map]
      have : (lsum (Fs i k) fun b => sg i x * b x * (sg i y * b y))
          = vv (x ^^^ y) i * kF (Fs i k) x y := by
        unfold kF; rw [← lsum_mul_left]
        apply lsum_congr; intro f _; rw [← sg_mul]
        simp only [Int.mul_assoc, Int.mul_left_comm (f x)]
      rw [this]; unfold kF at ih; rw [ih]; unfold kF; rw [ih]; unfold ee; simp only [Ev]
      rw [step_getD]; simp

/-- The certificate polynomial `P(u) = Σ c_k K_k(|u|)`, with `c_k ≥ 0`. -/
def Pc (cs : List (Nat × Nat)) (n u : Nat) : Int := lsum cs (fun p => (p.2 : Int) * ee u n p.1)

theorem delsarte (cs : List (Nat × Nat)) (n : Nat) (S : List Nat) :
    0 ≤ lsum S (fun x => lsum S (fun y => Pc cs n (x ^^^ y))) := by
  unfold Pc
  have h1 : (lsum S fun x => lsum S fun y => lsum cs fun p => (p.2 : Int) * ee (x ^^^ y) n p.1)
      = lsum S (fun x => lsum cs fun p => lsum S fun y => (p.2 : Int) * ee (x ^^^ y) n p.1) :=
    lsum_congr _ _ _ (fun x _ => lsum_swap S cs _)
  rw [h1, lsum_swap]
  apply lsum_nonneg; intro p _
  have h2 : (lsum S fun x => lsum S fun y => (p.2 : Int) * ee (x ^^^ y) n p.1)
      = (p.2 : Int) * lsum S (fun x => lsum S fun y => kF (Fs n p.1) x y) := by
    rw [← lsum_mul_left]; apply lsum_congr; intro x _
    rw [← lsum_mul_left]; apply lsum_congr; intro y _; rw [kF_Fs]
  rw [h2]; exact Int.mul_nonneg (Int.natCast_nonneg _) (kF_sum_nonneg _ _)
set_option linter.deprecated false
/-! ## Counting pairs with a given XOR -/

def bit (x i : Nat) : Nat := if x.testBit i then 1 else 0

/-- `S` is a Sidon set in `{0,1}^n` (coordinatewise integer addition). -/
def Sidon (n : Nat) (S : List Nat) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    (∀ i < n, bit a i + bit b i = bit c i + bit d i) → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Pigeonhole: an injective image of a duplicate-free list inside `L`. -/
theorem pigeon (g : Nat → Nat) : ∀ (l L : List Nat), l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → (∀ x ∈ l, g x ∈ L) → l.length ≤ L.length := by
  intro l
  induction l with
  | nil => intros; simp
  | cons a t ih =>
    intro L hnd hinj hmem
    rw [List.nodup_cons] at hnd
    have ha := hmem a (List.mem_cons_self ..)
    have h := ih (L.erase (g a)) hnd.2
      (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      (fun x hx => by
        rw [List.mem_erase_of_ne]
        · exact hmem x (List.mem_cons_of_mem _ hx)
        · intro he; apply hnd.1
          have := hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) he
          exact this ▸ hx)
    rw [List.length_erase_of_mem ha] at h
    have : 0 < L.length := List.length_pos_of_mem ha
    simp; omega

/-- All submasks of `c` below `2^n`. -/
def subs : Nat → Nat → List Nat
  | 0, _ => [0]
  | n + 1, c =>
    if c % 2 = 1 then (subs n (c / 2)).map (2 * ·) ++ (subs n (c / 2)).map (2 * · + 1)
    else (subs n (c / 2)).map (2 * ·)

/-- Number of 1-bits of `c` among its lowest `n` bits. -/
def popn : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c => c % 2 + popn n (c / 2)

theorem subs_length (n c : Nat) : (subs n c).length = 2 ^ popn n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [subs, popn]
    split
    · rename_i h; rw [List.length_append, List.length_map, List.length_map, ih, h,
        Nat.pow_add]; omega
    · rename_i h; have : c % 2 = 0 := by omega
      rw [List.length_map, ih, this]; simp

theorem mem_subs (n : Nat) : ∀ c v, v < 2 ^ n →
    (∀ i, v.testBit i = true → c.testBit i = true) → v ∈ subs n c := by
  induction n with
  | zero => intro c v hv _; simp [subs]; omega
  | succ n ih =>
    intro c v hv hb
    have hw : v / 2 < 2 ^ n := by rw [Nat.pow_succ] at hv; omega
    have hwm := ih (c / 2) (v / 2) hw (fun i hi => by
      have := hb (i + 1) (by rw [Nat.testBit_succ]; exact hi)
      rwa [Nat.testBit_succ] at this)
    have hv2 : v = 2 * (v / 2) + v % 2 := (Nat.div_add_mod v 2).symm
    simp only [subs]
    by_cases hp : v % 2 = 1
    · have hc : c % 2 = 1 := by
        have := hb 0 (by rw [Nat.testBit_zero]; simp [hp])
        rw [Nat.testBit_zero] at this; simpa using this
      rw [if_pos hc, List.mem_append]; right
      exact List.mem_map.2 ⟨v / 2, hwm, by omega⟩
    · have hm : v ∈ (subs n (c / 2)).map (2 * ·) := List.mem_map.2 ⟨v / 2, hwm, by omega⟩
      split
      · exact List.mem_append.2 (Or.inl hm)
      · exact hm

theorem length_filter_split {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).length = ((l.filter p).filter q).length + ((l.filter p).filter (fun x => !q x)).length := by
  generalize l.filter p = m
  induction m with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons]; cases q a <;> simp <;> omega

theorem xor_eq_iff (x y u : Nat) : u = x ^^^ y ↔ y = x ^^^ u := by
  constructor <;> intro h <;> subst h <;> rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem testBit_lt (x i n : Nat) (hx : x < 2 ^ n) (hi : ¬ i < n) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

section counting
variable (n : Nat) (S : List Nat) (hnd : S.Nodup) (hb : ∀ x ∈ S, x < 2 ^ n) (hs : Sidon n S)

/-- Elements `x ∈ S` whose partner `x ⊕ u` is also in `S`. -/
def lu (u : Nat) : List Nat := S.filter (fun x => decide (x ^^^ u ∈ S))

include hnd hs in
theorem cap_diff (u : Nat) (hu : u < 2 ^ n) (hu0 : u ≠ 0) :
    (lu S u).length ≤ 2 ^ popn n u := by
  rw [← subs_length]
  apply pigeon (fun x => x &&& u) _ _ (hnd.sublist List.filter_sublist)
  · intro x hx y hy hxy
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    rcases hs x hx.1 (y ^^^ u) hy.2 y hy.1 (x ^^^ u) hx.2 (fun i _ => by
        have := congrArg (fun z => z.testBit i) hxy
        simp only [Nat.testBit_and] at this
        unfold bit; rw [Nat.testBit_xor, Nat.testBit_xor]
        cases hxi : x.testBit i <;> cases hyi : y.testBit i <;> cases hui : u.testBit i <;>
          simp_all) with h | h
    · exact h.1
    · exfalso; apply hu0
      have : x ^^^ (x ^^^ u) = x ^^^ x := congrArg (x ^^^ ·) h.1.symm
      rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  · intro x _
    apply mem_subs _ _ _ (Nat.and_lt_two_pow x hu)
    intro i hi; rw [Nat.testBit_and] at hi; simp_all

include hnd hb hs in
theorem cap_sum (u : Nat) (hu : u < 2 ^ n) (hu0 : u ≠ 0) :
    (lu S u).length ≤ 2 * 2 ^ popn n ((2 ^ n - 1) ^^^ u) := by
  have hc : (2 ^ n - 1) ^^^ u < 2 ^ n := Nat.xor_lt_two_pow (by omega) hu
  have hne : ∀ x, x ^^^ u ≠ x := by
    intro x h; apply hu0
    have : x ^^^ (x ^^^ u) = x ^^^ x := by rw [h]
    rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  -- each orientation class injects into the submasks of the complement of `u`
  have key : ∀ (q : Nat → Bool), (∀ x y, q x = true → q y = true → y = x ^^^ u → False) →
      ((lu S u).filter q).length ≤ 2 ^ popn n ((2 ^ n - 1) ^^^ u) := by
    intro q hq
    rw [← subs_length]
    apply pigeon (fun x => x &&& ((2 ^ n - 1) ^^^ u)) _ _
      ((hnd.sublist List.filter_sublist).sublist List.filter_sublist)
    · intro x hx y hy hxy
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      have hxb := hb x hx.1.1; have hyb := hb y hy.1.1
      rcases hs x hx.1.1 (x ^^^ u) hx.1.2 y hy.1.1 (y ^^^ u) hy.1.2 (fun i hi => by
          have := congrArg (fun z => z.testBit i) hxy
          simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
            decide_eq_true hi] at this
          unfold bit; rw [Nat.testBit_xor, Nat.testBit_xor]
          cases hxi : x.testBit i <;> cases hyi : y.testBit i <;> cases hui : u.testBit i <;>
            simp_all) with h | h
      · exact h.1
      · exact (hq x y hx.2 hy.2 (by rw [h.2])).elim
    · intro x hx
      simp only [List.mem_filter] at hx
      apply mem_subs _ _ _ (Nat.and_lt_two_pow x hc)
      intro i hi; rw [Nat.testBit_and] at hi; simp_all
  have hsp := length_filter_split S (fun x => decide (x ^^^ u ∈ S)) (fun x => decide (x < x ^^^ u))
  have h1 := key (fun x => decide (x < x ^^^ u)) (by
    intro x y hx hy hyx; simp at hx hy; subst hyx
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hy; omega)
  have h2 := key (fun x => !decide (x < x ^^^ u)) (by
    intro x y hx hy hyx; simp at hx hy; subst hyx
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hy
    have := hne x; omega)
  unfold lu at h1 h2 ⊢; omega

include hnd hb in
/-- Sum over pairs, regrouped by `u = x ⊕ y`. -/
theorem regroup (F : Nat → Int) :
    lsum S (fun x => lsum S (fun y => F (x ^^^ y)))
      = lsum (List.range (2 ^ n)) (fun u => F u * ((lu S u).length : Int)) := by
  have pick : ∀ v, v < 2 ^ n →
      lsum (List.range (2 ^ n)) (fun u => F u * if u = v then 1 else 0) = F v := by
    intro v hv
    have : ∀ R : List Nat, R.Nodup → v ∈ R →
        lsum R (fun u => F u * if u = v then 1 else 0) = F v := by
      intro R
      induction R with
      | nil => intro _ h; cases h
      | cons a t ih =>
        intro hnd' hm; rw [List.nodup_cons] at hnd'; rw [lsum_cons]
        by_cases hav : a = v
        · subst hav
          rw [lsum_congr t _ (fun _ => 0) (fun u hu => by
            have : u ≠ a := fun h => hnd'.1 (h ▸ hu); simp [this]), lsum_zero]; simp
        · simp [hav]; exact ih hnd'.2 (by
            rcases List.mem_cons.1 hm with h | h
            · exact absurd h.symm hav
            · exact h)
    exact this _ List.nodup_range (List.mem_range.2 hv)
  have ind : ∀ t, lsum S (fun y => if y = t then 1 else 0) = if t ∈ S then 1 else 0 := by
    intro t
    have : ∀ L : List Nat, L.Nodup → lsum L (fun y => if y = t then 1 else 0) = if t ∈ L then 1 else 0 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons a l ih =>
        intro h; rw [List.nodup_cons] at h; rw [lsum_cons, ih h.2]
        by_cases hat : a = t
        · subst hat; simp [h.1]
        · simp [hat, Ne.symm hat]
    exact this S hnd
  calc lsum S (fun x => lsum S (fun y => F (x ^^^ y)))
      = lsum S (fun x => lsum S (fun y => lsum (List.range (2 ^ n))
          (fun u => F u * if u = x ^^^ y then 1 else 0))) :=
        lsum_congr _ _ _ (fun x hx => lsum_congr _ _ _ (fun y hy =>
          (pick _ (Nat.xor_lt_two_pow (hb x hx) (hb y hy))).symm))
    _ = lsum S (fun x => lsum (List.range (2 ^ n))
          (fun u => F u * lsum S (fun y => if y = x ^^^ u then 1 else 0))) := by
        apply lsum_congr; intro x _; rw [lsum_swap]; apply lsum_congr; intro u _
        rw [← lsum_mul_left]; apply lsum_congr; intro y _
        simp only [xor_eq_iff x y u]
    _ = lsum S (fun x => lsum (List.range (2 ^ n))
          (fun u => F u * if decide (x ^^^ u ∈ S) then 1 else 0)) := by
        apply lsum_congr; intro x _; apply lsum_congr; intro u _; rw [ind]; simp
    _ = _ := by
        rw [lsum_swap]; apply lsum_congr; intro u _
        rw [lsum_mul_left, lsum_ind_filter]; rfl
end counting

/-! ## The linear-programming bound -/

/-- Upper bound for the number of ordered pairs `(x, y) ∈ S²` with `x ⊕ y = u`. -/
def capK (K n u : Nat) : Nat :=
  if u = 0 then K else min (2 ^ popn n u) (2 * 2 ^ popn n ((2 ^ n - 1) ^^^ u))

/-- Positive part of `P(u) - λ`. -/
def mm (cs : List (Nat × Nat)) (lam : Int) (n u : Nat) : Int := max 0 (Pc cs n u - lam)

/-- The value that must be negative for the certificate to rule out size `K`. -/
def bound (n K : Nat) (cs : List (Nat × Nat)) (lam : Int) : Int :=
  lam * K * K + lsum (List.range (2 ^ n)) (fun u => mm cs lam n u * (capK K n u : Int))

theorem no_sidon_of_size (n K : Nat) (cs : List (Nat × Nat)) (lam : Int)
    (hcert : bound n K cs lam < 0) (S : List Nat) (hnd : S.Nodup)
    (hb : ∀ x ∈ S, x < 2 ^ n) (hs : Sidon n S) (hK : S.length = K) : False := by
  have h0 := delsarte cs n S
  -- Σ P(x⊕y) ≤ λK² + Σ mm(x⊕y)
  have h1 : lsum S (fun x => lsum S (fun y => Pc cs n (x ^^^ y)))
      ≤ lsum S (fun x => lsum S (fun y => lam + mm cs lam n (x ^^^ y))) :=
    lsum_le _ _ _ (fun x _ => lsum_le _ _ _ (fun y _ => by unfold mm; omega))
  have h2 : lsum S (fun x => lsum S (fun y => lam + mm cs lam n (x ^^^ y)))
      = lam * K * K + lsum S (fun x => lsum S (fun y => mm cs lam n (x ^^^ y))) := by
    rw [lsum_congr S _ (fun x => S.length * lam + lsum S (fun y => mm cs lam n (x ^^^ y)))
      (fun x _ => by rw [lsum_add, lsum_const]), lsum_add, lsum_const, hK]
    simp only [Int.mul_comm, Int.mul_left_comm]
  have h3 := regroup n S hnd hb (mm cs lam n)
  have h4 : lsum (List.range (2 ^ n)) (fun u => mm cs lam n u * ((lu S u).length : Int))
      ≤ lsum (List.range (2 ^ n)) (fun u => mm cs lam n u * (capK K n u : Int)) := by
    apply lsum_le; intro u hu
    rw [List.mem_range] at hu
    apply Int.mul_le_mul_of_nonneg_left _ (by unfold mm; omega)
    have : (lu S u).length ≤ capK K n u := by
      unfold capK; split
      · rw [← hK]; exact List.length_filter_le _ _
      · rename_i hu0
        exact Nat.le_min.2 ⟨cap_diff n S hnd hs u hu hu0, cap_sum n S hnd hb hs u hu hu0⟩
    exact Int.ofNat_le.2 this
  unfold bound at hcert
  omega

/-- **Main theorem.** A checked certificate for `K = b + 1` shows `a(n) ≤ b`. -/
theorem sidon_upper (n b : Nat) (cs : List (Nat × Nat)) (lam : Int)
    (hcert : decide (bound n (b + 1) cs lam < 0) = true) :
    ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ n) → Sidon n S → S.length ≤ b := by
  intro S hnd hb hs
  apply Classical.byContradiction; intro hlt
  have hl : (S.take (b + 1)).length = b + 1 := by rw [List.length_take]; omega
  exact no_sidon_of_size n (b + 1) cs lam (of_decide_eq_true hcert) (S.take (b + 1))
    (hnd.sublist (List.take_sublist _ _)) (fun x hx => hb x (List.mem_of_mem_take hx))
    (fun a ha b' hb' c hc d hd h => hs a (List.mem_of_mem_take ha) b' (List.mem_of_mem_take hb')
      c (List.mem_of_mem_take hc) d (List.mem_of_mem_take hd) h) hl

/-! ## Splitting the final check into chunks (keeps kernel memory small) -/

def term (n K : Nat) (cs : List (Nat × Nat)) (lam : Int) (u : Nat) : Int :=
  mm cs lam n u * (capK K n u : Int)

def chunkSum (n K : Nat) (cs : List (Nat × Nat)) (lam : Int) (B j : Nat) : Int :=
  lsum (List.range B) (fun r => term n K cs lam (j * B + r))

theorem lsum_range_mul (B : Nat) (g : Nat → Int) : ∀ M,
    lsum (List.range (M * B)) g = lsum (List.range M) (fun j => lsum (List.range B) (fun r => g (j * B + r))) := by
  intro M
  induction M with
  | zero => simp [lsum_nil]
  | succ M ih =>
    rw [Nat.succ_mul, List.range_add, lsum_append, lsum_map, ih, List.range_succ, lsum_append]
    simp [lsum_cons, lsum_nil]

theorem sidon_upper_chunked (n b B M : Nat) (cs : List (Nat × Nat)) (lam : Int)
    (hMB : M * B = 2 ^ n) (vals : List Int)
    (hch : ∀ j < M, chunkSum n (b + 1) cs lam B j ≤ vals.getD j 0)
    (htot : decide (lam * ((b + 1 : Nat) : Int) * ((b + 1 : Nat) : Int)
      + lsum (List.range M) (fun j => vals.getD j 0) < 0) = true) :
    ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ n) → Sidon n S → S.length ≤ b := by
  intro S hnd hb hs
  apply Classical.byContradiction; intro hlt
  have hl : (S.take (b + 1)).length = b + 1 := by rw [List.length_take]; omega
  have hbound : bound n (b + 1) cs lam < 0 := by
    have h1 : lsum (List.range (2 ^ n)) (fun u => mm cs lam n u * (capK (b + 1) n u : Int))
        ≤ lsum (List.range M) (fun j => vals.getD j 0) := by
      rw [← hMB, lsum_range_mul]
      apply lsum_le; intro j hj; exact hch j (List.mem_range.1 hj)
    have h2 := of_decide_eq_true htot
    unfold bound; omega
  exact no_sidon_of_size n (b + 1) cs lam hbound (S.take (b + 1))
    (hnd.sublist (List.take_sublist _ _)) (fun x hx => hb x (List.mem_of_mem_take hx))
    (fun a ha b' hb' c hc d hd h => hs a (List.mem_of_mem_take ha) b' (List.mem_of_mem_take hb')
      c (List.mem_of_mem_take hc) d (List.mem_of_mem_take hd) h) hl

/-! ### n = 2: a(2) ≤ 3 -/
def vals2 : List Int := [10]
theorem c2_0 : chunkSum 2 4 [] (-1) 4 0 ≤ vals2.getD 0 0 := by decide +kernel
theorem a2_le_3 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 2) → Sidon 2 S →
    S.length ≤ 3 :=
  sidon_upper_chunked 2 3 4 1 [] (-1) (by decide) vals2
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c2_0
      | _ + 1, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 3: a(3) ≤ 5 -/
def vals3 : List Int := [26]
theorem c3_0 : chunkSum 3 6 [] (-1) 8 0 ≤ vals3.getD 0 0 := by decide +kernel
theorem a3_le_5 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 3) → Sidon 3 S →
    S.length ≤ 5 :=
  sidon_upper_chunked 3 5 8 1 [] (-1) (by decide) vals3
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c3_0
      | _ + 1, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 4: a(4) ≤ 7 -/
def vals4 : List Int := [58]
theorem c4_0 : chunkSum 4 8 [] (-1) 16 0 ≤ vals4.getD 0 0 := by decide +kernel
theorem a4_le_7 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 4) → Sidon 4 S →
    S.length ≤ 7 :=
  sidon_upper_chunked 4 7 16 1 [] (-1) (by decide) vals4
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c4_0
      | _ + 1, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 5: a(5) ≤ 12 -/
def vals5 : List Int := [146]
theorem c5_0 : chunkSum 5 13 [(5,1)] (-1) 32 0 ≤ vals5.getD 0 0 := by decide +kernel
theorem a5_le_12 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 5) → Sidon 5 S →
    S.length ≤ 12 :=
  sidon_upper_chunked 5 12 32 1 [(5,1)] (-1) (by decide) vals5
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c5_0
      | _ + 1, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 6: a(6) ≤ 17 -/
def vals6 : List Int := [936]
theorem c6_0 : chunkSum 6 18 [(1,1),(2,1)] (-3) 64 0 ≤ vals6.getD 0 0 := by decide +kernel
theorem a6_le_17 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 6) → Sidon 6 S →
    S.length ≤ 17 :=
  sidon_upper_chunked 6 17 64 1 [(1,1),(2,1)] (-3) (by decide) vals6
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c6_0
      | _ + 1, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 7: a(7) ≤ 25 -/
def vals7 : List Int := [1984]
theorem c7_0 : chunkSum 7 26 [(1,1),(2,1),(7,1)] (-3) 128 0 ≤ vals7.getD 0 0 := by decide +kernel
theorem a7_le_25 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 7) → Sidon 7 S →
    S.length ≤ 25 :=
  sidon_upper_chunked 7 25 128 1 [(1,1),(2,1),(7,1)] (-3) (by decide) vals7
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c7_0
      | _ + 1, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 8: a(8) ≤ 38 -/
def vals8 : List Int := [3504, 960]
theorem c8_0 : chunkSum 8 39 [(1,1),(2,1),(7,1),(8,1)] (-3) 128 0 ≤ vals8.getD 0 0 := by decide +kernel
theorem c8_1 : chunkSum 8 39 [(1,1),(2,1),(7,1),(8,1)] (-3) 128 1 ≤ vals8.getD 1 0 := by decide +kernel
theorem a8_le_38 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 8) → Sidon 8 S →
    S.length ≤ 38 :=
  sidon_upper_chunked 8 38 128 2 [(1,1),(2,1),(7,1),(8,1)] (-3) (by decide) vals8
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c8_0
      | 1, _ => exact c8_1
      | _ + 2, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 9: a(9) ≤ 59 -/
def vals9 : List Int := [24800, 6688, 6688, 4832]
theorem c9_0 : chunkSum 9 60 [(1,4),(2,3),(7,1)] (-12) 128 0 ≤ vals9.getD 0 0 := by decide +kernel
theorem c9_1 : chunkSum 9 60 [(1,4),(2,3),(7,1)] (-12) 128 1 ≤ vals9.getD 1 0 := by decide +kernel
theorem c9_2 : chunkSum 9 60 [(1,4),(2,3),(7,1)] (-12) 128 2 ≤ vals9.getD 2 0 := by decide +kernel
theorem c9_3 : chunkSum 9 60 [(1,4),(2,3),(7,1)] (-12) 128 3 ≤ vals9.getD 3 0 := by decide +kernel
theorem a9_le_59 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 9) → Sidon 9 S →
    S.length ≤ 59 :=
  sidon_upper_chunked 9 59 128 4 [(1,4),(2,3),(7,1)] (-12) (by decide) vals9
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c9_0
      | 1, _ => exact c9_1
      | 2, _ => exact c9_2
      | 3, _ => exact c9_3
      | _ + 4, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 10: a(10) ≤ 91 -/
def vals10 : List Int := [60768, 11744, 11744, 6272, 11744, 6272, 6272, 11744]
theorem c10_0 : chunkSum 10 92 [(1,4),(2,4),(7,1),(8,1)] (-15) 128 0 ≤ vals10.getD 0 0 := by decide +kernel
theorem c10_1 : chunkSum 10 92 [(1,4),(2,4),(7,1),(8,1)] (-15) 128 1 ≤ vals10.getD 1 0 := by decide +kernel
theorem c10_2 : chunkSum 10 92 [(1,4),(2,4),(7,1),(8,1)] (-15) 128 2 ≤ vals10.getD 2 0 := by decide +kernel
theorem c10_3 : chunkSum 10 92 [(1,4),(2,4),(7,1),(8,1)] (-15) 128 3 ≤ vals10.getD 3 0 := by decide +kernel
theorem c10_4 : chunkSum 10 92 [(1,4),(2,4),(7,1),(8,1)] (-15) 128 4 ≤ vals10.getD 4 0 := by decide +kernel
theorem c10_5 : chunkSum 10 92 [(1,4),(2,4),(7,1),(8,1)] (-15) 128 5 ≤ vals10.getD 5 0 := by decide +kernel
theorem c10_6 : chunkSum 10 92 [(1,4),(2,4),(7,1),(8,1)] (-15) 128 6 ≤ vals10.getD 6 0 := by decide +kernel
theorem c10_7 : chunkSum 10 92 [(1,4),(2,4),(7,1),(8,1)] (-15) 128 7 ≤ vals10.getD 7 0 := by decide +kernel
theorem a10_le_91 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 10) → Sidon 10 S →
    S.length ≤ 91 :=
  sidon_upper_chunked 10 91 128 8 [(1,4),(2,4),(7,1),(8,1)] (-15) (by decide) vals10
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c10_0
      | 1, _ => exact c10_1
      | 2, _ => exact c10_2
      | 3, _ => exact c10_3
      | 4, _ => exact c10_4
      | 5, _ => exact c10_5
      | 6, _ => exact c10_6
      | 7, _ => exact c10_7
      | _ + 8, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 11: a(11) ≤ 146 -/
def vals11 : List Int := [224000, 30240, 30240, 10944, 30240, 10944, 10944, 3648, 30240, 10944, 10944, 3648, 10944, 3648, 3648, 5664]
theorem c11_0 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 0 ≤ vals11.getD 0 0 := by decide +kernel
theorem c11_1 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 1 ≤ vals11.getD 1 0 := by decide +kernel
theorem c11_2 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 2 ≤ vals11.getD 2 0 := by decide +kernel
theorem c11_3 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 3 ≤ vals11.getD 3 0 := by decide +kernel
theorem c11_4 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 4 ≤ vals11.getD 4 0 := by decide +kernel
theorem c11_5 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 5 ≤ vals11.getD 5 0 := by decide +kernel
theorem c11_6 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 6 ≤ vals11.getD 6 0 := by decide +kernel
theorem c11_7 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 7 ≤ vals11.getD 7 0 := by decide +kernel
theorem c11_8 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 8 ≤ vals11.getD 8 0 := by decide +kernel
theorem c11_9 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 9 ≤ vals11.getD 9 0 := by decide +kernel
theorem c11_10 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 10 ≤ vals11.getD 10 0 := by decide +kernel
theorem c11_11 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 11 ≤ vals11.getD 11 0 := by decide +kernel
theorem c11_12 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 12 ≤ vals11.getD 12 0 := by decide +kernel
theorem c11_13 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 13 ≤ vals11.getD 13 0 := by decide +kernel
theorem c11_14 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 14 ≤ vals11.getD 14 0 := by decide +kernel
theorem c11_15 : chunkSum 11 147 [(1,10),(2,6),(3,2),(4,1)] (-20) 128 15 ≤ vals11.getD 15 0 := by decide +kernel
theorem a11_le_146 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 11) → Sidon 11 S →
    S.length ≤ 146 :=
  sidon_upper_chunked 11 146 128 16 [(1,10),(2,6),(3,2),(4,1)] (-20) (by decide) vals11
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c11_0
      | 1, _ => exact c11_1
      | 2, _ => exact c11_2
      | 3, _ => exact c11_3
      | 4, _ => exact c11_4
      | 5, _ => exact c11_5
      | 6, _ => exact c11_6
      | 7, _ => exact c11_7
      | 8, _ => exact c11_8
      | 9, _ => exact c11_9
      | 10, _ => exact c11_10
      | 11, _ => exact c11_11
      | 12, _ => exact c11_12
      | 13, _ => exact c11_13
      | 14, _ => exact c11_14
      | 15, _ => exact c11_15
      | _ + 16, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 12: a(12) ≤ 215 -/
def vals12 : List Int := [301280, 30240, 30240, 11072, 30240, 11072, 11072, 4864, 30240, 11072, 11072, 4864, 11072, 4864, 4864, 11072, 30240, 11072, 11072, 4864, 11072, 4864, 4864, 11072, 11072, 4864, 4864, 11072, 4864, 11072, 11072, 30240]
theorem c12_0 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 0 ≤ vals12.getD 0 0 := by decide +kernel
theorem c12_1 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 1 ≤ vals12.getD 1 0 := by decide +kernel
theorem c12_2 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 2 ≤ vals12.getD 2 0 := by decide +kernel
theorem c12_3 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 3 ≤ vals12.getD 3 0 := by decide +kernel
theorem c12_4 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 4 ≤ vals12.getD 4 0 := by decide +kernel
theorem c12_5 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 5 ≤ vals12.getD 5 0 := by decide +kernel
theorem c12_6 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 6 ≤ vals12.getD 6 0 := by decide +kernel
theorem c12_7 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 7 ≤ vals12.getD 7 0 := by decide +kernel
theorem c12_8 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 8 ≤ vals12.getD 8 0 := by decide +kernel
theorem c12_9 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 9 ≤ vals12.getD 9 0 := by decide +kernel
theorem c12_10 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 10 ≤ vals12.getD 10 0 := by decide +kernel
theorem c12_11 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 11 ≤ vals12.getD 11 0 := by decide +kernel
theorem c12_12 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 12 ≤ vals12.getD 12 0 := by decide +kernel
theorem c12_13 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 13 ≤ vals12.getD 13 0 := by decide +kernel
theorem c12_14 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 14 ≤ vals12.getD 14 0 := by decide +kernel
theorem c12_15 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 15 ≤ vals12.getD 15 0 := by decide +kernel
theorem c12_16 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 16 ≤ vals12.getD 16 0 := by decide +kernel
theorem c12_17 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 17 ≤ vals12.getD 17 0 := by decide +kernel
theorem c12_18 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 18 ≤ vals12.getD 18 0 := by decide +kernel
theorem c12_19 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 19 ≤ vals12.getD 19 0 := by decide +kernel
theorem c12_20 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 20 ≤ vals12.getD 20 0 := by decide +kernel
theorem c12_21 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 21 ≤ vals12.getD 21 0 := by decide +kernel
theorem c12_22 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 22 ≤ vals12.getD 22 0 := by decide +kernel
theorem c12_23 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 23 ≤ vals12.getD 23 0 := by decide +kernel
theorem c12_24 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 24 ≤ vals12.getD 24 0 := by decide +kernel
theorem c12_25 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 25 ≤ vals12.getD 25 0 := by decide +kernel
theorem c12_26 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 26 ≤ vals12.getD 26 0 := by decide +kernel
theorem c12_27 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 27 ≤ vals12.getD 27 0 := by decide +kernel
theorem c12_28 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 28 ≤ vals12.getD 28 0 := by decide +kernel
theorem c12_29 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 29 ≤ vals12.getD 29 0 := by decide +kernel
theorem c12_30 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 30 ≤ vals12.getD 30 0 := by decide +kernel
theorem c12_31 : chunkSum 12 216 [(1,5),(2,5),(3,1),(4,1)] (-15) 128 31 ≤ vals12.getD 31 0 := by decide +kernel
theorem a12_le_215 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 12) → Sidon 12 S →
    S.length ≤ 215 :=
  sidon_upper_chunked 12 215 128 32 [(1,5),(2,5),(3,1),(4,1)] (-15) (by decide) vals12
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c12_0
      | 1, _ => exact c12_1
      | 2, _ => exact c12_2
      | 3, _ => exact c12_3
      | 4, _ => exact c12_4
      | 5, _ => exact c12_5
      | 6, _ => exact c12_6
      | 7, _ => exact c12_7
      | 8, _ => exact c12_8
      | 9, _ => exact c12_9
      | 10, _ => exact c12_10
      | 11, _ => exact c12_11
      | 12, _ => exact c12_12
      | 13, _ => exact c12_13
      | 14, _ => exact c12_14
      | 15, _ => exact c12_15
      | 16, _ => exact c12_16
      | 17, _ => exact c12_17
      | 18, _ => exact c12_18
      | 19, _ => exact c12_19
      | 20, _ => exact c12_20
      | 21, _ => exact c12_21
      | 22, _ => exact c12_22
      | 23, _ => exact c12_23
      | 24, _ => exact c12_24
      | 25, _ => exact c12_25
      | 26, _ => exact c12_26
      | 27, _ => exact c12_27
      | 28, _ => exact c12_28
      | 29, _ => exact c12_29
      | 30, _ => exact c12_30
      | 31, _ => exact c12_31
      | _ + 32, h => exact absurd h (by omega))
    (by decide +kernel)

/-! ### n = 13: a(13) ≤ 316 -/
def vals13 : List Int := [560704, 50816, 50816, 19328, 50816, 19328, 19328, 5120, 50816, 19328, 19328, 5120, 19328, 5120, 5120, 5120, 50816, 19328, 19328, 5120, 19328, 5120, 5120, 5120, 19328, 5120, 5120, 5120, 5120, 5120, 5120, 19328, 50816, 19328, 19328, 5120, 19328, 5120, 5120, 5120, 19328, 5120, 5120, 5120, 5120, 5120, 5120, 19328, 19328, 5120, 5120, 5120, 5120, 5120, 5120, 19328, 5120, 5120, 5120, 19328, 5120, 19328, 19328, 50816]
theorem c13_0 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 0 ≤ vals13.getD 0 0 := by decide +kernel
theorem c13_1 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 1 ≤ vals13.getD 1 0 := by decide +kernel
theorem c13_2 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 2 ≤ vals13.getD 2 0 := by decide +kernel
theorem c13_3 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 3 ≤ vals13.getD 3 0 := by decide +kernel
theorem c13_4 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 4 ≤ vals13.getD 4 0 := by decide +kernel
theorem c13_5 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 5 ≤ vals13.getD 5 0 := by decide +kernel
theorem c13_6 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 6 ≤ vals13.getD 6 0 := by decide +kernel
theorem c13_7 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 7 ≤ vals13.getD 7 0 := by decide +kernel
theorem c13_8 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 8 ≤ vals13.getD 8 0 := by decide +kernel
theorem c13_9 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 9 ≤ vals13.getD 9 0 := by decide +kernel
theorem c13_10 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 10 ≤ vals13.getD 10 0 := by decide +kernel
theorem c13_11 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 11 ≤ vals13.getD 11 0 := by decide +kernel
theorem c13_12 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 12 ≤ vals13.getD 12 0 := by decide +kernel
theorem c13_13 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 13 ≤ vals13.getD 13 0 := by decide +kernel
theorem c13_14 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 14 ≤ vals13.getD 14 0 := by decide +kernel
theorem c13_15 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 15 ≤ vals13.getD 15 0 := by decide +kernel
theorem c13_16 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 16 ≤ vals13.getD 16 0 := by decide +kernel
theorem c13_17 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 17 ≤ vals13.getD 17 0 := by decide +kernel
theorem c13_18 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 18 ≤ vals13.getD 18 0 := by decide +kernel
theorem c13_19 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 19 ≤ vals13.getD 19 0 := by decide +kernel
theorem c13_20 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 20 ≤ vals13.getD 20 0 := by decide +kernel
theorem c13_21 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 21 ≤ vals13.getD 21 0 := by decide +kernel
theorem c13_22 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 22 ≤ vals13.getD 22 0 := by decide +kernel
theorem c13_23 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 23 ≤ vals13.getD 23 0 := by decide +kernel
theorem c13_24 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 24 ≤ vals13.getD 24 0 := by decide +kernel
theorem c13_25 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 25 ≤ vals13.getD 25 0 := by decide +kernel
theorem c13_26 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 26 ≤ vals13.getD 26 0 := by decide +kernel
theorem c13_27 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 27 ≤ vals13.getD 27 0 := by decide +kernel
theorem c13_28 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 28 ≤ vals13.getD 28 0 := by decide +kernel
theorem c13_29 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 29 ≤ vals13.getD 29 0 := by decide +kernel
theorem c13_30 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 30 ≤ vals13.getD 30 0 := by decide +kernel
theorem c13_31 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 31 ≤ vals13.getD 31 0 := by decide +kernel
theorem c13_32 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 32 ≤ vals13.getD 32 0 := by decide +kernel
theorem c13_33 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 33 ≤ vals13.getD 33 0 := by decide +kernel
theorem c13_34 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 34 ≤ vals13.getD 34 0 := by decide +kernel
theorem c13_35 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 35 ≤ vals13.getD 35 0 := by decide +kernel
theorem c13_36 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 36 ≤ vals13.getD 36 0 := by decide +kernel
theorem c13_37 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 37 ≤ vals13.getD 37 0 := by decide +kernel
theorem c13_38 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 38 ≤ vals13.getD 38 0 := by decide +kernel
theorem c13_39 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 39 ≤ vals13.getD 39 0 := by decide +kernel
theorem c13_40 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 40 ≤ vals13.getD 40 0 := by decide +kernel
theorem c13_41 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 41 ≤ vals13.getD 41 0 := by decide +kernel
theorem c13_42 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 42 ≤ vals13.getD 42 0 := by decide +kernel
theorem c13_43 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 43 ≤ vals13.getD 43 0 := by decide +kernel
theorem c13_44 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 44 ≤ vals13.getD 44 0 := by decide +kernel
theorem c13_45 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 45 ≤ vals13.getD 45 0 := by decide +kernel
theorem c13_46 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 46 ≤ vals13.getD 46 0 := by decide +kernel
theorem c13_47 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 47 ≤ vals13.getD 47 0 := by decide +kernel
theorem c13_48 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 48 ≤ vals13.getD 48 0 := by decide +kernel
theorem c13_49 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 49 ≤ vals13.getD 49 0 := by decide +kernel
theorem c13_50 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 50 ≤ vals13.getD 50 0 := by decide +kernel
theorem c13_51 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 51 ≤ vals13.getD 51 0 := by decide +kernel
theorem c13_52 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 52 ≤ vals13.getD 52 0 := by decide +kernel
theorem c13_53 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 53 ≤ vals13.getD 53 0 := by decide +kernel
theorem c13_54 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 54 ≤ vals13.getD 54 0 := by decide +kernel
theorem c13_55 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 55 ≤ vals13.getD 55 0 := by decide +kernel
theorem c13_56 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 56 ≤ vals13.getD 56 0 := by decide +kernel
theorem c13_57 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 57 ≤ vals13.getD 57 0 := by decide +kernel
theorem c13_58 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 58 ≤ vals13.getD 58 0 := by decide +kernel
theorem c13_59 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 59 ≤ vals13.getD 59 0 := by decide +kernel
theorem c13_60 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 60 ≤ vals13.getD 60 0 := by decide +kernel
theorem c13_61 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 61 ≤ vals13.getD 61 0 := by decide +kernel
theorem c13_62 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 62 ≤ vals13.getD 62 0 := by decide +kernel
theorem c13_63 : chunkSum 13 317 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) 128 63 ≤ vals13.getD 63 0 := by decide +kernel
theorem a13_le_316 : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ 13) → Sidon 13 S →
    S.length ≤ 316 :=
  sidon_upper_chunked 13 316 128 64 [(1,5),(2,5),(3,1),(4,1),(13,1)] (-15) (by decide) vals13
    (fun j hj => by
      match j, hj with
      | 0, _ => exact c13_0
      | 1, _ => exact c13_1
      | 2, _ => exact c13_2
      | 3, _ => exact c13_3
      | 4, _ => exact c13_4
      | 5, _ => exact c13_5
      | 6, _ => exact c13_6
      | 7, _ => exact c13_7
      | 8, _ => exact c13_8
      | 9, _ => exact c13_9
      | 10, _ => exact c13_10
      | 11, _ => exact c13_11
      | 12, _ => exact c13_12
      | 13, _ => exact c13_13
      | 14, _ => exact c13_14
      | 15, _ => exact c13_15
      | 16, _ => exact c13_16
      | 17, _ => exact c13_17
      | 18, _ => exact c13_18
      | 19, _ => exact c13_19
      | 20, _ => exact c13_20
      | 21, _ => exact c13_21
      | 22, _ => exact c13_22
      | 23, _ => exact c13_23
      | 24, _ => exact c13_24
      | 25, _ => exact c13_25
      | 26, _ => exact c13_26
      | 27, _ => exact c13_27
      | 28, _ => exact c13_28
      | 29, _ => exact c13_29
      | 30, _ => exact c13_30
      | 31, _ => exact c13_31
      | 32, _ => exact c13_32
      | 33, _ => exact c13_33
      | 34, _ => exact c13_34
      | 35, _ => exact c13_35
      | 36, _ => exact c13_36
      | 37, _ => exact c13_37
      | 38, _ => exact c13_38
      | 39, _ => exact c13_39
      | 40, _ => exact c13_40
      | 41, _ => exact c13_41
      | 42, _ => exact c13_42
      | 43, _ => exact c13_43
      | 44, _ => exact c13_44
      | 45, _ => exact c13_45
      | 46, _ => exact c13_46
      | 47, _ => exact c13_47
      | 48, _ => exact c13_48
      | 49, _ => exact c13_49
      | 50, _ => exact c13_50
      | 51, _ => exact c13_51
      | 52, _ => exact c13_52
      | 53, _ => exact c13_53
      | 54, _ => exact c13_54
      | 55, _ => exact c13_55
      | 56, _ => exact c13_56
      | 57, _ => exact c13_57
      | 58, _ => exact c13_58
      | 59, _ => exact c13_59
      | 60, _ => exact c13_60
      | 61, _ => exact c13_61
      | 62, _ => exact c13_62
      | 63, _ => exact c13_63
      | _ + 64, h => exact absurd h (by omega))
    (by decide +kernel)

#print axioms a7_le_25
#print axioms a13_le_316
