/-!
# Sidon subsets of the binary cube: formal proofs

Lean 4 companion to *Sidon subsets of the binary cube: a hidden `S_{n+1}`-symmetry, new bounds for
`n ≤ 20`, and the value `a(7) = 24`* (Z. Nefedov, December 2026).

Checked with Lean 4.37.1, using only the core library: no Mathlib, no `sorry`, no `native_decide`.
For the 13 theorems printed at the end of the file, `#print axioms` reports at most `propext`,
`Classical.choice` and `Quot.sound`. The whole file checks in about 15 seconds on one core. It has
also been re-checked by `leanchecker` and, after export with `lean4export`, by the independent
checker `nanoda` (both bundled with the 4.37.1 toolchain).

Every theorem, proposition and lemma that the paper proves by an argument rather than by an
exhaustive computation is proved here. Points of `{0,1}^n` are vectors `Fin n → Bool` (`Pt n`); the linear programming bound
of Section 4 works with points encoded as integers `x < 2^n` (Section 1.3), and `upper_vec` transfers
it to vectors.

| Paper                                              | Lean                                          |
|----------------------------------------------------|-----------------------------------------------|
| Definition 1.1 (Sidon, `B_h`)                      | `IsSidon`, `IsB`, `isB_two_iff`               |
| Sums `2a` never collide; distinct pairs suffice    | `two_a`, `isSidon_iff_distinct`               |
| Sidon iff no bad 4-set; one pairing per bad 4-set  | `isSidon_iff_no_bad4`, `pairing_unique`       |
| Lemmas 2.1, 2.2, 2.3                               | `lemma_2_1`, `lemma_2_2`, `lemma_2_3_xor`, `lemma_2_3` |
| Theorem 3.1 / 1.5, every `h`                       | `theorem_3_1`, `theorem_3_1_list`, `isSidon_aff` |
| The maps form a group; faithful for `n ≥ 2`        | `aff_comp`, `aff_inv_aff`, `aff_faithful`     |
| The maps are automorphisms of the folded cube      | `phi_gen`, `aff_adj` (not that there are no others) |
| Remark 3.2 (bad 4-sets; uniquely decodable pairs)  | `bad4_aff`, `remark_3_2`                      |
| Conjugation                                        | `conj_aff`, `conj_invariant`                  |
| Lemma 4.1 (both caps), Lemma 4.2 (Delsarte)        | `cap_diff`, `cap_sum`, `lemma_4_1`, `lemma_4_2` |
| Krawtchouk generating function                     | `Kraw`, `ee_eq_kraw`                          |
| Theorem 4.3                                        | `theorem_4_3`                                 |
| Table 2 and Theorem 1.3 (`2 ≤ n ≤ 20`)             | `V2` … `V20`, `a2_le_3` … `a20_le_5375`, `theorem_1_3` |
| Lemma 5.1 (every `n`) and the reduction of 5.1     | `lemma_5_1`, `reduction`, `reduction_a7`      |
| Visible symmetries act on `(A', B')`               | `vis_preserves`, `vis_comp`, `vis_inv`        |
| Canonical form (5.2)                               | `vis_contains_zero`, `vis_orbit`              |
| Discard rule and completeness (5.2)                | `discard_sound`, `sidon_cons`                 |
| Extension step, `2w = a + a'` (5.3)                | `extension_step`                              |
| Section 5.5: odd `K`, mod 8; `N₁, N₂, N₆` at `K = 25` | `parity_5_5`, `Nd_even`, `size25_constraints` |
| `Q_n = (6^n − 2·4^n + 2^n)/8` (6.1)                | `count_ordered`, `count_bad4`                 |
| Proposition 6.1, Lemma 6.2                         | `prop_6_1`, `classify`, `lemma_6_2`           |
| Lemma 9.1                                          | `lemma_9_1`                                   |
| The criterion checked by `verify_lower.py` (10.3)  | `spread_sum`, `python_criterion`              |

Two statements are proved slightly more generally than in the text: Proposition 6.1 does not need
`O ⊄ S`, and Lemma 9.1 holds for every odd `q` with `g^q = id`.

Not formalised, because they are exhaustive computations: the classification and extension
searches behind `a(7) ≤ 24` (only the reduction to them is proved here), the SAT runs of
Section 9, the `nauty` computations, the searches, and the explicit sets of Theorem 1.2, which are
checked by `verify_lower.py` (Section 10.3 of the paper explains why, and `python_criterion` proves
that the property the script checks is the Sidon property). The listing of this file is part of the
supplementary material of the paper.
-/

namespace Sidon

/-! ## 1. Points of the cube and collisions (Sections 1 and 2) -/

/-- A point of `{0,1}^n`. -/
abbrev Pt (n : Nat) := Fin n → Bool

instance instDecEqPt (n : Nat) : DecidableEq (Pt n) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) ⟨fun h => funext h, fun h _ => h ▸ rfl⟩

/-- Addition modulo 2, written `x ^^^ y`. -/
instance (n : Nat) : XorOp (Pt n) := ⟨fun x y i => x i ^^ y i⟩

@[simp] theorem xor_apply {n : Nat} (x y : Pt n) (i : Fin n) : (x ^^^ y) i = (x i ^^ y i) := rfl

/-- The zero vector. -/
def zero (n : Nat) : Pt n := fun _ => false

theorem pt_xor_self {n : Nat} (x : Pt n) : x ^^^ x = zero n := by
  funext i; simp [zero]

theorem pt_xor_xor_cancel {n : Nat} (x t : Pt n) : (x ^^^ t) ^^^ t = x := by
  funext i; simp

theorem pt_xor_comm {n : Nat} (x y : Pt n) : x ^^^ y = y ^^^ x := by
  funext i; simp [Bool.xor_comm]

theorem pt_xor_assoc {n : Nat} (x y z : Pt n) : (x ^^^ y) ^^^ z = x ^^^ (y ^^^ z) := by
  funext i; simp

theorem pt_xor_zero {n : Nat} (x : Pt n) : x ^^^ zero n = x := by
  funext i; simp [zero]

/-- `a + b = c + d`, coordinatewise in `ℤ` (equivalently in `ℕ`). -/
def SumEq {n : Nat} (a b c d : Pt n) : Prop :=
  ∀ i, (a i).toNat + (b i).toNat = (c i).toNat + (d i).toNat

/-- The trivial solutions of `a + b = c + d`, i.e. `{a, b} = {c, d}`. -/
def Trivial {n : Nat} (a b c d : Pt n) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Definition 1.1: a set `S ⊆ {0,1}^n`, given by a predicate, is Sidon. A finite set given as a
list `L` is the predicate `(· ∈ L)`. -/
def IsSidon {n : Nat} (S : Pt n → Prop) : Prop :=
  ∀ a b c d, S a → S b → S c → S d → SumEq a b c d → Trivial a b c d

theorem SumEq.symm {n : Nat} {a b c d : Pt n} (h : SumEq a b c d) : SumEq c d a b :=
  fun i => (h i).symm
theorem SumEq.swap_left {n : Nat} {a b c d : Pt n} (h : SumEq a b c d) : SumEq b a c d :=
  fun i => by have := h i; omega
theorem SumEq.swap_right {n : Nat} {a b c d : Pt n} (h : SumEq a b c d) : SumEq a b d c :=
  fun i => by have := h i; omega

theorem isSidon_mono {n : Nat} {S T : Pt n → Prop} (hT : ∀ x, T x → S x) (hS : IsSidon S) :
    IsSidon T :=
  fun a b c d ha hb hc hd h => hS a b c d (hT a ha) (hT b hb) (hT c hc) (hT d hd) h

/-- **Sums `2a` never collide** (Section 1): `2a = c + d` forces `c = d = a`. -/
theorem two_a {n : Nat} {a c d : Pt n} (h : SumEq a a c d) : c = a ∧ d = a := by
  have key : ∀ x z w : Bool, x.toNat + x.toNat = z.toNat + w.toNat → z = x ∧ w = x := by decide
  exact ⟨funext fun i => (key _ _ _ (h i)).1, funext fun i => (key _ _ _ (h i)).2⟩

/-- Hence `S` is Sidon iff the sums of two *distinct* elements are pairwise distinct (Section 1). -/
theorem isSidon_iff_distinct {n : Nat} (S : Pt n → Prop) :
    IsSidon S ↔ ∀ a b c d, S a → S b → S c → S d → a ≠ b → c ≠ d → SumEq a b c d →
      Trivial a b c d := by
  constructor
  · intro hS a b c d ha hb hc hd _ _ h; exact hS a b c d ha hb hc hd h
  · intro hS a b c d ha hb hc hd h
    by_cases hab : a = b
    · subst hab; obtain ⟨rfl, rfl⟩ := two_a h; exact Or.inl ⟨rfl, rfl⟩
    by_cases hcd : c = d
    · subst hcd; obtain ⟨rfl, rfl⟩ := two_a h.symm; exact Or.inl ⟨rfl, rfl⟩
    exact hS a b c d ha hb hc hd hab hcd h

/-- A non-trivial collision consists of four distinct points (Section 2: a collision with a
repeated point is trivial). -/
theorem distinct_of_nontrivial {n : Nat} {a b c d : Pt n} (h : SumEq a b c d)
    (hn : ¬ Trivial a b c d) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have cancel : ∀ x y z : Pt n, SumEq x y x z → y = z := fun x y z h =>
    funext fun i => by have := h i; revert this; cases y i <;> cases z i <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> subst he
  · obtain ⟨rfl, rfl⟩ := two_a h; exact hn (Or.inl ⟨rfl, rfl⟩)
  · exact hn (Or.inl ⟨rfl, cancel _ _ _ h⟩)
  · exact hn (Or.inr ⟨rfl, cancel _ _ _ h.swap_right⟩)
  · exact hn (Or.inr ⟨cancel _ _ _ h.swap_left, rfl⟩)
  · exact hn (Or.inl ⟨cancel _ _ _ h.swap_left.swap_right, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := two_a h.symm; exact hn (Or.inl ⟨rfl, rfl⟩)

/-- A *bad 4-set* `{a, b, c, d}` (Section 2): four distinct points with a collision for one of the
three pairings. -/
def Bad4 {n : Nat} (a b c d : Pt n) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    (SumEq a b c d ∨ SumEq a c b d ∨ SumEq a d b c)

/-- `S` is Sidon iff it contains no bad 4-set (Section 2). -/
theorem isSidon_iff_no_bad4 {n : Nat} (S : Pt n → Prop) :
    IsSidon S ↔ ∀ a b c d, S a → S b → S c → S d → ¬ Bad4 a b c d := by
  constructor
  · rintro hS a b c d ha hb hc hd ⟨hne, h | h | h⟩
    · rcases hS a b c d ha hb hc hd h with h' | h'
      · exact hne.2.1 h'.1
      · exact hne.2.2.1 h'.1
    · rcases hS a c b d ha hc hb hd h with h' | h'
      · exact hne.1 h'.1
      · exact hne.2.2.1 h'.1
    · rcases hS a d b c ha hd hb hc h with h' | h'
      · exact hne.1 h'.1
      · exact hne.2.1 h'.1
  · intro hS a b c d ha hb hc hd h
    apply Classical.byContradiction; intro hn
    exact hS a b c d ha hb hc hd ⟨distinct_of_nontrivial h hn, Or.inl h⟩

/-- A bad 4-set has only one colliding pairing. -/
theorem pairing_unique {n : Nat} {a b c d : Pt n} (h1 : SumEq a b c d) (h2 : SumEq a c b d) :
    b = c :=
  funext fun i => by
    have e1 := h1 i; have e2 := h2 i; revert e1 e2
    cases a i <;> cases b i <;> cases c i <;> cases d i <;> simp

/-- **Lemma 2.1.** `a + b = c + d` iff `a ∧ b = c ∧ d` and `a ∨ b = c ∨ d`. -/
theorem lemma_2_1 {n : Nat} (a b c d : Pt n) :
    SumEq a b c d ↔ (∀ i, (a i && b i) = (c i && d i)) ∧ (∀ i, (a i || b i) = (c i || d i)) := by
  have key : ∀ x y z w : Bool, x.toNat + y.toNat = z.toNat + w.toNat ↔
      ((x && y) = (z && w) ∧ (x || y) = (z || w)) := by decide
  exact ⟨fun h => ⟨fun i => ((key _ _ _ _).1 (h i)).1, fun i => ((key _ _ _ _).1 (h i)).2⟩,
    fun h i => (key _ _ _ _).2 ⟨h.1 i, h.2 i⟩⟩

/-- The difference `x - y ∈ {-1,0,1}^n`. -/
def diff {n : Nat} (x y : Pt n) : Fin n → Int := fun i => ((x i).toNat : Int) - (y i).toNat

theorem diff_eq_iff {n : Nat} (a b c d : Pt n) : diff a b = diff c d ↔ SumEq a d c b := by
  constructor
  · intro h i; have := congrFun h i; simp only [diff] at this; omega
  · intro h; funext i; have := h i; simp only [diff]; omega

/-- **Lemma 2.2.** `S` is Sidon iff the differences over ordered pairs of distinct elements are
pairwise distinct. -/
theorem lemma_2_2 {n : Nat} (S : Pt n → Prop) :
    IsSidon S ↔ ∀ a b c d, S a → S b → S c → S d → a ≠ b → c ≠ d → diff a b = diff c d →
      a = c ∧ b = d := by
  constructor
  · intro hS a b c d ha hb hc hd hab _ h
    rcases hS a d c b ha hd hc hb ((diff_eq_iff a b c d).1 h) with h' | h'
    · exact ⟨h'.1, h'.2.symm⟩
    · exact absurd h'.1 hab
  · intro hD
    rw [isSidon_iff_distinct]
    intro a b c d ha hb hc hd hab hcd h
    by_cases hac : a = c
    · subst hac
      exact Or.inl ⟨rfl, funext fun i => by have := h i; revert this; cases b i <;> cases d i <;> simp⟩
    · have hdb : d ≠ b := by
        rintro rfl
        exact hac (funext fun i => by have := h i; revert this; cases a i <;> cases c i <;> simp)
      have h1 := hD a c d b ha hc hd hb hac hdb ((diff_eq_iff a c d b).2 h.swap_right)
      exact Or.inr ⟨h1.1, h1.2.symm⟩

/-- **Lemma 2.3 (first part).** If `x + b = a + c` then `c = x ⊕ a ⊕ b`. -/
theorem lemma_2_3_xor {n : Nat} {x a b c : Pt n} (h : SumEq x b a c) : c = x ^^^ a ^^^ b := by
  have key : ∀ p q r s : Bool, p.toNat + q.toNat = r.toNat + s.toNat → s = (p ^^ r ^^ q) := by decide
  exact funext fun i => key _ _ _ _ (h i)

/-- `supp u ⊆ supp v`. -/
def SuppSub {n : Nat} (u v : Pt n) : Prop := ∀ i, u i = true → v i = true

/-- **Lemma 2.3 (second part).** For `c = x ⊕ a ⊕ b`:
`x + b = a + c ↔ supp(a ⊕ x) ⊆ supp(b ⊕ x)`. -/
theorem lemma_2_3 {n : Nat} (x a b : Pt n) :
    SumEq x b a (x ^^^ a ^^^ b) ↔ SuppSub (a ^^^ x) (b ^^^ x) := by
  have key : ∀ p q r : Bool, p.toNat + q.toNat = r.toNat + (p ^^ r ^^ q).toNat ↔
      ((r ^^ p) = true → (q ^^ p) = true) := by decide
  exact ⟨fun h i => (key _ _ _).1 (h i), fun h i => (key _ _ _).2 (h i)⟩

/-- The four points of a bad 4-set have `⊕`-sum `0` (used in Proposition 6.1). -/
theorem xor_of_sumEq {n : Nat} {a b c d : Pt n} (h : SumEq a b c d) : d = a ^^^ c ^^^ b :=
  lemma_2_3_xor h

end Sidon

namespace Sidon

/-! ## 2. The symmetry group (Section 3) -/

/-- A permutation of `Fin m`, given with its inverse. -/
structure Perm (m : Nat) where
  f : Fin m → Fin m
  g : Fin m → Fin m
  fg : ∀ i, f (g i) = i
  gf : ∀ i, g (f i) = i

namespace Perm
def one (m : Nat) : Perm m := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
/-- `p.mul q` is `p ∘ q`. -/
def mul {m : Nat} (p q : Perm m) : Perm m :=
  ⟨fun i => p.f (q.f i), fun i => q.g (p.g i), fun i => by simp [q.fg, p.fg],
    fun i => by simp [p.gf, q.gf]⟩
def inv {m : Nat} (p : Perm m) : Perm m := ⟨p.g, p.f, p.gf, p.fg⟩
theorem g_inj {m : Nat} (p : Perm m) {i j : Fin m} (h : p.g i = p.g j) : i = j := by
  rw [← p.fg i, ← p.fg j, h]
theorem f_inj {m : Nat} (p : Perm m) {i j : Fin m} (h : p.f i = p.f j) : i = j := by
  rw [← p.gf i, ← p.gf j, h]
end Perm

/-- Extend `x ∈ {0,1}^n` by an extra coordinate, numbered `n`, equal to `0`. -/
def ext {n : Nat} (x : Pt n) : Fin (n + 1) → Bool :=
  fun j => if h : j.val < n then x ⟨j.val, h⟩ else false

@[simp] theorem ext_castSucc {n : Nat} (x : Pt n) (i : Fin n) : ext x i.castSucc = x i := by
  simp [ext]
@[simp] theorem ext_last {n : Nat} (x : Pt n) : ext x (Fin.last n) = false := by
  simp [ext]

theorem fin_cases_last {n : Nat} (j : Fin (n + 1)) : (∃ i : Fin n, j = i.castSucc) ∨ j = Fin.last n := by
  by_cases h : j.val < n
  · exact Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by simp; omega))

theorem eq_of_ext {n : Nat} {x y : Pt n} (h : ∀ j, ext x j = ext y j) : x = y :=
  funext fun i => by have := h i.castSucc; simpa using this

theorem ext_xor {n : Nat} (x y : Pt n) (j : Fin (n + 1)) : ext (x ^^^ y) j = (ext x j ^^ ext y j) := by
  rcases fin_cases_last j with ⟨i, rfl⟩ | rfl <;> simp

/-- The map `φ_p` of Section 3: extend `x` by `x_n = 0`, move coordinate `i` to position `p(i)`,
and complement all `n+1` coordinates if the extra coordinate has become `1`. -/
def phi {n : Nat} (p : Perm (n + 1)) (x : Pt n) : Pt n :=
  fun i => ext x (p.g i.castSucc) ^^ ext x (p.g (Fin.last n))

theorem ext_phi {n : Nat} (p : Perm (n + 1)) (x : Pt n) (j : Fin (n + 1)) :
    ext (phi p x) j = (ext x (p.g j) ^^ ext x (p.g (Fin.last n))) := by
  rcases fin_cases_last j with ⟨i, rfl⟩ | rfl
  · simp [phi]
  · simp

theorem phi_one {n : Nat} (x : Pt n) : phi (Perm.one (n + 1)) x = x := by
  funext i; simp [phi, Perm.one]

theorem phi_mul {n : Nat} (p q : Perm (n + 1)) (x : Pt n) : phi p (phi q x) = phi (p.mul q) x := by
  apply eq_of_ext; intro j
  simp only [ext_phi, Perm.mul]
  cases ext x (q.g (p.g j)) <;> cases ext x (q.g (p.g (Fin.last n))) <;>
    cases ext x (q.g (Fin.last n)) <;> rfl

theorem phi_inv_phi {n : Nat} (p : Perm (n + 1)) (x : Pt n) : phi p.inv (phi p x) = x := by
  rw [phi_mul]
  have : p.inv.mul p = Perm.one (n + 1) := by
    simp only [Perm.mul, Perm.inv, Perm.one]; congr <;> funext i <;> simp [p.gf]
  rw [this, phi_one]

theorem phi_phi_inv {n : Nat} (p : Perm (n + 1)) (x : Pt n) : phi p (phi p.inv x) = x := by
  have := phi_inv_phi p.inv x
  have h : p.inv.inv = p := rfl
  rwa [h] at this

theorem phi_injective {n : Nat} (p : Perm (n + 1)) {x y : Pt n} (h : phi p x = phi p y) : x = y := by
  rw [← phi_inv_phi p x, h, phi_inv_phi]

/-- `φ_p` is linear over `𝔽₂`. -/
theorem phi_xor {n : Nat} (p : Perm (n + 1)) (x y : Pt n) :
    phi p (x ^^^ y) = phi p x ^^^ phi p y := by
  funext i
  simp only [phi, xor_apply, ext_xor]
  cases ext x (p.g i.castSucc) <;> cases ext y (p.g i.castSucc) <;>
    cases ext x (p.g (Fin.last n)) <;> cases ext y (p.g (Fin.last n)) <;> rfl

theorem phi_zero {n : Nat} (p : Perm (n + 1)) : phi p (zero n) = zero n := by
  funext i; simp [phi, zero, ext]

/-- A *visible* symmetry (`p` fixes the extra coordinate) is a permutation of the coordinates. -/
theorem phi_visible {n : Nat} (p : Perm (n + 1)) (hp : p.g (Fin.last n) = Fin.last n)
    (x : Pt n) (i : Fin n) : ∃ k : Fin n, phi p x i = x k := by
  rcases fin_cases_last (p.g i.castSucc) with ⟨k, hk⟩ | hk
  · exact ⟨k, by simp [phi, hk, hp]⟩
  · exact absurd (p.g_inj (hk.trans hp.symm)) (by simp [Fin.ext_iff]; omega)

/-- The affine maps `x ↦ φ_p(x) ⊕ t` of Theorem 3.1. -/
def aff {n : Nat} (p : Perm (n + 1)) (t : Pt n) (x : Pt n) : Pt n := phi p x ^^^ t

/-- The image of a set under a map. -/
def img {α β : Type} (f : α → β) (S : α → Prop) : β → Prop := fun y => ∃ x, S x ∧ f x = y

theorem img_mem_map {α β : Type} (f : α → β) (L : List α) (y : β) :
    img f (· ∈ L) y ↔ y ∈ L.map f := by
  simp [img, List.mem_map]

/-! ### Group structure -/

theorem aff_comp {n : Nat} (p q : Perm (n + 1)) (t s x : Pt n) :
    aff p t (aff q s x) = aff (p.mul q) (phi p s ^^^ t) x := by
  simp only [aff, phi_xor, phi_mul, pt_xor_assoc]

theorem aff_inv_aff {n : Nat} (p : Perm (n + 1)) (t x : Pt n) :
    aff p.inv (phi p.inv t) (aff p t x) = x := by
  simp only [aff, phi_xor, phi_inv_phi, pt_xor_assoc, pt_xor_self, pt_xor_zero]

theorem aff_aff_inv {n : Nat} (p : Perm (n + 1)) (t x : Pt n) :
    aff p t (aff p.inv (phi p.inv t) x) = x := by
  simp only [aff, phi_xor, phi_phi_inv, pt_xor_assoc, pt_xor_self, pt_xor_zero]

theorem aff_injective {n : Nat} (p : Perm (n + 1)) (t : Pt n) {x y : Pt n}
    (h : aff p t x = aff p t y) : x = y := by
  rw [← aff_inv_aff p t x, h, aff_inv_aff]

/-- The `n + 1` generators of the folded cube: `e_0, …, e_{n-1}` and the all-ones vector. -/
def gen {n : Nat} (j : Fin (n + 1)) : Pt n := fun i => decide (i.castSucc = j) ^^ decide (j = Fin.last n)

theorem ext_gen {n : Nat} (j k : Fin (n + 1)) :
    ext (gen j) k = (decide (k = j) ^^ decide (j = Fin.last n)) := by
  rcases fin_cases_last k with ⟨i, rfl⟩ | rfl
  · simp [gen]
  · simp only [ext_last]
    by_cases h : j = Fin.last n
    · subst h; simp
    · have h' : Fin.last n ≠ j := Ne.symm h
      simp [h, h']

theorem phi_gen {n : Nat} (p : Perm (n + 1)) (j : Fin (n + 1)) : phi p (gen j) = gen (p.f j) := by
  apply eq_of_ext; intro k
  rw [ext_phi, ext_gen, ext_gen, ext_gen]
  have e1 : decide (p.g k = j) = decide (k = p.f j) := by
    apply decide_eq_decide.2; constructor
    · rintro rfl; rw [p.fg]
    · rintro rfl; rw [p.gf]
  have e2 : decide (p.g (Fin.last n) = j) = decide (Fin.last n = p.f j) := by
    apply decide_eq_decide.2; constructor
    · intro e; rw [← e, p.fg]
    · intro e; rw [e, p.gf]
  rw [e1, e2]
  by_cases h : p.f j = Fin.last n
  · simp [h]
  · simp [h, Ne.symm h]

theorem exists_other {n : Nat} (hn : 2 ≤ n) (a : Fin (n + 1)) :
    ∃ k : Fin (n + 1), k ≠ a ∧ k ≠ Fin.last n := by
  by_cases ha : a.val = 0
  · refine ⟨⟨1, by omega⟩, ?_, ?_⟩ <;> intro e <;> simp [Fin.ext_iff] at e <;> omega
  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩ <;> intro e <;> simp [Fin.ext_iff] at e <;> omega

theorem gen_injective {n : Nat} (hn : 2 ≤ n) {j j' : Fin (n + 1)} (h : gen j = gen j') : j = j' := by
  have H : ∀ k, (decide (k = j) ^^ decide (j = Fin.last n)) = (decide (k = j') ^^ decide (j' = Fin.last n)) :=
    fun k => by rw [← ext_gen, ← ext_gen, h]
  by_cases hj : j = Fin.last n <;> by_cases hj' : j' = Fin.last n
  · rw [hj, hj']
  · obtain ⟨k, hk1, hk2⟩ := exists_other hn j'
    have := H k; simp [hj, hj', hk1, hk2] at this
  · obtain ⟨k, hk1, hk2⟩ := exists_other hn j
    have := H k; simp [hj, hj', hk1, hk2] at this
  · have := H j; simp [hj, hj'] at this; exact this

/-- The action is faithful for `n ≥ 2`: distinct pairs `(p, t)` give distinct maps. Hence the maps
`x ↦ φ_p(x) ⊕ t` form a group (closed under composition `aff_comp` and inverses `aff_inv_aff`) with
exactly `2^n (n+1)!` elements. (For `n = 1` the action is not faithful.) -/
theorem aff_faithful {n : Nat} (hn : 2 ≤ n) (p q : Perm (n + 1)) (t s : Pt n)
    (h : ∀ x, aff p t x = aff q s x) : t = s ∧ ∀ j, p.f j = q.f j := by
  have ht : t = s := by
    have := h (zero n); simp only [aff, phi_zero] at this
    funext i; have := congrFun this i; simpa [zero] using this
  subst ht
  refine ⟨rfl, fun j => gen_injective hn ?_⟩
  have := h (gen j); simp only [aff, phi_gen] at this
  funext i; have := congrFun this i; simp at this; exact this

/-- Each map `x ↦ φ_p(x) ⊕ t` is an automorphism of the folded `(n+1)`-cube, whose edges join `x`
and `x ⊕ g` for a generator `g`. -/
theorem aff_adj {n : Nat} (p : Perm (n + 1)) (t x : Pt n) (j : Fin (n + 1)) :
    aff p t (x ^^^ gen j) = aff p t x ^^^ gen (p.f j) := by
  simp only [aff, phi_xor, phi_gen]
  funext i; simp; cases phi p x i <;> cases gen (p.f j) i <;> cases t i <;> rfl

end Sidon

namespace Sidon

/-! ### `B_h` sets and Theorem 3.1 -/

/-- Column sum of a list of points (the coordinatewise integer sum of a multiset). -/
def colSum {n : Nat} (A : List (Pt n)) (i : Fin n) : Nat := (A.map fun x => (x i).toNat).sum

/-- `S` is a `B_h` set: sums of `h`-element multisets of elements of `S` (lists up to order) are
pairwise distinct. -/
def IsB {n : Nat} (h : Nat) (S : Pt n → Prop) : Prop :=
  ∀ A B : List (Pt n), A.length = h → B.length = h → (∀ x ∈ A, S x) → (∀ x ∈ B, S x) →
    (∀ i, colSum A i = colSum B i) → A.Perm B

/-- A collision between two different `h`-element multisets in `S`. -/
def Coll {n : Nat} (h : Nat) (S : Pt n → Prop) (A B : List (Pt n)) : Prop :=
  A.length = h ∧ B.length = h ∧ (∀ x ∈ A, S x) ∧ (∀ x ∈ B, S x) ∧
    (∀ i, colSum A i = colSum B i) ∧ ¬ A.Perm B

theorem isB_iff {n : Nat} (h : Nat) (S : Pt n → Prop) : IsB h S ↔ ∀ A B, ¬ Coll h S A B := by
  constructor
  · rintro hS A B ⟨h1, h2, h3, h4, h5, h6⟩; exact h6 (hS A B h1 h2 h3 h4 h5)
  · intro hS A B h1 h2 h3 h4 h5
    exact Classical.byContradiction fun h6 => hS A B ⟨h1, h2, h3, h4, h5, h6⟩

theorem Coll.mono {n h : Nat} {S T : Pt n → Prop} (hST : ∀ x, T x → S x) {A B : List (Pt n)}
    (hc : Coll h T A B) : Coll h S A B :=
  ⟨hc.1, hc.2.1, fun x hx => hST x (hc.2.2.1 x hx), fun x hx => hST x (hc.2.2.2.1 x hx), hc.2.2.2.2⟩

theorem isB_mono {n h : Nat} {S T : Pt n → Prop} (hST : ∀ x, T x → S x) (hS : IsB h S) : IsB h T := by
  rw [isB_iff] at *; exact fun A B hc => hS A B (hc.mono hST)

theorem perm_pair_iff {α : Type} {a b c d : α} : [a, b].Perm [c, d] ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ [c, d] := h.mem_iff.1 (by simp)
    simp at ha
    rcases ha with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      have := (List.perm_cons a).1 h
      simpa using List.singleton_perm.1 this
    · right; refine ⟨rfl, ?_⟩
      have := (List.perm_cons a).1 (h.trans (List.Perm.swap a c []))
      simpa using List.singleton_perm.1 this
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ []

/-- For `h = 2` this is the Sidon property. -/
theorem isB_two_iff {n : Nat} (S : Pt n → Prop) : IsB 2 S ↔ IsSidon S := by
  constructor
  · intro hS a b c d ha hb hc hd h
    exact perm_pair_iff.1 (hS [a, b] [c, d] rfl rfl (by simp [ha, hb]) (by simp [hc, hd])
      (fun i => by simp [colSum]; exact h i))
  · intro hS A B hA hB hAS hBS hsum
    match A, B, hA, hB with
    | [a, b], [c, d], _, _ =>
      apply perm_pair_iff.2
      exact hS a b c d (hAS a (by simp)) (hAS b (by simp)) (hBS c (by simp)) (hBS d (by simp))
        (fun i => by have := hsum i; simp [colSum] at this; exact this)

/-! #### List bookkeeping -/

theorem sum_filter_split {α : Type} (L : List α) (P : α → Bool) (f : α → Nat) :
    (L.map f).sum = ((L.filter P).map f).sum + ((L.filter fun x => !P x).map f).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => cases hp : P a <;> simp [hp, ih] <;> omega

theorem length_filter_split {α : Type} (L : List α) (P : α → Bool) :
    L.length = (L.filter P).length + (L.filter fun x => !P x).length := by
  induction L with
  | nil => rfl
  | cons a t ih => cases hp : P a <;> simp [hp, ih] <;> omega

theorem length_filter_eq_sum {α : Type} (L : List α) (P : α → Bool) :
    (L.filter P).length = (L.map fun x => (P x).toNat).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => cases hp : P a <;> simp [hp, ih] <;> omega

theorem sum_congr {α : Type} (L : List α) (f g : α → Nat) (h : ∀ x ∈ L, f x = g x) :
    (L.map f).sum = (L.map g).sum := by rw [List.map_congr_left h]

theorem sum_compl {α : Type} (L : List α) (e P : α → Bool) (h : ∀ x ∈ L, P x = true) :
    (L.map fun x => (e x ^^ P x).toNat).sum + (L.map fun x => (e x).toNat).sum = L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, ha]
    cases e a <;> simp <;> omega

theorem map_left_inv {α : Type} (L : List α) (f g : α → α) (h : ∀ x, g (f x) = x) :
    (L.map f).map g = L := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [h, ih]

theorem filter_filter_self {α : Type} (L : List α) (P : α → Bool) : (L.filter P).filter P = L.filter P := by
  rw [List.filter_filter]; congr 1; funext x; simp

theorem filter_filter_not {α : Type} (L : List α) (P : α → Bool) :
    (L.filter P).filter (fun x => !P x) = [] := by
  rw [List.filter_filter]; induction L with
  | nil => rfl
  | cons a t ih => cases hp : P a <;> simp at ih ⊢ <;> exact ih

theorem filter_not_filter {α : Type} (L : List α) (P : α → Bool) :
    (L.filter (fun x => !P x)).filter P = [] := by
  rw [List.filter_filter]; induction L with
  | nil => rfl
  | cons a t ih => cases hp : P a <;> simp at ih ⊢ <;> exact ih

theorem perm_split {α : Type} (L : List α) (P : α → Bool) :
    L.Perm (L.filter (fun x => !P x) ++ L.filter P) :=
  ((List.filter_append_perm P L).symm).trans List.perm_append_comm

theorem sum_map_zero {α : Type} (L : List α) : (L.map fun _ => (0 : Nat)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Extended column sums, over the `n + 1` coordinates of `(x, 0)`. -/
def colSumE {n : Nat} (A : List (Pt n)) (j : Fin (n + 1)) : Nat := (A.map fun x => (ext x j).toNat).sum

theorem colSumE_eq {n : Nat} {A B : List (Pt n)} (h : ∀ i, colSum A i = colSum B i) (j : Fin (n + 1)) :
    colSumE A j = colSumE B j := by
  rcases fin_cases_last j with ⟨i, rfl⟩ | rfl
  · simpa [colSumE, colSum] using h i
  · simp [colSumE, sum_map_zero]

/-- The multiset `A₀ + B₁` of the proof of Theorem 3.1: the points of `A` with `P = 0` and the
points of `B` with `P = 1`. -/
def side {α : Type} (P : α → Bool) (A B : List α) : List α := A.filter (fun x => !P x) ++ B.filter P

theorem side_length {α : Type} (P : α → Bool) (A B : List α)
    (h : (A.filter P).length = (B.filter P).length) : (side P A B).length = A.length := by
  simp only [side, List.length_append]
  have := length_filter_split A P; omega

/-- The column computation in the proof of Theorem 3.1. -/
theorem side_sum {α : Type} (A B : List α) (P e : α → Bool)
    (hE : (A.map fun x => (e x).toNat).sum = (B.map fun x => (e x).toNat).sum)
    (hP : (A.filter P).length = (B.filter P).length) :
    ((side P A B).map fun x => (e x ^^ P x).toNat).sum
      = ((side P B A).map fun x => (e x ^^ P x).toNat).sum := by
  have z0 : ∀ L : List α, ((L.filter fun x => !P x).map fun x => (e x ^^ P x).toNat).sum
      = ((L.filter fun x => !P x).map fun x => (e x).toNat).sum := by
    intro L; apply sum_congr; intro x hx
    have := (List.mem_filter.1 hx).2; simp at this; simp [this]
  have z1 : ∀ L : List α, ((L.filter P).map fun x => (e x ^^ P x).toNat).sum
      + ((L.filter P).map fun x => (e x).toNat).sum = (L.filter P).length := by
    intro L; apply sum_compl; intro x hx; exact (List.mem_filter.1 hx).2
  have sA := sum_filter_split A P (fun x => (e x).toNat)
  have sB := sum_filter_split B P (fun x => (e x).toNat)
  simp only [side, List.map_append, List.sum_append]
  have := z0 A; have := z0 B; have := z1 A; have := z1 B
  omega

/-! #### The proof of Theorem 3.1 -/

/-- `φ_p` sends a collision to a collision. With `m = p⁻¹(n)`, the multisets
`A' = φ_p(A₀ + B₁)` and `B' = φ_p(B₀ + A₁)` have equal sums: the points with `x_m = 1`
change sides. -/
theorem coll_phi {n h : Nat} (p : Perm (n + 1)) {S : Pt n → Prop} {A B : List (Pt n)}
    (hc : Coll h S A B) : ∃ A' B', Coll h (img (phi p) S) A' B' := by
  obtain ⟨hA, hB, hAS, hBS, hsum, hperm⟩ := hc
  have hE := colSumE_eq hsum
  have hP : (A.filter fun x => ext x (p.g (Fin.last n))).length
      = (B.filter fun x => ext x (p.g (Fin.last n))).length := by
    rw [length_filter_eq_sum, length_filter_eq_sum]; exact hE _
  refine ⟨(side (fun x => ext x (p.g (Fin.last n))) A B).map (phi p),
    (side (fun x => ext x (p.g (Fin.last n))) B A).map (phi p), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, side_length _ _ _ hP, hA]
  · rw [List.length_map, side_length _ _ _ hP.symm, hB]
  · intro y hy
    simp only [side, List.mem_map, List.mem_append, List.mem_filter] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, ?_, rfl⟩
    rcases hx with hx | hx
    · exact hAS x hx.1
    · exact hBS x hx.1
  · intro y hy
    simp only [side, List.mem_map, List.mem_append, List.mem_filter] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, ?_, rfl⟩
    rcases hx with hx | hx
    · exact hBS x hx.1
    · exact hAS x hx.1
  · intro i
    have hphi : ∀ L : List (Pt n), colSum (L.map (phi p)) i
        = (L.map fun x => (ext x (p.g i.castSucc) ^^ ext x (p.g (Fin.last n))).toNat).sum := by
      intro L; simp only [colSum, List.map_map]; rfl
    rw [hphi, hphi]
    exact side_sum A B _ _ (hE _) hP
  · intro hp
    have h1 : (side (fun x => ext x (p.g (Fin.last n))) A B).Perm
        (side (fun x => ext x (p.g (Fin.last n))) B A) := by
      have := hp.map (phi p.inv)
      rwa [map_left_inv _ _ _ (phi_inv_phi p), map_left_inv _ _ _ (phi_inv_phi p)] at this
    have h0 := h1.filter (fun x => !ext x (p.g (Fin.last n)))
    have h1' := h1.filter (fun x => ext x (p.g (Fin.last n)))
    simp only [side, List.filter_append, filter_filter_self, filter_filter_not, filter_not_filter,
      List.append_nil, List.nil_append] at h0 h1'
    exact hperm ((perm_split A _).trans ((h0.append h1'.symm).trans (perm_split B _).symm))

theorem colSum_transl {n : Nat} (A : List (Pt n)) (t : Pt n) (i : Fin n) :
    colSum (A.map (· ^^^ t)) i + (if t i then colSum A i else 0) =
      (if t i then A.length else colSum A i) := by
  induction A with
  | nil => cases t i <;> simp [colSum]
  | cons a l ih =>
    have e1 : colSum ((a :: l).map (· ^^^ t)) i = (a i ^^ t i).toNat + colSum (l.map (· ^^^ t)) i := by
      simp [colSum]
    have e2 : colSum (a :: l) i = (a i).toNat + colSum l i := by simp [colSum]
    rw [e1, e2, List.length_cons]
    revert ih; cases t i <;> cases a i <;> simp <;> omega

/-- Translations send collisions to collisions. -/
theorem coll_transl {n h : Nat} (t : Pt n) {S : Pt n → Prop} {A B : List (Pt n)}
    (hc : Coll h S A B) : ∃ A' B', Coll h (img (· ^^^ t) S) A' B' := by
  obtain ⟨hA, hB, hAS, hBS, hsum, hperm⟩ := hc
  refine ⟨A.map (· ^^^ t), B.map (· ^^^ t), by simp [hA], by simp [hB], ?_, ?_, ?_, ?_⟩
  · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact ⟨x, hAS x hx, rfl⟩
  · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact ⟨x, hBS x hx, rfl⟩
  · intro i
    have a1 := colSum_transl A t i; have b1 := colSum_transl B t i; have := hsum i
    cases ht : t i <;> simp [ht] at a1 b1 <;> omega
  · intro hp
    have := hp.map (· ^^^ t)
    rw [map_left_inv _ _ _ (fun x => pt_xor_xor_cancel x t),
      map_left_inv _ _ _ (fun x => pt_xor_xor_cancel x t)] at this
    exact hperm this

theorem isB_phi {n h : Nat} (p : Perm (n + 1)) {S : Pt n → Prop} (hS : IsB h S) :
    IsB h (img (phi p) S) := by
  rw [isB_iff] at *
  intro A B hc
  obtain ⟨A', B', hc'⟩ := coll_phi p.inv hc
  refine hS A' B' (hc'.mono ?_)
  rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩; rwa [phi_inv_phi]

theorem isB_transl {n h : Nat} (t : Pt n) {S : Pt n → Prop} (hS : IsB h S) :
    IsB h (img (· ^^^ t) S) := by
  rw [isB_iff] at *
  intro A B hc
  obtain ⟨A', B', hc'⟩ := coll_transl t hc
  refine hS A' B' (hc'.mono ?_)
  rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩; show S (z ^^^ t ^^^ t); rwa [pt_xor_xor_cancel]

/-- **Theorem 3.1.** For every `h`, each map `x ↦ φ_p(x) ⊕ t` sends `B_h` sets to `B_h` sets. -/
theorem theorem_3_1 {n : Nat} (h : Nat) (p : Perm (n + 1)) (t : Pt n) {S : Pt n → Prop}
    (hS : IsB h S) : IsB h (img (aff p t) S) := by
  apply isB_mono _ (isB_transl t (isB_phi p hS))
  rintro y ⟨x, hx, rfl⟩; exact ⟨phi p x, ⟨x, hx, rfl⟩, rfl⟩

/-- Theorem 3.1 for finite sets given as lists. -/
theorem theorem_3_1_list {n : Nat} (h : Nat) (p : Perm (n + 1)) (t : Pt n) {L : List (Pt n)}
    (hS : IsB h (· ∈ L)) : IsB h (· ∈ L.map (aff p t)) := by
  apply isB_mono _ (theorem_3_1 h p t hS)
  intro y hy; exact (img_mem_map _ _ _).2 hy

/-- The case `h = 2`: the maps preserve the Sidon property. -/
theorem isSidon_aff {n : Nat} (p : Perm (n + 1)) (t : Pt n) {S : Pt n → Prop} (hS : IsSidon S) :
    IsSidon (img (aff p t) S) := by
  rw [← isB_two_iff] at *; exact theorem_3_1 2 p t hS

end Sidon

namespace Sidon

/-! ### Bad 4-sets go to bad 4-sets (Remark 3.2), possibly with a new pairing -/

private theorem bits4 : ∀ p q r s : Bool, p.toNat + q.toNat = r.toNat + s.toNat →
    (p = q ∧ p = r ∧ p = s) ∨ (p ≠ q ∧ p = r ∧ q = s) ∨ (p ≠ q ∧ q = r ∧ p = s) := by decide
private theorem bool1 : ∀ p a b c d : Bool, a.toNat + b.toNat = c.toNat + d.toNat →
    (a ^^ p).toNat + (b ^^ p).toNat = (c ^^ p).toNat + (d ^^ p).toNat := by decide
private theorem bool2 : ∀ p q a b c d : Bool, p ≠ q → a.toNat + b.toNat = c.toNat + d.toNat →
    (a ^^ p).toNat + (d ^^ q).toNat = (c ^^ p).toNat + (b ^^ q).toNat := by decide
private theorem bool3 : ∀ p q a b c d : Bool, p ≠ q → a.toNat + b.toNat = c.toNat + d.toNat →
    (a ^^ p).toNat + (c ^^ q).toNat = (d ^^ p).toNat + (b ^^ q).toNat := by decide

theorem sumEq_ext {n : Nat} {a b c d : Pt n} (h : SumEq a b c d) (j : Fin (n + 1)) :
    (ext a j).toNat + (ext b j).toNat = (ext c j).toNat + (ext d j).toNat := by
  rcases fin_cases_last j with ⟨i, rfl⟩ | rfl
  · simpa using h i
  · simp

/-- Under `φ_p` a collision `a + b = c + d` becomes a collision for one of the three pairings. -/
theorem sumEq_phi {n : Nat} (p : Perm (n + 1)) {a b c d : Pt n} (h : SumEq a b c d) :
    SumEq (phi p a) (phi p b) (phi p c) (phi p d) ∨ SumEq (phi p a) (phi p c) (phi p b) (phi p d) ∨
      SumEq (phi p a) (phi p d) (phi p b) (phi p c) := by
  have hm := sumEq_ext h (p.g (Fin.last n))
  rcases bits4 _ _ _ _ hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; intro _; simp only [phi]; rw [← h1, ← h2, ← h3]; exact bool1 _ _ _ _ _ (sumEq_ext h _)
  · right; right; intro i; simp only [phi]; rw [← h2, ← h3]
    have := bool2 _ _ _ _ _ _ h1 (sumEq_ext h (p.g i.castSucc)); omega
  · right; left; intro i; simp only [phi]; rw [← h2, ← h3]
    have := bool3 _ _ _ _ _ _ h1 (sumEq_ext h (p.g i.castSucc)); omega

theorem sumEq_transl {n : Nat} (t : Pt n) {a b c d : Pt n} (h : SumEq a b c d) :
    SumEq (a ^^^ t) (b ^^^ t) (c ^^^ t) (d ^^^ t) := fun i => by
  simp only [xor_apply]; exact bool1 _ _ _ _ _ (h i)

theorem sumEq_aff {n : Nat} (p : Perm (n + 1)) (t : Pt n) {a b c d : Pt n} (h : SumEq a b c d) :
    SumEq (aff p t a) (aff p t b) (aff p t c) (aff p t d) ∨
      SumEq (aff p t a) (aff p t c) (aff p t b) (aff p t d) ∨
      SumEq (aff p t a) (aff p t d) (aff p t b) (aff p t c) := by
  rcases sumEq_phi p h with h' | h' | h'
  · exact Or.inl (sumEq_transl t h')
  · exact Or.inr (Or.inl (sumEq_transl t h'))
  · exact Or.inr (Or.inr (sumEq_transl t h'))

/-- Every map `x ↦ φ_p(x) ⊕ t` sends bad 4-sets to bad 4-sets. -/
theorem bad4_aff {n : Nat} (p : Perm (n + 1)) (t : Pt n) {a b c d : Pt n} (h : Bad4 a b c d) :
    Bad4 (aff p t a) (aff p t b) (aff p t c) (aff p t d) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hs⟩ := h
  have ne : ∀ {x y}, x ≠ y → aff p t x ≠ aff p t y := fun hxy e => hxy (aff_injective p t e)
  refine ⟨⟨ne h1, ne h2, ne h3, ne h4, ne h5, ne h6⟩, ?_⟩
  rcases hs with hs | hs | hs
  · exact sumEq_aff p t hs
  · rcases sumEq_aff p t hs with h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'
    · exact Or.inr (Or.inr h'.swap_right)
  · rcases sumEq_aff p t hs with h' | h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inl h'.swap_right
    · exact Or.inr (Or.inl h'.swap_right)

/-! ### Remark 3.2: the theorem fails for uniquely decodable code pairs -/

instance {n : Nat} (a b c d : Pt n) : Decidable (SumEq a b c d) :=
  inferInstanceAs (Decidable (∀ i : Fin n, (a i).toNat + (b i).toNat = (c i).toNat + (d i).toNat))

/-- `(C₁, C₂)` is uniquely decodable: the sums `a + b` with `a ∈ C₁`, `b ∈ C₂` are distinct. -/
def UD {n : Nat} (C1 C2 : List (Pt n)) : Prop :=
  ∀ a ∈ C1, ∀ a' ∈ C1, ∀ b ∈ C2, ∀ b' ∈ C2, SumEq a b a' b' → a = a' ∧ b = b'

instance {n : Nat} (C1 C2 : List (Pt n)) : Decidable (UD C1 C2) := by unfold UD; infer_instance

/-- The point `(x₀, x₁)` of `{0,1}²`, coordinate `0` first. -/
def mk2 (x0 x1 : Bool) : Pt 2 := fun i => if i.val = 0 then x0 else x1

/-- The transposition `(0 2)` of the three coordinates `0, 1, 2`. -/
def p02 : Perm 3 := ⟨fun i => ⟨2 - i.val, by omega⟩, fun i => ⟨2 - i.val, by omega⟩, by decide, by decide⟩

/-- **Remark 3.2.** `C₁ = {00, 11}` and `C₂ = {10, 01}` form a uniquely decodable pair, but their
images `{00, 10}` and `{11, 01}` under `φ_{(0 2)}` do not: `00 + 11 = 10 + 01`. -/
theorem remark_3_2 :
    UD [mk2 false false, mk2 true true] [mk2 true false, mk2 false true] ∧
    [mk2 false false, mk2 true true].map (phi p02) = [mk2 false false, mk2 true false] ∧
    [mk2 true false, mk2 false true].map (phi p02) = [mk2 true true, mk2 false true] ∧
    ¬ UD [mk2 false false, mk2 true false] [mk2 true true, mk2 false true] := by
  decide

/-! ### Conjugation (Section 3) -/

/-- Conjugating `x ↦ φ_p(x) ⊕ t` by `φ_σ` gives `x ↦ φ_{σpσ⁻¹}(x) ⊕ φ_σ(t)`. -/
theorem conj_aff {n : Nat} (σ p : Perm (n + 1)) (t y : Pt n) :
    phi σ (aff p t (phi σ.inv y)) = aff (σ.mul (p.mul σ.inv)) (phi σ t) y := by
  simp only [aff, phi_xor, phi_mul]

/-- `φ_σ` maps a set invariant under `g = φ_p(·) ⊕ t` to one invariant under the conjugate of `g`,
preserving the Sidon property and the size. So conjugate groups admit invariant Sidon sets of the
same sizes. -/
theorem conj_invariant {n : Nat} (σ p : Perm (n + 1)) (t : Pt n) (L : List (Pt n))
    (hinv : ∀ x ∈ L, aff p t x ∈ L) (hS : IsSidon (· ∈ L)) :
    (∀ y ∈ L.map (phi σ), aff (σ.mul (p.mul σ.inv)) (phi σ t) y ∈ L.map (phi σ)) ∧
      IsSidon (· ∈ L.map (phi σ)) ∧ (L.map (phi σ)).length = L.length := by
  refine ⟨?_, ?_, by simp⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [← conj_aff, phi_inv_phi]
    exact List.mem_map.2 ⟨_, hinv x hx, rfl⟩
  · have := isSidon_aff σ (zero n) hS
    apply isSidon_mono _ this
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, by simp [aff, pt_xor_zero]⟩

/-! ## Lemma 9.1: symmetries of odd order -/

/-- Iteration `f^[k]`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_succ' {α : Type} (f : α → α) (k : Nat) (x : α) : iter f k (f x) = iter f (k + 1) x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter] at *; rw [ih]

/-- `x ⊕ g(x) ⊕ ⋯ ⊕ g^{k-1}(x)`. -/
def osum {n : Nat} (g : Pt n → Pt n) (x : Pt n) : Nat → Pt n
  | 0 => zero n
  | k + 1 => osum g x k ^^^ iter g k x

theorem aff_xor {n : Nat} (p : Perm (n + 1)) (t x y : Pt n) :
    aff p t (x ^^^ y) = aff p t x ^^^ aff p t y ^^^ t := by
  funext i; simp only [aff, phi_xor, xor_apply]
  cases phi p x i <;> cases phi p y i <;> cases t i <;> rfl

theorem aff_osum {n : Nat} (p : Perm (n + 1)) (t x : Pt n) (k : Nat) :
    aff p t (osum (aff p t) x k) = osum (aff p t) (aff p t x) k ^^^ (if k % 2 = 0 then t else zero n) := by
  induction k with
  | zero => funext i; simp [osum, aff, phi_zero, zero]
  | succ k ih =>
    simp only [osum]; rw [aff_xor, ih, iter_succ']
    simp only [iter]
    funext i
    have : (k + 1) % 2 = 0 ↔ ¬ k % 2 = 0 := by omega
    by_cases hk : k % 2 = 0 <;> simp [hk, this, zero] <;>
      cases osum (aff p t) (aff p t x) k i <;> cases aff p t (iter (aff p t) k x) i <;> cases t i <;> rfl

theorem osum_shift {n : Nat} (g : Pt n → Pt n) (x : Pt n) (k : Nat) :
    osum g (g x) k ^^^ x = osum g x k ^^^ iter g k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [osum]; rw [iter_succ']
    funext i
    have := congrFun ih i
    simp only [xor_apply] at this ⊢
    simp only [iter] at *
    revert this
    cases osum g (g x) k i <;> cases x i <;> cases osum g x k i <;> cases iter g k x i <;>
      cases g (iter g k x) i <;> simp

/-- **Lemma 9.1.** If `g = φ_p(·) ⊕ t` satisfies `g^q = id` with `q` odd, then `c = Σ_{j<q} g^j(0)`
is fixed by `g`, and conjugating `g` by the translation by `c` gives `φ_p`. -/
theorem lemma_9_1 {n : Nat} (p : Perm (n + 1)) (t : Pt n) (q : Nat) (hq : q % 2 = 1)
    (horder : ∀ x, iter (aff p t) q x = x) :
    ∃ c, aff p t c = c ∧ ∀ y, aff p t (y ^^^ c) ^^^ c = phi p y := by
  refine ⟨osum (aff p t) (zero n) q, ?_, ?_⟩
  · rw [aff_osum]
    have h1 := osum_shift (aff p t) (zero n) q
    rw [horder, pt_xor_zero] at h1
    have h2 : (if q % 2 = 0 then t else zero n) = zero n := by simp [hq]
    rw [h2, pt_xor_zero, h1, pt_xor_zero]
  · intro y
    have hc : aff p t (osum (aff p t) (zero n) q) = osum (aff p t) (zero n) q := by
      rw [aff_osum]
      have h1 := osum_shift (aff p t) (zero n) q
      rw [horder, pt_xor_zero] at h1
      have h2 : (if q % 2 = 0 then t else zero n) = zero n := by simp [hq]
      rw [h2, pt_xor_zero, h1, pt_xor_zero]
    rw [aff_xor, hc]
    funext i; simp only [aff, xor_apply]
    cases phi p y i <;> cases t i <;> cases osum (aff p t) (zero n) q i <;> rfl

end Sidon

namespace Sidon

/-! ## 3. The reduction behind `a(7) = 24` (Section 5) -/

theorem cancel_left {n : Nat} {a b d : Pt n} (h : SumEq a b a d) : b = d :=
  funext fun i => by have := h i; revert this; cases b i <;> cases d i <;> simp
theorem cancel_right {n : Nat} {a b c : Pt n} (h : SumEq a b c b) : a = c :=
  funext fun i => by have := h i; revert this; cases a i <;> cases c i <;> simp

/-- `D(A) ∩ D(B) = ∅`: no difference of two distinct points of `A` is a difference of two distinct
points of `B`. -/
def DiffDisj {n : Nat} (A B : Pt n → Prop) : Prop :=
  ∀ a a' b b', A a → A a' → B b → B b' → a ≠ a' → b ≠ b' → diff a a' ≠ diff b b'

theorem DiffDisj.symm {n : Nat} {A B : Pt n → Prop} (h : DiffDisj A B) : DiffDisj B A :=
  fun b b' a a' hb hb' ha ha' h1 h2 e => h a a' b b' ha ha' hb hb' h2 h1 e.symm

/-- Append a last coordinate. -/
def snoc {n : Nat} (v : Pt n) (b : Bool) : Pt (n + 1) :=
  fun j => if h : j.val < n then v ⟨j.val, h⟩ else b

/-- Delete the last coordinate. -/
def init {n : Nat} (x : Pt (n + 1)) : Pt n := fun i => x i.castSucc

@[simp] theorem init_snoc {n : Nat} (v : Pt n) (b : Bool) : init (snoc v b) = v := by
  funext i; simp [init, snoc]
@[simp] theorem snoc_last {n : Nat} (v : Pt n) (b : Bool) : snoc v b (Fin.last n) = b := by
  simp [snoc]
theorem snoc_init {n : Nat} (x : Pt (n + 1)) : snoc (init x) (x (Fin.last n)) = x := by
  funext j; simp only [snoc, init]
  split
  · rfl
  · congr; exact Fin.ext (by simp; omega)
theorem snoc_inj {n : Nat} {v w : Pt n} {b c : Bool} (h : snoc v b = snoc w c) : v = w ∧ b = c := by
  refine ⟨?_, ?_⟩
  · have := congrArg init h; simpa using this
  · have := congrFun h (Fin.last n); simpa using this

theorem sumEq_snoc {n : Nat} (a b c d : Pt n) (α β γ δ : Bool) :
    SumEq (snoc a α) (snoc b β) (snoc c γ) (snoc d δ) ↔
      SumEq a b c d ∧ α.toNat + β.toNat = γ.toNat + δ.toNat := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.castSucc; simpa [snoc] using this
    · have := h (Fin.last n); simpa using this
  · rintro ⟨h, hl⟩ j
    simp only [snoc]; split
    · exact h _
    · exact hl

/-- The points of `S` with last coordinate `0` (resp. `1`), with that coordinate deleted. -/
def lo {n : Nat} (S : Pt (n + 1) → Prop) : Pt n → Prop := fun v => S (snoc v false)
def hi {n : Nat} (S : Pt (n + 1) → Prop) : Pt n → Prop := fun v => S (snoc v true)

/-- A mixed collision `a + b = c + d` with `a, c ∈ A` and `b, d ∈ B` is trivial when
`D(A) ∩ D(B) = ∅`. -/
theorem mixed_trivial {n : Nat} {A B : Pt n → Prop} (hD : DiffDisj A B) {a b c d : Pt n}
    (ha : A a) (hb : B b) (hc : A c) (hd : B d) (h : SumEq a b c d) : a = c ∧ b = d := by
  by_cases hac : a = c
  · subst hac; exact ⟨rfl, cancel_left h⟩
  · have hbd : d ≠ b := by rintro rfl; exact hac (cancel_right h)
    exact absurd ((diff_eq_iff a c d b).2 h.swap_right) (hD a c d b ha hc hd hb hac hbd)

private theorem bits4' : ∀ p q r s : Bool, p.toNat + q.toNat = r.toNat + s.toNat →
    (p = q ∧ p = r ∧ p = s) ∨ (p ≠ q ∧ p = r ∧ q = s) ∨ (p ≠ q ∧ q = r ∧ p = s) := by decide

/-- **Lemma 5.1** (for every `n`). Split `S ⊆ {0,1}^{n+1}` by the last coordinate into `A'`
(last coordinate `0`) and `B'` (last coordinate `1`). Then `S` is Sidon iff `A'` and `B'` are
Sidon and `D(A') ∩ D(B') = ∅`. -/
theorem lemma_5_1 {n : Nat} (S : Pt (n + 1) → Prop) :
    IsSidon S ↔ IsSidon (lo S) ∧ IsSidon (hi S) ∧ DiffDisj (lo S) (hi S) := by
  constructor
  · intro hS
    have lift : ∀ (β : Bool) a b c d, S (snoc a β) → S (snoc b β) → S (snoc c β) → S (snoc d β) →
        SumEq a b c d → Trivial a b c d := by
      intro β a b c d ha hb hc hd h
      rcases hS _ _ _ _ ha hb hc hd ((sumEq_snoc _ _ _ _ _ _ _ _).2 ⟨h, rfl⟩) with h' | h'
      · exact Or.inl ⟨(snoc_inj h'.1).1, (snoc_inj h'.2).1⟩
      · exact Or.inr ⟨(snoc_inj h'.1).1, (snoc_inj h'.2).1⟩
    refine ⟨fun a b c d => lift false a b c d, fun a b c d => lift true a b c d, ?_⟩
    intro a a' b b' ha ha' hb hb' hne _ e
    have h := (diff_eq_iff a a' b b').1 e
    rcases hS _ _ _ _ ha hb' ha' hb ((sumEq_snoc _ _ _ _ false true false true).2
        ⟨h.swap_right, rfl⟩) with h' | h'
    · exact hne (snoc_inj h'.1).1
    · exact absurd (snoc_inj h'.1).2 (by decide)
  · rintro ⟨hA, hB, hD⟩ x y z w hx hy hz hw h
    obtain ⟨a, α, rfl⟩ : ∃ a α, x = snoc a α := ⟨init x, x (Fin.last n), (snoc_init x).symm⟩
    obtain ⟨b, β, rfl⟩ : ∃ b β, y = snoc b β := ⟨init y, y (Fin.last n), (snoc_init y).symm⟩
    obtain ⟨c, γ, rfl⟩ : ∃ c γ, z = snoc c γ := ⟨init z, z (Fin.last n), (snoc_init z).symm⟩
    obtain ⟨d, δ, rfl⟩ : ∃ d δ, w = snoc d δ := ⟨init w, w (Fin.last n), (snoc_init w).symm⟩
    obtain ⟨hs, hl⟩ := (sumEq_snoc _ _ _ _ _ _ _ _).1 h
    rcases bits4' _ _ _ _ hl with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · subst β; subst γ; subst δ
      have tr : Trivial a b c d := by
        cases α
        · exact hA a b c d hx hy hz hw hs
        · exact hB a b c d hx hy hz hw hs
      rcases tr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · subst γ; subst δ
      left
      cases α <;> cases β
      · exact absurd rfl h1
      · obtain ⟨rfl, rfl⟩ := mixed_trivial hD hx hy hz hw hs; exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := mixed_trivial hD hy hx hw hz hs.swap_left.swap_right; exact ⟨rfl, rfl⟩
      · exact absurd rfl h1
    · subst γ; subst δ
      right
      cases α <;> cases β
      · exact absurd rfl h1
      · obtain ⟨rfl, rfl⟩ := mixed_trivial hD hx hy hw hz hs.swap_right; exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := mixed_trivial hD hy hx hz hw hs.swap_left; exact ⟨rfl, rfl⟩
      · exact absurd rfl h1

/-! ### Lists -/

/-- Pigeonhole: an injective image of a duplicate-free list inside `L`. -/
theorem pigeon {α β : Type} [DecidableEq β] (g : α → β) : ∀ (l : List α) (L : List β), l.Nodup →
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

theorem nodup_map_of_inj {α β : Type} (f : α → β) : ∀ (L : List α), L.Nodup →
    (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup := by
  intro L
  induction L with
  | nil => intros; simp
  | cons a t ih =>
    intro hnd hinj
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    exact hnd.1 ((hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) e) ▸ hx)

/-- **The reduction of Section 5.1.** A Sidon set of size `K` in `{0,1}^{n+1}` gives Sidon sets
`A', B' ⊆ {0,1}^n` with `D(A') ∩ D(B') = ∅`, `|A'| + |B'| = K` and `2|B'| ≥ K` (complementing the
last coordinate if necessary, i.e. exchanging the roles of `A'` and `B'`). -/
theorem reduction {n : Nat} (S : List (Pt (n + 1))) (hnd : S.Nodup) (hS : IsSidon (· ∈ S)) :
    ∃ A B : List (Pt n), A.Nodup ∧ B.Nodup ∧ IsSidon (· ∈ A) ∧ IsSidon (· ∈ B) ∧
      DiffDisj (· ∈ A) (· ∈ B) ∧ A.length + B.length = S.length ∧ S.length ≤ 2 * B.length := by
  obtain ⟨hA, hB, hD⟩ := (lemma_5_1 (· ∈ S)).1 hS
  let P : Pt (n + 1) → Bool := fun x => x (Fin.last n)
  have inj : ∀ (L : List (Pt (n + 1))) (β : Bool), (∀ x ∈ L, P x = β) →
      ∀ x ∈ L, ∀ y ∈ L, init x = init y → x = y := by
    intro L β hL x hx y hy e
    rw [← snoc_init x, ← snoc_init y, e]; congr 1; exact (hL x hx).trans (hL y hy).symm
  let L0 := (S.filter fun x => !P x).map init
  let L1 := (S.filter P).map init
  have h0 : ∀ v ∈ L0, lo (· ∈ S) v := by
    intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    have := List.mem_filter.1 hx; simp [P] at this
    show snoc (init x) false ∈ S; rw [← this.2, snoc_init]; exact this.1
  have h1 : ∀ v ∈ L1, hi (· ∈ S) v := by
    intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    have := List.mem_filter.1 hx; simp [P] at this
    show snoc (init x) true ∈ S; rw [← this.2, snoc_init]; exact this.1
  have n0 : L0.Nodup := nodup_map_of_inj _ _ (hnd.filter _)
    (inj _ false (fun x hx => by have := (List.mem_filter.1 hx).2; simpa using this))
  have n1 : L1.Nodup := nodup_map_of_inj _ _ (hnd.filter _)
    (inj _ true (fun x hx => (List.mem_filter.1 hx).2))
  have hlen : L0.length + L1.length = S.length := by
    simp only [L0, L1, List.length_map]; have := length_filter_split S P; omega
  have s0 : IsSidon (· ∈ L0) := isSidon_mono h0 hA
  have s1 : IsSidon (· ∈ L1) := isSidon_mono h1 hB
  have d01 : DiffDisj (· ∈ L0) (· ∈ L1) := fun a a' b b' ha ha' hb hb' =>
    hD a a' b b' (h0 a ha) (h0 a' ha') (h1 b hb) (h1 b' hb')
  by_cases hc : S.length ≤ 2 * L1.length
  · exact ⟨L0, L1, n0, n1, s0, s1, d01, hlen, hc⟩
  · exact ⟨L1, L0, n1, n0, s1, s0, d01.symm, by omega, by omega⟩

/-- For `n = 7` and `K = 25`: `|B'| ≥ 13`. -/
theorem reduction_a7 (S : List (Pt 7)) (hnd : S.Nodup) (hS : IsSidon (· ∈ S)) (h25 : S.length = 25) :
    ∃ A B : List (Pt 6), A.Nodup ∧ B.Nodup ∧ IsSidon (· ∈ A) ∧ IsSidon (· ∈ B) ∧
      DiffDisj (· ∈ A) (· ∈ B) ∧ 13 ≤ B.length ∧ A.length = 25 - B.length := by
  obtain ⟨A, B, h1, h2, h3, h4, h5, h6, h7⟩ := reduction S hnd hS
  exact ⟨A, B, h1, h2, h3, h4, h5, by omega, by omega⟩

/-! ### Visible symmetries of `{0,1}^6` act on the pair `(A', B')` -/

/-- The visible symmetry `x ↦ σ(x ⊕ t)`. -/
def vis {n : Nat} (σ : Perm n) (t : Pt n) (x : Pt n) : Pt n := fun i => x (σ.g i) ^^ t (σ.g i)

theorem sumEq_vis {n : Nat} (σ : Perm n) (t : Pt n) (a b c d : Pt n) :
    SumEq (vis σ t a) (vis σ t b) (vis σ t c) (vis σ t d) ↔ SumEq a b c d := by
  have key : ∀ p a b c d : Bool, (a ^^ p).toNat + (b ^^ p).toNat = (c ^^ p).toNat + (d ^^ p).toNat ↔
      a.toNat + b.toNat = c.toNat + d.toNat := by decide
  constructor
  · intro h i; have := h (σ.f i); simp only [vis, σ.gf] at this; exact (key _ _ _ _ _).1 this
  · intro h i; exact (key _ _ _ _ _).2 (h (σ.g i))

theorem vis_injective {n : Nat} (σ : Perm n) (t : Pt n) {x y : Pt n} (h : vis σ t x = vis σ t y) : x = y := by
  funext i; have := congrFun h (σ.f i); simp only [vis, σ.gf] at this
  revert this; cases x i <;> cases y i <;> cases t i <;> simp

theorem diff_vis {n : Nat} (σ : Perm n) (t : Pt n) (a a' b b' : Pt n) :
    diff (vis σ t a) (vis σ t a') = diff (vis σ t b) (vis σ t b') ↔ diff a a' = diff b b' := by
  rw [diff_eq_iff, diff_eq_iff, sumEq_vis]

/-- The conditions of Lemma 5.1 are preserved when a visible symmetry is applied to `A'` and `B'`
simultaneously. -/
theorem vis_preserves {n : Nat} (σ : Perm n) (t : Pt n) {A B : Pt n → Prop}
    (hA : IsSidon A) (hD : DiffDisj A B) :
    IsSidon (img (vis σ t) A) ∧ DiffDisj (img (vis σ t) A) (img (vis σ t) B) := by
  constructor
  · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ h
    rcases hA a b c d ha hb hc hd ((sumEq_vis σ t a b c d).1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩ h1 h2 e
    exact hD a a' b b' ha ha' hb hb' (fun h => h1 (h ▸ rfl)) (fun h => h2 (h ▸ rfl))
      ((diff_vis σ t a a' b b').1 e)

/-- Composition and inverses of visible symmetries. -/
theorem vis_comp {n : Nat} (σ τ : Perm n) (t s x : Pt n) :
    vis σ t (vis τ s x) = vis (σ.mul τ) (s ^^^ fun k => t (τ.f k)) x := by
  funext i; simp only [vis, Perm.mul, xor_apply, τ.fg]
  cases x (τ.g (σ.g i)) <;> cases s (τ.g (σ.g i)) <;> cases t (σ.g i) <;> rfl

theorem vis_inv {n : Nat} (σ : Perm n) (t x : Pt n) :
    vis σ.inv (fun j => t (σ.g j)) (vis σ t x) = x := by
  funext i; simp only [vis, Perm.inv, σ.gf]; cases x i <;> cases t i <;> rfl

/-- The canonical form of Section 5.2: the images `σ(T ⊕ t)` with `t ∈ T` are exactly the images of
`T` under the visible group that contain `0`. -/
theorem vis_contains_zero {n : Nat} (σ : Perm n) (t : Pt n) (T : Pt n → Prop) :
    img (vis σ t) T (zero n) ↔ T t := by
  constructor
  · rintro ⟨x, hx, e⟩
    have : x = t := funext fun i => by
      have := congrFun e (σ.f i); simp only [vis, σ.gf, zero] at this
      revert this; cases x i <;> cases t i <;> simp
    exact this ▸ hx
  · intro ht; refine ⟨t, ht, funext fun i => ?_⟩; simp [vis, zero]

/-- ... and the family of these images is the same for all sets in one orbit, so the canonical form
(the smallest of them) depends only on the orbit. -/
theorem vis_orbit {n : Nat} (σ : Perm n) (t : Pt n) (T : Pt n → Prop) :
    (∀ τ s, ∃ τ' s', ∀ y, img (vis τ s) (img (vis σ t) T) y ↔ img (vis τ' s') T y) ∧
    (∀ τ' s', ∃ τ s, ∀ y, img (vis τ' s') T y ↔ img (vis τ s) (img (vis σ t) T) y) := by
  constructor
  · intro τ s
    refine ⟨τ.mul σ, t ^^^ fun k => s (σ.f k), fun y => ?_⟩
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (vis_comp τ σ s t x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨vis σ t x, ⟨x, hx, rfl⟩, vis_comp τ σ s t x⟩
  · intro τ' s'
    refine ⟨τ'.mul σ.inv, (fun j => t (σ.g j)) ^^^ fun k => s' (σ.inv.f k), fun y => ?_⟩
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨vis σ t x, ⟨x, hx, rfl⟩, ?_⟩
      rw [← vis_comp, vis_inv]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [← vis_comp, vis_inv]⟩

/-! ### Soundness of the classification (Section 5.2) and of the extension step (Section 5.3) -/

/-- `v` is compatible with `T`: `v ∉ T` and `T ∪ {v}` is Sidon. -/
def Compat {n : Nat} (T : Pt n → Prop) (v : Pt n) : Prop := ¬ T v ∧ IsSidon (fun x => T x ∨ x = v)

/-- Every Sidon set of size `k + 1` arises from one of size `k` by adding a compatible point. -/
theorem sidon_cons {n : Nat} (v : Pt n) (T : List (Pt n)) (hnd : (v :: T).Nodup)
    (hS : IsSidon (· ∈ v :: T)) : IsSidon (· ∈ T) ∧ Compat (· ∈ T) v := by
  refine ⟨isSidon_mono (fun x hx => List.mem_cons_of_mem _ hx) hS, (List.nodup_cons.1 hnd).1, ?_⟩
  apply isSidon_mono _ hS
  rintro x (hx | rfl)
  · exact List.mem_cons_of_mem _ hx
  · exact List.mem_cons_self ..

/-- The discard rule loses nothing: if `T ⊆ U` with `U` Sidon, every point of `U \ T` is compatible
with `T`, so `|U| ≤ |T| + #(points compatible with T)`. -/
theorem discard_sound {n : Nat} (T U C : List (Pt n)) (hU : U.Nodup) (hS : IsSidon (· ∈ U))
    (hTU : ∀ x ∈ T, x ∈ U) (hC : ∀ v, Compat (· ∈ T) v → v ∈ C) : U.length ≤ T.length + C.length := by
  have : U.length ≤ (T ++ C).length := by
    apply pigeon id U (T ++ C) hU (fun _ _ _ _ h => h)
    intro u hu
    by_cases ht : u ∈ T
    · exact List.mem_append_left _ ht
    · apply List.mem_append_right; apply hC; refine ⟨ht, isSidon_mono ?_ hS⟩
      rintro x (hx | rfl)
      · exact hTU x hx
      · exact hu
  simpa using this

/-- `v ∈ D(T)`. -/
def InD {n : Nat} (T : Pt n → Prop) (v : Fin n → Int) : Prop := ∃ x y, T x ∧ T y ∧ x ≠ y ∧ diff x y = v

theorem diff_neg {n : Nat} {a b c d : Pt n} (h : diff a b = diff c d) : diff b a = diff d c := by
  funext i; have := congrFun h i; simp only [diff] at *; omega

/-- **The extension step (Section 5.3).** Let `A'` be Sidon with `D(A') ∩ D(B') = ∅`, and `w ∉ A'`.
Then `A' ∪ {w}` is Sidon with `D(A' ∪ {w}) ∩ D(B') = ∅` iff no new difference `a - w` (`a ∈ A'`)
lies in `D(A') ∪ D(B')`. Two new differences `w - a` and `a' - w` cannot coincide, since that
would force `2w = a + a'`; so checking each new difference against the used ones is enough. -/
theorem extension_step {n : Nat} (A B : Pt n → Prop) (w : Pt n) (hA : IsSidon A) (hD : DiffDisj A B)
    (hw : ¬ A w) :
    (IsSidon (fun x => A x ∨ x = w) ∧ DiffDisj (fun x => A x ∨ x = w) B) ↔
      ∀ a, A a → ¬ InD A (diff a w) ∧ ¬ InD B (diff a w) := by
  have aw : ∀ a, A a → a ≠ w := fun a ha e => hw (e ▸ ha)
  constructor
  · rintro ⟨h1, h2⟩ a ha
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y, hx, hy, hxy, e⟩
      have := (lemma_2_2 _).1 h1 a w x y (Or.inl ha) (Or.inr rfl) (Or.inl hx) (Or.inl hy) (aw a ha)
        hxy e.symm
      exact hw (this.2 ▸ hy)
    · rintro ⟨x, y, hx, hy, hxy, e⟩
      exact h2 a w x y (Or.inl ha) (Or.inr rfl) hx hy (aw a ha) hxy e.symm
  · intro hnew
    have newA : ∀ a x y, A a → A x → A y → x ≠ y → diff w a ≠ diff x y := by
      intro a x y ha hx hy hxy e; exact (hnew a ha).1 ⟨y, x, hy, hx, Ne.symm hxy, (diff_neg e).symm⟩
    have newA' : ∀ a x y, A a → A x → A y → x ≠ y → diff a w ≠ diff x y := by
      intro a x y ha hx hy hxy e; exact (hnew a ha).1 ⟨x, y, hx, hy, hxy, e.symm⟩
    have cases : ∀ x y, (A x ∨ x = w) → (A y ∨ y = w) → x ≠ y →
        (A x ∧ A y) ∨ (x = w ∧ A y) ∨ (A x ∧ y = w) := by
      rintro x y (hx | hx) (hy | hy) hxy
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact absurd (hx.trans hy.symm) hxy
    refine ⟨?_, ?_⟩
    · rw [lemma_2_2]
      intro x y x' y' hx hy hx' hy' hxy hxy' e
      rcases cases x y hx hy hxy with ⟨ax, ay⟩ | ⟨ex, ay⟩ | ⟨ax, ey⟩ <;>
        rcases cases x' y' hx' hy' hxy' with ⟨ax', ay'⟩ | ⟨ex', ay'⟩ | ⟨ax', ey'⟩
      · exact (lemma_2_2 A).1 hA x y x' y' ax ay ax' ay' hxy hxy' e
      · rw [ex'] at e; exact absurd e.symm (newA y' x y ay' ax ay hxy)
      · rw [ey'] at e; exact absurd e.symm (newA' x' x y ax' ax ay hxy)
      · rw [ex] at e; exact absurd e (newA y x' y' ay ax' ay' hxy')
      · rw [ex, ex'] at e ⊢
        exact ⟨rfl, (cancel_left ((diff_eq_iff _ _ _ _).1 e)).symm⟩
      · rw [ex, ey'] at e
        exact absurd (two_a ((diff_eq_iff _ _ _ _).1 e)).1 (aw x' ax')
      · rw [ey] at e; exact absurd e (newA' x x' y' ax ax' ay' hxy')
      · rw [ey, ex'] at e
        exact absurd (two_a ((diff_eq_iff _ _ _ _).1 e).symm).1 (aw x ax)
      · rw [ey, ey'] at e ⊢
        exact ⟨cancel_right ((diff_eq_iff _ _ _ _).1 e), rfl⟩
    · rintro x y b b' (hx | rfl) (hy | rfl) hb hb' hxy hbb' e
      · exact hD x y b b' hx hy hb hb' hxy hbb' e
      · exact (hnew x hx).2 ⟨b, b', hb, hb', hbb', e.symm⟩
      · exact (hnew y hy).2 ⟨b', b, hb', hb, Ne.symm hbb', (diff_neg e).symm⟩
      · exact hxy rfl

end Sidon

namespace Sidon

/-! ## 4. Searching with prescribed symmetry (Section 6) -/

/-- A group `H` of symmetries of the cube, given by a membership predicate on maps. It contains the
identity, is closed under composition and inverses, and maps bad 4-sets to bad 4-sets. Every
subgroup of the group of Theorem 3.1 is of this kind (`SymGroup.bad_of_aff`). -/
structure SymGroup (n : Nat) where
  mem : (Pt n → Pt n) → Prop
  one : mem id
  comp : ∀ g h, mem g → mem h → mem (fun x => g (h x))
  inv : ∀ g, mem g → ∃ g', mem g' ∧ ∀ x, g' (g x) = x ∧ g (g' x) = x
  bad : ∀ g, mem g → ∀ a b c d, Bad4 a b c d → Bad4 (g a) (g b) (g c) (g d)

/-- The last condition holds automatically for maps of the form `x ↦ φ_p(x) ⊕ t`. -/
theorem SymGroup.bad_of_aff {n : Nat} (mem : (Pt n → Pt n) → Prop)
    (h : ∀ g, mem g → ∃ p t, ∀ x, g x = aff p t x) :
    ∀ g, mem g → ∀ a b c d, Bad4 a b c d → Bad4 (g a) (g b) (g c) (g d) := by
  intro g hg a b c d hb
  obtain ⟨p, t, hpt⟩ := h g hg
  rw [hpt, hpt, hpt, hpt]; exact bad4_aff p t hb

/-- The orbit of `a₀`. -/
def orbit {n : Nat} (H : SymGroup n) (a0 : Pt n) : Pt n → Prop := fun x => ∃ g, H.mem g ∧ g a0 = x

theorem orbit_self {n : Nat} (H : SymGroup n) (a0 : Pt n) : orbit H a0 a0 := ⟨id, H.one, rfl⟩

theorem orbit_invariant {n : Nat} (H : SymGroup n) (a0 : Pt n) {g : Pt n → Pt n} (hg : H.mem g)
    {x : Pt n} (hx : orbit H a0 x) : orbit H a0 (g x) := by
  obtain ⟨h, hh, rfl⟩ := hx; exact ⟨_, H.comp g h hg hh, rfl⟩

theorem Bad4.rot {n : Nat} {a b c d : Pt n} (h : Bad4 a b c d) : Bad4 b c d a := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hs⟩ := h
  refine ⟨⟨h4, h5, Ne.symm h1, h6, Ne.symm h2, Ne.symm h3⟩, ?_⟩
  rcases hs with hs | hs | hs
  · exact Or.inr (Or.inr hs.swap_left)
  · exact Or.inr (Or.inl hs.symm.swap_right)
  · exact Or.inl hs.symm.swap_right

theorem perm_rot {α : Type} (a b c d : α) : [a, b, c, d].Perm [b, c, d, a] :=
  List.perm_append_comm (l₁ := [a]) (l₂ := [b, c, d])

/-- Put the partner of `a` second: `a + b = c + d`. -/
theorem Bad4.partner {n : Nat} {a p q r : Pt n} (h : Bad4 a p q r) :
    ∃ b c d, [p, q, r].Perm [b, c, d] ∧ SumEq a b c d ∧
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hs | hs | hs⟩ := h
  · exact ⟨p, q, r, List.Perm.refl _, hs, h1, h2, h3, h4, h5, h6⟩
  · exact ⟨q, p, r, List.Perm.swap _ _ _, hs, h2, h1, h3, Ne.symm h4, h6, h5⟩
  · refine ⟨r, p, q, ?_, hs, h3, h1, h2, Ne.symm h5, Ne.symm h6, h4⟩
    exact List.perm_append_comm (l₁ := [p, q]) (l₂ := [r])

theorem xor3_comm {n : Nat} (a b c : Pt n) : a ^^^ b ^^^ c = a ^^^ c ^^^ b := by
  funext i; simp only [xor_apply]; cases a i <;> cases b i <;> cases c i <;> rfl

/-- Kind (i) of Proposition 6.1: `a₀ + b = c + d` with `b, c, d ∈ S`. -/
def KindI {n : Nat} (S : Pt n → Prop) (a0 b c d : Pt n) : Prop := S b ∧ S c ∧ S d ∧ SumEq a0 b c d

/-- Kind (ii) of Proposition 6.1: `a ∈ O \ {a₀}`, `b ∈ S`, `c = a₀ ⊕ a ⊕ b ∈ S ∪ O`, and either
`supp(a ⊕ a₀) ⊆ supp(b ⊕ a₀)` (then `a₀ + b = a + c`) or `supp(b ⊕ a₀) ⊆ supp(a ⊕ a₀)`
(then `a₀ + a = b + c`). -/
def KindII {n : Nat} (S O : Pt n → Prop) (a0 a b c : Pt n) : Prop :=
  O a ∧ a ≠ a0 ∧ S b ∧ c = a0 ^^^ a ^^^ b ∧ (S c ∨ O c) ∧
    ((SuppSub (a ^^^ a0) (b ^^^ a0) ∧ SumEq a0 b a c) ∨
      (SuppSub (b ^^^ a0) (a ^^^ a0) ∧ SumEq a0 a b c))

/-- The combinatorial core of Proposition 6.1: a bad 4-set through `a₀` in `S ∪ O` is of kind (i)
or (ii). Here `O ∋ a₀` is Sidon. (That `O` is disjoint from `S` is not needed.) -/
theorem classify {n : Nat} (S O : Pt n → Prop) (a0 : Pt n) (hO0 : O a0) (hO : IsSidon O) {p q r : Pt n} (hQ : Bad4 a0 p q r)
    (hp : S p ∨ O p) (hq : S q ∨ O q) (hr : S r ∨ O r) :
    ∃ x y z, [p, q, r].Perm [x, y, z] ∧ (KindI S a0 x y z ∨ KindII S O a0 x y z) := by
  obtain ⟨b, c, d, hperm, hs, ⟨h1, h2, h3, h4, h5, h6⟩⟩ := hQ.partner
  have mem : ∀ v ∈ [b, c, d], S v ∨ O v := by
    intro v hv
    rcases List.mem_cons.1 ((hperm.mem_iff).2 hv) with rfl | hv
    · exact hp
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hq
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hr
    · simp at hv
  have hb := mem b (by simp); have hc := mem c (by simp); have hd := mem d (by simp)
  have hxor : d = a0 ^^^ c ^^^ b := xor_of_sumEq hs
  have hsupp : SuppSub (c ^^^ a0) (b ^^^ a0) := by
    have := (lemma_2_3 a0 c b).1; rw [← hxor] at this; exact this hs
  by_cases sb : S b
  · by_cases sc : S c
    · by_cases sd : S d
      · exact ⟨b, c, d, hperm, Or.inl ⟨sb, sc, sd, hs⟩⟩
      · -- `d ∈ O`: kind (ii) with `a = d`, `b = b`, `c = c`
        have od : O d := hd.resolve_left sd
        have hs' := hs.swap_right
        have hxor' : c = a0 ^^^ d ^^^ b := xor_of_sumEq hs'
        have hsupp' : SuppSub (d ^^^ a0) (b ^^^ a0) := by
          have := (lemma_2_3 a0 d b).1; rw [← hxor'] at this; exact this hs'
        refine ⟨d, b, c, ?_, Or.inr ⟨od, Ne.symm h3, sb, hxor', Or.inl sc, Or.inl ⟨hsupp', hs'⟩⟩⟩
        exact hperm.trans (List.perm_append_comm (l₁ := [b, c]) (l₂ := [d]))
    · -- `c ∈ O`: kind (ii) with `a = c`
      have oc : O c := hc.resolve_left sc
      exact ⟨c, b, d, hperm.trans (List.Perm.swap _ _ _),
        Or.inr ⟨oc, Ne.symm h2, sb, hxor, hd, Or.inl ⟨hsupp, hs⟩⟩⟩
  · -- the partner `b` of `a₀` lies in `O`; then `c` or `d` lies in `S`, since `O` is Sidon
    have ob : O b := hb.resolve_left sb
    by_cases sc : S c
    · refine ⟨b, c, d, hperm, Or.inr ⟨ob, Ne.symm h1, sc, by rw [hxor, xor3_comm], hd,
        Or.inr ⟨hsupp, hs⟩⟩⟩
    · by_cases sd : S d
      · have hs' := hs.swap_right
        have hxor' : c = a0 ^^^ d ^^^ b := xor_of_sumEq hs'
        have hsupp' : SuppSub (d ^^^ a0) (b ^^^ a0) := by
          have := (lemma_2_3 a0 d b).1; rw [← hxor'] at this; exact this hs'
        refine ⟨b, d, c, hperm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)),
          Or.inr ⟨ob, Ne.symm h1, sd, by rw [hxor', xor3_comm], hc, Or.inr ⟨hsupp', hs'⟩⟩⟩
      · exfalso
        rcases hO a0 b c d hO0 ob (hc.resolve_left sc) (hd.resolve_left sd) hs with h | h
        · exact h2 h.1
        · exact h3 h.1

/-- **Proposition 6.1.** Let `S` be a union of `H`-orbits and `O` a usable (Sidon) orbit with
representative `a₀`. Every bad 4-set in `S ∪ O` that meets `O` is the image under `H` of a
bad 4-set through `a₀` of kind (i) or (ii). -/
theorem prop_6_1 {n : Nat} (H : SymGroup n) (S : Pt n → Prop)
    (hS : ∀ g, H.mem g → ∀ x, S x → S (g x)) (a0 : Pt n) (hO : IsSidon (orbit H a0))
    {q1 q2 q3 q4 : Pt n} (hQ : Bad4 q1 q2 q3 q4)
    (hmem : ∀ q ∈ [q1, q2, q3, q4], S q ∨ orbit H a0 q)
    (hmeet : ∃ q ∈ [q1, q2, q3, q4], orbit H a0 q) :
    ∃ g, H.mem g ∧ ∃ x y z, [q1, q2, q3, q4].Perm [g a0, g x, g y, g z] ∧
      (KindI S a0 x y z ∨ KindII S (orbit H a0) a0 x y z) := by
  -- rotate the bad 4-set so that a point of `O` comes first
  have rot : ∃ q r s u, [q1, q2, q3, q4].Perm [q, r, s, u] ∧ Bad4 q r s u ∧ orbit H a0 q := by
    obtain ⟨q, hq, hqO⟩ := hmeet
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨_, _, _, _, List.Perm.refl _, hQ, hqO⟩
    · exact ⟨_, _, _, _, perm_rot _ _ _ _, hQ.rot, hqO⟩
    · exact ⟨_, _, _, _, (perm_rot _ _ _ _).trans (perm_rot _ _ _ _), hQ.rot.rot, hqO⟩
    · exact ⟨_, _, _, _, (perm_rot _ _ _ _).trans ((perm_rot _ _ _ _).trans (perm_rot _ _ _ _)),
        hQ.rot.rot.rot, hqO⟩
  obtain ⟨q, r, s, u, hperm, hbad, g, hg, rfl⟩ := rot
  obtain ⟨g', hg', hinv⟩ := H.inv g hg
  have hb' := H.bad g' hg' _ _ _ _ hbad
  rw [(hinv a0).1] at hb'
  have memT : ∀ v ∈ [r, s, u], S (g' v) ∨ orbit H a0 (g' v) := by
    intro v hv
    rcases hmem v ((hperm.mem_iff).2 (List.mem_cons_of_mem _ hv)) with h | h
    · exact Or.inl (hS g' hg' v h)
    · exact Or.inr (orbit_invariant H a0 hg' h)
  obtain ⟨x, y, z, hp, hk⟩ := classify S (orbit H a0) a0 (orbit_self H a0) hO hb'
    (memT r (by simp)) (memT s (by simp)) (memT u (by simp))
  refine ⟨g, hg, x, y, z, hperm.trans ?_, hk⟩
  have := (hp.map g).cons (g a0)
  simp only [List.map_cons, List.map_nil, (hinv _).2] at this
  exact this

/-- **Lemma 6.2.** An orbit `O` with representative `a₀` is Sidon iff there are no distinct
`x, y ∈ O \ {a₀}` with `supp(y ⊕ a₀) ⊆ supp(x ⊕ a₀)` and `a₀ ⊕ x ⊕ y ∈ O`. -/
theorem lemma_6_2 {n : Nat} (H : SymGroup n) (a0 : Pt n) :
    IsSidon (orbit H a0) ↔ ¬ ∃ x y, orbit H a0 x ∧ orbit H a0 y ∧ x ≠ a0 ∧ y ≠ a0 ∧ x ≠ y ∧
      SuppSub (y ^^^ a0) (x ^^^ a0) ∧ orbit H a0 (a0 ^^^ x ^^^ y) := by
  constructor
  · rintro hO ⟨x, y, hx, hy, hxa, hya, hxy, hsub, hz⟩
    have h := (lemma_2_3 a0 y x).2 hsub
    rw [← xor3_comm] at h
    rcases hO a0 x y _ (orbit_self H a0) hx hy hz h with h' | h'
    · exact hya h'.1.symm
    · exact hxy h'.2
  · intro hno
    rw [isSidon_iff_no_bad4]
    intro q1 q2 q3 q4 h1 h2 h3 h4 hbad
    obtain ⟨g, hg, rfl⟩ := h1
    obtain ⟨g', hg', hinv⟩ := H.inv g hg
    have hb' := H.bad g' hg' _ _ _ _ hbad
    rw [(hinv a0).1] at hb'
    obtain ⟨b, c, d, hperm, hs, ⟨e1, e2, e3, e4, e5, e6⟩⟩ := hb'.partner
    have inO : ∀ v ∈ [b, c, d], orbit H a0 v := by
      intro v hv
      have hv' := (hperm.mem_iff).2 hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv'
      rcases hv' with rfl | rfl | rfl
      · exact orbit_invariant H a0 hg' h2
      · exact orbit_invariant H a0 hg' h3
      · exact orbit_invariant H a0 hg' h4
    have hxor : d = a0 ^^^ c ^^^ b := xor_of_sumEq hs
    have hsupp : SuppSub (c ^^^ a0) (b ^^^ a0) := by
      have := (lemma_2_3 a0 c b).1; rw [← hxor] at this; exact this hs
    exact hno ⟨b, c, inO b (by simp), inO c (by simp), Ne.symm e1, Ne.symm e2, e4, hsupp,
      by rw [xor3_comm, ← hxor]; exact inO d (by simp)⟩

end Sidon

namespace Sidon

/-! ## 5. Upper bounds (Section 4), on integer-encoded points -/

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

/-- `Σ_{x,y ∈ S} Σ_{f ∈ F} f(x) f(y) = Σ_{f ∈ F} (Σ_{x ∈ S} f(x))²`. -/
theorem kF_sum_eq (F : List (Nat → Int)) (S : List Nat) :
    lsum S (fun x => lsum S (fun y => kF F x y)) = lsum F (fun f => lsum S f * lsum S f) := by
  unfold kF
  have h1 : (lsum S fun x => lsum S fun y => lsum F fun f => f x * f y)
      = lsum S (fun x => lsum F (fun f => lsum S fun y => f x * f y)) :=
    lsum_congr _ _ _ (fun x _ => lsum_swap S F (fun y f => f x * f y))
  rw [h1, lsum_swap]
  apply lsum_congr; intro f _
  rw [← lsum_mul_right]
  exact lsum_congr _ _ _ (fun x _ => lsum_mul_left S (f x) f)

theorem kF_sum_nonneg (F : List (Nat → Int)) (S : List Nat) :
    0 ≤ lsum S (fun x => lsum S (fun y => kF F x y)) := by
  rw [kF_sum_eq]; exact lsum_nonneg _ _ (fun f _ => sq_nonneg' _)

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


/-! ## Counting pairs with a given XOR -/

def bit (x i : Nat) : Nat := if x.testBit i then 1 else 0

/-- `S` is a Sidon set in `{0,1}^n`, for points encoded as integers `x < 2^n` whose `i`-th
coordinate is the `i`-th binary digit (Section 1.3). -/
def SidonN (n : Nat) (S : List Nat) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    (∀ i < n, bit a i + bit b i = bit c i + bit d i) → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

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
      simp only [hc, ↓reduceIte, List.mem_append]; right
      exact List.mem_map.2 ⟨v / 2, hwm, by omega⟩
    · have hm : v ∈ (subs n (c / 2)).map (2 * ·) := List.mem_map.2 ⟨v / 2, hwm, by omega⟩
      split
      · exact List.mem_append.2 (Or.inl hm)
      · exact hm

theorem length_filter_split2 {α : Type} (l : List α) (p q : α → Bool) :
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
variable (n : Nat) (S : List Nat) (hnd : S.Nodup) (hb : ∀ x ∈ S, x < 2 ^ n) (hs : SidonN n S)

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
  have hsp := length_filter_split2 S (fun x => decide (x ^^^ u ∈ S)) (fun x => decide (x < x ^^^ u))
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


end Sidon

namespace Sidon

/-! ### Krawtchouk polynomials (Section 4.2) -/

/-- Multiplication of a coefficient sequence by `1 + a t`. -/
def mulT (a : Int) (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | k + 1 => f (k + 1) + a * f k

theorem step_coeff (a : Int) (cs : List Int) :
    (fun k => (step a 0 cs).getD k 0) = mulT a (fun k => cs.getD k 0) := by
  funext k; rw [step_getD]; cases k <;> simp [mulT]

theorem mulT_comm (a b : Int) (f : Nat → Int) : mulT a (mulT b f) = mulT b (mulT a f) := by
  funext k
  cases k with
  | zero => rfl
  | succ k => cases k <;> simp only [mulT] <;> grind

/-- Coefficients of `(1 + t)^m`. -/
def kpPlus : Nat → List Int
  | 0 => [1]
  | m + 1 => step 1 0 (kpPlus m)

/-- Coefficients of `(1 - t)^d (1 + t)^m`. -/
def kp : Nat → Nat → List Int
  | 0, m => kpPlus m
  | d + 1, m => step (-1) 0 (kp d m)

/-- The Krawtchouk polynomial of Section 4.2: `K_k(d)` is the coefficient of `t^k` in
`(1 - t)^d (1 + t)^{n-d}`. -/
def Kraw (n k d : Nat) : Int := (kp d (n - d)).getD k 0

theorem mulT_one_kp (d m : Nat) :
    mulT 1 (fun k => (kp d m).getD k 0) = fun k => (kp d (m + 1)).getD k 0 := by
  induction d with
  | zero => simp only [kp, kpPlus]; rw [step_coeff]
  | succ d ih =>
    simp only [kp]; rw [step_coeff, step_coeff, mulT_comm, ih]

/-- Number of `1`s among the lowest `i` bits, counted from the top. -/
theorem popn_succ' (i u : Nat) : popn (i + 1) u = popn i u + (if u.testBit i then 1 else 0) := by
  induction i generalizing u with
  | zero => simp only [popn, Nat.testBit_zero]; split <;> simp_all <;> omega
  | succ i ih =>
    show u % 2 + popn (i + 1) (u / 2) = u % 2 + popn i (u / 2) + _
    rw [ih, Nat.testBit_succ]; omega

theorem popn_le (i u : Nat) : popn i u ≤ i := by
  induction i generalizing u with
  | zero => simp [popn]
  | succ i ih => simp only [popn]; have := ih (u / 2); omega

/-- `K_k(wt u)` is the `k`-th coefficient of `∏_{i<n} (1 + (-1)^{u_i} t)` (proof of Lemma 4.2). -/
theorem ee_eq_kraw (u n k : Nat) : ee u n k = Kraw n k (popn n u) := by
  have key : ∀ i, (fun k => (Ev u i).getD k 0) = fun k => (kp (popn i u) (i - popn i u)).getD k 0 := by
    intro i
    induction i with
    | zero => simp only [popn, Nat.sub_self]; rfl
    | succ i ih =>
      simp only [Ev]; rw [step_coeff, ih, popn_succ']
      have hle := popn_le i u
      unfold vv
      split
      · rw [show i + 1 - (popn i u + 1) = i - popn i u by omega]; simp only [kp]; rw [step_coeff]
      · simp only [Nat.add_zero]
        rw [mulT_one_kp, show i + 1 - popn i u = i - popn i u + 1 by omega]
  unfold ee Kraw; exact congrFun (key n) k

/-! ### Sums over the cube, grouped by weight -/

/-- Binomial coefficients. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero : ∀ n k, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by simp only [binom, binom_eq_zero n k (by omega), binom_eq_zero n (k + 1) (by omega)]

theorem lsum_range_succ (m : Nat) (g : Nat → Int) :
    lsum (List.range (m + 1)) g = lsum (List.range m) g + g m := by
  rw [List.range_succ, lsum_append]; simp [lsum_cons, lsum_nil]

theorem lsum_range_succ_front (m : Nat) (g : Nat → Int) :
    lsum (List.range (m + 1)) g = g 0 + lsum (List.range m) (fun d => g (d + 1)) := by
  rw [List.range_succ_eq_map, lsum_cons, lsum_map]

theorem lsum_range_double (M : Nat) (g : Nat → Int) :
    lsum (List.range (2 * M)) g = lsum (List.range M) (fun v => g (2 * v) + g (2 * v + 1)) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, lsum_range_succ, lsum_range_succ, ih,
      lsum_range_succ]; omega

theorem popn_even (n v : Nat) : popn (n + 1) (2 * v) = popn n v := by
  show (2 * v) % 2 + popn n (2 * v / 2) = _
  rw [show 2 * v / 2 = v by omega]; omega

theorem popn_odd (n v : Nat) : popn (n + 1) (2 * v + 1) = popn n v + 1 := by
  show (2 * v + 1) % 2 + popn n ((2 * v + 1) / 2) = _
  rw [show (2 * v + 1) / 2 = v by omega]; omega

/-- `Σ_{u ∈ {0,1}^n} f(wt u) = Σ_d C(n,d) f(d)`. -/
theorem weight_sum (n : Nat) (f : Nat → Int) :
    lsum (List.range (2 ^ n)) (fun u => f (popn n u)) =
      lsum (List.range (n + 1)) (fun d => (binom n d : Int) * f d) := by
  induction n generalizing f with
  | zero => simp [lsum, popn, binom]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm, lsum_range_double]
    simp only [popn_even, popn_odd]
    rw [lsum_add, ih f, ih (fun d => f (d + 1))]
    rw [lsum_range_succ_front (n + 1)]
    simp only [binom]
    have e : (lsum (List.range (n + 1)) fun d => ((binom n d + binom n (d + 1) : Nat) : Int) * f (d + 1))
        = lsum (List.range (n + 1)) (fun d => (binom n d : Int) * f (d + 1))
          + lsum (List.range (n + 1)) (fun d => (binom n (d + 1) : Int) * f (d + 1)) := by
      rw [← lsum_add]; apply lsum_congr; intro d _; push_cast; rw [Int.add_mul]
    rw [e, lsum_range_succ_front n (fun d => (binom n d : Int) * f d),
      lsum_range_succ n (fun d => (binom n (d + 1) : Int) * f (d + 1)), binom_eq_zero n (n + 1) (by omega)]
    simp [binom]; omega

/-- The number of `u ∈ {0,1}^n` of weight `d` is `C(n, d)`. -/
theorem count_weight (n d : Nat) (hd : d ≤ n) :
    lsum (List.range (2 ^ n)) (fun u => if popn n u = d then 1 else 0) = binom n d := by
  rw [weight_sum n (fun w => if w = d then 1 else 0)]
  have : ∀ (R : List Nat), R.Nodup → lsum R (fun w => (binom n w : Int) * if w = d then 1 else 0)
      = if d ∈ R then (binom n d : Int) else 0 := by
    intro R
    induction R with
    | nil => intro; rfl
    | cons a t ih =>
      intro h; rw [List.nodup_cons] at h; rw [lsum_cons, ih h.2]
      by_cases had : a = d
      · subst had; simp [h.1]
      · simp [had, Ne.symm had]
  rw [this _ List.nodup_range]; simp; omega

/-! ### The distance distribution -/

/-- `N_d`: the number of ordered pairs `(x, y) ∈ S²` at Hamming distance `d`. -/
def Nd (n : Nat) (S : List Nat) (d : Nat) : Int :=
  lsum S (fun x => lsum S (fun y => if popn n (x ^^^ y) = d then 1 else 0))

theorem Nd_nonneg (n : Nat) (S : List Nat) (d : Nat) : 0 ≤ Nd n S d :=
  lsum_nonneg _ _ (fun _ _ => lsum_nonneg _ _ (fun _ _ => by split <;> omega))

/-- Regrouping a sum over pairs by distance. -/
theorem regroup_d (n : Nat) (S : List Nat) (F : Nat → Int) :
    lsum S (fun x => lsum S (fun y => F (popn n (x ^^^ y)))) =
      lsum (List.range (n + 1)) (fun d => Nd n S d * F d) := by
  have pick : ∀ w, w ≤ n → F w = lsum (List.range (n + 1)) (fun d => (if w = d then 1 else 0) * F d) := by
    intro w hw
    have : ∀ (R : List Nat), R.Nodup → lsum R (fun d => (if w = d then 1 else 0) * F d)
        = if w ∈ R then F w else 0 := by
      intro R
      induction R with
      | nil => intro; rfl
      | cons a t ih =>
        intro h; rw [List.nodup_cons] at h; rw [lsum_cons, ih h.2]
        by_cases haw : w = a
        · subst haw; simp [h.1]
        · simp [haw]
    rw [this _ List.nodup_range]; simp; omega
  calc lsum S (fun x => lsum S (fun y => F (popn n (x ^^^ y))))
      = lsum S (fun x => lsum S (fun y => lsum (List.range (n + 1))
          (fun d => (if popn n (x ^^^ y) = d then 1 else 0) * F d))) :=
        lsum_congr _ _ _ (fun x _ => lsum_congr _ _ _ (fun y _ => pick _ (popn_le _ _)))
    _ = lsum S (fun x => lsum (List.range (n + 1)) (fun d => lsum S
          (fun y => (if popn n (x ^^^ y) = d then 1 else 0) * F d))) :=
        lsum_congr _ _ _ (fun x _ => lsum_swap _ _ _)
    _ = lsum (List.range (n + 1)) (fun d => lsum S (fun x => lsum S
          (fun y => (if popn n (x ^^^ y) = d then 1 else 0) * F d))) := lsum_swap _ _ _
    _ = _ := by
        apply lsum_congr; intro d _; unfold Nd; rw [← lsum_mul_right]
        apply lsum_congr; intro x _; rw [← lsum_mul_right]

theorem sum_Nd (n : Nat) (S : List Nat) :
    lsum (List.range (n + 1)) (fun d => Nd n S d) = S.length * S.length := by
  have := regroup_d n S (fun _ => 1)
  simp only [Int.mul_one] at this
  rw [← this, lsum_const]; congr 1
  rw [lsum_const, Int.mul_one]

theorem popn_zero_arg (n : Nat) : popn n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show 0 % 2 + popn n (0 / 2) = 0; rw [Nat.zero_div, ih]

theorem popn_eq_zero (n z : Nat) (hz : z < 2 ^ n) (h : popn n z = 0) : z = 0 := by
  induction n generalizing z with
  | zero => simp at hz; omega
  | succ n ih =>
    simp only [popn] at h
    have := ih (z / 2) (by rw [Nat.pow_succ] at hz; omega) (by omega)
    omega

theorem xor_eq_zero_iff (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    have := congrArg (fun z => z.testBit i) h; simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this; cases x.testBit i <;> cases y.testBit i <;> simp
  · rintro rfl; exact Nat.xor_self x

theorem Nd_zero (n : Nat) (S : List Nat) (hnd : S.Nodup) (hb : ∀ x ∈ S, x < 2 ^ n) :
    Nd n S 0 = S.length := by
  unfold Nd
  have ind : ∀ x, x ∈ S → lsum S (fun y => if popn n (x ^^^ y) = 0 then 1 else 0) = 1 := by
    intro x hx
    have e : ∀ y ∈ S, (if popn n (x ^^^ y) = 0 then (1 : Int) else 0) = if y = x then 1 else 0 := by
      intro y hy
      have : popn n (x ^^^ y) = 0 ↔ y = x := by
        constructor
        · intro h; exact ((xor_eq_zero_iff x y).1 (popn_eq_zero n _ (Nat.xor_lt_two_pow (hb x hx) (hb y hy)) h)).symm
        · rintro rfl; rw [Nat.xor_self, popn_zero_arg]
      by_cases h : y = x
      · have h' := this.2 h; rw [ite_eq_left h', ite_eq_left h]
      · have h' : ¬ popn n (x ^^^ y) = 0 := fun e => h (this.1 e); simp [h, h']
    rw [lsum_congr _ _ _ e]
    have : ∀ L : List Nat, L.Nodup → lsum L (fun y => if y = x then 1 else 0) = if x ∈ L then 1 else 0 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons a l ih =>
        intro h; rw [List.nodup_cons] at h; rw [lsum_cons, ih h.2]
        by_cases hax : a = x
        · subst hax; simp [h.1]
        · simp [hax, Ne.symm hax]
    rw [this S hnd]; simp [hx]
  rw [lsum_congr _ _ _ ind, lsum_const, Int.mul_one]

theorem popn_compl (n u : Nat) : popn n ((2 ^ n - 1) ^^^ u) = n - popn n u := by
  have key : ∀ i, i ≤ n → popn i ((2 ^ n - 1) ^^^ u) + popn i u = i := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [popn_succ', popn_succ', Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      have := ih (by omega)
      have hlt : decide (i < n) = true := by simp; omega
      rw [hlt]; cases u.testBit i <;> simp <;> omega
  have := key n (Nat.le_refl _); omega

/-- **Lemma 4.1.** For a Sidon set and `1 ≤ d ≤ n`, `N_d ≤ C(n,d) · min(2^d, 2^{n+1-d})`. -/
theorem lemma_4_1 (n : Nat) (S : List Nat) (hnd : S.Nodup) (hb : ∀ x ∈ S, x < 2 ^ n)
    (hs : SidonN n S) (d : Nat) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    Nd n S d ≤ (binom n d * min (2 ^ d) (2 ^ (n + 1 - d)) : Nat) := by
  have h1 := regroup n S hnd hb (fun u => if popn n u = d then 1 else 0)
  unfold Nd; rw [h1]
  have h2 : lsum (List.range (2 ^ n)) (fun u => (if popn n u = d then (1 : Int) else 0) * ((lu S u).length : Int))
      ≤ lsum (List.range (2 ^ n)) (fun u => (if popn n u = d then (1 : Int) else 0) *
          (min (2 ^ d) (2 ^ (n + 1 - d)) : Nat)) := by
    apply lsum_le; intro u hu; rw [List.mem_range] at hu
    by_cases hw : popn n u = d
    · simp only [hw, ↓reduceIte, Int.one_mul]
      have hu0 : u ≠ 0 := by rintro rfl; rw [popn_zero_arg] at hw; omega
      have c1 := cap_diff n S hnd hs u hu hu0
      have c2 := cap_sum n S hnd hb hs u hu hu0
      rw [popn_compl n u, hw] at c2; rw [hw] at c1
      have : 2 * 2 ^ (n - d) = 2 ^ (n + 1 - d) := by
        rw [show n + 1 - d = (n - d) + 1 by omega, Nat.pow_succ]; omega
      exact Int.ofNat_le.2 (Nat.le_min.2 ⟨c1, this ▸ c2⟩)
    · simp [hw]
  refine Int.le_trans h2 ?_
  have h3 := weight_sum n (fun w => (if w = d then (1 : Int) else 0) * (min (2 ^ d) (2 ^ (n + 1 - d)) : Nat))
  rw [h3]
  have : ∀ (R : List Nat), R.Nodup → lsum R (fun w => (binom n w : Int) * ((if w = d then (1 : Int) else 0) *
      (min (2 ^ d) (2 ^ (n + 1 - d)) : Nat))) = if d ∈ R then ((binom n d * min (2 ^ d) (2 ^ (n + 1 - d)) : Nat) : Int) else 0 := by
    intro R
    induction R with
    | nil => intro; rfl
    | cons a t ih =>
      intro h; rw [List.nodup_cons] at h; rw [lsum_cons, ih h.2]
      by_cases had : a = d
      · subst had; simp [h.1]
      · simp [had, Ne.symm had]
  rw [this _ List.nodup_range]; simp; omega

/-- **Lemma 4.2 (Delsarte).** `Σ_d N_d K_k(d) ≥ 0`. -/
theorem lemma_4_2 (n : Nat) (S : List Nat) (k : Nat) :
    0 ≤ lsum (List.range (n + 1)) (fun d => Nd n S d * Kraw n k d) := by
  rw [← regroup_d]
  have := kF_sum_nonneg (Fs n k) S
  refine Int.le_trans this (Int.le_of_eq ?_)
  apply lsum_congr; intro x _; apply lsum_congr; intro y _
  rw [kF_Fs, ee_eq_kraw]

end Sidon

namespace Sidon

/-! ### Theorem 4.3: the linear programming bound -/

/-- `c₀ = K` and `c_d = C(n,d) · min(2^d, 2^{n+1-d})` for `d ≥ 1`. -/
def cap (n K d : Nat) : Nat := if d = 0 then K else binom n d * min (2 ^ d) (2 ^ (n + 1 - d))

/-- `P(d) = Σ_k α_k K_k(d)`, for a certificate given as a list of pairs `(k, α_k)`; `α_k ∈ ℕ`. -/
def Pd (α : List (Nat × Nat)) (n d : Nat) : Int := lsum α (fun p => (p.2 : Int) * Kraw n p.1 d)

/-- `V = λK² + Σ_{d=0}^n c_d max(0, P(d) − λ)`. -/
def Vval (n K : Nat) (α : List (Nat × Nat)) (lam : Int) : Int :=
  lam * K * K + lsum (List.range (n + 1)) (fun d => (cap n K d : Int) * max 0 (Pd α n d - lam))

theorem sidonN_mono {n : Nat} {S T : List Nat} (h : ∀ x ∈ T, x ∈ S) (hs : SidonN n S) : SidonN n T :=
  fun a ha b hb c hc d hd e => hs a (h a ha) b (h b hb) c (h c hc) d (h d hd) e

theorem Nd_le_cap (n : Nat) (S : List Nat) (hnd : S.Nodup) (hb : ∀ x ∈ S, x < 2 ^ n)
    (hs : SidonN n S) (d : Nat) (hd : d ≤ n) : Nd n S d ≤ cap n S.length d := by
  unfold cap
  split
  · rename_i h; subst h; rw [Nd_zero n S hnd hb]; exact Int.le_refl _
  · exact lemma_4_1 n S hnd hb hs d (by omega) hd

theorem delsarte_P (n : Nat) (S : List Nat) (α : List (Nat × Nat)) :
    0 ≤ lsum (List.range (n + 1)) (fun d => Nd n S d * Pd α n d) := by
  unfold Pd
  have : lsum (List.range (n + 1)) (fun d => Nd n S d * lsum α (fun p => (p.2 : Int) * Kraw n p.1 d))
      = lsum α (fun p => (p.2 : Int) * lsum (List.range (n + 1)) (fun d => Nd n S d * Kraw n p.1 d)) := by
    rw [lsum_congr _ _ (fun d => lsum α (fun p => (p.2 : Int) * (Nd n S d * Kraw n p.1 d)))
      (fun d _ => by rw [← lsum_mul_left]; apply lsum_congr; intro p _; grind), lsum_swap]
    apply lsum_congr; intro p _; rw [lsum_mul_left]
  rw [this]
  exact lsum_nonneg _ _ (fun p _ => Int.mul_nonneg (Int.natCast_nonneg _) (lemma_4_2 n S p.1))

/-- **Theorem 4.3.** If `α_k ≥ 0` and `λ` make `V < 0`, then every Sidon set in `{0,1}^n` has fewer
than `K` elements, i.e. `a(n) ≤ K - 1`. -/
theorem theorem_4_3 (n K : Nat) (α : List (Nat × Nat)) (lam : Int) (hV : Vval n K α lam < 0) :
    ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ n) → SidonN n S → S.length < K := by
  intro S0 hnd0 hb0 hs0
  apply Classical.byContradiction; intro hge
  let S := S0.take K
  have hlen : S.length = K := by simp only [S, List.length_take]; omega
  have hnd : S.Nodup := hnd0.sublist (List.take_sublist _ _)
  have hb : ∀ x ∈ S, x < 2 ^ n := fun x hx => hb0 x (List.mem_of_mem_take hx)
  have hs : SidonN n S := sidonN_mono (fun x hx => List.mem_of_mem_take hx) hs0
  let mx : Nat → Int := fun d => max 0 (Pd α n d - lam)
  have h0 := delsarte_P n S α
  have h1 : lsum (List.range (n + 1)) (fun d => Nd n S d * Pd α n d)
      ≤ lsum (List.range (n + 1)) (fun d => Nd n S d * lam + Nd n S d * mx d) := by
    apply lsum_le; intro d _
    rw [← Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left (by simp only [mx]; omega) (Nd_nonneg n S d)
  have h2 : lsum (List.range (n + 1)) (fun d => Nd n S d * mx d)
      ≤ lsum (List.range (n + 1)) (fun d => (cap n K d : Int) * mx d) := by
    apply lsum_le; intro d hd; rw [List.mem_range] at hd
    apply Int.mul_le_mul_of_nonneg_right _ (by simp only [mx]; omega)
    rw [← hlen]; exact Nd_le_cap n S hnd hb hs d (by omega)
  have h3 : lsum (List.range (n + 1)) (fun d => Nd n S d * lam) = lam * K * K := by
    rw [lsum_mul_right, sum_Nd, hlen, Int.mul_comm, Int.mul_assoc]
  rw [lsum_add, h3] at h1
  unfold Vval at hV
  have : lam * K * K + lsum (List.range (n + 1)) (fun d => (cap n K d : Int) * mx d) < 0 := hV
  omega

/-! ### Theorem 1.3: the certificates of Table 2 -/

theorem V2 : Vval 2 4 [] (-1) = -6 := by decide +kernel
theorem V3 : Vval 3 6 [] (-1) = -10 := by decide +kernel
theorem V4 : Vval 4 8 [] (-1) = -6 := by decide +kernel
theorem V5 : Vval 5 13 [(5, 1)] (-1) = -23 := by decide +kernel
theorem V6 : Vval 6 18 [(1, 1), (2, 1)] (-3) = -36 := by decide +kernel
theorem V7 : Vval 7 26 [(1, 1), (2, 1), (7, 1)] (-3) = -44 := by decide +kernel
theorem V8 : Vval 8 39 [(1, 1), (2, 1), (7, 1), (8, 1)] (-3) = -99 := by decide +kernel
theorem V9 : Vval 9 60 [(1, 4), (2, 3), (7, 1)] (-12) = -192 := by decide +kernel
theorem V10 : Vval 10 92 [(1, 4), (2, 4), (7, 1), (8, 1)] (-15) = -400 := by decide +kernel
theorem V11 : Vval 11 147 [(1, 10), (2, 6), (3, 2), (4, 1)] (-20) = -1300 := by decide +kernel
theorem V12 : Vval 12 216 [(1, 5), (2, 5), (3, 1), (4, 1)] (-15) = -2400 := by decide +kernel
theorem V13 : Vval 13 317 [(1, 5), (2, 5), (3, 1), (4, 1), (13, 1)] (-15) = -5831 := by decide +kernel

theorem V14 : Vval 14 465 [(1, 5), (2, 5), (3, 1), (4, 1), (13, 1), (14, 1)]
    (-15) = -8175 := by decide +kernel
theorem V15 : Vval 15 685 [(1, 5), (2, 5), (3, 1), (4, 1), (13, 1), (14, 1), (15, 5)]
    (-15) = -935 := by decide +kernel
theorem V16 : Vval 16 1028 [(1, 5), (2, 5), (3, 1), (4, 1), (13, 1), (14, 1), (15, 5), (16, 5)]
    (-15) = -23280 := by decide +kernel
theorem V17 : Vval 17 1613 [(1, 5), (2, 5), (3, 1), (4, 1), (13, 1), (14, 1), (15, 5), (16, 5), (17, 15)]
    (-15) = -4455 := by decide +kernel
theorem V18 : Vval 18 2511 [(1, 120), (2, 120), (3, 35), (4, 35), (5, 6), (6, 6), (15, 1), (16, 1)]
    (-315) = -494427 := by decide +kernel
theorem V19 : Vval 19 3663 [(1, 135), (2, 120), (3, 40), (4, 35), (5, 7), (6, 6), (15, 2), (16, 1), (17, 5)]
    (-315) = -1652571 := by decide +kernel
theorem V20 : Vval 20 5376 [(1, 135), (2, 135), (3, 40), (4, 40), (5, 7), (6, 7), (15, 2), (16, 2), (17, 5), (18, 5)]
    (-350) = -587776 := by decide +kernel

/-- Negative test: the certificate for `n = 7` does not rule out `K = 25`, since `V = 77 ≥ 0`. -/
theorem V7_at_25 : Vval 7 25 [(1, 1), (2, 1), (7, 1)] (-3) = 77 := by decide +kernel

/-- The statement `a(n) ≤ b` for integer-encoded sets. -/
def UpperBound (n b : Nat) : Prop :=
  ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 2 ^ n) → SidonN n S → S.length ≤ b

theorem upper_of_cert {n b : Nat} {α : List (Nat × Nat)} {lam V : Int}
    (hV : Vval n (b + 1) α lam = V) (hneg : V < 0) : UpperBound n b :=
  fun S h1 h2 h3 => Nat.le_of_lt_succ (theorem_4_3 n (b + 1) α lam (hV ▸ hneg) S h1 h2 h3)

theorem a2_le_3 : UpperBound 2 3 := upper_of_cert V2 (by decide)
theorem a3_le_5 : UpperBound 3 5 := upper_of_cert V3 (by decide)
theorem a4_le_7 : UpperBound 4 7 := upper_of_cert V4 (by decide)
theorem a5_le_12 : UpperBound 5 12 := upper_of_cert V5 (by decide)
theorem a6_le_17 : UpperBound 6 17 := upper_of_cert V6 (by decide)
theorem a7_le_25 : UpperBound 7 25 := upper_of_cert V7 (by decide)
theorem a8_le_38 : UpperBound 8 38 := upper_of_cert V8 (by decide)
theorem a9_le_59 : UpperBound 9 59 := upper_of_cert V9 (by decide)
theorem a10_le_91 : UpperBound 10 91 := upper_of_cert V10 (by decide)
theorem a11_le_146 : UpperBound 11 146 := upper_of_cert V11 (by decide)
theorem a12_le_215 : UpperBound 12 215 := upper_of_cert V12 (by decide)
theorem a13_le_316 : UpperBound 13 316 := upper_of_cert V13 (by decide)
theorem a14_le_464 : UpperBound 14 464 := upper_of_cert V14 (by decide)
theorem a15_le_684 : UpperBound 15 684 := upper_of_cert V15 (by decide)
theorem a16_le_1027 : UpperBound 16 1027 := upper_of_cert V16 (by decide)
theorem a17_le_1612 : UpperBound 17 1612 := upper_of_cert V17 (by decide)
theorem a18_le_2510 : UpperBound 18 2510 := upper_of_cert V18 (by decide)
theorem a19_le_3662 : UpperBound 19 3662 := upper_of_cert V19 (by decide)
theorem a20_le_5375 : UpperBound 20 5375 := upper_of_cert V20 (by decide)

/-! ### The same bounds for sets of vectors `Fin n → Bool` -/

/-- The integer encoding of Section 1.3: coordinate `i` is binary digit `i`. -/
def enc : {n : Nat} → Pt n → Nat
  | 0, _ => 0
  | _ + 1, v => (v 0).toNat + 2 * enc (fun i => v i.succ)

theorem testBit_enc : ∀ {n : Nat} (v : Pt n) (i : Fin n), (enc v).testBit i = v i
  | 0, _, i => i.elim0
  | n + 1, v, ⟨0, _⟩ => by
      show ((v 0).toNat + 2 * enc (fun i : Fin n => v i.succ)).testBit 0 = v 0
      rw [Nat.testBit_zero]; cases v 0 <;> simp <;> omega
  | n + 1, v, ⟨j + 1, hj⟩ => by
      show ((v 0).toNat + 2 * enc (fun i : Fin n => v i.succ)).testBit (j + 1) = v ⟨j + 1, hj⟩
      rw [Nat.testBit_succ]
      have : ((v 0).toNat + 2 * enc (fun i : Fin n => v i.succ)) / 2 = enc (fun i : Fin n => v i.succ) := by
        have := Bool.toNat_lt (v 0); omega
      rw [this, testBit_enc (fun i : Fin n => v i.succ) ⟨j, by omega⟩]; rfl

theorem enc_lt : ∀ {n : Nat} (v : Pt n), enc v < 2 ^ n
  | 0, _ => by simp [enc]
  | n + 1, v => by
      show (v 0).toNat + 2 * enc (fun i : Fin n => v i.succ) < 2 ^ (n + 1)
      have := enc_lt (fun i : Fin n => v i.succ); have := Bool.toNat_lt (v 0)
      rw [Nat.pow_succ]; omega

theorem enc_inj {n : Nat} {v w : Pt n} (h : enc v = enc w) : v = w :=
  funext fun i => by rw [← testBit_enc v i, ← testBit_enc w i, h]

theorem bit_enc {n : Nat} (v : Pt n) (i : Fin n) : bit (enc v) i = (v i).toNat := by
  unfold bit; rw [testBit_enc]; cases v i <;> rfl

theorem sidonN_of_isSidon {n : Nat} (T : List (Pt n)) (h : IsSidon (· ∈ T)) : SidonN n (T.map enc) := by
  intro a0 ha0 b0 hb0 c0 hc0 d0 hd0 e
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha0
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb0
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc0
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd0
  rcases h a b c d ha hb hc hd (fun i => by
      have := e i i.isLt; rwa [bit_enc, bit_enc, bit_enc, bit_enc] at this) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- An upper bound for integer-encoded sets is an upper bound for sets of vectors. -/
theorem upper_vec {n b : Nat} (h : UpperBound n b) (T : List (Pt n)) (hnd : T.Nodup)
    (hs : IsSidon (· ∈ T)) : T.length ≤ b := by
  have := h (T.map enc) (nodup_map_of_inj _ _ hnd (fun x _ y _ e => enc_inj e))
    (fun x hx => by obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx; exact enc_lt v) (sidonN_of_isSidon T hs)
  simpa using this

/-- **Theorem 1.3**, for sets of vectors. -/
theorem theorem_1_3 :
    (∀ T : List (Pt 2), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 3) ∧
    (∀ T : List (Pt 3), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 5) ∧
    (∀ T : List (Pt 4), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 7) ∧
    (∀ T : List (Pt 5), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 12) ∧
    (∀ T : List (Pt 6), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 17) ∧
    (∀ T : List (Pt 7), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 25) ∧
    (∀ T : List (Pt 8), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 38) ∧
    (∀ T : List (Pt 9), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 59) ∧
    (∀ T : List (Pt 10), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 91) ∧
    (∀ T : List (Pt 11), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 146) ∧
    (∀ T : List (Pt 12), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 215) ∧
    (∀ T : List (Pt 13), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 316) ∧
    (∀ T : List (Pt 14), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 464) ∧
    (∀ T : List (Pt 15), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 684) ∧
    (∀ T : List (Pt 16), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 1027) ∧
    (∀ T : List (Pt 17), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 1612) ∧
    (∀ T : List (Pt 18), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 2510) ∧
    (∀ T : List (Pt 19), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 3662) ∧
    (∀ T : List (Pt 20), T.Nodup → IsSidon (· ∈ T) → T.length ≤ 5375) :=
  ⟨upper_vec a2_le_3, upper_vec a3_le_5, upper_vec a4_le_7, upper_vec a5_le_12, upper_vec a6_le_17,
    upper_vec a7_le_25, upper_vec a8_le_38, upper_vec a9_le_59, upper_vec a10_le_91,
    upper_vec a11_le_146, upper_vec a12_le_215, upper_vec a13_le_316, upper_vec a14_le_464, upper_vec a15_le_684, upper_vec a16_le_1027, upper_vec a17_le_1612, upper_vec a18_le_2510, upper_vec a19_le_3662, upper_vec a20_le_5375⟩

end Sidon

namespace Sidon

/-! ## 6. How close is the linear program? (Section 5.5) -/

theorem Fs_length : ∀ i k, (Fs i k).length = binom i k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | i + 1, 0 => by simp only [Fs]; rw [Fs_length i 0]; simp [binom]
  | i + 1, k + 1 => by
      simp only [Fs, List.length_append, List.length_map, binom]
      rw [Fs_length i (k + 1), Fs_length i k]; omega

theorem Fs_pm : ∀ i k, ∀ f ∈ Fs i k, ∀ x, f x = 1 ∨ f x = -1
  | 0, 0 => by intro f hf x; simp [Fs] at hf; subst hf; simp
  | 0, _ + 1 => by intro f hf; simp [Fs] at hf
  | i + 1, 0 => fun f hf => Fs_pm i 0 f hf
  | i + 1, k + 1 => by
      intro f hf x
      simp only [Fs, List.mem_append, List.mem_map] at hf
      rcases hf with hf | ⟨g, hg, rfl⟩
      · exact Fs_pm i (k + 1) f hf x
      · rcases Fs_pm i k g hg x with h | h <;> unfold sg <;> dsimp only <;> split <;> simp [h]

theorem lsum_pm_mod2 (S : List Nat) (f : Nat → Int) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (lsum S f - S.length) % 2 = 0 := by
  induction S with
  | nil => rfl
  | cons a t ih => rw [lsum_cons, List.length_cons]; rcases hf a with h | h <;> rw [h] <;> push_cast <;> omega

theorem odd_sq (z : Int) (h : z % 2 = 1) : z * z % 8 = 1 := by
  have : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by omega
  rw [Int.mul_emod]; rcases this with e | e | e | e <;> rw [e] <;> decide

/-- **Section 5.5.** If `|S|` is odd, every Fourier coefficient `Σ_{x∈S} (-1)^{z·x}` is odd, so
`Σ_d N_d K_k(d) ≥ C(n,k)` and `Σ_d N_d K_k(d) ≡ C(n,k) (mod 8)`. -/
theorem parity_5_5 (n k : Nat) (S : List Nat) (hodd : S.length % 2 = 1) :
    (binom n k : Int) ≤ lsum (List.range (n + 1)) (fun d => Nd n S d * Kraw n k d) ∧
      (lsum (List.range (n + 1)) (fun d => Nd n S d * Kraw n k d) - binom n k) % 8 = 0 := by
  rw [← regroup_d]
  have e : lsum S (fun x => lsum S (fun y => Kraw n k (popn n (x ^^^ y))))
      = lsum (Fs n k) (fun f => lsum S f * lsum S f) := by
    rw [← kF_sum_eq]; apply lsum_congr; intro x _; apply lsum_congr; intro y _
    rw [kF_Fs, ee_eq_kraw]
  rw [e, ← Fs_length n k]
  have key : ∀ F : List (Nat → Int), (∀ f ∈ F, ∀ x, f x = 1 ∨ f x = -1) →
      (F.length : Int) ≤ lsum F (fun f => lsum S f * lsum S f) ∧
        (lsum F (fun f => lsum S f * lsum S f) - F.length) % 8 = 0 := by
    intro F
    induction F with
    | nil => intro; exact ⟨Int.le_refl _, rfl⟩
    | cons g t ih =>
      intro hF
      have h1 := ih (fun f hf => hF f (List.mem_cons_of_mem _ hf))
      have hodd' : lsum S g % 2 = 1 := by
        have := lsum_pm_mod2 S g (hF g (List.mem_cons_self ..)); omega
      have h8 := odd_sq _ hodd'
      have h0 := sq_nonneg' (lsum S g)
      rw [lsum_cons, List.length_cons]
      generalize lsum S g * lsum S g = w at h8 h0
      push_cast; omega
  exact key _ (Fs_pm n k)

/-- A sum `Σ_{x,y ∈ S} g(x,y)` with `g` symmetric and zero on the diagonal is even. -/
theorem sym_sum_even (S : List Nat) (g : Nat → Nat → Int) (hsym : ∀ x y, g x y = g y x)
    (hdiag : ∀ x, g x x = 0) : lsum S (fun x => lsum S (fun y => g x y)) % 2 = 0 := by
  induction S with
  | nil => rfl
  | cons a t ih =>
    have e : lsum (a :: t) (fun x => lsum (a :: t) (fun y => g x y))
        = g a a + 2 * lsum t (fun y => g a y) + lsum t (fun x => lsum t (fun y => g x y)) := by
      simp only [lsum_cons]; rw [lsum_add]
      have : lsum t (fun x => g x a) = lsum t (fun y => g a y) :=
        lsum_congr _ _ _ (fun x _ => hsym x a)
      rw [this]; omega
    rw [e, hdiag]; omega

/-- For `d ≥ 1`, `N_d` is even: ordered pairs come in pairs `(x, y)`, `(y, x)`. -/
theorem Nd_even (n : Nat) (S : List Nat) (d : Nat) (hd : 1 ≤ d) : Nd n S d % 2 = 0 := by
  unfold Nd
  apply sym_sum_even
  · intro x y; rw [Nat.xor_comm]
  · intro x; rw [Nat.xor_self, popn_zero_arg]; simp; omega

theorem lsum_range8 (g : Nat → Int) :
    lsum (List.range 8) g = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + 0))))))) := rfl

/-- **Section 5.5, `n = 7`.** A Sidon set of size `25` in `{0,1}^7` would need `N₁ ≥ 12`,
`N₂ ≥ 78` and `N₆ ≥ 22`: nearly every difference of support at most `2` would occur. -/
theorem size25_constraints (S : List Nat) (hnd : S.Nodup) (hb : ∀ x ∈ S, x < 2 ^ 7)
    (hs : SidonN 7 S) (h25 : S.length = 25) :
    12 ≤ Nd 7 S 1 ∧ 78 ≤ Nd 7 S 2 ∧ 22 ≤ Nd 7 S 6 := by
  have p1 := (parity_5_5 7 1 S (by omega)).1
  have p2 := (parity_5_5 7 2 S (by omega)).1
  have p7 := (parity_5_5 7 7 S (by omega)).1
  have hsum := sum_Nd 7 S
  have h0 := Nd_zero 7 S hnd hb
  have c1 := lemma_4_1 7 S hnd hb hs 1 (by omega) (by omega)
  have c2 := lemma_4_1 7 S hnd hb hs 2 (by omega) (by omega)
  have c6 := lemma_4_1 7 S hnd hb hs 6 (by omega) (by omega)
  have c7 := lemma_4_1 7 S hnd hb hs 7 (by omega) (by omega)
  have e1 := Nd_even 7 S 1 (by omega)
  have n3 := Nd_nonneg 7 S 3; have n4 := Nd_nonneg 7 S 4; have n5 := Nd_nonneg 7 S 5
  have n7 := Nd_nonneg 7 S 7
  rw [lsum_range8] at p1 p2 p7 hsum
  have k1_0 : Kraw 7 1 0 = 7 := by decide
  have k1_1 : Kraw 7 1 1 = 5 := by decide
  have k1_2 : Kraw 7 1 2 = 3 := by decide
  have k1_3 : Kraw 7 1 3 = 1 := by decide
  have k1_4 : Kraw 7 1 4 = -1 := by decide
  have k1_5 : Kraw 7 1 5 = -3 := by decide
  have k1_6 : Kraw 7 1 6 = -5 := by decide
  have k1_7 : Kraw 7 1 7 = -7 := by decide
  rw [k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7] at p1
  have k2_0 : Kraw 7 2 0 = 21 := by decide
  have k2_1 : Kraw 7 2 1 = 9 := by decide
  have k2_2 : Kraw 7 2 2 = 1 := by decide
  have k2_3 : Kraw 7 2 3 = -3 := by decide
  have k2_4 : Kraw 7 2 4 = -3 := by decide
  have k2_5 : Kraw 7 2 5 = 1 := by decide
  have k2_6 : Kraw 7 2 6 = 9 := by decide
  have k2_7 : Kraw 7 2 7 = 21 := by decide
  rw [k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7] at p2
  have k7_0 : Kraw 7 7 0 = 1 := by decide
  have k7_1 : Kraw 7 7 1 = -1 := by decide
  have k7_2 : Kraw 7 7 2 = 1 := by decide
  have k7_3 : Kraw 7 7 3 = -1 := by decide
  have k7_4 : Kraw 7 7 4 = 1 := by decide
  have k7_5 : Kraw 7 7 5 = -1 := by decide
  have k7_6 : Kraw 7 7 6 = 1 := by decide
  have k7_7 : Kraw 7 7 7 = -1 := by decide
  rw [k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7] at p7
  have bb1 : binom 7 1 = 7 := by decide
  have bb2 : binom 7 2 = 21 := by decide
  have bb7 : binom 7 7 = 1 := by decide
  rw [bb1] at p1; rw [bb2] at p2; rw [bb7] at p7
  have cc1 : binom 7 1 * min (2 ^ 1) (2 ^ (7 + 1 - 1)) = 14 := by decide
  have cc2 : binom 7 2 * min (2 ^ 2) (2 ^ (7 + 1 - 2)) = 84 := by decide
  have cc6 : binom 7 6 * min (2 ^ 6) (2 ^ (7 + 1 - 6)) = 28 := by decide
  have cc7 : binom 7 7 * min (2 ^ 7) (2 ^ (7 + 1 - 7)) = 2 := by decide
  rw [cc1] at c1; rw [cc2] at c2; rw [cc6] at c6; rw [cc7] at c7
  rw [h25] at h0 hsum
  push_cast at *
  omega

/-! ## 7. The criterion used by `verify_lower.py` (Section 10.3) -/

/-- `spread n x` reads the `n` binary digits of `x` as base-4 digits; for `x < 2^n` this is
`int(f"{x:b}", 4)` in `verify_lower.py`. -/
def spread : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + 4 * spread n (x / 2)

theorem bit_zero' (x : Nat) : bit x 0 = x % 2 := by
  unfold bit; rw [Nat.testBit_zero]; split <;> simp_all <;> omega

theorem bit_succ' (x i : Nat) : bit x (i + 1) = bit (x / 2) i := by
  unfold bit; rw [Nat.testBit_succ]

/-- Sums of base-4 encodings have no carries, so they determine the coordinatewise sums. -/
theorem spread_sum (n a b c d : Nat) :
    spread n a + spread n b = spread n c + spread n d ↔
      ∀ i < n, bit a i + bit b i = bit c i + bit d i := by
  induction n generalizing a b c d with
  | zero => simp [spread]
  | succ n ih =>
    simp only [spread]
    constructor
    · intro h i hi
      have : a % 2 + b % 2 = c % 2 + d % 2 ∧
          spread n (a / 2) + spread n (b / 2) = spread n (c / 2) + spread n (d / 2) := by omega
      cases i with
      | zero => rw [bit_zero', bit_zero', bit_zero', bit_zero']; exact this.1
      | succ i =>
        rw [bit_succ', bit_succ', bit_succ', bit_succ']; exact (ih _ _ _ _).1 this.2 i (by omega)
    · intro h
      have h0 := h 0 (by omega)
      rw [bit_zero', bit_zero', bit_zero', bit_zero'] at h0
      have h1 := (ih (a / 2) (b / 2) (c / 2) (d / 2)).2 (fun i hi => by
        have := h (i + 1) (by omega); rwa [bit_succ', bit_succ', bit_succ', bit_succ'] at this)
      omega

theorem eq_of_bits {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (h : ∀ i < n, bit x i = bit y i) :
    x = y := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < n
  · have := h i hi; unfold bit at this; revert this
    cases x.testBit i <;> cases y.testBit i <;> simp
  · rw [testBit_lt x i n hx hi, testBit_lt y i n hy hi]

/-- **The check of `verify_lower.py` is the Sidon property.** For distinct integers below `2^n`,
`S` is Sidon iff the base-4 sums `spread a + spread b` of pairs of distinct elements determine the
pair. (The script tests exactly this: the `C(K,2)` sums over pairs of distinct positions are
pairwise distinct, and the elements are distinct.) -/
theorem python_criterion (n : Nat) (S : List Nat) (hb : ∀ x ∈ S, x < 2 ^ n) :
    SidonN n S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d →
      spread n a + spread n b = spread n c + spread n d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have two_a : ∀ a c d, a ∈ S → c ∈ S → d ∈ S →
      (∀ i < n, bit a i + bit a i = bit c i + bit d i) → c = a ∧ d = a := by
    intro a c d ha hc hd h
    have key : ∀ i < n, bit c i = bit a i ∧ bit d i = bit a i := by
      intro i hi; have := h i hi; unfold bit at this ⊢; revert this
      cases a.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> simp
    exact ⟨eq_of_bits (hb c hc) (hb a ha) (fun i hi => (key i hi).1),
      eq_of_bits (hb d hd) (hb a ha) (fun i hi => (key i hi).2)⟩
  constructor
  · intro hs a ha b hb' c hc d hd _ _ h
    exact hs a ha b hb' c hc d hd ((spread_sum n a b c d).1 h)
  · intro hp a ha b hb' c hc d hd h
    by_cases hab : a = b
    · subst hab; obtain ⟨rfl, rfl⟩ := two_a a c d ha hc hd h; exact Or.inl ⟨rfl, rfl⟩
    by_cases hcd : c = d
    · subst hcd
      obtain ⟨rfl, rfl⟩ := two_a c a b hc ha hb' (fun i hi => (h i hi).symm)
      exact Or.inl ⟨rfl, rfl⟩
    exact hp a ha b hb' c hc d hd hab hcd ((spread_sum n a b c d).2 h)

end Sidon

namespace Sidon

/-! ## 8. The number of bad 4-sets (Section 6.1) -/

/-- `se n a b c d`: `a + b = c + d` coordinatewise, for `n`-bit integers. -/
def se : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | n + 1, a, b, c, d => (a % 2 + b % 2 == c % 2 + d % 2) && se n (a / 2) (b / 2) (c / 2) (d / 2)

theorem se_iff (n a b c d : Nat) :
    se n a b c d = true ↔ ∀ i < n, bit a i + bit b i = bit c i + bit d i := by
  induction n generalizing a b c d with
  | zero => simp [se]
  | succ n ih =>
    simp only [se, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => rw [bit_zero', bit_zero', bit_zero', bit_zero']; exact h0
      | succ i => rw [bit_succ', bit_succ', bit_succ', bit_succ']; exact h i (by omega)
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h 0 (by omega); rwa [bit_zero', bit_zero', bit_zero', bit_zero'] at this
      · have := h (i + 1) (by omega); rwa [bit_succ', bit_succ', bit_succ', bit_succ'] at this

theorem se_split (n a b c d α β γ δ : Nat) (hα : α < 2) (hβ : β < 2) (hγ : γ < 2) (hδ : δ < 2) :
    se (n + 1) (2 * a + α) (2 * b + β) (2 * c + γ) (2 * d + δ) =
      ((α + β == γ + δ) && se n a b c d) := by
  simp only [se]
  rw [show (2 * a + α) % 2 = α by omega, show (2 * b + β) % 2 = β by omega,
    show (2 * c + γ) % 2 = γ by omega, show (2 * d + δ) % 2 = δ by omega,
    show (2 * a + α) / 2 = a by omega, show (2 * b + β) / 2 = b by omega,
    show (2 * c + γ) / 2 = c by omega, show (2 * d + δ) / 2 = d by omega]

/-- Sum over all quadruples in `{0,1}^n`. -/
def sum4 (n : Nat) (F : Nat → Nat → Nat → Nat → Int) : Int :=
  lsum (List.range (2 ^ n)) fun a => lsum (List.range (2 ^ n)) fun b =>
    lsum (List.range (2 ^ n)) fun c => lsum (List.range (2 ^ n)) fun d => F a b c d

theorem lsum_double (M : Nat) (f : Nat → Int) :
    lsum (List.range (2 * M)) f = lsum (List.range M) (fun v => f (2 * v)) +
      lsum (List.range M) (fun v => f (2 * v + 1)) := by
  rw [lsum_range_double, lsum_add]

theorem sum4_split (n : Nat) (F : Nat → Nat → Nat → Nat → Int) :
    sum4 (n + 1) F = lsum [0, 1] fun α => lsum [0, 1] fun β => lsum [0, 1] fun γ =>
      lsum [0, 1] fun δ => sum4 n (fun a b c d => F (2 * a + α) (2 * b + β) (2 * c + γ) (2 * d + δ)) := by
  unfold sum4
  rw [Nat.pow_succ, Nat.mul_comm]
  simp only [lsum_double, lsum_add, lsum_cons, lsum_nil, Int.add_zero, Nat.add_zero]

theorem sum4_zero (n : Nat) : sum4 n (fun _ _ _ _ => 0) = 0 := by
  unfold sum4; simp only [lsum_zero]

theorem sum4_ite (n : Nat) (P : Prop) [Decidable P] (F : Nat → Nat → Nat → Nat → Int) :
    sum4 n (fun a b c d => if P then F a b c d else 0) = if P then sum4 n F else 0 := by
  by_cases h : P
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact sum4_zero n

theorem term (n α β γ δ : Nat) (hα : α < 2) (hβ : β < 2) (hγ : γ < 2) (hδ : δ < 2) :
    sum4 n (fun a b c d => if se (n + 1) (2 * a + α) (2 * b + β) (2 * c + γ) (2 * d + δ) then 1 else 0)
      = if α + β = γ + δ then sum4 n (fun a b c d => if se n a b c d then 1 else 0) else 0 := by
  rw [← sum4_ite]; congr 1; funext a b c d
  rw [se_split n a b c d α β γ δ hα hβ hγ hδ]
  by_cases h : α + β = γ + δ <;> simp [h]

/-- The number of ordered quadruples with `a + b = c + d` is `6^n`. -/
theorem count_ordered (n : Nat) : sum4 n (fun a b c d => if se n a b c d then 1 else 0) = 6 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum4_split]
    simp only [lsum_cons, lsum_nil, Int.add_zero]
    rw [term n 0 0 0 0 (by decide) (by decide) (by decide) (by decide), term n 0 0 0 1 (by decide) (by decide) (by decide) (by decide), term n 0 0 1 0 (by decide) (by decide) (by decide) (by decide), term n 0 0 1 1 (by decide) (by decide) (by decide) (by decide), term n 0 1 0 0 (by decide) (by decide) (by decide) (by decide), term n 0 1 0 1 (by decide) (by decide) (by decide) (by decide), term n 0 1 1 0 (by decide) (by decide) (by decide) (by decide), term n 0 1 1 1 (by decide) (by decide) (by decide) (by decide), term n 1 0 0 0 (by decide) (by decide) (by decide) (by decide), term n 1 0 0 1 (by decide) (by decide) (by decide) (by decide), term n 1 0 1 0 (by decide) (by decide) (by decide) (by decide), term n 1 0 1 1 (by decide) (by decide) (by decide) (by decide), term n 1 1 0 0 (by decide) (by decide) (by decide) (by decide), term n 1 1 0 1 (by decide) (by decide) (by decide) (by decide), term n 1 1 1 0 (by decide) (by decide) (by decide) (by decide), term n 1 1 1 1 (by decide) (by decide) (by decide) (by decide)]
    simp only [ih]
    rw [Int.pow_succ]; simp; omega


theorem sum4_add (n : Nat) (F G : Nat → Nat → Nat → Nat → Int) :
    sum4 n (fun a b c d => F a b c d + G a b c d) = sum4 n F + sum4 n G := by
  unfold sum4; simp only [lsum_add]

theorem sum4_congr (n : Nat) (F G : Nat → Nat → Nat → Nat → Int)
    (h : ∀ a b c d, a < 2 ^ n → b < 2 ^ n → c < 2 ^ n → d < 2 ^ n → F a b c d = G a b c d) :
    sum4 n F = sum4 n G := by
  unfold sum4
  apply lsum_congr; intro a ha; apply lsum_congr; intro b hb
  apply lsum_congr; intro c hc; apply lsum_congr; intro d hd
  simp only [List.mem_range] at ha hb hc hd; exact h a b c d ha hb hc hd

theorem sum4_swap12 (n : Nat) (F : Nat → Nat → Nat → Nat → Int) :
    sum4 n (fun a b c d => F b a c d) = sum4 n F := by
  unfold sum4; rw [lsum_swap]

theorem sum4_swap34 (n : Nat) (F : Nat → Nat → Nat → Nat → Int) :
    sum4 n (fun a b c d => F a b d c) = sum4 n F := by
  unfold sum4; apply lsum_congr; intro a _; apply lsum_congr; intro b _; rw [lsum_swap]

theorem sum4_pairs (n : Nat) (F : Nat → Nat → Nat → Nat → Int) :
    sum4 n (fun a b c d => F c d a b) = sum4 n F := by
  unfold sum4
  have e1 : ∀ a, (lsum (List.range (2 ^ n)) fun b => lsum (List.range (2 ^ n)) fun c =>
      lsum (List.range (2 ^ n)) fun d => F c d a b) = lsum (List.range (2 ^ n)) fun c =>
        lsum (List.range (2 ^ n)) fun d => lsum (List.range (2 ^ n)) fun b => F c d a b := by
    intro a
    rw [lsum_swap]; apply lsum_congr; intro c _; rw [lsum_swap]
  rw [lsum_congr _ _ _ (fun a _ => e1 a), lsum_swap]
  apply lsum_congr; intro c _; rw [lsum_swap]

/-- `{a, b} = {c, d}`. -/
def triv (a b c d : Nat) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- An ordered quadruple with `a + b = c + d` non-trivially. -/
instance (a b c d : Nat) : Decidable (triv a b c d) := by unfold triv; infer_instance

def NT (n a b c d : Nat) : Int := if se n a b c d = true ∧ ¬ triv a b c d then 1 else 0

/-- The canonical representative `(a, b, c, d)` of a bad 4-set: its unique colliding pairing
`{a, b} | {c, d}` (`pairing_unique`), with `a < b`, `c < d` and `a < c`. -/
def Can (n a b c d : Nat) : Int := if se n a b c d = true ∧ a < b ∧ c < d ∧ a < c then 1 else 0

/-- `Q_n`, the number of bad 4-sets in `{0,1}^n`. -/
def Q (n : Nat) : Int := sum4 n (Can n)

theorem se_sym12 (n a b c d : Nat) : se n b a c d = se n a b c d := by
  apply Bool.eq_iff_iff.2; rw [se_iff, se_iff]
  exact ⟨fun h i hi => by have := h i hi; omega, fun h i hi => by have := h i hi; omega⟩
theorem se_sym34 (n a b c d : Nat) : se n a b d c = se n a b c d := by
  apply Bool.eq_iff_iff.2; rw [se_iff, se_iff]
  exact ⟨fun h i hi => by have := h i hi; omega, fun h i hi => by have := h i hi; omega⟩
theorem se_pairs (n a b c d : Nat) : se n c d a b = se n a b c d := by
  apply Bool.eq_iff_iff.2; rw [se_iff, se_iff]
  exact ⟨fun h i hi => by have := h i hi; omega, fun h i hi => by have := h i hi; omega⟩

theorem se_of_triv (n a b c d : Nat) (h : triv a b c d) : se n a b c d = true := by
  rw [se_iff]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro i _ <;> omega

/-- A non-trivial collision among points of `{0,1}^n` has four distinct points. -/
theorem distinct_nat (n a b c d : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hc : c < 2 ^ n)
    (hd : d < 2 ^ n) (hs : se n a b c d = true) (hn : ¬ triv a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  rw [se_iff] at hs
  have bits : ∀ x, bit x 0 ≤ 1 ∧ ∀ i, bit x i ≤ 1 := fun x => ⟨by unfold bit; split <;> omega,
    fun i => by unfold bit; split <;> omega⟩
  have E : ∀ {x y : Nat}, x < 2 ^ n → y < 2 ^ n → (∀ i < n, bit x i = bit y i) → x = y :=
    fun hx hy h => eq_of_bits hx hy h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> apply hn
  · have k : ∀ i < n, bit c i = bit a i ∧ bit d i = bit a i := by
      intro i hi; have := hs i hi; have := (bits a).2 i; have := (bits c).2 i; have := (bits d).2 i
      omega
    exact Or.inl ⟨(E hc ha (fun i hi => (k i hi).1)).symm, (E hd ha (fun i hi => (k i hi).2)).symm⟩
  · exact Or.inl ⟨rfl, E hb hd (fun i hi => by have := hs i hi; omega)⟩
  · exact Or.inr ⟨rfl, E hb hc (fun i hi => by have := hs i hi; omega)⟩
  · exact Or.inr ⟨E ha hd (fun i hi => by have := hs i hi; omega), rfl⟩
  · exact Or.inl ⟨E ha hc (fun i hi => by have := hs i hi; omega), rfl⟩
  · have k : ∀ i < n, bit a i = bit c i ∧ bit b i = bit c i := by
      intro i hi; have := hs i hi; have := (bits a).2 i; have := (bits b).2 i; have := (bits c).2 i
      omega
    exact Or.inl ⟨E ha hc (fun i hi => (k i hi).1), E hb hc (fun i hi => (k i hi).2)⟩

def eightSum (a b c d : Nat) : Int :=
  (if a < b ∧ c < d ∧ a < c then (1 : Int) else 0) + (if b < a ∧ c < d ∧ b < c then 1 else 0) +
  (if a < b ∧ d < c ∧ a < d then 1 else 0) + (if b < a ∧ d < c ∧ b < d then 1 else 0) +
  (if c < d ∧ a < b ∧ c < a then 1 else 0) + (if d < c ∧ a < b ∧ d < a then 1 else 0) +
  (if c < d ∧ b < a ∧ c < b then 1 else 0) + (if d < c ∧ b < a ∧ d < b then 1 else 0)

theorem eight_distinct (a b c d : Nat) (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    eightSum a b c d = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold eightSum
  rcases Nat.lt_or_gt_of_ne h1 with p | p <;> rcases Nat.lt_or_gt_of_ne h6 with q | q
  · rcases Nat.lt_or_gt_of_ne h2 with r | r <;> simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> rfl
  · rcases Nat.lt_or_gt_of_ne h3 with r | r <;> simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> rfl
  · rcases Nat.lt_or_gt_of_ne h4 with r | r <;> simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> rfl
  · rcases Nat.lt_or_gt_of_ne h5 with r | r <;> simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> rfl

theorem eight_triv (a b c d : Nat) (h : triv a b c d) : eightSum a b c d = 0 := by
  unfold eightSum
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases Nat.lt_trichotomy a b with p | p | p <;>
    simp (disch := omega) only [ite_eq_right] <;> rfl

theorem NT_eq (n a b c d : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hc : c < 2 ^ n) (hd : d < 2 ^ n) :
    NT n a b c d = Can n a b c d + Can n b a c d + Can n a b d c + Can n b a d c + Can n c d a b +
      Can n d c a b + Can n c d b a + Can n d c b a := by
  have e1 : se n b a c d = se n a b c d := se_sym12 ..
  have e2 : se n a b d c = se n a b c d := se_sym34 ..
  have e3 : se n b a d c = se n a b c d := by rw [se_sym12, se_sym34]
  have e4 : se n c d a b = se n a b c d := se_pairs ..
  have e5 : se n d c a b = se n a b c d := by rw [se_sym12, se_pairs]
  have e6 : se n c d b a = se n a b c d := by rw [se_sym34, se_pairs]
  have e7 : se n d c b a = se n a b c d := by rw [se_sym12, se_sym34, se_pairs]
  simp only [NT, Can, e1, e2, e3, e4, e5, e6, e7]
  by_cases hse : se n a b c d = true
  · simp only [hse, true_and]
    show _ = eightSum a b c d
    by_cases ht : triv a b c d
    · rw [eight_triv a b c d ht]; simp [ht]
    · rw [eight_distinct a b c d (distinct_nat n a b c d ha hb hc hd hse ht)]; simp [ht]
  · simp [hse]

theorem lsum_eq_zero {α : Type} (l : List α) (f : α → Int) (h : ∀ a ∈ l, f a = 0) : lsum l f = 0 := by
  rw [lsum_congr l f (fun _ => 0) h, lsum_zero]

theorem lsum_neg {α : Type} (l : List α) (f : α → Int) : lsum l (fun a => -f a) = -lsum l f := by
  have := lsum_mul_left l (-1) f; simp only [Int.neg_one_mul] at this; exact this

theorem lsum_pick (n x : Nat) (hx : x < 2 ^ n) (g : Nat → Int) :
    lsum (List.range (2 ^ n)) (fun c => if c = x then g c else 0) = g x := by
  have : ∀ (R : List Nat), R.Nodup → lsum R (fun c => if c = x then g c else 0)
      = if x ∈ R then g x else 0 := by
    intro R
    induction R with
    | nil => intro; rfl
    | cons r t ih =>
      intro h; rw [List.nodup_cons] at h; rw [lsum_cons, ih h.2]
      by_cases hr : r = x
      · subst hr; simp [h.1]
      · simp [hr, Ne.symm hr]
  rw [this _ List.nodup_range]; simp [hx]

theorem sum4_const (n : Nat) (F : Nat → Nat → Int) :
    lsum (List.range (2 ^ n)) (fun a => lsum (List.range (2 ^ n)) (fun b => F a b)) =
      lsum (List.range (2 ^ n)) (fun a => lsum (List.range (2 ^ n)) (fun b => F a b)) := rfl

theorem count_eq_ac (n : Nat) :
    sum4 n (fun a b c d => if a = c ∧ b = d then 1 else 0) = 4 ^ n := by
  unfold sum4
  have : ∀ a ∈ List.range (2 ^ n), ∀ b ∈ List.range (2 ^ n), (lsum (List.range (2 ^ n)) fun c =>
      lsum (List.range (2 ^ n)) fun d => if a = c ∧ b = d then (1 : Int) else 0) = 1 := by
    intro a ha b hb; rw [List.mem_range] at ha hb
    rw [lsum_congr _ _ (fun c => if c = a then lsum (List.range (2 ^ n))
      (fun d => if d = b then (1 : Int) else 0) else 0) (fun c _ => by
        by_cases h : c = a
        · subst h; simp only [true_and, ↓reduceIte]; apply lsum_congr; intro d _
          by_cases h' : d = b
          · subst h'; simp
          · have h'' : ¬ b = d := fun e => h' e.symm
            simp [h', h'']
        · simp only [h, ↓reduceIte, Ne.symm h, false_and]; exact lsum_zero _)]
    rw [lsum_pick n a ha, lsum_pick n b hb]
  rw [lsum_congr _ _ _ (fun a ha => lsum_congr _ _ _ (fun b hb => this a ha b hb))]
  simp only [lsum_const, List.length_range]; push_cast
  rw [Int.mul_one, ← Int.mul_pow]; rfl

theorem count_eq_ad (n : Nat) :
    sum4 n (fun a b c d => if a = d ∧ b = c then 1 else 0) = 4 ^ n := by
  rw [← count_eq_ac n, ← sum4_swap34]

theorem count_eq_all (n : Nat) :
    sum4 n (fun a b c d => if a = b ∧ b = c ∧ c = d then 1 else 0) = 2 ^ n := by
  unfold sum4
  have : ∀ a ∈ List.range (2 ^ n), (lsum (List.range (2 ^ n)) fun b => lsum (List.range (2 ^ n)) fun c =>
      lsum (List.range (2 ^ n)) fun d => if a = b ∧ b = c ∧ c = d then (1 : Int) else 0) = 1 := by
    intro a ha; rw [List.mem_range] at ha
    have step : ∀ (P : Nat → Prop) [DecidablePred P] (F : Nat → Int),
        (∀ x, ¬ P x → F x = 0) → (∀ x, P x → x = a) → P a →
        lsum (List.range (2 ^ n)) F = F a := by
      intro P _ F h0 h1 ha'
      rw [lsum_congr _ _ (fun x => if x = a then F x else 0) (fun x _ => by
        by_cases hx : x = a
        · simp [hx]
        · simp only [hx, ↓reduceIte]; apply h0; intro hp; exact hx (h1 x hp))]
      exact lsum_pick n a ha F
    rw [step (· = a) _ (fun b hb => by
        apply lsum_eq_zero ; intro c _; apply lsum_eq_zero; intro d _
        simp only [ite_eq_right_iff]; intro h; exact absurd h.1.symm hb) (fun _ h => h) rfl]
    rw [step (· = a) _ (fun c hc => by
        apply lsum_eq_zero; intro d _
        simp only [ite_eq_right_iff]; intro h; exact absurd h.2.1.symm hc) (fun _ h => h) rfl]
    rw [step (· = a) _ (fun d hd => by
        simp only [ite_eq_right_iff]; intro h; exact absurd h.2.2.symm hd) (fun _ h => h) rfl]
    simp
  rw [lsum_congr _ _ _ this, lsum_const, List.length_range]; push_cast; omega

/-- **Section 6.1.** The number of bad 4-sets in `{0,1}^n` is `Q_n = (6^n − 2·4^n + 2^n)/8`. -/
theorem count_bad4 (n : Nat) : 8 * Q n = 6 ^ n - 2 * 4 ^ n + 2 ^ n := by
  -- every non-trivial ordered collision is one of the 8 orderings of a canonical one
  have h8 : sum4 n (NT n) = 8 * Q n := by
    rw [sum4_congr n (NT n) _ (fun a b c d ha hb hc hd => NT_eq n a b c d ha hb hc hd)]
    simp only [sum4_add]
    have r1 := sum4_swap12 n (Can n)
    have r2 := sum4_swap34 n (Can n)
    have r3 := sum4_swap34 n (fun a b c d => Can n b a c d); simp only [r1] at r3
    have r4 := sum4_pairs n (Can n)
    have r5 := sum4_pairs n (fun a b c d => Can n b a c d); simp only [r1] at r5
    have r6 := sum4_pairs n (fun a b c d => Can n a b d c); simp only [r2] at r6
    have r7 := sum4_pairs n (fun a b c d => Can n b a d c); simp only [r3] at r7
    rw [r1, r2, r3, r4, r5, r6, r7]; unfold Q; omega
  -- ordered collisions = non-trivial + trivial, and inclusion–exclusion for the trivial ones
  have hsplit : sum4 n (fun a b c d => if se n a b c d then 1 else 0) =
      sum4 n (NT n) + sum4 n (fun a b c d => if a = c ∧ b = d then 1 else 0) +
        sum4 n (fun a b c d => if a = d ∧ b = c then 1 else 0) -
        sum4 n (fun a b c d => if a = b ∧ b = c ∧ c = d then 1 else 0) := by
    have : ∀ G : Nat → Nat → Nat → Nat → Int, sum4 n G - sum4 n (fun a b c d => if a = b ∧ b = c ∧ c = d then 1 else 0)
        = sum4 n (fun a b c d => G a b c d + -(if a = b ∧ b = c ∧ c = d then 1 else 0)) := by
      intro G; rw [sum4_add]; unfold sum4; simp only [lsum_neg]; omega
    rw [← sum4_add, ← sum4_add, this]
    apply sum4_congr; intro a b c d _ _ _ _
    unfold NT
    by_cases ht : triv a b c d
    · have hs := se_of_triv n a b c d ht
      simp only [hs, ht, not_true, and_false, ↓reduceIte]
      unfold triv at ht
      by_cases e1 : a = c <;> by_cases e2 : b = d <;> by_cases e3 : a = d <;> by_cases e4 : b = c <;>
        simp_all <;> omega
    · simp only [ht, not_false_eq_true, and_true]
      unfold triv at ht
      have n1 : ¬ (a = c ∧ b = d) := fun h => ht (Or.inl h)
      have n2 : ¬ (a = d ∧ b = c) := fun h => ht (Or.inr h)
      have n3 : ¬ (a = b ∧ b = c ∧ c = d) := fun h => n1 ⟨by omega, by omega⟩
      simp only [n1, n2, n3, ↓reduceIte]; split <;> simp
  rw [count_ordered, count_eq_ac, count_eq_ad, count_eq_all] at hsplit
  omega

end Sidon

/-! ## Axioms -/

#print axioms Sidon.theorem_3_1
#print axioms Sidon.theorem_1_3
#print axioms Sidon.a20_le_5375
#print axioms Sidon.lemma_5_1
#print axioms Sidon.reduction_a7
#print axioms Sidon.extension_step
#print axioms Sidon.size25_constraints
#print axioms Sidon.count_bad4
#print axioms Sidon.prop_6_1
#print axioms Sidon.lemma_6_2
#print axioms Sidon.lemma_9_1
#print axioms Sidon.python_criterion
#print axioms Sidon.remark_3_2
