module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Bhowmick, Shachar Lovett,
   "Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds", lipics-ccc-2015-72, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.72. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Instances.AddCircle.Real
public import PaperLib.Algebra.Group.GroupPolynomial

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Shared Definitions for Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds

Core definitions for Abhishek Bhowmick and Shachar Lovett,
*Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds* (LIPIcs CCC 2015,
doi:10.4230/LIPIcs.CCC.2015.72).

All definitions reuse canonical `Mathlib` and `PaperLib` carriers:
* `UnitAddCircle` (`AddCircle (1 : ℝ)`) for the torus $\mathbb{T} = \mathbb{R} / \mathbb{Z}$,
* `AddCircle.toCircle` for the additive character $e : \mathbb{T} \to \mathbb{C}^*$,
* `GroupPolynomial.IsGroupPolynomialOfDegLe` and `GroupPolynomial.groupPolynomialDegree` for
  nonclassical polynomials and their degree (Definition 2.1),
* `MvPolynomial` over `ZMod m` for classical multivariate polynomials.
-/

namespace Papers.lipics_ccc_2015_72

open scoped BigOperators

public section

/-- The standard additive character $e : \mathbb{T} \to \mathbb{C}^*$ given by
$e(x) = \exp(2 \pi i x)$ on $\mathbb{T} = \mathbb{R} / \mathbb{Z}$. -/
@[expose] noncomputable def torusChar (x : UnitAddCircle) : ℂ :=
  (AddCircle.toCircle x : ℂ)

/-- Nonclassical polynomial of degree at most `d` over `𝔽_p^n` (Definition 2.1):
annihilated by all `(d + 1)`-fold directional derivatives. -/
abbrev IsNonclassicalPolyOfDegLe (p n d : ℕ)
    (f : (Fin n → ZMod p) → UnitAddCircle) : Prop :=
  GroupPolynomial.IsGroupPolynomialOfDegLe d f

/-- The degree of a nonclassical polynomial `f : 𝔽_p^n → 𝕋` (Definition 2.1). -/
noncomputable abbrev nonclassicalDeg (p n : ℕ)
    (f : (Fin n → ZMod p) → UnitAddCircle) : ℕ :=
  GroupPolynomial.groupPolynomialDegree f

/-- The subgroup $\mathbb{U}_{p,k} := \frac{1}{p^k}\mathbb{Z}/\mathbb{Z} \le \mathbb{T}$ of
elements annihilated by $p^k$ (Section 2.1). -/
def torusSubgroup (p k : ℕ) : AddSubgroup UnitAddCircle where
  carrier := {x : UnitAddCircle | (p ^ k : ℕ) • x = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (p ^ k : ℕ) • (a + b) = 0
    change (p ^ k : ℕ) • a = 0 at ha
    change (p ^ k : ℕ) • b = 0 at hb
    rw [nsmul_add, ha, hb, add_zero]
  neg_mem' {x} hx := by
    change (p ^ k : ℕ) • (-x) = 0
    change (p ^ k : ℕ) • x = 0 at hx
    rw [smul_neg, hx, neg_zero]

/-- A nonclassical polynomial $f : \mathbb{F}_p^n \to \mathbb{T}$ has depth strictly less than
`k` (equivalently depth $\le k - 1$) if $f(x) - f(0) \in \mathbb{U}_{p,k}$ for all
$x \in \mathbb{F}_p^n$ (Section 2.1). In `TaoZiegler.lean`, this is proved equivalent to the
Tao–Ziegler normal form having all terms of depth $< k$. -/
def HasDepthLt (p n k : ℕ) (f : (Fin n → ZMod p) → UnitAddCircle) : Prop :=
  ∀ x : Fin n → ZMod p, f x - f 0 ∈ torusSubgroup p k

/-- Embedding of a Boolean vector $b \in \{0,1\}^n$ into $\mathbb{F}_p^n$ (or $\mathbb{Z}_m^n$). -/
@[expose] def boolToZMod {m n : ℕ} (b : Fin n → Bool) : Fin n → ZMod m :=
  fun i ↦ if b i then 1 else 0

/-- The Hamming weight $\sum_{i=1}^n |x_i|$ of a vector $x \in \mathbb{F}_p^n$ (using the canonical
lift $|\cdot| : \mathbb{F}_p \to \{0, \dots, p-1\}$). -/
@[expose] def hammingWeight {p n : ℕ} (x : Fin n → ZMod p) : ℕ :=
  ∑ i : Fin n, (x i).val

/-- The Hamming weight of a Boolean vector $b : \mathrm{Fin}\, n \to \mathrm{Bool}$. -/
@[expose] def boolWeight {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ b i = true).card

/-- The Hamming ball $B(n, d) = \{x \in \{0,1\}^n : \sum x_i \le d\}$ (Section 5). -/
def hammingBall (n d : ℕ) : Set (Fin n → Bool) :=
  {b : Fin n → Bool | boolWeight b ≤ d}

/-- Primitive $m$-th root of unity $\omega_m = \exp(2\pi i / m)$ (Section 3). -/
@[expose] noncomputable def omegaRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- The majority function $\mathrm{MAJ} : \mathbb{F}_2^n \to \mathbb{F}_2$ (Section 4):
outputs `0` if $\sum_{i=1}^n |x_i| \le n / 2$ and `1` otherwise. -/
def majBool {n : ℕ} (x : Fin n → ZMod 2) : ZMod 2 :=
  if hammingWeight x ≤ n / 2 then 0 else 1

/-- The majority function $\mathrm{MAJ} : \mathbb{F}_2^n \to \{0, 1/2\} \subset \mathbb{T}$
identifying $\mathbb{F}_2$ with $\{0, 1/2\} \subset \mathbb{T}$ (Sections 1.3 and 4). -/
noncomputable def majTorus {n : ℕ} (x : Fin n → ZMod 2) : UnitAddCircle :=
  (((majBool x).val : ℝ) / 2 : ℝ)

/-- Weak representation of the OR function by nonclassical polynomials $f_i : \mathbb{F}_{p_i}^n
\to \mathbb{T}$ (Definition 5.1). -/
def WeaklyRepresentsOR {r n : ℕ} (p : Fin r → ℕ)
    (f : ∀ i : Fin r, (Fin n → ZMod (p i)) → UnitAddCircle) : Prop :=
  (∀ i : Fin r, f i 0 = 0) ∧
    ∀ b : Fin n → Bool, b ≠ (fun _ ↦ false) → ∃ i : Fin r, f i (boolToZMod b) ≠ 0

/-- Weak representation of the OR function by a single nonclassical polynomial
$f : \mathbb{F}_p^n \to \mathbb{T}$ (Lemma 5.2). -/
def WeaklyRepresentsORSingle (p n : ℕ) (f : (Fin n → ZMod p) → UnitAddCircle) : Prop :=
  f 0 = 0 ∧ ∀ b : Fin n → Bool, b ≠ (fun _ ↦ false) → f (boolToZMod b) ≠ 0

/-- Weak representation of the OR function modulo $m$ by a classical polynomial
$P \in \mathbb{Z}_m[x_1, \dots, x_n]$ (Appendix A). -/
def WeaklyRepresentsORMod (m n : ℕ) (P : MvPolynomial (Fin n) (ZMod m)) : Prop :=
  MvPolynomial.eval 0 P = 0 ∧
    ∀ b : Fin n → Bool, b ≠ (fun _ ↦ false) → MvPolynomial.eval (boolToZMod b) P ≠ 0

/-! ### Basic API for `torusChar`, `torusSubgroup`, `HasDepthLt`, and `majBool` -/

theorem torusChar_zero : torusChar 0 = 1 := by
  simp [torusChar]

theorem torusChar_add (x y : UnitAddCircle) :
    torusChar (x + y) = torusChar x * torusChar y := by
  simp [torusChar, AddCircle.toCircle_add]

theorem torusChar_neg (x : UnitAddCircle) :
    torusChar (-x) = starRingEnd ℂ (torusChar x) := by
  rw [torusChar, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, torusChar]

theorem torusChar_sub (x y : UnitAddCircle) :
    torusChar (x - y) = torusChar x * starRingEnd ℂ (torusChar y) := by
  rw [sub_eq_add_neg, torusChar_add, torusChar_neg]

theorem norm_torusChar (x : UnitAddCircle) : ‖torusChar x‖ = 1 := by
  simp [torusChar]

theorem torusChar_coe (r : ℝ) :
    torusChar (r : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := by
  simp [torusChar, AddCircle.toCircle]
  ring_nf

theorem torusChar_eq_one_iff (x : UnitAddCircle) : torusChar x = 1 ↔ x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [torusChar_coe, Complex.exp_eq_one_iff, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hk' : (r : ℂ) = (k : ℂ) := by
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        exact mul_left_cancel₀ hpi (by linear_combination hk)
      have hrk : r = (k : ℝ) := by exact_mod_cast hk'
      exact ⟨k, by simp [zsmul_eq_mul, hrk]⟩
    · rintro ⟨k, hk⟩
      have hrk : r = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
      exact ⟨k, by rw [hrk]; push_cast; ring⟩

theorem mem_torusSubgroup_iff {p k : ℕ} {x : UnitAddCircle} :
    x ∈ torusSubgroup p k ↔ (p ^ k : ℕ) • x = 0 :=
  Iff.rfl

theorem hasDepthLt_iff {p n k : ℕ} {f : (Fin n → ZMod p) → UnitAddCircle} :
    HasDepthLt p n k f ↔ ∀ x : Fin n → ZMod p, (p ^ k : ℕ) • (f x - f 0) = 0 :=
  Iff.rfl

theorem mem_torusSubgroup_of_hasDepthLt {p n k : ℕ} {f : (Fin n → ZMod p) → UnitAddCircle}
    (hf : HasDepthLt p n k f) (h0 : f 0 ∈ torusSubgroup p k) (x : Fin n → ZMod p) :
    f x ∈ torusSubgroup p k := by
  have h := (torusSubgroup p k).add_mem (hf x) h0
  simpa [sub_add_cancel] using h

theorem mem_torusSubgroup_of_hasDepthLt_of_zero {p n k : ℕ}
    {f : (Fin n → ZMod p) → UnitAddCircle} (hf : HasDepthLt p n k f) (h0 : f 0 = 0)
    (x : Fin n → ZMod p) : f x ∈ torusSubgroup p k :=
  mem_torusSubgroup_of_hasDepthLt hf (h0 ▸ (torusSubgroup p k).zero_mem) x

theorem boolToZMod_false {m n : ℕ} :
    boolToZMod (m := m) (fun _ : Fin n ↦ false) = 0 := by
  ext i
  simp [boolToZMod]

theorem hammingWeight_boolToZMod {p n : ℕ} [hp : Fact p.Prime] (b : Fin n → Bool) :
    hammingWeight (boolToZMod (m := p) b) = boolWeight b := by
  have h1val : (1 : ZMod p).val = 1 := @ZMod.val_one p ⟨hp.out.one_lt⟩
  simp only [hammingWeight, boolWeight, boolToZMod, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases b i <;> simp [h1val]

theorem majBool_eq_zero_iff {n : ℕ} (x : Fin n → ZMod 2) :
    majBool x = 0 ↔ hammingWeight x ≤ n / 2 := by
  unfold majBool
  split_ifs with h
  · simp [h]
  · simp [h]

theorem majBool_eq_one_iff {n : ℕ} (x : Fin n → ZMod 2) :
    majBool x = 1 ↔ n / 2 < hammingWeight x := by
  unfold majBool
  split_ifs with h
  · simp [Nat.not_lt.mpr h]
  · simp [Nat.lt_of_not_ge h]

theorem majTorus_eq_zero_of_majBool_eq_zero {n : ℕ} {x : Fin n → ZMod 2} (h : majBool x = 0) :
    majTorus x = 0 := by
  simp [majTorus, h]

theorem majTorus_eq_half_of_majBool_eq_one {n : ℕ} {x : Fin n → ZMod 2} (h : majBool x = 1) :
    majTorus x = ((1 / 2 : ℝ) : UnitAddCircle) := by
  simp [majTorus, h, ZMod.val_one]

theorem half_ne_zero_unitAddCircle : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff] at h
  rcases h with ⟨k, hk⟩
  have h2 : (2 : ℝ) * (k : ℝ) = 1 := by
    have hk' : (k : ℝ) = 1 / 2 := by simpa [zsmul_eq_mul] using hk
    linarith
  have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem majTorus_eq_zero_iff {n : ℕ} (x : Fin n → ZMod 2) :
    majTorus x = 0 ↔ majBool x = 0 := by
  constructor
  · intro h
    by_cases h0 : majBool x = 0
    · exact h0
    · have h1 : majBool x = 1 := by
        unfold majBool at h0 ⊢
        split_ifs at h0 ⊢
        · exact absurd rfl h0
        · rfl
      rw [majTorus_eq_half_of_majBool_eq_one h1] at h
      exact absurd h half_ne_zero_unitAddCircle
  · exact majTorus_eq_zero_of_majBool_eq_zero

theorem omegaRoot_pow (m k : ℕ) :
    omegaRoot m ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) := by
  rw [omegaRoot, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem omegaRoot_pow_eq_torusChar (m k : ℕ) :
    omegaRoot m ^ k = torusChar (((k : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) := by
  rw [omegaRoot_pow, torusChar_coe]
  congr 1
  push_cast
  ring

theorem norm_omegaRoot (m : ℕ) : ‖omegaRoot m‖ = 1 := by
  rw [omegaRoot]
  have harg :
      (2 * Real.pi * Complex.I / (m : ℂ)) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem mem_hammingBall_iff {n d : ℕ} {b : Fin n → Bool} :
    b ∈ hammingBall n d ↔ boolWeight b ≤ d :=
  Iff.rfl

theorem weaklyRepresentsOR_iff {r n : ℕ} {p : Fin r → ℕ}
    {f : ∀ i : Fin r, (Fin n → ZMod (p i)) → UnitAddCircle} :
    WeaklyRepresentsOR p f ↔
      (∀ i : Fin r, f i 0 = 0) ∧
        ∀ b : Fin n → Bool, b ≠ (fun _ ↦ false) → ∃ i : Fin r, f i (boolToZMod b) ≠ 0 :=
  Iff.rfl

theorem weaklyRepresentsORSingle_iff {p n : ℕ} {f : (Fin n → ZMod p) → UnitAddCircle} :
    WeaklyRepresentsORSingle p n f ↔
      f 0 = 0 ∧ ∀ b : Fin n → Bool, b ≠ (fun _ ↦ false) → f (boolToZMod b) ≠ 0 :=
  Iff.rfl

theorem weaklyRepresentsORMod_iff {m n : ℕ} {P : MvPolynomial (Fin n) (ZMod m)} :
    WeaklyRepresentsORMod m n P ↔
      MvPolynomial.eval 0 P = 0 ∧
        ∀ b : Fin n → Bool, b ≠ (fun _ ↦ false) → MvPolynomial.eval (boolToZMod b) P ≠ 0 :=
  Iff.rfl

end

end Papers.lipics_ccc_2015_72
