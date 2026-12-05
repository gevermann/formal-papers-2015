module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanya Kostova, Geoffrey Oxberry, Kyle
   Chand, William Arrighi, "Error bounds and analysis of proper orthogonal decomposition model
   reduction methods using snapshots from the solution and the time derivatives",
   arXiv:1501.02004, https://arxiv.org/abs/1501.02004. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Lagrange and Cubic Hermite Interpolation Bounds

This module formalizes the one-dimensional vector-valued polynomial interpolation operators and
sharp remainder estimates used in the snapshot-error analysis of Kostova, Oxberry, Chand, and
Arrighi (`arXiv:1501.02004v1`):

- Linear Lagrange interpolation on `[a, b]` (`lagrangeLinearInterp`), endpoint identities,
  convex-combination weight bounds, the quadratic midpoint bound
  `|(t - a) * (t - b)| ≤ (b - a) ^ 2 / 4`, and the second-derivative remainder bound
  `Ψ * ((b - a) ^ 2 / 8)` in an arbitrary real normed space.
- Cubic Hermite interpolation on `[a, b]` (`hermiteCubicInterp`) via the four Hermite basis
  functions (`hermiteH00`, `hermiteH10`, `hermiteH01`, `hermiteH11`), endpoint value and
  first-derivative identities, vanishing of the fourth derivative, sharp basis bounds on
  `[a, b]`, and the fourth-derivative remainder bound `Φ * ((b - a) ^ 4 / 384)` in an arbitrary
  real normed space.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_1501_02004

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Linear Lagrange Interpolation -/

/-- Linear Lagrange interpolant on `[a, b]` taking values `ya` at `a` and `yb` at `b`. -/
@[expose] noncomputable def lagrangeLinearInterp (a b : ℝ) (ya yb : E) (t : ℝ) : E :=
  ((t - b) / (a - b)) • ya + ((t - a) / (b - a)) • yb

/-- Unapplied definitional equation for `lagrangeLinearInterp`. -/
theorem lagrangeLinearInterp_def (a b : ℝ) (ya yb : E) :
    lagrangeLinearInterp a b ya yb =
      fun t ↦ ((t - b) / (a - b)) • ya + ((t - a) / (b - a)) • yb :=
  rfl

/-- Pointwise evaluation formula for `lagrangeLinearInterp`. -/
@[simp]
theorem lagrangeLinearInterp_apply (a b : ℝ) (ya yb : E) (t : ℝ) :
    lagrangeLinearInterp a b ya yb t =
      ((t - b) / (a - b)) • ya + ((t - a) / (b - a)) • yb :=
  rfl

/-- Linear Lagrange interpolation reproduces `ya` at the left endpoint `a`. -/
theorem lagrangeLinearInterp_left {a b : ℝ} (hab : a ≠ b) (ya yb : E) :
    lagrangeLinearInterp a b ya yb a = ya := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp [div_self hab']

/-- Linear Lagrange interpolation reproduces `yb` at the right endpoint `b`. -/
theorem lagrangeLinearInterp_right {a b : ℝ} (hab : a ≠ b) (ya yb : E) :
    lagrangeLinearInterp a b ya yb b = yb := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp [div_self hba]

/-- The Lagrange interpolation weights sum to `1` whenever `a ≠ b`. -/
theorem lagrangeWeight_sum {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    (t - b) / (a - b) + (t - a) / (b - a) = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  field_simp
  ring

/-- Nonnegativity of the left Lagrange weight on `[a, b]` for `a < b`. -/
theorem lagrangeWeightLeft_nonneg {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    0 ≤ (t - b) / (a - b) :=
  div_nonneg_of_nonpos (sub_nonpos.mpr ht.2) (sub_neg.mpr hab).le

/-- Upper bound `1` on the left Lagrange weight on `[a, b]` for `a < b`. -/
theorem lagrangeWeightLeft_le_one {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    (t - b) / (a - b) ≤ 1 := by
  have hrew : (t - b) / (a - b) = (b - t) / (b - a) := by
    have : a - b = -(b - a) := by ring
    rw [this, div_neg, ← neg_div]
    ring
  rw [hrew, div_le_one (sub_pos.mpr hab)]
  linarith [ht.1]

/-- Nonnegativity of the right Lagrange weight on `[a, b]` for `a < b`. -/
theorem lagrangeWeightRight_nonneg {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    0 ≤ (t - a) / (b - a) :=
  div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le

/-- Upper bound `1` on the right Lagrange weight on `[a, b]` for `a < b`. -/
theorem lagrangeWeightRight_le_one {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    (t - a) / (b - a) ≤ 1 := by
  rw [div_le_one (sub_pos.mpr hab)]
  linarith [ht.2]

/-- Sharp quadratic bound `|(t - a) * (t - b)| ≤ (b - a) ^ 2 / 4` on `[a, b]`. -/
theorem abs_sub_mul_sub_le {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    |(t - a) * (t - b)| ≤ (b - a) ^ 2 / 4 := by
  have hnonpos : (t - a) * (t - b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr ht.2)
  rw [abs_of_nonpos hnonpos]
  nlinarith [sq_nonneg (2 * t - (a + b))]

/-- First derivative of `lagrangeLinearInterp a b ya yb` at any point `t`. -/
theorem hasDerivAt_lagrangeLinearInterp (a b : ℝ) (ya yb : E) (t : ℝ) :
    HasDerivAt (lagrangeLinearInterp a b ya yb)
      ((1 / (a - b)) • ya + (1 / (b - a)) • yb) t := by
  rw [lagrangeLinearInterp_def]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - b) / (a - b)) (1 / (a - b)) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const b).mul_const ((a - b)⁻¹)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - a) / (b - a)) (1 / (b - a)) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const a).mul_const ((b - a)⁻¹)
  exact (h1.smul_const ya).add (h2.smul_const yb)

private theorem rolle_sub {a b u v : ℝ} {f f' : ℝ → ℝ} (huv : u < v)
    (hau : a ≤ u) (hvb : v ≤ b) (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (heq : f u = f v) : ∃ c ∈ Set.Ioo u v, f' c = 0 :=
  exists_hasDerivAt_eq_zero huv
    (fun s hs ↦ (hf s ⟨hau.trans hs.1, hs.2.trans hvb⟩).continuousAt.continuousWithinAt)
    heq (fun s hs ↦ hf s ⟨hau.trans hs.1.le, hs.2.le.trans hvb⟩)

private theorem hasDerivAt_quad_sub (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - a) * (s - b)) ((t - b) + (t - a)) t :=
  (((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).sub_const b)).congr_deriv (by simp)

private theorem norm_le_of_dual_eq_mul_div {err yk : E} {ωt Φ B : ℝ} {k : ℕ}
    (g : StrongDual ℝ E) (hg_norm : ‖g‖ ≤ 1) (hg_err : g err = ‖err‖)
    (hΦ : 0 ≤ Φ) (hyk : ‖yk‖ ≤ Φ) (hωt : ωt ≠ 0) (hk : (k : ℝ) ≠ 0)
    (hω_le : |ωt| / (k : ℝ) ≤ B) (hzero : g yk - (g err / ωt) * (k : ℝ) = 0) :
    ‖err‖ ≤ Φ * B := by
  have hg_eq : g err = g yk * (ωt / (k : ℝ)) := by
    have h1 : g err / ωt = g yk / (k : ℝ) :=
      eq_div_of_mul_eq hk (sub_eq_zero.mp hzero).symm
    calc
      g err = (g err / ωt) * ωt := (div_mul_cancel₀ _ hωt).symm
      _ = (g yk / (k : ℝ)) * ωt := by rw [h1]
      _ = g yk * (ωt / (k : ℝ)) := by ring
  have hg_yk : |g yk| ≤ Φ := by
    calc
      |g yk| = ‖g yk‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g‖ * ‖yk‖ := g.le_opNorm yk
      _ ≤ 1 * Φ := mul_le_mul hg_norm hyk (norm_nonneg _) zero_le_one
      _ = Φ := one_mul Φ
  calc
    ‖err‖ = g err := hg_err.symm
    _ ≤ |g err| := le_abs_self _
    _ = |g yk| * (|ωt| / (k : ℝ)) := by
      rw [hg_eq, abs_mul, abs_div, Nat.abs_cast]
    _ ≤ Φ * B := mul_le_mul hg_yk hω_le (by positivity) hΦ

private theorem hasDerivAt_dual_sub {f p : ℝ → E} {f' p' : E} {ω : ℝ → ℝ} {ω' c t : ℝ}
    (g : StrongDual ℝ E) (hf : HasDerivAt f f' t) (hp : HasDerivAt p p' t)
    (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ g (f s - p s) - c * ω s) (g (f' - p') - c * ω') t :=
  (g.hasFDerivAt.comp_hasDerivAt t (hf.sub hp)).sub (hω.const_mul c)

private theorem hasDerivAt_dual_sub_const {f : ℝ → E} {f' p' : E} {ω : ℝ → ℝ} {ω' c t : ℝ}
    (g : StrongDual ℝ E) (hf : HasDerivAt f f' t) (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ g (f s - p') - c * ω s) (g f' - c * ω') t :=
  (g.hasFDerivAt.comp_hasDerivAt t (hf.sub_const p')).sub (hω.const_mul c)

/-- Second-derivative remainder bound for linear Lagrange interpolation in a real normed space. -/
theorem norm_sub_lagrangeLinearInterp_le {a b Ψ : ℝ} (hab : a < b) (hΨ : 0 ≤ Ψ)
    {y y' y'' : ℝ → E}
    (hy : ∀ t ∈ Set.Icc a b, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Set.Icc a b, HasDerivAt y' (y'' t) t)
    (hy'' : ∀ t ∈ Set.Icc a b, ‖y'' t‖ ≤ Ψ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖y t - lagrangeLinearInterp a b (y a) (y b) t‖ ≤ Ψ * ((b - a) ^ 2 / 8) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hne : a ≠ b := hab.ne
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rw [lagrangeLinearInterp_left hne, sub_self, norm_zero]; exact mul_nonneg hΨ (by positivity)
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · rw [lagrangeLinearInterp_right hne, sub_self, norm_zero]; exact mul_nonneg hΨ (by positivity)
  set p := lagrangeLinearInterp a b (y a) (y b)
  set err := y t - p t
  obtain ⟨g, hg_norm, hg_err⟩ := exists_dual_vector'' ℝ err
  set ω : ℝ → ℝ := fun s ↦ (s - a) * (s - b)
  set ω' : ℝ → ℝ := fun s ↦ (s - b) + (s - a)
  have hωt : ω t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hat.ne') (sub_ne_zero.mpr htb.ne)
  set c : ℝ := g err / ω t
  set p' : E := (1 / (a - b)) • y a + (1 / (b - a)) • y b
  set ψ : ℝ → ℝ := fun s ↦ g (y s - p s) - c * ω s
  set ψ' : ℝ → ℝ := fun s ↦ g (y' s - p') - c * ω' s
  set ψ'' : ℝ → ℝ := fun s ↦ g (y'' s) - c * 2
  have hω'_deriv : ∀ s : ℝ, HasDerivAt ω' 2 s := fun s ↦
    (((hasDerivAt_id s).sub_const b).add ((hasDerivAt_id s).sub_const a)).congr_deriv
      (by norm_num)
  have hψ_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt ψ (ψ' s) s := fun s hs ↦
    hasDerivAt_dual_sub g (hy s hs) (hasDerivAt_lagrangeLinearInterp a b (y a) (y b) s)
      (hasDerivAt_quad_sub a b s)
  have hψ'_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' s) s := fun s hs ↦
    hasDerivAt_dual_sub_const g (hy' s hs) (hω'_deriv s)
  have hpa : p a = y a := lagrangeLinearInterp_left hne (y a) (y b)
  have hpb : p b = y b := lagrangeLinearInterp_right hne (y a) (y b)
  have hψa : ψ a = 0 := by simp [ψ, hpa, ω]
  have hψb : ψ b = 0 := by simp [ψ, hpb, ω]
  have hψt : ψ t = 0 := by simp only [ψ, err, c]; rw [div_mul_cancel₀ _ hωt, sub_self]
  obtain ⟨c₁, hc₁, hψ'c₁⟩ := rolle_sub hat le_rfl htb.le hψ_deriv (hψa.trans hψt.symm)
  obtain ⟨c₂, hc₂, hψ'c₂⟩ := rolle_sub htb hat.le le_rfl hψ_deriv (hψt.trans hψb.symm)
  obtain ⟨ζ, hζ, hψ''ζ⟩ :=
    rolle_sub (hc₁.2.trans hc₂.1) hc₁.1.le hc₂.2.le hψ'_deriv (hψ'c₁.trans hψ'c₂.symm)
  have hζ_mem : ζ ∈ Set.Icc a b := ⟨hc₁.1.le.trans hζ.1.le, hζ.2.le.trans hc₂.2.le⟩
  have hω_le : |ω t| / (2 : ℕ) ≤ (b - a) ^ 2 / 8 := by
    have h1 : |ω t| / 2 ≤ ((b - a) ^ 2 / 4) / 2 :=
      div_le_div_of_nonneg_right (abs_sub_mul_sub_le ht) zero_le_two
    norm_num at h1 ⊢; linarith
  exact norm_le_of_dual_eq_mul_div (k := 2) g hg_norm hg_err hΨ (hy'' ζ hζ_mem) hωt
    (by norm_num) hω_le hψ''ζ

/-! ### Cubic Hermite Interpolation -/

/-- First value-basis polynomial `H₀₀(t) = (1 + 2(t - a)/(b - a)) ((t - b)/(a - b))^2`. -/
@[expose] noncomputable def hermiteH00 (a b t : ℝ) : ℝ :=
  (1 + 2 * (t - a) / (b - a)) * ((t - b) / (a - b)) ^ 2

/-- Unapplied definitional equation for `hermiteH00`. -/
theorem hermiteH00_def (a b : ℝ) :
    hermiteH00 a b = fun t ↦ (1 + 2 * (t - a) / (b - a)) * ((t - b) / (a - b)) ^ 2 := rfl

/-- Pointwise evaluation formula for `hermiteH00`. -/
@[simp] theorem hermiteH00_apply (a b t : ℝ) :
    hermiteH00 a b t = (1 + 2 * (t - a) / (b - a)) * ((t - b) / (a - b)) ^ 2 := rfl

/-- Second value-basis polynomial `H₁₀(t) = (1 + 2(t - b)/(a - b)) ((t - a)/(b - a))^2`. -/
@[expose] noncomputable def hermiteH10 (a b t : ℝ) : ℝ :=
  (1 + 2 * (t - b) / (a - b)) * ((t - a) / (b - a)) ^ 2

/-- Unapplied definitional equation for `hermiteH10`. -/
theorem hermiteH10_def (a b : ℝ) :
    hermiteH10 a b = fun t ↦ (1 + 2 * (t - b) / (a - b)) * ((t - a) / (b - a)) ^ 2 := rfl

/-- Pointwise evaluation formula for `hermiteH10`. -/
@[simp] theorem hermiteH10_apply (a b t : ℝ) :
    hermiteH10 a b t = (1 + 2 * (t - b) / (a - b)) * ((t - a) / (b - a)) ^ 2 := rfl

/-- First derivative-basis polynomial `H₀₁(t) = (t - a) ((t - b)/(a - b))^2`. -/
@[expose] noncomputable def hermiteH01 (a b t : ℝ) : ℝ :=
  (t - a) * ((t - b) / (a - b)) ^ 2

/-- Unapplied definitional equation for `hermiteH01`. -/
theorem hermiteH01_def (a b : ℝ) :
    hermiteH01 a b = fun t ↦ (t - a) * ((t - b) / (a - b)) ^ 2 := rfl

/-- Pointwise evaluation formula for `hermiteH01`. -/
@[simp] theorem hermiteH01_apply (a b t : ℝ) :
    hermiteH01 a b t = (t - a) * ((t - b) / (a - b)) ^ 2 := rfl

/-- Second derivative-basis polynomial `H₁₁(t) = (t - b) ((t - a)/(b - a))^2`. -/
@[expose] noncomputable def hermiteH11 (a b t : ℝ) : ℝ :=
  (t - b) * ((t - a) / (b - a)) ^ 2

/-- Unapplied definitional equation for `hermiteH11`. -/
theorem hermiteH11_def (a b : ℝ) :
    hermiteH11 a b = fun t ↦ (t - b) * ((t - a) / (b - a)) ^ 2 := rfl

/-- Pointwise evaluation formula for `hermiteH11`. -/
@[simp] theorem hermiteH11_apply (a b t : ℝ) :
    hermiteH11 a b t = (t - b) * ((t - a) / (b - a)) ^ 2 := rfl

/-- Cubic Hermite interpolant on `[a, b]` matching values `ya, yb` and slopes `dya, dyb`. -/
@[expose] noncomputable def hermiteCubicInterp (a b : ℝ) (ya yb dya dyb : E) (t : ℝ) : E :=
  hermiteH00 a b t • ya + hermiteH10 a b t • yb +
    hermiteH01 a b t • dya + hermiteH11 a b t • dyb

/-- Unapplied definitional equation for `hermiteCubicInterp`. -/
theorem hermiteCubicInterp_def (a b : ℝ) (ya yb dya dyb : E) :
    hermiteCubicInterp a b ya yb dya dyb = fun t ↦
      hermiteH00 a b t • ya + hermiteH10 a b t • yb +
        hermiteH01 a b t • dya + hermiteH11 a b t • dyb := rfl

/-- Pointwise evaluation formula for `hermiteCubicInterp`. -/
@[simp] theorem hermiteCubicInterp_apply (a b : ℝ) (ya yb dya dyb : E) (t : ℝ) :
    hermiteCubicInterp a b ya yb dya dyb t =
      hermiteH00 a b t • ya + hermiteH10 a b t • yb +
        hermiteH01 a b t • dya + hermiteH11 a b t • dyb := rfl

private theorem hermiteH00_unit {a b t : ℝ} (hab : a ≠ b) :
    hermiteH00 a b t = (1 + 2 * ((t - a) / (b - a))) * (1 - (t - a) / (b - a)) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp only [hermiteH00_apply]; field_simp; ring

private theorem hermiteH10_unit {a b t : ℝ} (hab : a ≠ b) :
    hermiteH10 a b t = (3 - 2 * ((t - a) / (b - a))) * ((t - a) / (b - a)) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp only [hermiteH10_apply]; field_simp; ring

private theorem hermiteH01_unit {a b t : ℝ} (hab : a ≠ b) :
    hermiteH01 a b t = (b - a) * ((t - a) / (b - a)) * (1 - (t - a) / (b - a)) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp only [hermiteH01_apply]; field_simp; ring

private theorem hermiteH11_unit {a b t : ℝ} (hab : a ≠ b) :
    hermiteH11 a b t = -(b - a) * (1 - (t - a) / (b - a)) * ((t - a) / (b - a)) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp only [hermiteH11_apply]; field_simp; ring

/-- `hermiteH00` evaluates to `1` at `a` whenever `a ≠ b`. -/
theorem hermiteH00_left {a b : ℝ} (hab : a ≠ b) : hermiteH00 a b a = 1 := by
  rw [hermiteH00_unit hab]; simp

/-- `hermiteH00` evaluates to `0` at `b` whenever `a ≠ b`. -/
theorem hermiteH00_right {a b : ℝ} (hab : a ≠ b) : hermiteH00 a b b = 0 := by
  rw [hermiteH00_unit hab]; simp [div_self (sub_ne_zero.mpr hab.symm)]

/-- `hermiteH10` evaluates to `0` at `a`. -/
theorem hermiteH10_left (a b : ℝ) : hermiteH10 a b a = 0 := by simp

/-- `hermiteH10` evaluates to `1` at `b` whenever `a ≠ b`. -/
theorem hermiteH10_right {a b : ℝ} (hab : a ≠ b) : hermiteH10 a b b = 1 := by
  rw [hermiteH10_unit hab]; simp [div_self (sub_ne_zero.mpr hab.symm)]; norm_num

/-- `hermiteH01` evaluates to `0` at `a`. -/
theorem hermiteH01_left (a b : ℝ) : hermiteH01 a b a = 0 := by simp

/-- `hermiteH01` evaluates to `0` at `b`. -/
theorem hermiteH01_right (a b : ℝ) : hermiteH01 a b b = 0 := by simp

/-- `hermiteH11` evaluates to `0` at `a`. -/
theorem hermiteH11_left (a b : ℝ) : hermiteH11 a b a = 0 := by simp

/-- `hermiteH11` evaluates to `0` at `b`. -/
theorem hermiteH11_right (a b : ℝ) : hermiteH11 a b b = 0 := by simp

/-- Cubic Hermite interpolation reproduces `ya` at the left endpoint `a`. -/
theorem hermiteCubicInterp_left {a b : ℝ} (hab : a ≠ b) (ya yb dya dyb : E) :
    hermiteCubicInterp a b ya yb dya dyb a = ya := by
  simp only [hermiteCubicInterp_apply, hermiteH00_left hab, hermiteH10_left,
    hermiteH01_left, hermiteH11_left, one_smul, zero_smul, add_zero]

/-- Cubic Hermite interpolation reproduces `yb` at the right endpoint `b`. -/
theorem hermiteCubicInterp_right {a b : ℝ} (hab : a ≠ b) (ya yb dya dyb : E) :
    hermiteCubicInterp a b ya yb dya dyb b = yb := by
  simp only [hermiteCubicInterp_apply, hermiteH00_right hab, hermiteH10_right hab,
    hermiteH01_right, hermiteH11_right, one_smul, zero_smul, add_zero, zero_add]

/-- The value-basis polynomials `hermiteH00` and `hermiteH10` sum identically to `1`. -/
theorem hermiteH00_add_hermiteH10 {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    hermiteH00 a b t + hermiteH10 a b t = 1 := by
  rw [hermiteH00_unit hab, hermiteH10_unit hab]; ring

/-- Nonnegativity of `hermiteH00` on `[a, b]` for `a < b`. -/
theorem hermiteH00_nonneg {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    0 ≤ hermiteH00 a b t := by
  rw [hermiteH00_unit hab.ne]
  have hu0 : 0 ≤ (t - a) / (b - a) := lagrangeWeightRight_nonneg hab ht
  exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Upper bound `1` on `hermiteH00` on `[a, b]` for `a < b`. -/
theorem hermiteH00_le_one {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    hermiteH00 a b t ≤ 1 := by
  rw [hermiteH00_unit hab.ne]
  have hu0 : 0 ≤ (t - a) / (b - a) := lagrangeWeightRight_nonneg hab ht
  have hu1 : (t - a) / (b - a) ≤ 1 := lagrangeWeightRight_le_one hab ht
  nlinarith [sq_nonneg ((t - a) / (b - a))]

/-- Nonnegativity of `hermiteH10` on `[a, b]` for `a < b`. -/
theorem hermiteH10_nonneg {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    0 ≤ hermiteH10 a b t := by
  rw [hermiteH10_unit hab.ne]
  have hu1 : (t - a) / (b - a) ≤ 1 := lagrangeWeightRight_le_one hab ht
  exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Upper bound `1` on `hermiteH10` on `[a, b]` for `a < b`. -/
theorem hermiteH10_le_one {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    hermiteH10 a b t ≤ 1 := by
  rw [hermiteH10_unit hab.ne]
  have hu0 : 0 ≤ (t - a) / (b - a) := lagrangeWeightRight_nonneg hab ht
  have hu1 : (t - a) / (b - a) ≤ 1 := lagrangeWeightRight_le_one hab ht
  nlinarith [sq_nonneg (1 - (t - a) / (b - a))]

private theorem hermiteH01_nonneg {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    0 ≤ hermiteH01 a b t := by
  rw [hermiteH01_unit hab.ne]
  exact mul_nonneg (mul_nonneg (sub_pos.mpr hab).le (lagrangeWeightRight_nonneg hab ht))
    (sq_nonneg _)

private theorem hermiteH11_nonpos {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    hermiteH11 a b t ≤ 0 := by
  rw [hermiteH11_unit hab.ne]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu1 : (t - a) / (b - a) ≤ 1 := lagrangeWeightRight_le_one hab ht
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (sq_nonneg _)

/-- Sharp bound `|hermiteH01 a b t| ≤ (4 / 27) * (b - a)` on `[a, b]` for `a < b`. -/
theorem abs_hermiteH01_le {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    |hermiteH01 a b t| ≤ (4 / 27 : ℝ) * (b - a) := by
  rw [abs_of_nonneg (hermiteH01_nonneg hab ht), hermiteH01_unit hab.ne]
  set u := (t - a) / (b - a)
  have hu0 : 0 ≤ u := lagrangeWeightRight_nonneg hab ht
  have hu1 : u ≤ 1 := lagrangeWeightRight_le_one hab ht
  have hu_bound : u * (1 - u) ^ 2 ≤ 4 / 27 := by nlinarith [sq_nonneg (3 * u - 1)]
  calc
    (b - a) * u * (1 - u) ^ 2 = (u * (1 - u) ^ 2) * (b - a) := by ring
    _ ≤ (4 / 27 : ℝ) * (b - a) := mul_le_mul_of_nonneg_right hu_bound (sub_pos.mpr hab).le

/-- Sharp bound `|hermiteH11 a b t| ≤ (4 / 27) * (b - a)` on `[a, b]` for `a < b`. -/
theorem abs_hermiteH11_le {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    |hermiteH11 a b t| ≤ (4 / 27 : ℝ) * (b - a) := by
  rw [abs_of_nonpos (hermiteH11_nonpos hab ht), hermiteH11_unit hab.ne]
  set u := (t - a) / (b - a)
  have hu0 : 0 ≤ u := lagrangeWeightRight_nonneg hab ht
  have hu1 : u ≤ 1 := lagrangeWeightRight_le_one hab ht
  have hu_bound : (1 - u) * u ^ 2 ≤ 4 / 27 := by nlinarith [sq_nonneg (3 * u - 2)]
  calc
    -(-(b - a) * (1 - u) * u ^ 2) = ((1 - u) * u ^ 2) * (b - a) := by ring
    _ ≤ (4 / 27 : ℝ) * (b - a) := mul_le_mul_of_nonneg_right hu_bound (sub_pos.mpr hab).le

/-- Sharp joint bound `|hermiteH01 a b t| + |hermiteH11 a b t| ≤ (b - a) / 4` on `[a, b]`. -/
theorem abs_hermiteH01_add_abs_hermiteH11_le {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    |hermiteH01 a b t| + |hermiteH11 a b t| ≤ (b - a) / 4 := by
  rw [abs_of_nonneg (hermiteH01_nonneg hab ht), abs_of_nonpos (hermiteH11_nonpos hab ht),
    hermiteH01_unit hab.ne, hermiteH11_unit hab.ne]
  set u := (t - a) / (b - a)
  have hu0 : 0 ≤ u := lagrangeWeightRight_nonneg hab ht
  have hu1 : u ≤ 1 := lagrangeWeightRight_le_one hab ht
  have hu_bound : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * u - 1)]
  calc
    (b - a) * u * (1 - u) ^ 2 + -(-(b - a) * (1 - u) * u ^ 2) =
        (u * (1 - u)) * (b - a) := by ring
    _ ≤ (1 / 4 : ℝ) * (b - a) := mul_le_mul_of_nonneg_right hu_bound (sub_pos.mpr hab).le
    _ = (b - a) / 4 := by ring

/-- Sharp quartic nodal-product bound `((t - a) * (t - b)) ^ 2 ≤ (b - a) ^ 4 / 16` on `[a, b]`. -/
theorem sq_sub_mul_sub_le {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    ((t - a) * (t - b)) ^ 2 ≤ (b - a) ^ 4 / 16 := by
  have h := abs_sub_mul_sub_le ht
  have hsq : |(t - a) * (t - b)| ^ 2 ≤ ((b - a) ^ 2 / 4) ^ 2 := by gcongr
  rw [sq_abs] at hsq
  linarith [show ((b - a) ^ 2 / 4) ^ 2 = (b - a) ^ 4 / 16 by ring]

private noncomputable def hermiteCubicDeriv1 (a b : ℝ) (ya yb dya dyb : E) (t : ℝ) : E :=
  (6 * (t - a) * (t - b) / (b - a) ^ 3) • ya +
    (-6 * (t - a) * (t - b) / (b - a) ^ 3) • yb +
    ((t - b) * (3 * t - 2 * a - b) / (b - a) ^ 2) • dya +
    ((t - a) * (3 * t - a - 2 * b) / (b - a) ^ 2) • dyb

private noncomputable def hermiteCubicDeriv2 (a b : ℝ) (ya yb dya dyb : E) (t : ℝ) : E :=
  (6 * (2 * t - a - b) / (b - a) ^ 3) • ya +
    (-6 * (2 * t - a - b) / (b - a) ^ 3) • yb +
    (2 * (3 * t - a - 2 * b) / (b - a) ^ 2) • dya +
    (2 * (3 * t - 2 * a - b) / (b - a) ^ 2) • dyb

private noncomputable def hermiteCubicDeriv3 (a b : ℝ) (ya yb dya dyb : E) : E :=
  (12 / (b - a) ^ 3) • ya +
    (-12 / (b - a) ^ 3) • yb +
    (6 / (b - a) ^ 2) • dya +
    (6 / (b - a) ^ 2) • dyb

private theorem hasDerivAt_const_mul_div {f : ℝ → ℝ} {f' c d t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ c * f s / d) (c * f' / d) t := by
  have h := (hf.const_mul c).mul_const d⁻¹
  have heq : (fun s ↦ c * f s * d⁻¹) = (fun s ↦ c * f s / d) := by
    ext s; simp only [div_eq_mul_inv]
  rw [heq] at h
  exact h.congr_deriv (by simp only [div_eq_mul_inv])

private theorem hasDerivAt_linear_sub2 {c a b t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ c * s - a - b) c t :=
  ((((hasDerivAt_id t).const_mul c).sub_const a).sub_const b).congr_deriv (by ring)

private theorem hasDerivAt_sub_div_sq {c d t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ ((s - c) / d) ^ 2) (2 * ((t - c) / d) * (1 / d)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - c) / d) (1 / d) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const c).mul_const d⁻¹
  exact (hlin.pow 2).congr_deriv (by simp)

private theorem hasDerivAt_linear_add_div {c d t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ 1 + 2 * (s - c) / d) (2 / d) t :=
  ((hasDerivAt_const_mul_div ((hasDerivAt_id t).sub_const c)
    (c := 2) (d := d)).const_add 1).congr_deriv (by ring)

private theorem hasDerivAt_hermiteH00 {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    HasDerivAt (hermiteH00 a b) (6 * (t - a) * (t - b) / (b - a) ^ 3) t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  refine (hasDerivAt_linear_add_div.mul (hasDerivAt_sub_div_sq (c := b) (d := a - b))).congr_deriv
    ?_
  field_simp; ring

private theorem hasDerivAt_hermiteH10 {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    HasDerivAt (hermiteH10 a b) (-6 * (t - a) * (t - b) / (b - a) ^ 3) t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  refine (hasDerivAt_linear_add_div.mul (hasDerivAt_sub_div_sq (c := a) (d := b - a))).congr_deriv
    ?_
  field_simp; ring

private theorem hasDerivAt_hermiteH01 {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    HasDerivAt (hermiteH01 a b) ((t - b) * (3 * t - 2 * a - b) / (b - a) ^ 2) t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
  refine (h1.mul (hasDerivAt_sub_div_sq (c := b) (d := a - b))).congr_deriv ?_
  field_simp; ring

private theorem hasDerivAt_hermiteH11 {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    HasDerivAt (hermiteH11 a b) ((t - a) * (3 * t - a - 2 * b) / (b - a) ^ 2) t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : HasDerivAt (fun s : ℝ ↦ s - b) 1 t := by simpa using (hasDerivAt_id t).sub_const b
  refine (h1.mul (hasDerivAt_sub_div_sq (c := a) (d := b - a))).congr_deriv ?_
  field_simp; ring

private theorem hasDerivAt_hermiteCubicInterp_aux {a b : ℝ} (hab : a ≠ b)
    (ya yb dya dyb : E) (t : ℝ) :
    HasDerivAt (hermiteCubicInterp a b ya yb dya dyb)
      (hermiteCubicDeriv1 a b ya yb dya dyb t) t := by
  rw [hermiteCubicInterp_def]
  exact (((hasDerivAt_hermiteH00 hab t).smul_const ya).add
    ((hasDerivAt_hermiteH10 hab t).smul_const yb)).add
    ((hasDerivAt_hermiteH01 hab t).smul_const dya) |>.add
    ((hasDerivAt_hermiteH11 hab t).smul_const dyb)

private theorem hasDerivAt_const_mul_quad_div {a b k d t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ k * (s - a) * (s - b) / d) (k * (2 * t - a - b) / d) t := by
  have h := hasDerivAt_const_mul_div (hasDerivAt_quad_sub a b t) (c := k) (d := d)
  have heq : (fun s : ℝ ↦ k * ((s - a) * (s - b)) / d) =
      (fun s : ℝ ↦ k * (s - a) * (s - b) / d) := by ext s; ring
  rw [heq] at h
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_mul_lin_div {c d e h2 t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (s - c) * (3 * s - d - e) / h2)
      ((1 * (3 * t - d - e) + (t - c) * 3) / h2) t := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s - c) * (3 * s - d - e))
      (1 * (3 * t - d - e) + (t - c) * 3) t :=
    ((hasDerivAt_id t).sub_const c).mul (hasDerivAt_linear_sub2 (c := 3) (a := d) (b := e))
  have h := hasDerivAt_const_mul_div hp (c := 1) (d := h2)
  have heq : (fun s : ℝ ↦ 1 * ((s - c) * (3 * s - d - e)) / h2) =
      (fun s : ℝ ↦ (s - c) * (3 * s - d - e) / h2) := by ext s; ring
  rw [heq] at h
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_const_mul_linear_div {c k a b d t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ k * (c * s - a - b) / d) (k * c / d) t :=
  hasDerivAt_const_mul_div (hasDerivAt_linear_sub2 (c := c) (a := a) (b := b)) (c := k) (d := d)

private theorem hasDerivAt_hermiteCubicDeriv1 (a b : ℝ) (ya yb dya dyb : E) (t : ℝ) :
    HasDerivAt (hermiteCubicDeriv1 a b ya yb dya dyb)
      (hermiteCubicDeriv2 a b ya yb dya dyb t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 6 * (s - a) * (s - b) / (b - a) ^ 3)
      (6 * (2 * t - a - b) / (b - a) ^ 3) t := hasDerivAt_const_mul_quad_div
  have h2 : HasDerivAt (fun s : ℝ ↦ -6 * (s - a) * (s - b) / (b - a) ^ 3)
      (-6 * (2 * t - a - b) / (b - a) ^ 3) t := hasDerivAt_const_mul_quad_div
  have h3 : HasDerivAt (fun s : ℝ ↦ (s - b) * (3 * s - 2 * a - b) / (b - a) ^ 2)
      (2 * (3 * t - a - 2 * b) / (b - a) ^ 2) t :=
    (hasDerivAt_mul_lin_div (c := b) (d := 2 * a) (e := b) (h2 := (b - a) ^ 2)
      (t := t)).congr_deriv (by ring)
  have h4 : HasDerivAt (fun s : ℝ ↦ (s - a) * (3 * s - a - 2 * b) / (b - a) ^ 2)
      (2 * (3 * t - 2 * a - b) / (b - a) ^ 2) t :=
    (hasDerivAt_mul_lin_div (c := a) (d := a) (e := 2 * b) (h2 := (b - a) ^ 2)
      (t := t)).congr_deriv (by ring)
  exact (((h1.smul_const ya).add (h2.smul_const yb)).add (h3.smul_const dya)).add
    (h4.smul_const dyb)

private theorem hasDerivAt_hermiteCubicDeriv2 (a b : ℝ) (ya yb dya dyb : E) (t : ℝ) :
    HasDerivAt (hermiteCubicDeriv2 a b ya yb dya dyb)
      (hermiteCubicDeriv3 a b ya yb dya dyb) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 6 * (2 * s - a - b) / (b - a) ^ 3) (12 / (b - a) ^ 3) t :=
    hasDerivAt_const_mul_linear_div.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ -6 * (2 * s - a - b) / (b - a) ^ 3) (-12 / (b - a) ^ 3) t :=
    hasDerivAt_const_mul_linear_div.congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ ↦ 2 * (3 * s - a - 2 * b) / (b - a) ^ 2) (6 / (b - a) ^ 2) t :=
    hasDerivAt_const_mul_linear_div.congr_deriv (by ring)
  have h4 : HasDerivAt (fun s : ℝ ↦ 2 * (3 * s - 2 * a - b) / (b - a) ^ 2) (6 / (b - a) ^ 2) t :=
    hasDerivAt_const_mul_linear_div.congr_deriv (by ring)
  exact (((h1.smul_const ya).add (h2.smul_const yb)).add (h3.smul_const dya)).add
    (h4.smul_const dyb)

/-- Cubic Hermite interpolation has derivative `dya` at the left endpoint `a`. -/
theorem hasDerivAt_hermiteCubicInterp_left {a b : ℝ} (hab : a ≠ b) (ya yb dya dyb : E) :
    HasDerivAt (hermiteCubicInterp a b ya yb dya dyb) dya a := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine (hasDerivAt_hermiteCubicInterp_aux hab ya yb dya dyb a).congr_deriv ?_
  have hcoeff : (a - b) * (3 * a - 2 * a - b) / (b - a) ^ 2 = 1 := by field_simp; ring
  simp [hermiteCubicDeriv1, hcoeff]

/-- Cubic Hermite interpolation has derivative `dyb` at the right endpoint `b`. -/
theorem hasDerivAt_hermiteCubicInterp_right {a b : ℝ} (hab : a ≠ b) (ya yb dya dyb : E) :
    HasDerivAt (hermiteCubicInterp a b ya yb dya dyb) dyb b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine (hasDerivAt_hermiteCubicInterp_aux hab ya yb dya dyb b).congr_deriv ?_
  have hcoeff : (b - a) * (3 * b - a - 2 * b) / (b - a) ^ 2 = 1 := by field_simp; ring
  simp [hermiteCubicDeriv1, hcoeff]

/-- The fourth derivative of `hermiteCubicInterp` vanishes identically. -/
theorem hasDerivAt_hermiteCubicInterp_fourth {a b : ℝ} (hab : a ≠ b) (ya yb dya dyb : E) :
    ∃ p₁ p₂ p₃ : ℝ → E,
      (∀ t, HasDerivAt (hermiteCubicInterp a b ya yb dya dyb) (p₁ t) t) ∧
      (∀ t, HasDerivAt p₁ (p₂ t) t) ∧
      (∀ t, HasDerivAt p₂ (p₃ t) t) ∧
      (∀ t, HasDerivAt p₃ (0 : E) t) :=
  ⟨hermiteCubicDeriv1 a b ya yb dya dyb, hermiteCubicDeriv2 a b ya yb dya dyb,
    fun _ ↦ hermiteCubicDeriv3 a b ya yb dya dyb,
    hasDerivAt_hermiteCubicInterp_aux hab ya yb dya dyb,
    hasDerivAt_hermiteCubicDeriv1 a b ya yb dya dyb,
    hasDerivAt_hermiteCubicDeriv2 a b ya yb dya dyb,
    fun t ↦ hasDerivAt_const t (hermiteCubicDeriv3 a b ya yb dya dyb)⟩

/-- Fourth-derivative remainder bound for cubic Hermite interpolation in a real normed space. -/
theorem norm_sub_hermiteCubicInterp_le {a b Φ : ℝ} (hab : a < b) (hΦ : 0 ≤ Φ)
    {y y₁ y₂ y₃ y₄ : ℝ → E}
    (hy : ∀ t ∈ Set.Icc a b, HasDerivAt y (y₁ t) t)
    (hy₁ : ∀ t ∈ Set.Icc a b, HasDerivAt y₁ (y₂ t) t)
    (hy₂ : ∀ t ∈ Set.Icc a b, HasDerivAt y₂ (y₃ t) t)
    (hy₃ : ∀ t ∈ Set.Icc a b, HasDerivAt y₃ (y₄ t) t)
    (hy₄ : ∀ t ∈ Set.Icc a b, ‖y₄ t‖ ≤ Φ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖y t - hermiteCubicInterp a b (y a) (y b) (y₁ a) (y₁ b) t‖ ≤ Φ * ((b - a) ^ 4 / 384) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hne : a ≠ b := hab.ne
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rw [hermiteCubicInterp_left hne, sub_self, norm_zero]; exact mul_nonneg hΦ (by positivity)
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · rw [hermiteCubicInterp_right hne, sub_self, norm_zero]; exact mul_nonneg hΦ (by positivity)
  set p := hermiteCubicInterp a b (y a) (y b) (y₁ a) (y₁ b)
  set err := y t - p t
  obtain ⟨g, hg_norm, hg_err⟩ := exists_dual_vector'' ℝ err
  set ω : ℝ → ℝ := fun s ↦ ((s - a) * (s - b)) ^ 2
  set ω' : ℝ → ℝ := fun s ↦ 2 * (s - a) * (s - b) * (2 * s - a - b)
  set ω'' : ℝ → ℝ := fun s ↦ 2 * (6 * s ^ 2 - 6 * (a + b) * s + (a ^ 2 + 4 * a * b + b ^ 2))
  set ω''' : ℝ → ℝ := fun s ↦ 12 * (2 * s - a - b)
  have hωt : ω t ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr hat.ne') (sub_ne_zero.mpr htb.ne))
  set c : ℝ := g err / ω t
  set p₁ := hermiteCubicDeriv1 a b (y a) (y b) (y₁ a) (y₁ b)
  set p₂ := hermiteCubicDeriv2 a b (y a) (y b) (y₁ a) (y₁ b)
  set p₃ := hermiteCubicDeriv3 a b (y a) (y b) (y₁ a) (y₁ b)
  set ψ : ℝ → ℝ := fun s ↦ g (y s - p s) - c * ω s
  set ψ' : ℝ → ℝ := fun s ↦ g (y₁ s - p₁ s) - c * ω' s
  set ψ'' : ℝ → ℝ := fun s ↦ g (y₂ s - p₂ s) - c * ω'' s
  set ψ''' : ℝ → ℝ := fun s ↦ g (y₃ s - p₃) - c * ω''' s
  set ψ'''' : ℝ → ℝ := fun s ↦ g (y₄ s) - c * 24
  have hω_deriv : ∀ s : ℝ, HasDerivAt ω (ω' s) s := fun s ↦
    ((hasDerivAt_quad_sub a b s).pow 2).congr_deriv (by simp only [ω']; ring)
  have hω'_deriv : ∀ s : ℝ, HasDerivAt ω' (ω'' s) s := by
    intro s
    have h := ((hasDerivAt_quad_sub a b s).const_mul (2 : ℝ)).mul
      (hasDerivAt_linear_sub2 (c := 2) (a := a) (b := b))
    have heq : ((fun x : ℝ ↦ 2 * ((x - a) * (x - b))) * fun x : ℝ ↦ 2 * x - a - b) = ω' := by
      ext x; dsimp [ω']; ring
    rw [heq] at h; exact h.congr_deriv (by simp only [ω'']; ring)
  have hω''_deriv : ∀ s : ℝ, HasDerivAt ω'' (ω''' s) s := by
    intro s
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s :=
      ((hasDerivAt_id s).pow 2).congr_deriv (by simp)
    have h : HasDerivAt ω'' (2 * (6 * (2 * s) - 6 * (a + b) * 1)) s :=
      (((hsq.const_mul (6 : ℝ)).sub ((hasDerivAt_id s).const_mul (6 * (a + b)))).add_const
        (a ^ 2 + 4 * a * b + b ^ 2)).const_mul (2 : ℝ)
    exact h.congr_deriv (by simp only [ω''']; ring)
  have hω'''_deriv : ∀ s : ℝ, HasDerivAt ω''' 24 s :=
    fun s ↦ (hasDerivAt_linear_sub2.const_mul (12 : ℝ)).congr_deriv (by norm_num)
  have hψ_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt ψ (ψ' s) s := fun s hs ↦
    hasDerivAt_dual_sub g (hy s hs)
      (hasDerivAt_hermiteCubicInterp_aux hne (y a) (y b) (y₁ a) (y₁ b) s) (hω_deriv s)
  have hψ'_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' s) s := fun s hs ↦
    hasDerivAt_dual_sub g (hy₁ s hs)
      (hasDerivAt_hermiteCubicDeriv1 a b (y a) (y b) (y₁ a) (y₁ b) s) (hω'_deriv s)
  have hψ''_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt ψ'' (ψ''' s) s := fun s hs ↦
    hasDerivAt_dual_sub g (hy₂ s hs)
      (hasDerivAt_hermiteCubicDeriv2 a b (y a) (y b) (y₁ a) (y₁ b) s) (hω''_deriv s)
  have hψ'''_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt ψ''' (ψ'''' s) s := fun s hs ↦
    hasDerivAt_dual_sub_const g (hy₃ s hs) (hω'''_deriv s)
  have hpa : p a = y a := hermiteCubicInterp_left hne (y a) (y b) (y₁ a) (y₁ b)
  have hpb : p b = y b := hermiteCubicInterp_right hne (y a) (y b) (y₁ a) (y₁ b)
  have hψa : ψ a = 0 := by simp [ψ, hpa, ω]
  have hψb : ψ b = 0 := by simp [ψ, hpb, ω]
  have hψt : ψ t = 0 := by simp only [ψ, err, c]; rw [div_mul_cancel₀ _ hωt, sub_self]
  have hψ'a : ψ' a = 0 := by
    have hp₁a : p₁ a = y₁ a :=
      (hasDerivAt_hermiteCubicInterp_aux hne (y a) (y b) (y₁ a) (y₁ b) a).unique
        (hasDerivAt_hermiteCubicInterp_left hne (y a) (y b) (y₁ a) (y₁ b))
    simp [ψ', hp₁a, ω']
  have hψ'b : ψ' b = 0 := by
    have hp₁b : p₁ b = y₁ b :=
      (hasDerivAt_hermiteCubicInterp_aux hne (y a) (y b) (y₁ a) (y₁ b) b).unique
        (hasDerivAt_hermiteCubicInterp_right hne (y a) (y b) (y₁ a) (y₁ b))
    simp [ψ', hp₁b, ω']
  obtain ⟨c₁, hc₁, hψ'c₁⟩ := rolle_sub hat le_rfl htb.le hψ_deriv (hψa.trans hψt.symm)
  obtain ⟨c₂, hc₂, hψ'c₂⟩ := rolle_sub htb hat.le le_rfl hψ_deriv (hψt.trans hψb.symm)
  obtain ⟨d₁, hd₁, hψ''d₁⟩ :=
    rolle_sub hc₁.1 le_rfl (hc₁.2.trans htb).le hψ'_deriv (hψ'a.trans hψ'c₁.symm)
  obtain ⟨d₂, hd₂, hψ''d₂⟩ :=
    rolle_sub (hc₁.2.trans hc₂.1) hc₁.1.le hc₂.2.le hψ'_deriv (hψ'c₁.trans hψ'c₂.symm)
  obtain ⟨d₃, hd₃, hψ''d₃⟩ :=
    rolle_sub hc₂.2 (hat.trans hc₂.1).le le_rfl hψ'_deriv (hψ'c₂.trans hψ'b.symm)
  obtain ⟨e₁, he₁, hψ'''e₁⟩ := rolle_sub (hd₁.2.trans hd₂.1) hd₁.1.le
    (hd₂.2.trans hc₂.2).le hψ''_deriv (hψ''d₁.trans hψ''d₂.symm)
  obtain ⟨e₂, he₂, hψ'''e₂⟩ := rolle_sub (hd₂.2.trans hd₃.1) (hc₁.1.trans hd₂.1).le
    hd₃.2.le hψ''_deriv (hψ''d₂.trans hψ''d₃.symm)
  obtain ⟨θ, hθ, hψ''''θ⟩ := rolle_sub (he₁.2.trans he₂.1) (hd₁.1.trans he₁.1).le
    (he₂.2.trans hd₃.2).le hψ'''_deriv (hψ'''e₁.trans hψ'''e₂.symm)
  have hθ_mem : θ ∈ Set.Icc a b :=
    ⟨(hd₁.1.trans he₁.1).le.trans hθ.1.le, hθ.2.le.trans (he₂.2.trans hd₃.2).le⟩
  have hω_le : |ω t| / (24 : ℕ) ≤ (b - a) ^ 4 / 384 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : ω t / 24 ≤ ((b - a) ^ 4 / 16) / 24 :=
      div_le_div_of_nonneg_right (sq_sub_mul_sub_le ht) (by norm_num)
    norm_num at h1 ⊢; linarith
  exact norm_le_of_dual_eq_mul_div (k := 24) g hg_norm hg_err hΦ (hy₄ θ hθ_mem) hωt
    (by norm_num) hω_le hψ''''θ

end

end Papers.arxiv_1501_02004
