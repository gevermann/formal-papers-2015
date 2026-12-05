module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.LocalQhCharacterization
public import Papers.arxiv_1501_07375.SubinvarianceFQC

/-!
# Subinvariance of Uniform Domains Under Quasihyperbolic Mappings

Formalization of Theorem `\label{cor-1}` (`main.tex:449-454`, `1501`) and Väisälä's Banach-space
subinvariance theorem (`\label{ThmB}`, `main.tex:390-394`, `[Vai4]` Theorem 2.44) from Y. Li,
M. Huang, X. Wang, and Q. Zhou, *On the subinvariance of uniform domains in metric spaces*
(`arXiv:1501.07375`), proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Constants**: `cor_1_const`, `thmB_const`.
- **Theorem `\label{cor-1}`**: `cor_1` (`IsFrontierUniformDomain`) and `cor_1_isUniformDomain`
  (`Metric.IsUniformDomain`).
- **Theorem `\label{ThmB}`**: `thmB` (Banach spaces of dimension at least `2`).

## Source correspondence

Read against `main.tex`:

- Theorem `\label{cor-1}` (`main.tex:449-454`, `1501`): `cor_1_const`, `cor_1`,
  `cor_1_isUniformDomain` (generalized by omitting the redundant completeness, non-point-cut, and
  locally John hypotheses).
- Theorem `\label{ThmB}` (`main.tex:390-394`, `456-457`): `thmB_const`, `thmB` (generalized to
  arbitrary real normed spaces without completeness or dimension `≥ 2` assumptions).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Theorem `\label{cor-1}` (Quasihyperbolic Subinvariance of Uniform Domains) -/

section QuasihyperbolicSubinvariance

/-- Explicit uniformity constant for Theorem `\label{cor-1}` (`main.tex:449-454`). -/
@[expose] noncomputable def cor_1_const (c b₁ b₂ M : ℝ) : ℝ :=
  thm1_2_const c b₁ b₂ (fun t ↦ 216 * (c * c * M) ^ 2 * t)

lemma cor_1_const_def (c b₁ b₂ M : ℝ) :
    cor_1_const c b₁ b₂ M = thm1_2_const c b₁ b₂ (fun t ↦ 216 * (c * c * M) ^ 2 * t) := rfl

/-- Theorem `\label{cor-1}` (`main.tex:449-454`, `1501`, frontier-uniform version): if `X` and `Y`
are `c`-quasiconvex metric spaces, `G ⊊ X` is a proper domain, `G' ⊊ Y` is a proper frontier
`b₁`-uniform domain, `f : G ≃ₜ G'` is `M`-quasihyperbolic, and `D ⊆ G` is a frontier
`b₂`-uniform subdomain, then `D' = f(D)` is frontier `cor_1_const c b₁ b₂ M`-uniform. -/
theorem cor_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] {c b₁ b₂ M : ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsQuasihyperbolicMap M f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂) :
    IsFrontierUniformDomain (homeoImage f D) (cor_1_const c b₁ b₂ M) :=
  thm1_2 hqX hqY hG hG' hunifG' (lem5_4 hqX hqY hG hG' f hf) hDG hD_dom hD_unif

/-- Theorem `\label{cor-1}` (`main.tex:449-454`) in terms of canonical `Metric.IsUniformDomain`,
allowing distinct ambient quasiconvexity constants `cX, cY`. -/
theorem cor_1_isUniformDomain {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {cX cY b₁ b₂ M : ℝ} (hqX : IsQuasiconvexSpace X cX) (hqY : IsQuasiconvexSpace Y cY)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : Metric.IsUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsQuasihyperbolicMap M f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : Metric.IsUniformDomain D b₂) :
    Metric.IsUniformDomain (homeoImage f D)
      (cY * cor_1_const (max cX cY) b₁ b₂ M) := by
  have hqX' : IsQuasiconvexSpace X (max cX cY) :=
    isQuasiconvexSpace_iff.mpr ((isQuasiconvexSpace_iff.mp hqX).mono (le_max_left cX cY))
  have hqY' : IsQuasiconvexSpace Y (max cX cY) :=
    isQuasiconvexSpace_iff.mpr ((isQuasiconvexSpace_iff.mp hqY).mono (le_max_right cX cY))
  exact thm1_2_isUniformDomain hqX hqY hG hG' hunifG'
    (lem5_4 hqX' hqY' hG hG' f hf) hDG hD_dom hD_unif

end QuasihyperbolicSubinvariance

/-! ### 2. Theorem `\label{ThmB}` (Väisälä's Subinvariance Theorem in Normed Spaces) -/

section BanachSubinvariance

/-- Explicit uniformity constant `c'(c, M)` for Theorem `\label{ThmB}` (`main.tex:390-394`). -/
@[expose] noncomputable def thmB_const (c M : ℝ) : ℝ := cor_1_const 1 c c M

lemma thmB_const_def (c M : ℝ) : thmB_const c M = cor_1_const 1 c c M := rfl

/-- Theorem `\label{ThmB}` (`main.tex:390-394`, `[Vai4]` Theorem 2.44): if `E` and `E'` are real
normed spaces, `G ⊊ E` and `G' ⊊ E'` are proper domains with `G'` and `D ⊆ G` both `c`-uniform,
and `f : G ≃ₜ G'` is `M`-quasihyperbolic, then `f(D)` is `thmB_const c M`-uniform. -/
theorem thmB {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {c M : ℝ} {G : Set E} {G' : Set E'}
    (hG : IsProperDomain G) (hG' : IsProperDomain G') (hunifG' : Metric.IsUniformDomain G' c)
    {f : G ≃ₜ G'} (hf : IsQuasihyperbolicMap M f) {D : Set E} (hDG : D ⊆ G)
    (hD_dom : IsDomain D) (hD_unif : Metric.IsUniformDomain D c) :
    Metric.IsUniformDomain (homeoImage f D) (thmB_const c M) := by
  have hres := cor_1_isUniformDomain
    (isQuasiconvexSpace_normedSpace (E := E)) (isQuasiconvexSpace_normedSpace (E := E'))
    hG hG' hunifG' hf hDG hD_dom hD_unif
  simpa only [one_mul, max_self, ← thmB_const_def] using hres

end BanachSubinvariance

end Papers.arxiv_1501_07375
