module

public import Papers.arxiv_1504_04589.Cogeneration.Profiles

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Coarse and Coarse Cogeneration MILP Models (`arXiv:1504.04589v1`, §§3.2–3.3, Appendices C–D)

Formalization of the daily-profile variable coarsening (semi-coarse MILP) and daily-sum constraint
aggregation (coarse MILP) for the building cogeneration problem from F. Lin, S. Leyffer, and
T. Munson (`arXiv:1504.04589v1`, Sections 3.2–3.3 and Appendices C–D), built on the daily profile
pools, coupling matrices, and lifting operators in `Cogeneration.Profiles`.

We formalize both the repaired and verbatim feasibility predicates for the semi-coarse and coarse
cogeneration MILPs (`IsSemiCoarseCogenFeasible`, `IsLiteralSemiCoarseCogenFeasible`,
`IsCoarseCogenFeasible`, `IsLiteralCoarseCogenFeasible`), the verbatim displayed coarsened
objective (`literalCogenCoarseObj`), full-model lifting soundness (`isFeasible_liftFullPoint`),
coarse-relaxation soundness via the exact telescoping thermal storage identity
(`isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible` and
`isLiteralCoarseCogenFeasible_of_isLiteralSemiCoarseCogenFeasible`), compiling counterexamples on
non-degenerate instances to the three Appendix C/D formulation discrepancies, and an intended-domain
non-vacuity witness with all technologies and unit switching strictly active.

## Main declarations

In `namespace Papers.arxiv_1504_04589.Cogeneration`:

- **Semi-coarse & coarse feasibility predicates**: `IsSemiCoarseCogenFeasible`,
  `IsLiteralSemiCoarseCogenFeasible`, `IsCoarseCogenFeasible`, `IsLiteralCoarseCogenFeasible`.
- **Verbatim coarsened objective**: `literalCogenCoarseObj`, `literalCogenCoarseObj_def`,
  `literalCogenCoarseObj_apply`.
- **Soundness, relaxation, discrepancy counterexamples & non-vacuity**:
  `IsSemiCoarseCogenFeasible.toLiteral`, `IsCoarseCogenFeasible.toLiteral`,
  `isFeasible_liftFullPoint`, `isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible`,
  `isLiteralCoarseCogenFeasible_of_isLiteralSemiCoarseCogenFeasible`,
  `exists_counterexample_literal_semiCoarse_cap_stor`,
  `exists_counterexample_literal_semiCoarse_lastDay_storage`,
  `exists_counterexample_literal_cogenCoarseObj`,
  `exists_nondegenerate_semiCoarse_witness`.

## Source correspondence

- `cogen.tex`:
  - Section 3.2 (`\label{sec.semicoarse}`, lines 17–56): `IsSemiCoarseCogenFeasible`,
    `isFeasible_liftFullPoint`.
  - Section 3.3 (`\label{sec.coarse}`, lines 57–60): `IsCoarseCogenFeasible`,
    `isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible`.
- `SemiCoarseModel.tex`:
  - Appendix C, `(C.23)` (`\label{eqn.semicoarse}`, `\label{eqn.semi-powerdemand}` through
    `\label{eqn.setppcw}`, lines 1–55): `literalCogenCoarseObj`, `IsSemiCoarseCogenFeasible`,
    `IsLiteralSemiCoarseCogenFeasible`, `IsSemiCoarseCogenFeasible.toLiteral`,
    `isFeasible_liftFullPoint`, `exists_counterexample_literal_cogenCoarseObj`.
- `CoarseModel.tex`:
  - Appendix D, `(D.24)` (`\label{eqn.coarse}`, `\label{eqn.coarse-powerdemand}` through
    `\label{eqn.coarse-setppcw}`, lines 1–54): `literalCogenCoarseObj`, `IsCoarseCogenFeasible`,
    `IsLiteralCoarseCogenFeasible`, `IsCoarseCogenFeasible.toLiteral`,
    `isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible`,
    `isLiteralCoarseCogenFeasible_of_isLiteralSemiCoarseCogenFeasible`,
    `exists_counterexample_literal_cogenCoarseObj`.

## Formalization Notes

Three minor formulation discrepancies in the displayed Appendix C and Appendix D cogeneration
models (`arXiv:1504.04589v1`) are documented with non-degenerate counterexamples and repaired
formulations:

1. **Water tank storage capacity in `(C.23n)` (`\label{eqn.semi-cap-stor}`) and `(D.24n)`
   (`\label{eqn.coarse-cap-stor}`)**: Appendix C line 42 writes
   $\sum_{k \in \mathcal{P}_s} \bar{s}_{dk} \bar{S}_k^{\mathrm{out}} \le S_{\mathrm{stor}}^c
   y_{\mathrm{stor}} \mathbf{1}$ (and Appendix D line 41 writes the summed form with
   $\hat{\bar{S}}_k^{\mathrm{out}}$), bounding heat discharge $\bar{S}_k^{\mathrm{out}}$ rather than
   storage level $\bar{S}_k$. When $y_{\mathrm{stor}} = 0$ and a valid profile has
   $\bar{S}_k > 0$ with $\bar{S}_k^{\mathrm{out}} = 0$, setting $\bar{s}_{dk} = 1$ satisfies
   verbatim `(C.23)` while violating $s_t \le S_{\mathrm{stor}}^c y_{\mathrm{stor}}$ in `(A.22n)`
   (`exists_counterexample_literal_semiCoarse_cap_stor`). Replacing $\bar{S}_k^{\mathrm{out}}$ by
   $\bar{S}_k$ in `IsSemiCoarseCogenFeasible` (and $\hat{\bar{S}}_k$ in `IsCoarseCogenFeasible`)
   restores `(A.22n)`.
2. **Final-day intra-day thermal storage balance in `(C.23l)` (`\label{eqn.semi-storage}`)**:
   Appendix C lines 36–39 restrict `(C.23l)` to days $d < |\mathcal{D}|$ because row $\delta$
   couples to $\bar{s}_{(d+1)k}$. For $\delta \ge 2$, the $\delta - 1$ intra-day transitions on the
   final day $d = |\mathcal{D}|$ remain unconstrained in verbatim `(C.23)` and can violate `(A.22l)`
   (`exists_counterexample_literal_semiCoarse_lastDay_storage`). Including those intra-day rows on
   all days $d \in \mathcal{D}$ in `IsSemiCoarseCogenFeasible` restores `(A.22l)` for every
   $t < |\mathcal{D}| \delta$.
3. **Hourly fuel and electricity price weights and repeated day index in the objectives of `(C.23)`
   and `(D.24)`**: `SemiCoarseModel.tex:5-11` and `CoarseModel.tex:5-11` omit the hourly gas and
   electricity price weights $G_t, P_t$ from the objective of `(A.22)` (`FullModel.tex:44-48`) and
   repeat the day index inside the inner sums for switching, boiler heat, and utility electricity
   within $\sum_d \bar{Y}_d^T [\cdots]$ (`literalCogenCoarseObj`). On non-degenerate instances with
   non-unit prices ($P_t = 3$, $G_t = 2$) and multiple days ($D = 2$), `literalCogenCoarseObj`
   disagrees with `cogenCoarseObj` and can strictly exceed the lifted full-model objective
   `FullParams.obj` (`exists_counterexample_literal_cogenCoarseObj`).
-/

@[expose] public section

namespace Papers.arxiv_1504_04589

open scoped Matrix

namespace Cogeneration

section CoarsenedModels

/-! ### Semi-coarse and coarse cogeneration feasibility predicates -/

section FeasibilityPredicates
variable {D δ M Ko Kp Ku Kq Kb Ks : ℕ}

/-- Repaired semi-coarse cogeneration MILP feasibility over `D` days of `δ` hours and `M` months,
imposing water-tank storage capacity bounds on `Φ.Sbar` and enforcing intra-day thermal storage
balance rows `h.val + 1 < δ` on all days `d : Fin D` in addition to the inter-day matrix coupling
on `d.val + 1 < D`. -/
def IsSemiCoarseCogenFeasible (P : FullParams (D * δ) M) (monthDays : Fin M → Finset (Fin D))
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) : Prop :=
  (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
  (∀ d h, DbarP P d h ≤ ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
    ∑ k, pt.ubar d k * Φ.Ubar k h - ∑ k, pt.bbar d k * Φ.BbarIO k h) ∧
  ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
  (∀ j d h, ∑ i, ∑ k, pt.xbar j i d k * Φ.Xbar j k h ≤ (pt.y j.toTech : ℝ)) ∧
  (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d h,
    ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * Φ.Xbar j k h ≤ ∑ k, pt.xbar j i d k * Φ.Xbar j k h) ∧
  ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
    (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
    (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
  ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m, ∀ h,
    0 ≤ ∑ k, pt.ubar d k * Φ.Ubar k h ∧ ∑ k, pt.ubar d k * Φ.Ubar k h ≤ pt.uMax m) ∧
  (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
    ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
      ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
        Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
  (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
    ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
      Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
  (∀ d h, ∑ k, pt.bbar d k * Φ.Bbar k h ≤ P.battCap * (pt.y .batt : ℝ)) ∧
  (∀ d h, DbarQ P d h ≤ ∑ k, pt.sbar d k * Φ.SbarOut k h + ∑ k, pt.qbar d k * Φ.Qbar k h) ∧
  ((∀ (d : Fin D) (hd : d.val + 1 < D) (h : Fin δ),
      ∑ k, pt.sbar d k *
          ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ Φ.Sbar k) h +
        ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * (cornerLastFirst δ *ᵥ Φ.Sbar k) h +
        ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
        (P.thermalEff .chp / P.powerEff .chp) *
          ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h) ∧
    (∀ (d : Fin D) (h : Fin δ), h.val + 1 < δ →
      ∑ k, pt.sbar d k *
          ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ Φ.Sbar k) h +
        ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
        (P.thermalEff .chp / P.powerEff .chp) *
          ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h)) ∧
  (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
    ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
      Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
  (∀ d h, ∑ k, pt.sbar d k * Φ.Sbar k h ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
  (∀ d h, ∑ k, pt.qbar d k * Φ.Qbar k h ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
  ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
    (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
  ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
    (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1))

lemma isSemiCoarseCogenFeasible_def (P : FullParams (D * δ) M) (monthDays : Fin M → Finset (Fin D))
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) :
    IsSemiCoarseCogenFeasible P monthDays Φ pt =
      ((∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ d h, DbarP P d h ≤ ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
        ∑ k, pt.ubar d k * Φ.Ubar k h - ∑ k, pt.bbar d k * Φ.BbarIO k h) ∧
      ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
      (∀ j d h, ∑ i, ∑ k, pt.xbar j i d k * Φ.Xbar j k h ≤ (pt.y j.toTech : ℝ)) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d h,
        ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * Φ.Xbar j k h ≤ ∑ k, pt.xbar j i d k * Φ.Xbar j k h) ∧
      ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
        (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
        (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m, ∀ h,
        0 ≤ ∑ k, pt.ubar d k * Φ.Ubar k h ∧ ∑ k, pt.ubar d k * Φ.Ubar k h ≤ pt.uMax m) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
          ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
            Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
        ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d h, ∑ k, pt.bbar d k * Φ.Bbar k h ≤ P.battCap * (pt.y .batt : ℝ)) ∧
      (∀ d h, DbarQ P d h ≤ ∑ k, pt.sbar d k * Φ.SbarOut k h + ∑ k, pt.qbar d k * Φ.Qbar k h) ∧
      ((∀ (d : Fin D) (hd : d.val + 1 < D) (h : Fin δ),
          ∑ k, pt.sbar d k *
              ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
                Φ.Sbar k) h +
            ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * (cornerLastFirst δ *ᵥ Φ.Sbar k) h +
            ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
            (P.thermalEff .chp / P.powerEff .chp) *
              ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h) ∧
        (∀ (d : Fin D) (h : Fin δ), h.val + 1 < δ →
          ∑ k, pt.sbar d k *
              ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
                Φ.Sbar k) h +
            ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
            (P.thermalEff .chp / P.powerEff .chp) *
              ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
        ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d h, ∑ k, pt.sbar d k * Φ.Sbar k h ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
      (∀ d h, ∑ k, pt.qbar d k * Φ.Qbar k h ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
      ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
        (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
      ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
        (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1))) := rfl

@[simp, grind =] lemma isSemiCoarseCogenFeasible_iff {P : FullParams (D * δ) M}
    {monthDays : Fin M → Finset (Fin D)} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks} :
    IsSemiCoarseCogenFeasible P monthDays Φ pt ↔
      (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ d h, DbarP P d h ≤ ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
        ∑ k, pt.ubar d k * Φ.Ubar k h - ∑ k, pt.bbar d k * Φ.BbarIO k h) ∧
      ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
      (∀ j d h, ∑ i, ∑ k, pt.xbar j i d k * Φ.Xbar j k h ≤ (pt.y j.toTech : ℝ)) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d h,
        ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * Φ.Xbar j k h ≤ ∑ k, pt.xbar j i d k * Φ.Xbar j k h) ∧
      ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
        (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
        (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m, ∀ h,
        0 ≤ ∑ k, pt.ubar d k * Φ.Ubar k h ∧ ∑ k, pt.ubar d k * Φ.Ubar k h ≤ pt.uMax m) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
          ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
            Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
        ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d h, ∑ k, pt.bbar d k * Φ.Bbar k h ≤ P.battCap * (pt.y .batt : ℝ)) ∧
      (∀ d h, DbarQ P d h ≤ ∑ k, pt.sbar d k * Φ.SbarOut k h + ∑ k, pt.qbar d k * Φ.Qbar k h) ∧
      ((∀ (d : Fin D) (hd : d.val + 1 < D) (h : Fin δ),
          ∑ k, pt.sbar d k *
              ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
                Φ.Sbar k) h +
            ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * (cornerLastFirst δ *ᵥ Φ.Sbar k) h +
            ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
            (P.thermalEff .chp / P.powerEff .chp) *
              ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h) ∧
        (∀ (d : Fin D) (h : Fin δ), h.val + 1 < δ →
          ∑ k, pt.sbar d k *
              ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
                Φ.Sbar k) h +
            ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
            (P.thermalEff .chp / P.powerEff .chp) *
              ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
        ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d h, ∑ k, pt.sbar d k * Φ.Sbar k h ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
      (∀ d h, ∑ k, pt.qbar d k * Φ.Qbar k h ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
      ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
        (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
      ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
        (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1)) := Iff.rfl

/-- Verbatim semi-coarse cogeneration MILP feasibility predicate with thermal storage matrix
coupling imposed only on `d.val + 1 < D` and water-tank storage capacity bounds placed on
`Φ.SbarOut` rather than `Φ.Sbar`. -/
def IsLiteralSemiCoarseCogenFeasible (P : FullParams (D * δ) M) (monthDays : Fin M → Finset (Fin D))
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) : Prop :=
  (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
  (∀ d h, DbarP P d h ≤ ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
    ∑ k, pt.ubar d k * Φ.Ubar k h - ∑ k, pt.bbar d k * Φ.BbarIO k h) ∧
  ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
  (∀ j d h, ∑ i, ∑ k, pt.xbar j i d k * Φ.Xbar j k h ≤ (pt.y j.toTech : ℝ)) ∧
  (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d h,
    ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * Φ.Xbar j k h ≤ ∑ k, pt.xbar j i d k * Φ.Xbar j k h) ∧
  ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
    (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
    (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
  ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m, ∀ h,
    0 ≤ ∑ k, pt.ubar d k * Φ.Ubar k h ∧ ∑ k, pt.ubar d k * Φ.Ubar k h ≤ pt.uMax m) ∧
  (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
    ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
      ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
        Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
  (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
    ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
      Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
  (∀ d h, ∑ k, pt.bbar d k * Φ.Bbar k h ≤ P.battCap * (pt.y .batt : ℝ)) ∧
  (∀ d h, DbarQ P d h ≤ ∑ k, pt.sbar d k * Φ.SbarOut k h + ∑ k, pt.qbar d k * Φ.Qbar k h) ∧
  (∀ (d : Fin D) (hd : d.val + 1 < D) (h : Fin δ),
    ∑ k, pt.sbar d k *
        ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ Φ.Sbar k) h +
      ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * (cornerLastFirst δ *ᵥ Φ.Sbar k) h +
      ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
      (P.thermalEff .chp / P.powerEff .chp) *
        ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h) ∧
  (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
    ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
      Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
  (∀ d h, ∑ k, pt.sbar d k * Φ.SbarOut k h ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
  (∀ d h, ∑ k, pt.qbar d k * Φ.Qbar k h ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
  ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
    (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
  ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
    (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1))

lemma isLiteralSemiCoarseCogenFeasible_def (P : FullParams (D * δ) M)
    (monthDays : Fin M → Finset (Fin D)) (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) :
    IsLiteralSemiCoarseCogenFeasible P monthDays Φ pt =
      ((∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ d h, DbarP P d h ≤ ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
        ∑ k, pt.ubar d k * Φ.Ubar k h - ∑ k, pt.bbar d k * Φ.BbarIO k h) ∧
      ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
      (∀ j d h, ∑ i, ∑ k, pt.xbar j i d k * Φ.Xbar j k h ≤ (pt.y j.toTech : ℝ)) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d h,
        ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * Φ.Xbar j k h ≤ ∑ k, pt.xbar j i d k * Φ.Xbar j k h) ∧
      ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
        (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
        (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m, ∀ h,
        0 ≤ ∑ k, pt.ubar d k * Φ.Ubar k h ∧ ∑ k, pt.ubar d k * Φ.Ubar k h ≤ pt.uMax m) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
          ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
            Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
        ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d h, ∑ k, pt.bbar d k * Φ.Bbar k h ≤ P.battCap * (pt.y .batt : ℝ)) ∧
      (∀ d h, DbarQ P d h ≤ ∑ k, pt.sbar d k * Φ.SbarOut k h + ∑ k, pt.qbar d k * Φ.Qbar k h) ∧
      (∀ (d : Fin D) (hd : d.val + 1 < D) (h : Fin δ),
        ∑ k, pt.sbar d k *
            ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
              Φ.Sbar k) h +
          ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * (cornerLastFirst δ *ᵥ Φ.Sbar k) h +
          ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
          (P.thermalEff .chp / P.powerEff .chp) *
            ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
        ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d h, ∑ k, pt.sbar d k * Φ.SbarOut k h ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
      (∀ d h, ∑ k, pt.qbar d k * Φ.Qbar k h ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
      ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
        (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
      ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
        (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1))) := rfl

@[simp, grind =] lemma isLiteralSemiCoarseCogenFeasible_iff {P : FullParams (D * δ) M}
    {monthDays : Fin M → Finset (Fin D)} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks} :
    IsLiteralSemiCoarseCogenFeasible P monthDays Φ pt ↔
      (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ d h, DbarP P d h ≤ ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
        ∑ k, pt.ubar d k * Φ.Ubar k h - ∑ k, pt.bbar d k * Φ.BbarIO k h) ∧
      ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
      (∀ j d h, ∑ i, ∑ k, pt.xbar j i d k * Φ.Xbar j k h ≤ (pt.y j.toTech : ℝ)) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d h,
        ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * Φ.Xbar j k h ≤ ∑ k, pt.xbar j i d k * Φ.Xbar j k h) ∧
      ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
        (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
        (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m, ∀ h,
        0 ≤ ∑ k, pt.ubar d k * Φ.Ubar k h ∧ ∑ k, pt.ubar d k * Φ.Ubar k h ≤ pt.uMax m) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
          ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
            Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
        ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d h, ∑ k, pt.bbar d k * Φ.Bbar k h ≤ P.battCap * (pt.y .batt : ℝ)) ∧
      (∀ d h, DbarQ P d h ≤ ∑ k, pt.sbar d k * Φ.SbarOut k h + ∑ k, pt.qbar d k * Φ.Qbar k h) ∧
      (∀ (d : Fin D) (hd : d.val + 1 < D) (h : Fin δ),
        ∑ k, pt.sbar d k *
            ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
              Φ.Sbar k) h +
          ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * (cornerLastFirst δ *ᵥ Φ.Sbar k) h +
          ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
          (P.thermalEff .chp / P.powerEff .chp) *
            ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
        ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d h, ∑ k, pt.sbar d k * Φ.SbarOut k h ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
      (∀ d h, ∑ k, pt.qbar d k * Φ.Qbar k h ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
      ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
        (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
      ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
        (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1)) := Iff.rfl

/-- Repaired coarse cogeneration MILP feasibility predicate obtained by summing each daily block of
`δ` hourly constraints over `Fin δ` and bounding daily summed storage `hatProfile (Φ.Sbar k)` by
`(δ : ℝ) * (P.thermalCap .stor * pt.y .stor)`. -/
def IsCoarseCogenFeasible (P : FullParams (D * δ) M) (monthDays : Fin M → Finset (Fin D))
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) : Prop :=
  (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
  (∀ d, hatProfile (DbarP P d) ≤
    ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * hatProfile (Φ.Pbar j k l) +
      ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) - ∑ k, pt.bbar d k * hatProfile (Φ.BbarIO k)) ∧
  ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
  (∀ j d, ∑ i, ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k) ≤ (δ : ℝ) * (pt.y j.toTech : ℝ)) ∧
  (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d,
    ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * hatProfile (Φ.Xbar j k) ≤
      ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k)) ∧
  ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
    (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
    (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
  ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m,
    0 ≤ ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ∧
      ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ≤ (δ : ℝ) * pt.uMax m) ∧
  (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
    ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
      ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
        Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
  (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
    ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
      Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
  (∀ d, ∑ k, pt.bbar d k * hatProfile (Φ.Bbar k) ≤ (δ : ℝ) * (P.battCap * (pt.y .batt : ℝ))) ∧
  (∀ d, hatProfile (DbarQ P d) ≤
    ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) + ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k)) ∧
  (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
    ∑ k, pt.sbar d k * (P.heatLoss * hatProfile (Φ.Sbar k) - Φ.Sbar k ⟨0, hδ⟩) +
      ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * Φ.Sbar k ⟨0, hδ⟩ +
      ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) ≤
      (P.thermalEff .chp / P.powerEff .chp) *
        ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * hatProfile (Φ.Pbar .chp k l)) ∧
  (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
    ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
      Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
  (∀ d, ∑ k, pt.sbar d k * hatProfile (Φ.Sbar k) ≤
    (δ : ℝ) * (P.thermalCap .stor * (pt.y .stor : ℝ))) ∧
  (∀ d, ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k) ≤
    (δ : ℝ) * (P.thermalCap .boil * (pt.y .boil : ℝ))) ∧
  ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
    (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
  ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
    (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1))

lemma isCoarseCogenFeasible_def (P : FullParams (D * δ) M) (monthDays : Fin M → Finset (Fin D))
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) :
    IsCoarseCogenFeasible P monthDays Φ pt =
      ((∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ d, hatProfile (DbarP P d) ≤
        ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * hatProfile (Φ.Pbar j k l) +
          ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) - ∑ k, pt.bbar d k * hatProfile (Φ.BbarIO k)) ∧
      ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
      (∀ j d, ∑ i, ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k) ≤
        (δ : ℝ) * (pt.y j.toTech : ℝ)) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d,
        ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * hatProfile (Φ.Xbar j k) ≤
          ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k)) ∧
      ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
        (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
        (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m,
        0 ≤ ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ∧
          ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ≤ (δ : ℝ) * pt.uMax m) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
          ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
            Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
        ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d, ∑ k, pt.bbar d k * hatProfile (Φ.Bbar k) ≤
        (δ : ℝ) * (P.battCap * (pt.y .batt : ℝ))) ∧
      (∀ d, hatProfile (DbarQ P d) ≤
        ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) + ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k)) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.sbar d k * (P.heatLoss * hatProfile (Φ.Sbar k) - Φ.Sbar k ⟨0, hδ⟩) +
          ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * Φ.Sbar k ⟨0, hδ⟩ +
          ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) ≤
          (P.thermalEff .chp / P.powerEff .chp) *
            ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * hatProfile (Φ.Pbar .chp k l)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
        ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d, ∑ k, pt.sbar d k * hatProfile (Φ.Sbar k) ≤
        (δ : ℝ) * (P.thermalCap .stor * (pt.y .stor : ℝ))) ∧
      (∀ d, ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k) ≤
        (δ : ℝ) * (P.thermalCap .boil * (pt.y .boil : ℝ))) ∧
      ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
        (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
      ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
        (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1))) := rfl

@[simp, grind =] lemma isCoarseCogenFeasible_iff {P : FullParams (D * δ) M}
    {monthDays : Fin M → Finset (Fin D)} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks} :
    IsCoarseCogenFeasible P monthDays Φ pt ↔
      (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ d, hatProfile (DbarP P d) ≤
        ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * hatProfile (Φ.Pbar j k l) +
          ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) - ∑ k, pt.bbar d k * hatProfile (Φ.BbarIO k)) ∧
      ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
      (∀ j d, ∑ i, ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k) ≤
        (δ : ℝ) * (pt.y j.toTech : ℝ)) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d,
        ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * hatProfile (Φ.Xbar j k) ≤
          ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k)) ∧
      ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
        (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
        (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m,
        0 ≤ ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ∧
          ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ≤ (δ : ℝ) * pt.uMax m) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
          ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
            Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
        ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d, ∑ k, pt.bbar d k * hatProfile (Φ.Bbar k) ≤
        (δ : ℝ) * (P.battCap * (pt.y .batt : ℝ))) ∧
      (∀ d, hatProfile (DbarQ P d) ≤
        ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) + ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k)) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.sbar d k * (P.heatLoss * hatProfile (Φ.Sbar k) - Φ.Sbar k ⟨0, hδ⟩) +
          ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * Φ.Sbar k ⟨0, hδ⟩ +
          ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) ≤
          (P.thermalEff .chp / P.powerEff .chp) *
            ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * hatProfile (Φ.Pbar .chp k l)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
        ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d, ∑ k, pt.sbar d k * hatProfile (Φ.Sbar k) ≤
        (δ : ℝ) * (P.thermalCap .stor * (pt.y .stor : ℝ))) ∧
      (∀ d, ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k) ≤
        (δ : ℝ) * (P.thermalCap .boil * (pt.y .boil : ℝ))) ∧
      ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
        (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
      ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
        (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1)) := Iff.rfl

/-- Verbatim coarse cogeneration MILP feasibility predicate placing the daily storage capacity
bound on `hatProfile (Φ.SbarOut k)` rather than `hatProfile (Φ.Sbar k)`. -/
def IsLiteralCoarseCogenFeasible (P : FullParams (D * δ) M) (monthDays : Fin M → Finset (Fin D))
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) : Prop :=
  (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
  (∀ d, hatProfile (DbarP P d) ≤
    ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * hatProfile (Φ.Pbar j k l) +
      ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) - ∑ k, pt.bbar d k * hatProfile (Φ.BbarIO k)) ∧
  ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
  (∀ j d, ∑ i, ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k) ≤ (δ : ℝ) * (pt.y j.toTech : ℝ)) ∧
  (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d,
    ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * hatProfile (Φ.Xbar j k) ≤
      ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k)) ∧
  ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
    (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
    (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
  ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m,
    0 ≤ ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ∧
      ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ≤ (δ : ℝ) * pt.uMax m) ∧
  (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
    ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
      ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
        Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
  (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
    ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
      Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
  (∀ d, ∑ k, pt.bbar d k * hatProfile (Φ.Bbar k) ≤ (δ : ℝ) * (P.battCap * (pt.y .batt : ℝ))) ∧
  (∀ d, hatProfile (DbarQ P d) ≤
    ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) + ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k)) ∧
  (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
    ∑ k, pt.sbar d k * (P.heatLoss * hatProfile (Φ.Sbar k) - Φ.Sbar k ⟨0, hδ⟩) +
      ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * Φ.Sbar k ⟨0, hδ⟩ +
      ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) ≤
      (P.thermalEff .chp / P.powerEff .chp) *
        ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * hatProfile (Φ.Pbar .chp k l)) ∧
  (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
    ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
      Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
  (∀ d, ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) ≤
    (δ : ℝ) * (P.thermalCap .stor * (pt.y .stor : ℝ))) ∧
  (∀ d, ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k) ≤
    (δ : ℝ) * (P.thermalCap .boil * (pt.y .boil : ℝ))) ∧
  ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
    (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
  ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
    (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1))

lemma isLiteralCoarseCogenFeasible_def (P : FullParams (D * δ) M)
    (monthDays : Fin M → Finset (Fin D)) (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) :
    IsLiteralCoarseCogenFeasible P monthDays Φ pt =
      ((∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ d, hatProfile (DbarP P d) ≤
        ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * hatProfile (Φ.Pbar j k l) +
          ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) - ∑ k, pt.bbar d k * hatProfile (Φ.BbarIO k)) ∧
      ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
      (∀ j d, ∑ i, ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k) ≤
        (δ : ℝ) * (pt.y j.toTech : ℝ)) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d,
        ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * hatProfile (Φ.Xbar j k) ≤
          ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k)) ∧
      ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
        (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
        (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m,
        0 ≤ ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ∧
          ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ≤ (δ : ℝ) * pt.uMax m) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
          ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
            Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
        ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d, ∑ k, pt.bbar d k * hatProfile (Φ.Bbar k) ≤
        (δ : ℝ) * (P.battCap * (pt.y .batt : ℝ))) ∧
      (∀ d, hatProfile (DbarQ P d) ≤
        ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) + ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k)) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.sbar d k * (P.heatLoss * hatProfile (Φ.Sbar k) - Φ.Sbar k ⟨0, hδ⟩) +
          ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * Φ.Sbar k ⟨0, hδ⟩ +
          ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) ≤
          (P.thermalEff .chp / P.powerEff .chp) *
            ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * hatProfile (Φ.Pbar .chp k l)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
        ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d, ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) ≤
        (δ : ℝ) * (P.thermalCap .stor * (pt.y .stor : ℝ))) ∧
      (∀ d, ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k) ≤
        (δ : ℝ) * (P.thermalCap .boil * (pt.y .boil : ℝ))) ∧
      ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
        (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
      ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
        (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1))) := rfl

@[simp, grind =] lemma isLiteralCoarseCogenFeasible_iff {P : FullParams (D * δ) M}
    {monthDays : Fin M → Finset (Fin D)} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks} :
    IsLiteralCoarseCogenFeasible P monthDays Φ pt ↔
      (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ d, hatProfile (DbarP P d) ≤
        ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * hatProfile (Φ.Pbar j k l) +
          ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) - ∑ k, pt.bbar d k * hatProfile (Φ.BbarIO k)) ∧
      ((∀ j i d k, IsBinary (pt.xbar j i d k)) ∧ (∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)) ∧
      (∀ j d, ∑ i, ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k) ≤
        (δ : ℝ) * (pt.y j.toTech : ℝ)) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) d,
        ∑ k, pt.xbar j ⟨i.val + 1, hi⟩ d k * hatProfile (Φ.Xbar j k) ≤
          ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k)) ∧
      ((∀ j i d k l, 0 ≤ pt.pbar j i d k l ∧ pt.pbar j i d k l ≤ 1) ∧
        (∀ j i d k, ∑ l, pt.pbar j i d k l = pt.xbar j i d k) ∧
        (∀ j i d, ∑ k, ∑ l, pt.pbar j i d k l ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ d ∈ monthDays m,
        0 ≤ ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ∧
          ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) ≤ (δ : ℝ) * pt.uMax m) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
          ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
            Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.bbar ⟨0, hD⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
        ∑ k, pt.bbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d, ∑ k, pt.bbar d k * hatProfile (Φ.Bbar k) ≤
        (δ : ℝ) * (P.battCap * (pt.y .batt : ℝ))) ∧
      (∀ d, hatProfile (DbarQ P d) ≤
        ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) + ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k)) ∧
      (∀ (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D),
        ∑ k, pt.sbar d k * (P.heatLoss * hatProfile (Φ.Sbar k) - Φ.Sbar k ⟨0, hδ⟩) +
          ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * Φ.Sbar k ⟨0, hδ⟩ +
          ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) ≤
          (P.thermalEff .chp / P.powerEff .chp) *
            ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * hatProfile (Φ.Pbar .chp k l)) ∧
      (∀ (hD : 0 < D) (hδ : 0 < δ), ∑ k, pt.sbar ⟨0, hD⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
        ∑ k, pt.sbar ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ k *
          Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ∧
      (∀ d, ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) ≤
        (δ : ℝ) * (P.thermalCap .stor * (pt.y .stor : ℝ))) ∧
      (∀ d, ∑ k, pt.qbar d k * hatProfile (Φ.Qbar k) ≤
        (δ : ℝ) * (P.thermalCap .boil * (pt.y .boil : ℝ))) ∧
      ((∀ d k, 0 ≤ pt.ubar d k ∧ pt.ubar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.bbar d k ∧ pt.bbar d k ≤ 1) ∧
        (∀ d k, 0 ≤ pt.sbar d k ∧ pt.sbar d k ≤ 1) ∧ (∀ d k, 0 ≤ pt.qbar d k ∧ pt.qbar d k ≤ 1)) ∧
      ((∀ d, ∑ k, pt.ubar d k ≤ 1) ∧ (∀ d, ∑ k, pt.bbar d k ≤ 1) ∧
        (∀ d, ∑ k, pt.sbar d k ≤ 1) ∧ (∀ d, ∑ k, pt.qbar d k ≤ 1)) := Iff.rfl

/-- Under profile validity, repaired semi-coarse cogeneration feasibility implies verbatim
semi-coarse cogeneration feasibility. -/
theorem IsSemiCoarseCogenFeasible.toLiteral {P : FullParams (D * δ) M}
    {monthDays : Fin M → Finset (Fin D)} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks}
    (hValid : Φ.IsValid P.minPower P.maxPower P.battLoss)
    (hFeas : IsSemiCoarseCogenFeasible P monthDays Φ pt) :
    IsLiteralSemiCoarseCogenFeasible P monthDays Φ pt := by
  rcases hFeas with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12.1, h13, fun d h ↦ ?_, h15, h16, h17⟩
  exact le_trans (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (hValid.2.2.2.1 k h) (h16.2.2.1 d k).1) (h14 d h)

/-- Under profile validity, repaired coarse cogeneration feasibility implies verbatim coarse
cogeneration feasibility. -/
theorem IsCoarseCogenFeasible.toLiteral {P : FullParams (D * δ) M}
    {monthDays : Fin M → Finset (Fin D)} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks}
    (hValid : Φ.IsValid P.minPower P.maxPower P.battLoss)
    (hFeas : IsCoarseCogenFeasible P monthDays Φ pt) :
    IsLiteralCoarseCogenFeasible P monthDays Φ pt := by
  rcases hFeas with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, fun d ↦ ?_, h15, h16, h17⟩
  refine le_trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (h16.2.2.1 d k).1)
    (h14 d)
  exact Finset.sum_le_sum fun h _ ↦ hValid.2.2.2.1 k h

/-! ### Full-model lifting soundness and coarse-relaxation soundness -/

private lemma sum_weighted_hatProfile {K : ℕ} (c : Fin K → ℝ) (V : Fin K → Fin δ → ℝ) :
    ∑ h : Fin δ, ∑ k : Fin K, c k * V k h = ∑ k : Fin K, c k * hatProfile (V k) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

/-- Soundness of full-horizon reconstruction from the semi-coarse cogeneration MILP: if `Φ`
satisfies `Φ.IsValid P.minPower P.maxPower P.battLoss` and every hour in `P.monthHours m` belongs
to a day in `monthDays m`, then lifting any `IsSemiCoarseCogenFeasible` point `pt` via
`liftFullPoint Φ pt` produces a feasible solution of the full cogeneration MILP (`P.IsFeasible`). -/
theorem isFeasible_liftFullPoint {P : FullParams (D * δ) M}
    {monthDays : Fin M → Finset (Fin D)} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks}
    (hValid : Φ.IsValid P.minPower P.maxPower P.battLoss)
    (hMonth : ∀ m d h, hourOfDay d h ∈ P.monthHours m → d ∈ monthDays m)
    (hFeas : IsSemiCoarseCogenFeasible P monthDays Φ pt) :
    P.IsFeasible (liftFullPoint Φ pt) := by
  rcases hFeas with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, _⟩
  have hXBin : ∀ j i t, IsBinary ((liftFullPoint Φ pt).x j i t) :=
    fun j i t ↦ liftFullPoint_x_isBinary hValid.1 h3.1 h3.2 j i t
  rw [FullParams.isFeasible_iff]
  refine ⟨h1, fun t ↦ ?_, fun j i t ↦ ?_, ⟨hXBin, fun j t ↦ ?_⟩,
    fun j i hi t ↦ ?_, ⟨fun j i t ht ↦ ?_, fun j i t ↦ ?_⟩,
    ⟨h7.1, fun m t ht ↦ ?_⟩, fun t ht ↦ ?_, fun hT ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_, fun hT ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa only [DbarP_apply, hourOfDay_dayOfHour_intraHour, FullPoint.pTotal_apply,
      liftFullPoint_pUnit, liftFullPoint_u, liftFullPoint_bIO] using
      h2 (dayOfHour t) (intraHour t)
  · simp only [liftFullPoint_x, liftFullPoint_pUnit]
    have hEqX : ∀ k, pt.xbar j i (dayOfHour t) k * Φ.Xbar j k (intraHour t) =
        ∑ l, pt.pbar j i (dayOfHour t) k l * Φ.Xbar j k (intraHour t) := by
      intro k
      rw [← h6.2.1 j i (dayOfHour t) k, Finset.sum_mul]
    simp_rw [hEqX, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_,
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_⟩
    · have hBnd := (hValid.2.2.1 j k l (intraHour t)).1
      have hNonneg := (h6.1 j i (dayOfHour t) k l).1
      calc P.minPower j * (pt.pbar j i (dayOfHour t) k l * Φ.Xbar j k (intraHour t))
        _ = pt.pbar j i (dayOfHour t) k l * (P.minPower j * Φ.Xbar j k (intraHour t)) := by ring
        _ ≤ pt.pbar j i (dayOfHour t) k l * Φ.Pbar j k l (intraHour t) :=
            mul_le_mul_of_nonneg_left hBnd hNonneg
    · have hBnd := (hValid.2.2.1 j k l (intraHour t)).2
      have hNonneg := (h6.1 j i (dayOfHour t) k l).1
      calc pt.pbar j i (dayOfHour t) k l * Φ.Pbar j k l (intraHour t)
        _ ≤ pt.pbar j i (dayOfHour t) k l * (P.maxPower j * Φ.Xbar j k (intraHour t)) :=
            mul_le_mul_of_nonneg_left hBnd hNonneg
        _ = P.maxPower j * (pt.pbar j i (dayOfHour t) k l * Φ.Xbar j k (intraHour t)) := by ring
  · simpa only [liftFullPoint_x, liftFullPoint_y] using h4 j (dayOfHour t) (intraHour t)
  · simpa only [liftFullPoint_x] using h5 j i hi (dayOfHour t) (intraHour t)
  · rw [liftFullPoint_w]
    split_ifs
    exact abs_sub_le_iff.mp le_rfl
  · rw [liftFullPoint_w]
    split_ifs with ht
    · exact (isBinary_abs_sub_of_isBinary (hXBin j i ⟨t.val + 1, ht⟩) (hXBin j i t)).mem_Icc
    · exact isBinary_zero.mem_Icc
  · rw [← hourOfDay_dayOfHour_intraHour t] at ht
    exact h7.2 m (dayOfHour t) (hMonth m (dayOfHour t) (intraHour t) ht) (intraHour t)
  · let d := dayOfHour t
    let h := intraHour t
    have htEq : t = hourOfDay d h := (hourOfDay_dayOfHour_intraHour t).symm
    have hδ : 0 < δ := Nat.zero_lt_of_lt h.isLt
    by_cases hh : h.val + 1 < δ
    · have ht' : (hourOfDay d h).val + 1 < D * δ := htEq ▸ ht
      have hSucc : (⟨t.val + 1, ht⟩ : Fin (D * δ)) = hourOfDay d ⟨h.val + 1, hh⟩ := by
        simpa [htEq] using hourOfDay_succ_intra d h hh ht'
      rw [hSucc, htEq]
      simp only [liftFullPoint_b, liftFullPoint_bIO, dayOfHour_hourOfDay, intraHour_hourOfDay]
      calc ∑ k, pt.bbar d k * Φ.Bbar k ⟨h.val + 1, hh⟩
        _ = ∑ k, pt.bbar d k * ((1 - P.battLoss) * Φ.Bbar k h + Φ.BbarIO k h) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hValid.2.2.2.2 k h hh]
        _ = (1 - P.battLoss) * ∑ k, pt.bbar d k * Φ.Bbar k h +
              ∑ k, pt.bbar d k * Φ.BbarIO k h := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    · have hhEq : h.val + 1 = δ := by have := h.isLt; omega
      have ht' : (hourOfDay d h).val + 1 < D * δ := htEq ▸ ht
      have hd : d.val + 1 < D := by
        have hMul : (d.val + 1) * δ < D * δ := by
          calc (d.val + 1) * δ = d.val * δ + (h.val + 1) := by rw [hhEq]; ring
            _ = (hourOfDay d h).val + 1 := by simp [add_assoc]
            _ < D * δ := ht'
        exact Nat.lt_of_mul_lt_mul_right hMul
      have hSucc : (⟨t.val + 1, ht⟩ : Fin (D * δ)) = hourOfDay ⟨d.val + 1, hd⟩ ⟨0, hδ⟩ := by
        simpa [htEq] using hourOfDay_succ_midnight d h hhEq hd ht'
      have hhLast : h = ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ :=
        Fin.ext (by change h.val = δ - 1; omega)
      rw [hSucc, htEq, hhLast]
      simp only [liftFullPoint_b, liftFullPoint_bIO, dayOfHour_hourOfDay, intraHour_hourOfDay]
      rw [h8 hδ d hd]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  · have hD : 0 < D := Nat.pos_of_mul_pos_right hT
    have hδ : 0 < δ := Nat.pos_of_mul_pos_left hT
    rw [hourOfDay_zero_zero hD hδ hT, hourOfDay_last_last hD hδ hT]
    simpa only [liftFullPoint_b, dayOfHour_hourOfDay, intraHour_hourOfDay] using h9 hD hδ
  · refine ⟨?_, ?_⟩
    · simp only [liftFullPoint_b]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (h16.2.1 (dayOfHour t) k).1
        (hValid.2.1.2.2.2.1 k (intraHour t))
    · simpa only [liftFullPoint_b, liftFullPoint_y] using h10 (dayOfHour t) (intraHour t)
  · simpa only [DbarQ_apply, hourOfDay_dayOfHour_intraHour, liftFullPoint_sOut, liftFullPoint_q]
      using h11 (dayOfHour t) (intraHour t)
  · let d := dayOfHour t
    let h := intraHour t
    have htEq : t = hourOfDay d h := (hourOfDay_dayOfHour_intraHour t).symm
    have hδ : 0 < δ := Nat.zero_lt_of_lt h.isLt
    by_cases hh : h.val + 1 < δ
    · have ht' : (hourOfDay d h).val + 1 < D * δ := htEq ▸ ht
      have hSucc : (⟨t.val + 1, ht⟩ : Fin (D * δ)) = hourOfDay d ⟨h.val + 1, hh⟩ := by
        simpa [htEq] using hourOfDay_succ_intra d h hh ht'
      rw [hSucc, htEq]
      simp only [liftFullPoint_s, liftFullPoint_sOut, FullPoint.pTotal_apply, liftFullPoint_pUnit,
        dayOfHour_hourOfDay, intraHour_hourOfDay]
      have hStep := h12.2 d h hh
      have hLHS : ∑ k, pt.sbar d k *
          ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ Φ.Sbar k) h =
          ∑ k, pt.sbar d k * Φ.Sbar k ⟨h.val + 1, hh⟩ -
            (1 - P.heatLoss) * ∑ k, pt.sbar d k * Φ.Sbar k h := by
        have hEntry : ∀ k,
            ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
              Φ.Sbar k) h = Φ.Sbar k ⟨h.val + 1, hh⟩ - (1 - P.heatLoss) * Φ.Sbar k h := by
          intro k
          have hC := storageCoupling_intra P.heatLoss (Φ.Sbar k) 0 h hh
          have hZ : (cornerLastFirst δ *ᵥ (0 : Fin δ → ℝ)) h = 0 := by simp
          linarith
        simp_rw [hEntry, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    · have hhEq : h.val + 1 = δ := by have := h.isLt; omega
      have ht' : (hourOfDay d h).val + 1 < D * δ := htEq ▸ ht
      have hd : d.val + 1 < D := by
        have hMul : (d.val + 1) * δ < D * δ := by
          calc (d.val + 1) * δ = d.val * δ + (h.val + 1) := by rw [hhEq]; ring
            _ = (hourOfDay d h).val + 1 := by simp [add_assoc]
            _ < D * δ := ht'
        exact Nat.lt_of_mul_lt_mul_right hMul
      have hSucc : (⟨t.val + 1, ht⟩ : Fin (D * δ)) = hourOfDay ⟨d.val + 1, hd⟩ ⟨0, hδ⟩ := by
        simpa [htEq] using hourOfDay_succ_midnight d h hhEq hd ht'
      rw [hSucc, htEq]
      simp only [liftFullPoint_s, liftFullPoint_sOut, FullPoint.pTotal_apply, liftFullPoint_pUnit,
        dayOfHour_hourOfDay, intraHour_hourOfDay]
      have hStep := h12.1 d hd h
      have hMid1 : ∀ k,
          ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
            Φ.Sbar k) h = -((1 - P.heatLoss) * Φ.Sbar k h) := by
        intro k
        have hC := storageCoupling_midnight P.heatLoss (Φ.Sbar k) 0 h hhEq
        rw [Pi.zero_apply] at hC
        have hZ : (cornerLastFirst δ *ᵥ (0 : Fin δ → ℝ)) h = 0 := by simp
        linarith
      have hMid2 : ∀ k, (cornerLastFirst δ *ᵥ Φ.Sbar k) h = Φ.Sbar k ⟨0, hδ⟩ := by
        intro k
        rw [cornerLastFirst_mulVec_apply]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hhEq hnot
      simp_rw [hMid1, hMid2] at hStep
      have hAlgebra :
          ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * Φ.Sbar k ⟨0, hδ⟩ -
              (1 - P.heatLoss) * ∑ k, pt.sbar d k * Φ.Sbar k h =
            ∑ k, pt.sbar d k * -((1 - P.heatLoss) * Φ.Sbar k h) +
              ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * Φ.Sbar k ⟨0, hδ⟩ := by
        rw [Finset.mul_sum]
        have hNeg : ∑ k, pt.sbar d k * -((1 - P.heatLoss) * Φ.Sbar k h) =
            -∑ k, (1 - P.heatLoss) * (pt.sbar d k * Φ.Sbar k h) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        linarith
      linarith
  · have hD : 0 < D := Nat.pos_of_mul_pos_right hT
    have hδ : 0 < δ := Nat.pos_of_mul_pos_left hT
    rw [hourOfDay_zero_zero hD hδ hT, hourOfDay_last_last hD hδ hT]
    simpa only [liftFullPoint_s, dayOfHour_hourOfDay, intraHour_hourOfDay] using h13 hD hδ
  · refine ⟨?_, ?_⟩
    · simp only [liftFullPoint_sOut, liftFullPoint_s]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (hValid.2.2.2.1 k (intraHour t)) (h16.2.2.1 (dayOfHour t) k).1
    · simpa only [liftFullPoint_s, liftFullPoint_y] using h14 (dayOfHour t) (intraHour t)
  · simpa only [liftFullPoint_q, liftFullPoint_y] using h15 (dayOfHour t) (intraHour t)
  · simp only [liftFullPoint_b, FullPoint.pTotal_apply, liftFullPoint_pUnit, liftFullPoint_q,
      liftFullPoint_s, liftFullPoint_sOut, liftFullPoint_u]
    refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (h16.2.1 (dayOfHour t) k).1
        (hValid.2.1.2.2.2.1 k (intraHour t)),
      fun j ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ mul_nonneg (h6.1 j i (dayOfHour t) k l).1
          (hValid.2.1.1 j k l (intraHour t)),
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (h16.2.2.2 (dayOfHour t) k).1
        (hValid.2.1.2.2.1 k (intraHour t)),
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (h16.2.2.1 (dayOfHour t) k).1
        (hValid.2.1.2.2.2.2.1 k (intraHour t)),
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (h16.2.2.1 (dayOfHour t) k).1
        (hValid.2.1.2.2.2.2.2 k (intraHour t)),
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (h16.1 (dayOfHour t) k).1
        (hValid.2.1.2.1 k (intraHour t))⟩

private lemma sum_daily_cap {K : ℕ} {c : Fin K → ℝ} {V : Fin K → Fin δ → ℝ} {rhs : ℝ}
    (hBnd : ∀ h : Fin δ, ∑ k : Fin K, c k * V k h ≤ rhs) :
    ∑ k : Fin K, c k * hatProfile (V k) ≤ (δ : ℝ) * rhs := by
  have hSum := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hBnd h
  rw [sum_weighted_hatProfile] at hSum
  exact le_trans hSum (by simp)

private lemma sum_daily_storage_step {P : FullParams (D * δ) M}
    {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks}
    (hδ : 0 < δ) (d : Fin D) (hd : d.val + 1 < D)
    (hStep : ∀ h : Fin δ,
      ∑ k, pt.sbar d k *
          ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ Φ.Sbar k) h +
        ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * (cornerLastFirst δ *ᵥ Φ.Sbar k) h +
        ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
        (P.thermalEff .chp / P.powerEff .chp) *
          ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h) :
    ∑ k, pt.sbar d k * (P.heatLoss * hatProfile (Φ.Sbar k) - Φ.Sbar k ⟨0, hδ⟩) +
      ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * Φ.Sbar k ⟨0, hδ⟩ +
      ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) ≤
      (P.thermalEff .chp / P.powerEff .chp) *
        ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * hatProfile (Φ.Pbar .chp k l) := by
  have hSum := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hStep h
  have hLHS : ∑ h : Fin δ,
      (∑ k, pt.sbar d k *
          ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
            Φ.Sbar k) h +
        ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * (cornerLastFirst δ *ᵥ Φ.Sbar k) h +
        ∑ k, pt.sbar d k * Φ.SbarOut k h) =
      ∑ k, pt.sbar d k * (P.heatLoss * hatProfile (Φ.Sbar k) - Φ.Sbar k ⟨0, hδ⟩) +
        ∑ k, pt.sbar ⟨d.val + 1, hd⟩ k * Φ.Sbar k ⟨0, hδ⟩ +
        ∑ k, pt.sbar d k * hatProfile (Φ.SbarOut k) := by
    simp only [Finset.sum_add_distrib, sum_weighted_hatProfile]
    congr 2
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hatProfile_apply, sum_shiftSuperDiag_sub_one_sub_smul hδ P.heatLoss (Φ.Sbar k)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hatProfile_apply, sum_cornerLastFirst_mulVec hδ (Φ.Sbar k)]
  have hRHS : ∑ h : Fin δ, (P.thermalEff .chp / P.powerEff .chp) *
        ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h =
      (P.thermalEff .chp / P.powerEff .chp) *
        ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * hatProfile (Φ.Pbar .chp k l) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ sum_weighted_hatProfile _ _
  linarith

private lemma sum_daily_power_demand {P : FullParams (D * δ) M}
    {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks} (d : Fin D)
    (hDem : ∀ h : Fin δ, DbarP P d h ≤
      ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
        ∑ k, pt.ubar d k * Φ.Ubar k h - ∑ k, pt.bbar d k * Φ.BbarIO k h) :
    hatProfile (DbarP P d) ≤
      ∑ j : GenTech, ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * hatProfile (Φ.Pbar j k l) +
        ∑ k, pt.ubar d k * hatProfile (Φ.Ubar k) -
        ∑ k, pt.bbar d k * hatProfile (Φ.BbarIO k) := by
  have hSum := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hDem h
  rw [← hatProfile_apply] at hSum
  refine le_trans hSum (le_of_eq ?_)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_weighted_hatProfile]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ sum_weighted_hatProfile _ _

private lemma sum_daily_sofc_cap {P : FullParams (D * δ) M}
    {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks} (j : GenTech) (d : Fin D)
    (hCap : ∀ h : Fin δ, ∑ i, ∑ k, pt.xbar j i d k * Φ.Xbar j k h ≤ (pt.y j.toTech : ℝ)) :
    ∑ i, ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k) ≤ (δ : ℝ) * (pt.y j.toTech : ℝ) := by
  have hSum := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hCap h
  have hLHS : ∑ h : Fin δ, ∑ i, ∑ k, pt.xbar j i d k * Φ.Xbar j k h =
      ∑ i, ∑ k, pt.xbar j i d k * hatProfile (Φ.Xbar j k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ sum_weighted_hatProfile _ _
  rw [hLHS] at hSum
  exact le_trans hSum (by simp)

/-- Coarse-model relaxation soundness: summing the hourly constraints of
`IsSemiCoarseCogenFeasible` over `Fin δ` yields `IsCoarseCogenFeasible`, with the coarse thermal
storage constraint obtained via the exact telescoping identity
`sum_shiftSuperDiag_sub_one_sub_smul`. -/
theorem isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible {P : FullParams (D * δ) M}
    {monthDays : Fin M → Finset (Fin D)} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks}
    (hFeas : IsSemiCoarseCogenFeasible P monthDays Φ pt) :
    IsCoarseCogenFeasible P monthDays Φ pt := by
  rcases hFeas with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  refine ⟨h1, fun d ↦ sum_daily_power_demand d (h2 d), h3,
    fun j d ↦ sum_daily_sofc_cap j d (h4 j d),
    fun j i hi d ↦ ?_, h6, ⟨h7.1, fun m d hd ↦ ⟨?_, sum_daily_cap fun h ↦ (h7.2 m d hd h).2⟩⟩,
    h8, h9, fun d ↦ sum_daily_cap (h10 d), fun d ↦ ?_,
    fun hδ d hd ↦ sum_daily_storage_step hδ d hd (h12.1 d hd),
    h13, fun d ↦ sum_daily_cap (h14 d), fun d ↦ sum_daily_cap (h15 d), h16, h17⟩
  · simpa only [sum_weighted_hatProfile] using
      Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ h5 j i hi d h
  · simpa only [sum_weighted_hatProfile] using
      Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) ↦ (h7.2 m d hd h).1
  · have hSum := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ h11 d h
    rw [← hatProfile_apply] at hSum
    simpa only [Finset.sum_add_distrib, sum_weighted_hatProfile] using hSum

/-- Verbatim semi-coarse cogeneration feasibility also implies verbatim coarse cogeneration
feasibility by summing each hourly constraint over `Fin δ`. -/
theorem isLiteralCoarseCogenFeasible_of_isLiteralSemiCoarseCogenFeasible
    {P : FullParams (D * δ) M} {monthDays : Fin M → Finset (Fin D)}
    {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks}
    (hFeas : IsLiteralSemiCoarseCogenFeasible P monthDays Φ pt) :
    IsLiteralCoarseCogenFeasible P monthDays Φ pt := by
  rcases hFeas with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  refine ⟨h1, fun d ↦ sum_daily_power_demand d (h2 d), h3,
    fun j d ↦ sum_daily_sofc_cap j d (h4 j d),
    fun j i hi d ↦ ?_, h6, ⟨h7.1, fun m d hd ↦ ⟨?_, sum_daily_cap fun h ↦ (h7.2 m d hd h).2⟩⟩,
    h8, h9, fun d ↦ sum_daily_cap (h10 d), fun d ↦ ?_,
    fun hδ d hd ↦ sum_daily_storage_step hδ d hd (h12 d hd),
    h13, fun d ↦ sum_daily_cap (h14 d), fun d ↦ sum_daily_cap (h15 d), h16, h17⟩
  · simpa only [sum_weighted_hatProfile] using
      Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ h5 j i hi d h
  · simpa only [sum_weighted_hatProfile] using
      Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) ↦ (h7.2 m d hd h).1
  · have hSum := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ h11 d h
    rw [← hatProfile_apply] at hSum
    simpa only [Finset.sum_add_distrib, sum_weighted_hatProfile] using hSum

end FeasibilityPredicates

/-! ### Verbatim coarsened objectives of `(C.23)` and `(D.24)` -/

section LiteralObjective
variable {D δ M Ko Kp Ku Kq Kb Ks : ℕ}

/-- Verbatim displayed objective of `(C.23)` (`SemiCoarseModel.tex:5-11`) / `(D.24)`
(`CoarseModel.tex:5-11`), omitting the hourly gas and electricity price weights
`P.gasPrice (hourOfDay d h)` and `P.elecPrice (hourOfDay d h)` and repeating the inner day sum
`∑ d' : Fin D` on switching, boiler heat, and utility electricity terms inside
`∑ d : Fin D, ∑ h : Fin δ, Ybar P d h * (...)`. -/
noncomputable def literalCogenCoarseObj (P : FullParams (D * δ) M)
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) : ℝ :=
  ∑ j : Tech, P.capCost j * (pt.y j : ℝ) +
    (P.lifetimeHours / ((D * δ : ℕ) : ℝ)) *
      (∑ m : Fin M, P.discountFactor ^ P.monthEndHour m * P.peakPrice m * pt.uMax m +
        ∑ d : Fin D, ∑ h : Fin δ, Ybar P d h *
          (∑ j : GenTech, P.omCost j * ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
            ∑ d' : Fin D, ∑ j : GenTech, ∑ i, P.switchCost j *
              ∑ k, pt.xbar j i d' k * switchProfile (Φ.Xbar j k) h +
            ∑ d' : Fin D, ∑ k, pt.qbar d' k * Φ.Qbar k h +
            ∑ d' : Fin D, ∑ k, pt.ubar d' k * Φ.Ubar k h))

lemma literalCogenCoarseObj_def (P : FullParams (D * δ) M)
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) :
    literalCogenCoarseObj P Φ pt =
      ∑ j : Tech, P.capCost j * (pt.y j : ℝ) +
        (P.lifetimeHours / ((D * δ : ℕ) : ℝ)) *
          (∑ m : Fin M, P.discountFactor ^ P.monthEndHour m * P.peakPrice m * pt.uMax m +
            ∑ d : Fin D, ∑ h : Fin δ, Ybar P d h *
              (∑ j : GenTech,
                  P.omCost j * ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
                ∑ d' : Fin D, ∑ j : GenTech, ∑ i, P.switchCost j *
                  ∑ k, pt.xbar j i d' k * switchProfile (Φ.Xbar j k) h +
                ∑ d' : Fin D, ∑ k, pt.qbar d' k * Φ.Qbar k h +
                ∑ d' : Fin D, ∑ k, pt.ubar d' k * Φ.Ubar k h)) := rfl

@[simp, grind =] lemma literalCogenCoarseObj_apply (P : FullParams (D * δ) M)
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) :
    literalCogenCoarseObj P Φ pt =
      ∑ j : Tech, P.capCost j * (pt.y j : ℝ) +
        (P.lifetimeHours / ((D * δ : ℕ) : ℝ)) *
          (∑ m : Fin M, P.discountFactor ^ P.monthEndHour m * P.peakPrice m * pt.uMax m +
            ∑ d : Fin D, ∑ h : Fin δ, Ybar P d h *
              (∑ j : GenTech,
                  P.omCost j * ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
                ∑ d' : Fin D, ∑ j : GenTech, ∑ i, P.switchCost j *
                  ∑ k, pt.xbar j i d' k * switchProfile (Φ.Xbar j k) h +
                ∑ d' : Fin D, ∑ k, pt.qbar d' k * Φ.Qbar k h +
                ∑ d' : Fin D, ∑ k, pt.ubar d' k * Φ.Ubar k h)) := rfl

end LiteralObjective

end CoarsenedModels

/-! ### Formulation discrepancy counterexamples and intended-domain non-vacuity witness -/

section DiscrepancyCounterexamplesAndWitnesses

private noncomputable def baseParams : FullParams (2 * 2) 1 :=
  { unitCount := fun _ ↦ 2, capCost := fun _ ↦ 100, lifetimeHours := 87600,
    discountFactor := 9 / 10, omCost := fun _ ↦ 2, elecPrice := fun _ ↦ 3, gasPrice := fun _ ↦ 1,
    peakPrice := fun _ ↦ 5, monthEndHour := fun _ ↦ 4, monthHours := fun _ ↦ Finset.univ,
    switchCost := fun _ ↦ 4, thermalCap := fun _ ↦ 10, battCap := 10, powerDemand := fun _ ↦ 5,
    heatDemand := fun _ ↦ 4, minPower := fun _ ↦ 1, maxPower := fun _ ↦ 4,
    powerEff := fun _ ↦ 1 / 2, thermalEff := fun _ ↦ 1 / 2, battLoss := 1 / 10, heatLoss := 1 / 10 }

private lemma sum_base_units (j : GenTech) (f : Fin (baseParams.unitCount j.toTech) → ℝ) :
    ∑ i, f i = f ⟨0, by cases j <;> simp [baseParams]⟩ +
      f ⟨1, by cases j <;> simp [baseParams]⟩ := by
  have hEq : baseParams.unitCount j.toTech = 2 := by cases j <;> rfl
  rw [← Equiv.sum_comp (finCongr hEq).symm f, Fin.sum_univ_two]; rfl

private lemma baseParams_props :
    (∀ j : Tech, 2 ≤ baseParams.unitCount j ∧ 0 < baseParams.capCost j ∧
      0 < baseParams.thermalCap j) ∧
    0 < baseParams.lifetimeHours ∧ 0 < baseParams.discountFactor ∧ baseParams.discountFactor < 1 ∧
    0 < baseParams.battCap ∧ 0 < baseParams.battLoss ∧ baseParams.battLoss < 1 ∧
    0 < baseParams.heatLoss ∧ baseParams.heatLoss < 1 ∧
    (∀ j : GenTech, 0 < baseParams.omCost j ∧ 0 < baseParams.switchCost j ∧
      0 < baseParams.minPower j ∧ baseParams.minPower j < baseParams.maxPower j ∧
      0 < baseParams.powerEff j ∧ 0 < baseParams.thermalEff j) ∧
    (∀ t : Fin (2 * 2), 0 < baseParams.elecPrice t ∧ 0 < baseParams.gasPrice t ∧
      0 < baseParams.powerDemand t ∧ 0 < baseParams.heatDemand t) ∧
    (∀ m : Fin 1, 0 < baseParams.peakPrice m) ∧ baseParams.monthHours = fun _ ↦ Finset.univ :=
  ⟨fun j ↦ by cases j <;> norm_num [baseParams], by norm_num [baseParams]⟩

private noncomputable def capStorProfiles : CogenProfiles 2 1 1 1 1 1 1 :=
  { Xbar := fun _ _ _ ↦ 1, Pbar := fun _ _ _ _ ↦ 2, Ubar := fun _ _ ↦ 2, Qbar := fun _ _ ↦ 4,
    Bbar := fun _ _ ↦ 5, BbarIO := fun _ _ ↦ 1 / 2, Sbar := fun _ _ ↦ 2, SbarOut := fun _ _ ↦ 0 }

private noncomputable def capStorPoint : CogenCoarsePoint 2 1 baseParams.unitCount 1 1 1 1 1 1 :=
  { y := fun j ↦ if j = .stor then 0 else 2, uMax := fun _ ↦ 2, xbar := fun _ _ _ _ ↦ 1,
    pbar := fun _ _ _ _ _ ↦ 1, ubar := fun _ _ ↦ 1, bbar := fun _ _ ↦ 1, sbar := fun _ _ ↦ 1,
    qbar := fun _ _ ↦ 1 }

/-- Non-degenerate counterexample to the verbatim water-tank storage capacity bound in
`IsLiteralSemiCoarseCogenFeasible` and `IsLiteralCoarseCogenFeasible`: when the storage capacity
inequality bounds heat discharge `SbarOut` rather than storage level `Sbar`, a valid profile pool
with `Sbar = 2 > 0` and `SbarOut = 0` at `y .stor = 0` satisfies `IsLiteralSemiCoarseCogenFeasible`
(together with all intra-day thermal storage rows and `IsLiteralCoarseCogenFeasible`) while lifting
to `(liftFullPoint Φ pt).s 0 = 2 > 0 = P.thermalCap .stor * pt.y .stor`, violating
`P.IsFeasible`. -/
theorem exists_counterexample_literal_semiCoarse_cap_stor :
    ∃ (P : FullParams (2 * 2) 1) (Φ : CogenProfiles 2 1 1 1 1 1 1)
      (pt : CogenCoarsePoint 2 1 P.unitCount 1 1 1 1 1 1),
      ((∀ j : Tech, 2 ≤ P.unitCount j ∧ 0 < P.capCost j ∧ 0 < P.thermalCap j) ∧
        0 < P.lifetimeHours ∧ 0 < P.discountFactor ∧ P.discountFactor < 1 ∧ 0 < P.battCap ∧
        0 < P.battLoss ∧ P.battLoss < 1 ∧ 0 < P.heatLoss ∧ P.heatLoss < 1 ∧
        (∀ j : GenTech, 0 < P.omCost j ∧ 0 < P.switchCost j ∧ 0 < P.minPower j ∧
          P.minPower j < P.maxPower j ∧ 0 < P.powerEff j ∧ 0 < P.thermalEff j) ∧
        (∀ t, 0 < P.elecPrice t ∧ 0 < P.gasPrice t ∧ 0 < P.powerDemand t ∧ 0 < P.heatDemand t) ∧
        (∀ m, 0 < P.peakPrice m) ∧ P.monthHours = fun _ ↦ Finset.univ) ∧
      Φ.IsValid P.minPower P.maxPower P.battLoss ∧
      IsLiteralSemiCoarseCogenFeasible P (fun _ ↦ Finset.univ) Φ pt ∧
      (∀ (d : Fin 2) (h : Fin 2), h.val + 1 < 2 →
        ∑ k, pt.sbar d k *
            ((shiftSuperDiag 2 - (1 - P.heatLoss) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
              Φ.Sbar k) h +
          ∑ k, pt.sbar d k * Φ.SbarOut k h ≤
          (P.thermalEff .chp / P.powerEff .chp) *
            ∑ i, ∑ k, ∑ l, pt.pbar .chp i d k l * Φ.Pbar .chp k l h) ∧
      IsLiteralCoarseCogenFeasible P (fun _ ↦ Finset.univ) Φ pt ∧
      P.thermalCap .stor * (pt.y .stor : ℝ) < (liftFullPoint Φ pt).s 0 ∧
      ¬ P.IsFeasible (liftFullPoint Φ pt) := by
  have hLit : IsLiteralSemiCoarseCogenFeasible baseParams (fun _ ↦ Finset.univ)
      capStorProfiles capStorPoint := by
    refine ⟨fun j ↦ by cases j <;> simp [baseParams, capStorPoint], fun d h ↦ ?_,
      ⟨fun _ _ _ _ ↦ isBinary_one, fun _ _ _ ↦ by simp [capStorPoint]⟩,
      fun j d h ↦ ?_, fun _ _ _ _ _ ↦ by simp [capStorProfiles, capStorPoint],
      ⟨fun _ _ _ _ _ ↦ by simp [capStorPoint], fun _ _ _ _ ↦ by simp [capStorPoint],
        fun _ _ _ ↦ by simp [capStorPoint]⟩,
      ⟨fun _ ↦ by norm_num [capStorPoint], fun _ _ _ _ ↦ by simp [capStorProfiles, capStorPoint]⟩,
      fun _ _ _ ↦ by norm_num [baseParams, capStorProfiles, capStorPoint],
      fun _ _ ↦ by simp [capStorProfiles, capStorPoint],
      fun _ _ ↦ by norm_num [baseParams, capStorProfiles, capStorPoint],
      fun _ _ ↦ by norm_num [DbarQ_apply, baseParams, capStorProfiles, capStorPoint],
      fun d hd h ↦ ?_, fun _ _ ↦ by simp [capStorProfiles, capStorPoint],
      fun _ _ ↦ by simp [baseParams, capStorProfiles, capStorPoint],
      fun _ _ ↦ by norm_num [baseParams, capStorProfiles, capStorPoint],
      ⟨fun _ _ ↦ by simp [capStorPoint], fun _ _ ↦ by simp [capStorPoint],
        fun _ _ ↦ by simp [capStorPoint], fun _ _ ↦ by simp [capStorPoint]⟩,
      ⟨fun _ ↦ by simp [capStorPoint], fun _ ↦ by simp [capStorPoint],
        fun _ ↦ by simp [capStorPoint], fun _ ↦ by simp [capStorPoint]⟩⟩
    · rw [sum_genTech, sum_base_units, sum_base_units]
      norm_num [DbarP_apply, baseParams, capStorProfiles, capStorPoint]
    · rw [sum_base_units]; cases j <;> norm_num [capStorProfiles, capStorPoint]
    · rw [sum_base_units]; fin_cases h <;>
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, baseParams, capStorProfiles, capStorPoint] <;>
        norm_num
  refine ⟨baseParams, capStorProfiles, capStorPoint, baseParams_props, ?_, hLit, ?_,
    isLiteralCoarseCogenFeasible_of_isLiteralSemiCoarseCogenFeasible hLit,
    by simp [baseParams, capStorProfiles, capStorPoint], ?_⟩
  · rw [CogenProfiles.isValid_iff]
    exact ⟨fun _ _ ↦ isBinaryVec_iff.mpr fun _ ↦ isBinary_one,
      by norm_num [baseParams, capStorProfiles]⟩
  · intro d h hh; obtain rfl : h = 0 := Fin.ext (by omega); rw [sum_base_units]
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, baseParams, capStorProfiles, capStorPoint]
    norm_num
  · intro hFeas; have hBnd := (hFeas.s_bounds 0).2
    simp [baseParams, capStorProfiles, capStorPoint] at hBnd; linarith

private noncomputable def lastDayProfiles : CogenProfiles 2 1 1 1 1 1 1 :=
  { Xbar := fun _ _ _ ↦ 1, Pbar := fun _ _ _ _ ↦ 2, Ubar := fun _ _ ↦ 2, Qbar := fun _ _ ↦ 4,
    Bbar := fun _ _ ↦ 5, BbarIO := fun _ _ ↦ 1 / 2, Sbar := fun _ _ ↦ 5, SbarOut := fun _ _ ↦ 1 }

private noncomputable def lastDayPoint : CogenCoarsePoint 2 1 baseParams.unitCount 1 1 1 1 1 1 :=
  { y := fun _ ↦ 2, uMax := fun _ ↦ 2,
    xbar := fun j _ d _ ↦ if j = .chp ∧ d.val = 1 then 0 else 1,
    pbar := fun j _ d _ _ ↦ if j = .chp ∧ d.val = 1 then 0 else 1,
    ubar := fun _ _ ↦ 1, bbar := fun _ _ ↦ 1, sbar := fun _ _ ↦ 1, qbar := fun _ _ ↦ 1 }

/-- Non-degenerate counterexample to omitting intra-day thermal storage constraints on the final
day in `IsLiteralSemiCoarseCogenFeasible`: restricting the thermal storage matrix inequality to
days `d.val + 1 < D` leaves intra-day transitions on the final day `d = D - 1` unconstrained. Here
`Φ.IsValid`, `IsLiteralSemiCoarseCogenFeasible`, and the repaired storage capacity bound on `Sbar`
all hold, yet turning CHP generation off on the final day (`d = 1`) violates the full-model thermal
storage step at `t = hourOfDay 1 0`. -/
theorem exists_counterexample_literal_semiCoarse_lastDay_storage :
    ∃ (P : FullParams (2 * 2) 1) (Φ : CogenProfiles 2 1 1 1 1 1 1)
      (pt : CogenCoarsePoint 2 1 P.unitCount 1 1 1 1 1 1),
      ((∀ j : Tech, 2 ≤ P.unitCount j ∧ 0 < P.capCost j ∧ 0 < P.thermalCap j) ∧
        0 < P.lifetimeHours ∧ 0 < P.discountFactor ∧ P.discountFactor < 1 ∧ 0 < P.battCap ∧
        0 < P.battLoss ∧ P.battLoss < 1 ∧ 0 < P.heatLoss ∧ P.heatLoss < 1 ∧
        (∀ j : GenTech, 0 < P.omCost j ∧ 0 < P.switchCost j ∧ 0 < P.minPower j ∧
          P.minPower j < P.maxPower j ∧ 0 < P.powerEff j ∧ 0 < P.thermalEff j) ∧
        (∀ t, 0 < P.elecPrice t ∧ 0 < P.gasPrice t ∧ 0 < P.powerDemand t ∧ 0 < P.heatDemand t) ∧
        (∀ m, 0 < P.peakPrice m) ∧ P.monthHours = fun _ ↦ Finset.univ) ∧
      Φ.IsValid P.minPower P.maxPower P.battLoss ∧
      IsLiteralSemiCoarseCogenFeasible P (fun _ ↦ Finset.univ) Φ pt ∧
      (∀ d h, ∑ k, pt.sbar d k * Φ.Sbar k h ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
      (P.thermalEff .chp / P.powerEff .chp) *
          (liftFullPoint Φ pt).pTotal .chp (hourOfDay 1 0) <
        (liftFullPoint Φ pt).s (hourOfDay 1 1) -
          (1 - P.heatLoss) * (liftFullPoint Φ pt).s (hourOfDay 1 0) +
          (liftFullPoint Φ pt).sOut (hourOfDay 1 0) ∧
      ¬ P.IsFeasible (liftFullPoint Φ pt) := by
  refine ⟨baseParams, lastDayProfiles, lastDayPoint, baseParams_props,
    (CogenProfiles.isValid_iff.mpr ⟨fun _ _ ↦ isBinaryVec_iff.mpr fun _ ↦ isBinary_one,
      by norm_num [baseParams, lastDayProfiles]⟩), ?_,
    fun _ _ ↦ by norm_num [baseParams, lastDayProfiles, lastDayPoint], ?_, ?_⟩
  · refine ⟨fun j ↦ by cases j <;> simp [baseParams, lastDayPoint], fun d h ↦ ?_,
      ⟨fun j _ d _ ↦ by simp only [lastDayPoint]; split_ifs; exacts [isBinary_zero, isBinary_one],
        fun j _ d ↦ by simp only [Fin.sum_univ_one, lastDayPoint]; split_ifs <;> norm_num⟩,
      fun j d h ↦ ?_, fun _ _ _ _ _ ↦ by simp [lastDayProfiles, lastDayPoint],
      ⟨fun j _ d _ _ ↦ by simp only [lastDayPoint]; split_ifs <;> norm_num,
        fun _ _ _ _ ↦ by simp [lastDayPoint],
        fun j _ d ↦ by simp only [Fin.sum_univ_one, lastDayPoint]; split_ifs <;> norm_num⟩,
      ⟨fun _ ↦ by norm_num [lastDayPoint], fun _ _ _ _ ↦ by simp [lastDayProfiles, lastDayPoint]⟩,
      fun _ _ _ ↦ by norm_num [baseParams, lastDayProfiles, lastDayPoint],
      fun _ _ ↦ by simp [lastDayProfiles, lastDayPoint],
      fun _ _ ↦ by norm_num [baseParams, lastDayProfiles, lastDayPoint],
      fun _ _ ↦ by norm_num [DbarQ_apply, baseParams, lastDayProfiles, lastDayPoint],
      fun d hd h ↦ ?_, fun _ _ ↦ by simp [lastDayProfiles, lastDayPoint],
      fun _ _ ↦ by norm_num [baseParams, lastDayProfiles, lastDayPoint],
      fun _ _ ↦ by norm_num [baseParams, lastDayProfiles, lastDayPoint],
      ⟨fun _ _ ↦ by simp [lastDayPoint], fun _ _ ↦ by simp [lastDayPoint],
        fun _ _ ↦ by simp [lastDayPoint], fun _ _ ↦ by simp [lastDayPoint]⟩,
      ⟨fun _ ↦ by simp [lastDayPoint], fun _ ↦ by simp [lastDayPoint],
        fun _ ↦ by simp [lastDayPoint], fun _ ↦ by simp [lastDayPoint]⟩⟩
    · rw [sum_genTech, sum_base_units, sum_base_units]
      fin_cases d <;> norm_num [DbarP_apply, baseParams, lastDayProfiles, lastDayPoint]
    · rw [sum_base_units]; cases j <;> fin_cases d <;> norm_num [lastDayProfiles, lastDayPoint]
    · obtain rfl : d = 0 := Fin.ext (by omega); rw [sum_base_units]
      fin_cases h <;>
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, baseParams, lastDayProfiles, lastDayPoint] <;>
        norm_num
  · rw [FullPoint.pTotal_apply, sum_base_units]
    simp [baseParams, lastDayProfiles, lastDayPoint]; norm_num
  · intro hFeas
    have hStep := hFeas.storage_step (hourOfDay 1 0) (by decide)
    have h23 : (⟨(hourOfDay (1 : Fin 2) (0 : Fin 2)).val + 1, by decide⟩ : Fin (2 * 2)) =
        hourOfDay 1 1 := rfl
    rw [h23, FullPoint.pTotal_apply, sum_base_units] at hStep
    simp [baseParams, lastDayProfiles, lastDayPoint] at hStep; linarith

private noncomputable def objCounterParams : FullParams (2 * 2) 1 :=
  { baseParams with gasPrice := fun _ ↦ 2, switchCost := fun _ ↦ 10 }

private lemma sum_obj_units (j : GenTech) (f : Fin (objCounterParams.unitCount j.toTech) → ℝ) :
    ∑ i, f i = f ⟨0, by cases j <;> simp [objCounterParams, baseParams]⟩ +
      f ⟨1, by cases j <;> simp [objCounterParams, baseParams]⟩ := by
  have hEq : objCounterParams.unitCount j.toTech = 2 := by cases j <;> rfl
  rw [← Equiv.sum_comp (finCongr hEq).symm f, Fin.sum_univ_two]; rfl

private noncomputable def witnessProfiles : CogenProfiles 2 2 1 1 1 1 1 :=
  { Xbar := fun _ k h ↦ if k.val = 0 ∨ h.val = 0 then 1 else 0,
    Pbar := fun _ k _ h ↦ if k.val = 0 ∨ h.val = 0 then 2 else 0,
    Ubar := fun _ _ ↦ 2, Qbar := fun _ _ ↦ 3, Bbar := fun _ _ ↦ 5, BbarIO := fun _ _ ↦ 1 / 2,
    Sbar := fun _ _ ↦ 2, SbarOut := fun _ _ ↦ 1 }

private noncomputable def witnessCoarsePoint :
    CogenCoarsePoint 2 1 baseParams.unitCount 2 1 1 1 1 1 :=
  { y := fun _ ↦ 2, uMax := fun _ ↦ 2,
    xbar := fun j i _ k ↦
      if (i.val = 0 ∧ k.val = 0) ∨ (j = .chp ∧ i.val = 1 ∧ k.val = 1) then 1 else 0,
    pbar := fun j i _ k _ ↦
      if (i.val = 0 ∧ k.val = 0) ∨ (j = .chp ∧ i.val = 1 ∧ k.val = 1) then 1 else 0,
    ubar := fun _ _ ↦ 1, bbar := fun _ _ ↦ 1, sbar := fun _ _ ↦ 1, qbar := fun _ _ ↦ 1 }

private noncomputable def objCounterPoint :
    CogenCoarsePoint 2 1 objCounterParams.unitCount 2 1 1 1 1 1 := witnessCoarsePoint

private lemma witnessProfiles_isValid :
    witnessProfiles.IsValid baseParams.minPower baseParams.maxPower baseParams.battLoss := by
  rw [CogenProfiles.isValid_iff]
  refine ⟨fun _ _ ↦ isBinaryVec_iff.mpr fun _ ↦ by
      simp only [witnessProfiles]; split_ifs; exacts [isBinary_one, isBinary_zero],
    ⟨fun _ _ _ _ ↦ by simp only [witnessProfiles]; split_ifs <;> norm_num,
      fun _ _ ↦ by norm_num [witnessProfiles], fun _ _ ↦ by norm_num [witnessProfiles],
      fun _ _ ↦ by norm_num [witnessProfiles], fun _ _ ↦ by norm_num [witnessProfiles],
      fun _ _ ↦ by norm_num [witnessProfiles]⟩,
    fun j _ _ _ ↦ by
      cases j <;> simp only [baseParams, witnessProfiles] <;> split_ifs <;> norm_num,
    fun _ _ ↦ by norm_num [witnessProfiles],
    fun _ _ _ ↦ by norm_num [baseParams, witnessProfiles]⟩

private lemma witnessCoarsePoint_isSemiCoarse :
    IsSemiCoarseCogenFeasible baseParams (fun _ ↦ Finset.univ)
      witnessProfiles witnessCoarsePoint := by
  refine ⟨fun j ↦ by cases j <;> simp [baseParams, witnessCoarsePoint], fun d h ↦ ?_,
    ⟨fun _ _ _ _ ↦ by
        simp only [witnessCoarsePoint]; split_ifs; exacts [isBinary_one, isBinary_zero],
      fun j ⟨i, hi⟩ _ ↦ ?_⟩,
    fun j d h ↦ ?_, fun j ⟨i, hi⟩ hi2 _ h ↦ ?_,
    ⟨fun _ _ _ _ _ ↦ by simp only [witnessCoarsePoint]; split_ifs <;> norm_num,
      fun _ _ _ _ ↦ by simp [witnessCoarsePoint], fun j ⟨i, hi⟩ _ ↦ ?_⟩,
    ⟨fun _ ↦ by norm_num [witnessCoarsePoint],
      fun _ _ _ _ ↦ by simp [witnessProfiles, witnessCoarsePoint]⟩,
    fun _ _ _ ↦ by norm_num [baseParams, witnessProfiles, witnessCoarsePoint],
    fun _ _ ↦ by simp [witnessProfiles, witnessCoarsePoint],
    fun _ _ ↦ by norm_num [baseParams, witnessProfiles, witnessCoarsePoint],
    fun _ _ ↦ by norm_num [DbarQ_apply, baseParams, witnessProfiles, witnessCoarsePoint],
    ⟨fun d hd h ↦ ?_, fun d h hh ↦ ?_⟩, fun _ _ ↦ by simp [witnessProfiles, witnessCoarsePoint],
    fun _ _ ↦ by norm_num [baseParams, witnessProfiles, witnessCoarsePoint],
    fun _ _ ↦ by norm_num [baseParams, witnessProfiles, witnessCoarsePoint],
    ⟨fun _ _ ↦ by simp [witnessCoarsePoint], fun _ _ ↦ by simp [witnessCoarsePoint],
      fun _ _ ↦ by simp [witnessCoarsePoint], fun _ _ ↦ by simp [witnessCoarsePoint]⟩,
    ⟨fun _ ↦ by simp [witnessCoarsePoint], fun _ ↦ by simp [witnessCoarsePoint],
      fun _ ↦ by simp [witnessCoarsePoint], fun _ ↦ by simp [witnessCoarsePoint]⟩⟩
  · rw [sum_genTech, sum_base_units, sum_base_units]; fin_cases h <;>
      simp [Fin.sum_univ_two, DbarP_apply, baseParams, witnessProfiles, witnessCoarsePoint] <;>
      norm_num
  · have hi2 : i < 2 := by cases j <;> simpa [baseParams] using hi
    rw [Fin.sum_univ_two]; cases j <;> obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [witnessCoarsePoint]
  · rw [sum_base_units, Fin.sum_univ_two, Fin.sum_univ_two]
    cases j <;> fin_cases h <;> simp [witnessProfiles, witnessCoarsePoint]; norm_num
  · have hi1 : i = 0 := by cases j <;> simp [baseParams] at hi2 <;> omega
    subst hi1; rw [Fin.sum_univ_two, Fin.sum_univ_two]
    cases j <;> fin_cases h <;> simp [witnessProfiles, witnessCoarsePoint]
  · have hi2 : i < 2 := by cases j <;> simpa [baseParams] using hi
    rw [Fin.sum_univ_two]; cases j <;> obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [witnessCoarsePoint]
  · rw [sum_base_units]; fin_cases h <;> simp [Fin.sum_univ_two, Matrix.sub_mulVec,
      Matrix.smul_mulVec, baseParams, witnessProfiles, witnessCoarsePoint] <;> norm_num
  · obtain rfl : h = 0 := Fin.ext (by omega); rw [sum_base_units]
    simp [Fin.sum_univ_two, Matrix.sub_mulVec, Matrix.smul_mulVec,
      baseParams, witnessProfiles, witnessCoarsePoint]; norm_num

/-- Non-degenerate counterexample to the verbatim displayed coarsened objective
`literalCogenCoarseObj` (`SemiCoarseModel.tex:5-10`, `CoarseModel.tex:5-10`): omitting the hourly
gas and electricity price weights ($G_t = 2$, $P_t = 3$) and repeating the inner day sum `∑ d'` on
the switching, boiler heat, and utility electricity terms yields `literalCogenCoarseObj P Φ pt`
strictly greater than both `cogenCoarseObj P Φ pt` and `P.obj (liftFullPoint Φ pt)` on a valid
jointly feasible instance (`Φ.IsValid`, `IsSemiCoarseCogenFeasible`, `IsCoarseCogenFeasible`, and
`P.IsFeasible (liftFullPoint Φ pt)`). -/
theorem exists_counterexample_literal_cogenCoarseObj :
    ∃ (P : FullParams (2 * 2) 1) (Φ : CogenProfiles 2 2 1 1 1 1 1)
      (pt : CogenCoarsePoint 2 1 P.unitCount 2 1 1 1 1 1),
      ((∀ j : Tech, 2 ≤ P.unitCount j ∧ 0 < P.capCost j ∧ 0 < P.thermalCap j) ∧
        0 < P.lifetimeHours ∧ 0 < P.discountFactor ∧ P.discountFactor < 1 ∧ 0 < P.battCap ∧
        0 < P.battLoss ∧ P.battLoss < 1 ∧ 0 < P.heatLoss ∧ P.heatLoss < 1 ∧
        (∀ j : GenTech, 0 < P.omCost j ∧ 0 < P.switchCost j ∧ 0 < P.minPower j ∧
          P.minPower j < P.maxPower j ∧ 0 < P.powerEff j ∧ 0 < P.thermalEff j) ∧
        (∀ t, 0 < P.elecPrice t ∧ 0 < P.gasPrice t ∧ 0 < P.powerDemand t ∧ 0 < P.heatDemand t) ∧
        (∀ m, 0 < P.peakPrice m) ∧ P.monthHours = fun _ ↦ Finset.univ) ∧
      Φ.IsValid P.minPower P.maxPower P.battLoss ∧
      IsSemiCoarseCogenFeasible P (fun _ ↦ Finset.univ) Φ pt ∧
      IsCoarseCogenFeasible P (fun _ ↦ Finset.univ) Φ pt ∧
      P.IsFeasible (liftFullPoint Φ pt) ∧
      cogenCoarseObj P Φ pt < literalCogenCoarseObj P Φ pt ∧
      P.obj (liftFullPoint Φ pt) < literalCogenCoarseObj P Φ pt ∧
      literalCogenCoarseObj P Φ pt ≠ cogenCoarseObj P Φ pt := by
  have hVal : witnessProfiles.IsValid objCounterParams.minPower objCounterParams.maxPower
      objCounterParams.battLoss := witnessProfiles_isValid
  have hSemi : IsSemiCoarseCogenFeasible objCounterParams (fun _ ↦ Finset.univ)
      witnessProfiles objCounterPoint := witnessCoarsePoint_isSemiCoarse
  have hObjLt : objCounterParams.obj (liftFullPoint witnessProfiles objCounterPoint) <
      literalCogenCoarseObj objCounterParams witnessProfiles objCounterPoint := by
    rw [FullParams.obj_apply, sum_hours_eq_sum_days_hours, literalCogenCoarseObj_apply]
    simp only [liftFullPoint_y, liftFullPoint_uMax, add_lt_add_iff_left]
    apply mul_lt_mul_of_pos_left
    · rw [add_lt_add_iff_left]
      have hi1 : intraHour (1 : Fin (2 * 2)) = 1 := rfl
      have hi2 : intraHour (2 : Fin (2 * 2)) = 0 := rfl
      have hi3 : intraHour (3 : Fin (2 * 2)) = 1 := rfl
      simp_rw [sum_genTech, sum_obj_units]
      simp [Fin.sum_univ_two, hi1, hi2, hi3, objCounterParams, baseParams,
        witnessProfiles, objCounterPoint, witnessCoarsePoint]
      norm_num
    · norm_num [objCounterParams, baseParams]
  have hCoarseLe : cogenCoarseObj objCounterParams witnessProfiles objCounterPoint ≤
      objCounterParams.obj (liftFullPoint witnessProfiles objCounterPoint) :=
    cogenCoarseObj_le_obj_liftFullPoint objCounterParams witnessProfiles objCounterPoint
      (by norm_num [objCounterParams, baseParams]) (by norm_num [objCounterParams, baseParams])
      (fun j ↦ by cases j <;> norm_num [objCounterParams]) hSemi.2.2.1.1 hSemi.2.2.1.2
  have hCogenLt : cogenCoarseObj objCounterParams witnessProfiles objCounterPoint <
      literalCogenCoarseObj objCounterParams witnessProfiles objCounterPoint :=
    lt_of_le_of_lt hCoarseLe hObjLt
  refine ⟨objCounterParams, witnessProfiles, objCounterPoint,
    ⟨fun j ↦ by cases j <;> norm_num [objCounterParams, baseParams],
      by norm_num [objCounterParams, baseParams]⟩,
    hVal, hSemi, isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible hSemi,
    isFeasible_liftFullPoint hVal (fun _ _ _ _ ↦ Finset.mem_univ _) hSemi,
    hCogenLt, hObjLt, hCogenLt.ne'⟩

/-- Intended-domain non-vacuity witness on `D = 2` days, `δ = 2` hours/day (`T = 4`), `M = 1`
month, `2` units per technology, and `Ko = 2` on/off profiles: `Φ` is valid, `pt` is feasible for
both the repaired semi-coarse model and the coarse model, `liftFullPoint Φ pt` is feasible for the
full cogeneration MILP, and all technologies plus unit switching are strictly active. -/
theorem exists_nondegenerate_semiCoarse_witness :
    ∃ (P : FullParams (2 * 2) 1) (Φ : CogenProfiles 2 2 1 1 1 1 1)
      (pt : CogenCoarsePoint 2 1 P.unitCount 2 1 1 1 1 1),
      ((∀ j : Tech, 2 ≤ P.unitCount j ∧ 0 < P.capCost j ∧ 0 < P.thermalCap j) ∧
        0 < P.lifetimeHours ∧ 0 < P.discountFactor ∧ P.discountFactor < 1 ∧ 0 < P.battCap ∧
        0 < P.battLoss ∧ P.battLoss < 1 ∧ 0 < P.heatLoss ∧ P.heatLoss < 1 ∧
        (∀ j : GenTech, 0 < P.omCost j ∧ 0 < P.switchCost j ∧ 0 < P.minPower j ∧
          P.minPower j < P.maxPower j ∧ 0 < P.powerEff j ∧ 0 < P.thermalEff j) ∧
        (∀ t, 0 < P.elecPrice t ∧ 0 < P.gasPrice t ∧ 0 < P.powerDemand t ∧ 0 < P.heatDemand t) ∧
        (∀ m, 0 < P.peakPrice m) ∧ P.monthHours = fun _ ↦ Finset.univ) ∧
      Φ.IsValid P.minPower P.maxPower P.battLoss ∧
      IsSemiCoarseCogenFeasible P (fun _ ↦ Finset.univ) Φ pt ∧
      IsCoarseCogenFeasible P (fun _ ↦ Finset.univ) Φ pt ∧
      P.IsFeasible (liftFullPoint Φ pt) ∧
      switchProfile (Φ.Xbar .chp 1) 0 = 1 ∧
      (∃ i, (liftFullPoint Φ pt).w .chp i 0 = 1) ∧
      (∀ j t, 0 < (liftFullPoint Φ pt).pTotal j t) ∧
      (∀ t, 0 < (liftFullPoint Φ pt).b t ∧ 0 < (liftFullPoint Φ pt).s t ∧
        0 < (liftFullPoint Φ pt).sOut t ∧ 0 < (liftFullPoint Φ pt).q t ∧
        0 < (liftFullPoint Φ pt).u t) := by
  refine ⟨baseParams, witnessProfiles, witnessCoarsePoint, baseParams_props,
    witnessProfiles_isValid, witnessCoarsePoint_isSemiCoarse,
    isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible witnessCoarsePoint_isSemiCoarse,
    isFeasible_liftFullPoint witnessProfiles_isValid (fun _ _ _ _ ↦ Finset.mem_univ _)
      witnessCoarsePoint_isSemiCoarse,
    by simp [switchProfile_apply, witnessProfiles], ⟨⟨1, by simp [baseParams]⟩, ?_⟩,
    fun j t ↦ ?_, fun _ ↦ by simp [witnessProfiles, witnessCoarsePoint]⟩
  · rw [liftFullPoint_w]; split_ifs with ht
    · rw [liftFullPoint_x, liftFullPoint_x, Fin.sum_univ_two, Fin.sum_univ_two]
      have h1 : (⟨(0 : Fin (2 * 2)).val + 1, ht⟩ : Fin (2 * 2)) = 1 := rfl
      have hi1 : intraHour (1 : Fin (2 * 2)) = 1 := rfl
      have hi0 : intraHour (0 : Fin (2 * 2)) = 0 := rfl
      rw [h1, hi1, hi0]; simp [witnessProfiles, witnessCoarsePoint]
    · exact absurd (by decide : (0 : Fin (2 * 2)).val + 1 < 2 * 2) ht
  · rw [FullPoint.pTotal_apply, sum_base_units, liftFullPoint_pUnit, liftFullPoint_pUnit,
      Fin.sum_univ_two, Fin.sum_univ_two]
    cases j <;> simp [witnessProfiles, witnessCoarsePoint]; split_ifs <;> norm_num

end DiscrepancyCounterexamplesAndWitnesses

end Cogeneration

end Papers.arxiv_1504_04589
