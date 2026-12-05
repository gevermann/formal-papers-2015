module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Tim Ophelders, Bettina
   Speckmann, "Computing the Similarity Between Moving Curves", arXiv:1507.03819v1,
   https://arxiv.org/abs/1507.03819v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_03819.SyncConstExact

/-!
# Synchronous Constant Critical Values and DP Invariance

This module formalizes the three critical-value types (a), (b), and (c) of Section 3.1
(`sec:paramConst`, `main.tex:339–349`) of Buchin–Ophelders–Speckmann (`arXiv:1507.03819`):

* `horizEdgeMin`, `vertEdgeMin`, `horizLeft`, `horizRight`, `vertLeft`, `vertRight`: exact edge
  threshold minima and monotone sublevel endpoint functions for every integer layer `t`.
* `IsSyncConstCritical`: the predicate capturing critical values of types (a), (b), and (c).
* `syncConstDecide_const_on_open`: if an open interval `(lo, hi)` contains no critical value,
  then `syncConstDecideTimeM` is constant on `(lo, hi)`.
* `syncConstFrechetDist_isCritical`: the exact synchronous constant Fréchet distance is always a
  critical value of type (a), (b), or (c).

## Main definitions

* `horizEdgeMin`, `vertEdgeMin`: minimum distance along a horizontal or vertical grid edge at
  layer `t`.
* `horizLeft`, `horizRight`, `vertLeft`, `vertRight`: left and right sublevel endpoints as
  functions of `ε`.
* `IsSyncConstCritical`: critical values of types (a), (b), and (c) (`main.tex:339–343`).

## Main results

* `syncConstDecide_const_on_open`: invariance of the decision algorithm on crossing-free open
  intervals, powering Cole's parametric search in `ParametricSearch.lean`.
* `syncConstFrechetDist_isCritical`: `IsSyncConstCritical A B (syncConstFrechetDist A B)`.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 3.1 (`sec:paramConst`).
-/

public section

namespace Papers.arxiv_1507_03819

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Generic Convex Sublevel Endpoint Analysis on a Closed Interval `[a, b]` -/

/-- Sublevel set `{x ∈ [a, b] | d x ≤ ε}`. -/
private def sublevel (d : ℝ → ℝ) (a b ε : ℝ) : Set ℝ :=
  {x : ℝ | x ∈ Set.Icc a b ∧ d x ≤ ε}

/-- Convexity hypothesis on `[a, b]` for a real-valued function `d`. -/
private def ConvexOnIcc (d : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b, ∀ u v : ℝ,
    0 ≤ u → 0 ≤ v → u + v = 1 → d (u * x₁ + v * x₂) ≤ u * d x₁ + v * d x₂

private theorem sublevel_isClosed {d : ℝ → ℝ} (hcont : Continuous d) (a b ε : ℝ) :
    IsClosed (sublevel d a b ε) :=
  isClosed_Icc.inter (isClosed_Iic.preimage hcont)

private theorem sublevel_convex {d : ℝ → ℝ} {a b : ℝ} (hconv : ConvexOnIcc d a b) (ε : ℝ) :
    Convex ℝ (sublevel d a b ε) := by
  intro x₁ h₁ x₂ h₂ u v hu hv huv
  simp only [sublevel, Set.mem_ofPred_eq, smul_eq_mul] at h₁ h₂ ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · calc a = u * a + v * a := by linear_combination -a * huv
      _ ≤ u * x₁ + v * x₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.1.1 hu) (mul_le_mul_of_nonneg_left h₂.1.1 hv)
  · calc u * x₁ + v * x₂ ≤ u * b + v * b :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.1.2 hu) (mul_le_mul_of_nonneg_left h₂.1.2 hv)
      _ = b := by linear_combination b * huv
  · calc d (u * x₁ + v * x₂) ≤ u * d x₁ + v * d x₂ := hconv x₁ h₁.1 x₂ h₂.1 u v hu hv huv
      _ ≤ u * ε + v * ε :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.2 hu) (mul_le_mul_of_nonneg_left h₂.2 hv)
      _ = ε := by rw [← add_mul, huv, one_mul]

private theorem sublevel_nonempty_iff {d : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hcont : Continuous d) (hnn : ∀ x, 0 ≤ d x) :
    (sublevel d a b ε).Nonempty ↔ sInf (d '' Set.Icc a b) ≤ ε := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  have heq : sInf (d '' Set.Icc a b) = d x₀ := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hnn x⟩ ⟨x₀, hx₀, rfl⟩
    · exact le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx)
  rw [heq]
  exact ⟨fun ⟨x, hx, hle⟩ => (hmin hx).trans hle, fun hle => ⟨x₀, hx₀, hle⟩⟩

private theorem sublevel_eq_Icc {d : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hcont : Continuous d) (hconv : ConvexOnIcc d a b) (hnn : ∀ x, 0 ≤ d x)
    (hε : sInf (d '' Set.Icc a b) ≤ ε) :
    sublevel d a b ε = Set.Icc (sInf (sublevel d a b ε)) (sSup (sublevel d a b ε)) :=
  ClosedIccOpt.convex_closed_bdd_eq_Icc (sublevel_convex hconv ε) (sublevel_isClosed hcont a b ε)
    ⟨a, fun _ hx => hx.1.1⟩ ⟨b, fun _ hx => hx.1.2⟩
    ((sublevel_nonempty_iff hab hcont hnn).mpr hε)

private theorem sInf_sublevel_mem {d : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hcont : Continuous d) (hnn : ∀ x, 0 ≤ d x)
    (hε : sInf (d '' Set.Icc a b) ≤ ε) :
    sInf (sublevel d a b ε) ∈ sublevel d a b ε :=
  (sublevel_isClosed hcont a b ε).csInf_mem ((sublevel_nonempty_iff hab hcont hnn).mpr hε)
    ⟨a, fun _ hx => hx.1.1⟩

private theorem sSup_sublevel_mem {d : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hcont : Continuous d) (hnn : ∀ x, 0 ≤ d x)
    (hε : sInf (d '' Set.Icc a b) ≤ ε) :
    sSup (sublevel d a b ε) ∈ sublevel d a b ε :=
  (sublevel_isClosed hcont a b ε).csSup_mem ((sublevel_nonempty_iff hab hcont hnn).mpr hε)
    ⟨b, fun _ hx => hx.1.2⟩

/-- If `L₁(ε) < R₂(ε)` strictly and both minima lie strictly below `ε` (witnessed by `εm < ε`),
then there exists `ε' < ε` where `L₁(ε') < R₂(ε')` still holds strictly. -/
private theorem exists_strict_lt_of_left_lt_right {d₁ d₂ : ℝ → ℝ} {a b ε εm : ℝ}
    (hab : a ≤ b) (hcont₁ : Continuous d₁) (hcont₂ : Continuous d₂)
    (hconv₁ : ConvexOnIcc d₁ a b) (hconv₂ : ConvexOnIcc d₂ a b)
    (hnn₁ : ∀ x, 0 ≤ d₁ x) (hnn₂ : ∀ x, 0 ≤ d₂ x)
    (hm₁ : sInf (d₁ '' Set.Icc a b) ≤ εm) (hm₂ : sInf (d₂ '' Set.Icc a b) ≤ εm)
    (hεm : εm < ε) (hstrict : sInf (sublevel d₁ a b ε) < sSup (sublevel d₂ a b ε)) :
    ∃ ε' : ℝ, εm ≤ ε' ∧ ε' < ε ∧ sInf (sublevel d₁ a b ε') < sSup (sublevel d₂ a b ε') := by
  obtain ⟨xm₁, hxm₁, hdm₁⟩ := (sublevel_nonempty_iff hab hcont₁ hnn₁).mpr hm₁
  obtain ⟨xm₂, hxm₂, hdm₂⟩ := (sublevel_nonempty_iff hab hcont₂ hnn₂).mpr hm₂
  have hL_in := sInf_sublevel_mem hab hcont₁ hnn₁ (hm₁.trans hεm.le)
  have hR_in := sSup_sublevel_mem hab hcont₂ hnn₂ (hm₂.trans hεm.le)
  set L := sInf (sublevel d₁ a b ε)
  set R := sSup (sublevel d₂ a b ε)
  set gap := R - L
  have hgap : 0 < gap := sub_pos.mpr hstrict
  set W := max 1 (b - a)
  have hW : 0 < W := lt_of_lt_of_le one_pos (le_max_left _ _)
  set θ := min (1 / 2) (gap / (4 * W))
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθW : θ * W ≤ gap / 4 := by
    calc θ * W ≤ (gap / (4 * W)) * W := mul_le_mul_of_nonneg_right (min_le_right _ _) hW.le
      _ = gap / 4 := by field_simp [hW.ne']
  set x₁ := (1 - θ) * L + θ * xm₁
  set x₂ := (1 - θ) * R + θ * xm₂
  have hx₁_lt_x₂ : x₁ < x₂ := by
    have hba : b - a ≤ W := le_max_right _ _
    have hdiff₁ : xm₁ - L ≤ W := by linarith [hxm₁.2, hL_in.1.1]
    have hdiff₂ : R - xm₂ ≤ W := by linarith [hR_in.1.2, hxm₂.1]
    nlinarith
  set ε' := (1 - θ) * ε + θ * εm
  refine ⟨ε', by nlinarith, by nlinarith, ?_⟩
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hx₁_in : x₁ ∈ sublevel d₁ a b ε' := by
    refine ⟨⟨by nlinarith [hL_in.1.1, hxm₁.1], by nlinarith [hL_in.1.2, hxm₁.2]⟩, ?_⟩
    calc d₁ x₁ ≤ (1 - θ) * d₁ L + θ * d₁ xm₁ :=
          hconv₁ L hL_in.1 xm₁ hxm₁ (1 - θ) θ h1θ hθ0.le (by ring)
      _ ≤ (1 - θ) * ε + θ * εm := by
          gcongr
          exact hL_in.2
  have hx₂_in : x₂ ∈ sublevel d₂ a b ε' := by
    refine ⟨⟨by nlinarith [hR_in.1.1, hxm₂.1], by nlinarith [hR_in.1.2, hxm₂.2]⟩, ?_⟩
    calc d₂ x₂ ≤ (1 - θ) * d₂ R + θ * d₂ xm₂ :=
          hconv₂ R hR_in.1 xm₂ hxm₂ (1 - θ) θ h1θ hθ0.le (by ring)
      _ ≤ (1 - θ) * ε + θ * εm := by
          gcongr
          exact hR_in.2
  have h1 : sInf (sublevel d₁ a b ε') ≤ x₁ := csInf_le ⟨a, fun _ hz => hz.1.1⟩ hx₁_in
  have h2 : x₂ ≤ sSup (sublevel d₂ a b ε') := le_csSup ⟨b, fun _ hz => hz.1.2⟩ hx₂_in
  linarith

/-- Generic right-continuity of `L₁(ε) ≤ R₂(ε)` along `epsSeq ε₀`: if
`L₁(epsSeq ε₀ k) ≤ R₂(epsSeq ε₀ k)` for all `k` and both minima are `≤ ε₀`, then
`L₁(ε₀) ≤ R₂(ε₀)`. -/
private theorem sublevel_LR_right_cont {d₁ d₂ : ℝ → ℝ} {a b ε₀ : ℝ}
    (hab : a ≤ b) (hcont₁ : Continuous d₁) (hcont₂ : Continuous d₂)
    (hnn₁ : ∀ x, 0 ≤ d₁ x) (hnn₂ : ∀ x, 0 ≤ d₂ x)
    (hm₁ : sInf (d₁ '' Set.Icc a b) ≤ ε₀) (hm₂ : sInf (d₂ '' Set.Icc a b) ≤ ε₀)
    (hall : ∀ k : ℕ, sInf (sublevel d₁ a b (epsSeq ε₀ k)) ≤
      sSup (sublevel d₂ a b (epsSeq ε₀ k))) :
    sInf (sublevel d₁ a b ε₀) ≤ sSup (sublevel d₂ a b ε₀) := by
  have heps_ge : ∀ k : ℕ, ε₀ ≤ epsSeq ε₀ k := fun k => (lt_epsSeq ε₀ k).le
  have hne_box : ∀ k : ℕ,
      (Set.Icc (sInf (sublevel d₁ a b (epsSeq ε₀ k)))
        (sSup (sublevel d₂ a b (epsSeq ε₀ k)))).Nonempty := fun k => ⟨_, le_rfl, hall k⟩
  have hbox_anti : ∀ k : ℕ,
      Set.Icc (sInf (sublevel d₁ a b (epsSeq ε₀ (k + 1))))
        (sSup (sublevel d₂ a b (epsSeq ε₀ (k + 1)))) ⊆
      Set.Icc (sInf (sublevel d₁ a b (epsSeq ε₀ k)))
        (sSup (sublevel d₂ a b (epsSeq ε₀ k))) := fun k x hx => by
    have hstep := epsSeq_antitone ε₀ (Nat.le_succ k)
    have hLle : sInf (sublevel d₁ a b (epsSeq ε₀ k)) ≤
        sInf (sublevel d₁ a b (epsSeq ε₀ (k + 1))) :=
      csInf_le_csInf ⟨a, fun _ hz => hz.1.1⟩
        ((sublevel_nonempty_iff hab hcont₁ hnn₁).mpr (hm₁.trans (heps_ge (k + 1))))
        fun z ⟨hz, hn⟩ => ⟨hz, hn.trans hstep⟩
    have hRle : sSup (sublevel d₂ a b (epsSeq ε₀ (k + 1))) ≤
        sSup (sublevel d₂ a b (epsSeq ε₀ k)) :=
      csSup_le_csSup ⟨b, fun _ hz => hz.1.2⟩
        ((sublevel_nonempty_iff hab hcont₂ hnn₂).mpr (hm₂.trans (heps_ge (k + 1))))
        fun z ⟨hz, hn⟩ => ⟨hz, hn.trans hstep⟩
    exact ⟨hLle.trans hx.1, hx.2.trans hRle⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => Set.Icc (sInf (sublevel d₁ a b (epsSeq ε₀ k)))
      (sSup (sublevel d₂ a b (epsSeq ε₀ k))))
    hbox_anti hne_box isCompact_Icc (fun _ => isClosed_Icc)
  have hx_ge : sInf (sublevel d₁ a b ε₀) ≤ x := by
    have hneL : ∀ k, (sublevel d₁ a b (epsSeq ε₀ k) ∩ Set.Iic x).Nonempty := fun k =>
      ⟨_, sInf_sublevel_mem hab hcont₁ hnn₁ (hm₁.trans (heps_ge k)),
        (Set.mem_iInter.mp hx k).1⟩
    have hcomp0 : IsCompact (sublevel d₁ a b (epsSeq ε₀ 0) ∩ Set.Iic x) :=
      (isCompact_Icc.of_isClosed_subset (sublevel_isClosed hcont₁ a b _)
        fun _ hz => hz.1).inter_right isClosed_Iic
    obtain ⟨x₁, hx₁⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => sublevel d₁ a b (epsSeq ε₀ k) ∩ Set.Iic x)
      (fun k z ⟨⟨hz, hn⟩, hzx⟩ => ⟨⟨hz, hn.trans (epsSeq_antitone ε₀ (Nat.le_succ k))⟩, hzx⟩)
      hneL hcomp0 (fun k => (sublevel_isClosed hcont₁ a b _).inter isClosed_Iic)
    have hx₁_in : x₁ ∈ sublevel d₁ a b ε₀ :=
      ⟨(Set.mem_iInter.mp hx₁ 0).1.1,
        le_iff_forall_epsSeq.mpr fun k => (Set.mem_iInter.mp hx₁ k).1.2⟩
    exact (csInf_le (s := sublevel d₁ a b ε₀) ⟨a, fun _ hz => hz.1.1⟩ hx₁_in).trans
      (Set.mem_iInter.mp hx₁ 0).2
  have hx_le : x ≤ sSup (sublevel d₂ a b ε₀) := by
    have hneR : ∀ k, (sublevel d₂ a b (epsSeq ε₀ k) ∩ Set.Ici x).Nonempty := fun k =>
      ⟨_, sSup_sublevel_mem hab hcont₂ hnn₂ (hm₂.trans (heps_ge k)),
        (Set.mem_iInter.mp hx k).2⟩
    have hcomp0 : IsCompact (sublevel d₂ a b (epsSeq ε₀ 0) ∩ Set.Ici x) :=
      (isCompact_Icc.of_isClosed_subset (sublevel_isClosed hcont₂ a b _)
        fun _ hz => hz.1).inter_right isClosed_Ici
    obtain ⟨x₂, hx₂⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => sublevel d₂ a b (epsSeq ε₀ k) ∩ Set.Ici x)
      (fun k z ⟨⟨hz, hn⟩, hzx⟩ => ⟨⟨hz, hn.trans (epsSeq_antitone ε₀ (Nat.le_succ k))⟩, hzx⟩)
      hneR hcomp0 (fun k => (sublevel_isClosed hcont₂ a b _).inter isClosed_Ici)
    have hx₂_in : x₂ ∈ sublevel d₂ a b ε₀ :=
      ⟨(Set.mem_iInter.mp hx₂ 0).1.1,
        le_iff_forall_epsSeq.mpr fun k => (Set.mem_iInter.mp hx₂ k).1.2⟩
    exact le_trans (Set.mem_iInter.mp hx₂ 0).2 (le_csSup ⟨b, fun _ hz => hz.1.2⟩ hx₂_in)
  exact hx_ge.trans hx_le

/-- Generic endpoint-ordering invariance: if no minimum and no alignment `L₁(ε₀) = R₂(ε₀)` occurs
in `(lo, hi)`, then `L₁(εs) ≤ R₂(εs)` implies `L₁(ε_) ≤ R₂(ε_)` for `lo < ε_ < εs < hi`. -/
private theorem sublevel_LR_invariance {d₁ d₂ : ℝ → ℝ} {a b lo hi ε_ εs : ℝ}
    (hab : a ≤ b) (hcont₁ : Continuous d₁) (hcont₂ : Continuous d₂)
    (hconv₁ : ConvexOnIcc d₁ a b) (hconv₂ : ConvexOnIcc d₂ a b)
    (hnn₁ : ∀ x, 0 ≤ d₁ x) (hnn₂ : ∀ x, 0 ≤ d₂ x)
    (hlo : lo < ε_) (hmid : ε_ < εs) (hhi : εs < hi)
    (hm₁ : sInf (d₁ '' Set.Icc a b) ≤ ε_) (hm₂ : sInf (d₂ '' Set.Icc a b) ≤ ε_)
    (hle : sInf (sublevel d₁ a b εs) ≤ sSup (sublevel d₂ a b εs))
    (hno : ∀ ε₀ ∈ Set.Ioo lo hi,
      sInf (d₁ '' Set.Icc a b) ≠ ε₀ ∧ sInf (d₂ '' Set.Icc a b) ≠ ε₀ ∧
      ¬(sInf (d₁ '' Set.Icc a b) ≤ ε₀ ∧ sInf (d₂ '' Set.Icc a b) ≤ ε₀ ∧
        sInf (sublevel d₁ a b ε₀) = sSup (sublevel d₂ a b ε₀))) :
    sInf (sublevel d₁ a b ε_) ≤ sSup (sublevel d₂ a b ε_) := by
  by_contra hgt; push Not at hgt
  set S := {ε ∈ Set.Icc ε_ εs | sInf (sublevel d₁ a b ε) ≤ sSup (sublevel d₂ a b ε)}
  have hS_ne : S.Nonempty := ⟨εs, ⟨hmid.le, le_rfl⟩, hle⟩
  have hS_bdd : BddBelow S := ⟨ε_, fun _ hx => hx.1.1⟩
  set ε₀ := sInf S
  have hε₀_ge : ε_ ≤ ε₀ := le_csInf hS_ne fun _ hx => hx.1.1
  have hε₀_le : ε₀ ≤ εs := csInf_le hS_bdd ⟨⟨hmid.le, le_rfl⟩, hle⟩
  have hε₀_mem : ε₀ ∈ Set.Ioo lo hi := ⟨lt_of_lt_of_le hlo hε₀_ge, lt_of_le_of_lt hε₀_le hhi⟩
  have hm₁_0 : sInf (d₁ '' Set.Icc a b) ≤ ε₀ := hm₁.trans hε₀_ge
  have hm₂_0 : sInf (d₂ '' Set.Icc a b) ≤ ε₀ := hm₂.trans hε₀_ge
  have hL_le_R : sInf (sublevel d₁ a b ε₀) ≤ sSup (sublevel d₂ a b ε₀) := by
    refine sublevel_LR_right_cont hab hcont₁ hcont₂ hnn₁ hnn₂ hm₁_0 hm₂_0 fun k => ?_
    obtain ⟨εk, ⟨⟨hge, _⟩, hkLR⟩, hklt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_epsSeq ε₀ k)
    have hLk : sInf (sublevel d₁ a b (epsSeq ε₀ k)) ≤ sInf (sublevel d₁ a b εk) :=
      csInf_le_csInf ⟨a, fun _ hz => hz.1.1⟩
        ((sublevel_nonempty_iff hab hcont₁ hnn₁).mpr (hm₁.trans hge))
        fun z ⟨hz, hn⟩ => ⟨hz, hn.trans hklt.le⟩
    have hRk : sSup (sublevel d₂ a b εk) ≤ sSup (sublevel d₂ a b (epsSeq ε₀ k)) :=
      csSup_le_csSup ⟨b, fun _ hz => hz.1.2⟩
        ((sublevel_nonempty_iff hab hcont₂ hnn₂).mpr (hm₂.trans hge))
        fun z ⟨hz, hn⟩ => ⟨hz, hn.trans hklt.le⟩
    exact hLk.trans (hkLR.trans hRk)
  have hε_lt_ε₀ : ε_ < ε₀ := lt_of_le_of_ne hε₀_ge fun heq => by rw [← heq] at hL_le_R; linarith
  have hL_eq_R : sInf (sublevel d₁ a b ε₀) = sSup (sublevel d₂ a b ε₀) := by
    refine le_antisymm hL_le_R ?_
    by_contra hstrict; push Not at hstrict
    have hno₀ := hno ε₀ hε₀_mem
    have hm₁_lt : sInf (d₁ '' Set.Icc a b) < ε₀ := lt_of_le_of_ne hm₁_0 hno₀.1
    have hm₂_lt : sInf (d₂ '' Set.Icc a b) < ε₀ := lt_of_le_of_ne hm₂_0 hno₀.2.1
    set εm := max ε_ (max (sInf (d₁ '' Set.Icc a b)) (sInf (d₂ '' Set.Icc a b)))
    have hεm_lt : εm < ε₀ := max_lt hε_lt_ε₀ (max_lt hm₁_lt hm₂_lt)
    obtain ⟨ε', hε'ge, hε'lt, hε'LR⟩ := exists_strict_lt_of_left_lt_right hab hcont₁ hcont₂
      hconv₁ hconv₂ hnn₁ hnn₂ (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)) hεm_lt hstrict
    have hε'_in : ε' ∈ S := ⟨⟨(le_max_left _ _).trans hε'ge, hε'lt.le.trans hε₀_le⟩, hε'LR.le⟩
    exact absurd (csInf_le hS_bdd hε'_in) (not_le.mpr hε'lt)
  exact (hno ε₀ hε₀_mem).2.2 ⟨hm₁_0, hm₂_0, hL_eq_R⟩

/-- Generic closedness of `{ε | m₁ ≤ ε ∧ m₂ ≤ ε ∧ L₁(ε) = R₂(ε)}`. -/
private theorem sublevel_LR_isClosed {d₁ d₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont₁ : Continuous d₁) (hcont₂ : Continuous d₂)
    (hconv₁ : ConvexOnIcc d₁ a b) (hconv₂ : ConvexOnIcc d₂ a b)
    (hnn₁ : ∀ x, 0 ≤ d₁ x) (hnn₂ : ∀ x, 0 ≤ d₂ x) :
    IsClosed {ε : ℝ | sInf (d₁ '' Set.Icc a b) ≤ ε ∧ sInf (d₂ '' Set.Icc a b) ≤ ε ∧
      sInf (sublevel d₁ a b ε) = sSup (sublevel d₂ a b ε)} := by
  set Z := {ε : ℝ | sInf (d₁ '' Set.Icc a b) ≤ ε ∧ sInf (d₂ '' Set.Icc a b) ≤ ε ∧
    sInf (sublevel d₁ a b ε) = sSup (sublevel d₂ a b ε)}
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro ε hε
  rw [Metric.mem_closure_iff] at hε
  have hm₁ : sInf (d₁ '' Set.Icc a b) ≤ ε := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨e, he, hdist⟩ := hε δ hδ
    rw [Real.dist_eq] at hdist; linarith [he.1, (abs_lt.mp hdist).1]
  have hm₂ : sInf (d₂ '' Set.Icc a b) ≤ ε := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨e, he, hdist⟩ := hε δ hδ
    rw [Real.dist_eq] at hdist; linarith [he.2.1, (abs_lt.mp hdist).1]
  refine ⟨hm₁, hm₂, ?_⟩
  by_cases habove : ∀ δ > 0, ∃ e ∈ Z, ε ≤ e ∧ e < ε + δ
  · have hRL : sSup (sublevel d₂ a b ε) ≤ sInf (sublevel d₁ a b ε) := by
      obtain ⟨e, he, hge, _⟩ := habove 1 one_pos
      have hLe : sInf (sublevel d₁ a b e) ≤ sInf (sublevel d₁ a b ε) :=
        csInf_le_csInf ⟨a, fun _ hz => hz.1.1⟩ ((sublevel_nonempty_iff hab hcont₁ hnn₁).mpr hm₁)
          fun z ⟨hz, hn⟩ => ⟨hz, hn.trans hge⟩
      have hRe : sSup (sublevel d₂ a b ε) ≤ sSup (sublevel d₂ a b e) :=
        csSup_le_csSup ⟨b, fun _ hz => hz.1.2⟩ ((sublevel_nonempty_iff hab hcont₂ hnn₂).mpr hm₂)
          fun z ⟨hz, hn⟩ => ⟨hz, hn.trans hge⟩
      linarith [he.2.2]
    have hLR : sInf (sublevel d₁ a b ε) ≤ sSup (sublevel d₂ a b ε) := by
      refine sublevel_LR_right_cont hab hcont₁ hcont₂ hnn₁ hnn₂ hm₁ hm₂ fun k => ?_
      obtain ⟨e, he, _, hlt⟩ := habove (1 / ((k : ℝ) + 1)) (by positivity)
      have he_le : e ≤ epsSeq ε k := by rw [epsSeq_eq]; exact hlt.le
      have hLe : sInf (sublevel d₁ a b (epsSeq ε k)) ≤ sInf (sublevel d₁ a b e) :=
        csInf_le_csInf ⟨a, fun _ hz => hz.1.1⟩ ((sublevel_nonempty_iff hab hcont₁ hnn₁).mpr he.1)
          fun z ⟨hz, hn⟩ => ⟨hz, hn.trans he_le⟩
      have hRe : sSup (sublevel d₂ a b e) ≤ sSup (sublevel d₂ a b (epsSeq ε k)) :=
        csSup_le_csSup ⟨b, fun _ hz => hz.1.2⟩ ((sublevel_nonempty_iff hab hcont₂ hnn₂).mpr he.2.1)
          fun z ⟨hz, hn⟩ => ⟨hz, hn.trans he_le⟩
      linarith [he.2.2]
    exact le_antisymm hLR hRL
  · push Not at habove
    obtain ⟨δ₀, hδ₀, hno_above⟩ := habove
    have hbelow : ∀ δ > 0, ∃ e ∈ Z, e < ε ∧ ε - δ < e := fun δ hδ => by
      obtain ⟨e, he, hdist⟩ := hε (min δ δ₀) (lt_min hδ hδ₀)
      rw [Real.dist_eq, abs_lt] at hdist
      have hlt : e < ε := by
        by_contra hge; push Not at hge
        have hge2 := hno_above e he hge
        linarith [min_le_right δ δ₀]
      exact ⟨e, he, hlt, by linarith [min_le_left δ δ₀]⟩
    obtain ⟨e₀, he₀, he₀_lt, _⟩ := hbelow 1 one_pos
    have hLR : sInf (sublevel d₁ a b ε) ≤ sSup (sublevel d₂ a b ε) := by
      have hLe : sInf (sublevel d₁ a b ε) ≤ sInf (sublevel d₁ a b e₀) :=
        csInf_le_csInf ⟨a, fun _ hz => hz.1.1⟩ ((sublevel_nonempty_iff hab hcont₁ hnn₁).mpr he₀.1)
          fun z ⟨hz, hn⟩ => ⟨hz, hn.trans he₀_lt.le⟩
      have hRe : sSup (sublevel d₂ a b e₀) ≤ sSup (sublevel d₂ a b ε) :=
        csSup_le_csSup ⟨b, fun _ hz => hz.1.2⟩ ((sublevel_nonempty_iff hab hcont₂ hnn₂).mpr he₀.2.1)
          fun z ⟨hz, hn⟩ => ⟨hz, hn.trans he₀_lt.le⟩
      linarith [he₀.2.2]
    refine le_antisymm hLR ?_
    by_contra hstrict; push Not at hstrict
    obtain ⟨ε', he₀_le, hε'_lt, hε'_LR⟩ := exists_strict_lt_of_left_lt_right hab hcont₁ hcont₂
      hconv₁ hconv₂ hnn₁ hnn₂ he₀.1 he₀.2.1 he₀_lt hstrict
    obtain ⟨e, he, _, he_gt⟩ := hbelow (ε - ε') (sub_pos.mpr hε'_lt)
    have hle_e : ε' ≤ e := by linarith
    have h1 : sInf (sublevel d₁ a b e) ≤ sInf (sublevel d₁ a b ε') :=
      csInf_le_csInf ⟨a, fun _ hz => hz.1.1⟩
        ((sublevel_nonempty_iff hab hcont₁ hnn₁).mpr (he₀.1.trans he₀_le))
        fun z ⟨hz, hn⟩ => ⟨hz, hn.trans hle_e⟩
    have h2 : sSup (sublevel d₂ a b ε') ≤ sSup (sublevel d₂ a b e) :=
      csSup_le_csSup ⟨b, fun _ hz => hz.1.2⟩
        ((sublevel_nonempty_iff hab hcont₂ hnn₂).mpr (he₀.2.1.trans he₀_le))
        fun z ⟨hz, hn⟩ => ⟨hz, hn.trans hle_e⟩
    linarith [he.2.2]

/-- Exact endpoint formula for a finite intersection of convex sublevel sets on `[a, b]`. -/
private theorem iInter_sublevel_endpoints {T : ℕ} {d : Fin (T + 1) → ℝ → ℝ} {a b ε c r : ℝ}
    (hab : a ≤ b) (hcr : c ≤ r)
    (hcont : ∀ t, Continuous (d t)) (hconv : ∀ t, ConvexOnIcc (d t) a b)
    (hnn : ∀ t x, 0 ≤ d t x)
    (hset : Set.Icc c r = ⋂ t : Fin (T + 1), sublevel (d t) a b ε) :
    (∀ t, sInf (d t '' Set.Icc a b) ≤ ε) ∧
    (c = Finset.univ.sup' Finset.univ_nonempty (fun t => sInf (sublevel (d t) a b ε))) ∧
    (r = Finset.univ.inf' Finset.univ_nonempty (fun t => sSup (sublevel (d t) a b ε))) := by
  have hc_in : c ∈ ⋂ t : Fin (T + 1), sublevel (d t) a b ε := hset ▸ ⟨le_rfl, hcr⟩
  have hm : ∀ t, sInf (d t '' Set.Icc a b) ≤ ε := fun t =>
    (sublevel_nonempty_iff hab (hcont t) (hnn t)).mp ⟨c, Set.mem_iInter.mp hc_in t⟩
  set L := Finset.univ.sup' Finset.univ_nonempty (fun t => sInf (sublevel (d t) a b ε))
  set R := Finset.univ.inf' Finset.univ_nonempty (fun t => sSup (sublevel (d t) a b ε))
  have hIcc : Set.Icc c r = Set.Icc L R := by
    rw [hset]
    ext x
    simp only [Set.mem_iInter, Set.mem_Icc, L, R, Finset.sup'_le_iff, Finset.le_inf'_iff,
      Finset.mem_univ, true_implies]
    constructor
    · intro h
      exact ⟨fun t => ((sublevel_eq_Icc hab (hcont t) (hconv t) (hnn t) (hm t)) ▸ h t).1,
        fun t => ((sublevel_eq_Icc hab (hcont t) (hconv t) (hnn t) (hm t)) ▸ h t).2⟩
    · rintro ⟨h1, h2⟩ t
      rw [sublevel_eq_Icc hab (hcont t) (hconv t) (hnn t) (hm t)]
      exact ⟨h1 t, h2 t⟩
  have hc_mem : c ∈ Set.Icc L R := hIcc ▸ ⟨le_rfl, hcr⟩
  have hL_mem : L ∈ Set.Icc c r := hIcc.symm ▸ ⟨le_rfl, hc_mem.1.trans hc_mem.2⟩
  have hr_mem : r ∈ Set.Icc L R := hIcc ▸ ⟨hcr, le_rfl⟩
  have hR_mem : R ∈ Set.Icc c r := hIcc.symm ▸ ⟨hr_mem.1.trans hr_mem.2, le_rfl⟩
  exact ⟨hm, le_antisymm hL_mem.1 hc_mem.1, le_antisymm hr_mem.2 hR_mem.2⟩

/-! ### Edge Thresholds, Endpoint Functions, and Critical Values (a)–(c) -/

/-- Minimum distance along horizontal edge `[i, i + 1] × {j}` at integer timestamp `t`. -/
noncomputable def horizEdgeMin {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) : ℝ :=
  sInf ((fun x => ‖A.eval x (t : ℝ) - B.eval (j : ℝ) (t : ℝ)‖) '' Set.Icc (i : ℝ) ((i : ℝ) + 1))

/-- Minimum distance along vertical edge `{i} × [j, j + 1]` at integer timestamp `t`. -/
noncomputable def vertEdgeMin {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) : ℝ :=
  sInf ((fun y => ‖A.eval (i : ℝ) (t : ℝ) - B.eval y (t : ℝ)‖) '' Set.Icc (j : ℝ) ((j : ℝ) + 1))

/-- Left endpoint of `horizLayerSet` as a function of `ε` (valid when `horizEdgeMin ≤ ε`). -/
noncomputable def horizLeft {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) (ε : ℝ) : ℝ :=
  sInf (horizLayerSet A B ε i j t)

/-- Right endpoint of `horizLayerSet` as a function of `ε` (valid when `horizEdgeMin ≤ ε`). -/
noncomputable def horizRight {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) (ε : ℝ) : ℝ :=
  sSup (horizLayerSet A B ε i j t)

/-- Left endpoint of `vertLayerSet` as a function of `ε` (valid when `vertEdgeMin ≤ ε`). -/
noncomputable def vertLeft {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) (ε : ℝ) : ℝ :=
  sInf (vertLayerSet A B ε i j t)

/-- Right endpoint of `vertLayerSet` as a function of `ε` (valid when `vertEdgeMin ≤ ε`). -/
noncomputable def vertRight {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) (ε : ℝ) : ℝ :=
  sSup (vertLayerSet A B ε i j t)

theorem horizEdgeMin_eq_sInf {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) :
    horizEdgeMin A B i j t =
      sInf ((fun x => ‖A.eval x (t : ℝ) - B.eval (j : ℝ) (t : ℝ)‖) ''
        Set.Icc (i : ℝ) ((i : ℝ) + 1)) := by
  rw [horizEdgeMin]

theorem vertEdgeMin_eq_sInf {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) :
    vertEdgeMin A B i j t =
      sInf ((fun y => ‖A.eval (i : ℝ) (t : ℝ) - B.eval y (t : ℝ)‖) ''
        Set.Icc (j : ℝ) ((j : ℝ) + 1)) := by
  rw [vertEdgeMin]

theorem horizLeft_eq_sInf {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) (ε : ℝ) :
    horizLeft A B i j t ε = sInf (horizLayerSet A B ε i j t) := by
  rw [horizLeft]

theorem horizRight_eq_sSup {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) (ε : ℝ) :
    horizRight A B i j t ε = sSup (horizLayerSet A B ε i j t) := by
  rw [horizRight]

theorem vertLeft_eq_sInf {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) (ε : ℝ) :
    vertLeft A B i j t ε = sInf (vertLayerSet A B ε i j t) := by
  rw [vertLeft]

theorem vertRight_eq_sSup {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (i j : ℕ) (t : Fin (T + 1)) (ε : ℝ) :
    vertRight A B i j t ε = sSup (vertLayerSet A B ε i j t) := by
  rw [vertRight]

private theorem horizLayerSet_eq_sublevel {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i j : ℕ) (t : Fin (T + 1)) :
    horizLayerSet A B ε i j t =
      sublevel (fun x => ‖A.eval x (t : ℝ) - B.eval (j : ℝ) (t : ℝ)‖) (i : ℝ) ((i : ℝ) + 1) ε := by
  ext x; rw [mem_horizLayerSet_iff]; rfl

private theorem vertLayerSet_eq_sublevel {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i j : ℕ) (t : Fin (T + 1)) :
    vertLayerSet A B ε i j t =
      sublevel (fun y => ‖A.eval (i : ℝ) (t : ℝ) - B.eval y (t : ℝ)‖) (j : ℝ) ((j : ℝ) + 1) ε := by
  ext y; rw [mem_vertLayerSet_iff]; rfl

private theorem convexOnIcc_horiz {P Q T i j : ℕ} (hi : i < P) (A : QuadMesh P T E)
    (B : QuadMesh Q T E) (t : Fin (T + 1)) :
    ConvexOnIcc (fun x => ‖A.eval x (t : ℝ) - B.eval (j : ℝ) (t : ℝ)‖) (i : ℝ) ((i : ℝ) + 1) := by
  intro x₁ hx₁ x₂ hx₂ u v hu hv huv
  dsimp only
  rw [A.eval_affine_x hi (t : ℝ) hx₁.1 hx₁.2 hx₂.1 hx₂.2 hu hv huv]
  have hB : B.eval (j : ℝ) (t : ℝ) = u • B.eval (j : ℝ) (t : ℝ) + v • B.eval (j : ℝ) (t : ℝ) := by
    rw [← add_smul, huv, one_smul]
  have hlin : (u • A.eval x₁ t + v • A.eval x₂ t) - B.eval (j : ℝ) t =
      u • (A.eval x₁ t - B.eval (j : ℝ) t) + v • (A.eval x₂ t - B.eval (j : ℝ) t) := by
    conv_lhs => rw [hB]
    rw [smul_sub, smul_sub]; abel
  rw [hlin]
  calc ‖u • (A.eval x₁ t - B.eval (j : ℝ) t) + v • (A.eval x₂ t - B.eval (j : ℝ) t)‖
      ≤ ‖u • (A.eval x₁ t - B.eval (j : ℝ) t)‖ + ‖v • (A.eval x₂ t - B.eval (j : ℝ) t)‖ :=
        norm_add_le _ _
    _ = u * ‖A.eval x₁ t - B.eval (j : ℝ) t‖ + v * ‖A.eval x₂ t - B.eval (j : ℝ) t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]

private theorem convexOnIcc_vert {P Q T i j : ℕ} (hj : j < Q) (A : QuadMesh P T E)
    (B : QuadMesh Q T E) (t : Fin (T + 1)) :
    ConvexOnIcc (fun y => ‖A.eval (i : ℝ) (t : ℝ) - B.eval y (t : ℝ)‖) (j : ℝ) ((j : ℝ) + 1) := by
  intro y₁ hy₁ y₂ hy₂ u v hu hv huv
  dsimp only
  rw [B.eval_affine_x hj (t : ℝ) hy₁.1 hy₁.2 hy₂.1 hy₂.2 hu hv huv]
  have hA : A.eval (i : ℝ) (t : ℝ) = u • A.eval (i : ℝ) (t : ℝ) + v • A.eval (i : ℝ) (t : ℝ) := by
    rw [← add_smul, huv, one_smul]
  have hlin : A.eval (i : ℝ) t - (u • B.eval y₁ t + v • B.eval y₂ t) =
      u • (A.eval (i : ℝ) t - B.eval y₁ t) + v • (A.eval (i : ℝ) t - B.eval y₂ t) := by
    conv_lhs => rw [hA]
    rw [smul_sub, smul_sub]; abel
  rw [hlin]
  calc ‖u • (A.eval (i : ℝ) t - B.eval y₁ t) + v • (A.eval (i : ℝ) t - B.eval y₂ t)‖
      ≤ ‖u • (A.eval (i : ℝ) t - B.eval y₁ t)‖ + ‖v • (A.eval (i : ℝ) t - B.eval y₂ t)‖ :=
        norm_add_le _ _
    _ = u * ‖A.eval (i : ℝ) t - B.eval y₁ t‖ + v * ‖A.eval (i : ℝ) t - B.eval y₂ t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]

/-- `horizLayerSet` is nonempty iff `horizEdgeMin ≤ ε`. -/
theorem horizLayerSet_nonempty_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i j : ℕ) (t : Fin (T + 1)) :
    (horizLayerSet A B ε i j t).Nonempty ↔ horizEdgeMin A B i j t ≤ ε := by
  rw [horizLayerSet_eq_sublevel, horizEdgeMin]
  exact sublevel_nonempty_iff (by linarith)
    (((A.continuous_eval_left (t : ℝ)).sub continuous_const).norm) (fun _ => norm_nonneg _)

/-- `vertLayerSet` is nonempty iff `vertEdgeMin ≤ ε`. -/
theorem vertLayerSet_nonempty_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E)
    (ε : ℝ) (i j : ℕ) (t : Fin (T + 1)) :
    (vertLayerSet A B ε i j t).Nonempty ↔ vertEdgeMin A B i j t ≤ ε := by
  rw [vertLayerSet_eq_sublevel, vertEdgeMin]
  exact sublevel_nonempty_iff (by linarith)
    ((continuous_const.sub (B.continuous_eval_left (t : ℝ))).norm) (fun _ => norm_nonneg _)

/-- When `horizEdgeMin ≤ ε`, `horizLayerSet` equals `[horizLeft, horizRight]`. -/
theorem horizLayerSet_eq_Icc {P Q T i j : ℕ} (hi : i < P)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (t : Fin (T + 1)) {ε : ℝ}
    (hε : horizEdgeMin A B i j t ≤ ε) :
    horizLayerSet A B ε i j t = Set.Icc (horizLeft A B i j t ε) (horizRight A B i j t ε) := by
  rw [horizLeft, horizRight, horizLayerSet_eq_sublevel]
  exact sublevel_eq_Icc (by linarith)
    (((A.continuous_eval_left (t : ℝ)).sub continuous_const).norm)
    (convexOnIcc_horiz hi A B t) (fun _ => norm_nonneg _) hε

/-- When `vertEdgeMin ≤ ε`, `vertLayerSet` equals `[vertLeft, vertRight]`. -/
theorem vertLayerSet_eq_Icc {P Q T i j : ℕ} (hj : j < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (t : Fin (T + 1)) {ε : ℝ}
    (hε : vertEdgeMin A B i j t ≤ ε) :
    vertLayerSet A B ε i j t = Set.Icc (vertLeft A B i j t ε) (vertRight A B i j t ε) := by
  rw [vertLeft, vertRight, vertLayerSet_eq_sublevel]
  exact sublevel_eq_Icc (by linarith)
    ((continuous_const.sub (B.continuous_eval_left (t : ℝ))).norm)
    (convexOnIcc_vert hj A B t) (fun _ => norm_nonneg _) hε

/-- **Section 3.1 (`main.tex:339–343`)**: Critical values of types (a), (b), and (c) for the
synchronous constant Fréchet distance. -/
def IsSyncConstCritical {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) : Prop :=
  -- (a) Grid-vertex distance at `(i, j)` (includes `(0, 0)` and `(P, Q)`).
  (∃ (i : Fin (P + 1)) (j : Fin (Q + 1)) (t : Fin (T + 1)),
      ε = ‖A.vertex i t - B.vertex j t‖) ∨
  -- (b) A horizontal or vertical cell boundary layer becomes nonempty.
  (∃ (i : Fin P) (j : Fin (Q + 1)) (t : Fin (T + 1)), ε = horizEdgeMin A B i.1 j.1 t) ∨
  (∃ (i : Fin (P + 1)) (j : Fin Q) (t : Fin (T + 1)), ε = vertEdgeMin A B i.1 j.1 t) ∨
  -- (c) Left and right endpoints of horizontal (or vertical) boundary layers align.
  (∃ (i : Fin P) (j₁ j₂ : Fin (Q + 1)) (t₁ t₂ : Fin (T + 1)),
      horizEdgeMin A B i.1 j₁.1 t₁ ≤ ε ∧ horizEdgeMin A B i.1 j₂.1 t₂ ≤ ε ∧
      horizLeft A B i.1 j₁.1 t₁ ε = horizRight A B i.1 j₂.1 t₂ ε) ∨
  (∃ (i₁ i₂ : Fin (P + 1)) (j : Fin Q) (t₁ t₂ : Fin (T + 1)),
      vertEdgeMin A B i₁.1 j.1 t₁ ≤ ε ∧ vertEdgeMin A B i₂.1 j.1 t₂ ≤ ε ∧
      vertLeft A B i₁.1 j.1 t₁ ε = vertRight A B i₂.1 j.1 t₂ ε)

theorem isSyncConstCritical_iff {P Q T : ℕ} (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε : ℝ) :
    IsSyncConstCritical A B ε ↔
      (∃ (i : Fin (P + 1)) (j : Fin (Q + 1)) (t : Fin (T + 1)),
          ε = ‖A.vertex i t - B.vertex j t‖) ∨
      (∃ (i : Fin P) (j : Fin (Q + 1)) (t : Fin (T + 1)), ε = horizEdgeMin A B i.1 j.1 t) ∨
      (∃ (i : Fin (P + 1)) (j : Fin Q) (t : Fin (T + 1)), ε = vertEdgeMin A B i.1 j.1 t) ∨
      (∃ (i : Fin P) (j₁ j₂ : Fin (Q + 1)) (t₁ t₂ : Fin (T + 1)),
          horizEdgeMin A B i.1 j₁.1 t₁ ≤ ε ∧ horizEdgeMin A B i.1 j₂.1 t₂ ≤ ε ∧
          horizLeft A B i.1 j₁.1 t₁ ε = horizRight A B i.1 j₂.1 t₂ ε) ∨
      (∃ (i₁ i₂ : Fin (P + 1)) (j : Fin Q) (t₁ t₂ : Fin (T + 1)),
          vertEdgeMin A B i₁.1 j.1 t₁ ≤ ε ∧ vertEdgeMin A B i₂.1 j.1 t₂ ≤ ε ∧
          vertLeft A B i₁.1 j.1 t₁ ε = vertRight A B i₂.1 j.1 t₂ ε) := Iff.rfl

private theorem horizFree2D_endpoints {P Q T i j : ℕ} (hi : i < P) (hj : j ≤ Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε a b : ℝ) (hle : a ≤ b)
    (hEq : horizFree2D A B ε i j hi = .interval a b hle) :
    (∀ t, horizEdgeMin A B i j t ≤ ε) ∧
    (a = Finset.univ.sup' Finset.univ_nonempty (fun t => horizLeft A B i j t ε)) ∧
    (b = Finset.univ.inf' Finset.univ_nonempty (fun t => horizRight A B i j t ε)) := by
  simp only [horizEdgeMin, horizLeft, horizRight, horizLayerSet_eq_sublevel]
  refine iInter_sublevel_endpoints (by linarith) hle
    (fun t => ((A.continuous_eval_left (t : ℝ)).sub continuous_const).norm)
    (fun t => convexOnIcc_horiz hi A B t) (fun _ _ => norm_nonneg _) ?_
  rw [← ClosedIccOpt.toSet_interval a b hle, ← hEq, toSet_horizFree2D A B ε hi hj,
    freeSpace2D_eq_iInter_nat]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, sublevel]
  have hiP : (i : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast hi
  have hjQ : (j : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hj
  constructor
  · rintro ⟨hx, ht⟩ t; exact ⟨hx, (ht t).2.2⟩
  · intro ht
    exact ⟨(ht 0).1, fun t => ⟨⟨le_trans (Nat.cast_nonneg i) (ht 0).1.1,
      (ht 0).1.2.trans hiP⟩, ⟨Nat.cast_nonneg j, hjQ⟩, (ht t).2⟩⟩

private theorem vertFree2D_endpoints {P Q T i j : ℕ} (hi : i ≤ P) (hj : j < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) (ε a b : ℝ) (hle : a ≤ b)
    (hEq : vertFree2D A B ε i j hj = .interval a b hle) :
    (∀ t, vertEdgeMin A B i j t ≤ ε) ∧
    (a = Finset.univ.sup' Finset.univ_nonempty (fun t => vertLeft A B i j t ε)) ∧
    (b = Finset.univ.inf' Finset.univ_nonempty (fun t => vertRight A B i j t ε)) := by
  simp only [vertEdgeMin, vertLeft, vertRight, vertLayerSet_eq_sublevel]
  refine iInter_sublevel_endpoints (by linarith) hle
    (fun t => (continuous_const.sub (B.continuous_eval_left (t : ℝ))).norm)
    (fun t => convexOnIcc_vert hj A B t) (fun _ _ => norm_nonneg _) ?_
  rw [← ClosedIccOpt.toSet_interval a b hle, ← hEq, toSet_vertFree2D A B ε hi hj,
    freeSpace2D_eq_iInter_nat]
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, sublevel]
  have hiP : (i : ℝ) ≤ (P : ℝ) := by exact_mod_cast hi
  have hjQ : (j : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hj
  constructor
  · rintro ⟨hy, ht⟩ t; exact ⟨hy, (ht t).2.2⟩
  · intro ht
    exact ⟨(ht 0).1, fun t => ⟨⟨Nat.cast_nonneg i, hiP⟩,
      ⟨le_trans (Nat.cast_nonneg j) (ht 0).1.1, (ht 0).1.2.trans hjQ⟩, (ht t).2⟩⟩

/-- **Master DP-invariance theorem for parametric search (`main.tex:339–349`)**:
If an open interval `(lo, hi)` contains no critical value of `A, B`, then the decision algorithm
`syncConstDecideTimeM` is constant on `(lo, hi)`. -/
theorem syncConstDecide_const_on_open {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) {lo hi : ℝ}
    (hnocrit : ∀ ε ∈ Set.Ioo lo hi, ¬IsSyncConstCritical A B ε)
    {ε₁ ε₂ : ℝ} (h₁ : ε₁ ∈ Set.Ioo lo hi) (h₂ : ε₂ ∈ Set.Ioo lo hi) :
    (syncConstDecideTimeM hP hQ A B ε₁).ret = (syncConstDecideTimeM hP hQ A B ε₂).ret := by
  suffices hmono : ∀ a b, a ∈ Set.Ioo lo hi → b ∈ Set.Ioo lo hi → a ≤ b →
      (syncConstDecideTimeM hP hQ A B b).ret = true →
      (syncConstDecideTimeM hP hQ A B a).ret = true by
    apply Bool.eq_iff_iff.mpr
    rcases le_total ε₁ ε₂ with h12 | h21
    · exact ⟨fun h => by
        rw [syncConstDecide_iff] at h ⊢; exact h.trans h12, hmono ε₁ ε₂ h₁ h₂ h12⟩
    · exact ⟨hmono ε₂ ε₁ h₂ h₁ h21, fun h => by
        rw [syncConstDecide_iff] at h ⊢; exact h.trans h21⟩
  intro a b ha hb hab hdec_b
  by_contra hdec_a
  have hfa : (syncConstDecideTimeM hP hQ A B a).ret = false := by
    cases h : (syncConstDecideTimeM hP hQ A B a).ret <;> simp_all
  have hgt_a : a < syncConstFrechetDist A B := by
    by_contra hle; push Not at hle
    have := (syncConstDecide_iff hP hQ A B a).mpr hle
    rw [hfa] at this; cases this
  have hle_b : syncConstFrechetDist A B ≤ b := (syncConstDecide_iff hP hQ A B b).mp hdec_b
  set εs := syncConstFrechetDist A B
  have hεs_mem : εs ∈ Set.Ioo lo hi := ⟨lt_trans ha.1 hgt_a, lt_of_le_of_lt hle_b hb.2⟩
  set ε_ := (a + εs) / 2 with hε__def
  have hε_lo : lo < ε_ := by linarith [ha.1, hgt_a, hε__def]
  have hε_lt : ε_ < εs := by linarith [hgt_a, hε__def]
  have hvtx_iff : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)) (t : Fin (T + 1)),
      ‖A.vertex i t - B.vertex j t‖ ≤ εs ↔ ‖A.vertex i t - B.vertex j t‖ ≤ ε_ := by
    intro i j t
    refine ⟨fun h => ?_, fun h => h.trans hε_lt.le⟩
    by_contra hgt; push Not at hgt
    exact hnocrit _ ⟨hε_lo.trans hgt, lt_of_le_of_lt h hεs_mem.2⟩ (Or.inl ⟨i, j, t, rfl⟩)
  have hminH_iff : ∀ (i : Fin P) (j : Fin (Q + 1)) (t : Fin (T + 1)),
      horizEdgeMin A B i.1 j.1 t ≤ εs ↔ horizEdgeMin A B i.1 j.1 t ≤ ε_ := by
    intro i j t
    refine ⟨fun h => ?_, fun h => h.trans hε_lt.le⟩
    by_contra hgt; push Not at hgt
    exact hnocrit _ ⟨hε_lo.trans hgt, lt_of_le_of_lt h hεs_mem.2⟩ (Or.inr (Or.inl ⟨i, j, t, rfl⟩))
  have hminV_iff : ∀ (i : Fin (P + 1)) (j : Fin Q) (t : Fin (T + 1)),
      vertEdgeMin A B i.1 j.1 t ≤ εs ↔ vertEdgeMin A B i.1 j.1 t ≤ ε_ := by
    intro i j t
    refine ⟨fun h => ?_, fun h => h.trans hε_lt.le⟩
    by_contra hgt; push Not at hgt
    exact hnocrit _ ⟨hε_lo.trans hgt, lt_of_le_of_lt h hεs_mem.2⟩
      (Or.inr (Or.inr (Or.inl ⟨i, j, t, rfl⟩)))
  have hLR_H : ∀ (i : Fin P) (j₁ j₂ : Fin (Q + 1)) (t₁ t₂ : Fin (T + 1)),
      horizEdgeMin A B i.1 j₁.1 t₁ ≤ εs → horizEdgeMin A B i.1 j₂.1 t₂ ≤ εs →
      horizLeft A B i.1 j₁.1 t₁ εs ≤ horizRight A B i.1 j₂.1 t₂ εs →
      horizLeft A B i.1 j₁.1 t₁ ε_ ≤ horizRight A B i.1 j₂.1 t₂ ε_ := by
    intro i j₁ j₂ t₁ t₂ hm₁ hm₂ hle
    have hm₁' := (hminH_iff i j₁ t₁).mp hm₁
    have hm₂' := (hminH_iff i j₂ t₂).mp hm₂
    simp only [horizLeft, horizRight, horizEdgeMin, horizLayerSet_eq_sublevel] at hm₁' hm₂' hle ⊢
    exact sublevel_LR_invariance (by linarith)
      (((A.continuous_eval_left (t₁ : ℝ)).sub continuous_const).norm)
      (((A.continuous_eval_left (t₂ : ℝ)).sub continuous_const).norm)
      (convexOnIcc_horiz i.2 A B t₁) (convexOnIcc_horiz i.2 A B t₂)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hε_lo hε_lt hεs_mem.2 hm₁' hm₂' hle
      fun ε₀ hε₀ => ⟨fun heq => hnocrit ε₀ hε₀ (Or.inr (Or.inl ⟨i, j₁, t₁, heq.symm⟩)),
        fun heq => hnocrit ε₀ hε₀ (Or.inr (Or.inl ⟨i, j₂, t₂, heq.symm⟩)),
        fun h => hnocrit ε₀ hε₀ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j₁, j₂, t₁, t₂, by
          simpa only [horizLeft, horizRight, horizEdgeMin, horizLayerSet_eq_sublevel] using h⟩))))⟩
  have hLR_V : ∀ (i₁ i₂ : Fin (P + 1)) (j : Fin Q) (t₁ t₂ : Fin (T + 1)),
      vertEdgeMin A B i₁.1 j.1 t₁ ≤ εs → vertEdgeMin A B i₂.1 j.1 t₂ ≤ εs →
      vertLeft A B i₁.1 j.1 t₁ εs ≤ vertRight A B i₂.1 j.1 t₂ εs →
      vertLeft A B i₁.1 j.1 t₁ ε_ ≤ vertRight A B i₂.1 j.1 t₂ ε_ := by
    intro i₁ i₂ j t₁ t₂ hm₁ hm₂ hle
    have hm₁' := (hminV_iff i₁ j t₁).mp hm₁
    have hm₂' := (hminV_iff i₂ j t₂).mp hm₂
    simp only [vertLeft, vertRight, vertEdgeMin, vertLayerSet_eq_sublevel] at hm₁' hm₂' hle ⊢
    exact sublevel_LR_invariance (by linarith)
      ((continuous_const.sub (B.continuous_eval_left (t₁ : ℝ))).norm)
      ((continuous_const.sub (B.continuous_eval_left (t₂ : ℝ))).norm)
      (convexOnIcc_vert j.2 A B t₁) (convexOnIcc_vert j.2 A B t₂)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hε_lo hε_lt hεs_mem.2 hm₁' hm₂' hle
      fun ε₀ hε₀ => ⟨fun heq => hnocrit ε₀ hε₀ (Or.inr (Or.inr (Or.inl ⟨i₁, j, t₁, heq.symm⟩))),
        fun heq => hnocrit ε₀ hε₀ (Or.inr (Or.inr (Or.inl ⟨i₂, j, t₂, heq.symm⟩))),
        fun h => hnocrit ε₀ hε₀ (Or.inr (Or.inr (Or.inr (Or.inr ⟨i₁, i₂, j, t₁, t₂, by
          simpa only [vertLeft, vertRight, vertEdgeMin, vertLayerSet_eq_sublevel] using h⟩))))⟩
  have hvtx_free : ∀ (i : Fin (P + 1)) (j : Fin (Q + 1)),
      ((i.1 : ℝ), (j.1 : ℝ)) ∈ freeSpace2D A B εs →
      ((i.1 : ℝ), (j.1 : ℝ)) ∈ freeSpace2D A B ε_ := by
    intro i j hmem
    rw [freeSpace2D_eq_iInter_nat] at hmem ⊢
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hmem ⊢
    intro t
    refine ⟨(hmem t).1, (hmem t).2.1, ?_⟩
    have hv := (hmem t).2.2
    rw [A.eval_grid i t, B.eval_grid j t] at hv ⊢
    exact (hvtx_iff i j t).mp hv
  have hHfree_step : ∀ {i j : ℕ} (hi : i < P) (hj : j ≤ Q) a b hle,
      horizFree2D A B εs i j hi = .interval a b hle →
      ∃ a' b' hle', horizFree2D A B ε_ i j hi = .interval a' b' hle' ∧
        ∀ (j₂ : Fin (Q + 1)) (t₂ : Fin (T + 1)), horizEdgeMin A B i j₂.1 t₂ ≤ εs →
          a ≤ horizRight A B i j₂.1 t₂ εs → a' ≤ horizRight A B i j₂.1 t₂ ε_ := by
    intro i j hi hj a b hle hEq
    obtain ⟨hm, ha_eq, hb_eq⟩ := horizFree2D_endpoints hi hj A B εs a b hle hEq
    have hm_ : ∀ t, horizEdgeMin A B i j t ≤ ε_ := fun t =>
      (hminH_iff ⟨i, hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ t).mp (hm t)
    set L := Finset.univ.sup' Finset.univ_nonempty (fun t => horizLeft A B i j t ε_)
    set R := Finset.univ.inf' Finset.univ_nonempty (fun t => horizRight A B i j t ε_)
    have hLR : L ≤ R := by
      simp only [L, R, Finset.sup'_le_iff, Finset.le_inf'_iff, Finset.mem_univ, true_implies]
      intro t₂ t₁
      have h1 : horizLeft A B i j t₁ εs ≤ a := ha_eq ▸
        Finset.le_sup' (f := fun t => horizLeft A B i j t εs) (Finset.mem_univ t₁)
      have h2 : b ≤ horizRight A B i j t₂ εs := hb_eq ▸
        Finset.inf'_le (f := fun t => horizRight A B i j t εs) (Finset.mem_univ t₂)
      exact hLR_H ⟨i, hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ⟨j, Nat.lt_succ_of_le hj⟩ t₁ t₂
        (hm t₁) (hm t₂) (h1.trans (hle.trans h2))
    have hL_in : L ∈ (horizFree2D A B ε_ i j hi).toSet := by
      rw [toSet_horizFree2D A B ε_ hi hj, freeSpace2D_eq_iInter_nat]
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      have hlayer : ∀ t : Fin (T + 1), L ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) ∧
          ‖A.eval L (t : ℝ) - B.eval (j : ℝ) (t : ℝ)‖ ≤ ε_ := fun t => by
        rw [← mem_horizLayerSet_iff, horizLayerSet_eq_Icc hi A B t (hm_ t)]
        exact ⟨Finset.le_sup' (f := fun t => horizLeft A B i j t ε_) (Finset.mem_univ t),
          hLR.trans (Finset.inf'_le (f := fun t => horizRight A B i j t ε_) (Finset.mem_univ t))⟩
      have hiP : (i : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast hi
      have hjQ : (j : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hj
      exact ⟨(hlayer 0).1, fun t => ⟨⟨le_trans (Nat.cast_nonneg i) (hlayer 0).1.1,
        (hlayer 0).1.2.trans hiP⟩, ⟨Nat.cast_nonneg j, hjQ⟩, (hlayer t).2⟩⟩
    cases hF : horizFree2D A B ε_ i j hi with
    | empty => simp [hF] at hL_in
    | interval a' b' hle' =>
      obtain ⟨_, ha'_eq, _⟩ := horizFree2D_endpoints hi hj A B ε_ a' b' hle' hF
      refine ⟨a', b', hle', rfl, fun j₂ t₂ hm₂ haR => ?_⟩
      rw [ha'_eq, Finset.sup'_le_iff]
      intro t₁ _
      have h1 : horizLeft A B i j t₁ εs ≤ a := ha_eq ▸
        Finset.le_sup' (f := fun t => horizLeft A B i j t εs) (Finset.mem_univ t₁)
      exact hLR_H ⟨i, hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ j₂ t₁ t₂ (hm t₁) hm₂ (h1.trans haR)
  have hVfree_step : ∀ {i j : ℕ} (hi : i ≤ P) (hj : j < Q) a b hle,
      vertFree2D A B εs i j hj = .interval a b hle →
      ∃ a' b' hle', vertFree2D A B ε_ i j hj = .interval a' b' hle' ∧
        ∀ (i₂ : Fin (P + 1)) (t₂ : Fin (T + 1)), vertEdgeMin A B i₂.1 j t₂ ≤ εs →
          a ≤ vertRight A B i₂.1 j t₂ εs → a' ≤ vertRight A B i₂.1 j t₂ ε_ := by
    intro i j hi hj a b hle hEq
    obtain ⟨hm, ha_eq, hb_eq⟩ := vertFree2D_endpoints hi hj A B εs a b hle hEq
    have hm_ : ∀ t, vertEdgeMin A B i j t ≤ ε_ := fun t =>
      (hminV_iff ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, hj⟩ t).mp (hm t)
    set L := Finset.univ.sup' Finset.univ_nonempty (fun t => vertLeft A B i j t ε_)
    set R := Finset.univ.inf' Finset.univ_nonempty (fun t => vertRight A B i j t ε_)
    have hLR : L ≤ R := by
      simp only [L, R, Finset.sup'_le_iff, Finset.le_inf'_iff, Finset.mem_univ, true_implies]
      intro t₂ t₁
      have h1 : vertLeft A B i j t₁ εs ≤ a := ha_eq ▸
        Finset.le_sup' (f := fun t => vertLeft A B i j t εs) (Finset.mem_univ t₁)
      have h2 : b ≤ vertRight A B i j t₂ εs := hb_eq ▸
        Finset.inf'_le (f := fun t => vertRight A B i j t εs) (Finset.mem_univ t₂)
      exact hLR_V ⟨i, Nat.lt_succ_of_le hi⟩ ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, hj⟩ t₁ t₂
        (hm t₁) (hm t₂) (h1.trans (hle.trans h2))
    have hL_in : L ∈ (vertFree2D A B ε_ i j hj).toSet := by
      rw [toSet_vertFree2D A B ε_ hi hj, freeSpace2D_eq_iInter_nat]
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      have hlayer : ∀ t : Fin (T + 1), L ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) ∧
          ‖A.eval (i : ℝ) (t : ℝ) - B.eval L (t : ℝ)‖ ≤ ε_ := fun t => by
        rw [← mem_vertLayerSet_iff, vertLayerSet_eq_Icc hj A B t (hm_ t)]
        exact ⟨Finset.le_sup' (f := fun t => vertLeft A B i j t ε_) (Finset.mem_univ t),
          hLR.trans (Finset.inf'_le (f := fun t => vertRight A B i j t ε_) (Finset.mem_univ t))⟩
      have hiP : (i : ℝ) ≤ (P : ℝ) := by exact_mod_cast hi
      have hjQ : (j : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hj
      exact ⟨(hlayer 0).1, fun t => ⟨⟨Nat.cast_nonneg i, hiP⟩,
        ⟨le_trans (Nat.cast_nonneg j) (hlayer 0).1.1, (hlayer 0).1.2.trans hjQ⟩, (hlayer t).2⟩⟩
    cases hF : vertFree2D A B ε_ i j hj with
    | empty => simp [hF] at hL_in
    | interval a' b' hle' =>
      obtain ⟨_, ha'_eq, _⟩ := vertFree2D_endpoints hi hj A B ε_ a' b' hle' hF
      refine ⟨a', b', hle', rfl, fun i₂ t₂ hm₂ haR => ?_⟩
      rw [ha'_eq, Finset.sup'_le_iff]
      intro t₁ _
      have h1 : vertLeft A B i j t₁ εs ≤ a := ha_eq ▸
        Finset.le_sup' (f := fun t => vertLeft A B i j t εs) (Finset.mem_univ t₁)
      exact hLR_V ⟨i, Nat.lt_succ_of_le hi⟩ i₂ ⟨j, hj⟩ t₁ t₂ (hm t₁) hm₂ (h1.trans haR)
  have hDP : ∀ n i j : ℕ, i + j = n →
      (i < P → j ≤ Q → ∀ a b hle, syncConstReachH A B εs i j = .interval a b hle →
        ∃ a' b' hle', syncConstReachH A B ε_ i j = .interval a' b' hle' ∧
          ∀ (j₂ : Fin (Q + 1)) (t₂ : Fin (T + 1)), horizEdgeMin A B i j₂.1 t₂ ≤ εs →
            a ≤ horizRight A B i j₂.1 t₂ εs → a' ≤ horizRight A B i j₂.1 t₂ ε_) ∧
      (i ≤ P → j < Q → ∀ a b hle, syncConstReachV A B εs i j = .interval a b hle →
        ∃ a' b' hle', syncConstReachV A B ε_ i j = .interval a' b' hle' ∧
          ∀ (i₂ : Fin (P + 1)) (t₂ : Fin (T + 1)), vertEdgeMin A B i₂.1 j t₂ ≤ εs →
            a ≤ vertRight A B i₂.1 j t₂ εs → a' ≤ vertRight A B i₂.1 j t₂ ε_) := by
    intro n
    induction n with
    | zero =>
      intro i j hij
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      constructor
      · intro hP _ a b hle hEq
        rw [syncConstReachH_zero_zero A B εs hP] at hEq
        split_ifs at hEq with h0
        have h0_ : (0, 0) ∈ freeSpace2D A B ε_ := by
          simpa using hvtx_free ⟨0, Nat.succ_pos P⟩ ⟨0, Nat.succ_pos Q⟩ (by simpa using h0)
        obtain ⟨a', b', hle', hF, hord⟩ := hHfree_step hP (Nat.zero_le Q) a b hle hEq
        refine ⟨a', b', hle', ?_, hord⟩
        rw [syncConstReachH_zero_zero A B ε_ hP]; simp only [h0_, ↓reduceIte, hF]
      · intro _ hQ a b hle hEq
        rw [syncConstReachV_zero_zero A B εs hQ] at hEq
        split_ifs at hEq with h0
        have h0_ : (0, 0) ∈ freeSpace2D A B ε_ := by
          simpa using hvtx_free ⟨0, Nat.succ_pos P⟩ ⟨0, Nat.succ_pos Q⟩ (by simpa using h0)
        obtain ⟨a', b', hle', hF, hord⟩ := hVfree_step (Nat.zero_le P) hQ a b hle hEq
        refine ⟨a', b', hle', ?_, hord⟩
        rw [syncConstReachV_zero_zero A B ε_ hQ]; simp only [h0_, ↓reduceIte, hF]
    | succ n ih =>
      intro i j hij
      constructor
      · intro hi hj a b hle hEq
        cases j with
        | zero =>
          cases i with
          | zero => omega
          | succ i' =>
            rw [syncConstReachH_succ_zero A B εs hi] at hEq
            split_ifs at hEq with hp
            have hi' : i' < P := Nat.lt_of_succ_lt hi
            cases hPrev : syncConstReachH A B εs i' 0 with
            | empty => simp [hPrev] at hp
            | interval ap bp hlep =>
              obtain ⟨_, _, _, hPrev_, _⟩ :=
                (ih i' 0 (by omega)).1 hi' (Nat.zero_le Q) ap bp hlep hPrev
              have hp_ : ((i' + 1 : ℕ) : ℝ) ∈ (syncConstReachH A B ε_ i' 0).toSet := by
                have hfree_pt : (((i' + 1 : ℕ) : ℝ), 0) ∈ freeSpace2D A B ε_ := by
                  have hreach := ((syncConstReach_iff_reachable2D A B εs n i' 0 (by omega)).1
                    hi' (Nat.zero_le Q) ((i' + 1 : ℕ) : ℝ)
                    ⟨by push_cast; linarith, by push_cast; linarith⟩).mp hp
                  simpa using hvtx_free ⟨i' + 1, Nat.lt_succ_of_lt hi⟩ ⟨0, Nat.succ_pos Q⟩
                    (by simpa using hreach.end_mem)
                have hsub_eq : (syncConstReachH A B ε_ i' 0).toSet =
                    (horizFree2D A B ε_ i' 0 hi').toSet := by
                  cases i' with
                  | zero =>
                    rw [syncConstReachH_zero_zero A B ε_ hi'] at hPrev_ ⊢
                    split_ifs at hPrev_ ⊢; rfl
                  | succ i'' =>
                    rw [syncConstReachH_succ_zero A B ε_ hi'] at hPrev_ ⊢
                    split_ifs at hPrev_ ⊢; rfl
                rw [hsub_eq, toSet_horizFree2D A B ε_ hi' (Nat.zero_le Q)]
                exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, by simpa using hfree_pt⟩
              obtain ⟨a', b', hle', hF, hord⟩ := hHfree_step hi (Nat.zero_le Q) a b hle hEq
              refine ⟨a', b', hle', ?_, hord⟩
              rw [syncConstReachH_succ_zero A B ε_ hi]; simp only [hp_, ↓reduceIte, hF]
        | succ j' =>
          have hj' : j' < Q := by omega
          rw [syncConstReachH_succ_right A B εs hi j'] at hEq
          cases hV : syncConstReachV A B εs i j' with
          | interval av bv hlev =>
            rw [hV, ClosedIccOpt.propagateEdge_interval] at hEq
            obtain ⟨_, _, _, hV_, _⟩ := (ih i j' (by omega)).2 (le_of_lt hi) hj' av bv hlev hV
            obtain ⟨a', b', hle', hF, hord⟩ := hHfree_step hi hj a b hle hEq
            refine ⟨a', b', hle', ?_, hord⟩
            rw [syncConstReachH_succ_right A B ε_ hi j', hV_,
              ClosedIccOpt.propagateEdge_interval, hF]
          | empty =>
            rw [hV, ClosedIccOpt.propagateEdge_empty] at hEq
            cases hH : syncConstReachH A B εs i j' with
            | empty => rw [hH, ClosedIccOpt.clampBelow_empty_right] at hEq; cases hEq
            | interval x₀ y₀ hxy =>
              rw [hH] at hEq
              cases hE : horizFree2D A B εs i (j' + 1) hi with
              | empty => rw [hE, ClosedIccOpt.clampBelow_empty_left] at hEq; cases hEq
              | interval c d hcd =>
                rw [hE, ClosedIccOpt.clampBelow_interval] at hEq
                split_ifs at hEq with hmax
                injection hEq with ha_eq hb_eq
                subst ha_eq; subst hb_eq
                obtain ⟨x₀', y₀', hxy', hH_, hH_ord⟩ :=
                  (ih i j' (by omega)).1 hi (le_of_lt hj') x₀ y₀ hxy hH
                obtain ⟨c', d', hcd', hE_, hc'_ord⟩ := hHfree_step hi hj c d hcd hE
                obtain ⟨hm_, _, hd'_eq⟩ := horizFree2D_endpoints hi hj A B ε_ c' d' hcd' hE_
                obtain ⟨td, _, htd⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
                  (fun t => horizRight A B i (j' + 1) t ε_)
                obtain ⟨_, _, hd_eq⟩ := horizFree2D_endpoints hi hj A B εs c d hcd hE
                have hd_le : d ≤ horizRight A B i (j' + 1) td εs := hd_eq ▸
                  Finset.inf'_le (f := fun t => horizRight A B i (j' + 1) t εs) (Finset.mem_univ td)
                have hx₀'_le_d' : x₀' ≤ d' := by
                  rw [hd'_eq.trans htd]
                  exact hH_ord ⟨j' + 1, Nat.lt_succ_of_le hj⟩ td ((hm_ td).trans hε_lt.le)
                    ((le_max_right c x₀).trans (hmax.trans hd_le))
                have hmax' : max c' x₀' ≤ d' := max_le hcd' hx₀'_le_d'
                cases hV_ : syncConstReachV A B ε_ i j' with
                | interval _ _ _ =>
                  have hEq_ : syncConstReachH A B ε_ i (j' + 1) = .interval c' d' hcd' := by
                    rw [syncConstReachH_succ_right A B ε_ hi j', hV_,
                      ClosedIccOpt.propagateEdge_interval, hE_]
                  exact ⟨c', d', hcd', hEq_, fun j₂ t₂ hm₂ haR =>
                    hc'_ord j₂ t₂ hm₂ ((le_max_left c x₀).trans haR)⟩
                | empty =>
                  have hEq_ : syncConstReachH A B ε_ i (j' + 1) =
                      .interval (max c' x₀') d' hmax' := by
                    rw [syncConstReachH_succ_right A B ε_ hi j', hV_,
                      ClosedIccOpt.propagateEdge_empty, hH_, hE_, ClosedIccOpt.clampBelow_interval]
                    simp only [hmax', ↓reduceDIte]
                  refine ⟨max c' x₀', d', hmax', hEq_, fun j₂ t₂ hm₂ haR => max_le ?_ ?_⟩
                  · exact hc'_ord j₂ t₂ hm₂ ((le_max_left c x₀).trans haR)
                  · exact hH_ord j₂ t₂ hm₂ ((le_max_right c x₀).trans haR)
      · intro hi hj a b hle hEq
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            rw [syncConstReachV_zero_succ A B εs hj] at hEq
            split_ifs at hEq with hp
            have hj' : j' < Q := Nat.lt_of_succ_lt hj
            cases hPrev : syncConstReachV A B εs 0 j' with
            | empty => simp [hPrev] at hp
            | interval ap bp hlep =>
              obtain ⟨_, _, _, hPrev_, _⟩ :=
                (ih 0 j' (by omega)).2 (Nat.zero_le P) hj' ap bp hlep hPrev
              have hp_ : ((j' + 1 : ℕ) : ℝ) ∈ (syncConstReachV A B ε_ 0 j').toSet := by
                have hfree_pt : (0, ((j' + 1 : ℕ) : ℝ)) ∈ freeSpace2D A B ε_ := by
                  have hreach := ((syncConstReach_iff_reachable2D A B εs n 0 j' (by omega)).2
                    (Nat.zero_le P) hj' ((j' + 1 : ℕ) : ℝ)
                    ⟨by push_cast; linarith, by push_cast; linarith⟩).mp hp
                  simpa using hvtx_free ⟨0, Nat.succ_pos P⟩ ⟨j' + 1, Nat.lt_succ_of_lt hj⟩
                    (by simpa using hreach.end_mem)
                have hsub_eq : (syncConstReachV A B ε_ 0 j').toSet =
                    (vertFree2D A B ε_ 0 j' hj').toSet := by
                  cases j' with
                  | zero =>
                    rw [syncConstReachV_zero_zero A B ε_ hj'] at hPrev_ ⊢
                    split_ifs at hPrev_ ⊢; rfl
                  | succ j'' =>
                    rw [syncConstReachV_zero_succ A B ε_ hj'] at hPrev_ ⊢
                    split_ifs at hPrev_ ⊢; rfl
                rw [hsub_eq, toSet_vertFree2D A B ε_ (Nat.zero_le P) hj']
                exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, by simpa using hfree_pt⟩
              obtain ⟨a', b', hle', hF, hord⟩ := hVfree_step (Nat.zero_le P) hj a b hle hEq
              refine ⟨a', b', hle', ?_, hord⟩
              rw [syncConstReachV_zero_succ A B ε_ hj]; simp only [hp_, ↓reduceIte, hF]
        | succ i' =>
          have hi' : i' < P := by omega
          rw [syncConstReachV_succ_left A B εs i' hj] at hEq
          cases hH : syncConstReachH A B εs i' j with
          | interval ah bh hleh =>
            rw [hH, ClosedIccOpt.propagateEdge_interval] at hEq
            obtain ⟨_, _, _, hH_, _⟩ := (ih i' j (by omega)).1 hi' (le_of_lt hj) ah bh hleh hH
            obtain ⟨a', b', hle', hF, hord⟩ := hVfree_step hi hj a b hle hEq
            refine ⟨a', b', hle', ?_, hord⟩
            rw [syncConstReachV_succ_left A B ε_ i' hj, hH_,
              ClosedIccOpt.propagateEdge_interval, hF]
          | empty =>
            rw [hH, ClosedIccOpt.propagateEdge_empty] at hEq
            cases hV : syncConstReachV A B εs i' j with
            | empty => rw [hV, ClosedIccOpt.clampBelow_empty_right] at hEq; cases hEq
            | interval y₀ z₀ hyz =>
              rw [hV] at hEq
              cases hE : vertFree2D A B εs (i' + 1) j hj with
              | empty => rw [hE, ClosedIccOpt.clampBelow_empty_left] at hEq; cases hEq
              | interval c d hcd =>
                rw [hE, ClosedIccOpt.clampBelow_interval] at hEq
                split_ifs at hEq with hmax
                injection hEq with ha_eq hb_eq
                subst ha_eq; subst hb_eq
                obtain ⟨y₀', z₀', hyz', hV_, hV_ord⟩ :=
                  (ih i' j (by omega)).2 (le_of_lt hi') hj y₀ z₀ hyz hV
                obtain ⟨c', d', hcd', hE_, hc'_ord⟩ := hVfree_step hi hj c d hcd hE
                obtain ⟨hm_, _, hd'_eq⟩ := vertFree2D_endpoints hi hj A B ε_ c' d' hcd' hE_
                obtain ⟨td, _, htd⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
                  (fun t => vertRight A B (i' + 1) j t ε_)
                obtain ⟨_, _, hd_eq⟩ := vertFree2D_endpoints hi hj A B εs c d hcd hE
                have hd_le : d ≤ vertRight A B (i' + 1) j td εs := hd_eq ▸
                  Finset.inf'_le (f := fun t => vertRight A B (i' + 1) j t εs) (Finset.mem_univ td)
                have hy₀'_le_d' : y₀' ≤ d' := by
                  rw [hd'_eq.trans htd]
                  exact hV_ord ⟨i' + 1, Nat.lt_succ_of_le hi⟩ td ((hm_ td).trans hε_lt.le)
                    ((le_max_right c y₀).trans (hmax.trans hd_le))
                have hmax' : max c' y₀' ≤ d' := max_le hcd' hy₀'_le_d'
                cases hH_ : syncConstReachH A B ε_ i' j with
                | interval _ _ _ =>
                  have hEq_ : syncConstReachV A B ε_ (i' + 1) j = .interval c' d' hcd' := by
                    rw [syncConstReachV_succ_left A B ε_ i' hj, hH_,
                      ClosedIccOpt.propagateEdge_interval, hE_]
                  exact ⟨c', d', hcd', hEq_, fun i₂ t₂ hm₂ haR =>
                    hc'_ord i₂ t₂ hm₂ ((le_max_left c y₀).trans haR)⟩
                | empty =>
                  have hEq_ : syncConstReachV A B ε_ (i' + 1) j =
                      .interval (max c' y₀') d' hmax' := by
                    rw [syncConstReachV_succ_left A B ε_ i' hj, hH_,
                      ClosedIccOpt.propagateEdge_empty, hV_, hE_, ClosedIccOpt.clampBelow_interval]
                    simp only [hmax', ↓reduceDIte]
                  refine ⟨max c' y₀', d', hmax', hEq_, fun i₂ t₂ hm₂ haR => max_le ?_ ?_⟩
                  · exact hc'_ord i₂ t₂ hm₂ ((le_max_left c y₀).trans haR)
                  · exact hV_ord i₂ t₂ hm₂ ((le_max_right c y₀).trans haR)
  have hP1 : P - 1 < P := Nat.sub_lt hP Nat.zero_lt_one
  have hdec_εs : (syncConstDecideTimeM hP hQ A B εs).ret = true :=
    (syncConstDecide_iff hP hQ A B εs).mpr le_rfl
  rw [syncConstDecideTimeM_ret_iff] at hdec_εs
  cases hEnd : syncConstReachH A B εs (P - 1) Q with
  | empty => simp [hEnd] at hdec_εs
  | interval ae be hlee =>
    obtain ⟨ae', be', hlee', hEnd_, _⟩ :=
      (hDP ((P - 1) + Q) (P - 1) Q rfl).1 hP1 le_rfl ae be hlee hEnd
    have hPin : (P : ℝ) ∈ Set.Icc ((P - 1 : ℕ) : ℝ) (((P - 1 : ℕ) : ℝ) + 1) := by
      have hcast : ((P - 1 : ℕ) : ℝ) + 1 = (P : ℝ) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hP]
      exact ⟨by linarith, by linarith⟩
    have hPQ_s : ((P : ℝ), (Q : ℝ)) ∈ freeSpace2D A B εs :=
      (((syncConstReach_iff_reachable2D A B εs ((P - 1) + Q) (P - 1) Q rfl).1
        hP1 le_rfl (P : ℝ) hPin).mp hdec_εs).end_mem
    have hPQ_ : ((P : ℝ), (Q : ℝ)) ∈ freeSpace2D A B ε_ :=
      hvtx_free ⟨P, Nat.lt_succ_self P⟩ ⟨Q, Nat.lt_succ_self Q⟩ hPQ_s
    have hPin_reach : (P : ℝ) ∈ (syncConstReachH A B ε_ (P - 1) Q).toSet := by
      have hae'_prop : ae' ∈ (syncConstReachH A B ε_ (P - 1) Q).toSet := by
        rw [hEnd_, ClosedIccOpt.toSet_interval]; exact ⟨le_rfl, hlee'⟩
      have hae'_le : ae' ≤ (P : ℝ) := by
        have hmem := syncConstReachH_subset_Icc A B ε_ hP1 le_rfl hae'_prop
        have hcast : ((P - 1 : ℕ) : ℝ) + 1 = (P : ℝ) := by
          rw [← Nat.cast_add_one, Nat.sub_add_cancel hP]
        linarith [hmem.2]
      have hPQ_edge : (P : ℝ) ∈ (horizFree2D A B ε_ (P - 1) Q hP1).toSet := by
        rw [toSet_horizFree2D A B ε_ hP1 le_rfl]; exact ⟨hPin, hPQ_⟩
      have hstep := syncConstReachH_succ_right A B ε_ hP1 (Q - 1)
      rw [Nat.sub_add_cancel hQ] at hstep
      rw [hstep, ClosedIccOpt.mem_toSet_propagateEdge] at hae'_prop ⊢
      exact ⟨hPQ_edge, hae'_prop.2.imp id fun ⟨x₀, hx₀, hx₀le⟩ => ⟨x₀, hx₀, hx₀le.trans hae'_le⟩⟩
    have hεs_le : εs ≤ ε_ :=
      (syncConstDecide_iff hP hQ A B ε_).mp
        ((syncConstDecideTimeM_ret_iff hP hQ A B ε_).mpr hPin_reach)
    linarith

/-- **Section 3.1 (`main.tex:339–345`)**: The exact synchronous constant Fréchet distance
`syncConstFrechetDist A B` is a critical value of type (a), (b), or (c). -/
theorem syncConstFrechetDist_isCritical {P Q T : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (A : QuadMesh P T E) (B : QuadMesh Q T E) :
    IsSyncConstCritical A B (syncConstFrechetDist A B) := by
  by_contra hnot
  set εs := syncConstFrechetDist A B
  have hCrit_closed : IsClosed {ε : ℝ | IsSyncConstCritical A B ε} := by
    have h1 : IsClosed (⋃ p : Fin (P + 1) × Fin (Q + 1) × Fin (T + 1),
        {‖A.vertex p.1 p.2.2 - B.vertex p.2.1 p.2.2‖}) :=
      isClosed_iUnion_of_finite fun _ => isClosed_singleton
    have h2 : IsClosed (⋃ p : Fin P × Fin (Q + 1) × Fin (T + 1),
        {horizEdgeMin A B p.1.1 p.2.1.1 p.2.2}) :=
      isClosed_iUnion_of_finite fun _ => isClosed_singleton
    have h3 : IsClosed (⋃ p : Fin (P + 1) × Fin Q × Fin (T + 1),
        {vertEdgeMin A B p.1.1 p.2.1.1 p.2.2}) :=
      isClosed_iUnion_of_finite fun _ => isClosed_singleton
    have h4 : IsClosed (⋃ p : Fin P × Fin (Q + 1) × Fin (Q + 1) × Fin (T + 1) × Fin (T + 1),
        {ε : ℝ | horizEdgeMin A B p.1.1 p.2.1.1 p.2.2.2.1 ≤ ε ∧
          horizEdgeMin A B p.1.1 p.2.2.1.1 p.2.2.2.2 ≤ ε ∧
          horizLeft A B p.1.1 p.2.1.1 p.2.2.2.1 ε =
            horizRight A B p.1.1 p.2.2.1.1 p.2.2.2.2 ε}) :=
      isClosed_iUnion_of_finite fun p => by
        simp only [horizEdgeMin, horizLeft, horizRight, horizLayerSet_eq_sublevel]
        exact sublevel_LR_isClosed (by linarith)
          (((A.continuous_eval_left (p.2.2.2.1 : ℝ)).sub continuous_const).norm)
          (((A.continuous_eval_left (p.2.2.2.2 : ℝ)).sub continuous_const).norm)
          (convexOnIcc_horiz p.1.2 A B p.2.2.2.1) (convexOnIcc_horiz p.1.2 A B p.2.2.2.2)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have h5 : IsClosed (⋃ p : Fin (P + 1) × Fin (P + 1) × Fin Q × Fin (T + 1) × Fin (T + 1),
        {ε : ℝ | vertEdgeMin A B p.1.1 p.2.2.1.1 p.2.2.2.1 ≤ ε ∧
          vertEdgeMin A B p.2.1.1 p.2.2.1.1 p.2.2.2.2 ≤ ε ∧
          vertLeft A B p.1.1 p.2.2.1.1 p.2.2.2.1 ε =
            vertRight A B p.2.1.1 p.2.2.1.1 p.2.2.2.2 ε}) :=
      isClosed_iUnion_of_finite fun p => by
        simp only [vertEdgeMin, vertLeft, vertRight, vertLayerSet_eq_sublevel]
        exact sublevel_LR_isClosed (by linarith)
          ((continuous_const.sub (B.continuous_eval_left (p.2.2.2.1 : ℝ))).norm)
          ((continuous_const.sub (B.continuous_eval_left (p.2.2.2.2 : ℝ))).norm)
          (convexOnIcc_vert p.2.2.1.2 A B p.2.2.2.1) (convexOnIcc_vert p.2.2.1.2 A B p.2.2.2.2)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hEq : {ε : ℝ | IsSyncConstCritical A B ε} =
        (⋃ p : Fin (P + 1) × Fin (Q + 1) × Fin (T + 1),
          {‖A.vertex p.1 p.2.2 - B.vertex p.2.1 p.2.2‖}) ∪
        ((⋃ p : Fin P × Fin (Q + 1) × Fin (T + 1), {horizEdgeMin A B p.1.1 p.2.1.1 p.2.2}) ∪
        ((⋃ p : Fin (P + 1) × Fin Q × Fin (T + 1), {vertEdgeMin A B p.1.1 p.2.1.1 p.2.2}) ∪
        ((⋃ p : Fin P × Fin (Q + 1) × Fin (Q + 1) × Fin (T + 1) × Fin (T + 1),
          {ε : ℝ | horizEdgeMin A B p.1.1 p.2.1.1 p.2.2.2.1 ≤ ε ∧
            horizEdgeMin A B p.1.1 p.2.2.1.1 p.2.2.2.2 ≤ ε ∧
            horizLeft A B p.1.1 p.2.1.1 p.2.2.2.1 ε =
              horizRight A B p.1.1 p.2.2.1.1 p.2.2.2.2 ε}) ∪
        (⋃ p : Fin (P + 1) × Fin (P + 1) × Fin Q × Fin (T + 1) × Fin (T + 1),
          {ε : ℝ | vertEdgeMin A B p.1.1 p.2.2.1.1 p.2.2.2.1 ≤ ε ∧
            vertEdgeMin A B p.2.1.1 p.2.2.1.1 p.2.2.2.2 ≤ ε ∧
            vertLeft A B p.1.1 p.2.2.1.1 p.2.2.2.1 ε =
              vertRight A B p.2.1.1 p.2.2.1.1 p.2.2.2.2 ε})))) := by
      ext ε
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff,
        IsSyncConstCritical, Prod.exists]
    rw [hEq]
    exact h1.union (h2.union (h3.union (h4.union h5)))
  have hopen : IsOpen {ε : ℝ | ¬IsSyncConstCritical A B ε} := hCrit_closed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen εs hnot
  have hnocrit : ∀ ε ∈ Set.Ioo (εs - δ) (εs + δ), ¬IsSyncConstCritical A B ε := fun ε hε => by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hconst := syncConstDecide_const_on_open hP hQ A B hnocrit
    (ε₁ := εs - δ / 2) ⟨by linarith, by linarith⟩ (ε₂ := εs) ⟨by linarith, by linarith⟩
  have htrue : (syncConstDecideTimeM hP hQ A B εs).ret = true :=
    (syncConstDecide_iff hP hQ A B εs).mpr le_rfl
  rw [htrue] at hconst
  have hle : εs ≤ εs - δ / 2 := (syncConstDecide_iff hP hQ A B (εs - δ / 2)).mp hconst
  linarith

end Papers.arxiv_1507_03819
