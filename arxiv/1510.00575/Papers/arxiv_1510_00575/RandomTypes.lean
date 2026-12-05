module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Deprez, Mario V. Wüthrich,
   "Construction of Directed Assortative Configuration Graphs", arXiv:1510.00575v2,
   https://arxiv.org/abs/1510.00575v2. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1510_00575.Acceptance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Distribution of Randomly Sampled Node and Edge Types

This module formalizes the distributional limit theorem for uniformly sampled vertex and edge types
from Section 2 of *Construction of Directed Assortative Configuration Graphs* (`arXiv:1510.00575v2`
by Philippe Deprez and Mario V. Wüthrich):

1. **Joint sampling measures**: `nodeSamplePMF` (uniformly sampling $s$ vertices from a graph
   produced by the construction algorithm) and `edgeSamplePMF` (uniformly sampling $s$ directed
   edges from `constructedMultiDigraph`).
2. **Asymptotic independence and convergence in distribution (Theorem 2.3)**: convergence of
   bounded test-function expectations for $s$ uniformly sampled vertex types
   (`tendsto_expectation_nodeTypes`) and $s$ uniformly sampled edge types
   (`tendsto_expectation_edgeTypes`) to $s$ i.i.d. draws from $P$ and $Q$, respectively, as
   $N \to \infty$ for $\delta \in (1/2, 1)$.

## Main declarations

- `nodeSamplePMF`, `edgeSamplePMF`
- `tendsto_expectation_nodeTypes`, `tendsto_expectation_edgeTypes`

## Source correspondence

- `Final.tex`:
  - Section 2, Theorem 2.3: `tendsto_expectation_nodeTypes`,
    `tendsto_expectation_edgeTypes`.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1510_00575

section AsymptoticRandomTypes

noncomputable instance instDecidableEqConstructedEdge {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) (hN : ValidGraphSize J K δ N)
    {M : ℕ} (ω : AlgoSample J K (NPrime J K δ N) M) :
    DecidableEq (constructedMultiDigraph hJ hK P δ N hN ω).Edge :=
  inferInstanceAs (DecidableEq (Fin (algoEdgeCount P δ N ω)))

noncomputable instance instMeasurableSpaceConstructedEdge {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) (hN : ValidGraphSize J K δ N)
    {M : ℕ} (ω : AlgoSample J K (NPrime J K δ N) M) :
    MeasurableSpace (constructedMultiDigraph hJ hK P δ N hN ω).Edge :=
  inferInstanceAs (MeasurableSpace (Fin (algoEdgeCount P δ N ω)))

instance instDiscreteMeasurableSpaceConstructedEdge {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (δ : ℝ) (N : ℕ) (hN : ValidGraphSize J K δ N)
    {M : ℕ} (ω : AlgoSample J K (NPrime J K δ N) M) :
    DiscreteMeasurableSpace (constructedMultiDigraph hJ hK P δ N hN ω).Edge :=
  inferInstanceAs (DiscreteMeasurableSpace (Fin (algoEdgeCount P δ N ω)))

/-- Joint `PMF` sampling a graph from `algoPMF` and `s` vertices uniformly at random from `Fin N`.
-/
noncomputable def nodeSamplePMF (J K : ℕ) (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (δ : ℝ) (N s : ℕ) [NeZero N] :
    PMF (algoSampleAt J K P δ N × (Fin s → Fin N)) :=
  (algoPMF P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N))).bind
    fun ω ↦ (ProbabilityTheory.prodPMF fun _ : Fin s ↦ uniformPMF (Fin N)).map fun v ↦ (ω, v)

/-- Pointwise evaluation of `nodeSamplePMF`. -/
lemma nodeSamplePMF_apply (J K : ℕ) (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (δ : ℝ) (N s : ℕ) [NeZero N]
    (p : algoSampleAt J K P δ N × (Fin s → Fin N)) :
    nodeSamplePMF J K P Q δ N s p =
      algoPMF P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)) p.1 *
        ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin N)) p.2 := by
  rcases p with ⟨ω, v⟩
  rw [nodeSamplePMF, PMF.bind_apply, tsum_eq_single ω]
  · rw [PMF.map_apply, tsum_eq_single v]
    · simp
    · intro v' hne; simp [hne.symm]
  · intro ω' hne; simp only [PMF.map_apply, tsum_fintype, mul_eq_zero]
    exact Or.inr <| Finset.sum_eq_zero fun v' _ ↦
      ite_eq_right fun h ↦ hne (Prod.ext_iff.mp h).1.symm

/-- Joint `PMF` sampling a graph from `algoPMF` and `s` directed edges uniformly at random from
`constructedMultiDigraph`. -/
noncomputable def edgeSamplePMF {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) (δ : ℝ) (N : ℕ) (hN : ValidGraphSize J K δ N) (s : ℕ) :
    PMF (Σ ω : algoSampleAt J K P δ N,
      Fin s → (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).Edge) :=
  (algoPMF P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N))).bind
    fun ω ↦
      have : Nonempty
          (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).Edge := by
        change Nonempty (Fin (algoEdgeCount P δ N ω))
        exact ⟨⟨0, algoEdgeCount_pos P δ N
          (genEdgeCount_pos hPQ.meanOutDegree_pos (NDoublePrime_pos_of_valid hN)) ω⟩⟩
      (ProbabilityTheory.prodPMF fun _ : Fin s ↦
        uniformPMF (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).Edge).map
        fun e ↦ ⟨ω, e⟩

/-- Pointwise evaluation of `edgeSamplePMF`. -/
lemma edgeSamplePMF_apply {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) (δ : ℝ) (N : ℕ) (hN : ValidGraphSize J K δ N) (s : ℕ)
    (p : Σ ω : algoSampleAt J K P δ N,
      Fin s → (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).Edge) :
    edgeSamplePMF hPQ δ N hN s p =
      algoPMF P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)) p.1 *
        have : Nonempty
            (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN p.1).Edge := by
          change Nonempty (Fin (algoEdgeCount P δ N p.1))
          exact ⟨⟨0, algoEdgeCount_pos P δ N
            (genEdgeCount_pos hPQ.meanOutDegree_pos (NDoublePrime_pos_of_valid hN)) p.1⟩⟩
        ProbabilityTheory.prodPMF (fun _ : Fin s ↦
          uniformPMF (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN p.1).Edge)
          p.2 := by
  rcases p with ⟨ω, e⟩
  rw [edgeSamplePMF, PMF.bind_apply, tsum_eq_single ω]
  · dsimp only
    rw [PMF.map_apply, tsum_eq_single e]
    · simp
    · intro e' hne; simp [hne.symm]
  · intro ω' hne
    dsimp only
    rw [PMF.map_apply, tsum_fintype, mul_eq_zero]
    exact Or.inr <| Finset.sum_eq_zero fun e' _ ↦
      ite_eq_right fun h ↦ hne (Sigma.mk.inj h).1.symm

private lemma abs_sum_pmf_mul_le {Ω : Type*} [Fintype Ω] (ν : PMF Ω) {g : Ω → ℝ} {H : ℝ}
    (hg : ∀ x, |g x| ≤ H) : |∑ x : Ω, (ν x).toReal * g x| ≤ H := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ x : Ω, |(ν x).toReal * g x| ≤ ∑ x : Ω, (ν x).toReal * H := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hg x) ENNReal.toReal_nonneg
    _ = (∑ x : Ω, (ν x).toReal) * H := (Finset.sum_mul _ _ _).symm
    _ = H := by rw [ν.sum_toReal_eq_one, one_mul]

private lemma abs_sum_pmf_sub_le_of_eq_on {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    {f g : Ω → ℝ} {H : ℝ} (hf : ∀ x, |f x| ≤ H) (hg : ∀ x, |g x| ≤ H)
    (P_ok : Ω → Prop) [DecidablePred P_ok] (heq : ∀ x, P_ok x → f x = g x) :
    |∑ x : Ω, (ν x).toReal * f x - ∑ x : Ω, (ν x).toReal * g x| ≤
      2 * H * ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ P_ok x), (ν x).toReal := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hP : P_ok x
  · simp [heq x hP, hP]
  · rw [ite_eq_left hP, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hdiff : |f x - g x| ≤ 2 * H := by
      calc
        |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
        _ ≤ H + H := add_le_add (hf x) (hg x)
        _ = 2 * H := by ring
    nlinarith [ENNReal.toReal_nonneg (a := ν x)]

private lemma sum_uniform_fin_count_ge {m : ℕ} [NeZero m] (s K_e : ℕ) (hK : K_e ≤ m) :
    (∑ e : Fin s → Fin m,
      (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin m)) e).toReal *
        ∑ l : Fin s, if K_e ≤ (e l).val then (1 : ℝ) else 0) =
      (s : ℝ) * (((m - K_e : ℕ) : ℝ) / (m : ℝ)) := by
  let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ K_e ≤ i.val
  have hB : ∑ i ∈ B, (uniformPMF (Fin m) i).toReal = ((m - K_e : ℕ) : ℝ) / (m : ℝ) := by
    simp only [uniformPMF_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    congr 1
    have hcardB : B.card = m - K_e := by
      refine (Finset.card_bij (s := Finset.univ) (t := B)
        (fun j _ ↦ ⟨K_e + j.val, by omega⟩) ?_ ?_ ?_).symm.trans (Finset.card_fin _)
      · intro j _; simp [B]
      · intro j₁ _ j₂ _ h; ext; have := Fin.ext_iff.mp h; dsimp at this; omega
      · intro i hi
        have hge : K_e ≤ i.val := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val - K_e, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    exact Nat.cast_inj.mpr hcardB
  have hcard : ∀ e : Fin s → Fin m,
      (∑ l : Fin s, if K_e ≤ (e l).val then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun l : Fin s ↦ e l ∈ B).card : ℝ) := fun e ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [B]
  simp_rw [hcard]
  rw [sum_prodPMF_card_filter_mem (uniformPMF (Fin m)) B s, hB]

private lemma prob_not_forall_lt_le {m : ℕ} [NeZero m] (s K_e : ℕ) (hK : K_e ≤ m) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin s → Fin m ↦ ¬ ∀ l : Fin s, (e l).val < K_e),
      (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin m)) e).toReal) ≤
      (s : ℝ) * (((m - K_e : ℕ) : ℝ) / (m : ℝ)) := by
  classical
  set μ := ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin m))
  rw [← sum_uniform_fin_count_ge s K_e hK, Finset.sum_filter]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hnot : ¬ ∀ l : Fin s, (e l).val < K_e
  · rw [ite_eq_left hnot]
    push Not at hnot
    rcases hnot with ⟨l₀, hl₀⟩
    have hnn : ∀ l ∈ (Finset.univ : Finset (Fin s)),
        (0 : ℝ) ≤ if K_e ≤ (e l).val then (1 : ℝ) else 0 := fun _ _ ↦ by
      split_ifs <;> norm_num
    have hge1 : (1 : ℝ) ≤ ∑ l : Fin s, if K_e ≤ (e l).val then (1 : ℝ) else 0 := by
      calc
        (1 : ℝ) = if K_e ≤ (e l₀).val then (1 : ℝ) else 0 := by simp [hl₀]
        _ ≤ ∑ l : Fin s, if K_e ≤ (e l).val then (1 : ℝ) else 0 :=
              Finset.single_le_sum hnn (Finset.mem_univ l₀)
    nlinarith [ENNReal.toReal_nonneg (a := μ e)]
  · rw [ite_eq_right hnot]
    exact mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

private lemma one_sub_pow_le_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℕ) :
    1 - r ^ s ≤ (s : ℝ) * (1 - r) := by
  induction s with
  | zero => simp
  | succ k ih =>
    push_cast
    have hstep : 1 - r ^ (k + 1) = (1 - r ^ k) * r + (1 - r) := by ring
    have hk0 : 0 ≤ 1 - r ^ k := sub_nonneg.mpr (pow_le_one₀ hr0 hr1)
    nlinarith

private lemma sum_prodPMF_comp_injective_type0 {α : Type*} [Fintype α] (μ : PMF α)
    {s : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (v : Fin s → I) (hv : Function.Injective v) (g : (Fin s → α) → ℝ) :
    (∑ full : I → α, (ProbabilityTheory.prodPMF (fun _ : I ↦ μ) full).toReal *
      g (fun l ↦ full (v l))) =
    ∑ x : Fin s → α, (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ μ) x).toReal * g x := by
  induction s generalizing I with
  | zero =>
    have huniq : ∀ x : Fin 0 → α, x = Fin.elim0 := fun x ↦ funext fun i ↦ Fin.elim0 i
    have h1 : ∑ full : I → α, (ProbabilityTheory.prodPMF (fun _ : I ↦ μ) full).toReal = 1 :=
      (ProbabilityTheory.prodPMF fun _ : I ↦ μ).sum_toReal_eq_one
    have h2 : (ProbabilityTheory.prodPMF (fun _ : Fin 0 ↦ μ) Fin.elim0).toReal = 1 := by simp
    simp_rw [huniq]
    rw [← Finset.sum_mul, h1, one_mul, Finset.univ_unique, Finset.sum_singleton, h2, one_mul]
  | succ s ih =>
    let ΘI : I → Type _ := fun _ ↦ α
    let ΘS : Fin (s + 1) → Type _ := fun _ ↦ α
    let v' : Fin s → {i : I // i ≠ v 0} := fun l ↦ ⟨v l.succ, hv.ne (Fin.succ_ne_zero l)⟩
    have hv' : Function.Injective v' := fun l₁ l₂ h ↦
      Fin.succ_injective _ (hv (congrArg Subtype.val h))
    rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := ΘI) (v 0),
      ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := ΘS) 0]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [toReal_prodPMF_extendProfile, mul_assoc, ← Finset.mul_sum]
    congr 1
    let g' : (Fin s → α) → ℝ := fun y ↦ g (Fin.cases a y)
    have hcompL : ∀ xo : {i : I // i ≠ v 0} → α,
        g (fun l ↦ ProbabilityTheory.extendProfile (v 0) a xo (v l)) =
          g' (fun l ↦ xo (v' l)) := fun xo ↦ by
      congr 1; ext l
      refine Fin.cases ?_ ?_ l
      · simp [ProbabilityTheory.extendProfile_self]
      · intro j; simp [v', ProbabilityTheory.extendProfile_ne (hv.ne (Fin.succ_ne_zero j))]
    have hcompR : ∀ yo : {l : Fin (s + 1) // l ≠ 0} → α,
        g (ProbabilityTheory.extendProfile 0 a yo) =
          g' (fun l ↦ yo ⟨l.succ, Fin.succ_ne_zero l⟩) := fun yo ↦ by
      congr 1; ext l
      refine Fin.cases ?_ ?_ l
      · simp [ProbabilityTheory.extendProfile_self]
      · intro j; simp
    simp_rw [hcompL, hcompR]
    let f_succ : Fin s → {l : Fin (s + 1) // l ≠ 0} := fun l ↦ ⟨l.succ, Fin.succ_ne_zero l⟩
    have hinj_succ : Function.Injective f_succ := fun l₁ l₂ h ↦
      Fin.succ_injective _ (congrArg Subtype.val h)
    exact (ih v' hv' g').trans (ih f_succ hinj_succ g').symm

private lemma sum_prodPMF_comp_injective {α : Type*} [Fintype α] (μ : PMF α)
    {s : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (v : Fin s → I) (hv : Function.Injective v) (g : (Fin s → α) → ℝ) :
    (∑ full : I → α, (ProbabilityTheory.prodPMF (fun _ : I ↦ μ) full).toReal *
      g (fun l ↦ full (v l))) =
    ∑ x : Fin s → α, (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ μ) x).toReal * g x := by
  cases s with
  | zero =>
    have huniq : ∀ x : Fin 0 → α, x = Fin.elim0 := fun x ↦ funext fun i ↦ Fin.elim0 i
    have h1 : ∑ full : I → α, (ProbabilityTheory.prodPMF (fun _ : I ↦ μ) full).toReal = 1 :=
      (ProbabilityTheory.prodPMF fun _ : I ↦ μ).sum_toReal_eq_one
    have h2 : (ProbabilityTheory.prodPMF (fun _ : Fin 0 ↦ μ) Fin.elim0).toReal = 1 := by simp
    simp_rw [huniq]
    rw [← Finset.sum_mul, h1, one_mul, Finset.univ_unique, Finset.sum_singleton, h2, one_mul]
  | succ s =>
    let ΘI : I → Type _ := fun _ ↦ α
    let ΘS : Fin (s + 1) → Type _ := fun _ ↦ α
    let v' : Fin s → {i : I // i ≠ v 0} := fun l ↦ ⟨v l.succ, hv.ne (Fin.succ_ne_zero l)⟩
    have hv' : Function.Injective v' := fun l₁ l₂ h ↦
      Fin.succ_injective _ (hv (congrArg Subtype.val h))
    rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := ΘI) (v 0),
      ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := ΘS) 0]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [toReal_prodPMF_extendProfile, mul_assoc, ← Finset.mul_sum]
    congr 1
    let g' : (Fin s → α) → ℝ := fun y ↦ g (Fin.cases a y)
    have hcompL : ∀ xo : {i : I // i ≠ v 0} → α,
        g (fun l ↦ ProbabilityTheory.extendProfile (v 0) a xo (v l)) =
          g' (fun l ↦ xo (v' l)) := fun xo ↦ by
      congr 1; ext l
      refine Fin.cases ?_ ?_ l
      · simp [ProbabilityTheory.extendProfile_self]
      · intro j; simp [v', ProbabilityTheory.extendProfile_ne (hv.ne (Fin.succ_ne_zero j))]
    have hcompR : ∀ yo : {l : Fin (s + 1) // l ≠ 0} → α,
        g (ProbabilityTheory.extendProfile 0 a yo) =
          g' (fun l ↦ yo ⟨l.succ, Fin.succ_ne_zero l⟩) := fun yo ↦ by
      congr 1; ext l
      refine Fin.cases ?_ ?_ l
      · simp [ProbabilityTheory.extendProfile_self]
      · intro j; simp
    simp_rw [hcompL, hcompR]
    let f_succ : Fin s → {l : Fin (s + 1) // l ≠ 0} := fun l ↦ ⟨l.succ, Fin.succ_ne_zero l⟩
    have hinj_succ : Function.Injective f_succ := fun l₁ l₂ h ↦
      Fin.succ_injective _ (congrArg Subtype.val h)
    exact (sum_prodPMF_comp_injective μ v' hv' g').trans
      (sum_prodPMF_comp_injective_type0 μ f_succ hinj_succ g').symm

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

private lemma sum_prodPMF_uniform_not_injective_le {m : ℕ} [NeZero m] (s : ℕ) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin s → Fin m ↦ ¬ Function.Injective v),
      (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin m)) v).toReal) ≤
      (s : ℝ) ^ 2 / (m : ℝ) := by
  classical
  set ν := ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin m))
  have hpair : ∀ (l₁ l₂ : Fin s), l₁ ≠ l₂ →
      (∑ v ∈ Finset.univ.filter (fun v : Fin s → Fin m ↦ v l₁ = v l₂), (ν v).toReal) ≤
        1 / (m : ℝ) := fun l₁ l₂ hne ↦ by
    let Θ : Fin s → Type _ := fun _ ↦ Fin m
    have hrew : (∑ v ∈ Finset.univ.filter (fun v : Fin s → Fin m ↦ v l₁ = v l₂), (ν v).toReal) =
        ∑ v : Fin s → Fin m, (ν v).toReal * if v l₁ = v l₂ then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_; split_ifs <;> simp
    rw [hrew, ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := Θ) l₁]
    have hterm : ∀ a : Fin m,
        (∑ xo : ProbabilityTheory.OtherTypes Θ l₁,
          (ν (ProbabilityTheory.extendProfile l₁ a xo)).toReal *
            if ProbabilityTheory.extendProfile l₁ a xo l₁ =
              ProbabilityTheory.extendProfile l₁ a xo l₂ then (1 : ℝ) else 0) =
          (1 / (m : ℝ)) * (1 / (m : ℝ)) := fun a ↦ by
      dsimp only [Θ, ν]
      have h2 : ∀ xo : ProbabilityTheory.OtherTypes Θ l₁,
          (ProbabilityTheory.extendProfile l₁ a xo l₁ =
            ProbabilityTheory.extendProfile l₁ a xo l₂) ↔ xo ⟨l₂, hne.symm⟩ = a := fun xo ↦ by
        have hself : ProbabilityTheory.extendProfile l₁ a xo l₁ = a :=
          ProbabilityTheory.extendProfile_self l₁ a xo
        have hne_app : ProbabilityTheory.extendProfile l₁ a xo l₂ = xo ⟨l₂, hne.symm⟩ :=
          ProbabilityTheory.extendProfile_ne hne.symm a xo
        rw [hself, hne_app]
        exact eq_comm
      simp_rw [toReal_prodPMF_extendProfile, h2, mul_assoc, ← Finset.mul_sum]
      have hu : (uniformPMF (Fin m) a).toReal = 1 / (m : ℝ) := by
        simp [uniformPMF_apply]
      rw [hu]; congr 1
      have hsingle : ∀ xo : {l : Fin s // l ≠ l₁} → Fin m,
          (if xo ⟨l₂, hne.symm⟩ = a then (1 : ℝ) else 0) =
            if xo ⟨l₂, hne.symm⟩ ∈ ({a} : Finset (Fin m)) then 1 else 0 := fun _ ↦ by
        simp only [Finset.mem_singleton]
      simp_rw [hsingle]
      simp only [sum_prodPMF_indicator, Finset.sum_singleton, uniformPMF_apply,
        Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have heq : (m : ℝ) * ((1 / (m : ℝ)) * (1 / (m : ℝ))) = 1 / (m : ℝ) := by field_simp
    linarith
  have hcov : Finset.univ.filter (fun v : Fin s → Fin m ↦ ¬ Function.Injective v) ⊆
      Finset.univ.biUnion fun l₁ : Fin s ↦
        (Finset.univ.erase l₁).biUnion fun l₂ ↦
          Finset.univ.filter fun v : Fin s → Fin m ↦ v l₁ = v l₂ := by
    intro v hv
    have hnot : ¬ Function.Injective v := (Finset.mem_filter.mp hv).2
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨l₁, l₂, heq, hne⟩
    exact Finset.mem_biUnion.mpr ⟨l₁, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩⟩
  calc
    ∑ v ∈ Finset.univ.filter (fun v : Fin s → Fin m ↦ ¬ Function.Injective v), (ν v).toReal
        ≤ ∑ v ∈ Finset.univ.biUnion (fun l₁ : Fin s ↦
            (Finset.univ.erase l₁).biUnion fun l₂ ↦
              Finset.univ.filter fun v : Fin s → Fin m ↦ v l₁ = v l₂), (ν v).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ ENNReal.toReal_nonneg
    _ ≤ ∑ l₁ : Fin s, ∑ v ∈ (Finset.univ.erase l₁).biUnion (fun l₂ ↦
          Finset.univ.filter fun v : Fin s → Fin m ↦ v l₁ = v l₂), (ν v).toReal :=
          sum_biUnion_le_of_nonneg _ _ fun _ ↦ ENNReal.toReal_nonneg
    _ ≤ ∑ l₁ : Fin s, ∑ l₂ ∈ Finset.univ.erase l₁,
          ∑ v ∈ Finset.univ.filter (fun v : Fin s → Fin m ↦ v l₁ = v l₂), (ν v).toReal :=
          Finset.sum_le_sum fun _ _ ↦ sum_biUnion_le_of_nonneg _ _ fun _ ↦ ENNReal.toReal_nonneg
    _ ≤ ∑ l₁ : Fin s, ∑ _l₂ ∈ Finset.univ.erase l₁, (1 / (m : ℝ)) :=
          Finset.sum_le_sum fun l₁ _ ↦ Finset.sum_le_sum fun l₂ hl₂ ↦
            hpair l₁ l₂ (Finset.ne_of_mem_erase hl₂).symm
    _ ≤ (s : ℝ) ^ 2 / (m : ℝ) := by
          have hcard_le : ∀ l₁ : Fin s, ((Finset.univ.erase l₁).card : ℝ) ≤ (s : ℝ) := fun _ ↦ by
            exact_mod_cast (Finset.card_erase_le.trans (Finset.card_fin s).le)
          simp_rw [Finset.sum_const, nsmul_eq_mul]
          calc
            ∑ l₁ : Fin s, ((Finset.univ.erase l₁).card : ℝ) * (1 / (m : ℝ))
                ≤ ∑ _l₁ : Fin s, (s : ℝ) * (1 / (m : ℝ)) :=
                  Finset.sum_le_sum fun l₁ _ ↦
                    mul_le_mul_of_nonneg_right (hcard_le l₁) (by positivity)
            _ = (s : ℝ) ^ 2 / (m : ℝ) := by
                  rw [Finset.sum_const, Finset.card_fin s, nsmul_eq_mul]; ring

private lemma sum_splice_prodPMF {α : Type*} [Fintype α] (μ : PMF α)
    {N N' : ℕ} (hN' : N' ≤ N) (f : (Fin N → α) → ℝ) :
    (∑ nc : Fin N' → α, ∑ buf : Fin (N - N') → α,
      (ProbabilityTheory.prodPMF (fun _ : Fin N' ↦ μ) nc).toReal *
        (ProbabilityTheory.prodPMF (fun _ : Fin (N - N') ↦ μ) buf).toReal *
        f (fun i : Fin N ↦ if hi : i.val < N' then nc ⟨i.val, hi⟩
          else buf ⟨i.val - N', by omega⟩)) =
      ∑ full : Fin N → α, (ProbabilityTheory.prodPMF (fun _ : Fin N ↦ μ) full).toReal * f full := by
  let eIdx : Fin N' ⊕ Fin (N - N') ≃ Fin N :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hN')).toEquiv
  let eFun : (Fin N' → α) × (Fin (N - N') → α) ≃ (Fin N → α) :=
    { toFun := fun p i ↦ if hi : i.val < N' then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - N', by omega⟩
      invFun := fun full ↦ (fun i ↦ full ⟨i.val, by omega⟩, fun j ↦ full ⟨N' + j.val, by omega⟩)
      left_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp
      right_inv := fun full ↦ by
        ext i; dsimp only; split_ifs with hi
        · rfl
        · congr 1; ext; dsimp only; omega }
  have hprod_sum :
      (∑ p : (Fin N' → α) × (Fin (N - N') → α),
        (ProbabilityTheory.prodPMF (fun _ : Fin N' ↦ μ) p.1).toReal *
          (ProbabilityTheory.prodPMF (fun _ : Fin (N - N') ↦ μ) p.2).toReal *
          f (eFun p)) =
      ∑ nc : Fin N' → α, ∑ buf : Fin (N - N') → α,
        (ProbabilityTheory.prodPMF (fun _ : Fin N' ↦ μ) nc).toReal *
          (ProbabilityTheory.prodPMF (fun _ : Fin (N - N') ↦ μ) buf).toReal *
          f (fun i : Fin N ↦ if hi : i.val < N' then nc ⟨i.val, hi⟩
            else buf ⟨i.val - N', by omega⟩) :=
    Fintype.sum_prod_type _
  refine hprod_sum.symm.trans (Eq.trans ?_ (eFun.sum_comp
    fun full ↦ (ProbabilityTheory.prodPMF (fun _ : Fin N ↦ μ) full).toReal * f full))
  refine Finset.sum_congr rfl fun ⟨nc, buf⟩ _ ↦ ?_
  congr 1
  simp_rw [ProbabilityTheory.toReal_prodPMF_apply]
  rw [← eIdx.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hl : (eIdx (.inl i)).val < N' := by simp [eIdx, finSumFinEquiv]
    have heq : (⟨(eIdx (.inl i)).val, hl⟩ : Fin N') = i := by ext; simp [eIdx, finSumFinEquiv]
    change (μ (nc i)).toReal =
      (μ (if hi : (eIdx (.inl i)).val < N' then nc ⟨(eIdx (.inl i)).val, hi⟩
        else buf ⟨(eIdx (.inl i)).val - N', by omega⟩)).toReal
    rw [dite_eq_left hl, heq]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hr : ¬ (eIdx (.inr j)).val < N' := by simp [eIdx, finSumFinEquiv]
    have heq : (⟨(eIdx (.inr j)).val - N', by omega⟩ : Fin (N - N')) = j := by
      ext; simp [eIdx, finSumFinEquiv]
    change (μ (buf j)).toReal =
      (μ (if hi : (eIdx (.inr j)).val < N' then nc ⟨(eIdx (.inr j)).val, hi⟩
        else buf ⟨(eIdx (.inr j)).val - N', by omega⟩)).toReal
    rw [dite_eq_right hr, heq]

/-- Convergence in distribution of $s$ uniformly sampled vertex types of `constructedMultiDigraph`
to $s$ i.i.d. $P$-distributed random variables as $N \to \infty$. -/
theorem tendsto_expectation_nodeTypes {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (s : ℕ) (u : (Fin s → ℕ × ℕ) → ℝ) (H : ℝ) (hu : ∀ x, |u x| ≤ H) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        have : NeZero N := ⟨by
          have := two_le_of_validGraphSize hPQ.one_le_left hPQ.one_le_right hN; omega⟩
        ∫ p : algoSampleAt J K P δ N × (Fin s → Fin N),
          u (fun l : Fin s ↦
            (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN p.1).nodeType
              (p.2 l))
          ∂(nodeSamplePMF J K P Q δ N s).toMeasure
      else 0)
      atTop
      (nhds (∫ x : Fin s → Fin (J + 1) × Fin (K + 1),
        u (fun l : Fin s ↦ ((x l).1.val, (x l).2.val))
        ∂(ProbabilityTheory.prodPMF fun _ : Fin s ↦ P).toMeasure)) := by
  classical
  have hH : 0 ≤ H := (abs_nonneg (u 0)).trans (hu 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set E_lim := ∫ x : Fin s → Fin (J + 1) × Fin (K + 1),
    u (fun l : Fin s ↦ ((x l).1.val, (x l).2.val))
    ∂(ProbabilityTheory.prodPMF fun _ : Fin s ↦ P).toMeasure
  have hE_lim : E_lim = ∑ x : Fin s → Fin (J + 1) × Fin (K + 1),
      (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ P) x).toReal *
        u (fun l : Fin s ↦ ((x l).1.val, (x l).2.val)) :=
    pmf_integral_eq_sum _ _
  have hbound_lim : Tendsto (fun N : ℕ ↦
      2 * H * (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
      2 * H * (s : ℝ) * (((N - NPrime J K δ N : ℕ) : ℝ) / (N : ℝ)) +
      2 * H * ((s : ℝ) ^ 2 / (N : ℝ))) atTop (nhds 0) := by
    have h1 := (tendsto_prob_not_isAccepted hPQ hδ).const_mul (2 * H)
    have h2 := (tendsto_sub_NPrime_div_natCast J K hδ.2).const_mul (2 * H * (s : ℝ))
    have h3 : Tendsto (fun N : ℕ ↦ 2 * H * ((s : ℝ) ^ 2 / (N : ℝ))) atTop (nhds 0) := by
      have hr : ∀ N : ℕ, 2 * H * ((s : ℝ) ^ 2 / (N : ℝ)) =
          (2 * H * (s : ℝ) ^ 2) * (N : ℝ) ^ (-(1 : ℝ)) := fun N ↦ by
        rw [Real.rpow_neg_one]; ring
      simp_rw [hr]
      simpa using (tendsto_natCast_rpow_neg_atTop zero_lt_one).const_mul (2 * H * (s : ℝ) ^ 2)
    simpa using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_validGraphSize J K hδ.2] with N hN
  rw [dite_eq_left hN, Real.norm_eq_abs]
  have hN2 : 2 ≤ N := two_le_of_validGraphSize hPQ.one_le_left hPQ.one_le_right hN
  have : NeZero N := ⟨by omega⟩
  set N' := NPrime J K δ N
  set M := genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)
  set μ_alg := algoPMF P Q N' M
  set μ_v := ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin N))
  set μ_buf := ProbabilityTheory.prodPMF (fun _ : Fin (N - N') ↦ P)
  let G := fun ω : algoSampleAt J K P δ N ↦
    constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω
  let splice : (Fin N' → Fin (J + 1) × Fin (K + 1)) →
      (Fin (N - N') → Fin (J + 1) × Fin (K + 1)) →
      Fin N → Fin (J + 1) × Fin (K + 1) :=
    fun nc buf i ↦ if hi : i.val < N' then nc ⟨i.val, hi⟩ else buf ⟨i.val - N', by omega⟩
  have hE_alg :
      (∫ p : algoSampleAt J K P δ N × (Fin s → Fin N),
        u (fun l : Fin s ↦ (G p.1).nodeType (p.2 l))
        ∂(nodeSamplePMF J K P Q δ N s).toMeasure) =
      ∑ ω : algoSampleAt J K P δ N, ∑ v : Fin s → Fin N,
        (μ_alg ω).toReal * (μ_v v).toReal * u (fun l : Fin s ↦ (G ω).nodeType (v l)) := by
    rw [pmf_integral_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [nodeSamplePMF_apply, ENNReal.toReal_mul]
  let E_tilde : ℝ := ∑ ω : algoSampleAt J K P δ N, ∑ buf : Fin (N - N') → Fin (J + 1) × Fin (K + 1),
    ∑ v : Fin s → Fin N,
      (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
        u (fun l : Fin s ↦
          ((splice ω.nodeChoices buf (v l)).1.val, (splice ω.nodeChoices buf (v l)).2.val))
  have hterm1 : |∑ ω : algoSampleAt J K P δ N, ∑ v : Fin s → Fin N,
      (μ_alg ω).toReal * (μ_v v).toReal * u (fun l : Fin s ↦ (G ω).nodeType (v l)) - E_tilde| ≤
      2 * H * (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
      2 * H * (s : ℝ) * (((N - N' : ℕ) : ℝ) / (N : ℝ)) := by
    have hbuf1 : ∑ buf : Fin (N - N') → Fin (J + 1) × Fin (K + 1), (μ_buf buf).toReal = 1 :=
      μ_buf.sum_toReal_eq_one
    have hrew_alg :
        (∑ ω : algoSampleAt J K P δ N, ∑ v : Fin s → Fin N,
          (μ_alg ω).toReal * (μ_v v).toReal * u (fun l : Fin s ↦ (G ω).nodeType (v l))) =
        ∑ ω : algoSampleAt J K P δ N, ∑ buf : Fin (N - N') → Fin (J + 1) × Fin (K + 1),
          ∑ v : Fin s → Fin N,
            (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
              u (fun l : Fin s ↦ (G ω).nodeType (v l)) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hfac : ∀ buf : Fin (N - N') → Fin (J + 1) × Fin (K + 1),
          (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
            u (fun l : Fin s ↦ (G ω).nodeType (v l)) =
          ((μ_alg ω).toReal * (μ_v v).toReal * u (fun l : Fin s ↦ (G ω).nodeType (v l))) *
            (μ_buf buf).toReal := fun _ ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, hbuf1, mul_one]
    rw [hrew_alg, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [← Finset.sum_sub_distrib]
    have hper_ω : ∀ ω : algoSampleAt J K P δ N,
        |∑ buf : Fin (N - N') → Fin (J + 1) × Fin (K + 1), ∑ v : Fin s → Fin N,
          ((μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
            u (fun l : Fin s ↦ (G ω).nodeType (v l)) -
          (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
            u (fun l : Fin s ↦
              ((splice ω.nodeChoices buf (v l)).1.val,
                (splice ω.nodeChoices buf (v l)).2.val)))| ≤
          if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
            (μ_alg ω).toReal * (2 * H * (s : ℝ) * (((N - N' : ℕ) : ℝ) / (N : ℝ)))
          else (μ_alg ω).toReal * (2 * H) := fun ω ↦ by
      by_cases hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices
      · rw [ite_eq_left hAcc]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_buf : ∀ buf : Fin (N - N') → Fin (J + 1) × Fin (K + 1),
            |∑ v : Fin s → Fin N,
              ((μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
                u (fun l : Fin s ↦ (G ω).nodeType (v l)) -
              (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
                u (fun l : Fin s ↦
                  ((splice ω.nodeChoices buf (v l)).1.val,
                    (splice ω.nodeChoices buf (v l)).2.val)))| ≤
              (μ_alg ω).toReal * (μ_buf buf).toReal *
                (2 * H * (s : ℝ) * (((N - N' : ℕ) : ℝ) / (N : ℝ))) := fun buf ↦ by
          have hpull : ∀ f : (Fin s → Fin N) → ℝ,
              (∑ v : Fin s → Fin N,
                (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal * f v) =
              ((μ_alg ω).toReal * (μ_buf buf).toReal) *
                ∑ v : Fin s → Fin N, (μ_v v).toReal * f v := fun f ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [Finset.sum_sub_distrib, hpull, hpull, ← mul_sub, abs_mul,
            abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          have hsub_le := abs_sum_pmf_sub_le_of_eq_on μ_v
            (fun v ↦ hu (fun l ↦ (G ω).nodeType (v l)))
            (fun v ↦ hu (fun l ↦
              ((splice ω.nodeChoices buf (v l)).1.val, (splice ω.nodeChoices buf (v l)).2.val)))
            (fun v : Fin s → Fin N ↦ ∀ l : Fin s, (v l).val < N')
            (fun v hall ↦ by
              congr 1; funext l
              rw [constructedMultiDigraph_nodeType_lt_of_accepted hPQ.one_le_left
                hPQ.one_le_right hN hAcc (hall l)]
              dsimp only [splice]; rw [dite_eq_left (hall l)])
          have hcnt := prob_not_forall_lt_le (m := N) s N' (NPrime_le J K δ N)
          nlinarith
        refine (Finset.sum_le_sum fun buf _ ↦ hper_buf buf).trans ?_
        have hfac : ∀ buf : Fin (N - N') → Fin (J + 1) × Fin (K + 1),
            (μ_alg ω).toReal * (μ_buf buf).toReal *
              (2 * H * (s : ℝ) * (((N - N' : ℕ) : ℝ) / (N : ℝ))) =
            ((μ_alg ω).toReal * (2 * H * (s : ℝ) * (((N - N' : ℕ) : ℝ) / (N : ℝ)))) *
              (μ_buf buf).toReal := fun _ ↦ by ring
        simp_rw [hfac, ← Finset.mul_sum, hbuf1, mul_one]; exact le_rfl
      · rw [ite_eq_right hAcc]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_buf : ∀ buf : Fin (N - N') → Fin (J + 1) × Fin (K + 1),
            |∑ v : Fin s → Fin N,
              ((μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
                u (fun l : Fin s ↦ (G ω).nodeType (v l)) -
              (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
                u (fun l : Fin s ↦
                  ((splice ω.nodeChoices buf (v l)).1.val,
                    (splice ω.nodeChoices buf (v l)).2.val)))| ≤
              ((μ_alg ω).toReal * (2 * H)) * (μ_buf buf).toReal := fun buf ↦ by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hle : ∑ v : Fin s → Fin N,
              |(μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
                u (fun l : Fin s ↦ (G ω).nodeType (v l)) -
              (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
                u (fun l : Fin s ↦
                  ((splice ω.nodeChoices buf (v l)).1.val,
                    (splice ω.nodeChoices buf (v l)).2.val))| ≤
              ((μ_alg ω).toReal * (μ_buf buf).toReal * (2 * H)) *
                ∑ v : Fin s → Fin N, (μ_v v).toReal := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg
              ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)]
            have hdiff : |u (fun l ↦ (G ω).nodeType (v l)) -
                u (fun l ↦ ((splice ω.nodeChoices buf (v l)).1.val,
                  (splice ω.nodeChoices buf (v l)).2.val))| ≤ 2 * H := by
              calc
                |u _ - u _| ≤ |u _| + |u _| := abs_sub _ _
                _ ≤ H + H := add_le_add (hu _) (hu _)
                _ = 2 * H := by ring
            have hnn : 0 ≤ (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal :=
              mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                ENNReal.toReal_nonneg
            calc
              (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
                  |u (fun l ↦ (G ω).nodeType (v l)) -
                    u (fun l ↦ ((splice ω.nodeChoices buf (v l)).1.val,
                      (splice ω.nodeChoices buf (v l)).2.val))|
                  ≤ (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal * (2 * H) :=
                    mul_le_mul_of_nonneg_left hdiff hnn
              _ = ((μ_alg ω).toReal * (μ_buf buf).toReal * (2 * H)) * (μ_v v).toReal := by ring
          refine hle.trans ?_
          rw [μ_v.sum_toReal_eq_one, mul_one]; ring_nf; exact le_rfl
        refine (Finset.sum_le_sum fun buf _ ↦ hper_buf buf).trans ?_
        rw [← Finset.mul_sum, hbuf1, mul_one]
    refine (Finset.sum_le_sum fun ω _ ↦ hper_ω ω).trans ?_
    rw [Finset.sum_ite]
    have hacc_le : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
        IsAccepted P δ N ω.nodeChoices ω.edgeChoices),
        (μ_alg ω).toReal * (2 * H * (s : ℝ) * (((N - N' : ℕ) : ℝ) / (N : ℝ)))) ≤
        2 * H * (s : ℝ) * (((N - N' : ℕ) : ℝ) / (N : ℝ)) := by
      rw [← Finset.sum_mul]
      have hle1 : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
          IsAccepted P δ N ω.nodeChoices ω.edgeChoices), (μ_alg ω).toReal) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq μ_alg.sum_toReal_eq_one
      have hfac_nonneg : 0 ≤ 2 * H * (s : ℝ) * (((N - N' : ℕ) : ℝ) / (N : ℝ)) := by positivity
      nlinarith
    have hrej_eq : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
        ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices), (μ_alg ω).toReal * (2 * H)) =
        2 * H * (algoMeasureAt J K P Q δ N).real
          {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} := by
      rw [algoMeasureAt_def, algoMeasure_def, pmf_measureReal_eq_sum, ← Finset.sum_mul, mul_comm]
      rfl
    linarith
  have hE_tilde_eq : E_tilde =
      ∑ v : Fin s → Fin N, (μ_v v).toReal *
        ∑ full : Fin N → Fin (J + 1) × Fin (K + 1),
          (ProbabilityTheory.prodPMF (fun _ : Fin N ↦ P) full).toReal *
            u (fun l : Fin s ↦ ((full (v l)).1.val, (full (v l)).2.val)) := by
    dsimp only [E_tilde]
    rw [Finset.sum_comm]
    have hswap : ∀ buf : Fin (N - N') → Fin (J + 1) × Fin (K + 1),
        (∑ ω : algoSampleAt J K P δ N, ∑ v : Fin s → Fin N,
          (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
            u (fun l : Fin s ↦
              ((splice ω.nodeChoices buf (v l)).1.val, (splice ω.nodeChoices buf (v l)).2.val))) =
        ∑ v : Fin s → Fin N, ∑ ω : algoSampleAt J K P δ N,
          (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
            u (fun l : Fin s ↦
              ((splice ω.nodeChoices buf (v l)).1.val,
                (splice ω.nodeChoices buf (v l)).2.val)) := fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hmarg : ∀ buf : Fin (N - N') → Fin (J + 1) × Fin (K + 1),
        (∑ ω : algoSampleAt J K P δ N,
          (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
            u (fun l : Fin s ↦
              ((splice ω.nodeChoices buf (v l)).1.val, (splice ω.nodeChoices buf (v l)).2.val))) =
        (μ_v v).toReal * ∑ nc : Fin N' → Fin (J + 1) × Fin (K + 1),
          (ProbabilityTheory.prodPMF (fun _ : Fin N' ↦ P) nc).toReal * (μ_buf buf).toReal *
            u (fun l : Fin s ↦
              ((splice nc buf (v l)).1.val, (splice nc buf (v l)).2.val)) := fun buf ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : algoSampleAt J K P δ N ↦ ω.nodeChoices)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun nc _ ↦ ?_
      have hprob_nc : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
          ω.nodeChoices = nc), (μ_alg ω).toReal) =
          (ProbabilityTheory.prodPMF (fun _ : Fin N' ↦ P) nc).toReal := by
        have h1 := algoMeasure_real_nodeChoices P Q (M := M) (fun f ↦ f = nc)
        rw [algoMeasure_def, pmf_measureReal_eq_sum, pmf_measureReal_eq_sum] at h1
        have hsing : (Finset.univ.filter fun f : Fin N' → Fin (J + 1) × Fin (K + 1) ↦
            f ∈ {nc' | nc' = nc}) = {nc} := by ext f; simp
        rw [hsing, Finset.sum_singleton] at h1; exact h1
      have hpull : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
          ω.nodeChoices = nc),
          (μ_alg ω).toReal * (μ_buf buf).toReal * (μ_v v).toReal *
            u (fun l : Fin s ↦
              ((splice ω.nodeChoices buf (v l)).1.val, (splice ω.nodeChoices buf (v l)).2.val))) =
          (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
            ω.nodeChoices = nc), (μ_alg ω).toReal) *
            ((μ_buf buf).toReal * (μ_v v).toReal *
              u (fun l : Fin s ↦
                ((splice nc buf (v l)).1.val, (splice nc buf (v l)).2.val))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hnc : ω.nodeChoices = nc := (Finset.mem_filter.mp hω).2
        rw [hnc]; ring
      rw [hpull, hprob_nc]; ring
    simp_rw [hmarg, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact sum_splice_prodPMF P (NPrime_le J K δ N)
      fun full ↦ u (fun l : Fin s ↦ ((full (v l)).1.val, (full (v l)).2.val))
  have hterm2 : |E_tilde - E_lim| ≤ 2 * H * ((s : ℝ) ^ 2 / (N : ℝ)) := by
    rw [hE_tilde_eq]
    have hE_lim_v : E_lim = ∑ v : Fin s → Fin N, (μ_v v).toReal * E_lim := by
      rw [← Finset.sum_mul, μ_v.sum_toReal_eq_one, one_mul]
    rw [hE_lim_v]
    have hsub := abs_sum_pmf_sub_le_of_eq_on μ_v
      (fun v : Fin s → Fin N ↦ abs_sum_pmf_mul_le (ProbabilityTheory.prodPMF fun _ : Fin N ↦ P)
        fun full ↦ hu (fun l ↦ ((full (v l)).1.val, (full (v l)).2.val)))
      (fun _ ↦ by
        rw [hE_lim]
        exact abs_sum_pmf_mul_le (ProbabilityTheory.prodPMF fun _ : Fin s ↦ P)
          fun x ↦ hu (fun l ↦ ((x l).1.val, (x l).2.val)))
      (fun v : Fin s → Fin N ↦ Function.Injective v)
      (fun v hinj ↦ (sum_prodPMF_comp_injective P v hinj
        fun x : Fin s → Fin (J + 1) × Fin (K + 1) ↦
          u (fun l : Fin s ↦ ((x l).1.val, (x l).2.val))).trans hE_lim.symm)
    exact hsub.trans (mul_le_mul_of_nonneg_left (sum_prodPMF_uniform_not_injective_le s)
      (by positivity))
  rw [hE_alg]
  calc
    |∑ ω, ∑ v, _ - E_lim| ≤ |∑ ω, ∑ v, _ - E_tilde| + |E_tilde - E_lim| :=
      abs_sub_le _ _ _
    _ ≤ (2 * H * (algoMeasureAt J K P Q δ N).real
          {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
        2 * H * (s : ℝ) * (((N - N' : ℕ) : ℝ) / (N : ℝ))) +
        2 * H * ((s : ℝ) ^ 2 / (N : ℝ)) := add_le_add hterm1 hterm2

/-- Convergence in distribution of $s$ uniformly sampled edge types of `constructedMultiDigraph`
to $s$ i.i.d. $Q$-distributed random variables as $N \to \infty$. -/
theorem tendsto_expectation_edgeTypes {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (s : ℕ) (u : (Fin s → ℕ × ℕ) → ℝ) (H : ℝ) (hu : ∀ x, |u x| ≤ H) :
    Tendsto (fun N : ℕ ↦
      if hN : ValidGraphSize J K δ N then
        ∫ p : Σ ω : algoSampleAt J K P δ N,
            Fin s → (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).Edge,
          u (fun l : Fin s ↦
            (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN p.1).edgeType
              (p.2 l))
          ∂(edgeSamplePMF hPQ δ N hN s).toMeasure
      else 0)
      atTop
      (nhds (∫ y : Fin s → Fin K × Fin J,
        u (fun l : Fin s ↦ ((y l).1.val + 1, (y l).2.val + 1))
        ∂(ProbabilityTheory.prodPMF fun _ : Fin s ↦ Q).toMeasure)) := by
  classical
  have hH : 0 ≤ H := (abs_nonneg (u 0)).trans (hu 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set E_lim := ∫ y : Fin s → Fin K × Fin J,
    u (fun l : Fin s ↦ ((y l).1.val + 1, (y l).2.val + 1))
    ∂(ProbabilityTheory.prodPMF fun _ : Fin s ↦ Q).toMeasure
  have hE_lim : E_lim = ∑ y : Fin s → Fin K × Fin J,
      (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ Q) y).toReal *
        u (fun l : Fin s ↦ ((y l).1.val + 1, (y l).2.val + 1)) :=
    pmf_integral_eq_sum _ _
  let R : ℕ := K ^ 2 + J ^ 2
  have hbound_lim : Tendsto (fun N : ℕ ↦
      4 * H * (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
      (4 * H * (s : ℝ) * (R : ℝ) + 2 * H * (s : ℝ) ^ 2) *
        (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) : ℝ)⁻¹) atTop (nhds 0) := by
    have h1 := (tendsto_prob_not_isAccepted hPQ hδ).const_mul (4 * H)
    have h2 : Tendsto (fun N : ℕ ↦
        (4 * H * (s : ℝ) * (R : ℝ) + 2 * H * (s : ℝ) ^ 2) *
          (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) : ℝ)⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_genEdgeCount_atTop hPQ hδ.2)).const_mul
        (4 * H * (s : ℝ) * (R : ℝ) + 2 * H * (s : ℝ) ^ 2)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_validGraphSize J K hδ.2] with N hN
  rw [dite_eq_left hN, Real.norm_eq_abs]
  set N' := NPrime J K δ N
  set M := genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)
  have hMpos : 0 < M := genEdgeCount_pos hPQ.meanOutDegree_pos (NDoublePrime_pos_of_valid hN)
  have hMR : M ≤ M + R := Nat.le_add_right M R
  have : NeZero (M + R) := ⟨by omega⟩
  set μ_alg := algoPMF P Q N' M
  set μ_ebuf := ProbabilityTheory.prodPMF (fun _ : Fin ((M + R) - M) ↦ Q)
  let G := fun ω : algoSampleAt J K P δ N ↦
    constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω
  let spliceE : (Fin M → Fin K × Fin J) → (Fin ((M + R) - M) → Fin K × Fin J) →
      Fin (M + R) → Fin K × Fin J :=
    fun ec ebuf i ↦ if hi : i.val < M then ec ⟨i.val, hi⟩ else ebuf ⟨i.val - M, by omega⟩
  have hE_alg :
      (∫ p : Σ ω : algoSampleAt J K P δ N, Fin s → (G ω).Edge,
        u (fun l : Fin s ↦ (G p.1).edgeType (p.2 l))
        ∂(edgeSamplePMF hPQ δ N hN s).toMeasure) =
      ∑ ω : algoSampleAt J K P δ N,
        have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
        ∑ e : Fin s → (G ω).Edge,
          (μ_alg ω).toReal *
            (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
            u (fun l : Fin s ↦ (G ω).edgeType (e l)) := by
    have : MeasurableSingletonClass (Σ ω : algoSampleAt J K P δ N, Fin s → (G ω).Edge) :=
      ⟨fun p ↦ MeasurableSpace.measurableSet_iInf.mpr fun ω ↦
        (MeasurableSet.of_discrete : MeasurableSet (Sigma.mk ω ⁻¹' ({p} : Set _)))⟩
    rw [pmf_integral_eq_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [edgeSamplePMF_apply, ENNReal.toReal_mul]
  let embedE : ∀ (ω : algoSampleAt J K P δ N),
      IsAccepted P δ N ω.nodeChoices ω.edgeChoices → (G ω).Edge → Fin (M + R) :=
    fun ω hAcc e₀ ↦
      have hle : algoEdgeCount P δ N ω ≤ M + R := by
        rw [algoEdgeCount_def, ite_eq_left hAcc, step2EdgeCount_def]
        have := remOutTotal_le ω.edgeChoices; have := remInTotal_le ω.edgeChoices
        dsimp [R]; omega
      ⟨e₀.val, lt_of_lt_of_le e₀.isLt hle⟩
  let gFull : (Fin (M + R) → Fin K × Fin J) → (Fin s → Fin (M + R)) → ℝ :=
    fun full e ↦ u (fun l : Fin s ↦ ((full (e l)).1.val + 1, (full (e l)).2.val + 1))
  let E_1 : ℝ := ∑ ω : algoSampleAt J K P δ N,
    if hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
      have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
      ∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
        ∑ e : Fin s → (G ω).Edge,
          (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
            (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
            gFull (spliceE ω.edgeChoices ebuf) (fun l ↦ embedE ω hAcc (e l))
    else (μ_alg ω).toReal * E_lim
  let E_2 : ℝ := ∑ ec : Fin M → Fin K × Fin J,
    ∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
      ∑ e : Fin s → Fin (M + R),
        (ProbabilityTheory.prodPMF (fun _ : Fin M ↦ Q) ec).toReal * (μ_ebuf ebuf).toReal *
          (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin (M + R))) e).toReal *
          gFull (spliceE ec ebuf) e
  have hebuf1 : ∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J, (μ_ebuf ebuf).toReal = 1 :=
    μ_ebuf.sum_toReal_eq_one
  have hE_lim_abs : |E_lim| ≤ H := by
    rw [hE_lim]
    exact abs_sum_pmf_mul_le (ProbabilityTheory.prodPMF fun _ : Fin s ↦ Q)
      fun y ↦ hu (fun l ↦ ((y l).1.val + 1, (y l).2.val + 1))
  have hterm1 : |∑ ω : algoSampleAt J K P δ N,
      (have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
       ∑ e : Fin s → (G ω).Edge,
         (μ_alg ω).toReal *
           (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
           u (fun l : Fin s ↦ (G ω).edgeType (e l))) - E_1| ≤
      2 * H * (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
      2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹ := by
    dsimp only [E_1]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_ω : ∀ ω : algoSampleAt J K P δ N,
        |(have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
          ∑ e : Fin s → (G ω).Edge,
            (μ_alg ω).toReal *
              (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
              u (fun l : Fin s ↦ (G ω).edgeType (e l))) -
          if hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
            have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
            ∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
              ∑ e : Fin s → (G ω).Edge,
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                  (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) (fun l ↦ embedE ω hAcc (e l))
          else (μ_alg ω).toReal * E_lim| ≤
          if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
            (μ_alg ω).toReal * (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹)
          else (μ_alg ω).toReal * (2 * H) := fun ω ↦ by
      have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
      set μ_e := ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge)
      by_cases hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices
      · simp only [hAcc, ↓reduceDIte, ↓reduceIte]
        have hrewL :
            (∑ e : Fin s → (G ω).Edge,
              (μ_alg ω).toReal * (μ_e e).toReal * u (fun l ↦ (G ω).edgeType (e l))) =
            ∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J, ∑ e : Fin s → (G ω).Edge,
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_e e).toReal *
                u (fun l ↦ (G ω).edgeType (e l)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hfac : ∀ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_e e).toReal *
                u (fun l ↦ (G ω).edgeType (e l)) =
              ((μ_alg ω).toReal * (μ_e e).toReal * u (fun l ↦ (G ω).edgeType (e l))) *
                (μ_ebuf ebuf).toReal := fun _ ↦ by ring
          simp_rw [hfac, ← Finset.mul_sum, hebuf1, mul_one]
        rw [hrewL, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_ebuf : ∀ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
            |∑ e : Fin s → (G ω).Edge,
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_e e).toReal *
                u (fun l ↦ (G ω).edgeType (e l)) -
              ∑ e : Fin s → (G ω).Edge,
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_e e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) (fun l ↦ embedE ω hAcc (e l))| ≤
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹) := fun ebuf ↦ by
          have hpull : ∀ f : (Fin s → (G ω).Edge) → ℝ,
              (∑ e : Fin s → (G ω).Edge,
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_e e).toReal * f e) =
              ((μ_alg ω).toReal * (μ_ebuf ebuf).toReal) *
                ∑ e : Fin s → (G ω).Edge, (μ_e e).toReal * f e := fun f ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hpull, hpull, ← mul_sub, abs_mul,
            abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          have hsub_le := abs_sum_pmf_sub_le_of_eq_on μ_e
            (fun e ↦ hu (fun l ↦ (G ω).edgeType (e l)))
            (fun e ↦ hu (fun l ↦ (((spliceE ω.edgeChoices ebuf)
              (embedE ω hAcc (e l))).1.val + 1,
              ((spliceE ω.edgeChoices ebuf) (embedE ω hAcc (e l))).2.val + 1)))
            (fun e : Fin s → (G ω).Edge ↦ ∀ l : Fin s, (e l).val < M)
            (fun e hall ↦ by
              congr 1; funext l
              let e₀ : Fin M := ⟨(e l).val, hall l⟩
              have hcast : algoEdgeCount P δ N ω = step2EdgeCount ω.edgeChoices := by
                rw [algoEdgeCount_def]; exact ite_eq_left hAcc
              have he_eq : Fin.cast hcast (e l) =
                  Fin.castLE (le_step2EdgeCount ω.edgeChoices) e₀ := by ext; rfl
              have hstep4 : (G ω).edgeType (e l) =
                  (step4MultiDigraph hPQ.one_le_left hPQ.one_le_right hN hAcc
                    ω.outPerm ω.inPerm).edgeType (Fin.cast hcast (e l)) := by
                let e' : Fin (algoEdgeCount P δ N ω) := e l
                let G4 := step4MultiDigraph hPQ.one_le_left hPQ.one_le_right hN hAcc
                  ω.outPerm ω.inPerm
                let e4 : G4.Edge := Fin.cast hcast e'
                have hsrc :
                    (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).src
                      e' = G4.src e4 := by
                  rw [constructedMultiDigraph_src, dite_eq_left hAcc]
                have htgt :
                    (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).tgt
                      e' = G4.tgt e4 := by
                  rw [constructedMultiDigraph_tgt, dite_eq_left hAcc]
                change
                  (constructedMultiDigraph hPQ.one_le_left hPQ.one_le_right P δ N hN ω).edgeType
                    e' = G4.edgeType e4
                rw [MultiDigraph.edgeType_def,
                  constructedMultiDigraph_outDegree_of_accepted hPQ.one_le_left
                    hPQ.one_le_right hN hAcc,
                  constructedMultiDigraph_inDegree_of_accepted hPQ.one_le_left
                    hPQ.one_le_right hN hAcc,
                  hsrc, htgt,
                  ← step4MultiDigraph_outDegree hPQ.one_le_left hPQ.one_le_right hN hAcc
                    ω.outPerm ω.inPerm,
                  ← step4MultiDigraph_inDegree hPQ.one_le_left hPQ.one_le_right hN hAcc
                    ω.outPerm ω.inPerm,
                  MultiDigraph.edgeType_def]
              rw [hstep4, he_eq, step4MultiDigraph_edgeType,
                step2EdgeType_castLE hPQ.one_le_left hPQ.one_le_right]
              dsimp only [spliceE, embedE]; rw [dite_eq_left (hall l)])
          have hM_le_ec : M ≤ algoEdgeCount P δ N ω := by
            rw [algoEdgeCount_def, ite_eq_left hAcc]; exact le_step2EdgeCount ω.edgeChoices
          have hec_le_MR : algoEdgeCount P δ N ω ≤ M + R := by
            rw [algoEdgeCount_def, ite_eq_left hAcc, step2EdgeCount_def]
            have := remOutTotal_le ω.edgeChoices; have := remInTotal_le ω.edgeChoices
            dsimp [R]; omega
          have : NeZero (algoEdgeCount P δ N ω) := ⟨by omega⟩
          have hcnt : (∑ x ∈ Finset.univ.filter
              (fun x : Fin s → (G ω).Edge ↦ ¬ ∀ l : Fin s, (x l).val < M),
              (μ_e x).toReal) ≤
              (s : ℝ) * (((algoEdgeCount P δ N ω - M : ℕ) : ℝ) /
                (algoEdgeCount P δ N ω : ℝ)) :=
            prob_not_forall_lt_le (m := algoEdgeCount P δ N ω) s M hM_le_ec
          have hratio : ((algoEdgeCount P δ N ω - M : ℕ) : ℝ) /
              (algoEdgeCount P δ N ω : ℝ) ≤ (R : ℝ) * (M : ℝ)⁻¹ := by
            have hnum : ((algoEdgeCount P δ N ω - M : ℕ) : ℝ) ≤ (R : ℝ) := by
              exact_mod_cast (by omega : algoEdgeCount P δ N ω - M ≤ R)
            have hden : (M : ℝ) ≤ (algoEdgeCount P δ N ω : ℝ) := by exact_mod_cast hM_le_ec
            have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
            rw [div_eq_mul_inv]
            exact mul_le_mul hnum (inv_anti₀ hMposR hden) (inv_nonneg.mpr (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
          have hmul : (s : ℝ) * (((algoEdgeCount P δ N ω - M : ℕ) : ℝ) /
              (algoEdgeCount P δ N ω : ℝ)) ≤ (s : ℝ) * ((R : ℝ) * (M : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg s)
          nlinarith
        refine (Finset.sum_le_sum fun ebuf _ ↦ hper_ebuf ebuf).trans ?_
        have hfac : ∀ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
            (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
              (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹) =
            ((μ_alg ω).toReal * (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹)) *
              (μ_ebuf ebuf).toReal := fun _ ↦ by ring
        simp_rw [hfac, ← Finset.mul_sum, hebuf1, mul_one]; exact le_rfl
      · simp only [hAcc, ↓reduceDIte, ↓reduceIte]
        have hpull : (∑ e : Fin s → (G ω).Edge,
            (μ_alg ω).toReal * (μ_e e).toReal * u (fun l ↦ (G ω).edgeType (e l))) =
            (μ_alg ω).toReal *
              ∑ e : Fin s → (G ω).Edge, (μ_e e).toReal * u (fun l ↦ (G ω).edgeType (e l)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h1 := abs_sum_pmf_mul_le μ_e fun e ↦ hu (fun l ↦ (G ω).edgeType (e l))
        calc
          |_ - E_lim| ≤ |_| + |E_lim| := abs_sub _ _
          _ ≤ H + H := add_le_add h1 hE_lim_abs
          _ = 2 * H := by ring
    refine (Finset.sum_le_sum fun ω _ ↦ hper_ω ω).trans ?_
    rw [Finset.sum_ite]
    have hacc_le : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
        IsAccepted P δ N ω.nodeChoices ω.edgeChoices),
        (μ_alg ω).toReal * (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹)) ≤
        2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹ := by
      rw [← Finset.sum_mul]
      have hle1 : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
          IsAccepted P δ N ω.nodeChoices ω.edgeChoices), (μ_alg ω).toReal) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq μ_alg.sum_toReal_eq_one
      have hfac_nonneg : 0 ≤ 2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹ := by positivity
      nlinarith
    have hrej_eq : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
        ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices), (μ_alg ω).toReal * (2 * H)) =
        2 * H * (algoMeasureAt J K P Q δ N).real
          {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} := by
      rw [algoMeasureAt_def, algoMeasure_def, pmf_measureReal_eq_sum, ← Finset.sum_mul, mul_comm]
      rfl
    linarith
  have hterm2 : |E_1 - E_2| ≤
      2 * H * (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
      2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹ := by
    set μ_eR := ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin (M + R)))
    have hE_2_ω : E_2 = ∑ ω : algoSampleAt J K P δ N,
        ∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
          ∑ e : Fin s → Fin (M + R),
            (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
              gFull (spliceE ω.edgeChoices ebuf) e := by
      dsimp only [E_2]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun ω : algoSampleAt J K P δ N ↦ ω.edgeChoices)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ec _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ebuf _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hprob_ec : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
          ω.edgeChoices = ec), (μ_alg ω).toReal) =
          (ProbabilityTheory.prodPMF (fun _ : Fin M ↦ Q) ec).toReal := by
        have h1 := algoMeasure_real_edgeChoices P Q (N' := N') (fun f ↦ f = ec)
        rw [algoMeasure_def, pmf_measureReal_eq_sum, pmf_measureReal_eq_sum] at h1
        have hsing : (Finset.univ.filter fun f : Fin M → Fin K × Fin J ↦
            f ∈ {ec' | ec' = ec}) = {ec} := by ext f; simp
        rw [hsing, Finset.sum_singleton] at h1; exact h1
      have hpull : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
          ω.edgeChoices = ec),
          (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
            gFull (spliceE ω.edgeChoices ebuf) e) =
          (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
            ω.edgeChoices = ec), (μ_alg ω).toReal) *
            ((μ_ebuf ebuf).toReal * (μ_eR e).toReal * gFull (spliceE ec ebuf) e) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hec : ω.edgeChoices = ec := (Finset.mem_filter.mp hω).2
        rw [hec]; ring
      rw [hpull, hprob_ec]; ring
    rw [hE_2_ω]
    dsimp only [E_1]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_ω : ∀ ω : algoSampleAt J K P δ N,
        |(if hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
            have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
            ∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
              ∑ e : Fin s → (G ω).Edge,
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                  (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) (fun l ↦ embedE ω hAcc (e l))
          else (μ_alg ω).toReal * E_lim) -
          ∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
            ∑ e : Fin s → Fin (M + R),
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
                gFull (spliceE ω.edgeChoices ebuf) e| ≤
          if IsAccepted P δ N ω.nodeChoices ω.edgeChoices then
            (μ_alg ω).toReal * (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹)
          else (μ_alg ω).toReal * (2 * H) := fun ω ↦ by
      by_cases hAcc : IsAccepted P δ N ω.nodeChoices ω.edgeChoices
      · simp only [hAcc, ↓reduceDIte, ↓reduceIte]
        have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
        set μ_e := ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_ebuf : ∀ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
            |∑ e : Fin s → (G ω).Edge,
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_e e).toReal *
                gFull (spliceE ω.edgeChoices ebuf) (fun l ↦ embedE ω hAcc (e l)) -
              ∑ e : Fin s → Fin (M + R),
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) e| ≤
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹) := fun ebuf ↦ by
          let K_e : ℕ := algoEdgeCount P δ N ω
          have hK_pos : 0 < K_e := algoEdgeCount_pos P δ N hMpos ω
          have hK_geM : M ≤ K_e := by
            dsimp [K_e]; rw [algoEdgeCount_def, ite_eq_left hAcc]; exact le_step2EdgeCount _
          have hK_leMR : K_e ≤ M + R := by
            dsimp [K_e]; rw [algoEdgeCount_def, ite_eq_left hAcc, step2EdgeCount_def]
            have := remOutTotal_le ω.edgeChoices; have := remInTotal_le ω.edgeChoices
            dsimp [R]; omega
          have hsplit_eR :
              (∑ e : Fin s → Fin (M + R),
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) e) =
              (∑ e ∈ Finset.univ.filter (fun e : Fin s → Fin (M + R) ↦ ∀ l, (e l).val < K_e),
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) e) +
              (∑ e ∈ Finset.univ.filter (fun e : Fin s → Fin (M + R) ↦ ¬ ∀ l, (e l).val < K_e),
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) e) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          have hbij_good :
              (∑ e ∈ Finset.univ.filter (fun e : Fin s → Fin (M + R) ↦ ∀ l, (e l).val < K_e),
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) e) =
              ∑ e' : Fin s → (G ω).Edge,
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                  ((K_e : ℝ) / ((M + R : ℕ) : ℝ)) ^ s * (μ_e e').toReal *
                  gFull (spliceE ω.edgeChoices ebuf) (fun l ↦ embedE ω hAcc (e' l)) := by
            refine (Finset.sum_bij (fun (e' : Fin s → (G ω).Edge) _ ↦ fun l ↦ embedE ω hAcc (e' l))
              (fun e' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l ↦ (e' l).isLt⟩)
              (fun _ _ _ _ h ↦ funext fun l ↦
                Fin.ext (congrArg Fin.val (congr_fun h l) : (_ : ℕ) = _))
              (fun (e : Fin s → Fin (M + R)) he ↦ by
                have hall : ∀ l : Fin s, (e l).val < K_e := (Finset.mem_filter.mp he).2
                exact ⟨fun l ↦ ⟨(e l).val, hall l⟩, Finset.mem_univ _, funext fun _ ↦ rfl⟩)
              (fun e' _ ↦ ?_)).symm
            have hμ_ratio : (μ_eR (fun l ↦ embedE ω hAcc (e' l))).toReal =
                ((K_e : ℝ) / ((M + R : ℕ) : ℝ)) ^ s * (μ_e e').toReal := by
              simp only [μ_eR, μ_e, ProbabilityTheory.toReal_prodPMF_apply, uniformPMF_apply,
                Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.prod_const,
                Finset.card_univ]
              have hcard_G : Fintype.card (G ω).Edge = K_e := by
                change Fintype.card (Fin K_e) = K_e; exact Fintype.card_fin K_e
              rw [hcard_G]
              have hK_ne : (K_e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hMR_ne : ((M + R : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [inv_pow, div_pow, inv_pow]
              field_simp
            rw [hμ_ratio]; ring
          have hbad_eR := prob_not_forall_lt_le (m := M + R) s K_e hK_leMR
          have hpow_diff : 1 - ((K_e : ℝ) / ((M + R : ℕ) : ℝ)) ^ s ≤
              (s : ℝ) * (((M + R - K_e : ℕ) : ℝ) / ((M + R : ℕ) : ℝ)) := by
            have h1_sub : 1 - (K_e : ℝ) / ((M + R : ℕ) : ℝ) =
                ((M + R - K_e : ℕ) : ℝ) / ((M + R : ℕ) : ℝ) := by
              rw [Nat.cast_sub hK_leMR]; field_simp
            rw [← h1_sub]
            refine one_sub_pow_le_mul (by positivity) ?_ s
            rw [div_le_one (by positivity)]; exact Nat.cast_le.mpr hK_leMR
          rw [hsplit_eR, hbij_good]
          have hsub_good :
              (∑ e' : Fin s → (G ω).Edge,
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_e e').toReal *
                  gFull (spliceE ω.edgeChoices ebuf) (fun l ↦ embedE ω hAcc (e' l))) -
              (∑ e' : Fin s → (G ω).Edge,
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                  ((K_e : ℝ) / ((M + R : ℕ) : ℝ)) ^ s * (μ_e e').toReal *
                  gFull (spliceE ω.edgeChoices ebuf) (fun l ↦ embedE ω hAcc (e' l))) =
              ((μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                (1 - ((K_e : ℝ) / ((M + R : ℕ) : ℝ)) ^ s)) *
              ∑ e' : Fin s → (G ω).Edge, (μ_e e').toReal *
                gFull (spliceE ω.edgeChoices ebuf) (fun l ↦ embedE ω hAcc (e' l)) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [← sub_sub, hsub_good]
          have h1_nonneg : 0 ≤ 1 - ((K_e : ℝ) / ((M + R : ℕ) : ℝ)) ^ s := by
            refine sub_nonneg.mpr (pow_le_one₀ (by positivity) ?_)
            rw [div_le_one (by positivity)]; exact Nat.cast_le.mpr hK_leMR
          have h1_abs :
              |((μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                (1 - ((K_e : ℝ) / ((M + R : ℕ) : ℝ)) ^ s)) *
                ∑ e' : Fin s → (G ω).Edge, (μ_e e').toReal *
                  gFull (spliceE ω.edgeChoices ebuf) (fun l ↦ embedE ω hAcc (e' l))| ≤
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * H *
                ((s : ℝ) * (((M + R - K_e : ℕ) : ℝ) / ((M + R : ℕ) : ℝ))) := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg
              ENNReal.toReal_nonneg ENNReal.toReal_nonneg) h1_nonneg)]
            have hle_H := abs_sum_pmf_mul_le μ_e fun e' ↦ hu (fun l ↦
              (((spliceE ω.edgeChoices ebuf) (embedE ω hAcc (e' l))).1.val + 1,
                ((spliceE ω.edgeChoices ebuf) (embedE ω hAcc (e' l))).2.val + 1))
            dsimp only [gFull]
            calc
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                  (1 - ((K_e : ℝ) / ((M + R : ℕ) : ℝ)) ^ s) *
                  |∑ e' : Fin s → (G ω).Edge, (μ_e e').toReal *
                    u fun l ↦ (((spliceE ω.edgeChoices ebuf) (embedE ω hAcc (e' l))).1.val + 1,
                      ((spliceE ω.edgeChoices ebuf) (embedE ω hAcc (e' l))).2.val + 1)|
                  ≤ (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                      ((s : ℝ) * (((M + R - K_e : ℕ) : ℝ) / ((M + R : ℕ) : ℝ))) * H :=
                    mul_le_mul
                      (mul_le_mul_of_nonneg_left hpow_diff
                        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
                      hle_H (abs_nonneg _)
                      (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                        (by positivity))
              _ = (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * H *
                    ((s : ℝ) * (((M + R - K_e : ℕ) : ℝ) / ((M + R : ℕ) : ℝ))) := by ring
          have h2_abs :
              |∑ e ∈ Finset.univ.filter (fun e : Fin s → Fin (M + R) ↦ ¬ ∀ l, (e l).val < K_e),
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) e| ≤
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * H *
                ((s : ℝ) * (((M + R - K_e : ℕ) : ℝ) / ((M + R : ℕ) : ℝ))) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hle : ∑ e ∈ Finset.univ.filter (fun e : Fin s → Fin (M + R) ↦
                ¬ ∀ l, (e l).val < K_e),
                |(μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) e| ≤
                ((μ_alg ω).toReal * (μ_ebuf ebuf).toReal * H) *
                  ∑ e ∈ Finset.univ.filter (fun e : Fin s → Fin (M + R) ↦
                    ¬ ∀ l, (e l).val < K_e), (μ_eR e).toReal := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun e _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg
                ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)]
              have hu_le := hu (fun l ↦ (((spliceE ω.edgeChoices ebuf) (e l)).1.val + 1,
                ((spliceE ω.edgeChoices ebuf) (e l)).2.val + 1))
              calc
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal * |gFull _ e|
                    ≤ (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal * H :=
                      mul_le_mul_of_nonneg_left hu_le (mul_nonneg (mul_nonneg
                        ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
                _ = ((μ_alg ω).toReal * (μ_ebuf ebuf).toReal * H) * (μ_eR e).toReal := by ring
            exact hle.trans (mul_le_mul_of_nonneg_left hbad_eR
              (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hH))
          have hratio_le : ((M + R - K_e : ℕ) : ℝ) / ((M + R : ℕ) : ℝ) ≤ (R : ℝ) * (M : ℝ)⁻¹ := by
            have hnum : ((M + R - K_e : ℕ) : ℝ) ≤ (R : ℝ) := by
              exact_mod_cast (by omega : M + R - K_e ≤ R)
            have hden : (M : ℝ) ≤ ((M + R : ℕ) : ℝ) := by exact_mod_cast hMR
            have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
            rw [div_eq_mul_inv]
            exact mul_le_mul hnum (inv_anti₀ hMposR hden) (inv_nonneg.mpr (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
          have hnn : 0 ≤ (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * H :=
            mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hH
          have hmul := mul_le_mul_of_nonneg_left hratio_le (Nat.cast_nonneg s)
          have hstep : (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * H *
              ((s : ℝ) * (((M + R - K_e : ℕ) : ℝ) / ((M + R : ℕ) : ℝ))) ≤
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * H * ((s : ℝ) * ((R : ℝ) * (M : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hmul hnn
          have hring : (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * H *
              ((s : ℝ) * ((R : ℝ) * (M : ℝ)⁻¹)) +
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * H * ((s : ℝ) * ((R : ℝ) * (M : ℝ)⁻¹)) =
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
                (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹) := by ring
          exact (abs_sub _ _).trans (by linarith [h1_abs, h2_abs, hstep, hring])
        refine (Finset.sum_le_sum fun ebuf _ ↦ hper_ebuf ebuf).trans ?_
        have hfac : ∀ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
            (μ_alg ω).toReal * (μ_ebuf ebuf).toReal *
              (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹) =
            ((μ_alg ω).toReal * (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹)) *
              (μ_ebuf ebuf).toReal := fun _ ↦ by ring
        simp_rw [hfac, ← Finset.mul_sum, hebuf1, mul_one]; exact le_rfl
      · simp only [hAcc, ↓reduceDIte, ↓reduceIte]
        have h2 : |∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
            ∑ e : Fin s → Fin (M + R),
              (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
                gFull (spliceE ω.edgeChoices ebuf) e| ≤ (μ_alg ω).toReal * H := by
          have hpull : (∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
              ∑ e : Fin s → Fin (M + R),
                (μ_alg ω).toReal * (μ_ebuf ebuf).toReal * (μ_eR e).toReal *
                  gFull (spliceE ω.edgeChoices ebuf) e) =
              (μ_alg ω).toReal * ∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
                (μ_ebuf ebuf).toReal * ∑ e : Fin s → Fin (M + R),
                  (μ_eR e).toReal * gFull (spliceE ω.edgeChoices ebuf) e := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hpull, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left
            (abs_sum_pmf_mul_le μ_ebuf fun ebuf ↦ abs_sum_pmf_mul_le μ_eR fun e ↦ hu _)
            ENNReal.toReal_nonneg
        calc
          |(μ_alg ω).toReal * E_lim - _| ≤ |(μ_alg ω).toReal * E_lim| + |_| := abs_sub _ _
          _ ≤ (μ_alg ω).toReal * H + (μ_alg ω).toReal * H := by
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                exact add_le_add (mul_le_mul_of_nonneg_left hE_lim_abs ENNReal.toReal_nonneg) h2
          _ = (μ_alg ω).toReal * (2 * H) := by ring
    refine (Finset.sum_le_sum fun ω _ ↦ hper_ω ω).trans ?_
    rw [Finset.sum_ite]
    have hacc_le : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
        IsAccepted P δ N ω.nodeChoices ω.edgeChoices),
        (μ_alg ω).toReal * (2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹)) ≤
        2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹ := by
      rw [← Finset.sum_mul]
      have hle1 : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
          IsAccepted P δ N ω.nodeChoices ω.edgeChoices), (μ_alg ω).toReal) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq μ_alg.sum_toReal_eq_one
      have hfac_nonneg : 0 ≤ 2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹ := by positivity
      nlinarith
    have hrej_eq : (∑ ω ∈ Finset.univ.filter (fun ω : algoSampleAt J K P δ N ↦
        ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices), (μ_alg ω).toReal * (2 * H)) =
        2 * H * (algoMeasureAt J K P Q δ N).real
          {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} := by
      rw [algoMeasureAt_def, algoMeasure_def, pmf_measureReal_eq_sum, ← Finset.sum_mul, mul_comm]
      rfl
    linarith
  have hterm3 : |E_2 - E_lim| ≤ 2 * H * ((s : ℝ) ^ 2 / ((M + R : ℕ) : ℝ)) := by
    set μ_eR := ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (Fin (M + R)))
    have hE_2_swap : E_2 =
        ∑ e : Fin s → Fin (M + R), (μ_eR e).toReal *
          ∑ full : Fin (M + R) → Fin K × Fin J,
            (ProbabilityTheory.prodPMF (fun _ : Fin (M + R) ↦ Q) full).toReal * gFull full e := by
      change (∑ ec : Fin M → Fin K × Fin J,
        ∑ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
          ∑ e : Fin s → Fin (M + R),
            (ProbabilityTheory.prodPMF (fun _ : Fin M ↦ Q) ec).toReal * (μ_ebuf ebuf).toReal *
              (μ_eR e).toReal * gFull (spliceE ec ebuf) e) = _
      rw [Finset.sum_comm]
      have hswap : ∀ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
          (∑ ec : Fin M → Fin K × Fin J, ∑ e : Fin s → Fin (M + R),
            (ProbabilityTheory.prodPMF (fun _ : Fin M ↦ Q) ec).toReal * (μ_ebuf ebuf).toReal *
              (μ_eR e).toReal * gFull (spliceE ec ebuf) e) =
          ∑ e : Fin s → Fin (M + R), ∑ ec : Fin M → Fin K × Fin J,
            (ProbabilityTheory.prodPMF (fun _ : Fin M ↦ Q) ec).toReal * (μ_ebuf ebuf).toReal *
              (μ_eR e).toReal * gFull (spliceE ec ebuf) e := fun _ ↦ Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_comm]
      have hfac : ∀ ec : Fin M → Fin K × Fin J, ∀ ebuf : Fin ((M + R) - M) → Fin K × Fin J,
          (ProbabilityTheory.prodPMF (fun _ : Fin M ↦ Q) ec).toReal * (μ_ebuf ebuf).toReal *
            (μ_eR e).toReal * gFull (spliceE ec ebuf) e =
          (μ_eR e).toReal * ((ProbabilityTheory.prodPMF (fun _ : Fin M ↦ Q) ec).toReal *
            (μ_ebuf ebuf).toReal * gFull (spliceE ec ebuf) e) := fun _ _ ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum]
      congr 1
      exact sum_splice_prodPMF Q hMR (fun full ↦ gFull full e)
    rw [hE_2_swap]
    have hE_lim_e : E_lim = ∑ e : Fin s → Fin (M + R), (μ_eR e).toReal * E_lim := by
      rw [← Finset.sum_mul, μ_eR.sum_toReal_eq_one, one_mul]
    rw [hE_lim_e]
    have hsub := abs_sum_pmf_sub_le_of_eq_on μ_eR
      (fun e ↦ abs_sum_pmf_mul_le (ProbabilityTheory.prodPMF fun _ : Fin (M + R) ↦ Q)
        fun full ↦ hu _)
      (fun _ ↦ hE_lim_abs)
      (fun e : Fin s → Fin (M + R) ↦ Function.Injective e)
      (fun e hinj ↦ (sum_prodPMF_comp_injective Q e hinj
        fun y : Fin s → Fin K × Fin J ↦
          u (fun l : Fin s ↦ ((y l).1.val + 1, (y l).2.val + 1))).trans hE_lim.symm)
    exact hsub.trans (mul_le_mul_of_nonneg_left (sum_prodPMF_uniform_not_injective_le s)
      (by positivity))
  have hterm3' : |E_2 - E_lim| ≤ 2 * H * (s : ℝ) ^ 2 * (M : ℝ)⁻¹ := by
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    have hden : (M : ℝ) ≤ ((M + R : ℕ) : ℝ) := by exact_mod_cast hMR
    refine hterm3.trans ?_
    rw [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hMposR hden) (by positivity)
  rw [hE_alg]
  calc
    |∑ ω, _ - E_lim| ≤ |∑ ω, _ - E_1| + |E_1 - E_2| + |E_2 - E_lim| := by
      have h12 := abs_sub_le (∑ ω : algoSampleAt J K P δ N,
        have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
        ∑ e : Fin s → (G ω).Edge, (μ_alg ω).toReal *
          (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
          u (fun l : Fin s ↦ (G ω).edgeType (e l))) E_1 E_2
      have h123 := abs_sub_le (∑ ω : algoSampleAt J K P δ N,
        have : Nonempty (G ω).Edge := ⟨⟨0, algoEdgeCount_pos P δ N hMpos ω⟩⟩
        ∑ e : Fin s → (G ω).Edge, (μ_alg ω).toReal *
          (ProbabilityTheory.prodPMF (fun _ : Fin s ↦ uniformPMF (G ω).Edge) e).toReal *
          u (fun l : Fin s ↦ (G ω).edgeType (e l))) E_2 E_lim
      linarith
    _ ≤ (2 * H * (algoMeasureAt J K P Q δ N).real
          {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
        2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹) +
        (2 * H * (algoMeasureAt J K P Q δ N).real
          {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
        2 * H * (s : ℝ) * (R : ℝ) * (M : ℝ)⁻¹) +
        2 * H * (s : ℝ) ^ 2 * (M : ℝ)⁻¹ :=
      add_le_add (add_le_add hterm1 hterm2) hterm3'
    _ = 4 * H * (algoMeasureAt J K P Q δ N).real
          {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} +
        (4 * H * (s : ℝ) * (R : ℝ) + 2 * H * (s : ℝ) ^ 2) * (M : ℝ)⁻¹ := by ring

end AsymptoticRandomTypes

end Papers.arxiv_1510_00575
