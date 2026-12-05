module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, Dorin Popescu, "A method to
   compute the General Neron Desingularization in the frame of one dimensional local domains",
   arXiv:1508.05511, https://arxiv.org/abs/1508.05511. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_1508_05511.Defs
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.Henselian.Basic

import PaperLib.AlgebraicGeometry.ArtinModuli.JacobianLocalization
import PaperLib.AlgebraicGeometry.ArtinModuli.SeparatingTranscendence
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.SpanRank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.Linarith
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.RegularLocalRing.Catenary
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.GRing
import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

/-!
# Excellence of `ℚ⟦X⟧` and Section 4 Errata Counterexamples

This module establishes that the formal power series ring `ℚ⟦X⟧` (`PowerSeries ℚ`) is a
1-dimensional excellent Henselian Cohen–Macaulay local domain equal to its own maximal-ideal adic
completion, and constructs explicit Lean counterexamples on `ℚ⟦X⟧` disproving the unrepaired
Section 4 claims of `arXiv:1508.05511` (`v1`, `main.tex:558-595`).

## Main declarations

* `Papers.arxiv_1508_05511.isOpen_regularLocus_of_forall_isJ0_quotient`: Nagata's criterion for
  openness of the regular locus of a Noetherian ring from J-0 on all integral quotients.
* `Papers.arxiv_1508_05511.isJ0_of_finiteType_domain_powerSeries_rat`: every finite-type
  `ℚ⟦X⟧`-domain is J-0 (splitting on whether `X` vanishes in the domain and using a separating
  transcendence basis over `Frac(ℚ⟦X⟧)`).
* `Papers.arxiv_1508_05511.isJ2_powerSeries_rat`,
  `Papers.arxiv_1508_05511.isExcellentRing_powerSeries_rat`,
  `Papers.arxiv_1508_05511.henselianLocalRing_powerSeries_rat`,
  `Papers.arxiv_1508_05511.isCohenMacaulay_powerSeries_rat`,
  `Papers.arxiv_1508_05511.ringKrullDim_powerSeries_rat`,
  `Papers.arxiv_1508_05511.adicCompletionEquiv_powerSeries_rat`: structural properties of `ℚ⟦X⟧`.
* `Papers.arxiv_1508_05511.unrepaired_theorem_gr_false_e1_c0`,
  `Papers.arxiv_1508_05511.unrepaired_theorem_gr_false_e0_c0`,
  `Papers.arxiv_1508_05511.unrepaired_corollary_false_c0`,
  `Papers.arxiv_1508_05511.unrepaired_theorem_gr1_false_e1`,
  `Papers.arxiv_1508_05511.unrepaired_theorem_gr1_false_e0`: concrete counterexamples on `ℚ⟦X⟧`.
* `Papers.arxiv_1508_05511.unrepaired_theorem_gr_not_valid`,
  `Papers.arxiv_1508_05511.unrepaired_corollary_not_valid`,
  `Papers.arxiv_1508_05511.unrepaired_theorem_gr1_not_valid`: disproofs of the general
  unrepaired Section 4 statements.

## Source correspondence

* Section 4 (`main.tex:558-595`): unrepaired Theorem `gr`, Corollary, and Theorem `gr1` in
  `arXiv:1508.05511` (`v1`).
-/

public section

universe u

namespace Papers.arxiv_1508_05511

section PowerSeriesRatProperties

/-- Nagata's criterion for J-1: if `S` is a Noetherian commutative ring such that `S ⧸ p` is J-0
for every prime `p` of `S`, then `TauCeti.Excellence.regularLocus S` is Zariski-open. -/
theorem isOpen_regularLocus_of_forall_isJ0_quotient {S : Type u} [CommRing S] [IsNoetherianRing S]
    (hJ0 : ∀ p : PrimeSpectrum S, TauCeti.Excellence.IsJ0 (S ⧸ p.asIdeal)) :
    IsOpen (TauCeti.Excellence.regularLocus S) := by
  classical
  by_contra hnot
  let badIdeals : Set (Ideal S) :=
    {I : Ideal S | ¬ IsClosed (PrimeSpectrum.zeroLocus (I : Set S) \
      TauCeti.Excellence.regularLocus S)}
  have hbot_bad : (⊥ : Ideal S) ∈ badIdeals := by
    change ¬ IsClosed (PrimeSpectrum.zeroLocus ((⊥ : Ideal S) : Set S) \ _)
    rw [PrimeSpectrum.zeroLocus_bot, ← Set.compl_eq_univ_sdiff, isClosed_compl_iff]; exact hnot
  obtain ⟨I₀, hI₀_bad, hI₀_max⟩ :
      ∃ I₀ : Ideal S, I₀ ∈ badIdeals ∧ ∀ I ∈ badIdeals, ¬ I₀ < I :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian S S) badIdeals ⟨⊥, hbot_bad⟩
  have hI₀_ne_top : I₀ ≠ ⊤ := fun htop ↦ hI₀_bad <| by
    have he : PrimeSpectrum.zeroLocus ((⊤ : Ideal S) : Set S) \
        TauCeti.Excellence.regularLocus S = ∅ := by ext q; simp
    change IsClosed (PrimeSpectrum.zeroLocus (I₀ : Set S) \ TauCeti.Excellence.regularLocus S)
    rw [htop, he]; exact isClosed_empty
  have hI₀_prime : Ideal.IsPrime I₀ := by
    refine ⟨hI₀_ne_top, fun {a b} hab ↦ ?_⟩
    by_contra hneither
    rcases not_or.mp hneither with ⟨ha, hb⟩
    let Ia : Ideal S := I₀ ⊔ Ideal.span {a}
    let Ib : Ideal S := I₀ ⊔ Ideal.span {b}
    have hlt_a : I₀ < Ia := lt_of_le_of_ne le_sup_left fun heq ↦
      ha (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
    have hlt_b : I₀ < Ib := lt_of_le_of_ne le_sup_left fun heq ↦
      hb (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
    have hclosed_a :
        IsClosed (PrimeSpectrum.zeroLocus (Ia : Set S) \ TauCeti.Excellence.regularLocus S) :=
      by_contra fun hbad ↦ hI₀_max Ia hbad hlt_a
    have hclosed_b :
        IsClosed (PrimeSpectrum.zeroLocus (Ib : Set S) \ TauCeti.Excellence.regularLocus S) :=
      by_contra fun hbad ↦ hI₀_max Ib hbad hlt_b
    have hunion :
        PrimeSpectrum.zeroLocus (I₀ : Set S) \ TauCeti.Excellence.regularLocus S =
          (PrimeSpectrum.zeroLocus (Ia : Set S) \ TauCeti.Excellence.regularLocus S) ∪
            (PrimeSpectrum.zeroLocus (Ib : Set S) \ TauCeti.Excellence.regularLocus S) := by
      ext q
      simp only [Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_union]
      refine ⟨fun ⟨hqI, hqreg⟩ ↦ (q.isPrime.mem_or_mem (hqI hab)).elim
        (fun h ↦
          Or.inl ⟨sup_le hqI (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)), hqreg⟩)
        (fun h ↦
          Or.inr ⟨sup_le hqI (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)), hqreg⟩),
        fun h ↦ h.elim (fun ⟨hq, hr⟩ ↦ ⟨le_sup_left.trans hq, hr⟩)
          (fun ⟨hq, hr⟩ ↦ ⟨le_sup_left.trans hq, hr⟩)⟩
    exact hI₀_bad (show IsClosed _ from hunion ▸ hclosed_a.union hclosed_b)
  let p : PrimeSpectrum S := ⟨I₀, hI₀_prime⟩
  by_cases hp : p ∈ TauCeti.Excellence.regularLocus S
  · obtain ⟨U, hUo, ⟨q₀, hq₀⟩, hUsub⟩ := (TauCeti.Excellence.isJ0_iff (S ⧸ I₀)).mp (hJ0 p)
    rw [PrimeSpectrum.eq_biUnion_of_isOpen hUo, Set.mem_iUnion] at hq₀
    obtain ⟨r, hr⟩ := hq₀; rw [Set.mem_iUnion] at hr; obtain ⟨hrsub, hq₀r⟩ := hr
    have hr_ne : r ≠ 0 := fun hr0 ↦ by rw [hr0, PrimeSpectrum.basicOpen_zero] at hq₀r; exact hq₀r
    obtain ⟨f₂, hf₂⟩ := Ideal.Quotient.mk_surjective r
    have hf₂_not : f₂ ∉ I₀ := fun hf₂I ↦ hr_ne (hf₂ ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hf₂I)
    have hf₂_sub :
        (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I₀ f₂) : Set (PrimeSpectrum (S ⧸ I₀))) ⊆
          TauCeti.Excellence.regularLocus (S ⧸ I₀) := hf₂ ▸ hrsub.trans hUsub
    let R_p := Localization.AtPrime I₀
    have hp_reg : IsRegularLocalRing R_p := TauCeti.Excellence.mem_regularLocus.mp hp
    let c : ℕ := (IsLocalRing.maximalIdeal R_p).spanFinrank
    obtain ⟨s_p, hs_card, hs_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsLocalRing.maximalIdeal R_p).fg_of_isNoetherianRing
    let e_sp : Fin c ≃ s_p := (Fintype.equivFinOfCardEq (by simp [c, hs_card])).symm
    have hmem_map : ∀ i : Fin c, (e_sp i).1 ∈ I₀.map (algebraMap S R_p) := fun i ↦ by
      rw [Localization.AtPrime.map_eq_maximalIdeal, ← hs_span]; exact Ideal.subset_span (e_sp i).2
    choose x hx using fun i : Fin c ↦
      (IsLocalization.mem_map_algebraMap_iff I₀.primeCompl R_p).mp (hmem_map i)
    let a : Fin c → S := fun i ↦ (x i).1.1
    let J₀ : Ideal S := Ideal.span (Set.range a)
    have hJ₀_le : J₀ ≤ I₀ := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (x i).1.2)
    have hJ₀_map : J₀.map (algebraMap S R_p) = I₀.map (algebraMap S R_p) := by
      refine le_antisymm (Ideal.map_mono hJ₀_le) ?_
      rw [Localization.AtPrime.map_eq_maximalIdeal, ← hs_span, Ideal.span_le]
      intro y hy
      let i : Fin c := e_sp.symm ⟨y, hy⟩
      have h_eq : (e_sp i).1 = y := congrArg Subtype.val (e_sp.apply_symm_apply ⟨y, hy⟩)
      have hmul : algebraMap S R_p (x i).2.1 * y = algebraMap S R_p (a i) := by
        rw [mul_comm, ← h_eq]; exact hx i
      exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units R_p (x i).2)).mp
        (hmul.symm ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨T, hT⟩ := I₀.fg_of_isNoetherianRing
    have hm_ex : ∀ t : T, ∃ m ∈ I₀.primeCompl, m * t.1 ∈ J₀ := fun t ↦ by
      have ht_mem : algebraMap S R_p t.1 ∈ J₀.map (algebraMap S R_p) :=
        hJ₀_map ▸ Ideal.mem_map_of_mem _ (hT ▸ Ideal.subset_span t.2)
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff I₀.primeCompl R_p J₀ t.1).mp ht_mem
    choose m hm_compl hm_mem using hm_ex
    let f₁ : S := ∏ t ∈ T.attach, m t
    have hf₁_not : f₁ ∉ I₀ := I₀.primeCompl.prod_mem fun t _ ↦ hm_compl t
    have hf₁_mul : ∀ y ∈ I₀, f₁ * y ∈ J₀ := fun y hy ↦ by
      rw [← hT] at hy
      refine Submodule.span_induction ?_ (by rw [mul_zero]; exact J₀.zero_mem)
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact J₀.add_mem hu hv)
        (fun r u _ hu ↦ by rw [smul_eq_mul, mul_left_comm]; exact J₀.mul_mem_left _ hu) hy
      intro z hz; let zT : T := ⟨z, hz⟩
      have hfac : f₁ = m zT * ∏ t ∈ T.attach.erase zT, m t :=
        (Finset.mul_prod_erase T.attach m (Finset.mem_attach T zT)).symm
      rw [hfac, mul_assoc, mul_comm (∏ t ∈ T.attach.erase zT, m t) z, ← mul_assoc]
      exact J₀.mul_mem_right _ (hm_mem zT)
    let f : S := f₁ * f₂
    have hf_not : f ∉ I₀ := fun hmem ↦ (hI₀_prime.mem_or_mem hmem).elim hf₁_not hf₂_not
    let If : Ideal S := I₀ ⊔ Ideal.span {f}
    have hlt_f : I₀ < If := lt_of_le_of_ne le_sup_left fun heq ↦
      hf_not (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
    have hclosed_f :
        IsClosed (PrimeSpectrum.zeroLocus (If : Set S) \ TauCeti.Excellence.regularLocus S) :=
      by_contra fun hbad ↦ hI₀_max If hbad hlt_f
    have hdiff_eq :
        PrimeSpectrum.zeroLocus (I₀ : Set S) \ TauCeti.Excellence.regularLocus S =
          PrimeSpectrum.zeroLocus (If : Set S) \ TauCeti.Excellence.regularLocus S := by
      refine subset_antisymm ?_ fun q ⟨hqIf, hqnot⟩ ↦ ⟨?_, hqnot⟩
      · intro q ⟨hqI, hqnot⟩
        refine ⟨?_, hqnot⟩
        rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hqI ⊢
        refine sup_le hqI (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        by_contra hfq; apply hqnot
        have hf₁q : f₁ ∉ q.asIdeal := fun h1 ↦ hfq (q.asIdeal.mul_mem_right f₂ h1)
        have hf₂q : f₂ ∉ q.asIdeal := fun h2 ↦ hfq (q.asIdeal.mul_mem_left f₁ h2)
        let S_q := Localization.AtPrime q.asIdeal
        let P_q : Ideal S_q := I₀.map (algebraMap S S_q)
        have hNoeth_Sq : IsNoetherianRing S_q :=
          IsLocalization.isNoetherianRing q.asIdeal.primeCompl S_q inferInstance
        have hLoc_Sq : IsLocalRing S_q := Localization.AtPrime.isLocalRing q.asIdeal
        let qbar : Ideal (S ⧸ I₀) := q.asIdeal.map (Ideal.Quotient.mk I₀)
        have hqbar_prime : qbar.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hqI
        have hqbar_comap : qbar.comap (Ideal.Quotient.mk I₀) = q.asIdeal := Ideal.comap_map_mk hqI
        have hf₂_qbar : Ideal.Quotient.mk I₀ f₂ ∉ qbar := fun hmem ↦ hf₂q (hqbar_comap ▸ hmem)
        have hqbar_mem : (⟨qbar, hqbar_prime⟩ : PrimeSpectrum (S ⧸ I₀)) ∈
            (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I₀ f₂) :
              Set (PrimeSpectrum (S ⧸ I₀))) := hf₂_qbar
        have hqbar_reg : IsRegularLocalRing (Localization.AtPrime qbar) :=
          TauCeti.Excellence.mem_regularLocus.mp (hf₂_sub hqbar_mem)
        have hloc_quot : IsLocalization qbar.primeCompl (S_q ⧸ P_q) := by
          have heq_sub : Algebra.algebraMapSubmonoid (S ⧸ I₀) q.asIdeal.primeCompl =
              qbar.primeCompl := by
            ext y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
            refine ⟨fun ⟨a, ha, hax⟩ hmem ↦ ha ?_, fun hx ↦ ⟨x, fun hx' ↦ hx ?_, rfl⟩⟩
            · change Ideal.Quotient.mk I₀ x ∈ qbar at hmem
              rw [← hqbar_comap]; change Ideal.Quotient.mk I₀ a ∈ qbar
              exact (show Ideal.Quotient.mk I₀ a = Ideal.Quotient.mk I₀ x from hax).symm ▸ hmem
            · rw [← hqbar_comap] at hx'; exact hx'
          rw [← heq_sub]; exact inferInstance
        let e_quot : (S_q ⧸ P_q) ≃+* Localization.AtPrime qbar :=
          (IsLocalization.algEquiv qbar.primeCompl (S_q ⧸ P_q)
            (Localization.AtPrime qbar)).toRingEquiv
        have hreg_quot : IsRegularLocalRing (S_q ⧸ P_q) :=
          IsRegularLocalRing.of_ringEquiv e_quot.symm
        have hPq_eq : P_q = J₀.map (algebraMap S S_q) := by
          refine le_antisymm ?_ (Ideal.map_mono hJ₀_le)
          rw [Ideal.map_le_iff_le_comap]; intro y hy
          exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S_q
            (⟨f₁, hf₁q⟩ : q.asIdeal.primeCompl))).mp
            (map_mul (algebraMap S S_q) f₁ y ▸ Ideal.mem_map_of_mem _ (hf₁_mul y hy))
        have hPq_span : P_q.spanFinrank ≤ c := by
          have hJ₀_span : J₀.map (algebraMap S S_q) =
              Ideal.span (Set.range fun i : Fin c ↦ algebraMap S S_q (a i)) := by
            simp only [J₀, Ideal.map_span, ← Set.range_comp]; rfl
          rw [hPq_eq, hJ₀_span, ← Set.image_univ]
          exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_univ.image _)).trans
            ((Set.ncard_image_le Set.finite_univ).trans_eq (by simp))
        have hht_Pq : P_q.height = I₀.height := IsLocalization.height_map_of_disjoint
          q.asIdeal.primeCompl I₀ (Set.disjoint_left.mpr fun x hx hxI ↦ hx (hqI hxI))
        have hht_I₀ : (I₀.height : WithBot ℕ∞) = ringKrullDim R_p :=
          (IsLocalization.AtPrime.ringKrullDim_eq_height I₀ R_p).symm
        have hdim_Rp : ringKrullDim R_p = (c : WithBot ℕ∞) := by
          simpa [c] using (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R_p)).symm
        have hPq_ht_c : P_q.height = (c : ℕ∞) :=
          WithBot.coe_inj.mp (by rw [hht_Pq, hht_I₀, hdim_Rp]; rfl)
        have hdim_le : ringKrullDim (S_q ⧸ P_q) + c ≤ ringKrullDim S_q := by
          have hsum := Ideal.height_add_ringKrullDim_quotient_le P_q
          rw [hPq_ht_c, add_comm] at hsum; exact_mod_cast hsum
        exact TauCeti.Excellence.mem_regularLocus.mpr
          (Ideal.isRegularLocalRing_of_quotient_of_spanFinrank_le P_q hPq_span hdim_le)
      · rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hqIf ⊢
        exact le_sup_left.trans hqIf
    exact hI₀_bad (by rw [hdiff_eq]; exact hclosed_f)
  · have hdiff_eq :
        PrimeSpectrum.zeroLocus (I₀ : Set S) \ TauCeti.Excellence.regularLocus S =
          PrimeSpectrum.zeroLocus (I₀ : Set S) := by
      ext q
      simp only [Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
        and_iff_left_iff_imp]
      exact fun hIq hqreg ↦
        hp (TauCeti.Excellence.mem_regularLocus_of_le (p := q) (q := p) hIq hqreg)
    exact hI₀_bad (by rw [hdiff_eq]; exact PrimeSpectrum.isClosed_zeroLocus _)

private lemma clear_inr_pow_mem_sup {A : Type u} [CommRing A] {m : ℕ}
    (t₀ : MvPolynomial (Fin m) A) (S_rel : Ideal (MvPolynomial (Fin m ⊕ Unit) A))
    (hZ : MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl t₀ - 1 ∈ S_rel)
    (q : MvPolynomial (Fin m ⊕ Unit) A) :
    ∃ (D : ℕ) (Q : MvPolynomial (Fin m) A),
      MvPolynomial.rename Sum.inl t₀ ^ D * q - MvPolynomial.rename Sum.inl Q ∈ S_rel := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, MvPolynomial.C a, by simp⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨D₁, Q₁, h₁⟩ := ih₁; obtain ⟨D₂, Q₂, h₂⟩ := ih₂; let D := max D₁ D₂
    refine ⟨D, t₀ ^ (D - D₁) * Q₁ + t₀ ^ (D - D₂) * Q₂, ?_⟩
    have hid1 : MvPolynomial.rename Sum.inl t₀ ^ D * p₁ =
        MvPolynomial.rename Sum.inl t₀ ^ (D - D₁) *
          (MvPolynomial.rename Sum.inl t₀ ^ D₁ * p₁) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left D₁ D₂)]
    have hid2 : MvPolynomial.rename Sum.inl t₀ ^ D * p₂ =
        MvPolynomial.rename Sum.inl t₀ ^ (D - D₂) *
          (MvPolynomial.rename Sum.inl t₀ ^ D₂ * p₂) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right D₁ D₂)]
    have hid : MvPolynomial.rename Sum.inl t₀ ^ D * (p₁ + p₂) -
        MvPolynomial.rename Sum.inl (t₀ ^ (D - D₁) * Q₁ + t₀ ^ (D - D₂) * Q₂) =
        MvPolynomial.rename Sum.inl t₀ ^ (D - D₁) *
            (MvPolynomial.rename Sum.inl t₀ ^ D₁ * p₁ - MvPolynomial.rename Sum.inl Q₁) +
          MvPolynomial.rename Sum.inl t₀ ^ (D - D₂) *
            (MvPolynomial.rename Sum.inl t₀ ^ D₂ * p₂ - MvPolynomial.rename Sum.inl Q₂) := by
      rw [mul_add, hid1, hid2]; simp only [map_add, map_mul, map_pow]; ring
    exact hid ▸ S_rel.add_mem (S_rel.mul_mem_left _ h₁) (S_rel.mul_mem_left _ h₂)
  | mul_X p x ih =>
    obtain ⟨D, Q, hq⟩ := ih
    cases x with
    | inl j =>
      refine ⟨D, Q * MvPolynomial.X j, ?_⟩
      have hid : MvPolynomial.rename Sum.inl t₀ ^ D * (p * MvPolynomial.X (Sum.inl j)) -
          MvPolynomial.rename Sum.inl (Q * MvPolynomial.X j) =
          (MvPolynomial.rename Sum.inl t₀ ^ D * p - MvPolynomial.rename Sum.inl Q) *
            MvPolynomial.X (Sum.inl j) := by simp only [map_mul, MvPolynomial.rename_X]; ring
      exact hid ▸ S_rel.mul_mem_right _ hq
    | inr u =>
      cases u; refine ⟨D + 1, Q, ?_⟩
      have hid : MvPolynomial.rename Sum.inl t₀ ^ (D + 1) * (p * MvPolynomial.X (Sum.inr ())) -
          MvPolynomial.rename Sum.inl Q =
          (MvPolynomial.rename Sum.inl t₀ ^ D * p - MvPolynomial.rename Sum.inl Q) *
              (MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl t₀) +
            MvPolynomial.rename Sum.inl Q *
              (MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl t₀ - 1) := by
        rw [pow_succ']; ring
      exact hid ▸ S_rel.add_mem (S_rel.mul_mem_right _ hq) (S_rel.mul_mem_left _ hZ)

private lemma mem_of_pow_mul_mem_of_z_mul_sub_one {A : Type u} [CommRing A] {m : ℕ}
    (t₀ : MvPolynomial (Fin m) A) (S_rel : Ideal (MvPolynomial (Fin m ⊕ Unit) A))
    (hZ : MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl t₀ - 1 ∈ S_rel)
    {q : MvPolynomial (Fin m ⊕ Unit) A} {K : ℕ}
    (hK : MvPolynomial.rename Sum.inl t₀ ^ K * q ∈ S_rel) : q ∈ S_rel := by
  induction K with
  | zero => simpa using hK
  | succ K ih =>
    apply ih
    have h1 : 1 - MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl t₀ ∈ S_rel := by
      rw [← neg_sub]; exact S_rel.neg_mem hZ
    have hid : MvPolynomial.rename Sum.inl t₀ ^ K * q =
        (MvPolynomial.rename Sum.inl t₀ ^ K * q) *
            (1 - MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl t₀) +
          MvPolynomial.X (Sum.inr ()) * (MvPolynomial.rename Sum.inl t₀ ^ (K + 1) * q) := by
      rw [pow_succ']; ring
    exact hid ▸ S_rel.add_mem (S_rel.mul_mem_left _ h1) (S_rel.mul_mem_left _ hK)

private lemma isRegularRing_powerSeries_rat : IsRegularRing (PowerSeries ℚ) := by
  rw [isRegularRing_iff]; intro p hp
  rcases Ring.krullDimLE_one_iff.mp (inferInstance : Ring.KrullDimLE 1 (PowerSeries ℚ)) p hp with
      hmin | hmax
  · have hfield : IsField (Localization.AtPrime p) :=
      TauCeti.Excellence.isField_localization_of_mem_minimalPrimes hmin
    let instField : Field (Localization.AtPrime p) := hfield.toField; infer_instance
  · obtain rfl := IsLocalRing.eq_maximalIdeal hmax
    let e : (PowerSeries ℚ) ≃ₐ[PowerSeries ℚ]
        Localization.AtPrime (IsLocalRing.maximalIdeal (PowerSeries ℚ)) :=
      IsLocalization.atUnits (PowerSeries ℚ) (IsLocalRing.maximalIdeal (PowerSeries ℚ)).primeCompl
        fun x hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx
    exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv

private lemma surj_mvPolynomial_rat_of_X_eq_zero
    (D : Type) [CommRing D] [Algebra (PowerSeries ℚ) D] [Algebra.FiniteType (PowerSeries ℚ) D]
    (hdX : algebraMap (PowerSeries ℚ) D PowerSeries.X = 0) :
    ∃ (m : ℕ) (fℚ : ℚ →+* D) (w : Fin m → D),
      Function.Surjective (MvPolynomial.eval₂Hom fℚ w) := by
  let fℚ : ℚ →+* D := (algebraMap (PowerSeries ℚ) D).comp PowerSeries.C
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType (PowerSeries ℚ) D›.out
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let w : Fin (Fintype.card s) → D := fun j ↦ (e j).1
  refine ⟨Fintype.card s, fℚ, w, fun d ↦ ?_⟩
  have hd : d ∈ Algebra.adjoin (PowerSeries ℚ) (s : Set D) := by rw [hs]; trivial
  induction hd using Algebra.adjoin_induction with
  | mem x hx => exact ⟨MvPolynomial.X (e.symm ⟨x, hx⟩), by simp [w, e]⟩
  | algebraMap a =>
    refine ⟨MvPolynomial.C (PowerSeries.constantCoeff a), ?_⟩
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    conv_rhs => rw [PowerSeries.eq_X_mul_shift_add_const a]
    rw [map_add, map_mul, hdX, zero_mul, zero_add]
  | add x y _ _ hx hy =>
    obtain ⟨px, rfl⟩ := hx; obtain ⟨py, rfl⟩ := hy; exact ⟨px + py, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨px, rfl⟩ := hx; obtain ⟨py, rfl⟩ := hy; exact ⟨px * py, map_mul _ _ _⟩

private lemma isJ0_of_surj_mvPolynomial_rat (D : Type) [CommRing D] [IsDomain D]
    {m : ℕ} (fℚ : ℚ →+* D) (w : Fin m → D)
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom fℚ w)) :
    TauCeti.Excellence.IsJ0 D := by
  have hJ1Q : TauCeti.Excellence.IsJ1
      (MvPolynomial (Fin m) ℚ ⧸ RingHom.ker (MvPolynomial.eval₂Hom fℚ w)) :=
    TauCeti.Excellence.IsJ2.toIsJ1
  have hJ1D : TauCeti.Excellence.IsJ1 D :=
    TauCeti.Excellence.IsJ1.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)
  exact TauCeti.Excellence.IsJ0.of_isJ1_of_isReduced

private lemma isStandardSmooth_away_of_rel {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
    {m r : ℕ} (π : MvPolynomial (Fin m) A →ₐ[A] D) (hπ : Function.Surjective π)
    (τ : Fin r ↪ Fin m) (g : Fin r → MvPolynomial (Fin m) A)
    (hg : ∀ i, π (g i) = 0) (M_g N : MvPolynomial (Fin m) A)
    (hM : M_g = Matrix.det (Matrix.of fun i j : Fin r ↦ MvPolynomial.pderiv (τ j) (g i)))
    (hN : ∀ q, π q = 0 → N * q ∈ Ideal.span (Set.range g))
    (hD_nzd : π (M_g * N) ∈ nonZeroDivisors D) :
    Algebra.IsStandardSmooth A (Localization.Away (π (M_g * N))) := by
  classical
  let d₀ : D := π (M_g * N)
  let D_loc := Localization.Away d₀
  let val : Fin m ⊕ Unit → D_loc :=
    Sum.elim (fun j ↦ algebraMap D D_loc (π (MvPolynomial.X j)))
      (fun _ ↦ IsLocalization.Away.invSelf d₀)
  have haeval_rename : ∀ p : MvPolynomial (Fin m) A,
      MvPolynomial.aeval val (MvPolynomial.rename Sum.inl p) = algebraMap D D_loc (π p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.rename_C, MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, IsScalarTower.algebraMap_apply A D D_loc]
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p j hp => simp [map_mul, hp, val]
  have haeval_surj : Function.Surjective (MvPolynomial.aeval (R := A) val) := fun x ↦ by
    obtain ⟨k, d, hx⟩ := IsLocalization.Away.surj d₀ x
    obtain ⟨p, rfl⟩ := hπ d
    refine ⟨MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr ()) ^ k, ?_⟩
    rw [map_mul, map_pow, haeval_rename, show MvPolynomial.aeval (R := A) val
      (MvPolynomial.X (Sum.inr ())) = IsLocalization.Away.invSelf d₀ from by simp [val]]
    apply (IsLocalization.Away.algebraMap_pow_isUnit (S := D_loc) d₀ k).mul_right_cancel
    rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf d₀),
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]; exact hx.symm
  let rel : Fin r ⊕ Unit → MvPolynomial (Fin m ⊕ Unit) A :=
    Sum.elim (fun i ↦ MvPolynomial.rename Sum.inl (g i))
      (fun _ ↦ MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl (M_g * N) - 1)
  let S_rel : Ideal (MvPolynomial (Fin m ⊕ Unit) A) := Ideal.span (Set.range rel)
  have hZ_rel : MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl (M_g * N) - 1 ∈ S_rel :=
    Ideal.subset_span ⟨Sum.inr (), rfl⟩
  have hle_ker : S_rel ≤ RingHom.ker (MvPolynomial.aeval (R := A) val) := by
    rw [Ideal.span_le, Set.range_subset_iff]
    rintro (i | ⟨⟨⟩⟩)
    · change MvPolynomial.aeval val (MvPolynomial.rename Sum.inl (g i)) = 0
      rw [haeval_rename, hg i, map_zero]
    · change MvPolynomial.aeval val
        (MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl (M_g * N) - 1) = 0
      rw [map_sub, map_mul, map_one, MvPolynomial.aeval_X, haeval_rename]
      change IsLocalization.Away.invSelf d₀ * algebraMap D D_loc d₀ - 1 = 0
      rw [mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
  have hD_inj : Function.Injective (algebraMap D D_loc) :=
    IsLocalization.injective (M := Submonoid.powers d₀) D_loc fun _ ⟨k, hk⟩ ↦
      hk ▸ pow_mem hD_nzd k
  have hker : S_rel = RingHom.ker (MvPolynomial.aeval (R := A) val) := by
    refine le_antisymm hle_ker fun q hq ↦ ?_
    change MvPolynomial.aeval val q = 0 at hq
    obtain ⟨D_exp, Q, hQ_sub⟩ := clear_inr_pow_mem_sup (M_g * N) S_rel hZ_rel q
    have hQ0 : π Q = 0 := hD_inj <| by
      have h0 : MvPolynomial.aeval val
          (MvPolynomial.rename Sum.inl (M_g * N) ^ D_exp * q - MvPolynomial.rename Sum.inl Q) =
          0 := hle_ker hQ_sub
      rw [map_sub, map_mul, hq, mul_zero, zero_sub, neg_eq_zero, haeval_rename] at h0
      simpa using h0
    have hNQ_rel : MvPolynomial.rename Sum.inl (N * Q) ∈ S_rel := by
      have hmap : Ideal.map (MvPolynomial.rename Sum.inl) (Ideal.span (Set.range g)) ≤ S_rel := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨Sum.inl i, rfl⟩
      exact hmap (Ideal.mem_map_of_mem _ (hN Q hQ0))
    have hpow_rel : MvPolynomial.rename Sum.inl (M_g * N) ^ (D_exp + 1) * q ∈ S_rel := by
      have hid : MvPolynomial.rename Sum.inl (M_g * N) ^ (D_exp + 1) * q =
          MvPolynomial.rename Sum.inl (M_g * N) *
              (MvPolynomial.rename Sum.inl (M_g * N) ^ D_exp * q - MvPolynomial.rename Sum.inl Q) +
            MvPolynomial.rename Sum.inl M_g * MvPolynomial.rename Sum.inl (N * Q) := by
        simp only [map_mul, pow_succ']; ring
      exact hid ▸ S_rel.add_mem (S_rel.mul_mem_left _ hQ_sub) (S_rel.mul_mem_left _ hNQ_rel)
    exact mem_of_pow_mul_mem_of_z_mul_sub_one (M_g * N) S_rel hZ_rel hpow_rel
  let prepres : Algebra.PreSubmersivePresentation A D_loc (Fin m ⊕ Unit) (Fin r ⊕ Unit) :=
    { toPresentation :=
        { toGenerators := Algebra.Generators.ofSurjective val haeval_surj
          relation := rel
          span_range_relation_eq_ker := by
            change S_rel = RingHom.ker (MvPolynomial.aeval (R := A) val); exact hker }
      map := Sum.elim (fun j ↦ Sum.inl (τ j)) Sum.inr
      map_inj := Function.Injective.sumElim (Sum.inl_injective.comp τ.injective)
        Sum.inr_injective (by simp) }
  have hp_zero : ∀ p : MvPolynomial (Fin m) A,
      MvPolynomial.pderiv (Sum.inr () : Fin m ⊕ Unit) (MvPolynomial.rename Sum.inl p) = 0 :=
    fun p ↦ MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hmem ↦ by
      have hvars := MvPolynomial.vars_rename Sum.inl p hmem; simp at hvars
  have hjac : IsUnit prepres.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have h11 : prepres.jacobiMatrix.toBlocks₁₁ = Matrix.of fun i j : Fin r ↦
        MvPolynomial.rename Sum.inl (MvPolynomial.pderiv (τ i) (g j)) := Matrix.ext fun i j ↦ by
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply,
        Algebra.PreSubmersivePresentation.jacobiMatrix_apply, prepres, rel, Sum.elim_inl]
      exact MvPolynomial.pderiv_rename Sum.inl_injective _ _
    have h21 : prepres.jacobiMatrix.toBlocks₂₁ = 0 := Matrix.ext fun ⟨⟩ j ↦ by
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply,
        Algebra.PreSubmersivePresentation.jacobiMatrix_apply, prepres, rel, Sum.elim_inr,
        Sum.elim_inl, Matrix.zero_apply]; exact hp_zero (g j)
    have h22 : prepres.jacobiMatrix.toBlocks₂₂ =
        Matrix.diagonal (fun _ : Unit ↦ MvPolynomial.rename Sum.inl (M_g * N)) :=
      Matrix.ext fun ⟨⟩ ⟨⟩ ↦ by
        simp only [Matrix.toBlocks₂₂, Matrix.of_apply,
          Algebra.PreSubmersivePresentation.jacobiMatrix_apply, prepres, rel, Sum.elim_inr,
          Matrix.diagonal_apply_eq]
        rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz, hp_zero]
        simp [MvPolynomial.pderiv_X]
    have hdet_mat : prepres.jacobiMatrix.det =
        MvPolynomial.rename Sum.inl M_g * MvPolynomial.rename Sum.inl (M_g * N) := by
      rw [← Matrix.fromBlocks_toBlocks prepres.jacobiMatrix, h21, Matrix.det_fromBlocks_zero₂₁,
        h11, h22, Matrix.det_diagonal]
      simp only [Fintype.prod_unique]; congr 1; symm
      rw [hM, ← Matrix.det_transpose (Matrix.of fun i j : Fin r ↦ MvPolynomial.pderiv (τ j) (g i))]
      change (MvPolynomial.rename (Sum.inl : Fin m → Fin m ⊕ Unit))
          (Matrix.of fun i j : Fin r ↦ MvPolynomial.pderiv (τ i) (g j)).det = _
      rw [← RingHom.coe_coe (MvPolynomial.rename (Sum.inl : Fin m → Fin m ⊕ Unit)),
        RingHom.map_det]; rfl
    rw [prepres.algebraMap_eq, hdet_mat, map_mul]
    have hval : prepres.val = val := rfl
    change IsUnit (MvPolynomial.aeval prepres.val (MvPolynomial.rename Sum.inl M_g) *
      MvPolynomial.aeval prepres.val (MvPolynomial.rename Sum.inl (M_g * N)))
    rw [hval, haeval_rename, haeval_rename]
    have hd₀_unit : IsUnit (algebraMap D D_loc d₀) := IsLocalization.Away.algebraMap_isUnit d₀
    have hM_unit : IsUnit (algebraMap D D_loc (π M_g)) :=
      isUnit_of_mul_isUnit_left (y := algebraMap D D_loc (π N))
        (by rw [← map_mul, ← map_mul]; exact hd₀_unit)
    exact hM_unit.mul hd₀_unit
  exact ({ toPreSubmersivePresentation := prepres, jacobian_isUnit := hjac } :
    Algebra.SubmersivePresentation A D_loc (Fin m ⊕ Unit) (Fin r ⊕ Unit)).isStandardSmooth

/-- Every finite-type `ℚ⟦X⟧`-domain satisfies Grothendieck's condition `J-0`. -/
theorem isJ0_of_finiteType_domain_powerSeries_rat (D : Type) [CommRing D] [IsDomain D]
    [Algebra (PowerSeries ℚ) D] [Algebra.FiniteType (PowerSeries ℚ) D] :
    TauCeti.Excellence.IsJ0 D := by
  classical
  by_cases hdX : algebraMap (PowerSeries ℚ) D PowerSeries.X = 0
  · obtain ⟨m, fℚ, w, hsurj⟩ := surj_mvPolynomial_rat_of_X_eq_zero D hdX
    exact isJ0_of_surj_mvPolynomial_rat D fℚ w hsurj
  · let A := PowerSeries ℚ
    let φ : A →+* D := algebraMap A D
    have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun a ha ↦ by
      by_contra ha0
      have hfac : a = (PowerSeries.X : A) ^ a.order.toNat * PowerSeries.divXPowOrder a :=
        PowerSeries.X_pow_order_mul_divXPowOrder.symm
      have hu : IsUnit (PowerSeries.divXPowOrder a) :=
        PowerSeries.isUnit_divided_by_X_pow_order ha0
      have hmul0 : φ PowerSeries.X ^ a.order.toNat * φ (PowerSeries.divXPowOrder a) = 0 := by
        rw [← map_pow, ← map_mul, ← hfac, ha]
      rcases mul_eq_zero.mp hmul0 with hpow | hu0
      · exact hdX (eq_zero_of_pow_eq_zero hpow)
      · exact (hu.map φ).ne_zero hu0
    obtain ⟨m, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
      (inferInstance : Algebra.FiniteType A D)
    let w : Fin m → D := fun j ↦ π (MvPolynomial.X j)
    have hπ_eq : ∀ p : MvPolynomial (Fin m) A, π p = MvPolynomial.eval₂Hom φ w p := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.eval₂Hom_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, w]
    let K := FractionRing A
    let Ω := FractionRing D
    let φK : K →+* Ω := IsFractionRing.map (K := K) (L := Ω) hφ
    let instAlgK : Algebra K Ω := RingHom.toAlgebra φK
    have hK_charZero : CharZero K := by
      have hℚK : Function.Injective ((algebraMap A K).comp PowerSeries.C) :=
        (IsFractionRing.injective A K).comp PowerSeries.C_injective
      exact (RingHom.charZero_iff hℚK).mp inferInstance
    let wΩ : Fin m → Ω := fun j ↦ algebraMap D Ω (w j)
    obtain ⟨r, τ, fK, _, _, hfK_eval, hdetK, hindK, hsepK⟩ :=
      TauCeti.AlgebraicGeometry.exists_separating_jacobian_system
        (TauCeti.AlgebraicGeometry.hasSeparableMinimalRelations_of_charZero K Ω) wΩ Finset.univ
    let coeffs : Finset K :=
      Finset.univ.biUnion fun i : Fin r ↦ (fK i).support.image (fK i).coeff
    obtain ⟨⟨c, hc_nzd⟩, hc_mult⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) coeffs
    have hc_ne : c ≠ 0 := nonZeroDivisors.ne_zero hc_nzd
    have hlift_poly : ∀ i : Fin r, ∃ g_i : MvPolynomial (Fin m) A,
        MvPolynomial.map (algebraMap A K) g_i = MvPolynomial.C (algebraMap A K c) * fK i := by
      intro i
      have hce : ∀ e : Fin m →₀ ℕ,
          ∃ a_e : A, algebraMap A K a_e = algebraMap A K c * (fK i).coeff e := fun e ↦ by
        by_cases he : e ∈ (fK i).support
        · obtain ⟨a_e, ha_e⟩ := hc_mult ((fK i).coeff e)
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ he⟩)
          exact ⟨a_e, by simpa [Algebra.smul_def] using ha_e⟩
        · exact ⟨0, by rw [MvPolynomial.notMem_support_iff.mp he, mul_zero, map_zero]⟩
      choose a_e ha_e using hce
      refine ⟨∑ e ∈ (fK i).support, MvPolynomial.monomial e (a_e e), ?_⟩
      rw [map_sum]; conv_rhs => rw [(fK i).as_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, ha_e e]
    choose g hg_map using hlift_poly
    have hcomm : ∀ p : MvPolynomial (Fin m) A,
        MvPolynomial.aeval wΩ (MvPolynomial.map (algebraMap A K) p) =
          algebraMap D Ω (MvPolynomial.eval₂Hom φ w p) := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C a =>
        simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C]
        exact IsLocalization.map_eq (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hφ) a
      | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
      | mul_X p j hp => simp [map_mul, hp, wΩ]
    have hg_eval : ∀ i : Fin r, MvPolynomial.eval₂Hom φ w (g i) = 0 := fun i ↦
      IsFractionRing.injective D Ω
        (by rw [map_zero, ← hcomm, hg_map i, map_mul, hfK_eval i, mul_zero])
    let M_g : MvPolynomial (Fin m) A :=
      Matrix.det (Matrix.of fun i j : Fin r ↦ MvPolynomial.pderiv (τ j) (g i))
    have hM_map : MvPolynomial.map (algebraMap A K) M_g =
        MvPolynomial.C (algebraMap A K c) ^ r *
          Matrix.det (Matrix.of fun i j : Fin r ↦ MvPolynomial.pderiv (τ j) (fK i)) := by
      have hmat :
          (MvPolynomial.map (algebraMap A K)).mapMatrix
              (Matrix.of fun i j : Fin r ↦ MvPolynomial.pderiv (τ j) (g i)) =
            (MvPolynomial.C (algebraMap A K c) : MvPolynomial (Fin m) K) •
              Matrix.of fun i j : Fin r ↦ MvPolynomial.pderiv (τ j) (fK i) := by
        refine Matrix.ext fun i j ↦ ?_
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul]
        rw [← MvPolynomial.pderiv_map, hg_map i, MvPolynomial.pderiv_C_mul]
      change MvPolynomial.map (algebraMap A K) (Matrix.det _) = _
      rw [RingHom.map_det, hmat, Matrix.det_smul, Fintype.card_fin]
    have hdet_eval : MvPolynomial.eval₂Hom φ w M_g ≠ 0 := fun h0 ↦ by
      have h0Ω : MvPolynomial.aeval wΩ (MvPolynomial.map (algebraMap A K) M_g) = 0 := by
        rw [hcomm, h0, map_zero]
      rw [hM_map, map_mul, map_pow, MvPolynomial.aeval_C] at h0Ω
      rcases mul_eq_zero.mp h0Ω with hcpow | hdet0
      · exact hc_ne (IsFractionRing.injective A K ((algebraMap K Ω).injective
          (by simpa using eq_zero_of_pow_eq_zero hcpow)))
      · exact hdetK hdet0
    let e_other : {ν : Fin m // ν ∉ Set.range τ} ≃
        {ν : Fin m // ν ∈ (Finset.univ : Finset (Fin m)) ∧ ν ∉ Set.range τ} :=
      ⟨fun ν ↦ ⟨ν.1, Finset.mem_univ _, ν.2⟩, fun ν ↦ ⟨ν.1, ν.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hrange_other : Set.range (fun ν : {ν : Fin m // ν ∉ Set.range τ} ↦ wΩ ν.1) =
        Set.range (fun ν : {ν : Fin m // ν ∈ (Finset.univ : Finset (Fin m)) ∧ ν ∉ Set.range τ} ↦
          wΩ ν.1) :=
      Set.ext fun y ↦ ⟨fun ⟨ν, h⟩ ↦ ⟨e_other ν, h⟩, fun ⟨ν, h⟩ ↦ ⟨e_other.symm ν, h⟩⟩
    have halg : AlgebraicIndependent K (fun ν : {ν : Fin m // ν ∉ Set.range τ} ↦ wΩ ν.1) ∧
        ∀ j : Fin m, IsSeparable (IntermediateField.adjoin K
          (Set.range (fun ν : {ν : Fin m // ν ∉ Set.range τ} ↦ wΩ ν.1))) (wΩ j) :=
      ⟨hindK.comp e_other e_other.injective, fun j ↦ hrange_other ▸ hsepK j (Finset.mem_univ j)⟩
    obtain ⟨N, hN_ne, hN_mem⟩ :=
      TauCeti.AlgebraicGeometry.jacobian_localization_domain φ hφ w τ g hg_eval hdet_eval halg
    let d₀ : D := π (M_g * N)
    have hd₀_ne : d₀ ≠ 0 := by
      have hd₀_eq : d₀ = MvPolynomial.eval₂Hom φ w M_g * MvPolynomial.eval₂Hom φ w N := by
        change π (M_g * N) = _; rw [hπ_eq, map_mul]
      exact hd₀_eq ▸ mul_ne_zero hdet_eval hN_ne
    have hstd : Algebra.IsStandardSmooth A (Localization.Away d₀) :=
      isStandardSmooth_away_of_rel π hπ τ g (fun i ↦ by rw [hπ_eq, hg_eval i]) M_g N rfl
        (fun q hq ↦ hN_mem q (by rwa [← hπ_eq])) (mem_nonZeroDivisors_of_ne_zero hd₀_ne)
    have hD_noeth : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing A D
    have hDloc_noeth : IsNoetherianRing (Localization.Away d₀) :=
      IsLocalization.isNoetherianRing (.powers d₀) (Localization.Away d₀) inferInstance
    have hsmooth : Algebra.Smooth A (Localization.Away d₀) := inferInstance
    have hregMap : TauCeti.Excellence.RegularAlgebraMap A (Localization.Away d₀) :=
      TauCeti.Excellence.RegularAlgebraMap.of_smooth
    have hregA : IsRegularRing A := isRegularRing_powerSeries_rat
    have hreg_Dloc : IsRegularRing (Localization.Away d₀) :=
      TauCeti.Excellence.RegularAlgebraMap.isRegularRing (R := A)
    exact (TauCeti.Excellence.isJ0_iff D).mpr
      ⟨PrimeSpectrum.basicOpen d₀, PrimeSpectrum.isOpen_basicOpen, ⟨⟨⊥, Ideal.isPrime_bot⟩, hd₀_ne⟩,
        TauCeti.Excellence.basicOpen_subset_regularLocus_of_isRegularRing⟩

/-- `ℚ⟦X⟧` satisfies Grothendieck's condition `J-2`. -/
theorem isJ2_powerSeries_rat : TauCeti.Excellence.IsJ2 (PowerSeries ℚ) := by
  rw [TauCeti.Excellence.isJ2_iff]; intro S _ _ _; rw [TauCeti.Excellence.isJ1_iff]
  have hNoeth : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (PowerSeries ℚ) S
  refine isOpen_regularLocus_of_forall_isJ0_quotient fun p ↦ ?_
  have hft : Algebra.FiniteType (PowerSeries ℚ) (S ⧸ p.asIdeal) :=
    Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  exact isJ0_of_finiteType_domain_powerSeries_rat (S ⧸ p.asIdeal)

/-- `ℚ⟦X⟧` is an excellent ring. -/
theorem isExcellentRing_powerSeries_rat : TauCeti.Excellence.IsExcellentRing (PowerSeries ℚ) := by
  have hreg : IsRegularRing (PowerSeries ℚ) := isRegularRing_powerSeries_rat
  have hUC : TauCeti.Excellence.IsUniversallyCatenary (PowerSeries ℚ) :=
    IsRegularRing.isUniversallyCatenary
  have hAdic : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  have hG : TauCeti.Excellence.IsGRing (PowerSeries ℚ) :=
    TauCeti.Excellence.IsGRing.of_isAdicComplete
  exact (TauCeti.Excellence.isExcellentRing_iff (PowerSeries ℚ)).mpr
    ⟨inferInstance, hUC, hG, isJ2_powerSeries_rat⟩

/-- `ℚ⟦X⟧` is a Henselian local ring. -/
theorem henselianLocalRing_powerSeries_rat : HenselianLocalRing (PowerSeries ℚ) := by
  have hAdic : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  exact TauCeti.IsAdicComplete.henselianLocalRing (PowerSeries ℚ)

/-- `ℚ⟦X⟧` is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay_powerSeries_rat : TauCeti.Ring.IsCohenMacaulay (PowerSeries ℚ) := by
  have hreg : IsRegularRing (PowerSeries ℚ) := isRegularRing_powerSeries_rat
  exact TauCeti.Ring.IsCohenMacaulay.of_isRegularRing

/-- `ℚ⟦X⟧` has Krull dimension `1`. -/
theorem ringKrullDim_powerSeries_rat : ringKrullDim (PowerSeries ℚ) = 1 :=
  IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ)

/-- `ℚ⟦X⟧` is canonically isomorphic as a `ℚ⟦X⟧`-algebra to its maximal-ideal adic completion. -/
noncomputable def adicCompletionEquiv_powerSeries_rat :
    AdicCompletion (IsLocalRing.maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) ≃ₐ[PowerSeries ℚ]
      PowerSeries ℚ :=
  let hAdic : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  (AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal (PowerSeries ℚ))).symm

end PowerSeriesRatProperties

section Section4Counterexamples

private lemma coeff_zero_sq (z : PowerSeries ℚ) :
    PowerSeries.coeff 0 (z ^ 2) = PowerSeries.coeff 0 z * PowerSeries.coeff 0 z := by
  rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j ↦ PowerSeries.coeff i z * PowerSeries.coeff j z, Finset.sum_range_one]

private lemma coeff_two_sq (z : PowerSeries ℚ) :
    PowerSeries.coeff 2 (z ^ 2) = PowerSeries.coeff 0 z * PowerSeries.coeff 2 z +
      PowerSeries.coeff 1 z * PowerSeries.coeff 1 z +
      PowerSeries.coeff 2 z * PowerSeries.coeff 0 z := by
  rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j ↦ PowerSeries.coeff i z * PowerSeries.coeff j z, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]

private lemma coeff_three_sq (z : PowerSeries ℚ) :
    PowerSeries.coeff 3 (z ^ 2) = PowerSeries.coeff 0 z * PowerSeries.coeff 3 z +
      PowerSeries.coeff 1 z * PowerSeries.coeff 2 z +
      PowerSeries.coeff 2 z * PowerSeries.coeff 1 z +
      PowerSeries.coeff 3 z * PowerSeries.coeff 0 z := by
  rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j ↦ PowerSeries.coeff i z * PowerSeries.coeff j z, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

private lemma no_root_e1_c0 (z : PowerSeries ℚ) :
    z ^ 2 + PowerSeries.X * z + PowerSeries.X ^ 2 ≠ 0 := by
  intro h; have h0 := congrArg (PowerSeries.coeff 0) h
  simp only [map_add, coeff_zero_sq, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X_pow,
    map_zero] at h0
  norm_num at h0
  have hz0 : PowerSeries.coeff 0 z = 0 := by simp [h0]
  have h2 := congrArg (PowerSeries.coeff 2) h
  simp only [map_add, coeff_two_sq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow,
    hz0, zero_mul, mul_zero, zero_add, add_zero, map_zero] at h2
  norm_num at h2; nlinarith [sq_nonneg (PowerSeries.coeff 1 z + 1 / 2)]

private lemma no_root_e0 (z : PowerSeries ℚ) : z ^ 2 + 1 ≠ 0 := fun h ↦ by
  have h0 := congrArg (PowerSeries.coeff 0) h
  rw [map_add, coeff_zero_sq, PowerSeries.coeff_zero_one, map_zero] at h0
  nlinarith [sq_nonneg (PowerSeries.coeff 0 z)]

private lemma no_root_gr1_e1 (z : PowerSeries ℚ) :
    (z - PowerSeries.X) ^ 2 + PowerSeries.X ^ 3 ≠ 0 := by
  intro h; have h0 := congrArg (PowerSeries.coeff 0) h
  simp only [map_add, coeff_zero_sq, map_sub, PowerSeries.coeff_zero_X, PowerSeries.coeff_X_pow,
    map_zero] at h0
  norm_num at h0
  have h0sub : PowerSeries.coeff 0 (z - PowerSeries.X) = 0 := by simp [h0]
  have h2 := congrArg (PowerSeries.coeff 2) h
  simp only [map_add, coeff_two_sq, h0sub, zero_mul, mul_zero, zero_add, add_zero,
    PowerSeries.coeff_X_pow, map_zero] at h2
  norm_num at h2
  have h1sub : PowerSeries.coeff 1 (z - PowerSeries.X) = 0 := by
    rw [map_sub, PowerSeries.coeff_X]; simp [h2]
  have h3 := congrArg (PowerSeries.coeff 3) h
  simp only [map_add, coeff_three_sq, h0sub, h1sub, zero_mul, mul_zero, zero_add, add_zero,
    PowerSeries.coeff_X_pow, map_zero] at h3
  norm_num at h3

private lemma X_mem_maximalIdeal_powerSeries_rat :
    (PowerSeries.X : PowerSeries ℚ) ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ) := by
  rw [PowerSeries.maximalIdeal_eq_span_X]; exact Ideal.subset_span rfl

private lemma one_mem_colon_singleton (f₀ : MvPolynomial (Fin 1) (PowerSeries ℚ)) :
    (1 : MvPolynomial (Fin 1) (PowerSeries ℚ)) ∈
      (Ideal.span (Set.range fun _ : Fin 1 ↦ f₀)).colon (Ideal.span {f₀}) := by
  rw [Submodule.mem_colon]; intro q hq; rwa [smul_eq_mul, one_mul, Set.range_const]

private lemma lift_eval_zero_mod_pow (f₀ : MvPolynomial (Fin 1) (PowerSeries ℚ))
    (k : ℕ) (y₀ : PowerSeries ℚ)
    (hf : MvPolynomial.eval ![y₀] f₀ ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ) ^ k) :
    ∃ v : (MvPolynomial (Fin 1) (PowerSeries ℚ) ⧸ Ideal.span {f₀}) →ₐ[PowerSeries ℚ]
        (PowerSeries ℚ ⧸ IsLocalRing.maximalIdeal (PowerSeries ℚ) ^ k),
      ∀ p, v (Ideal.Quotient.mk (Ideal.span {f₀}) p) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal (PowerSeries ℚ) ^ k)
          (MvPolynomial.eval ![y₀] p) := by
  let ev0 : MvPolynomial (Fin 1) (PowerSeries ℚ) →ₐ[PowerSeries ℚ]
      (PowerSeries ℚ ⧸ IsLocalRing.maximalIdeal (PowerSeries ℚ) ^ k) :=
    (Ideal.Quotient.mkₐ (PowerSeries ℚ) (IsLocalRing.maximalIdeal (PowerSeries ℚ) ^ k)).comp
      (MvPolynomial.aeval ![y₀])
  have hev0 : ∀ q ∈ Ideal.span {f₀}, ev0 q = 0 := fun q hq ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
    have hf0 : ev0 f₀ = 0 := by
      change Ideal.Quotient.mk _ (MvPolynomial.eval ![y₀] f₀) = 0
      rwa [Ideal.Quotient.eq_zero_iff_mem]
    rw [map_mul, hf0, zero_mul]
  exact ⟨Ideal.Quotient.liftₐ (Ideal.span {f₀}) ev0 hev0, fun _ ↦ rfl⟩

private lemma no_algHom_quotient_of_no_root (f₀ : MvPolynomial (Fin 1) (PowerSeries ℚ))
    (hno : ∀ z : PowerSeries ℚ, MvPolynomial.eval ![z] f₀ ≠ 0) :
    ¬ ∃ _ : (MvPolynomial (Fin 1) (PowerSeries ℚ) ⧸ Ideal.span {f₀}) →ₐ[PowerSeries ℚ]
        PowerSeries ℚ, True := by
  rintro ⟨v'', -⟩
  let z : PowerSeries ℚ := v'' (Ideal.Quotient.mk (Ideal.span {f₀}) (MvPolynomial.X 0))
  have hv_eval : ∀ p, v'' (Ideal.Quotient.mk (Ideal.span {f₀}) p) = MvPolynomial.eval ![z] p := by
    intro p; induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.eval_C, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
        AlgHom.commutes]; rfl
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p j h => fin_cases j; simp [map_mul, h, z]
  exact hno z (by rw [← hv_eval, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
    map_zero])

private lemma no_algHom_adicCompletion_of_no_root (f₀ : MvPolynomial (Fin 1) (PowerSeries ℚ))
    (hno : ∀ z : PowerSeries ℚ, MvPolynomial.eval ![z] f₀ ≠ 0) :
    ¬ ∃ _ : (MvPolynomial (Fin 1) (PowerSeries ℚ) ⧸ Ideal.span {f₀}) →ₐ[PowerSeries ℚ]
        AdicCompletion (IsLocalRing.maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ), True := by
  rintro ⟨v', -⟩
  exact no_algHom_quotient_of_no_root f₀ hno
    ⟨adicCompletionEquiv_powerSeries_rat.toAlgHom.comp v', trivial⟩

/-- Counterexample to the unrepaired Theorem `gr` (`main.tex:558-563`) for `e = 1, c = 0` on the
1-dimensional excellent Henselian Cohen–Macaulay local domain `A = ℚ⟦X⟧`: `f = Y² + X Y + X²`,
`I = (f)`, `M = 2Y + X`, `N = 1`, and `v : A[Y]/I → A/m²` (`Y ↦ 0`) satisfy `(v(MN)) ⊇ m/m²`,
yet no `A`-algebra map `v' : A[Y]/I → AdicCompletion m A` exists. -/
theorem unrepaired_theorem_gr_false_e1_c0 :
    let A := PowerSeries ℚ; let m := IsLocalRing.maximalIdeal A
    let f₀ : MvPolynomial (Fin 1) A :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.C PowerSeries.X * MvPolynomial.X 0 +
        MvPolynomial.C (PowerSeries.X ^ 2)
    let f : Fin 1 → Ideal.span {f₀} := fun _ ↦ ⟨f₀, Ideal.subset_span rfl⟩
    let M := Matrix.det (Matrix.of fun i j : Fin 1 ↦ MvPolynomial.pderiv j (f i).1)
    (1 : MvPolynomial (Fin 1) A) ∈
        (Ideal.span (Set.range fun i ↦ (f i).1)).colon (Ideal.span {f₀}) ∧
      (∃ v : (MvPolynomial (Fin 1) A ⧸ Ideal.span {f₀}) →ₐ[A] (A ⧸ m ^ (2 * 1 + 0)),
        Ideal.map (Ideal.Quotient.mk (m ^ (2 * 1 + 0))) (m ^ 1) ≤
          Ideal.span {v (Ideal.Quotient.mk (Ideal.span {f₀}) (M * 1))}) ∧
      ¬ (∃ _ : (MvPolynomial (Fin 1) A ⧸ Ideal.span {f₀}) →ₐ[A] AdicCompletion m A, True) ∧
      TauCeti.Excellence.IsExcellentRing A ∧ HenselianLocalRing A ∧
        TauCeti.Ring.IsCohenMacaulay A ∧ ringKrullDim A = 1 := by
  intro A m f₀ f M
  refine ⟨one_mem_colon_singleton f₀, ?_, ?_, isExcellentRing_powerSeries_rat,
    henselianLocalRing_powerSeries_rat, isCohenMacaulay_powerSeries_rat,
    ringKrullDim_powerSeries_rat⟩
  · have hf0_mem : MvPolynomial.eval ![0] f₀ ∈ m ^ (2 * 1 + 0) :=
      (show MvPolynomial.eval ![(0 : A)] f₀ = PowerSeries.X ^ 2 by simp [f₀]) ▸
        Ideal.pow_mem_pow X_mem_maximalIdeal_powerSeries_rat 2
    obtain ⟨v, hv⟩ := lift_eval_zero_mod_pow f₀ (2 * 1 + 0) 0 hf0_mem
    refine ⟨v, ?_⟩
    have hM_eq : M = 2 * MvPolynomial.X 0 + MvPolynomial.C PowerSeries.X := by
      change Matrix.det (Matrix.of fun i j : Fin 1 ↦ MvPolynomial.pderiv j f₀) = _
      rw [Matrix.det_fin_one]; simp [f₀]
    rw [hv (M * 1), hM_eq, show MvPolynomial.eval ![(0 : A)]
        ((2 * MvPolynomial.X 0 + MvPolynomial.C PowerSeries.X) * 1) = PowerSeries.X by simp,
      pow_one, Ideal.map_le_iff_le_comap]
    refine (le_of_eq PowerSeries.maximalIdeal_eq_span_X).trans (Ideal.span_le.mpr ?_)
    exact Set.singleton_subset_iff.mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))
  · exact no_algHom_adicCompletion_of_no_root f₀ fun z hz ↦ no_root_e1_c0 z (by simpa [f₀] using hz)

/-- Counterexample to the unrepaired Theorem `gr` (`main.tex:558-563`) for `e = 0, c = 0` on
`A = ℚ⟦X⟧`: `f = Y² + 1`, `I = (f)`, `M = 2Y`, `N = 1`, and `v : A[Y]/I → A/m⁰` satisfy
`(v(MN)) ⊇ m⁰/m⁰`, yet no `A`-algebra map `v' : A[Y]/I → AdicCompletion m A` exists. -/
theorem unrepaired_theorem_gr_false_e0_c0 :
    let A := PowerSeries ℚ; let m := IsLocalRing.maximalIdeal A
    let f₀ : MvPolynomial (Fin 1) A := MvPolynomial.X 0 ^ 2 + 1
    let f : Fin 1 → Ideal.span {f₀} := fun _ ↦ ⟨f₀, Ideal.subset_span rfl⟩
    let M := Matrix.det (Matrix.of fun i j : Fin 1 ↦ MvPolynomial.pderiv j (f i).1)
    (1 : MvPolynomial (Fin 1) A) ∈
        (Ideal.span (Set.range fun i ↦ (f i).1)).colon (Ideal.span {f₀}) ∧
      (∃ v : (MvPolynomial (Fin 1) A ⧸ Ideal.span {f₀}) →ₐ[A] (A ⧸ m ^ (2 * 0 + 0)),
        Ideal.map (Ideal.Quotient.mk (m ^ (2 * 0 + 0))) (m ^ 0) ≤
          Ideal.span {v (Ideal.Quotient.mk (Ideal.span {f₀}) (M * 1))}) ∧
      ¬ (∃ _ : (MvPolynomial (Fin 1) A ⧸ Ideal.span {f₀}) →ₐ[A] AdicCompletion m A, True) ∧
      TauCeti.Excellence.IsExcellentRing A ∧ HenselianLocalRing A ∧
        TauCeti.Ring.IsCohenMacaulay A ∧ ringKrullDim A = 1 := by
  intro A m f₀ f M
  refine ⟨one_mem_colon_singleton f₀, ?_, ?_, isExcellentRing_powerSeries_rat,
    henselianLocalRing_powerSeries_rat, isCohenMacaulay_powerSeries_rat,
    ringKrullDim_powerSeries_rat⟩
  · obtain ⟨v, _⟩ := lift_eval_zero_mod_pow f₀ (2 * 0 + 0) 0 (by simp)
    have hsub : Subsingleton (A ⧸ m ^ (2 * 0 + 0)) :=
      Submodule.Quotient.subsingleton_iff.mpr (by simp)
    exact ⟨v, fun x _ ↦ by rw [Subsingleton.elim x 0]; exact Ideal.zero_mem _⟩
  · exact no_algHom_adicCompletion_of_no_root f₀ fun z hz ↦ no_root_e0 z (by simpa [f₀] using hz)

/-- Counterexample to the unrepaired Corollary (`main.tex:581-582`) for `c = 0` on the
1-dimensional excellent Henselian Cohen–Macaulay local domain `A = ℚ⟦X⟧`, covering both
`(e = 1, c = 0)` and `(e = 0, c = 0)`. -/
theorem unrepaired_corollary_false_c0 :
    let A := PowerSeries ℚ; let m := IsLocalRing.maximalIdeal A
    let f₁ : MvPolynomial (Fin 1) A :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.C PowerSeries.X * MvPolynomial.X 0 +
        MvPolynomial.C (PowerSeries.X ^ 2)
    let f₂ : MvPolynomial (Fin 1) A := MvPolynomial.X 0 ^ 2 + 1
    let fn₁ : Fin 1 → Ideal.span {f₁} := fun _ ↦ ⟨f₁, Ideal.subset_span rfl⟩
    let fn₂ : Fin 1 → Ideal.span {f₂} := fun _ ↦ ⟨f₂, Ideal.subset_span rfl⟩
    let M₁ := Matrix.det (Matrix.of fun i j : Fin 1 ↦ MvPolynomial.pderiv j (fn₁ i).1)
    let M₂ := Matrix.det (Matrix.of fun i j : Fin 1 ↦ MvPolynomial.pderiv j (fn₂ i).1)
    TauCeti.Excellence.IsExcellentRing A ∧ HenselianLocalRing A ∧
      TauCeti.Ring.IsCohenMacaulay A ∧ ringKrullDim A = 1 ∧
      ((1 : MvPolynomial (Fin 1) A) ∈
          (Ideal.span (Set.range fun i ↦ (fn₁ i).1)).colon (Ideal.span {f₁}) ∧
        (∃ v : (MvPolynomial (Fin 1) A ⧸ Ideal.span {f₁}) →ₐ[A] (A ⧸ m ^ (2 * 1 + 0)),
          Ideal.map (Ideal.Quotient.mk (m ^ (2 * 1 + 0))) (m ^ 1) ≤
            Ideal.span {v (Ideal.Quotient.mk (Ideal.span {f₁}) (M₁ * 1))}) ∧
        ¬ ∃ _ : (MvPolynomial (Fin 1) A ⧸ Ideal.span {f₁}) →ₐ[A] A, True) ∧
      ((1 : MvPolynomial (Fin 1) A) ∈
          (Ideal.span (Set.range fun i ↦ (fn₂ i).1)).colon (Ideal.span {f₂}) ∧
        (∃ v : (MvPolynomial (Fin 1) A ⧸ Ideal.span {f₂}) →ₐ[A] (A ⧸ m ^ (2 * 0 + 0)),
          Ideal.map (Ideal.Quotient.mk (m ^ (2 * 0 + 0))) (m ^ 0) ≤
            Ideal.span {v (Ideal.Quotient.mk (Ideal.span {f₂}) (M₂ * 1))}) ∧
        ¬ ∃ _ : (MvPolynomial (Fin 1) A ⧸ Ideal.span {f₂}) →ₐ[A] A, True) := by
  intro A m f₁ f₂ fn₁ fn₂ M₁ M₂
  obtain ⟨hN1, hv1, -, hEx, hHen, hCM, hdim⟩ := unrepaired_theorem_gr_false_e1_c0
  obtain ⟨hN0, hv0, -, -, -, -, -⟩ := unrepaired_theorem_gr_false_e0_c0
  exact ⟨hEx, hHen, hCM, hdim,
    ⟨hN1, hv1, no_algHom_quotient_of_no_root f₁
      fun z hz ↦ no_root_e1_c0 z (by simpa [f₁] using hz)⟩,
    ⟨hN0, hv0, no_algHom_quotient_of_no_root f₂ fun z hz ↦ no_root_e0 z (by simpa [f₂] using hz)⟩⟩

/-- Counterexample to the unrepaired Theorem `gr1` (`main.tex:587-593`) for `e = 1` on `A = ℚ⟦X⟧`:
`f = (Y - X)² + X³`, `y' = ![0]`, and `y'' = ![X]` satisfy all hypotheses and statement `(1)`
(`I(y'') ⊆ m³` and `y'' ≡ y' mod m`), yet no `y : Fin 1 → A` satisfies `I(y) = 0`. -/
theorem unrepaired_theorem_gr1_false_e1 :
    let A := PowerSeries ℚ; let m := IsLocalRing.maximalIdeal A
    let f₀ : MvPolynomial (Fin 1) A :=
      (MvPolynomial.X 0 - MvPolynomial.C PowerSeries.X) ^ 2 + MvPolynomial.C (PowerSeries.X ^ 3)
    let f : Fin 1 → Ideal.span {f₀} := fun _ ↦ ⟨f₀, Ideal.subset_span rfl⟩
    let M := Matrix.det (Matrix.of fun i j : Fin 1 ↦ MvPolynomial.pderiv j (f i).1)
    let y' : Fin 1 → A := ![0]; let y'' : Fin 1 → A := ![PowerSeries.X]
    (1 : MvPolynomial (Fin 1) A) ∈
        (Ideal.span (Set.range fun i ↦ (f i).1)).colon (Ideal.span {f₀}) ∧
      (∀ p ∈ Ideal.span {f₀}, MvPolynomial.eval y' p ∈ m ^ 1) ∧
      m ^ 1 ≤ Ideal.span {MvPolynomial.eval y' (1 * M)} ∧
      (∀ p ∈ Ideal.span {f₀}, MvPolynomial.eval y'' p ∈ m ^ (3 * 1)) ∧
      (∀ j : Fin 1, y'' j - y' j ∈ m ^ 1) ∧
      ¬ (∃ y : Fin 1 → A, ∀ p ∈ Ideal.span {f₀}, MvPolynomial.eval y p = 0) ∧
      TauCeti.Excellence.IsExcellentRing A ∧ HenselianLocalRing A ∧
        TauCeti.Ring.IsCohenMacaulay A ∧ ringKrullDim A = 1 := by
  intro A m f₀ f M y' y''
  have hX_mem : PowerSeries.X ∈ m := X_mem_maximalIdeal_powerSeries_rat
  refine ⟨one_mem_colon_singleton f₀, ?_, ?_, ?_, ?_, ?_,
    isExcellentRing_powerSeries_rat, henselianLocalRing_powerSeries_rat,
    isCohenMacaulay_powerSeries_rat, ringKrullDim_powerSeries_rat⟩
  · intro p hp; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp; rw [map_mul, pow_one]
    refine Ideal.mul_mem_right _ _ ?_
    rw [show MvPolynomial.eval y' f₀ = PowerSeries.X ^ 2 + PowerSeries.X ^ 3 by simp [f₀, y']]
    exact Ideal.add_mem _ (Ideal.pow_le_self (by decide) (Ideal.pow_mem_pow hX_mem 2))
      (Ideal.pow_le_self (by decide) (Ideal.pow_mem_pow hX_mem 3))
  · have hM_eq : M = 2 * (MvPolynomial.X 0 - MvPolynomial.C PowerSeries.X) := by
      change Matrix.det (Matrix.of fun i j : Fin 1 ↦ MvPolynomial.pderiv j f₀) = _
      rw [Matrix.det_fin_one]; simp [f₀]
    rw [show MvPolynomial.eval y' (1 * M) = -2 * PowerSeries.X by rw [hM_eq]; simp [y'], pow_one]
    change IsLocalRing.maximalIdeal (PowerSeries ℚ) ≤ _
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_le_iff_mem]
    have hneg2 : IsUnit (-2 : A) := by
      rw [show (-2 : A) = PowerSeries.C (-2 : ℚ) from by rw [map_neg, map_ofNat]]
      exact (Ne.isUnit (by norm_num : (-2 : ℚ) ≠ 0)).map PowerSeries.C
    refine Ideal.mem_span_singleton.mpr ⟨↑hneg2.unit⁻¹, ?_⟩
    calc PowerSeries.X = ((-2 : A) * ↑hneg2.unit⁻¹) * PowerSeries.X := by
          rw [hneg2.mul_val_inv, one_mul]
      _ = -2 * PowerSeries.X * ↑hneg2.unit⁻¹ := by ring
  · intro p hp; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp; rw [map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    rw [show MvPolynomial.eval y'' f₀ = PowerSeries.X ^ 3 by simp [f₀, y''],
      show 3 * 1 = 3 from rfl]
    exact Ideal.pow_mem_pow hX_mem 3
  · intro j; fin_cases j; rw [pow_one]; simpa [y'', y'] using hX_mem
  · rintro ⟨y, hy⟩
    exact no_root_gr1_e1 (y 0) (by simpa [f₀] using hy f₀ (Ideal.subset_span rfl))

/-- Counterexample to the unrepaired Theorem `gr1` (`main.tex:587-593`) for `e = 0` on `A = ℚ⟦X⟧`:
`f = Y² + 1`, `y' = ![1]`, and `y'' = ![0]` satisfy all hypotheses and statement `(1)`, yet no
`y : Fin 1 → A` satisfies `I(y) = 0`. -/
theorem unrepaired_theorem_gr1_false_e0 :
    let A := PowerSeries ℚ; let m := IsLocalRing.maximalIdeal A
    let f₀ : MvPolynomial (Fin 1) A := MvPolynomial.X 0 ^ 2 + 1
    let f : Fin 1 → Ideal.span {f₀} := fun _ ↦ ⟨f₀, Ideal.subset_span rfl⟩
    let M := Matrix.det (Matrix.of fun i j : Fin 1 ↦ MvPolynomial.pderiv j (f i).1)
    let y' : Fin 1 → A := ![1]; let y'' : Fin 1 → A := ![0]
    (1 : MvPolynomial (Fin 1) A) ∈
        (Ideal.span (Set.range fun i ↦ (f i).1)).colon (Ideal.span {f₀}) ∧
      (∀ p ∈ Ideal.span {f₀}, MvPolynomial.eval y' p ∈ m ^ 0) ∧
      m ^ 0 ≤ Ideal.span {MvPolynomial.eval y' (1 * M)} ∧
      (∀ p ∈ Ideal.span {f₀}, MvPolynomial.eval y'' p ∈ m ^ (3 * 0)) ∧
      (∀ j : Fin 1, y'' j - y' j ∈ m ^ 0) ∧
      ¬ (∃ y : Fin 1 → A, ∀ p ∈ Ideal.span {f₀}, MvPolynomial.eval y p = 0) ∧
      TauCeti.Excellence.IsExcellentRing A ∧ HenselianLocalRing A ∧
        TauCeti.Ring.IsCohenMacaulay A ∧ ringKrullDim A = 1 := by
  intro A m f₀ f M y' y''
  refine ⟨one_mem_colon_singleton f₀, fun _ _ ↦ by simp, ?_, fun _ _ ↦ by simp,
    fun _ ↦ by simp, ?_, isExcellentRing_powerSeries_rat, henselianLocalRing_powerSeries_rat,
    isCohenMacaulay_powerSeries_rat, ringKrullDim_powerSeries_rat⟩
  · have hM_eq : M = 2 * MvPolynomial.X 0 := by
      change Matrix.det (Matrix.of fun i j : Fin 1 ↦ MvPolynomial.pderiv j f₀) = _
      rw [Matrix.det_fin_one]; simp [f₀]
    rw [show MvPolynomial.eval y' (1 * M) = 2 by rw [hM_eq]; simp [y'],
      pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    have h2_unit : IsUnit (2 : A) := by
      rw [show (2 : A) = PowerSeries.C (2 : ℚ) from by rw [map_ofNat]]
      exact (Ne.isUnit (by norm_num : (2 : ℚ) ≠ 0)).map PowerSeries.C
    exact Ideal.mem_span_singleton.mpr ⟨↑h2_unit.unit⁻¹, h2_unit.mul_val_inv.symm⟩
  · rintro ⟨y, hy⟩
    exact no_root_e0 (y 0) (by simpa [f₀] using hy f₀ (Ideal.subset_span rfl))

/-- Disproof of the general unrepaired Theorem `gr` (`main.tex:558-563`) in `arXiv:1508.05511`
(`v1`). -/
theorem unrepaired_theorem_gr_not_valid :
    ¬ ∀ (A : Type) [CommRing A] [IsLocalRing A] [TauCeti.Ring.IsCohenMacaulay A],
        ringKrullDim A = 1 → ∀ (n r c e : ℕ) (I : Ideal (MvPolynomial (Fin n) A))
        (f : Fin r → I) (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) A),
        N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I →
        ∀ (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A]
          (A ⧸ IsLocalRing.maximalIdeal A ^ (2 * e + c))),
        let M := Matrix.det (Matrix.of fun i j : Fin r ↦ MvPolynomial.pderiv (σ j) (f i).1)
        Ideal.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ (2 * e + c)))
            (IsLocalRing.maximalIdeal A ^ e) ≤
          Ideal.span {v (Ideal.Quotient.mk I (M * N))} →
        ∃ v' : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A]
          AdicCompletion (IsLocalRing.maximalIdeal A) A,
          ∀ j : Fin n,
            AdicCompletion.evalₐ (IsLocalRing.maximalIdeal A) c
                (v' (Ideal.Quotient.mk I (MvPolynomial.X j))) =
              Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_add_left c (2 * e)))
                (v (Ideal.Quotient.mk I (MvPolynomial.X j))) := by
  intro hall
  obtain ⟨hN, ⟨v, hv⟩, hno, -, -, hCM, hdim⟩ := unrepaired_theorem_gr_false_e1_c0
  let f₀ : MvPolynomial (Fin 1) (PowerSeries ℚ) :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.C PowerSeries.X * MvPolynomial.X 0 +
      MvPolynomial.C (PowerSeries.X ^ 2)
  obtain ⟨v', -⟩ := @hall (PowerSeries ℚ) _ _ hCM hdim 1 1 0 1 (Ideal.span {f₀})
    (fun _ ↦ ⟨f₀, Ideal.subset_span rfl⟩) (Function.Embedding.refl (Fin 1)) 1 hN v hv
  exact hno ⟨v', trivial⟩

/-- Disproof of the general unrepaired Corollary (`main.tex:581-582`) in `arXiv:1508.05511`
(`v1`). -/
theorem unrepaired_corollary_not_valid :
    ¬ ∀ (A : Type) [CommRing A] [IsLocalRing A] [TauCeti.Ring.IsCohenMacaulay A]
        [TauCeti.Excellence.IsExcellentRing A] [HenselianLocalRing A],
        ringKrullDim A = 1 → ∀ (n r c e : ℕ) (I : Ideal (MvPolynomial (Fin n) A))
        (f : Fin r → I) (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) A),
        N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I →
        ∀ (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A]
          (A ⧸ IsLocalRing.maximalIdeal A ^ (2 * e + c))),
        let M := Matrix.det (Matrix.of fun i j : Fin r ↦ MvPolynomial.pderiv (σ j) (f i).1)
        Ideal.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ (2 * e + c)))
            (IsLocalRing.maximalIdeal A ^ e) ≤
          Ideal.span {v (Ideal.Quotient.mk I (M * N))} →
        ∃ v'' : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A,
          ∀ j : Fin n,
            Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ c)
                (v'' (Ideal.Quotient.mk I (MvPolynomial.X j))) =
              Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_add_left c (2 * e)))
                (v (Ideal.Quotient.mk I (MvPolynomial.X j))) := by
  intro hall
  obtain ⟨hEx, hHen, hCM, hdim, ⟨hN, ⟨v, hv⟩, hno⟩, -⟩ := unrepaired_corollary_false_c0
  let f₀ : MvPolynomial (Fin 1) (PowerSeries ℚ) :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.C PowerSeries.X * MvPolynomial.X 0 +
      MvPolynomial.C (PowerSeries.X ^ 2)
  obtain ⟨v'', -⟩ := @hall (PowerSeries ℚ) _ _ hCM hEx hHen hdim 1 1 0 1 (Ideal.span {f₀})
    (fun _ ↦ ⟨f₀, Ideal.subset_span rfl⟩) (Function.Embedding.refl (Fin 1)) 1 hN v hv
  exact hno ⟨v'', trivial⟩

/-- Disproof of the general unrepaired Theorem `gr1` (`main.tex:587-593`) in `arXiv:1508.05511`
(`v1`). -/
theorem unrepaired_theorem_gr1_not_valid :
    ¬ ∀ (A : Type) [CommRing A] [IsLocalRing A] [TauCeti.Ring.IsCohenMacaulay A]
        [TauCeti.Excellence.IsExcellentRing A] [HenselianLocalRing A],
        ringKrullDim A = 1 → ∀ (n r e : ℕ) (I : Ideal (MvPolynomial (Fin n) A))
        (f : Fin r → I) (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) A),
        N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I →
        ∀ (y' : Fin n → A),
        (∀ p ∈ I, MvPolynomial.eval y' p ∈ IsLocalRing.maximalIdeal A ^ e) →
        let M := Matrix.det (Matrix.of fun i j : Fin r ↦ MvPolynomial.pderiv (σ j) (f i).1)
        IsLocalRing.maximalIdeal A ^ e ≤
          Ideal.span {MvPolynomial.eval y' (N * M)} →
        ((∃ y'' : Fin n → A,
            (∀ p ∈ I, MvPolynomial.eval y'' p ∈ IsLocalRing.maximalIdeal A ^ (3 * e)) ∧
            (∀ j : Fin n, y'' j - y' j ∈ IsLocalRing.maximalIdeal A ^ e)) ↔
          (∃ y : Fin n → A,
            (∀ p ∈ I, MvPolynomial.eval y p = 0) ∧
            (∀ j : Fin n, y j - y' j ∈ IsLocalRing.maximalIdeal A ^ e))) := by
  intro hall
  obtain ⟨hN, hy', hNM, hy''_I, hy''_mod, hno, hEx, hHen, hCM, hdim⟩ :=
    unrepaired_theorem_gr1_false_e1
  let f₀ : MvPolynomial (Fin 1) (PowerSeries ℚ) :=
    (MvPolynomial.X 0 - MvPolynomial.C PowerSeries.X) ^ 2 + MvPolynomial.C (PowerSeries.X ^ 3)
  have hequiv := @hall (PowerSeries ℚ) _ _ hCM hEx hHen hdim 1 1 1 (Ideal.span {f₀})
    (fun _ ↦ ⟨f₀, Ideal.subset_span rfl⟩) (Function.Embedding.refl (Fin 1)) 1 hN ![0] hy' hNM
  obtain ⟨y, hy, -⟩ := hequiv.mp ⟨![PowerSeries.X], hy''_I, hy''_mod⟩
  exact hno ⟨y, hy⟩

end Section4Counterexamples

end Papers.arxiv_1508_05511
