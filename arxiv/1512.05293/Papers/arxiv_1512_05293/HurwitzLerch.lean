module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Hassan Jolany, Cristina
   B. Corcino, Takao Komatsu, "On Generalized Multi Poly-Euler and Multi Poly-Bernoulli
   Polynomials", arXiv:1512.05293v1, https://arxiv.org/abs/1512.05293v1. Original paper copyright
   (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_05293.MultiPolyEuler
public import PaperLib.Combinatorics.Enumerative.RStirling

/-!
# Section 5: Hurwitz–Lerch Type Multi Poly-Bernoulli Polynomials

This module formalizes Section 5 of `arXiv:1512.05293`:
* the formal Hurwitz–Lerch multiple polylogarithm power series `hurwitzLerchTupleSeries`
  ($\Phi_{(k_1,\dots,k_r)}(X, a)$) and its specialization at $a = r$ recovering
  $X^r \Phi_{(k_1,\dots,k_r)}(X, r) = \mathrm{Li}_{(k_1,\dots,k_r)}(X)$ (`\eqref{HLerch1}`);
* the exponential generating series `hurwitzLerchPolyBernoulliSeries`, polynomial evaluations
  `hurwitzLerchPolyBernoulliVal` ($B_{n,a}^{(k_1,\dots,k_r)}(x)$), and numbers
  `hurwitzLerchPolyBernoulliNum` ($B_{n,a}^{(k_1,\dots,k_r)}$) (`\eqref{HpolyB}`,
  `\eqref{HpolyB1}`);
* the $(r, \beta)$-Stirling exponential generating series `rBetaStirlingSeries` and numbers
  `rBetaStirling` ($\left\{\begin{smallmatrix} n \\ m \end{smallmatrix}\right\}_{\beta, \rho}$),
  their exponential generating identity (`\eqref{rbStirling}`), their specialization
  $\left\{\begin{smallmatrix} n \\ m \end{smallmatrix}\right\}_{-1, 0} = (-1)^{n+m}
  \left\{\begin{smallmatrix} n \\ m \end{smallmatrix}\right\}$, and their bridge at
  $(\beta, \rho) = (1, r)$ to `Nat.rStirlingSecond`;
* explicit Stirling and simplex-sum expansions for Hurwitz–Lerch type multi poly-Bernoulli
  polynomials and numbers (Theorem 5.1 `\label{res1}`, Corollary 5.2 `\label{cor1}`, and the
  single-index specialization $r = 1$).
-/

@[expose] public section

namespace Papers.arxiv_1512_05293

open Finset PowerSeries
open scoped Polynomial

/-! ### 1. Hurwitz–Lerch Multiple Polylogarithm Power Series -/

section HurwitzLerchSeries

private lemma strictMono_fin_add_le {r : ℕ} {x : Fin r → ℕ} (hx : StrictMono x) :
    ∀ (d : ℕ) (a b : Fin r), (b : ℕ) = (a : ℕ) + d → x a + d ≤ x b
  | 0, a, b, hab => by
    have heq : a = b := Fin.ext (by omega)
    subst heq; simp
  | d + 1, a, b, hab => by
    let a' : Fin r := ⟨(a : ℕ) + 1, by omega⟩
    have hstep : x a + 1 ≤ x a' := hx (show a < a' from Nat.lt_succ_self _)
    have hrest := strictMono_fin_add_le hx d a' b (by simp [a']; omega)
    omega

private lemma strictMono_fin_id_le {r : ℕ} {x : Fin r → ℕ} (hx : StrictMono x) (i : Fin r) :
    (i : ℕ) ≤ x i := by
  have h := strictMono_fin_add_le hx (i : ℕ) ⟨0, Fin.pos i⟩ i (by simp)
  omega

/-- Increasing enumeration of `insert top s` as a function `Fin r → ℕ`. -/
def insertTopSeq (s : Finset ℕ) (top r : ℕ) (hcard : (insert top s).card = r)
    (idx : Fin r) : ℕ :=
  (((insert top s).orderIsoOfFin hcard).1 idx : ℕ)

/-- Definitional formula for `insertTopSeq`. -/
theorem insertTopSeq_def (s : Finset ℕ) (top r : ℕ) (hcard : (insert top s).card = r)
    (idx : Fin r) :
    insertTopSeq s top r hcard idx = (((insert top s).orderIsoOfFin hcard).1 idx : ℕ) := rfl

private lemma insertTopSeq_strictMono {s : Finset ℕ} {top r : ℕ}
    (hcard : (insert top s).card = r) : StrictMono (insertTopSeq s top r hcard) :=
  fun _ _ h ↦ ((insert top s).orderIsoOfFin hcard).strictMono h

private lemma insertTopSeq_id_le {s : Finset ℕ} {top r : ℕ}
    (hcard : (insert top s).card = r) (i : Fin r) : (i : ℕ) ≤ insertTopSeq s top r hcard i :=
  strictMono_fin_id_le (insertTopSeq_strictMono hcard) i

private lemma insertTopSeq_mem {s : Finset ℕ} {top r : ℕ}
    (hcard : (insert top s).card = r) (i : Fin r) :
    insertTopSeq s top r hcard i ∈ insert top s :=
  ((insert top s).orderIsoOfFin hcard).1 i |>.2

private lemma exists_insertTopSeq_eq {s : Finset ℕ} {top r : ℕ}
    (hcard : (insert top s).card = r) {y : ℕ} (hy : y ∈ insert top s) :
    ∃ idx : Fin r, insertTopSeq s top r hcard idx = y :=
  ⟨((insert top s).orderIsoOfFin hcard).symm ⟨y, hy⟩,
    congrArg Subtype.val (((insert top s).orderIsoOfFin hcard).apply_symm_apply ⟨y, hy⟩)⟩

private lemma insertTopSeq_last {s : Finset ℕ} {top r : ℕ}
    (htop : ∀ x ∈ s, x < top) (hcard : (insert top s).card = r + 1) :
    insertTopSeq s top (r + 1) hcard (Fin.last r) = top := by
  rcases Finset.mem_insert.mp (insertTopSeq_mem hcard (Fin.last r)) with h | h
  · exact h
  · exfalso
    obtain ⟨idx, hidx⟩ := exists_insertTopSeq_eq hcard (Finset.mem_insert_self top s)
    have hle := (insertTopSeq_strictMono hcard).monotone (Fin.le_last idx)
    rw [hidx] at hle
    exact not_le_of_gt (htop _ h) hle

private lemma insertTopSeq_castSucc {s : Finset ℕ} {top r : ℕ}
    (htop : ∀ x ∈ s, x < top) (hs : s.card = r)
    (hcard : (insert top s).card = r + 1) (j : Fin r) :
    insertTopSeq s top (r + 1) hcard j.castSucc = ((s.orderIsoOfFin hs).1 j : ℕ) := by
  have hrange : ∀ idx : Fin r, insertTopSeq s top (r + 1) hcard idx.castSucc ∈ s := by
    intro idx
    rcases Finset.mem_insert.mp (insertTopSeq_mem hcard idx.castSucc) with h | h
    · exfalso
      have hlt := insertTopSeq_strictMono hcard (Fin.castSucc_lt_last idx)
      rw [h, insertTopSeq_last htop hcard] at hlt
      exact lt_irrefl top hlt
    · exact h
  let f : Fin r ↪o s :=
    { toFun := fun idx ↦ ⟨_, hrange idx⟩
      inj' := fun _ _ h ↦ Fin.castSucc_inj.mp
        ((insertTopSeq_strictMono hcard).injective (congrArg (Subtype.val : s → ℕ) h))
      map_rel_iff' := (insertTopSeq_strictMono hcard).le_iff_le }
  let fIso : Fin r ≃o s :=
    { toEquiv := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hs]⟩)
      map_rel_iff' := f.map_rel_iff' }
  exact congrArg (fun e : Fin r ≃o s ↦ (e.1 j : ℕ))
    (Subsingleton.elim fIso (s.orderIsoOfFin hs))

private lemma orderIsoOfFin_image_add_one {s : Finset ℕ} {r : ℕ} (hs : s.card = r)
    (hu : (s.image (· + 1)).card = r) (j : Fin r) :
    (((s.image (· + 1)).orderIsoOfFin hu).1 j : ℕ) = ((s.orderIsoOfFin hs).1 j : ℕ) + 1 := by
  let f : Fin r ↪o s.image (· + 1) :=
    { toFun := fun idx ↦ ⟨((s.orderIsoOfFin hs).1 idx : ℕ) + 1,
        Finset.mem_image.mpr ⟨_, ((s.orderIsoOfFin hs).1 idx).2, rfl⟩⟩
      inj' := fun _ _ h ↦ (s.orderIsoOfFin hs).injective
        (Subtype.ext (Nat.succ.inj (congrArg Subtype.val h)))
      map_rel_iff' := fun {i₁ i₂} ↦ by
        change ((s.orderIsoOfFin hs).1 i₁ : ℕ) + 1 ≤ ((s.orderIsoOfFin hs).1 i₂ : ℕ) + 1 ↔ i₁ ≤ i₂
        rw [Nat.add_le_add_iff_right]
        exact (s.orderIsoOfFin hs).le_iff_le }
  let fIso : Fin r ≃o s.image (· + 1) :=
    { toEquiv := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hu]⟩)
      map_rel_iff' := f.map_rel_iff' }
  exact congrArg (fun e : Fin r ≃o s.image (· + 1) ↦ (e.1 j : ℕ))
    (Subsingleton.elim ((s.image (· + 1)).orderIsoOfFin hu) fIso)

variable (K : Type*) [Field K]

/-- Coefficient $[X^m]\,\Phi_{(k_1,\dots,k_r)}(X, a) \in K$ of the formal Hurwitz–Lerch multiple
polylogarithm power series for $k = [k_1,\dots,k_r] \in \mathbb{Z}^r$ and parameter $a \in K$:
$\sum_{0 \le m_1 \le \dots \le m_r = m} \prod_{j=1}^r (m_j + a - r + j)^{-k_j}$. -/
def hurwitzLerchTupleCoeff (k : List ℤ) (a : K) (m : ℕ) : K :=
  if hk : k = [] then
    if m = 0 then 1 else 0
  else
    ∑ s ∈ ((Finset.range (m + k.length - 1)).powersetCard (k.length - 1)).attach,
      ∏ idx : Fin k.length,
        ((insertTopSeq s.1 (m + k.length - 1) k.length (by
            have hnot : m + k.length - 1 ∉ s.1 := fun hm ↦
              Nat.lt_irrefl _ (Finset.mem_range.mp ((Finset.mem_powersetCard.mp s.2).1 hm))
            have hlen : 0 < k.length := List.length_pos_of_ne_nil hk
            rw [Finset.card_insert_of_notMem hnot, (Finset.mem_powersetCard.mp s.2).2]
            omega) idx : K) + 1 + a - (k.length : K)) ^ (-k[idx])

/-- Definitional formula for `hurwitzLerchTupleCoeff`. -/
theorem hurwitzLerchTupleCoeff_def (k : List ℤ) (a : K) (m : ℕ) :
    hurwitzLerchTupleCoeff K k a m =
      if hk : k = [] then
        if m = 0 then 1 else 0
      else
        ∑ s ∈ ((Finset.range (m + k.length - 1)).powersetCard (k.length - 1)).attach,
          ∏ idx : Fin k.length,
            ((insertTopSeq s.1 (m + k.length - 1) k.length (by
                have hnot : m + k.length - 1 ∉ s.1 := fun hm ↦
                  Nat.lt_irrefl _ (Finset.mem_range.mp ((Finset.mem_powersetCard.mp s.2).1 hm))
                have hlen : 0 < k.length := List.length_pos_of_ne_nil hk
                rw [Finset.card_insert_of_notMem hnot, (Finset.mem_powersetCard.mp s.2).2]
                omega) idx : K) + 1 + a - (k.length : K)) ^ (-k[idx]) := rfl

/-- Empty-tuple Hurwitz–Lerch coefficient is $\delta_{m,0}$. -/
@[simp]
theorem hurwitzLerchTupleCoeff_nil (a : K) (m : ℕ) :
    hurwitzLerchTupleCoeff K [] a m = if m = 0 then 1 else 0 := rfl

/-- Non-attach coefficient formula for `hurwitzLerchTupleCoeff` on a nonempty index tuple $k$. -/
theorem hurwitzLerchTupleCoeff_of_ne_nil {k : List ℤ} (hk : k ≠ []) (a : K) (m : ℕ) :
    hurwitzLerchTupleCoeff K k a m =
      ∑ s ∈ (Finset.range (m + k.length - 1)).powersetCard (k.length - 1),
        if h : (insert (m + k.length - 1) s).card = k.length then
          ∏ idx : Fin k.length,
            ((insertTopSeq s (m + k.length - 1) k.length h idx : K) + 1 + a -
              (k.length : K)) ^ (-k[idx])
        else 0 := by
  rw [hurwitzLerchTupleCoeff_def, dite_eq_right (fun h ↦ hk h)]
  refine Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ s.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
    (fun s _ ↦ ?_)
  have hnot : m + k.length - 1 ∉ s.1 := fun hm ↦
    Nat.lt_irrefl _ (Finset.mem_range.mp ((Finset.mem_powersetCard.mp s.2).1 hm))
  have hlen : 0 < k.length := List.length_pos_of_ne_nil hk
  have hcard : (insert (m + k.length - 1) s.1).card = k.length := by
    rw [Finset.card_insert_of_notMem hnot, (Finset.mem_powersetCard.mp s.2).2]
    omega
  simp only [hcard, ↓reduceDIte]

/-- Single-index Hurwitz–Lerch coefficient: $[X^m]\,\Phi_{(k_1)}(X, a) = (m + a)^{-k_1}$. -/
@[simp]
theorem hurwitzLerchTupleCoeff_singleton (k₁ : ℤ) (a : K) (m : ℕ) :
    hurwitzLerchTupleCoeff K [k₁] a m = ((m : K) + a) ^ (-k₁) := by
  rw [hurwitzLerchTupleCoeff_of_ne_nil K (List.cons_ne_nil k₁ [])]
  simp only [List.length_singleton, Nat.add_sub_cancel, Nat.sub_self, Finset.powersetCard_zero,
    Finset.sum_singleton, Finset.card_insert_of_notMem (Finset.notMem_empty m),
    Finset.card_empty, Nat.zero_add, ↓reduceDIte, Fin.prod_univ_one, Fin.getElem_fin,
    Nat.cast_one]
  congr 1
  have h0 : ∀ h, insertTopSeq ∅ m 1 h 0 = m := fun h ↦
    Finset.mem_singleton.mp (insertTopSeq_mem h 0)
  rw [h0]
  ring

/-- At $a = k.\mathrm{length}$, `hurwitzLerchTupleCoeff K k (k.length : K) m` agrees with
`multiPolylogTupleCoeff k (m + k.length)`. -/
theorem hurwitzLerchTupleCoeff_length_eq_multiPolylogTupleCoeff [CharZero K]
    (k : List ℤ) (m : ℕ) :
    hurwitzLerchTupleCoeff K k (k.length : K) m =
      algebraMap ℚ K (multiPolylogTupleCoeff k (m + k.length)) := by
  by_cases hk : k = []
  · subst hk; simp
  · rw [hurwitzLerchTupleCoeff_of_ne_nil K hk]
    have hlen : 0 < k.length := List.length_pos_of_ne_nil hk
    have hdrop : k.dropLast.length = k.length - 1 := List.length_dropLast
    have hsum_eq : m + k.length = (m + k.length - 1) + 1 := by omega
    conv_rhs => rw [hsum_eq, multiPolylogTupleCoeff_of_ne_nil hk (k.length - 1) hdrop, map_sum]
    refine Finset.sum_bij (fun s _ ↦ s.image (· + 1)) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs ⊢
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hy
        have hx := Finset.mem_range.mp (hs.1 hxs)
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.succ.inj h), hs.2]
    · intro s₁ _ s₂ _ heq
      ext x
      simp only [Finset.ext_iff, Finset.mem_image] at heq
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := (heq (x + 1)).mp ⟨x, hx, rfl⟩
        exact Nat.succ.inj hyx ▸ hy
      · intro hx
        obtain ⟨y, hy, hyx⟩ := (heq (x + 1)).mpr ⟨x, hx, rfl⟩
        exact Nat.succ.inj hyx ▸ hy
    · intro u hu
      rw [Finset.mem_powersetCard] at hu
      refine ⟨u.image (· - 1), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨y, hyu, rfl⟩ := Finset.mem_image.mp hx
        have hy := Finset.mem_Ico.mp (hu.1 hyu)
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_image_of_injOn, hu.2]
        intro y₁ hy₁ y₂ hy₂ h
        have h1 := (Finset.mem_Ico.mp (hu.1 hy₁)).1
        have h2 := (Finset.mem_Ico.mp (hu.1 hy₂)).1
        dsimp only at h
        omega
      · ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨z, hzu, rfl⟩, rfl⟩
          have hz := (Finset.mem_Ico.mp (hu.1 hzu)).1
          rwa [Nat.sub_add_cancel hz]
        · intro hyu
          have hy := (Finset.mem_Ico.mp (hu.1 hyu)).1
          exact ⟨y - 1, ⟨y, hyu, rfl⟩, Nat.sub_add_cancel hy⟩
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      have hnot : m + k.length - 1 ∉ s := fun hm ↦ Nat.lt_irrefl _ (Finset.mem_range.mp (hs.1 hm))
      have hcard_ins : (insert (m + k.length - 1) s).card = k.length := by
        rw [Finset.card_insert_of_notMem hnot, hs.2]; omega
      have hcard_img : (s.image (· + 1)).card = k.length - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.succ.inj h), hs.2]
      have hcard_ins' : (insert (m + k.length - 1) s).card = (k.length - 1) + 1 := by omega
      have htop : ∀ x ∈ s, x < m + k.length - 1 := fun x hx ↦ Finset.mem_range.mp (hs.1 hx)
      simp only [hcard_ins, hcard_img, ↓reduceDIte]
      have hlen_eq : k.length = (k.length - 1) + 1 := by omega
      have hprod_split :
          (∏ idx : Fin k.length,
            ((insertTopSeq s (m + k.length - 1) k.length hcard_ins idx : K) + 1 +
              (k.length : K) - (k.length : K)) ^ (-k[idx])) =
          (∏ j : Fin (k.length - 1),
            ((insertTopSeq s (m + k.length - 1) ((k.length - 1) + 1) hcard_ins' j.castSucc : K) +
              1) ^ (-k[(j : ℕ)])) *
            ((insertTopSeq s (m + k.length - 1) ((k.length - 1) + 1) hcard_ins'
              (Fin.last (k.length - 1)) : K) + 1) ^
              (-k[(Fin.last (k.length - 1)).cast hlen_eq.symm]) := by
        have hreindex := Fintype.prod_equiv (finCongr hlen_eq)
          (fun idx : Fin k.length ↦
            ((insertTopSeq s (m + k.length - 1) k.length hcard_ins idx : K) + 1 +
              (k.length : K) - (k.length : K)) ^ (-k[idx]))
          (fun idx : Fin ((k.length - 1) + 1) ↦
            ((insertTopSeq s (m + k.length - 1) ((k.length - 1) + 1) hcard_ins' idx : K) + 1) ^
              (-k[idx.cast hlen_eq.symm]))
          (fun idx ↦ by
            have hsub : insertTopSeq s (m + k.length - 1) k.length hcard_ins idx =
                insertTopSeq s (m + k.length - 1) ((k.length - 1) + 1) hcard_ins'
                  (finCongr hlen_eq idx) := rfl
            rw [hsub, add_sub_cancel_right]
            rfl)
        rw [hreindex, Fin.prod_univ_castSucc]
        rfl
      rw [hprod_split, insertTopSeq_last htop hcard_ins', map_mul, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [insertTopSeq_castSucc htop hs.2 hcard_ins' j,
          orderIsoOfFin_image_add_one hs.2 hcard_img j, zpow_neg, map_inv₀, map_zpow₀,
          map_natCast, List.getElem_dropLast]
        simp only [Nat.cast_add_one]
      · have hget : k[(Fin.last (k.length - 1)).cast hlen_eq.symm] = k.getLast hk := by
          simp [List.getLast_eq_getElem]
        rw [hget, zpow_neg, map_inv₀, map_zpow₀, map_natCast, Nat.cast_add_one]

/-- Formal Hurwitz–Lerch multiple polylogarithm power series
$\Phi_{(k_1,\dots,k_r)}(X, a) = \sum_{m=0}^{\infty}
\bigl([X^m]\,\Phi_k(X, a)\bigr) X^m \in K\llbracket X \rrbracket$. -/
def hurwitzLerchTupleSeries (k : List ℤ) (a : K) : K⟦X⟧ :=
  PowerSeries.mk (hurwitzLerchTupleCoeff K k a)

/-- Definitional formula for `hurwitzLerchTupleSeries`. -/
theorem hurwitzLerchTupleSeries_def (k : List ℤ) (a : K) :
    hurwitzLerchTupleSeries K k a = PowerSeries.mk (hurwitzLerchTupleCoeff K k a) := rfl

/-- Coefficient of $X^m$ in `hurwitzLerchTupleSeries K k a`. -/
@[simp]
theorem coeff_hurwitzLerchTupleSeries (k : List ℤ) (a : K) (m : ℕ) :
    coeff m (hurwitzLerchTupleSeries K k a) = hurwitzLerchTupleCoeff K k a m :=
  coeff_mk _ _

/-- Empty-index Hurwitz–Lerch multiple polylogarithm series: $\Phi_{[]}(X, a) = 1$. -/
@[simp]
theorem hurwitzLerchTupleSeries_nil (a : K) :
    hurwitzLerchTupleSeries K [] a = 1 := by
  ext m
  cases m <;> simp

/-- Specialization identity at $a = r = k.\mathrm{length}$:
$X^r \Phi_{(k_1,\dots,k_r)}(X, r) = \mathrm{Li}_{(k_1,\dots,k_r)}(X)$. -/
theorem X_pow_mul_hurwitzLerchTupleSeries_length [CharZero K] (k : List ℤ) :
    X ^ k.length * hurwitzLerchTupleSeries K k (k.length : K) =
      multiPolylogTupleSeries K k := by
  ext m
  by_cases hm : m < k.length
  · rw [coeff_X_pow_mul', ite_eq_right (not_le_of_gt hm), coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_eq_zero_of_lt hm, map_zero]
  · have hle : k.length ≤ m := Nat.le_of_not_lt hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [coeff_X_pow_mul', ite_eq_left le_self_add, Nat.add_sub_cancel_left,
      coeff_hurwitzLerchTupleSeries, coeff_multiPolylogTupleSeries,
      hurwitzLerchTupleCoeff_length_eq_multiPolylogTupleCoeff, Nat.add_comm]

end HurwitzLerchSeries

/-! ### 2. $(r, \beta)$-Stirling Numbers of the Second Kind -/

section RBetaStirling

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series of the $(r, \beta)$-Stirling numbers of the second kind
$\sum_{n=0}^{\infty} \left\{\begin{smallmatrix} n \\ m \end{smallmatrix}\right\}_{\beta, \rho}
\frac{X^n}{n!} = e^{\rho X} \sum_{l=m}^{\infty} \beta^{l - m}
\left\{\begin{smallmatrix} l \\ m \end{smallmatrix}\right\} \frac{X^l}{l!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def rBetaStirlingSeries (β ρ : R) (m : ℕ) : R⟦X⟧ :=
  rescale ρ (exp R) *
    PowerSeries.mk fun l ↦ β ^ (l - m) * algebraMap ℚ R (coeff l (stirlingSecondPow ℚ m))

/-- Definitional formula for `rBetaStirlingSeries`. -/
theorem rBetaStirlingSeries_def (β ρ : R) (m : ℕ) :
    rBetaStirlingSeries R β ρ m =
      rescale ρ (exp R) *
        PowerSeries.mk fun l ↦ β ^ (l - m) * algebraMap ℚ R (coeff l (stirlingSecondPow ℚ m)) :=
  rfl

/-- The $(r, \beta)$-Stirling number of the second kind
$\left\{\begin{smallmatrix} n \\ m \end{smallmatrix}\right\}_{\beta, \rho} \in R$. -/
noncomputable def rBetaStirling (β ρ : R) (n m : ℕ) : R :=
  (n.factorial : R) * coeff n (rBetaStirlingSeries R β ρ m)

/-- Definitional formula for `rBetaStirling`. -/
theorem rBetaStirling_def (β ρ : R) (n m : ℕ) :
    rBetaStirling R β ρ n m = (n.factorial : R) * coeff n (rBetaStirlingSeries R β ρ m) := rfl

/-- Clearing the $\beta^m$ denominator in `rBetaStirlingSeries`:
$C(\beta)^m \cdot \mathcal{S}_{\beta, \rho, m}(X) =
\exp(\rho X) \cdot \mathrm{rescale}\,\beta\,(\mathrm{stirlingSecondPow}\,R\,m)$. -/
theorem C_pow_mul_rBetaStirlingSeries (β ρ : R) (m : ℕ) :
    C β ^ m * rBetaStirlingSeries R β ρ m =
      rescale ρ (exp R) * rescale β (stirlingSecondPow R m) := by
  rw [rBetaStirlingSeries_def, ← mul_assoc, mul_comm (C β ^ m), mul_assoc]
  congr 1
  ext l
  rw [← map_pow C, coeff_C_mul, coeff_mk, coeff_rescale, coeff_stirlingSecondPow,
    coeff_stirlingSecondPow]
  by_cases hlm : l < m
  · rw [Nat.stirlingSecond_eq_zero_of_lt hlm]
    simp
  · have hml : m ≤ l := Nat.le_of_not_lt hlm
    rw [map_div₀, map_natCast, map_natCast, ← mul_assoc (β ^ m), ← pow_add,
      Nat.add_sub_of_le hml]

/-- Exponential generating identity for $(r, \beta)$-Stirling numbers of the second kind over any
commutative $\mathbb{Q}$-algebra $R$:
$m! \cdot C(\beta)^m \cdot \sum_{n=0}^{\infty}
\left\{\begin{smallmatrix} n \\ m \end{smallmatrix}\right\}_{\beta, \rho} \frac{X^n}{n!} =
e^{\rho X} (e^{\beta X} - 1)^m$. -/
theorem factorial_smul_C_pow_mul_rBetaStirlingSeries (β ρ : R) (m : ℕ) :
    (m.factorial : R) • (C β ^ m * rBetaStirlingSeries R β ρ m) =
      rescale ρ (exp R) * (rescale β (exp R) - 1) ^ m := by
  rw [C_pow_mul_rBetaStirlingSeries, ← mul_smul_comm, smul_eq_C_mul, map_natCast C,
    ← map_natCast (rescale β), ← map_mul (rescale β),
    ← nsmul_eq_mul m.factorial (stirlingSecondPow R m),
    ← Nat.cast_smul_eq_nsmul R m.factorial (stirlingSecondPow R m),
    ← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    map_pow, map_sub, map_one]

/-- Field form of the $(r, \beta)$-Stirling exponential generating function for $\beta \ne 0$:
$\sum_{n=0}^{\infty} \left\{\begin{smallmatrix} n \\ m \end{smallmatrix}\right\}_{\beta, \rho}
\frac{X^n}{n!} = \frac{1}{\beta^m m!} e^{\rho X} (e^{\beta X} - 1)^m$. -/
theorem rBetaStirlingSeries_eq_inv_pow_mul {K : Type*} [Field K] [CharZero K]
    {β : K} (hβ : β ≠ 0) (ρ : K) (m : ℕ) :
    rBetaStirlingSeries K β ρ m =
      C ((β ^ m * (m.factorial : K))⁻¹) * (rescale ρ (exp K) * (rescale β (exp K) - 1) ^ m) := by
  rw [← factorial_smul_C_pow_mul_rBetaStirlingSeries, smul_eq_C_mul,
    ← map_pow C, ← mul_assoc, ← mul_assoc, ← map_mul C, ← map_mul C,
    mul_assoc (β ^ m * (m.factorial : K))⁻¹ (m.factorial : K) (β ^ m),
    mul_comm (m.factorial : K) (β ^ m),
    inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero m hβ)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))),
    map_one, one_mul]

/-- Specialization at $\beta = -1, \rho = 0$:
$\left\{\begin{smallmatrix} n \\ m \end{smallmatrix}\right\}_{-1, 0} =
(-1)^{n + m} \left\{\begin{smallmatrix} n \\ m \end{smallmatrix}\right\}$. -/
theorem rBetaStirling_neg_one_zero {K : Type*} [Field K] [CharZero K] (n m : ℕ) :
    rBetaStirling K (-1 : K) 0 n m = (-1 : K) ^ (n + m) * (Nat.stirlingSecond n m : K) := by
  rw [rBetaStirling_def, rBetaStirlingSeries_def, rescale_zero_exp, one_mul, coeff_mk,
    coeff_stirlingSecondPow]
  by_cases hnm : n < m
  · rw [Nat.stirlingSecond_eq_zero_of_lt hnm]
    simp
  · have hmn : m ≤ n := Nat.le_of_not_lt hnm
    have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpow : (-1 : K) ^ (n - m) = (-1 : K) ^ (n + m) := by
      have h2 : n + m = (n - m) + 2 * m := by omega
      rw [h2, pow_add, pow_mul]
      norm_num
    rw [hpow]
    simp only [map_div₀, map_natCast]
    field_simp [hn0]

private lemma derivative_rescale_exp (c : ℚ) :
    d⁄dX (rescale c (exp ℚ)) = c • rescale c (exp ℚ) := by
  ext n
  rw [coeff_derivative, coeff_smul, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp,
    smul_eq_mul, Nat.factorial_succ]
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  simp only [map_div₀, map_one, map_natCast, Nat.cast_mul, pow_succ']
  change c * c ^ n * (1 / (((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ))) * ((n : ℚ) + 1) =
    c * (c ^ n * (1 / (n.factorial : ℚ)))
  field_simp [hn0, hn1]
  push_cast
  ring

private lemma derivative_pow_succ (F : ℚ⟦X⟧) (m : ℕ) :
    d⁄dX (F ^ (m + 1)) = (m + 1 : ℚ) • (F ^ m * d⁄dX F) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, (d⁄dX).leibniz, ih, Nat.cast_add_one]
    simp only [add_smul, one_smul, smul_eq_C_mul, pow_succ]
    ring

private lemma derivative_stirlingSecondPow_succ (m : ℕ) :
    d⁄dX (stirlingSecondPow ℚ (m + 1)) =
      (m + 1 : ℚ) • stirlingSecondPow ℚ (m + 1) + stirlingSecondPow ℚ m := by
  have hm0 : (((m + 1).factorial : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  apply smul_right_injective (ℚ⟦X⟧) hm0
  dsimp only
  rw [← (d⁄dX).map_smul, ← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    derivative_pow_succ, map_sub, Derivation.map_one_eq_zero, sub_zero, PowerSeries.derivative_exp]
  have hexp : exp ℚ = (exp ℚ - 1) + 1 := by ring
  calc
    (m + 1 : ℚ) • ((exp ℚ - 1) ^ m * exp ℚ)
        = (m + 1 : ℚ) • ((exp ℚ - 1) ^ (m + 1) + (exp ℚ - 1) ^ m) := by
          conv_lhs => rw [hexp, mul_add, mul_one, add_sub_cancel_right, ← pow_succ]
    _ = (m + 1 : ℚ) • (((m + 1).factorial : ℚ) • stirlingSecondPow ℚ (m + 1) +
          (m.factorial : ℚ) • stirlingSecondPow ℚ m) := by
          rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
            PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
    _ = ((m + 1).factorial : ℚ) •
          ((m + 1 : ℚ) • stirlingSecondPow ℚ (m + 1) + stirlingSecondPow ℚ m) := by
          rw [Nat.factorial_succ]
          simp only [Nat.cast_add_one, smul_add, smul_smul, Nat.cast_mul]
          ring_nf

private lemma rBetaStirling_one_natCast_eq_rStirlingSecondAux (r n m : ℕ) :
    rBetaStirling ℚ 1 (r : ℚ) n m = (Nat.rStirlingSecondAux r n m : ℚ) := by
  have hser : ∀ j : ℕ, rBetaStirlingSeries ℚ 1 (r : ℚ) j =
      rescale (r : ℚ) (exp ℚ) * stirlingSecondPow ℚ j := by
    intro j
    rw [rBetaStirlingSeries_def]
    congr 1
    ext l
    simp
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      rw [rBetaStirling_def, hser, coeff_zero_eq_constantCoeff, map_mul,
        constantCoeff_rescale_exp, stirlingSecondPow_zero, map_one, mul_one, Nat.factorial_zero,
        Nat.cast_one, one_mul, Nat.rStirlingSecondAux_zero_zero, Nat.cast_one]
    | succ m =>
      rw [rBetaStirling_def, hser, coeff_zero_eq_constantCoeff, map_mul,
        constantCoeff_rescale_exp, one_mul, ← coeff_zero_eq_constantCoeff_apply,
        coeff_stirlingSecondPow, Nat.stirlingSecond_eq_zero_of_lt (Nat.succ_pos m)]
      simp
  | succ n ih =>
    have hstep : ∀ j : ℕ,
        rBetaStirling ℚ 1 (r : ℚ) (n + 1) j =
          (n.factorial : ℚ) * coeff n (d⁄dX (rBetaStirlingSeries ℚ 1 (r : ℚ) j)) := by
      intro j
      rw [rBetaStirling_def, coeff_derivative, Nat.factorial_succ]
      push_cast
      ring
    cases m with
    | zero =>
      simp_rw [hstep, hser]
      rw [stirlingSecondPow_zero, mul_one, derivative_rescale_exp, coeff_smul, smul_eq_mul,
        ← mul_assoc, mul_comm (n.factorial : ℚ), mul_assoc, ← mul_one (rescale (r : ℚ) (exp ℚ)),
        ← stirlingSecondPow_zero (R := ℚ), ← hser, ← rBetaStirling_def, ih 0,
        Nat.rStirlingSecondAux_succ_zero, Nat.cast_mul]
    | succ m =>
      simp_rw [hstep, hser]
      rw [(d⁄dX).leibniz, smul_eq_mul, smul_eq_mul, derivative_rescale_exp,
        derivative_stirlingSecondPow_succ, mul_add]
      simp only [mul_smul_comm]
      rw [add_comm ((m + 1 : ℚ) • _), add_assoc, mul_comm (stirlingSecondPow ℚ (m + 1)),
        ← add_smul, map_add, coeff_smul, smul_eq_mul,
        mul_add, ← mul_assoc, mul_comm (n.factorial : ℚ) ((m : ℚ) + 1 + (r : ℚ)), mul_assoc,
        ← hser, ← hser, ← rBetaStirling_def, ← rBetaStirling_def, ih (m + 1), ih m,
        Nat.rStirlingSecondAux_succ_succ]
      push_cast
      ring

/-- Bridge at $(\beta, \rho) = (1, r)$ ($r \in \mathbb{N}$) between `rBetaStirling` and Broder's
$r$-Stirling numbers of the second kind `Nat.rStirlingSecond`:
$\left\{\begin{smallmatrix} n \\ m \end{smallmatrix}\right\}_{1, r} =
\left\{\begin{smallmatrix} n + r \\ m + r \end{smallmatrix}\right\}_r$. -/
theorem rBetaStirling_one_natCast_eq_rStirlingSecond (r n m : ℕ) :
    rBetaStirling ℚ 1 (r : ℚ) n m = (Nat.rStirlingSecond r (n + r) (m + r) : ℚ) := by
  rw [Nat.rStirlingSecond_add_add, rBetaStirling_one_natCast_eq_rStirlingSecondAux]

end RBetaStirling

/-! ### 3. Hurwitz–Lerch Type Multi Poly-Bernoulli Polynomials and Numbers -/

section HurwitzLerchPolyBernoulli

variable (K : Type*) [Field K] [CharZero K]

/-- Formal exponential generating series of the Hurwitz–Lerch type multi poly-Bernoulli
polynomials:
$\sum_{n=0}^{\infty} B_{n,a}^{(k_1,\dots,k_r)}(x) \frac{X^n}{n!} =
\Phi_{(k_1,\dots,k_r)}(1 - e^{-X}, a) e^{r x X}$. -/
noncomputable def hurwitzLerchPolyBernoulliSeries (k : List ℤ) (a x : K) : K⟦X⟧ :=
  (hurwitzLerchTupleSeries K k a).subst (1 - rescale (-1 : K) (exp K)) *
    rescale ((k.length : K) * x) (exp K)

/-- Definitional formula for `hurwitzLerchPolyBernoulliSeries`. -/
theorem hurwitzLerchPolyBernoulliSeries_def (k : List ℤ) (a x : K) :
    hurwitzLerchPolyBernoulliSeries K k a x =
      (hurwitzLerchTupleSeries K k a).subst (1 - rescale (-1 : K) (exp K)) *
        rescale ((k.length : K) * x) (exp K) := rfl

/-- Specialization at $x = 0$ of `hurwitzLerchPolyBernoulliSeries`:
$\sum_{n=0}^{\infty} B_{n,a}^{(k_1,\dots,k_r)} \frac{X^n}{n!} =
\Phi_{(k_1,\dots,k_r)}(1 - e^{-X}, a)$. -/
theorem hurwitzLerchPolyBernoulliSeries_zero (k : List ℤ) (a : K) :
    hurwitzLerchPolyBernoulliSeries K k a 0 =
      (hurwitzLerchTupleSeries K k a).subst (1 - rescale (-1 : K) (exp K)) := by
  rw [hurwitzLerchPolyBernoulliSeries_def, mul_zero, rescale_zero_exp, mul_one]

/-- The $n$-th Hurwitz–Lerch type multi poly-Bernoulli polynomial evaluation
$B_{n,a}^{(k_1,\dots,k_r)}(x) \in K$. -/
noncomputable def hurwitzLerchPolyBernoulliVal (k : List ℤ) (a x : K) (n : ℕ) : K :=
  (n.factorial : K) * coeff n (hurwitzLerchPolyBernoulliSeries K k a x)

/-- Definitional formula for `hurwitzLerchPolyBernoulliVal`. -/
theorem hurwitzLerchPolyBernoulliVal_def (k : List ℤ) (a x : K) (n : ℕ) :
    hurwitzLerchPolyBernoulliVal K k a x n =
      (n.factorial : K) * coeff n (hurwitzLerchPolyBernoulliSeries K k a x) := rfl

/-- The $n$-th Hurwitz–Lerch type multi poly-Bernoulli number
$B_{n,a}^{(k_1,\dots,k_r)} := B_{n,a}^{(k_1,\dots,k_r)}(0) \in K$. -/
noncomputable def hurwitzLerchPolyBernoulliNum (k : List ℤ) (a : K) (n : ℕ) : K :=
  hurwitzLerchPolyBernoulliVal K k a 0 n

/-- Definitional formula for `hurwitzLerchPolyBernoulliNum`. -/
theorem hurwitzLerchPolyBernoulliNum_def (k : List ℤ) (a : K) (n : ℕ) :
    hurwitzLerchPolyBernoulliNum K k a n = hurwitzLerchPolyBernoulliVal K k a 0 n := rfl

/-- Evaluation at $x = 0$ recovers the Hurwitz–Lerch type multi poly-Bernoulli number:
$B_{n,a}^{(k_1,\dots,k_r)}(0) = B_{n,a}^{(k_1,\dots,k_r)}$. -/
@[simp]
theorem hurwitzLerchPolyBernoulliVal_zero (k : List ℤ) (a : K) (n : ℕ) :
    hurwitzLerchPolyBernoulliVal K k a 0 n = hurwitzLerchPolyBernoulliNum K k a n := rfl

private lemma coeff_pow_eq_zero_of_lt_of_constantCoeff_zero
    {R : Type*} [CommRing R] {G : R⟦X⟧} (hG : constantCoeff G = 0) :
    ∀ {e d : ℕ}, e < d → coeff e (G ^ d) = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | e, d + 1, h => by
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
    cases hp1 : p.1 with
    | zero => rw [coeff_zero_eq_constantCoeff, hG, zero_mul]
    | succ a =>
      have hlt : p.2 < d := by omega
      rw [coeff_pow_eq_zero_of_lt_of_constantCoeff_zero hG hlt, mul_zero]

private lemma coeff_subst_mul_of_constantCoeff_zero
    {R : Type*} [CommRing R] (F G H : R⟦X⟧) (hG : constantCoeff G = 0) (n : ℕ) :
    coeff n ((F.subst G) * H) =
      ∑ d ∈ Finset.range (n + 1), coeff d F * coeff n (G ^ d * H) := by
  have hG0 : MvPowerSeries.constantCoeff G = 0 := by rwa [← constantCoeff_eq]
  have hsub : HasSubst G := HasSubst.of_constantCoeff_zero hG0
  have hcoeff_subst : ∀ e : ℕ,
      coeff e (F.subst G) = ∑ d ∈ Finset.range (e + 1), coeff d F * coeff e (G ^ d) := by
    intro e
    rw [coeff_subst' hsub F e, finsum_eq_sum_of_support_subset _ (s := Finset.range (e + 1))]
    · exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hle
      exact hd (by rw [coeff_pow_eq_zero_of_lt_of_constantCoeff_zero hG (by omega), smul_zero])
  rw [coeff_mul]
  calc
    ∑ p ∈ Finset.antidiagonal n, coeff p.1 (F.subst G) * coeff p.2 H
        = ∑ p ∈ Finset.antidiagonal n,
            (∑ d ∈ Finset.range (n + 1), coeff d F * coeff p.1 (G ^ d)) * coeff p.2 H := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp1_le : p.1 ≤ n := by have := Finset.mem_antidiagonal.mp hp; omega
          rw [hcoeff_subst]
          congr 1
          refine Finset.sum_subset (Finset.range_mono (by omega : p.1 + 1 ≤ n + 1)) ?_
          intro d _ hd_not
          rw [Finset.mem_range] at hd_not
          rw [coeff_pow_eq_zero_of_lt_of_constantCoeff_zero hG (by omega), mul_zero]
    _ = ∑ p ∈ Finset.antidiagonal n,
          ∑ d ∈ Finset.range (n + 1), coeff d F * (coeff p.1 (G ^ d) * coeff p.2 H) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ d ∈ Finset.range (n + 1),
          coeff d F * ∑ p ∈ Finset.antidiagonal n, coeff p.1 (G ^ d) * coeff p.2 H := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ d ∈ Finset.range (n + 1), coeff d F * coeff n (G ^ d * H) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [coeff_mul]

private lemma one_sub_rescale_neg_one_exp_pow_mul_exp (ρ : K) (m : ℕ) :
    (1 - rescale (-1 : K) (exp K)) ^ m * rescale ρ (exp K) =
      (m.factorial : K) • rBetaStirlingSeries K (-1 : K) ρ m := by
  calc
    (1 - rescale (-1 : K) (exp K)) ^ m * rescale ρ (exp K)
        = ((-(rescale (-1 : K) (exp K) - 1)) ^ m) * rescale ρ (exp K) := by ring
    _ = (-1 : K⟦X⟧) ^ m * (rescale (-1 : K) (exp K) - 1) ^ m * rescale ρ (exp K) := by
          rw [neg_pow]
    _ = (-1 : K⟦X⟧) ^ m *
          ((m.factorial : K) • (C (-1 : K) ^ m * rBetaStirlingSeries K (-1 : K) ρ m)) := by
          rw [factorial_smul_C_pow_mul_rBetaStirlingSeries, mul_comm (rescale ρ (exp K)),
            mul_assoc]
    _ = (m.factorial : K) • (((-1 : K⟦X⟧) ^ m * C (-1 : K) ^ m) *
          rBetaStirlingSeries K (-1 : K) ρ m) := by
          rw [mul_smul_comm, ← mul_assoc]
    _ = (m.factorial : K) • rBetaStirlingSeries K (-1 : K) ρ m := by
          have hneg : (-1 : K⟦X⟧) ^ m * C (-1 : K) ^ m = 1 := by
            rw [← mul_pow, show (-1 : K⟦X⟧) * C (-1 : K) = 1 by
              rw [← map_one C, ← map_neg C, ← map_mul C]; norm_num, one_pow]
          rw [hneg, one_mul]

/-- Explicit $(r, \beta)$-Stirling expansion of the Hurwitz–Lerch type multi poly-Bernoulli
polynomials:
$B_{n,a}^{(k_1,\dots,k_r)}(x) = \sum_{m_r=0}^{n} m_r!\,
\left\{\begin{smallmatrix} n \\ m_r \end{smallmatrix}\right\}_{-1, x r}
\bigl([X^{m_r}]\,\Phi_k(X, a)\bigr)$. -/
theorem hurwitzLerchPolyBernoulliVal_eq_sum_rBetaStirling (k : List ℤ) (a x : K) (n : ℕ) :
    hurwitzLerchPolyBernoulliVal K k a x n =
      ∑ m_r ∈ Finset.range (n + 1),
        (m_r.factorial : K) * rBetaStirling K (-1 : K) ((k.length : K) * x) n m_r *
          hurwitzLerchTupleCoeff K k a m_r := by
  have hG0 : constantCoeff (1 - rescale (-1 : K) (exp K)) = 0 := by
    rw [map_sub, map_one, constantCoeff_rescale_exp, sub_self]
  rw [hurwitzLerchPolyBernoulliVal_def, hurwitzLerchPolyBernoulliSeries_def,
    coeff_subst_mul_of_constantCoeff_zero _ _ _ hG0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m_r _ ↦ ?_
  rw [coeff_hurwitzLerchTupleSeries, one_sub_rescale_neg_one_exp_pow_mul_exp, coeff_smul,
    smul_eq_mul, rBetaStirling_def]
  ring

omit [CharZero K] in
private lemma hurwitzLerchTupleCoeff_eq_sum_monotone (k : List ℤ) (a : K) (m_r : ℕ) :
    hurwitzLerchTupleCoeff K k a m_r =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k.length ↦ Finset.Iic m_r).filter
          (fun m ↦ Monotone m ∧
            (if h : 0 < k.length then m ⟨k.length - 1, Nat.sub_lt h Nat.one_pos⟩ else 0) = m_r),
        ∏ idx : Fin k.length,
          ((m idx : K) + a - (k.length : K) + ((idx : ℕ) + 1 : K)) ^ (-k[idx]) := by
  by_cases hk : k = []
  · subst hk
    simp only [hurwitzLerchTupleCoeff_nil, List.length_nil, lt_self_iff_false, ↓reduceDIte,
      Finset.univ_eq_empty, Finset.prod_empty]
    by_cases hm : m_r = 0
    · subst hm
      have huniv :
          ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Iic 0).filter
            (fun m : Fin 0 → ℕ ↦ Monotone m ∧ (0 : ℕ) = 0)) = {Fin.elim0} := by
        ext m
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim m Fin.elim0,
          fun h ↦ h ▸ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, trivial⟩⟩
      rw [huniv, Finset.sum_singleton]; rfl
    · have hemp :
          ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Iic m_r).filter
            (fun m : Fin 0 → ℕ ↦ Monotone m ∧ (0 : ℕ) = m_r)) = ∅ := by
        ext m; simp [Ne.symm hm]
      rw [hemp, Finset.sum_empty, ite_eq_right hm]
  · rw [hurwitzLerchTupleCoeff_of_ne_nil K hk]
    have hlen : 0 < k.length := List.length_pos_of_ne_nil hk
    have hlen_eq : k.length = (k.length - 1) + 1 := by omega
    refine Finset.sum_bij
      (fun s hs idx ↦
        insertTopSeq s (m_r + k.length - 1) k.length (by
          have hnot : m_r + k.length - 1 ∉ s := fun hm ↦
            Nat.lt_irrefl _ (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hs).1 hm))
          rw [Finset.card_insert_of_notMem hnot, (Finset.mem_powersetCard.mp hs).2]
          omega) idx - (idx : ℕ)) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      have hnot : m_r + k.length - 1 ∉ s := fun hm ↦ Nat.lt_irrefl _ (Finset.mem_range.mp (hs.1 hm))
      have hcard : (insert (m_r + k.length - 1) s).card = k.length := by
        rw [Finset.card_insert_of_notMem hnot, hs.2]; omega
      have hcard' : (insert (m_r + k.length - 1) s).card = (k.length - 1) + 1 := by omega
      have htop : ∀ x ∈ s, x < m_r + k.length - 1 := fun x hx ↦ Finset.mem_range.mp (hs.1 hx)
      have hx_mono : Monotone fun idx : Fin k.length ↦
          insertTopSeq s (m_r + k.length - 1) k.length hcard idx - (idx : ℕ) := by
        intro i j hij
        dsimp only
        have hle := strictMono_fin_add_le (insertTopSeq_strictMono hcard)
          ((j : ℕ) - (i : ℕ)) i j (by omega)
        omega
      have hlast : insertTopSeq s (m_r + k.length - 1) k.length hcard
          ⟨k.length - 1, Nat.sub_lt hlen Nat.one_pos⟩ = m_r + k.length - 1 :=
        insertTopSeq_last htop hcard'
      have hm_last : insertTopSeq s (m_r + k.length - 1) k.length hcard
          ⟨k.length - 1, Nat.sub_lt hlen Nat.one_pos⟩ - (k.length - 1) = m_r := by
        rw [hlast]; omega
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun idx ↦ Finset.mem_Iic.mpr ?_, hx_mono, ?_⟩
      · have hle_last : idx ≤ ⟨k.length - 1, Nat.sub_lt hlen Nat.one_pos⟩ :=
          show (idx : ℕ) ≤ k.length - 1 by omega
        exact (hx_mono hle_last).trans (le_of_eq hm_last)
      · simp only [hlen, ↓reduceDIte]
        exact hm_last
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_powersetCard] at hs₁ hs₂
      have hnot₁ : m_r + k.length - 1 ∉ s₁ :=
        fun hm ↦ Nat.lt_irrefl _ (Finset.mem_range.mp (hs₁.1 hm))
      have hnot₂ : m_r + k.length - 1 ∉ s₂ :=
        fun hm ↦ Nat.lt_irrefl _ (Finset.mem_range.mp (hs₂.1 hm))
      have hcard₁ : (insert (m_r + k.length - 1) s₁).card = k.length := by
        rw [Finset.card_insert_of_notMem hnot₁, hs₁.2]; omega
      have hcard₂ : (insert (m_r + k.length - 1) s₂).card = k.length := by
        rw [Finset.card_insert_of_notMem hnot₂, hs₂.2]; omega
      have hiso_eq : ∀ idx : Fin k.length,
          insertTopSeq s₁ (m_r + k.length - 1) k.length hcard₁ idx =
            insertTopSeq s₂ (m_r + k.length - 1) k.length hcard₂ idx := by
        intro idx
        have h1 := insertTopSeq_id_le hcard₁ idx
        have h2 := insertTopSeq_id_le hcard₂ idx
        have hfun := congrFun heq idx
        omega
      have hins_eq : insert (m_r + k.length - 1) s₁ = insert (m_r + k.length - 1) s₂ := by
        ext y
        constructor
        · intro hy
          obtain ⟨idx, rfl⟩ := exists_insertTopSeq_eq hcard₁ hy
          rw [hiso_eq idx]
          exact insertTopSeq_mem hcard₂ idx
        · intro hy
          obtain ⟨idx, rfl⟩ := exists_insertTopSeq_eq hcard₂ hy
          rw [← hiso_eq idx]
          exact insertTopSeq_mem hcard₁ idx
      have her := congrArg (fun u : Finset ℕ ↦ u.erase (m_r + k.length - 1)) hins_eq
      rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at her
    · intro m hm
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
      obtain ⟨_, hm_mono, hm_last⟩ := hm
      simp only [hlen, ↓reduceDIte] at hm_last
      let g : Fin k.length → ℕ := fun idx ↦ m idx + (idx : ℕ)
      have hg_strict : StrictMono g := fun i j hij ↦ by
        have h1 : m i ≤ m j := hm_mono (le_of_lt hij)
        have h2 : (i : ℕ) < (j : ℕ) := hij
        dsimp only [g]; omega
      let s : Finset ℕ := Finset.univ.image fun j : Fin (k.length - 1) ↦ g ⟨j, by omega⟩
      have hs_mem : s ∈ (Finset.range (m_r + k.length - 1)).powersetCard (k.length - 1) := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun y hy ↦ ?_, ?_⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          have hle_last : (⟨j, by omega⟩ : Fin k.length) ≤
              ⟨k.length - 1, Nat.sub_lt hlen Nat.one_pos⟩ :=
            show (j : ℕ) ≤ k.length - 1 by omega
          have hmj : m ⟨j, by omega⟩ ≤ m_r := hm_last ▸ hm_mono hle_last
          exact Finset.mem_range.mpr (by dsimp only [g]; omega)
        · rw [Finset.card_image_of_injective _ (fun _ _ h ↦
            Fin.ext (Fin.mk.inj_iff.mp (hg_strict.injective h))), Finset.card_fin]
      have hins_eq_img : insert (m_r + k.length - 1) s = Finset.univ.image g := by
        ext y
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, s]
        constructor
        · rintro (rfl | ⟨j, rfl⟩)
          · refine ⟨⟨k.length - 1, Nat.sub_lt hlen Nat.one_pos⟩, ?_⟩
            dsimp only [g]; rw [hm_last]; omega
          · exact ⟨⟨j, by omega⟩, rfl⟩
        · rintro ⟨idx, rfl⟩
          by_cases hidx : (idx : ℕ) = k.length - 1
          · left
            have hidx_eq : idx = ⟨k.length - 1, Nat.sub_lt hlen Nat.one_pos⟩ := Fin.ext hidx
            subst hidx_eq; dsimp only [g]; rw [hm_last]; omega
          · right
            exact ⟨⟨idx, by omega⟩, rfl⟩
      have hcard_ins : (insert (m_r + k.length - 1) s).card = k.length := by
        rw [hins_eq_img, Finset.card_image_of_injective _ hg_strict.injective, Finset.card_fin]
      let T : Finset ℕ := insert (m_r + k.length - 1) s
      let f : Fin k.length ↪o T :=
        { toFun := fun idx ↦ ⟨g idx, show g idx ∈ insert (m_r + k.length - 1) s from
            hins_eq_img ▸ Finset.mem_image_of_mem g (Finset.mem_univ idx)⟩
          inj' := fun _ _ h ↦ hg_strict.injective (congrArg Subtype.val h)
          map_rel_iff' := hg_strict.le_iff_le }
      let fIso : Fin k.length ≃o T :=
        { toEquiv := Equiv.ofBijective f
            ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [T, hcard_ins]⟩)
          map_rel_iff' := f.map_rel_iff' }
      refine ⟨s, hs_mem, ?_⟩
      ext idx
      have hval : insertTopSeq s (m_r + k.length - 1) k.length hcard_ins idx = g idx :=
        congrArg (fun e : Fin k.length ≃o T ↦ (e.1 idx : ℕ))
          (Subsingleton.elim (T.orderIsoOfFin hcard_ins) fIso)
      rw [hval]
      dsimp only [g]
      omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      have hnot : m_r + k.length - 1 ∉ s := fun hm ↦ Nat.lt_irrefl _ (Finset.mem_range.mp (hs.1 hm))
      have hcard : (insert (m_r + k.length - 1) s).card = k.length := by
        rw [Finset.card_insert_of_notMem hnot, hs.2]; omega
      simp only [hcard, ↓reduceDIte]
      refine Finset.prod_congr rfl fun idx _ ↦ ?_
      rw [Nat.cast_sub (insertTopSeq_id_le hcard idx)]
      congr 1
      ring

/-- **Theorem 5.1** (`\label{res1}`): explicit simplex-sum formula for the Hurwitz–Lerch type
multi poly-Bernoulli polynomials over $0 \le m_1 \le m_2 \le \dots \le m_r \le n$:
$B_{n,a}^{(k_1,\dots,k_r)}(x) = \sum_{0 \le m_1 \le \dots \le m_r \le n}
\frac{m_r!\,\left\{\begin{smallmatrix} n \\ m_r \end{smallmatrix}\right\}_{-1, x r}}
{(m_1 + a - r + 1)^{k_1} \cdots (m_r + a)^{k_r}}$. -/
theorem hurwitzLerchPolyBernoulliVal_eq_sum_monotone (k : List ℤ) (a x : K) (n : ℕ) :
    hurwitzLerchPolyBernoulliVal K k a x n =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k.length ↦ Finset.range (n + 1)).filter Monotone,
        let m_r := if h : 0 < k.length then m ⟨k.length - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
        (m_r.factorial : K) * rBetaStirling K (-1 : K) ((k.length : K) * x) n m_r *
          ∏ idx : Fin k.length,
            ((m idx : K) + a - (k.length : K) + ((idx : ℕ) + 1 : K)) ^ (-k[idx]) := by
  rw [hurwitzLerchPolyBernoulliVal_eq_sum_rBetaStirling]
  let S := (Fintype.piFinset fun _ : Fin k.length ↦ Finset.range (n + 1)).filter Monotone
  let lastOf : (Fin k.length → ℕ) → ℕ := fun m ↦
    if h : 0 < k.length then m ⟨k.length - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
  have hmaps : ∀ m ∈ S, lastOf m ∈ Finset.range (n + 1) := by
    intro m hm
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
    dsimp only [lastOf]
    split_ifs with h
    · exact hm.1 ⟨k.length - 1, Nat.sub_lt h Nat.one_pos⟩
    · exact Finset.mem_range.mpr (Nat.succ_pos n)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m_r hm_r ↦ ?_
  have hm_r_le : m_r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_r)
  rw [hurwitzLerchTupleCoeff_eq_sum_monotone, Finset.mul_sum]
  have hfib_eq :
      S.filter (fun m ↦ lastOf m = m_r) =
        (Fintype.piFinset fun _ : Fin k.length ↦ Finset.Iic m_r).filter
          (fun m ↦ Monotone m ∧ lastOf m = m_r) := by
    ext m
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_Iic]
    constructor
    · rintro ⟨⟨hm_rng, hm_mono⟩, hm_last⟩
      refine ⟨fun idx ↦ ?_, hm_mono, hm_last⟩
      by_cases hlen : 0 < k.length
      · have hle_last : idx ≤ ⟨k.length - 1, Nat.sub_lt hlen Nat.one_pos⟩ :=
          show (idx : ℕ) ≤ k.length - 1 by omega
        have hlast' : m ⟨k.length - 1, Nat.sub_lt hlen Nat.one_pos⟩ = m_r := by
          simpa [lastOf, hlen] using hm_last
        exact hlast' ▸ hm_mono hle_last
      · exact absurd idx.pos hlen
    · rintro ⟨hm_iic, hm_mono, hm_last⟩
      exact ⟨⟨fun idx ↦ Nat.lt_succ_of_le (le_trans (hm_iic idx) hm_r_le), hm_mono⟩, hm_last⟩
  rw [hfib_eq]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_last := (Finset.mem_filter.mp hm).2.2
  dsimp only [lastOf] at hm_last ⊢
  rw [hm_last]

/-- **Corollary 5.2** (`\label{cor1}`): Stirling expansion of the Hurwitz–Lerch type multi
poly-Bernoulli numbers:
$B_{n,a}^{(k_1,\dots,k_r)} = \sum_{m_r=0}^{n} (-1)^{n + m_r} m_r!\,
\left\{\begin{smallmatrix} n \\ m_r \end{smallmatrix}\right\}
\bigl([X^{m_r}]\,\Phi_k(X, a)\bigr)$. -/
theorem hurwitzLerchPolyBernoulliNum_eq_sum_stirlingSecond (k : List ℤ) (a : K) (n : ℕ) :
    hurwitzLerchPolyBernoulliNum K k a n =
      ∑ m_r ∈ Finset.range (n + 1),
        (-1 : K) ^ (n + m_r) * (m_r.factorial : K) * (Nat.stirlingSecond n m_r : K) *
          hurwitzLerchTupleCoeff K k a m_r := by
  rw [hurwitzLerchPolyBernoulliNum_def, hurwitzLerchPolyBernoulliVal_eq_sum_rBetaStirling]
  refine Finset.sum_congr rfl fun m_r _ ↦ ?_
  rw [mul_zero, rBetaStirling_neg_one_zero]
  ring

/-- **Corollary 5.2** (`\label{cor1}`): simplex-sum expansion of the Hurwitz–Lerch type multi
poly-Bernoulli numbers over $0 \le m_1 \le \dots \le m_r \le n$:
$B_{n,a}^{(k_1,\dots,k_r)} = \sum_{0 \le m_1 \le \dots \le m_r \le n}
\frac{(-1)^{n + m_r} m_r!\,\left\{\begin{smallmatrix} n \\ m_r \end{smallmatrix}\right\}}
{(m_1 + a - r + 1)^{k_1} \cdots (m_r + a)^{k_r}}$. -/
theorem hurwitzLerchPolyBernoulliNum_eq_sum_monotone (k : List ℤ) (a : K) (n : ℕ) :
    hurwitzLerchPolyBernoulliNum K k a n =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k.length ↦ Finset.range (n + 1)).filter Monotone,
        let m_r := if h : 0 < k.length then m ⟨k.length - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
        (-1 : K) ^ (n + m_r) * (m_r.factorial : K) * (Nat.stirlingSecond n m_r : K) *
          ∏ idx : Fin k.length,
            ((m idx : K) + a - (k.length : K) + ((idx : ℕ) + 1 : K)) ^ (-k[idx]) := by
  rw [hurwitzLerchPolyBernoulliNum_def, hurwitzLerchPolyBernoulliVal_eq_sum_monotone]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only
  rw [mul_zero, rBetaStirling_neg_one_zero]
  ring

/-- Single-index ($r = 1$) specialization of **Corollary 5.2**:
$B_{n,a}^{(k_1)} = \sum_{m_1=0}^{n} \frac{(-1)^{n + m_1} m_1!\,
\left\{\begin{smallmatrix} n \\ m_1 \end{smallmatrix}\right\}}{(m_1 + a)^{k_1}}$. -/
theorem hurwitzLerchPolyBernoulliNum_singleton (k₁ : ℤ) (a : K) (n : ℕ) :
    hurwitzLerchPolyBernoulliNum K [k₁] a n =
      ∑ m₁ ∈ Finset.range (n + 1),
        (-1 : K) ^ (n + m₁) * (m₁.factorial : K) * (Nat.stirlingSecond n m₁ : K) *
          ((m₁ : K) + a) ^ (-k₁) := by
  rw [hurwitzLerchPolyBernoulliNum_eq_sum_stirlingSecond]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [hurwitzLerchTupleCoeff_singleton]

end HurwitzLerchPolyBernoulli

end Papers.arxiv_1512_05293
