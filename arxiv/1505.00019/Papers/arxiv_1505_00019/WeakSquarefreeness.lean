module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Zolotov, "Another Solution to the
   Thue Problem of Non-Repeating Words", arXiv:1505.00019v1, https://arxiv.org/abs/1505.00019v1.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1505_00019.LowRankStructure
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Weak Squarefreeness of Cyclic Squarefree Ternary Morphisms

This module formalizes Section 8 ("Weak squarefreeness") of Boris Zolotov,
*"Another Solution to the Thue Problem of Non-Repeating Words"* (`arXiv:1505.00019v1`), proving
Theorem 8 via Lemmas (27)–(30):

1. **Lemma (27) (`lemma27`, `lemma27_toEnd`)**: if the image of `w` under a squarefree morphism
   contains a weak square, then `w` is not squarefree.
2. **Lemma (28) (`lemma28`)**: for any cyclic squarefree uniform ternary morphism `φ` of positive
   rank, the first and last letters of `φ.wordBlock a` coincide for every `a : Fin 3`.
3. **Lemma (29) (`lemma29`)**: for any cyclic squarefree uniform ternary morphism `φ` of rank `L`,
   the image `φ.expandWord w` of a weakly squarefree word `w` cannot contain a square `x ++ x`
   whose half-length `x.length` is not divisible by `L`.
4. **Lemma (30) (`lemma30`)**: for any cyclic squarefree uniform ternary morphism `φ` of positive
   rank `L`, `φ.expandWord w` cannot contain a weak square `[a] ++ x ++ x ++ [a]` whose interior
   length `x.length` is divisible by `L` while the borders of `x` do not align with canonical
   fragment boundaries.
5. **Theorem 8 (`theorem8_cyclic_squarefree_isWeaklySquarefree`)**: every cyclic squarefree uniform
   ternary morphism is weakly squarefree.

## Main declarations

- `lemma27`, `lemma27_toEnd`.
- `lemma28`.
- `lemma29`.
- `lemma30`.
- `theorem8_cyclic_squarefree_isWeaklySquarefree`.

## Source correspondence

- **Section 8, Lemma (27)** — `lemma27`, `lemma27_toEnd`.
- **Section 8, Lemma (28)** — `lemma28`.
- **Section 8, Lemma (29)** — `lemma29`.
- **Section 8, Lemma (30)** — `lemma30`.
- **Section 8, Theorem 8** — `theorem8_cyclic_squarefree_isWeaklySquarefree`.
-/

@[expose] public section

namespace Papers.arxiv_1505_00019

section Section8WeakSquarefreeness

/-- If the image `φ.expandWord w` under a squarefree morphism `φ` is not weakly squarefree, then `w`
is not squarefree. -/
theorem lemma27 {L : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism L α) (hφ : φ.IsSquarefree)
    (w : List α) (hws : ¬ (φ.expandWord w).IsWeaklySquarefreeWord) : ¬ w.IsSquarefreeWord := by
  intro hw
  rw [List.isWeaklySquarefreeWord_iff] at hws
  push Not at hws
  obtain ⟨u, hu, hweak⟩ := hws
  obtain ⟨s, hsu, hsq⟩ := hweak.exists_isWordSquare
  exact hφ w hw s (hsu.trans hu) hsq

/-- Free-monoid endomorphism form of `lemma27`. -/
theorem lemma27_toEnd {α : Type*} (σ : Monoid.End (FreeMonoid α))
    (hσ : FreeMonoid.IsSquarefreeMorphism σ) (w : List α)
    (hws : ¬ (FreeMonoid.wordMap σ w).IsWeaklySquarefreeWord) : ¬ w.IsSquarefreeWord := by
  intro hw
  rw [List.isWeaklySquarefreeWord_iff] at hws
  push Not at hws
  obtain ⟨u, hu, hweak⟩ := hws
  obtain ⟨s, hsu, hsq⟩ := hweak.exists_isWordSquare
  exact hσ w hw s (hsu.trans hu) hsq

/-- For any cyclic squarefree uniform morphism `φ` of positive rank on `Fin 3`, the first and
last letters of `φ.wordBlock a` are equal for every `a : Fin 3`. -/
theorem lemma28 {L : ℕ} [NeZero L] (φ : TauCeti.UniformMorphism L (Fin 3))
    (hcyc : IsCyclic φ) (hsf : φ.IsSquarefree) (a : Fin 3) :
    φ.block a 0 = φ.block a ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by
  by_contra hne
  have hL : 1 ≤ L := NeZero.pos L
  let x := φ.block a ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  let d : Fin 3 := x - φ.block a 0
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have had : a ≠ a + d := fun h ↦
    hd0 (add_left_cancel (a := a) (by rw [add_zero]; exact h.symm))
  have hfirst : φ.block (a + d) 0 = x := by
    rw [hcyc.block_eq_add (a + d) 0, ← add_assoc, ← hcyc.block_eq_add a 0, add_sub_cancel]
  have hsq : ([x] ++ [x]) <:+: φ.expandWord [a, a + d] := by
    refine ⟨(φ.wordBlock a).take (L - 1), (φ.wordBlock (a + d)).drop 1, ?_⟩
    rw [φ.expandWord_cons, φ.expandWord_singleton]
    have ha_eq : φ.wordBlock a = (φ.wordBlock a).take (L - 1) ++ [x] := by
      refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
      by_cases hi1 : i < L - 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · have hi_eq : i = L - 1 := by simp at hi; omega
        subst hi_eq
        rw [List.getElem_append_right (by simp)]
        simp [x]
    have had_eq : φ.wordBlock (a + d) = [x] ++ (φ.wordBlock (a + d)).drop 1 := by
      refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
      cases i with
      | zero => simp [hfirst]
      | succ i =>
        have hlen_wb : (φ.wordBlock (a + d)).length = L := φ.length_wordBlock (a + d)
        have hiL : i + 1 < L := hlen_wb ▸ hi
        have hlen_drop : i < ((φ.wordBlock (a + d)).drop 1).length := by
          rw [List.length_drop, hlen_wb]; omega
        rw [List.getElem_append_right (by simp)]
        simp
    conv_rhs => rw [ha_eq, had_eq]
    simp only [List.append_assoc]
  exact hsf [a, a + d] (isSquarefreeWord_pair had) ([x] ++ [x]) hsq ⟨[x], by simp, rfl⟩

private lemma stepFin_iterate {L : ℕ} [NeZero L] (h : ℕ) (p : Fin L) :
    ∀ t : ℕ, ((fun q : Fin L ↦ ⟨(q.1 + h) % L, Nat.mod_lt _ (NeZero.pos L)⟩)^[t] p).1 =
      (p.1 + t * h) % L
  | 0 => by simp [Nat.mod_eq_of_lt p.2]
  | t + 1 => by
    rw [Function.iterate_succ_apply', stepFin_iterate h p t]
    simp only [Nat.mod_add_mod, Nat.add_mul, one_mul, Nat.add_assoc]

private lemma gcd_step_injective {L n : ℕ} (hL : 0 < L) :
    let g := Nat.gcd n L
    let m := L / g
    let h := n % L
    let step : Fin L → Fin L := fun q ↦ ⟨(q.1 + h) % L, Nat.mod_lt _ hL⟩
    ∀ (p : Fin L) (t₁ t₂ : ℕ), t₁ < m → t₂ < m → step^[t₁] p = step^[t₂] p → t₁ = t₂ := by
  intro g m h step p t₁ t₂ ht1 ht2 heq
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hL
  have hLgm : g * m = L := Nat.mul_div_cancel' (Nat.gcd_dvd_right n L)
  have hgn : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n L)
  have hcop : Nat.Coprime (n / g) m := Nat.coprime_div_gcd_div_gcd hg
  have hgh : g * (h / g) = h :=
    Nat.mul_div_cancel' ((Nat.dvd_mod_iff (Nat.gcd_dvd_right n L)).mpr (Nat.gcd_dvd_left n L))
  have hcop_h : Nat.Coprime (h / g) m := by
    have hng : n / g = m * (n / L) + h / g := Nat.eq_of_mul_eq_mul_left hg <| by
      calc
        g * (n / g) = n := hgn
        _ = L * (n / L) + h := (Nat.div_add_mod n L).symm
        _ = (g * m) * (n / L) + g * (h / g) := by rw [hLgm, hgh]
        _ = g * (m * (n / L) + h / g) := by rw [mul_assoc, ← Nat.mul_add]
    rw [Nat.coprime_iff_gcd_eq_one]
    have hm_dvd : (h / g).gcd m ∣ m := Nat.gcd_dvd_right _ _
    have hh_dvd : (h / g).gcd m ∣ h / g := Nat.gcd_dvd_left _ _
    have hn_dvd : (h / g).gcd m ∣ n / g := by
      rw [hng]; exact dvd_add (dvd_mul_of_dvd_left hm_dvd _) hh_dvd
    exact Nat.dvd_one.mp (dvd_trans (Nat.dvd_gcd hn_dvd hm_dvd) (dvd_of_eq hcop.gcd_eq_one))
  have hmain : ∀ a b, a < m → b < m → a ≤ b → step^[a] p = step^[b] p → a = b := by
    intro a b ha hb hlt hab_eq
    have hv := congrArg Fin.val hab_eq
    have : NeZero L := ⟨by omega⟩
    rw [stepFin_iterate h p a, stepFin_iterate h p b] at hv
    have hdvdL : L ∣ (b - a) * h := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hadd : p.1 + b * h = (p.1 + a * h) + (b - a) * h := by
        rw [Nat.sub_mul]
        have hle : a * h ≤ b * h := Nat.mul_le_mul_right h hlt
        omega
      have hmod_eq : (p.1 + a * h) % L = ((p.1 + a * h) + (b - a) * h) % L := by
        rw [← hadd]; exact hv
      by_contra hnz
      have hp_lt : (p.1 + a * h) % L < L := Nat.mod_lt _ hL
      have hr_lt : ((b - a) * h) % L < L := Nat.mod_lt _ hL
      have hr_pos : 0 < ((b - a) * h) % L := Nat.pos_of_ne_zero hnz
      rw [Nat.add_mod (p.1 + a * h) ((b - a) * h) L] at hmod_eq
      by_cases hab : (p.1 + a * h) % L + ((b - a) * h) % L < L
      · rw [Nat.mod_eq_of_lt hab] at hmod_eq; omega
      · have hsub : ((p.1 + a * h) % L + ((b - a) * h) % L) % L =
            (p.1 + a * h) % L + ((b - a) * h) % L - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod_eq; omega
    have hdvdm : m ∣ (b - a) * (h / g) := by
      rcases hdvdL with ⟨q, hq⟩
      exact ⟨q, Nat.eq_of_mul_eq_mul_left hg <| by
        calc
          g * ((b - a) * (h / g)) = (b - a) * (g * (h / g)) := by ring
          _ = L * q := by rw [hgh, hq]
          _ = g * (m * q) := by rw [← hLgm]; ring⟩
    have hdiv_t : m ∣ b - a := hcop_h.symm.dvd_of_dvd_mul_right hdvdm
    rcases eq_or_lt_of_le hlt with rfl | hlt_strict
    · rfl
    · exfalso
      have hle_m := Nat.le_of_dvd (by omega) hdiv_t
      omega
  rcases le_total t₁ t₂ with hlt | hlt
  · exact hmain t₁ t₂ ht1 ht2 hlt heq
  · exact (hmain t₂ t₁ ht2 ht1 hlt heq.symm).symm

private lemma gcd_step_surjective {L n : ℕ} (hL : 0 < L) :
    let g := Nat.gcd n L
    let m := L / g
    let h := n % L
    let step : Fin L → Fin L := fun q ↦ ⟨(q.1 + h) % L, Nat.mod_lt _ hL⟩
    ∀ p q : Fin L, p.1 % g = q.1 % g → ∃ k : ℕ, k < m ∧ step^[k] p = q := by
  intro g m h step p q hpq
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hL
  have hLgm : g * m = L := Nat.mul_div_cancel' (Nat.gcd_dvd_right n L)
  have hgh : g * (h / g) = h :=
    Nat.mul_div_cancel' ((Nat.dvd_mod_iff (Nat.gcd_dvd_right n L)).mpr (Nat.gcd_dvd_left n L))
  let S := {x : Fin L // x.1 % g = p.1 % g}
  have : NeZero L := ⟨by omega⟩
  have hmod_step : ∀ k : ℕ, (step^[k] p).1 % g = p.1 % g := fun k ↦ by
    rw [stepFin_iterate h p k]
    have h1 : (p.1 + k * h) % L + L * ((p.1 + k * h) / L) = p.1 + k * h := by
      rw [add_comm, Nat.div_add_mod]
    have hkh : k * h = g * (k * (h / g)) := by
      calc
        k * h = k * (g * (h / g)) := by rw [hgh]
        _ = g * (k * (h / g)) := by ring
    calc
      ((p.1 + k * h) % L) % g = ((p.1 + k * h) % L + g * (m * ((p.1 + k * h) / L))) % g := by
        rw [Nat.add_mul_mod_self_left]
      _ = (p.1 + g * (k * (h / g))) % g := by
        rw [← mul_assoc, hLgm, h1, hkh]
      _ = p.1 % g := Nat.add_mul_mod_self_left _ _ _
  let f : Fin m → S := fun k ↦ ⟨step^[k.1] p, hmod_step k.1⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦
    Fin.ext (gcd_step_injective hL p k₁.1 k₂.1 k₁.2 k₂.2 (congrArg Subtype.val hk))
  let e : S → Fin m := fun x ↦
    ⟨x.1.1 / g, Nat.div_lt_of_lt_mul (by rw [hLgm]; exact x.1.2)⟩
  have he_inj : Function.Injective e := fun x y hxy ↦ by
    apply Subtype.ext
    apply Fin.ext
    have hdiv : x.1.1 / g = y.1.1 / g := congrArg Fin.val hxy
    have hmod : x.1.1 % g = y.1.1 % g := x.2.trans y.2.symm
    rw [← Nat.div_add_mod x.1.1 g, ← Nat.div_add_mod y.1.1 g, hdiv, hmod]
  have hcard : Fintype.card S = Fintype.card (Fin m) :=
    le_antisymm (Fintype.card_le_of_injective e he_inj) (Fintype.card_le_of_injective f hf_inj)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard.symm⟩
  obtain ⟨k, hk⟩ := hbij.2 ⟨q, hpq.symm⟩
  exact ⟨k.1, k.2, congrArg Subtype.val hk⟩

private lemma cyclic_block_period_of_square {L : ℕ} (hL : 2 ≤ L)
    (φ : TauCeti.UniformMorphism L (Fin 3)) (hcyc : IsCyclic φ)
    {w pre post x : List (Fin 3)} (hndvd : ¬ (L ∣ x.length)) (hx_gt : L < x.length)
    (hpp : φ.expandWord w = pre ++ (x ++ x) ++ post) :
    let g := Nat.gcd x.length L
    let m := L / g
    ∃ (c : Fin 3) (hg_lt : g < L) (hLgm : g * m = L),
      ∀ (b : Fin 3) (q : ℕ) (hq : q < m) (r : ℕ) (hr : r < g),
        φ.block b ⟨q * g + r, by rw [← hLgm]; nlinarith⟩ =
          φ.block 0 ⟨r, by rw [← hLgm]; nlinarith⟩ + (Fin.ofNat 3 q * c + b) := by
  intro g m
  have hL_pos : 0 < L := by omega
  have : NeZero L := ⟨by omega⟩
  set s := pre.length
  set n := x.length
  have hbound : s + 2 * n ≤ L * w.length := by
    have := congrArg List.length hpp
    simp only [List.length_append, φ.length_expandWord] at this
    omega
  have heq : ∀ (j : ℕ) (hj : j < n),
      (φ.expandWord w)[s + j]'(by rw [φ.length_expandWord]; omega) =
        (φ.expandWord w)[s + n + j]'(by rw [φ.length_expandWord]; omega) := fun j hj ↦ by
    have hsnj : (φ.expandWord w)[s + n + j]'(by rw [φ.length_expandWord]; omega) =
        (φ.expandWord w)[s + (n + j)]'(by rw [φ.length_expandWord]; omega) := by
      congr 1; omega
    have hget1 := getElem_of_eq_append hpp j (by simp only [List.length_append]; omega)
    have hget2 := getElem_of_eq_append hpp (n + j) (by simp only [List.length_append]; omega)
    have hxx1 : (x ++ x)[j]'(by simp only [List.length_append]; omega) = x[j]'hj :=
      List.getElem_append_left hj
    have hxx2 : (x ++ x)[n + j]'(by simp only [List.length_append]; omega) = x[j]'hj := by
      have hn : x.length ≤ n + j := by simp [n]
      rw [List.getElem_append_right hn]
      congr 1; simp [n]
    rw [hget1, hsnj, hget2, hxx1, hxx2]
  let val0 : ℕ → Fin 3 := fun p ↦ if hp : p < L then φ.block 0 ⟨p, hp⟩ else 0
  have hval0 : ∀ (p : ℕ) (hp : p < L), val0 p = φ.block 0 ⟨p, hp⟩ := fun p hp ↦
    dite_eq_left_of_eq_true (eq_true hp)
  let diff0 : ℕ → Fin 3 := fun p ↦ val0 (p + 1) - val0 p
  have hblock_diff : ∀ (k_pos : ℕ) (hk : k_pos + 1 < L * w.length) (hkL : k_pos % L + 1 < L),
      (φ.expandWord w)[k_pos + 1]'(by rw [φ.length_expandWord]; omega) -
        (φ.expandWord w)[k_pos]'(by rw [φ.length_expandWord]; omega) = diff0 (k_pos % L) := by
    intro k_pos hk hkL
    have hk_eq1 : k_pos + 1 = L * (k_pos / L) + (k_pos % L + 1) := by
      have := Nat.div_add_mod k_pos L; omega
    have hq_lt : k_pos / L < w.length := by
      rw [Nat.div_lt_iff_lt_mul hL_pos, mul_comm]; omega
    rw [getElem_expandWord_block φ w (q := k_pos / L)
        (by rw [φ.length_expandWord]; omega) hkL hk_eq1,
      getElem_expandWord_block φ w (q := k_pos / L) (by rw [φ.length_expandWord]; omega)
        (by omega : k_pos % L < L) (Nat.div_add_mod k_pos L).symm,
      hcyc.block_eq_add w[k_pos / L], hcyc.block_eq_add w[k_pos / L]]
    simp only [diff0, hval0 _ hkL, hval0 _ (by omega : k_pos % L < L), add_sub_add_right_eq_sub]
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n hL_pos
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n L
  have hg_dvd_L : g ∣ L := Nat.gcd_dvd_right n L
  have hg_lt : g < L := lt_of_le_of_ne (Nat.le_of_dvd hL_pos hg_dvd_L)
    fun h ↦ hndvd (h ▸ hg_dvd_n)
  have hLgm : g * m = L := Nat.mul_div_cancel' hg_dvd_L
  let h := n % L
  let step : Fin L → Fin L := fun q ↦ ⟨(q.1 + h) % L, Nat.mod_lt _ hL_pos⟩
  have hstep_adj : ∀ (p : Fin L), p.1 + 1 < L → (step p).1 + 1 < L →
      diff0 p.1 = diff0 (step p).1 := by
    intro p hp hsp
    let j := (L + p.1 - s % L) % L
    have hj_lt : j < L := Nat.mod_lt _ hL_pos
    have hmod1 : (s + j) % L = p.1 := by
      have hs_lt : s % L < L := Nat.mod_lt s hL_pos
      calc
        (s + j) % L = (s % L + ((L + p.1 - s % L) % L) % L) % L := Nat.add_mod s j L
        _ = (s % L + (L + p.1 - s % L) % L) % L := by rw [Nat.mod_mod]
        _ = (s % L + (L + p.1 - s % L)) % L := Nat.add_mod_mod _ _ _
        _ = (L + p.1) % L := by rw [Nat.add_sub_cancel' (by omega)]
        _ = p.1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt p.2]
    have hmod2 : (s + n + j) % L = (step p).1 := by
      rw [show s + n + j = (s + j) + n by ring, Nat.add_mod, hmod1]
    have hsub : (φ.expandWord w)[s + j + 1]'(by rw [φ.length_expandWord]; omega) -
        (φ.expandWord w)[s + j]'(by rw [φ.length_expandWord]; omega) =
        (φ.expandWord w)[s + n + j + 1]'(by rw [φ.length_expandWord]; omega) -
          (φ.expandWord w)[s + n + j]'(by rw [φ.length_expandWord]; omega) := by
      have hsj1 : s + j + 1 = s + (j + 1) := by omega
      have hsnj1 : s + n + j + 1 = s + n + (j + 1) := by omega
      simp only [hsj1, hsnj1, heq j (by omega), heq (j + 1) (by omega)]
    rw [hblock_diff (s + j) (by omega) (by rw [hmod1]; exact hp),
      hblock_diff (s + n + j) (by omega) (by rw [hmod2]; exact hsp), hmod1, hmod2] at hsub
    exact hsub
  have hstep_m : ∀ p : Fin L, step^[m] p = p := fun p ↦ by
    ext
    rw [stepFin_iterate h p m]
    have hgh : g * (h / g) = h :=
      Nat.mul_div_cancel' ((Nat.dvd_mod_iff hg_dvd_L).mpr hg_dvd_n)
    have hmh : m * h = L * (h / g) := by
      calc
        m * h = m * (g * (h / g)) := by rw [hgh]
        _ = (g * m) * (h / g) := by ring
        _ = L * (h / g) := by rw [hLgm]
    rw [hmh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2]
  have hdiff_mod : ∀ (p q : Fin L), p.1 + 1 < L → q.1 + 1 < L →
      p.1 % g = q.1 % g → diff0 p.1 = diff0 q.1 := by
    intro p q hp hq hpq
    obtain ⟨k, hk_lt, hkq⟩ := gcd_step_surjective hL_pos p q hpq
    let last : Fin L := ⟨L - 1, Nat.sub_lt hL_pos Nat.one_pos⟩
    by_cases hhit : ∃ t : ℕ, t < k ∧ step^[t] p = last
    · obtain ⟨t₀, ht0_lt, ht0_eq⟩ := hhit
      have hno : ∀ t : ℕ, k ≤ t → t < m → step^[t] p ≠ last := fun t hkt htm ht_eq ↦ by
        have := gcd_step_injective hL_pos p t₀ t (by omega) htm
          (ht0_eq.trans ht_eq.symm)
        omega
      have hind : ∀ j : ℕ, j ≤ m - k →
          (step^[k + j] p).1 + 1 < L → diff0 (step^[k + j] p).1 = diff0 q.1 := by
        intro j
        induction j with
        | zero =>
          intro _ _
          rw [add_zero, hkq]
        | succ j ih =>
          intro hj_le hj
          have hlt1 : (step^[k + j] p).1 + 1 < L := by
            have hne_last : (step^[k + j] p).1 ≠ L - 1 :=
              fun hval ↦ hno (k + j) (by omega) (by omega) (Fin.ext hval)
            have hltL : (step^[k + j] p).1 < L := (step^[k + j] p).2
            omega
          have hstep_eq : step^[k + (j + 1)] p = step (step^[k + j] p) := by
            rw [← add_assoc, Function.iterate_succ_apply']
          have hadj := hstep_adj (step^[k + j] p) hlt1 (by rwa [← hstep_eq])
          rw [hstep_eq, ← hadj]
          exact ih (by omega) hlt1
      have hm_eq : k + (m - k) = m := Nat.add_sub_cancel' (le_of_lt hk_lt)
      have hp_lt : (step^[k + (m - k)] p).1 + 1 < L := by rw [hm_eq, hstep_m p]; exact hp
      have hres := hind (m - k) (le_refl _) hp_lt
      rwa [hm_eq, hstep_m p] at hres
    · push Not at hhit
      have hind : ∀ t : ℕ, t ≤ k →
          (step^[t] p).1 + 1 < L → diff0 (step^[t] p).1 = diff0 p.1 := by
        intro t
        induction t with
        | zero => intro _ _; rfl
        | succ t ih =>
          intro ht_le ht
          have hlt1 : (step^[t] p).1 + 1 < L := by
            have hne_last : (step^[t] p).1 ≠ L - 1 :=
              fun hval ↦ hhit t (by omega) (Fin.ext hval)
            have hltL : (step^[t] p).1 < L := (step^[t] p).2
            omega
          have hstep_eq : step^[t + 1] p = step (step^[t] p) := Function.iterate_succ_apply' _ _ _
          have hadj := hstep_adj (step^[t] p) hlt1 (by rwa [← hstep_eq])
          rw [hstep_eq, ← hadj]
          exact ih (by omega) hlt1
      have hq_lt : (step^[k] p).1 + 1 < L := by rw [hkq]; exact hq
      have hres := hind k (le_refl k) hq_lt
      rw [hkq] at hres
      exact hres.symm
  let c : Fin 3 := φ.block 0 ⟨g, hg_lt⟩ - φ.block 0 0
  have hseg_diff : ∀ (q : ℕ), q < m → ∀ (r : ℕ), r ≤ g → q * g + r < L →
      val0 (q * g + r) - val0 (q * g) = val0 r - val0 0 := by
    intro q _ r
    induction r with
    | zero => intro _ _; simp
    | succ r ih =>
      intro hr hqr
      have hqr0 : q * g + r < L := by omega
      have hr0_lt : r < L := by omega
      have hr1_lt : r + 1 < L := by omega
      have hmod_eq : (⟨q * g + r, hqr0⟩ : Fin L).1 % g = (⟨r, hr0_lt⟩ : Fin L).1 % g := by
        dsimp only
        rw [Nat.add_comm (q * g) r, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hd := hdiff_mod ⟨q * g + r, hqr0⟩ ⟨r, hr0_lt⟩ hqr hr1_lt hmod_eq
      dsimp only at hd
      have hadd1 : q * g + (r + 1) = (q * g + r) + 1 := by omega
      have htelescope : ∀ u v w : Fin 3, (u - v) + (v - w) = u - w := by decide
      rw [show val0 (q * g + (r + 1)) - val0 (q * g) =
          diff0 (q * g + r) + (val0 (q * g + r) - val0 (q * g)) from by
        simp only [diff0, hadd1]; exact (htelescope _ _ _).symm]
      rw [hd, ih (by omega) hqr0]
      simp only [diff0]
      exact htelescope _ _ _
  have hofNat_succ : ∀ q : ℕ, Fin.ofNat 3 (q + 1) = Fin.ofNat 3 q + 1 := fun q ↦ by
    apply Fin.ext
    change (q + 1) % 3 = (q % 3 + 1 % 3) % 3
    rw [Nat.add_mod]
  have hq_head : ∀ q : ℕ, q < m →
      val0 (q * g) = val0 0 + Fin.ofNat 3 q * c := by
    intro q
    induction q with
    | zero =>
      intro _
      have h0 : Fin.ofNat 3 0 = 0 := rfl
      rw [zero_mul, h0, zero_mul, add_zero]
    | succ q ih =>
      intro hq
      have hlt1 : q * g + g < L := by
        rw [← Nat.succ_mul, ← hLgm, mul_comm g m]; exact Nat.mul_lt_mul_of_pos_right hq hg_pos
      have hsd := hseg_diff q (by omega) g (le_refl g) hlt1
      have hc_eq : c = val0 g - val0 0 := by rw [hval0 g hg_lt, hval0 0 hL_pos]; rfl
      rw [Nat.succ_mul, sub_eq_iff_eq_add.mp hsd, ← hc_eq, ih (by omega), hofNat_succ]
      have hfin3_lin : ∀ a b x : Fin 3, x + (a + b * x) = a + (b + 1) * x := by decide
      exact hfin3_lin _ _ _
  refine ⟨c, hg_lt, hLgm, fun b q hq r hr ↦ ?_⟩
  have hqr : q * g + r < L := by rw [← hLgm]; nlinarith
  have hr_lt : r < L := by omega
  rw [hcyc.block_eq_add b ⟨q * g + r, hqr⟩, ← hval0 _ hqr,
    sub_eq_iff_eq_add.mp (hseg_diff q hq r (le_of_lt hr) hqr), hval0 r hr_lt, hq_head q hq,
    hval0 0 hL_pos]
  have hfin3_assoc : ∀ x y z b0 : Fin 3, (x - y) + (y + z) + b0 = x + (z + b0) := by decide
  exact hfin3_assoc _ _ _ _

private lemma slice_wordBlock_eq_seg {L g m : ℕ} (hLgm : g * m = L)
    (φ : TauCeti.UniformMorphism L (Fin 3)) (c : Fin 3)
    (hval : ∀ (b : Fin 3) (q : ℕ) (hq : q < m) (r : ℕ) (hr : r < g),
      φ.block b ⟨q * g + r, by rw [← hLgm]; nlinarith⟩ =
        φ.block 0 ⟨r, by rw [← hLgm]; nlinarith⟩ + (Fin.ofNat 3 q * c + b))
    (b : Fin 3) (q : ℕ) (hq : q < m) :
    ((φ.wordBlock b).drop (q * g)).take g =
      ((φ.wordBlock 0).take g).map (· + (Fin.ofNat 3 q * c + b)) := by
  have hgm_ge : g ≤ g * m - q * g := by
    rw [mul_comm g m, ← Nat.mul_sub_right_distrib]
    exact Nat.le_mul_of_pos_left g (Nat.sub_pos_of_lt hq)
  have hlen1 : (((φ.wordBlock b).drop (q * g)).take g).length = g := by
    rw [List.length_take, List.length_drop, φ.length_wordBlock, ← hLgm]
    exact Nat.min_eq_left hgm_ge
  have hlen2 : (((φ.wordBlock 0).take g).map (· + (Fin.ofNat 3 q * c + b))).length = g := by
    rw [List.length_map, List.length_take, φ.length_wordBlock]
    exact Nat.min_eq_left (by rw [← hLgm]; nlinarith)
  refine List.ext_getElem (hlen1.trans hlen2.symm) fun r hr _ ↦ ?_
  rw [hlen1] at hr
  rw [List.getElem_take, List.getElem_drop, φ.getElem_wordBlock, List.getElem_map,
    List.getElem_take, φ.getElem_wordBlock]
  exact hval b q hq r hr

private lemma take_mul_succ_seg {α : Type*} (u : List α) (k g : ℕ) :
    u.take ((k + 1) * g) = u.take (k * g) ++ (u.drop (k * g)).take g := by
  conv_lhs =>
    rw [← List.take_append_drop (k * g) (u.take ((k + 1) * g)), List.take_take,
      Nat.min_eq_left (Nat.mul_le_mul_right g (Nat.le_succ k)), List.drop_take,
      show (k + 1) * g - k * g = g by rw [Nat.succ_mul]; omega]

private lemma drop_sub_mul_seg {L g m k : ℕ} (hLgm : g * m = L) (hk : k ≤ m)
    (u : List (Fin 3)) (hlen : u.length = L) :
    u.drop ((m - k) * g) = (u.drop ((m - k) * g)).take (k * g) := by
  have h1 : (u.drop ((m - k) * g)).length = k * g := by
    rw [List.length_drop, hlen, ← hLgm, mul_comm g m, ← Nat.mul_sub_right_distrib,
      Nat.sub_sub_self hk]
  rw [← h1, List.take_length]

private lemma lemma29_case_lt {L : ℕ} (φ : TauCeti.UniformMorphism L (Fin 3))
    (hsf : φ.IsSquarefree) (w : List (Fin 3)) (hw : w.IsWeaklySquarefreeWord)
    (x : List (Fin 3)) (hx_pos : 0 < x.length) (hx_lt : x.length < L) :
    ¬ (x ++ x <:+: φ.expandWord w) := by
  rintro ⟨pre, post, hpp⟩
  have hL_pos : 0 < L := by omega
  let k := pre.length / L
  let m := min 3 (w.length - k)
  let u := (w.drop k).take m
  have hu_sf : u.IsSquarefreeWord :=
    (hw.of_infix ((List.take_prefix m _).isInfix.trans
      (List.drop_suffix k w).isInfix)).isSquarefreeWord_of_length_le_three (by simp [u, m])
  have hlen_w : pre.length + 2 * x.length ≤ L * w.length := by
    have := congrArg List.length hpp
    simp only [List.length_append, φ.length_expandWord] at this
    omega
  have hu_len : u.length = m := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.min_le_right 3 (w.length - k))]
  have hmod_lt : pre.length % L < L := Nat.mod_lt pre.length hL_pos
  have hdiv_mod : L * k + pre.length % L = pre.length := Nat.div_add_mod pre.length L
  have hr_bound : pre.length % L + 2 * x.length ≤ L * m := by
    have h1 : pre.length % L + 2 * x.length ≤ 3 * L := by omega
    have h2 : pre.length % L + 2 * x.length ≤ L * (w.length - k) := by
      rw [Nat.mul_sub_left_distrib]; omega
    rcases le_total 3 (w.length - k) with h3 | h3
    · rw [show m = 3 from Nat.min_eq_left h3]; linarith
    · rw [show m = w.length - k from Nat.min_eq_right h3]; exact h2
  have hslice := drop_take_expandWord φ w k m
  have hxx : x ++ x = ((φ.expandWord u).drop (pre.length % L)).take (2 * x.length) := by
    rw [← hslice, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega : 2 * x.length ≤ L * m - pre.length % L),
      List.drop_drop, hdiv_mod, ← hpp, List.append_assoc, List.drop_left,
      show 2 * x.length = (x ++ x).length by simp only [List.length_append]; omega,
      List.take_left]
  exact hsf u hu_sf (x ++ x)
    (hxx ▸ (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
    ⟨x, List.ne_nil_of_length_pos hx_pos, rfl⟩

/-- If `φ` is a cyclic squarefree uniform ternary morphism, then the image `φ.expandWord w` of
any weakly squarefree word `w` cannot contain a square `x ++ x` whose half-length `x.length` is
not divisible by the rank `L` of `φ`. -/
theorem lemma29 {L : ℕ} (φ : TauCeti.UniformMorphism L (Fin 3))
    (hcyc : IsCyclic φ) (hsf : φ.IsSquarefree) (w : List (Fin 3))
    (hw : w.IsWeaklySquarefreeWord) (x : List (Fin 3)) (hndvd : ¬ (L ∣ x.length)) :
    ¬ (x ++ x <:+: φ.expandWord w) := by
  intro hinf
  have hx_pos : 0 < x.length := by
    by_contra h0
    rw [show x.length = 0 by omega] at hndvd
    exact hndvd (dvd_zero L)
  have hL_ne0 : L ≠ 0 := by
    rintro rfl
    rcases hinf with ⟨pre, post, hpp⟩
    have := congrArg List.length hpp
    simp only [List.length_append, φ.length_expandWord, zero_mul] at this
    omega
  have hL_ne1 : L ≠ 1 := by rintro rfl; exact hndvd (one_dvd x.length)
  have hL2 : 2 ≤ L := by omega
  rcases lt_trichotomy x.length L with hx_lt | hx_eq | hx_gt
  · exact lemma29_case_lt φ hsf w hw x hx_pos hx_lt hinf
  · exact hndvd (hx_eq ▸ dvd_refl L)
  · rcases hinf with ⟨pre, post, hpp⟩
    obtain ⟨c, hg_lt, hLgm, hval⟩ := cyclic_block_period_of_square hL2 φ hcyc hndvd hx_gt hpp.symm
    set g := Nat.gcd x.length L
    set m := L / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.length (by omega)
    have hm2 : 2 ≤ m := by
      by_contra hm1
      have hm_eq : m = 1 := by
        have hm0 : 0 < m := Nat.div_pos (le_of_lt hg_lt) hg_pos
        omega
      rw [hm_eq, mul_one] at hLgm
      omega
    let S := (φ.wordBlock 0).take g
    have hS_len : S.length = g :=
      List.length_take_of_le (by rw [φ.length_wordBlock]; exact le_of_lt hg_lt)
    have hS_ne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hc0 : c ≠ 0 := by
      intro hc_eq
      have h2g_le : 2 * g ≤ L := by rw [← hLgm]; nlinarith
      have hSS : S ++ S = (φ.wordBlock 0).take (2 * g) := by
        have hlen_ss : (S ++ S).length = ((φ.wordBlock 0).take (2 * g)).length := by
          rw [List.length_append, hS_len, List.length_take, φ.length_wordBlock,
            Nat.min_eq_left h2g_le, two_mul]
        refine List.ext_getElem hlen_ss fun i hi _ ↦ ?_
        rw [List.getElem_take, φ.getElem_wordBlock]
        by_cases hig : i < g
        · rw [List.getElem_append_left (by omega), List.getElem_take, φ.getElem_wordBlock]
        · have hSi : S.length ≤ i := by omega
          have hi_lt : i < 2 * g := by
            have h1 : i < (S ++ S).length := hi
            have h2 : (S ++ S).length = 2 * g := by rw [List.length_append, hS_len, two_mul]
            exact h2 ▸ h1
          have hig' : i - S.length < g := by rw [hS_len]; omega
          rw [List.getElem_append_right hSi, List.getElem_take, φ.getElem_wordBlock]
          have h1 := hval 0 1 (show 1 < L / x.length.gcd L from hm2) (i - S.length) hig'
          simp only [hc_eq, mul_zero, add_zero] at h1
          have hfin : (⟨i, by omega⟩ : Fin L) =
              ⟨1 * g + (i - S.length), by rw [hS_len]; omega⟩ := by
            apply Fin.ext; dsimp only; rw [hS_len]; omega
          rw [hfin, h1]
      exact hsf [0] (List.isSquarefreeWord_singleton 0) (S ++ S)
        (by rw [φ.expandWord_singleton, ← List.take_append_drop (2 * g) (φ.wordBlock 0), ← hSS]
            exact (List.prefix_append _ _).isInfix)
        ⟨S, hS_ne, rfl⟩
    let seg : Fin 3 → List (Fin 3) := fun k ↦ S.map (· + k)
    have hseg_ne : ∀ k : Fin 3, seg k ≠ [] := fun k ↦
      List.ne_nil_of_length_pos (by simp [seg, hS_len, hg_pos])
    have hslice := slice_wordBlock_eq_seg hLgm φ c hval
    have htake2 : ∀ b : Fin 3, (φ.wordBlock b).take (2 * g) = seg b ++ seg (c + b) := fun b ↦ by
      rw [show (2 : ℕ) * g = (1 + 1) * g by omega, take_mul_succ_seg _ 1 g, one_mul]
      have h0 := hslice b 0 (by omega)
      have h1 := hslice b 1 (by omega)
      have hf0 : Fin.ofNat 3 0 = 0 := rfl
      have hf1 : Fin.ofNat 3 1 = 1 := rfl
      rw [zero_mul, List.drop_zero, hf0, zero_mul, zero_add] at h0
      rw [one_mul, hf1, one_mul] at h1
      rw [h0, h1]
    have hfalse_join : ∀ (u₀ u₁ : Fin 3) (k₀ : ℕ) (Y : List (Fin 3)),
        u₀ ≠ u₁ → Y ≠ [] →
        (φ.wordBlock u₀).drop ((m - k₀) * g) = Y →
        (φ.wordBlock u₁).take (k₀ * g) = Y → False := by
      intro u₀ u₁ k₀ Y hu hY hsuf hpref
      have hexp : φ.expandWord [u₀, u₁] =
          (φ.wordBlock u₀).take ((m - k₀) * g) ++ (Y ++ Y) ++
            (φ.wordBlock u₁).drop (k₀ * g) := by
        rw [φ.expandWord_cons, φ.expandWord_singleton]
        conv_lhs =>
          rw [← List.take_append_drop ((m - k₀) * g) (φ.wordBlock u₀), hsuf,
            ← List.take_append_drop (k₀ * g) (φ.wordBlock u₁), hpref]
        simp only [List.append_assoc]
      exact hsf [u₀, u₁] (isSquarefreeWord_pair hu) (Y ++ Y)
        ⟨(φ.wordBlock u₀).take ((m - k₀) * g), (φ.wordBlock u₁).drop (k₀ * g), hexp.symm⟩
        ⟨Y, hY, rfl⟩
    rcases eq_or_lt_of_le hm2 with hm_eq | hm3
    · have hm2' : m = 2 := hm_eq.symm
      have hL2g : 2 * g = L := by rw [← hLgm, hm2', mul_comm]
      have hwb_eq : ∀ b : Fin 3, φ.wordBlock b = seg b ++ seg (c + b) := fun b ↦ by
        have h1 := htake2 b
        have htakeL : (φ.wordBlock b).take (2 * g) = φ.wordBlock b :=
          List.take_of_length_le (by rw [φ.length_wordBlock, hL2g])
        rwa [htakeL] at h1
      have hcc2 : c + c = 2 * c := (by decide : ∀ x : Fin 3, x + x = 2 * x) c
      have hexp : φ.expandWord [0, c] = seg 0 ++ (seg c ++ seg c) ++ seg (2 * c) := by
        rw [φ.expandWord_cons, φ.expandWord_singleton, hwb_eq 0, hwb_eq c, add_zero, hcc2]
        simp only [List.append_assoc]
      exact hsf [0, c] (isSquarefreeWord_pair hc0.symm) (seg c ++ seg c)
        ⟨seg 0, seg (2 * c), hexp.symm⟩ ⟨seg c, hseg_ne c, rfl⟩
    · have hm_ge3 : 3 ≤ m := by omega
      have htake3 : ∀ b : Fin 3,
          (φ.wordBlock b).take (3 * g) = seg b ++ seg (c + b) ++ seg (2 * c + b) := fun b ↦ by
        rw [show (3 : ℕ) * g = (2 + 1) * g by omega, take_mul_succ_seg _ 2 g, htake2 b]
        have h2 := hslice b 2 (by omega)
        have hf2 : Fin.ofNat 3 2 = 2 := rfl
        rw [hf2] at h2
        rw [h2]
      have hdrop2 : ∀ b : Fin 3, (φ.wordBlock b).drop ((m - 2) * g) =
          seg (Fin.ofNat 3 (m - 2) * c + b) ++
            seg (Fin.ofNat 3 (m - 1) * c + b) := fun b ↦ by
        rw [drop_sub_mul_seg hLgm (by omega) _ (φ.length_wordBlock b)]
        have hsplit : ((φ.wordBlock b).drop ((m - 2) * g)).take (2 * g) =
            ((φ.wordBlock b).drop ((m - 2) * g)).take g ++
              ((φ.wordBlock b).drop ((m - 1) * g)).take g := by
          conv_lhs =>
            rw [← List.take_append_drop g (((φ.wordBlock b).drop ((m - 2) * g)).take (2 * g)),
              List.take_take, Nat.min_eq_left (by omega), List.drop_take,
              show 2 * g - g = g by omega, List.drop_drop,
              show (m - 2) * g + g = (m - 1) * g by
                rw [← Nat.succ_mul, show (m - 2).succ = m - 1 by omega]]
        rw [hsplit, hslice b (m - 2) (by omega), hslice b (m - 1) (by omega)]
      have hdrop3 : ∀ b : Fin 3, (φ.wordBlock b).drop ((m - 3) * g) =
          seg (Fin.ofNat 3 (m - 3) * c + b) ++
            seg (Fin.ofNat 3 (m - 2) * c + b) ++
            seg (Fin.ofNat 3 (m - 1) * c + b) := fun b ↦ by
        rw [drop_sub_mul_seg hLgm (by omega) _ (φ.length_wordBlock b)]
        have hsplit : ((φ.wordBlock b).drop ((m - 3) * g)).take (3 * g) =
            ((φ.wordBlock b).drop ((m - 3) * g)).take g ++
              ((φ.wordBlock b).drop ((m - 2) * g)).take (2 * g) := by
          conv_lhs =>
            rw [← List.take_append_drop g (((φ.wordBlock b).drop ((m - 3) * g)).take (3 * g)),
              List.take_take, Nat.min_eq_left (by omega), List.drop_take,
              show 3 * g - g = 2 * g by omega, List.drop_drop,
              show (m - 3) * g + g = (m - 2) * g by
                rw [← Nat.succ_mul, show (m - 3).succ = m - 2 by omega]]
        rw [hsplit, hslice b (m - 3) (by omega),
          ← drop_sub_mul_seg hLgm (by omega) _ (φ.length_wordBlock b), hdrop2 b, List.append_assoc]
      have hofNat_succ : ∀ q : ℕ, Fin.ofNat 3 (q + 1) = Fin.ofNat 3 q + 1 := fun q ↦ by
        apply Fin.ext
        change (q + 1) % 3 = (q % 3 + 1 % 3) % 3
        rw [Nat.add_mod]
      let cm3 : Fin 3 := Fin.ofNat 3 (m - 3)
      let cm2 : Fin 3 := Fin.ofNat 3 (m - 2)
      let cm1 : Fin 3 := Fin.ofNat 3 (m - 1)
      let b : Fin 3 := -(cm3 * c)
      have hm2_cast : cm2 = cm3 + 1 := by
        change Fin.ofNat 3 (m - 2) = Fin.ofNat 3 (m - 3) + 1
        rw [show m - 2 = (m - 3) + 1 by omega, hofNat_succ]
      have hm1_cast : cm1 = cm3 + 2 := by
        change Fin.ofNat 3 (m - 1) = Fin.ofNat 3 (m - 3) + 2
        rw [show m - 1 = (m - 3) + 1 + 1 by omega, hofNat_succ, hofNat_succ, add_assoc]
        rfl
      have hcc2 : c + c = 2 * c := (by decide : ∀ x : Fin 3, x + x = 2 * x) c
      by_cases hb0 : b = 0
      · have h0_eq : cm3 * c = 0 := neg_eq_zero.mp hb0
        have hcm2_mul : cm2 * c + 0 = c := by
          rw [hm2_cast, add_mul, one_mul, h0_eq, zero_add, add_zero]
        have hcm1_mul : cm1 * c + 0 = 2 * c := by
          rw [hm1_cast, add_mul, h0_eq, zero_add, add_zero]
        have hd0 : (φ.wordBlock 0).drop ((m - 2) * g) = seg c ++ seg (2 * c) := by
          have hd0' := hdrop2 0
          change (φ.wordBlock 0).drop ((m - 2) * g) = seg (cm2 * c + 0) ++ seg (cm1 * c + 0) at hd0'
          rwa [hcm2_mul, hcm1_mul] at hd0'
        have ht0 : (φ.wordBlock c).take (2 * g) = seg c ++ seg (2 * c) := by
          have ht0' := htake2 c
          rwa [hcc2] at ht0'
        exact hfalse_join 0 c 2 (seg c ++ seg (2 * c)) hc0.symm
          (List.append_ne_nil_of_left_ne_nil (hseg_ne c) _) hd0 ht0
      · have hb_c3 : cm3 * c + b = 0 := add_neg_cancel _
        have hb_c2 : cm2 * c + b = c := by
          rw [hm2_cast]
          have h1 : (cm3 + 1) * c + b = cm3 * c + b + c := by
            rw [add_mul, one_mul, add_assoc, add_comm c b, ← add_assoc]
          rw [h1, hb_c3, zero_add]
        have hb_c1 : cm1 * c + b = 2 * c := by
          rw [hm1_cast]
          have h1 : (cm3 + 2) * c + b = cm3 * c + b + 2 * c := by
            rw [add_mul, add_assoc, add_comm (2 * c) b, ← add_assoc]
          rw [h1, hb_c3, zero_add]
        have hdb : (φ.wordBlock b).drop ((m - 3) * g) =
            seg 0 ++ seg c ++ seg (2 * c) := by
          have hdb' := hdrop3 b
          change (φ.wordBlock b).drop ((m - 3) * g) =
            seg (cm3 * c + b) ++ seg (cm2 * c + b) ++ seg (cm1 * c + b) at hdb'
          rwa [hb_c3, hb_c2, hb_c1] at hdb'
        have ht0 : (φ.wordBlock 0).take (3 * g) = seg 0 ++ seg c ++ seg (2 * c) := by
          have ht0' := htake3 0
          rwa [add_zero, add_zero] at ht0'
        exact hfalse_join b 0 3 (seg 0 ++ seg c ++ seg (2 * c)) hb0
          (List.append_ne_nil_of_right_ne_nil _ (hseg_ne (2 * c))) hdb ht0

private lemma weakSquare_getElem_first {α : Type*} (a : α) (x : List α)
    (hi : 0 < ([a] ++ x ++ x ++ [a]).length) :
    ([a] ++ x ++ x ++ [a])[0]'hi = a := by
  rfl

private lemma weakSquare_getElem_left {α : Type*} (a : α) (x : List α) {j : ℕ}
    (hj : j < x.length) (hi : 1 + j < ([a] ++ x ++ x ++ [a]).length) :
    ([a] ++ x ++ x ++ [a])[1 + j]'hi = x[j]'hj := by
  have hlen1 : ([a] ++ x).length = x.length + 1 := by simp
  have hcast : ([a] ++ x ++ x ++ [a])[1 + j]'hi =
      (([a] ++ x) ++ (x ++ [a]))[1 + j]'(by rw [List.append_assoc] at hi ⊢; exact hi) := by
    simp only [List.append_assoc]
  rw [hcast, List.getElem_append_left (by rw [hlen1]; omega),
    List.getElem_append_right (by simp)]
  simp

private lemma weakSquare_getElem_right {α : Type*} (a : α) (x : List α) {j : ℕ}
    (hj : j < x.length) (hi : 1 + x.length + j < ([a] ++ x ++ x ++ [a]).length) :
    ([a] ++ x ++ x ++ [a])[1 + x.length + j]'hi = x[j]'hj := by
  have hcast : ([a] ++ x ++ x ++ [a])[1 + x.length + j]'hi =
      (([a] ++ x) ++ (x ++ [a]))[1 + x.length + j]'(by
        rw [List.append_assoc] at hi ⊢; exact hi) := by
    simp only [List.append_assoc]
  have hle : ([a] ++ x).length ≤ 1 + x.length + j := by simp; omega
  have hsub : 1 + x.length + j - ([a] ++ x).length = j := by simp; omega
  rw [hcast, List.getElem_append_right hle]
  have hidx : (x ++ [a])[1 + x.length + j - ([a] ++ x).length]'(by simp; omega) =
      (x ++ [a])[j]'(by simp; omega) := by
    congr 1
  rw [hidx, List.getElem_append_left hj]

private lemma weakSquare_getElem_last {α : Type*} (a : α) (x : List α)
    (hi : 1 + 2 * x.length < ([a] ++ x ++ x ++ [a]).length) :
    ([a] ++ x ++ x ++ [a])[1 + 2 * x.length]'hi = a := by
  have hlen : ([a] ++ x ++ x).length = 1 + 2 * x.length := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [List.getElem_append_right (by rw [hlen])]
  have hidx : ([a])[1 + 2 * x.length - ([a] ++ x ++ x).length]'(by
        rw [hlen, Nat.sub_self]; simp) =
      ([a])[0]'(by simp) := by
    simp
  rw [hidx, List.getElem_singleton]

/-- If `φ` is cyclic and squarefree of positive rank `L`, then `φ.expandWord w` cannot contain a
weak square `[a] ++ x ++ x ++ [a]` whose interior length `x.length` is divisible by `L` while the
borders of `x` do not align with canonical fragment boundaries. -/
theorem lemma30 {L : ℕ} [NeZero L] (φ : TauCeti.UniformMorphism L (Fin 3))
    (hcyc : IsCyclic φ) (hsf : φ.IsSquarefree) (w : List (Fin 3))
    (pre post : List (Fin 3)) (a : Fin 3) (x : List (Fin 3))
    (hdiv : L ∣ x.length) (hnot : (pre.length + 1) % L ≠ 0) :
    φ.expandWord w ≠ pre ++ ([a] ++ x ++ x ++ [a]) ++ post := by
  intro hpp
  have hL_pos : 0 < L := NeZero.pos L
  obtain ⟨d, hd⟩ := hdiv
  set s := pre.length
  let k := (s + 1) / L
  let r := (s + 1) % L
  have hr_pos : 1 ≤ r := by omega
  have hr_lt : r < L := Nat.mod_lt _ hL_pos
  have hdiv_mod : L * k + r = s + 1 := Nat.div_add_mod (s + 1) L
  have hs_eq : s = L * k + (r - 1) := by omega
  have hlen_w : (φ.expandWord w).length = L * w.length := φ.length_expandWord w
  have hbound : s + 2 * (L * d) + 2 ≤ L * w.length := by
    have := congrArg List.length hpp
    simp only [List.length_append, List.length_singleton, hd, φ.length_expandWord] at this
    omega
  have hk2d_lt : k + 2 * d < w.length := by
    have : L * (k + 2 * d) < L * w.length := by
      rw [Nat.mul_add, show L * (2 * d) = 2 * (L * d) by ring]
      omega
    exact (Nat.mul_lt_mul_left hL_pos).mp this
  have hget_a1 : (φ.expandWord w)[s]'(by omega) = a := by
    simpa using getElem_of_eq_append hpp 0 (by simp)
  have hget_a2 : (φ.expandWord w)[s + 1 + 2 * (L * d)]'(by omega) = a := by
    have h := getElem_of_eq_append hpp (1 + 2 * (L * d))
      (by simp only [List.length_append, List.length_singleton, hd]; omega)
    have hidx : (φ.expandWord w)[s + (1 + 2 * (L * d))]'(by omega) =
        (φ.expandWord w)[s + 1 + 2 * (L * d)]'(by omega) := by congr 1; omega
    have hla : ([a] ++ x ++ x ++ [a])[1 + 2 * (L * d)]'(by
          simp only [List.length_append, List.length_singleton, hd]; omega) = a := by
      have hc : ([a] ++ x ++ x ++ [a])[1 + 2 * (L * d)]'(by
            simp only [List.length_append, List.length_singleton, hd]; omega) =
          ([a] ++ x ++ x ++ [a])[1 + 2 * x.length]'(by
            simp only [List.length_append, List.length_singleton, hd]; omega) := by
        congr 1; rw [hd]
      rw [hc, weakSquare_getElem_last]
    exact hidx.symm.trans (h.trans hla)
  have hlast_x : (φ.expandWord w)[s + 2 * (L * d)]'(by omega) = a := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simpa using hget_a1
    · have hkd_lt : k + d < w.length := by omega
      have hlen_x : 0 < x.length := by rw [hd]; exact Nat.mul_pos hL_pos (Nat.pos_of_ne_zero hd0)
      have hx0 : (φ.expandWord w)[s + 1]'(by omega) =
          (φ.expandWord w)[s + 1 + L * d]'(by omega) := by
        have h1 := getElem_of_eq_append hpp 1
          (by simp only [List.length_append, List.length_singleton, hd]; omega)
        have h2 := getElem_of_eq_append hpp (1 + L * d)
          (by simp only [List.length_append, List.length_singleton, hd]; omega)
        have hidx2 : (φ.expandWord w)[s + (1 + L * d)]'(by omega) =
            (φ.expandWord w)[s + 1 + L * d]'(by omega) := by congr 1; omega
        have hla : ([a] ++ x ++ x ++ [a])[1]'(by
              simp only [List.length_append, List.length_singleton, hd]; omega) = x[0]'hlen_x := by
          simpa using weakSquare_getElem_left a x hlen_x
            (by simp only [List.length_append, List.length_singleton, hd]; omega)
        have hlb : ([a] ++ x ++ x ++ [a])[1 + L * d]'(by
              simp only [List.length_append, List.length_singleton, hd]; omega) = x[0]'hlen_x := by
          have hc : ([a] ++ x ++ x ++ [a])[1 + L * d]'(by
                simp only [List.length_append, List.length_singleton, hd]; omega) =
              ([a] ++ x ++ x ++ [a])[1 + x.length + 0]'(by
                simp only [List.length_append, List.length_singleton, hd]; omega) := by
            congr 1; rw [hd, add_zero]
          rw [hc, weakSquare_getElem_right a x hlen_x]
        rw [h1, ← hidx2, h2, hla, hlb]
      have hsk_lt : k < w.length := by omega
      have hm1 : s + 1 < (φ.expandWord w).length := by omega
      have hm2 : s + 1 + L * d < (φ.expandWord w).length := by
        have : L * (k + d) < L * w.length := (Nat.mul_lt_mul_left hL_pos).mpr hkd_lt
        omega
      have heq_sd : s + 1 + L * d = L * (k + d) + r := by
        rw [← hdiv_mod, Nat.mul_add]; ring
      rw [getElem_expandWord_block φ w (q := k) hm1 hr_lt (by omega : s + 1 = L * k + r),
        getElem_expandWord_block φ w (q := k + d) hm2 hr_lt heq_sd] at hx0
      obtain ⟨b, _, hb_uniq⟩ := hcyc.unique_letter_at ⟨r, hr_lt⟩ (φ.block w[k] ⟨r, hr_lt⟩)
      have hwk : w[k] = w[k + d] := (hb_uniq w[k] rfl).trans (hb_uniq w[k + d] hx0.symm).symm
      have hm3 : s + L * d < (φ.expandWord w).length := by omega
      have hmid_a : (φ.expandWord w)[s + L * d]'(by omega) = a := by
        rw [getElem_expandWord_block φ w (q := k + d) hm3 (by omega : r - 1 < L)
          (by rw [hs_eq]; ring), ← hwk, ← hget_a1,
          getElem_expandWord_block φ w (q := k) (by omega) (by omega : r - 1 < L) hs_eq]
      have h1 := getElem_of_eq_append hpp (L * d)
        (by simp only [List.length_append, List.length_singleton, hd]; omega)
      have h2 := getElem_of_eq_append hpp (2 * (L * d))
        (by simp only [List.length_append, List.length_singleton, hd]; omega)
      have hlen_xm1 : L * d - 1 < x.length := by
        rw [hd]; exact Nat.sub_lt (Nat.mul_pos hL_pos (Nat.pos_of_ne_zero hd0)) Nat.one_pos
      have hla1 : ([a] ++ x ++ x ++ [a])[L * d]'(by
            simp only [List.length_append, List.length_singleton, hd]; omega) =
          x[L * d - 1]'hlen_xm1 := by
        have hc : ([a] ++ x ++ x ++ [a])[L * d]'(by
              simp only [List.length_append, List.length_singleton, hd]; omega) =
            ([a] ++ x ++ x ++ [a])[1 + (L * d - 1)]'(by
              simp only [List.length_append, List.length_singleton, hd]; omega) := by
          congr 1; omega
        rw [hc, weakSquare_getElem_left a x hlen_xm1]
      have hla2 : ([a] ++ x ++ x ++ [a])[2 * (L * d)]'(by
            simp only [List.length_append, List.length_singleton, hd]; omega) =
          x[L * d - 1]'hlen_xm1 := by
        have hc : ([a] ++ x ++ x ++ [a])[2 * (L * d)]'(by
              simp only [List.length_append, List.length_singleton, hd]; omega) =
            ([a] ++ x ++ x ++ [a])[1 + x.length + (L * d - 1)]'(by
              simp only [List.length_append, List.length_singleton, hd]; omega) := by
          congr 1; rw [hd]; omega
        rw [hc, weakSquare_getElem_right a x hlen_xm1]
      rw [hla1] at h1
      rw [hla2] at h2
      exact h2.trans (h1.symm.trans hmid_a)
  have hsq : ([a] ++ [a]) <:+: φ.wordBlock w[k + 2 * d] := by
    refine ⟨(φ.wordBlock w[k + 2 * d]).take (r - 1),
      (φ.wordBlock w[k + 2 * d]).drop (r + 1), ?_⟩
    have hlen_lhs : (((φ.wordBlock w[k + 2 * d]).take (r - 1) ++ ([a] ++ [a])) ++
        (φ.wordBlock w[k + 2 * d]).drop (r + 1)).length = L := by
      simp only [List.length_append, List.length_take, List.length_drop, φ.length_wordBlock,
        List.length_singleton]
      omega
    have hlen1 : ((φ.wordBlock w[k + 2 * d]).take (r - 1)).length = r - 1 :=
      List.length_take_of_le (by rw [φ.length_wordBlock]; omega)
    refine List.ext_getElem (by rw [hlen_lhs, φ.length_wordBlock]) fun i hi _ ↦ ?_
    have hlen_pre : ((φ.wordBlock w[k + 2 * d]).take (r - 1) ++ ([a] ++ [a])).length = r + 1 := by
      simp only [List.length_append, hlen1, List.length_singleton]; omega
    by_cases hi1 : i < r - 1
    · rw [List.getElem_append_left (by rw [hlen_pre]; omega),
        List.getElem_append_left (by rw [hlen1]; exact hi1), List.getElem_take]
    · rcases eq_or_lt_of_le (not_lt.mp hi1) with rfl | hi_gt
      · rw [List.getElem_append_left (by rw [hlen_pre]; omega),
          List.getElem_append_right (by rw [hlen1])]
        simp only [hlen1, Nat.sub_self, List.singleton_append, List.getElem_cons_zero]
        have hm_last : s + 2 * (L * d) < (φ.expandWord w).length := by omega
        rw [φ.getElem_wordBlock, ← hlast_x,
          getElem_expandWord_block φ w (q := k + 2 * d) hm_last (by omega : r - 1 < L)
            (by rw [hs_eq]; ring)]
      · rcases eq_or_lt_of_le (by omega : 1 ≤ i - (r - 1)) with h1 | hgt1
        · have hi_eq : i = r := by omega
          subst hi_eq
          rw [List.getElem_append_left (by rw [hlen_pre]; omega),
            List.getElem_append_right (by rw [hlen1]; omega)]
          simp only [hlen1, show r - (r - 1) = 1 by omega, List.singleton_append,
            List.getElem_cons_succ, List.getElem_cons_zero]
          have hm_a2 : s + 1 + 2 * (L * d) < (φ.expandWord w).length := by omega
          have heq_idx : s + 1 + 2 * (L * d) = L * (k + 2 * d) + r := by
            rw [← hdiv_mod, Nat.mul_add]; ring
          rw [φ.getElem_wordBlock, ← hget_a2,
            getElem_expandWord_block φ w (q := k + 2 * d) hm_a2 hr_lt heq_idx]
        · have hi_ge_pre :
              ((φ.wordBlock w[k + 2 * d]).take (r - 1) ++ ([a] ++ [a])).length ≤ i := by
            rw [hlen_pre]; omega
          rw [List.getElem_append_right hi_ge_pre, List.getElem_drop]
          congr 1
          rw [hlen_pre]; omega
  exact hsf [w[k + 2 * d]] (List.isSquarefreeWord_singleton _) ([a] ++ [a])
    (by rw [φ.expandWord_singleton]; exact hsq) ⟨[a], by simp, rfl⟩

/-- **Theorem 8**: Every cyclic squarefree uniform ternary morphism is weakly squarefree. -/
theorem theorem8_cyclic_squarefree_isWeaklySquarefree {L : ℕ}
    (φ : TauCeti.UniformMorphism L (Fin 3)) (hcyc : IsCyclic φ) (hsf : φ.IsSquarefree) :
    φ.IsWeaklySquarefree := by
  intro w hw
  rcases eq_or_ne L 0 with rfl | hL0
  · rw [List.length_eq_zero_iff.mp (by simp : (φ.expandWord w).length = 0)]
    exact List.isWeaklySquarefreeWord_nil
  · have : NeZero L := ⟨hL0⟩
    have hL_pos : 0 < L := NeZero.pos L
    by_contra hnot
    rw [List.isWeaklySquarefreeWord_iff] at hnot
    push Not at hnot
    obtain ⟨u, ⟨pre, post, hpp⟩, a, x, rfl⟩ := hnot
    have hpp' : φ.expandWord w = pre ++ ([a] ++ x ++ x ++ [a]) ++ post := by
      simpa only [List.append_assoc] using hpp.symm
    have hdiv : L ∣ x.length := by
      by_contra hndvd
      refine lemma29 φ hcyc hsf w hw x hndvd ⟨pre ++ [a], [a] ++ post, ?_⟩
      simpa only [List.append_assoc] using hpp
    by_cases hmod : (pre.length + 1) % L = 0
    · obtain ⟨d, hd⟩ := hdiv
      obtain ⟨k1, hk1⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hk1_pos : 1 ≤ k1 := by
        by_contra h0; rw [show k1 = 0 by omega, mul_zero] at hk1; omega
      let k := k1 - 1
      have hk_eq : pre.length + 1 = L * (k + 1) := by rw [hk1, show k + 1 = k1 by omega]
      have hlen_w : (φ.expandWord w).length = L * w.length := φ.length_expandWord w
      have hbound : pre.length + 2 * (L * d) + 2 ≤ L * w.length := by
        have := congrArg List.length hpp'
        simp only [List.length_append, List.length_singleton, hd, φ.length_expandWord] at this
        omega
      have hk_lt : k < w.length := by
        have : L * k < L * w.length := by rw [Nat.mul_succ] at hk_eq; omega
        exact (Nat.mul_lt_mul_left hL_pos).mp this
      have hk_end_lt : k + 1 + 2 * d < w.length := by
        have : L * (k + 1 + 2 * d) < L * w.length := by
          rw [Nat.mul_add, ← hk_eq, show L * (2 * d) = 2 * (L * d) by ring]
          omega
        exact (Nat.mul_lt_mul_left hL_pos).mp this
      have ha1 : (φ.expandWord w)[pre.length]'(by omega) = a := by
        have h := getElem_of_eq_append hpp' 0 (by simp)
        simpa using h
      have ha2 : (φ.expandWord w)[pre.length + 1 + 2 * (L * d)]'(by omega) = a := by
        have h := getElem_of_eq_append hpp' (1 + 2 * (L * d))
          (by simp only [List.length_append, List.length_singleton, hd]; omega)
        have hidx : (φ.expandWord w)[pre.length + (1 + 2 * (L * d))]'(by omega) =
            (φ.expandWord w)[pre.length + 1 + 2 * (L * d)]'(by omega) := by congr 1; omega
        have hla : ([a] ++ x ++ x ++ [a])[1 + 2 * (L * d)]'(by
              simp only [List.length_append, List.length_singleton, hd]; omega) = a := by
          have hc : ([a] ++ x ++ x ++ [a])[1 + 2 * (L * d)]'(by
                simp only [List.length_append, List.length_singleton, hd]; omega) =
              ([a] ++ x ++ x ++ [a])[1 + 2 * x.length]'(by
                simp only [List.length_append, List.length_singleton, hd]; omega) := by
            congr 1; rw [hd]
          rw [hc, weakSquare_getElem_last]
        exact hidx.symm.trans (h.trans hla)
      have hfirst_k : φ.block w[k] 0 = a := by
        rw [lemma28 φ hcyc hsf w[k], ← ha1]
        symm
        exact getElem_expandWord_block φ w (q := k) (by omega) (Nat.sub_lt hL_pos Nat.one_pos)
          (by rw [Nat.mul_succ] at hk_eq; omega)
      have hfirst_end : φ.block w[k + 1 + 2 * d] 0 = a := by
        rw [← ha2]
        symm
        exact getElem_expandWord_block φ w (q := k + 1 + 2 * d) (by omega) hL_pos
          (by rw [hk_eq]; ring)
      have hwk_end : w[k] = w[k + 1 + 2 * d] := by
        obtain ⟨b, _, hb_uniq⟩ := hcyc.unique_letter_at 0 a
        exact (hb_uniq w[k] hfirst_k).trans (hb_uniq w[k + 1 + 2 * d] hfirst_end).symm
      have hmid : ∀ (j : ℕ) (hj : j < d),
          w[k + 1 + j]'(by omega) = w[k + 1 + d + j]'(by omega) := by
        intro j hj
        have hlt_j : k + 1 + j < w.length := by omega
        have hlt_dj : k + 1 + d + j < w.length := by omega
        have hb1 : pre.length + 1 + L * j < L * w.length := by
          have : L * (k + 1 + j) < L * w.length := (Nat.mul_lt_mul_left hL_pos).mpr hlt_j
          rw [Nat.mul_add, ← hk_eq] at this; exact this
        have hb2 : pre.length + 1 + L * (d + j) < L * w.length := by
          have : L * (k + 1 + d + j) < L * w.length := (Nat.mul_lt_mul_left hL_pos).mpr hlt_dj
          rw [Nat.mul_add, Nat.mul_add, ← hk_eq] at this
          calc
            pre.length + 1 + L * (d + j) = pre.length + 1 + (L * d + L * j) := by rw [Nat.mul_add]
            _ < L * w.length := by omega
        have hxj : (φ.expandWord w)[pre.length + 1 + L * j]'(by omega) =
            (φ.expandWord w)[pre.length + 1 + L * (d + j)]'(by omega) := by
          have hLd_lt : L * j < L * d := Nat.mul_lt_mul_of_pos_left hj hL_pos
          have hLdj_lt : L * (d + j) < L * (2 * d) := by
            rw [Nat.mul_add, Nat.mul_left_comm L 2 d, two_mul]
            exact Nat.add_lt_add_left hLd_lt (L * d)
          have hj_lt_2d : 1 + L * j < ([a] ++ x ++ x ++ [a]).length := by
            simp only [List.length_append, List.length_singleton, hd]; omega
          have hdj_lt_2d : 1 + L * (d + j) < ([a] ++ x ++ x ++ [a]).length := by
            rw [show L * (2 * d) = 2 * (L * d) by ring] at hLdj_lt
            simp only [List.length_append, List.length_singleton, hd]; omega
          have h1 := getElem_of_eq_append hpp' (1 + L * j) hj_lt_2d
          have h2 := getElem_of_eq_append hpp' (1 + L * (d + j)) hdj_lt_2d
          have hidx1 : (φ.expandWord w)[pre.length + (1 + L * j)]'(by omega) =
              (φ.expandWord w)[pre.length + 1 + L * j]'(by omega) := by congr 1; omega
          have hidx2 : (φ.expandWord w)[pre.length + (1 + L * (d + j))]'(by omega) =
              (φ.expandWord w)[pre.length + 1 + L * (d + j)]'(by omega) := by congr 1; omega
          have hlj : L * j < x.length := by rw [hd]; exact hLd_lt
          have hla1 : ([a] ++ x ++ x ++ [a])[1 + L * j]'hj_lt_2d = x[L * j]'hlj :=
            weakSquare_getElem_left a x hlj hj_lt_2d
          have hla2 : ([a] ++ x ++ x ++ [a])[1 + L * (d + j)]'hdj_lt_2d = x[L * j]'hlj := by
            have hc : ([a] ++ x ++ x ++ [a])[1 + L * (d + j)]'hdj_lt_2d =
                ([a] ++ x ++ x ++ [a])[1 + x.length + L * j]'(by
                  simp only [List.length_append, List.length_singleton, hd]; omega) := by
              congr 1; rw [hd, Nat.mul_add]; omega
            rw [hc, weakSquare_getElem_right a x hlj]
          rw [← hidx1, h1, hla1, ← hidx2, h2, hla2]
        rw [getElem_expandWord_block φ w (q := k + 1 + j) (by rw [hlen_w]; exact hb1) hL_pos
            (by rw [hk_eq]; ring),
          getElem_expandWord_block φ w (q := k + 1 + d + j) (by rw [hlen_w]; exact hb2) hL_pos
            (by rw [hk_eq]; ring)] at hxj
        obtain ⟨b, _, hb_uniq⟩ := hcyc.unique_letter_at 0 (φ.block w[k + 1 + j] 0)
        exact (hb_uniq _ rfl).trans (hb_uniq _ hxj.symm).symm
      let u_w := (w.drop (k + 1)).take d
      have huw_len : u_w.length = d := List.length_take_of_le (by rw [List.length_drop]; omega)
      have hws_w : ([w[k]] ++ u_w ++ u_w ++ [w[k]]) <:+: w := by
        refine ⟨w.take k, w.drop (k + 2 * d + 2), ?_⟩
        have hlen_lhs : ((w.take k ++ ([w[k]] ++ u_w ++ u_w ++ [w[k]])) ++
            w.drop (k + 2 * d + 2)).length = w.length := by
          simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton,
            huw_len]
          omega
        refine List.ext_getElem hlen_lhs fun i hi _ ↦ ?_
        have htake_k : (w.take k).length = k := List.length_take_of_le (le_of_lt hk_lt)
        have hmid_len : ([w[k]] ++ u_w ++ u_w ++ [w[k]]).length = 2 * d + 2 := by
          simp only [List.length_append, List.length_singleton, huw_len]; omega
        have hpre_len : (w.take k ++ ([w[k]] ++ u_w ++ u_w ++ [w[k]])).length = k + 2 * d + 2 := by
          rw [List.length_append, htake_k, hmid_len]; omega
        by_cases hik : i < k
        · rw [List.getElem_append_left (by rw [hpre_len]; omega),
            List.getElem_append_left (by rw [htake_k]; exact hik), List.getElem_take]
        · rcases eq_or_lt_of_le (not_lt.mp hik) with hik_eq | hi_gt
          · rw [List.getElem_append_left (by rw [hpre_len]; omega),
              List.getElem_append_right (by rw [htake_k]; omega)]
            have hidx0 : ([w[k]] ++ u_w ++ u_w ++ [w[k]])[i - (w.take k).length]'(by
                  rw [htake_k, hmid_len]; omega) =
                ([w[k]] ++ u_w ++ u_w ++ [w[k]])[0]'(by rw [hmid_len]; omega) := by
              congr 1; rw [htake_k, hik_eq, Nat.sub_self]
            rw [hidx0, weakSquare_getElem_first]
            simp only [hik_eq]
          · by_cases hid : i - k < 1 + d
            · rw [List.getElem_append_left (by rw [hpre_len]; omega),
                List.getElem_append_right (by rw [htake_k]; omega)]
              have hidx1 : ([w[k]] ++ u_w ++ u_w ++ [w[k]])[i - (w.take k).length]'(by
                    rw [htake_k, hmid_len]; omega) =
                  ([w[k]] ++ u_w ++ u_w ++ [w[k]])[1 + (i - k - 1)]'(by
                    rw [hmid_len]; omega) := by
                congr 1; rw [htake_k]; omega
              rw [hidx1, weakSquare_getElem_left w[k] u_w (by rw [huw_len]; omega),
                List.getElem_take, List.getElem_drop]
              simp [show k + 1 + (i - k - 1) = i by omega]
            · by_cases hi2d : i - k < 1 + 2 * d
              · rw [List.getElem_append_left (by rw [hpre_len]; omega),
                    List.getElem_append_right (by rw [htake_k]; omega)]
                have hidx2 : ([w[k]] ++ u_w ++ u_w ++ [w[k]])[i - (w.take k).length]'(by
                      rw [htake_k, hmid_len]; omega) =
                    ([w[k]] ++ u_w ++ u_w ++ [w[k]])[1 + u_w.length + (i - k - (1 + d))]'(by
                      rw [hmid_len, huw_len]; omega) := by
                  congr 1; rw [htake_k, huw_len]; omega
                rw [hidx2, weakSquare_getElem_right w[k] u_w (by rw [huw_len]; omega),
                  List.getElem_take, List.getElem_drop]
                have hm := hmid (i - k - (1 + d)) (by omega)
                have hri : k + 1 + d + (i - k - (1 + d)) = i := by omega
                have hL2 : w[k + 1 + d + (i - k - (1 + d))]'(by omega) = w[i] := by
                  congr 1
                exact hm.trans hL2
              · by_cases hi_last : i - k = 1 + 2 * d
                · rw [List.getElem_append_left (by rw [hpre_len]; omega),
                      List.getElem_append_right (by rw [htake_k]; omega)]
                  have hidx3 : ([w[k]] ++ u_w ++ u_w ++ [w[k]])[i - (w.take k).length]'(by
                        rw [htake_k, hmid_len]; omega) =
                      ([w[k]] ++ u_w ++ u_w ++ [w[k]])[1 + 2 * u_w.length]'(by
                        rw [hmid_len, huw_len]; omega) := by
                    congr 1; rw [htake_k, huw_len, hi_last]
                  rw [hidx3, weakSquare_getElem_last]
                  simp [show i = k + 1 + 2 * d by omega, hwk_end]
                · have hge_pre :
                      (w.take k ++ ([w[k]] ++ u_w ++ u_w ++ [w[k]])).length ≤ i := by
                    rw [hpre_len]; omega
                  rw [List.getElem_append_right hge_pre, List.getElem_drop]
                  congr 1
                  rw [hpre_len]; omega
      exact hw ([w[k]] ++ u_w ++ u_w ++ [w[k]]) hws_w ⟨w[k], u_w, rfl⟩
    · exact lemma30 φ hcyc hsf w pre post a x hdiv hmod hpp'

end Section8WeakSquarefreeness

end Papers.arxiv_1505_00019
