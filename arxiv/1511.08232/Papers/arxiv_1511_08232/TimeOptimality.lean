module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Wang, Carole Delporte-Gallet, Hugues
   Fauconnier, Rachid Guerraoui, Anne-Marie Kermarrec, "Beyond One Third Byzantine Failures",
   arXiv:1511.08232, https://arxiv.org/abs/1511.08232. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1511_08232.ResilienceBounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time Lower Bounds (Section 5: `sec-time`)

Formalizes the round-complexity lower bounds of Section 5 (`sec-time`) of Wang, Delporte-Gallet,
Fauconnier, Guerraoui, and Kermarrec, *"Beyond One Third Byzantine Failures"* (`arXiv:1511.08232`),
under standard Lean axioms:

* `Papers.arxiv_1511_08232.not_solvesBA_b_add_one_rounds`: **Theorem at `main.tex:908-970`** —
  Byzantine agreement in any `(n, m, d, b)`-system with `m, d > 0`, `n ≥ 2`, and `|V| ≥ 2` requires
  at least `b + 2` rounds (no `(b + 1)`-round algorithm exists, even for arbitrary
  process-dependent full-information algorithms).
* `Papers.arxiv_1511_08232.not_solvesBA_two_rounds_zero_byz`: **Lemma at `main.tex:974-1005`** —
  when `b = 0`, `m, d > 0`, and `max {2m + d, 2d + m} < n < 2m + 2d`, no `2`-round Byzantine
  agreement algorithm exists (matching the `2`-round `macroAlgLM2` upper bound for `n ≥ 2m + 2d`
  and the `3`-round `macroAlgLM3` upper bound for `n > max {2m + d, 2d + m}`).
-/

public section

namespace Papers.arxiv_1511_08232

open Finset

/-! ### Theorem 4 (`main.tex:908-970`): `b + 2` round lower bound for `m, d > 0` -/

section RoundLowerBound

private def baseVal {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | a :: rest => a.val * n ^ rest.length + baseVal rest

private def baseDigits (n : ℕ) (hn : 0 < n) : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | len + 1, x =>
      let q := x / n ^ len
      let r := x % n ^ len
      ⟨q % n, Nat.mod_lt _ hn⟩ :: baseDigits n hn len r

private lemma baseDigits_length (n : ℕ) (hn : 0 < n) :
    ∀ (len x : ℕ), (baseDigits n hn len x).length = len
  | 0, _ => rfl
  | len + 1, x => by simp [baseDigits, baseDigits_length n hn len]

private lemma baseVal_lt {n : ℕ} : ∀ (u : List (Fin n)), baseVal u < n ^ u.length
  | [] => by simp [baseVal]
  | a :: rest => by
    have hrest := baseVal_lt rest
    have ha : a.val + 1 ≤ n := a.isLt
    simp only [baseVal, List.length_cons, pow_succ']
    calc a.val * n ^ rest.length + baseVal rest
        < a.val * n ^ rest.length + n ^ rest.length := Nat.add_lt_add_left hrest _
      _ = (a.val + 1) * n ^ rest.length := by ring
      _ ≤ n * n ^ rest.length := Nat.mul_le_mul_right _ ha

private lemma baseVal_baseDigits (n : ℕ) (hn : 0 < n) :
    ∀ (len x : ℕ), x < n ^ len → baseVal (baseDigits n hn len x) = x
  | 0, x, hx => by simp at hx; simp [baseDigits, baseVal, hx]
  | len + 1, x, hx => by
    have hpow : 0 < n ^ len := Nat.pos_of_ne_zero (pow_ne_zero len (Nat.ne_of_gt hn))
    have hqlt : x / n ^ len < n := by
      rw [Nat.div_lt_iff_lt_mul hpow]
      simpa [pow_succ'] using hx
    have hrmod : x % n ^ len < n ^ len := Nat.mod_lt _ hpow
    simp only [baseDigits, baseVal, baseDigits_length n hn len]
    rw [Nat.mod_eq_of_lt hqlt, baseVal_baseDigits n hn len _ hrmod]
    have hdiv := Nat.div_add_mod x (n ^ len)
    linarith

private lemma baseVal_inj {n : ℕ} :
    ∀ {u v : List (Fin n)}, u.length = v.length → baseVal u = baseVal v → u = v
  | [], [], _, _ => rfl
  | a :: us, b :: vs, hlen, hval => by
    have hlen' : us.length = vs.length := by simpa using hlen
    have hu := baseVal_lt us
    have hv := baseVal_lt vs
    simp only [baseVal, hlen'] at hval
    have hab : a.val = b.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (a.val + 1) * n ^ vs.length ≤ b.val * n ^ vs.length :=
          Nat.mul_le_mul_right _ hlt
        rw [hlen'] at hu
        linarith
      · have h1 : (b.val + 1) * n ^ vs.length ≤ a.val * n ^ vs.length :=
          Nat.mul_le_mul_right _ hgt
        linarith
    have hab' : a = b := Fin.ext hab
    have htail : baseVal us = baseVal vs := by
      rw [hab] at hval
      omega
    exact congrArg₂ List.cons hab' (baseVal_inj hlen' htail)

private lemma baseVal_append {n : ℕ} :
    ∀ (u v : List (Fin n)), baseVal (u ++ v) = baseVal u * n ^ v.length + baseVal v
  | [], v => by simp [baseVal]
  | a :: us, v => by
    simp only [List.cons_append, baseVal, List.length_append, baseVal_append us v]
    rw [pow_add]
    ring

private def padMax (n : ℕ) (hn : 0 < n) (b : ℕ) (u : List (Fin n)) : List (Fin n) :=
  if u.length ≤ b then
    u ++ List.replicate (b - u.length) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  else
    u.take b

private lemma padMax_length (n : ℕ) (hn : 0 < n) (b : ℕ) (u : List (Fin n)) :
    (padMax n hn b u).length = b := by
  unfold padMax
  split_ifs with h
  · simp [h]
  · simp; omega

private lemma padMax_eq_self {n : ℕ} {hn : 0 < n} {b : ℕ} {u : List (Fin n)} (hu : u.length = b) :
    padMax n hn b u = u := by
  simp [padMax, hu]

private lemma padMax_append_of_le {n : ℕ} {hn : 0 < n} {b : ℕ} {u : List (Fin n)}
    (hu : b ≤ u.length) (q : Fin n) :
    padMax n hn b (u ++ [q]) = padMax n hn b u := by
  unfold padMax
  have h1 : ¬ (u ++ [q]).length ≤ b := by simp; omega
  rw [ite_eq_right h1]
  by_cases h2 : u.length ≤ b
  · have hEq : u.length = b := le_antisymm h2 hu
    simp [hEq]
  · rw [ite_eq_right h2, List.take_append_of_le_length hu]

private lemma baseVal_padMax_le {n : ℕ} {hn : 0 < n} {b : ℕ} {u : List (Fin n)}
    (hu : u.length < b) (q : Fin n) :
    baseVal (padMax n hn b (u ++ [q])) ≤ baseVal (padMax n hn b u) := by
  have h1 : u.length + 1 ≤ b := hu
  have h2 : u.length ≤ b := le_of_lt hu
  simp only [padMax, List.length_append, List.length_singleton, h1, h2, ↓reduceIte,
    baseVal_append, List.length_replicate]
  have hrem : b - u.length = (b - (u.length + 1)) + 1 := by omega
  rw [hrem, List.replicate_succ]
  simp only [baseVal, List.length_nil, pow_zero, mul_one, add_zero, pow_one, List.length_replicate]
  have hqle : q.val ≤ n - 1 := Nat.le_sub_one_of_lt q.isLt
  have hpow : n ^ (b - (u.length + 1) + 1) = n * n ^ (b - (u.length + 1)) := by
    rw [pow_succ']
  rw [hpow]
  have hmul : q.val * n ^ (b - (u.length + 1)) ≤ (n - 1) * n ^ (b - (u.length + 1)) :=
    Nat.mul_le_mul_right _ hqle
  have hbase : baseVal u * (n * n ^ (b - (u.length + 1))) =
      (baseVal u * n) * n ^ (b - (u.length + 1)) := by ring
  have hmul2 : (baseVal u * n + q.val) * n ^ (b - (u.length + 1)) =
      (baseVal u * n) * n ^ (b - (u.length + 1)) + q.val * n ^ (b - (u.length + 1)) := by ring
  rw [hbase, hmul2]
  omega

private lemma take_eq_of_baseVal_between {n : ℕ} {hn : 0 < n} {b x : ℕ}
    (hx : x < n ^ b) {u : List (Fin n)} (hu : u.length < b) (q : Fin n)
    (hlt : baseVal (padMax n hn b (u ++ [q])) < x)
    (hge : x ≤ baseVal (padMax n hn b u)) :
    u = (baseDigits n hn b x).take u.length := by
  set w := baseDigits n hn b x
  have hwlen : w.length = b := baseDigits_length n hn b x
  have hwval : baseVal w = x := baseVal_baseDigits n hn b x hx
  have htklen : (w.take u.length).length = u.length := by simp [hwlen, le_of_lt hu]
  have hdtlen : (w.drop u.length).length = b - u.length := by simp [hwlen]
  have hwsplit : x = baseVal (w.take u.length) * n ^ (b - u.length) +
      baseVal (w.drop u.length) := by
    calc x = baseVal w := hwval.symm
      _ = baseVal (w.take u.length ++ w.drop u.length) := by rw [List.take_append_drop]
      _ = baseVal (w.take u.length) * n ^ (w.drop u.length).length +
            baseVal (w.drop u.length) := baseVal_append _ _
      _ = baseVal (w.take u.length) * n ^ (b - u.length) +
            baseVal (w.drop u.length) := by rw [hdtlen]
  have hdrop_lt : baseVal (w.drop u.length) < n ^ (b - u.length) := by
    rw [← hdtlen]; exact baseVal_lt _
  have hpad_u : baseVal (padMax n hn b u) < (baseVal u + 1) * n ^ (b - u.length) := by
    simp only [padMax, le_of_lt hu, ↓reduceIte, baseVal_append, List.length_replicate]
    have hrep := baseVal_lt (List.replicate (b - u.length)
      (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n))
    simp only [List.length_replicate] at hrep
    linarith
  have hpad_uq : baseVal u * n ^ (b - u.length) ≤ baseVal (padMax n hn b (u ++ [q])) := by
    have h1 : u.length + 1 ≤ b := hu
    simp only [padMax, List.length_append, List.length_singleton, h1, ↓reduceIte,
      baseVal_append, List.length_replicate, pow_one]
    have hrem : b - u.length = 1 + (b - (u.length + 1)) := by omega
    rw [hrem, pow_add, pow_one]
    have hdist : (baseVal u * n + baseVal [q]) * n ^ (b - (u.length + 1)) =
        baseVal u * (n * n ^ (b - (u.length + 1))) +
        baseVal [q] * n ^ (b - (u.length + 1)) := by ring
    rw [hdist]
    omega
  have hEqVal : baseVal u = baseVal (w.take u.length) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have hm : (baseVal u + 1) * n ^ (b - u.length) ≤
          baseVal (w.take u.length) * n ^ (b - u.length) :=
        Nat.mul_le_mul_right _ h1
      omega
    · have hm : (baseVal (w.take u.length) + 1) * n ^ (b - u.length) ≤
          baseVal u * n ^ (b - u.length) :=
        Nat.mul_le_mul_right _ h2
      linarith
  exact baseVal_inj htklen.symm hEqVal

private lemma padMax_ne_of_notMem {n : ℕ} {hn : 0 < n} {b : ℕ} {w u : List (Fin n)}
    (hu : u.length < b) {p : Fin n} (hp : p ∉ w) :
    padMax n hn b (u ++ [p]) ≠ w := by
  intro hEq
  have h1 : u.length + 1 ≤ b := hu
  have hmem : p ∈ padMax n hn b (u ++ [p]) := by
    simp [padMax, h1]
  rw [hEq] at hmem
  exact hp hmem

private lemma lastProc_map {P Q : Type*} (f : P → Q) (p₀ : P) (u : List P) :
    lastProc (f p₀) (u.map f) = f (lastProc p₀ u) := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u' x _ => simp [List.map_append]

private lemma isScenarioWith_pullback {P Q V : Type*} {p₀ : P} {m d b k : ℕ} {B D : Finset Q}
    {σ : Scenario Q V} (e : P ≃ Q) (hσ : IsScenarioWith (e p₀) m d b k B D σ) :
    IsScenarioWith p₀ m d b k (B.map e.symm.toEmbedding) (D.map e.symm.toEmbedding)
      (fun u ↦ σ (u.map e)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxB hxD
    simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hxB hxD
    obtain ⟨y₁, hy₁, rfl⟩ := hxB
    obtain ⟨y₂, hy₂, hEq⟩ := hxD
    exact Finset.disjoint_left.mp hσ.disjoint hy₁ ((e.symm.injective hEq) ▸ hy₂)
  · simpa using hσ.card_B
  · simpa using hσ.card_D
  · intro u hu hxB hxD r
    have hxB' : lastProc (e p₀) (u.map e) ∉ B := by
      rw [lastProc_map]
      intro hmem
      exact hxB (Finset.mem_map.mpr ⟨e (lastProc p₀ u), hmem, by simp⟩)
    have hxD' : lastProc (e p₀) (u.map e) ∉ D := by
      rw [lastProc_map]
      intro hmem
      exact hxD (Finset.mem_map.mpr ⟨e (lastProc p₀ u), hmem, by simp⟩)
    simpa [List.map_append] using hσ.correct_honest (u.map e) (by simpa using hu) hxB' hxD' (e r)
  · intro p hpD l hl
    simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hpD
    obtain ⟨y, hyD, rfl⟩ := hpD
    obtain ⟨T, hT, hrel⟩ := hσ.partial_honest y hyD l hl
    refine ⟨T.map e.symm.toEmbedding, by simpa using hT, fun u hu hlast r hrT ↦ ?_⟩
    have hlast' : lastProc (e p₀) (u.map e) = y := by
      rw [lastProc_map, hlast, e.apply_symm_apply]
    have hrT' : e r ∉ T := fun hmem ↦
      hrT (Finset.mem_map.mpr ⟨e r, hmem, by simp⟩)
    simpa [List.map_append] using hrel (u.map e) (by simpa using hu) hlast' (e r) hrT'

private lemma solvesBA_fin_of_equiv {P Q V : Type*} {p₀ : P} {m d b k : ℕ} {F : Algorithm P V k}
    (e : P ≃ Q) (hsol : SolvesBA p₀ m d b k F) :
    ∃ F' : Algorithm Q V k, SolvesBA (e p₀) m d b k F' := by
  let F' : Algorithm Q V k := fun q v ↦
    F (e.symm q) fun u hu ↦ v (u.map e) (by simpa using hu)
  have hmem_map : ∀ (S : Finset Q) (q : Q), q ∉ S → e.symm q ∉ S.map e.symm.toEmbedding := by
    intro S q hq
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, not_exists, not_and]
    intro y hy hEq
    exact hq ((e.symm.injective hEq) ▸ hy)
  refine ⟨F', ?_, ?_⟩
  · intro σ B D hσ hp₀ q hqB
    have hσ₀ := isScenarioWith_pullback e hσ
    have hval := hsol.validity (fun u ↦ σ (u.map e)) _ _ hσ₀
      (by simpa using hmem_map B (e p₀) hp₀) (e.symm q) (hmem_map B q hqB)
    have hview : (fun u hu ↦ viewOf σ k q (u.map e) (by simpa using hu)) =
        viewOf (fun u ↦ σ (u.map e)) k (e.symm q) := by
      funext u hu; simp [viewOf_apply, List.map_append]
    simpa [F', hview] using hval
  · intro σ B D hσ q₁ hq₁ q₂ hq₂
    have hσ₀ := isScenarioWith_pullback e hσ
    have hagr := hsol.agreement (fun u ↦ σ (u.map e)) _ _ hσ₀
      (e.symm q₁) (hmem_map B q₁ hq₁) (e.symm q₂) (hmem_map B q₂ hq₂)
    have hview₁ : (fun u hu ↦ viewOf σ k q₁ (u.map e) (by simpa using hu)) =
        viewOf (fun u ↦ σ (u.map e)) k (e.symm q₁) := by
      funext u hu; simp [viewOf_apply, List.map_append]
    have hview₂ : (fun u hu ↦ viewOf σ k q₂ (u.map e) (by simpa using hu)) =
        viewOf (fun u ↦ σ (u.map e)) k (e.symm q₂) := by
      funext u hu; simp [viewOf_apply, List.map_append]
    simpa [F', hview₁, hview₂] using hagr

private lemma not_solvesBA_b_add_one_fin {V : Type*} [Nontrivial V] {n m d b : ℕ}
    (p₀ : Fin n) (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : 2 * b + 4 ≤ n)
    (F : Algorithm (Fin n) V (b + 1)) :
    ¬ SolvesBA p₀ m d b (b + 1) F := by
  intro hsol
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  have hn0 : 0 < n := by omega
  let τ : ℕ → Scenario (Fin n) V := fun x u ↦
    if baseVal (padMax n hn0 b u) < x then v₀ else v₁
  let Bset : ℕ → Finset (Fin n) := fun x ↦
    if x = 0 ∨ n ^ b ≤ x ∨ b = 0 then ∅
    else insert p₀ (baseDigits n hn0 b x).dropLast.toFinset
  have hBcard : ∀ x, (Bset x).card ≤ b := by
    intro x
    unfold Bset
    split_ifs with h
    · simp
    · push Not at h
      have h1 := Finset.card_insert_le p₀ (baseDigits n hn0 b x).dropLast.toFinset
      have h2 := List.toFinset_card_le (baseDigits n hn0 b x).dropLast
      have h3 : (baseDigits n hn0 b x).dropLast.length = b - 1 := by
        rw [List.length_dropLast, baseDigits_length]
      omega
  have hτ_admiss : ∀ x, IsScenarioWith p₀ m d b (b + 1) (Bset x) ∅ (τ x) := by
    intro x
    refine ⟨Finset.disjoint_empty_right _, hBcard x, by simp, ?_, fun _ h ↦ by simp at h⟩
    intro u hu hxB _ q
    by_cases hx0 : x = 0
    · simp [τ, hx0]
    · by_cases hxtop : n ^ b ≤ x
      · have hlt1 : baseVal (padMax n hn0 b (u ++ [q])) < x := by
          have := baseVal_lt (padMax n hn0 b (u ++ [q]))
          rw [padMax_length] at this
          omega
        have hlt2 : baseVal (padMax n hn0 b u) < x := by
          have := baseVal_lt (padMax n hn0 b u)
          rw [padMax_length] at this
          omega
        simp [τ, hlt1, hlt2]
      · push Not at hxtop
        by_cases hub : u.length < b
        · have hle := baseVal_padMax_le (hn := hn0) hub q
          by_cases hlt1 : baseVal (padMax n hn0 b u) < x
          · have hlt2 : baseVal (padMax n hn0 b (u ++ [q])) < x := lt_of_le_of_lt hle hlt1
            simp [τ, hlt1, hlt2]
          · by_cases hlt2 : baseVal (padMax n hn0 b (u ++ [q])) < x
            · exfalso
              have hge : x ≤ baseVal (padMax n hn0 b u) := not_lt.mp hlt1
              have hu_eq := take_eq_of_baseVal_between hxtop hub q hlt2 hge
              have hb0 : b ≠ 0 := by omega
              have hBdef : Bset x = insert p₀ (baseDigits n hn0 b x).dropLast.toFinset := by
                simp [Bset, hx0, not_le.mpr hxtop, hb0]
              rw [hBdef] at hxB
              cases u with
              | nil =>
                exact hxB (by simp)
              | cons a tl =>
                have hlen_pos : 1 ≤ (a :: tl).length := by simp
                have hlen_lt : (a :: tl).length < b := hub
                have hlast_mem : lastProc p₀ (a :: tl) ∈ (baseDigits n hn0 b x).dropLast := by
                  have hne_list : (a :: tl) ≠ [] := List.cons_ne_nil a tl
                  have hlast_eq : lastProc p₀ (a :: tl) = (a :: tl).getLast hne_list :=
                    lastProc_eq_getLast p₀ hne_list
                  rw [hlast_eq]
                  have hmem_take : (a :: tl).getLast hne_list ∈
                      (baseDigits n hn0 b x).take (a :: tl).length := by
                    rw [← hu_eq]
                    exact List.getLast_mem hne_list
                  have hsub_drop : (baseDigits n hn0 b x).take (a :: tl).length ⊆
                      (baseDigits n hn0 b x).dropLast := by
                    intro z hz
                    rw [List.dropLast_eq_take, baseDigits_length]
                    have hle' : (a :: tl).length ≤ b - 1 := by omega
                    have hsplit : (baseDigits n hn0 b x).take (b - 1) =
                        (baseDigits n hn0 b x).take (a :: tl).length ++
                        ((baseDigits n hn0 b x).drop (a :: tl).length).take
                          (b - 1 - (a :: tl).length) := by
                      rw [← List.take_add, Nat.add_sub_cancel' hle']
                    rw [hsplit]
                    exact List.mem_append_left _ hz
                  exact hsub_drop hmem_take
                exact hxB (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hlast_mem))
            · simp [τ, hlt1, hlt2]
        · have hge : b ≤ u.length := not_lt.mp hub
          simp [τ, padMax_append_of_le hge q]
  -- Induction along the bridge chain 0 ≤ x ≤ n ^ b.
  have hchain : ∀ x ≤ n ^ b, ∀ p ∉ Bset x, F p (viewOf (τ x) (b + 1) p) = v₁ := by
    intro x hxle
    induction x with
    | zero =>
      intro p _
      have hτ0 : τ 0 = fun _ ↦ v₁ := by funext u; simp [τ]
      have hval := hsol.validity (τ 0) ∅ ∅ (by simpa [Bset] using hτ_admiss 0)
        (by simp) p (by simp)
      simpa [hτ0] using hval
    | succ x ih =>
      have hxlt : x < n ^ b := by omega
      have hih := ih (le_of_lt hxlt)
      set w := baseDigits n hn0 b x
      have hwlen : w.length = b := baseDigits_length n hn0 b x
      have hwval : baseVal w = x := baseVal_baseDigits n hn0 b x hxlt
      set w' := if x + 1 < n ^ b then baseDigits n hn0 b (x + 1) else []
      have hw'len : w'.length ≤ b := by
        dsimp only [w']
        split_ifs
        · rw [baseDigits_length]
        · simp
      let bad : Finset (Fin n) := insert p₀ (w.toFinset ∪ w'.toFinset)
      have hbad_card : bad.card ≤ 2 * b + 1 := by
        dsimp only [bad]
        have h1 := Finset.card_insert_le p₀ (w.toFinset ∪ w'.toFinset)
        have h2 := Finset.card_union_le w.toFinset w'.toFinset
        have h3 := List.toFinset_card_le w
        have h4 := List.toFinset_card_le w'
        omega
      have hgood_card : 2 ≤ (Finset.univ \ bad).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ bad).card)
      have hp₁not : p₁ ∉ bad := (Finset.mem_sdiff.mp hp₁).2
      have hp₂not : p₂ ∉ bad := (Finset.mem_sdiff.mp hp₂).2
      have hp₁_not_B : p₁ ∉ Bset x := by
        intro hmem
        unfold Bset at hmem
        split_ifs at hmem with hc
        · simp at hmem
        · simp only [Finset.mem_insert, List.mem_toFinset] at hmem
          rcases hmem with rfl | hdrop
          · exact hp₁not (Finset.mem_insert_self _ _)
          · exact hp₁not (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (List.mem_toFinset.mpr (List.dropLast_subset _ hdrop))))
      have hp₂_not_Bsucc : p₂ ∉ Bset (x + 1) := by
        intro hmem
        by_cases hc : n ^ b ≤ x + 1 ∨ b = 0
        · simp [Bset, hc] at hmem
        · have hlt' : x + 1 < n ^ b := by omega
          have hmem' : p₂ ∈ insert p₀ (baseDigits n hn0 b (x + 1)).dropLast.toFinset := by
            simpa [Bset, hc] using hmem
          simp only [Finset.mem_insert, List.mem_toFinset] at hmem'
          rcases hmem' with rfl | hdrop
          · exact hp₂not (Finset.mem_insert_self _ _)
          · have hw'eq : w' = baseDigits n hn0 b (x + 1) := by simp [w', hlt']
            exact hp₂not (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (List.mem_toFinset.mpr (hw'eq ▸ List.dropLast_subset _ hdrop))))
      -- Bridge scenario μ flipping only w ++ [p₂] from v₁ to v₀.
      let Bμ : Finset (Fin n) := if b = 0 then ∅ else insert p₀ w.dropLast.toFinset
      let lastW : Fin n := lastProc p₀ w
      let Dμ : Finset (Fin n) := if lastW ∈ Bμ then ∅ else {lastW}
      let μ : Scenario (Fin n) V := fun u ↦ if u = w ++ [p₂] then v₀ else τ x u
      have hBμ_card : Bμ.card ≤ b := by
        dsimp only [Bμ]
        split_ifs with hb0
        · simp
        · have h1 := Finset.card_insert_le p₀ w.dropLast.toFinset
          have h2 := List.toFinset_card_le w.dropLast
          have h3 : w.dropLast.length = b - 1 := by rw [List.length_dropLast, hwlen]
          omega
      have hBset_sub_Bμ : Bset x ⊆ Bμ := by
        intro z hz
        unfold Bset at hz
        dsimp only [Bμ]
        split_ifs at hz with hc
        · simp at hz
        · push Not at hc
          simpa [hc.2.2] using hz
      have hμ_admiss : IsScenarioWith p₀ m d b (b + 1) Bμ Dμ μ := by
        refine ⟨?_, hBμ_card, ?_, ?_, ?_⟩
        · dsimp only [Dμ]
          split_ifs with h
          · exact Finset.disjoint_empty_right _
          · exact Finset.disjoint_singleton_right.mpr h
        · dsimp only [Dμ]
          split_ifs <;> simp [hm]
        · intro u hu hxB hxD q
          have hu_ne : u ≠ w ++ [p₂] := fun hEq ↦ by
            have := congrArg List.length hEq; simp [hwlen] at this; omega
          by_cases huq_eq : u ++ [q] = w ++ [p₂]
          · exfalso
            have huw : u = w := (List.append_inj huq_eq (by
              have := congrArg List.length huq_eq; simp [hwlen] at this; omega)).1
            subst huw
            have hlast_eq : lastProc p₀ w = lastW := rfl
            rw [hlast_eq] at hxB hxD
            simp only [Dμ, hxB, ↓reduceIte, Finset.mem_singleton] at hxD
            exact hxD trivial
          · simp only [μ, hu_ne, huq_eq, ↓reduceIte]
            exact (hτ_admiss x).correct_honest u hu
              (fun hmem ↦ hxB (hBset_sub_Bμ hmem)) (by simp) q
        · intro p hpD l hl
          refine ⟨{p₂}, by simp [hd], fun u hu hlast q hq ↦ ?_⟩
          have hqp₂ : q ≠ p₂ := by simpa using hq
          have hu_ne : u ≠ w ++ [p₂] := fun hEq ↦ by
            have := congrArg List.length hEq; simp [hwlen] at this; omega
          have huq_ne : u ++ [q] ≠ w ++ [p₂] := fun hEq ↦
            hqp₂ (List.append_inj_right' hEq rfl |> List.cons.inj |>.1)
          simp only [μ, hu_ne, huq_ne, ↓reduceIte]
          have hpBμ : p ∉ Bμ := by
            dsimp only [Dμ] at hpD
            split_ifs at hpD with h
            · simp at hpD
            · rwa [Finset.mem_singleton.mp hpD]
          exact (hτ_admiss x).correct_honest u (by omega)
            (fun hmem ↦ hpBμ (hlast ▸ hBset_sub_Bμ hmem)) (by simp) q
      have hp₁_not_Bμ : p₁ ∉ Bμ := by
        intro hmem
        dsimp only [Bμ] at hmem
        split_ifs at hmem with hb0
        · simp at hmem
        · simp only [Finset.mem_insert, List.mem_toFinset] at hmem
          rcases hmem with rfl | hdrop
          · exact hp₁not (Finset.mem_insert_self _ _)
          · exact hp₁not (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (List.mem_toFinset.mpr (List.dropLast_subset _ hdrop))))
      have hp₂_not_Bμ : p₂ ∉ Bμ := by
        intro hmem
        dsimp only [Bμ] at hmem
        split_ifs at hmem with hb0
        · simp at hmem
        · simp only [Finset.mem_insert, List.mem_toFinset] at hmem
          rcases hmem with rfl | hdrop
          · exact hp₂not (Finset.mem_insert_self _ _)
          · exact hp₂not (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (List.mem_toFinset.mpr (List.dropLast_subset _ hdrop))))
      have hview1 : viewOf μ (b + 1) p₁ = viewOf (τ x) (b + 1) p₁ := by
        funext u hu
        have hne_u : u ++ [p₁] ≠ w ++ [p₂] := fun hEq ↦
          hp₁₂ (List.append_inj_right' hEq rfl |> List.cons.inj |>.1)
        simp [viewOf_apply, μ, hne_u]
      have hview2 : viewOf μ (b + 1) p₂ = viewOf (τ (x + 1)) (b + 1) p₂ := by
        funext u hu
        rw [viewOf_apply, viewOf_apply]
        by_cases huw : u = w
        · subst huw
          have hpad : padMax n hn0 b (w ++ [p₂]) = w := by
            rw [padMax_append_of_le (le_of_eq hwlen.symm), padMax_eq_self hwlen]
          simp [μ, τ, hpad, hwval]
        · have hne_u : u ++ [p₂] ≠ w ++ [p₂] := fun hEq ↦
            huw (List.append_inj_left' hEq rfl)
          simp only [μ, hne_u, ↓reduceIte, τ]
          have hpad_ne : baseVal (padMax n hn0 b (u ++ [p₂])) ≠ x := by
            intro hEq
            have hpad_eq_w : padMax n hn0 b (u ++ [p₂]) = w :=
              baseVal_inj ((padMax_length n hn0 b _).trans hwlen.symm) (hEq.trans hwval.symm)
            by_cases hub : u.length < b
            · have hp₂_not_w : p₂ ∉ w := fun hmem ↦
                hp₂not (Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (List.mem_toFinset.mpr hmem)))
              exact padMax_ne_of_notMem hub hp₂_not_w hpad_eq_w
            · have hul : u.length = b := by omega
              rw [padMax_append_of_le (le_of_eq hul.symm), padMax_eq_self hul] at hpad_eq_w
              exact huw hpad_eq_w
          have hiff : baseVal (padMax n hn0 b (u ++ [p₂])) < x ↔
              baseVal (padMax n hn0 b (u ++ [p₂])) < x + 1 := by omega
          simp [hiff]
      have hstep1 : F p₁ (viewOf μ (b + 1) p₁) = v₁ := by
        rw [hview1]; exact hih p₁ hp₁_not_B
      have hstep2 : F p₂ (viewOf μ (b + 1) p₂) = v₁ := by
        rw [← hstep1]
        exact (hsol.agreement μ Bμ Dμ hμ_admiss p₁ hp₁_not_Bμ p₂ hp₂_not_Bμ).symm
      have hstep3 : F p₂ (viewOf (τ (x + 1)) (b + 1) p₂) = v₁ := by
        rwa [← hview2]
      intro p hp
      rw [← hstep3]
      exact hsol.agreement (τ (x + 1)) (Bset (x + 1)) ∅ (hτ_admiss (x + 1)) p hp p₂ hp₂_not_Bsucc
  -- Evaluate at x = n ^ b, where τ (n ^ b) is identically v₀.
  have hτtop : τ (n ^ b) = fun _ ↦ v₀ := by
    funext u
    have hlt := baseVal_lt (padMax n hn0 b u)
    rw [padMax_length] at hlt
    simp [τ, hlt]
  have hv₁ : F p₀ (viewOf (τ (n ^ b)) (b + 1) p₀) = v₁ :=
    hchain (n ^ b) le_rfl p₀ (by simp [Bset])
  have hv₀ : F p₀ (viewOf (τ (n ^ b)) (b + 1) p₀) = v₀ := by
    have hval := hsol.validity (τ (n ^ b)) ∅ ∅ (by simpa [Bset] using hτ_admiss (n ^ b))
      (by simp) p₀ (by simp)
    simpa [hτtop] using hval
  rw [hv₀] at hv₁
  exact hne hv₁

/-- **Theorem 4 (Section 5, `main.tex:908-970`)**: Byzantine agreement in any `(n, m, d, b)`-system
with `m, d ≥ 1`, `n ≥ 2`, and nontrivial value domain `V` requires at least `b + 2` rounds
(no `(b + 1)`-round algorithm exists). -/
theorem not_solvesBA_b_add_one_rounds {P V : Type*} [Fintype P] [Nontrivial V]
    {p₀ : P} {m d b : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ Fintype.card P)
    (F : Algorithm P V (b + 1)) :
    ¬ SolvesBA p₀ m d b (b + 1) F := by
  by_cases hsmall : Fintype.card P ≤ 2 * b + 3
  · exact not_solvesBA_of_le_two_m_add_d_add_two_b hm hd hn2 (by omega) F
  · intro hsol
    classical
    obtain ⟨e⟩ := (Fintype.truncEquivFin P).nonempty
    obtain ⟨F', hsol'⟩ := solvesBA_fin_of_equiv e hsol
    exact not_solvesBA_b_add_one_fin (e p₀) hm hd (by omega) F' hsol'

end RoundLowerBound

/-! ### Lemma 7 (`main.tex:974-1005`): 2-round impossibility for `b = 0` -/

section TwoRoundLowerBound

/-- **Lemma 7 (Section 5, `main.tex:974-1005`)**: if `m, d ≥ 1`, `max {2m + d, 2d + m} < n`,
`n < 2m + 2d`, and `|V| ≥ 2`, then no `2`-round Byzantine agreement algorithm exists for an
`(n, m, d, 0)`-system. -/
theorem not_solvesBA_two_rounds_zero_byz {P V : Type*} [Fintype P] [Nontrivial V]
    {p₀ : P} {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hlo : max (2 * m + d) (2 * d + m) < Fintype.card P)
    (hhi : Fintype.card P < 2 * m + 2 * d)
    (F : Algorithm P V 2) :
    ¬ SolvesBA p₀ m d 0 2 F := by
  classical
  intro hsol
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  -- Partition Finset.univ.erase p₀ into G (≤ m - 1), H (≤ m - 1), I (1..d), J (1..d).
  let L : List P := (Finset.univ.erase p₀).toList
  have hLnodup : L.Nodup := Finset.nodup_toList _
  have hLlen : L.length = Fintype.card P - 1 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
  have hLmem : ∀ x : P, x ∈ L ↔ x ≠ p₀ := fun x ↦ by simp [L]
  have hn3 : 3 ≤ Fintype.card P := by omega
  cases hL : L with
  | nil => rw [hL] at hLlen; simp at hLlen; omega
  | cons i₀ tl =>
    cases htl : tl with
    | nil => rw [hL, htl] at hLlen; simp at hLlen; omega
    | cons j₀ rest =>
      rw [hL, htl] at hLnodup hLlen hLmem
      have hi₀ne : i₀ ≠ p₀ := (hLmem i₀).mp (by simp)
      have hj₀ne : j₀ ≠ p₀ := (hLmem j₀).mp (by simp)
      have hij : i₀ ≠ j₀ := fun h ↦ (List.nodup_cons.mp hLnodup).1 (by simp [h])
      have hi₀_not_rest : i₀ ∉ rest := fun h ↦ (List.nodup_cons.mp hLnodup).1 (by simp [h])
      have hj₀_not_rest : j₀ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hLnodup).2).1
      have hp₀_not_rest : p₀ ∉ rest := fun hp ↦ (hLmem p₀).mp (by simp [hp]) rfl
      have hrest_nodup : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hLnodup).2).2
      let s₁ := rest.take (m - 1)
      let r₁ := rest.drop (m - 1)
      let s₂ := r₁.take (m - 1)
      let r₂ := r₁.drop (m - 1)
      let s₃ := r₂.take (d - 1)
      let s₄ := r₂.drop (d - 1)
      have hcat : rest = s₁ ++ (s₂ ++ (s₃ ++ s₄)) := by
        simp only [s₁, r₁, s₂, r₂, s₃, s₄, List.take_append_drop]
      have hnd1 : (s₁ ++ (s₂ ++ (s₃ ++ s₄))).Nodup := by rwa [← hcat]
      have hnd2 : (s₂ ++ (s₃ ++ s₄)).Nodup := (List.nodup_append.mp hnd1).2.1
      have hnd3 : (s₃ ++ s₄).Nodup := (List.nodup_append.mp hnd2).2.1
      have hs12 : ∀ x, x ∈ s₁ → x ∉ s₂ := fun x hx1 hx2 ↦
        (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx2]) rfl
      have hs13 : ∀ x, x ∈ s₁ → x ∉ s₃ := fun x hx1 hx3 ↦
        (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx3]) rfl
      have hs14 : ∀ x, x ∈ s₁ → x ∉ s₄ := fun x hx1 hx4 ↦
        (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx4]) rfl
      have hs23 : ∀ x, x ∈ s₂ → x ∉ s₃ := fun x hx2 hx3 ↦
        (List.nodup_append.mp hnd2).2.2 x hx2 x (by simp [hx3]) rfl
      have hs24 : ∀ x, x ∈ s₂ → x ∉ s₄ := fun x hx2 hx4 ↦
        (List.nodup_append.mp hnd2).2.2 x hx2 x (by simp [hx4]) rfl
      have hs34 : ∀ x, x ∈ s₃ → x ∉ s₄ := fun x hx3 hx4 ↦
        (List.nodup_append.mp hnd3).2.2 x hx3 x hx4 rfl
      have hp_not : p₀ ∉ s₁ ∧ p₀ ∉ s₂ ∧ p₀ ∉ s₃ ∧ p₀ ∉ s₄ := by
        have : p₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ s₄)) := by rwa [← hcat]
        simpa [not_or] using this
      have hi_not : i₀ ∉ s₁ ∧ i₀ ∉ s₂ ∧ i₀ ∉ s₃ ∧ i₀ ∉ s₄ := by
        have : i₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ s₄)) := by rwa [← hcat]
        simpa [not_or] using this
      have hj_not : j₀ ∉ s₁ ∧ j₀ ∉ s₂ ∧ j₀ ∉ s₃ ∧ j₀ ∉ s₄ := by
        have : j₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ s₄)) := by rwa [← hcat]
        simpa [not_or] using this
      let G : Finset P := s₁.toFinset
      let H : Finset P := s₂.toFinset
      let I : Finset P := insert i₀ s₃.toFinset
      let J : Finset P := insert j₀ s₄.toFinset
      have hp₀G : p₀ ∉ G := by simp [G, hp_not.1]
      have hp₀H : p₀ ∉ H := by simp [H, hp_not.2.1]
      have hp₀I : p₀ ∉ I := by simp [I, hi₀ne.symm, hp_not.2.2.1]
      have hp₀J : p₀ ∉ J := by simp [J, hj₀ne.symm, hp_not.2.2.2]
      have hi₀I : i₀ ∈ I := Finset.mem_insert_self _ _
      have hdisjGH : Disjoint G H := Finset.disjoint_left.mpr fun x h1 h2 ↦
        hs12 x (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
      have hdisjGI : Disjoint G I := Finset.disjoint_left.mpr fun x h1 h3 ↦ by
        simp only [G, I, Finset.mem_insert, List.mem_toFinset] at h1 h3
        rcases h3 with rfl | h3'
        · exact hi_not.1 h1
        · exact hs13 x h1 h3'
      have hdisjGJ : Disjoint G J := Finset.disjoint_left.mpr fun x h1 h4 ↦ by
        simp only [G, J, Finset.mem_insert, List.mem_toFinset] at h1 h4
        rcases h4 with rfl | h4'
        · exact hj_not.1 h1
        · exact hs14 x h1 h4'
      have hdisjHI : Disjoint H I := Finset.disjoint_left.mpr fun x h2 h3 ↦ by
        simp only [H, I, Finset.mem_insert, List.mem_toFinset] at h2 h3
        rcases h3 with rfl | h3'
        · exact hi_not.2.1 h2
        · exact hs23 x h2 h3'
      have hdisjHJ : Disjoint H J := Finset.disjoint_left.mpr fun x h2 h4 ↦ by
        simp only [H, J, Finset.mem_insert, List.mem_toFinset] at h2 h4
        rcases h4 with rfl | h4'
        · exact hj_not.2.1 h2
        · exact hs24 x h2 h4'
      have hdisjIJ : Disjoint I J := Finset.disjoint_left.mpr fun x h3 h4 ↦ by
        simp only [I, J, Finset.mem_insert, List.mem_toFinset] at h3 h4
        rcases h3 with rfl | h3' <;> rcases h4 with rfl | h4'
        · exact hij rfl
        · exact hi_not.2.2.2 h4'
        · exact hj_not.2.2.1 h3'
        · exact hs34 x h3' h4'
      have hcardG : (insert p₀ G).card ≤ m := by
        have h1 := Finset.card_insert_le p₀ G
        have h2 := List.toFinset_card_le s₁
        have h3 : s₁.length ≤ m - 1 := List.length_take_le _ _
        dsimp only [G] at h1 ⊢
        omega
      have hcardH : (insert p₀ H).card ≤ m := by
        have h1 := Finset.card_insert_le p₀ H
        have h2 := List.toFinset_card_le s₂
        have h3 : s₂.length ≤ m - 1 := List.length_take_le _ _
        dsimp only [H] at h1 ⊢
        omega
      have hcardI : I.card ≤ d := by
        dsimp only [I]
        have h1 := Finset.card_insert_le i₀ s₃.toFinset
        have h2 := List.toFinset_card_le s₃
        have h3 : s₃.length ≤ d - 1 := List.length_take_le _ _
        omega
      have hcardJ : J.card ≤ d := by
        dsimp only [J]
        have h1 := Finset.card_insert_le j₀ s₄.toFinset
        have h2 := List.toFinset_card_le s₄
        have h3 : s₄.length = rest.length - (m - 1) - (m - 1) - (d - 1) := by
          simp [s₄, r₂, r₁]; omega
        simp only [List.length_cons] at hLlen
        omega
      have hcover : ∀ x : P, x = p₀ ∨ x ∈ G ∨ x ∈ H ∨ x ∈ I ∨ x ∈ J := fun x ↦ by
        by_cases hxp : x = p₀
        · exact Or.inl hxp
        · have hxL : x ∈ i₀ :: j₀ :: rest := (hLmem x).mpr hxp
          rcases List.mem_cons.mp hxL with rfl | hx2
          · exact Or.inr (Or.inr (Or.inr (Or.inl hi₀I)))
          · rcases List.mem_cons.mp hx2 with rfl | hxr
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert_self _ _))))
            · rw [hcat] at hxr
              simp only [List.mem_append] at hxr
              rcases hxr with h1 | h2 | h3 | h4
              · exact Or.inr (Or.inl (List.mem_toFinset.mpr h1))
              · exact Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr h2)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl
                  (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h3)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr
                  (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h4)))))
      -- Define the two 2-round scenarios α (D = {p₀} ∪ G) and β (D = {p₀} ∪ H).
      let α : Scenario P V := fun u ↦
        match u with
        | [] => v₀
        | [q] => if q ∈ I then v₁ else v₀
        | [q₁, q₂] =>
            if q₁ ∈ insert p₀ G then
              if q₂ ∈ I then v₁ else (if q₁ ∈ I then v₁ else v₀)
            else
              if q₁ ∈ I then v₁ else v₀
        | _ => v₀
      let β : Scenario P V := fun u ↦
        match u with
        | [] => v₁
        | [q] => if q ∈ J then v₀ else v₁
        | [q₁, q₂] =>
            if q₁ ∈ H then
              if q₂ ∈ I then v₀ else (if q₁ ∈ J then v₀ else v₁)
            else
              if q₁ ∈ J then v₀ else v₁
        | _ => v₁
      have hα : IsScenarioWith p₀ m d 0 2 ∅ (insert p₀ G) α := by
        refine ⟨Finset.disjoint_empty_left _, by simp, hcardG, ?_, ?_⟩
        · intro u hu _ hxD q
          match u with
          | [] => exact absurd (Finset.mem_insert_self p₀ G) hxD
          | [q₁] =>
            have hq₁ : q₁ ∉ insert p₀ G := by simpa using hxD
            simp only [List.cons_append, List.nil_append, α, hq₁, ↓reduceIte]
          | _ :: _ :: _ => simp at hu; omega
        · intro p hpD l hl
          refine ⟨I, hcardI, fun u hu hlast q hqI ↦ ?_⟩
          match l with
          | 0 =>
            have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
            subst hu0
            simp [α, hqI]
          | 1 =>
            match u with
            | [q₁] =>
              have hq₁ : q₁ = p := hlast
              subst hq₁
              simp only [List.cons_append, List.nil_append, α, hpD, hqI, ↓reduceIte]
            | [] | _ :: _ :: _ => simp at hu
          | l + 2 => omega
      have hβ : IsScenarioWith p₀ m d 0 2 ∅ (insert p₀ H) β := by
        refine ⟨Finset.disjoint_empty_left _, by simp, hcardH, ?_, ?_⟩
        · intro u hu _ hxD q
          match u with
          | [] => exact absurd (Finset.mem_insert_self p₀ H) hxD
          | [q₁] =>
            have hq₁H : q₁ ∉ H := fun h ↦ hxD (Finset.mem_insert_of_mem h)
            simp [β, hq₁H]
          | _ :: _ :: _ => simp at hu; omega
        · intro p hpD l hl
          match l with
          | 0 =>
            refine ⟨J, hcardJ, fun u hu _ q hqJ ↦ ?_⟩
            have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
            subst hu0
            simp [β, hqJ]
          | 1 =>
            refine ⟨I, hcardI, fun u hu _ q hqI ↦ ?_⟩
            match u with
            | [q₁] => simp [β, hqI]
            | [] | _ :: _ :: _ => simp at hu
          | l + 2 => omega
      have hview : viewOf α 2 i₀ = viewOf β 2 i₀ := by
        funext u hu
        match u with
        | [] =>
          have hi₀nJ : i₀ ∉ J := Finset.disjoint_left.mp hdisjIJ hi₀I
          simp [viewOf_apply, α, β, hi₀I, hi₀nJ]
        | [q₁] =>
          rw [viewOf_apply, viewOf_apply]
          rcases hcover q₁ with rfl | hG | hH | hI | hJ
          · simp [α, β, hi₀I, hp₀H, hp₀J]
          · have h1 : q₁ ∉ H := Finset.disjoint_left.mp hdisjGH hG
            have h2 : q₁ ∉ J := Finset.disjoint_left.mp hdisjGJ hG
            simp [α, β, hG, hi₀I, h1, h2]
          · have h1 : q₁ ≠ p₀ := fun h ↦ hp₀H (h ▸ hH)
            have h2 : q₁ ∉ G := Finset.disjoint_right.mp hdisjGH hH
            have h3 : q₁ ∉ I := Finset.disjoint_left.mp hdisjHI hH
            simp [α, β, h1, h2, h3, hH, hi₀I]
          · have h1 : q₁ ≠ p₀ := fun h ↦ hp₀I (h ▸ hI)
            have h2 : q₁ ∉ G := Finset.disjoint_right.mp hdisjGI hI
            have h3 : q₁ ∉ H := Finset.disjoint_right.mp hdisjHI hI
            have h4 : q₁ ∉ J := Finset.disjoint_left.mp hdisjIJ hI
            simp [α, β, h1, h2, hI, h3, h4]
          · have h1 : q₁ ≠ p₀ := fun h ↦ hp₀J (h ▸ hJ)
            have h2 : q₁ ∉ G := Finset.disjoint_right.mp hdisjGJ hJ
            have h3 : q₁ ∉ I := Finset.disjoint_right.mp hdisjIJ hJ
            have h4 : q₁ ∉ H := Finset.disjoint_right.mp hdisjHJ hJ
            simp [α, β, h1, h2, h3, h4, hJ]
        | _ :: _ :: _ => simp at hu; omega
      have hv₀ : F i₀ (viewOf α 2 i₀) = v₀ :=
        hsol.validity α ∅ (insert p₀ G) hα (by simp) i₀ (by simp)
      have hv₁ : F i₀ (viewOf β 2 i₀) = v₁ :=
        hsol.validity β ∅ (insert p₀ H) hβ (by simp) i₀ (by simp)
      rw [hview, hv₁] at hv₀
      exact hne hv₀.symm

end TwoRoundLowerBound

end Papers.arxiv_1511_08232
