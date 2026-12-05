module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1512_08168.Defs
public import Papers.arxiv_1512_08168.NFAHWordGadgets

import Mathlib.Data.List.GetD

/-!
# H-Word Reconfiguration Two-Difference Gadget (`twoDiffNFA`)

Component NFA detecting `≥ 2` differing positions between consecutive length-`n` blocks,
together with trivial universal and empty NFAs (`univNFA`, `emptyNFA`).
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem nfa_mem_evalFrom_iff {α σ : Type} (M : NFA α σ) (S : Set σ) (w : List α) (q : σ) :
    q ∈ M.evalFrom S w ↔ ∃ s ∈ S, q ∈ M.evalFrom {s} w := by
  rw [NFA.evalFrom_eq_biUnion_singleton]
  simp only [Set.mem_iUnion, exists_prop]

private theorem nfa_mem_evalFrom_cons {α σ : Type} (M : NFA α σ) (q : σ) (a : α) (w : List α)
    (qf : σ) :
    qf ∈ M.evalFrom {q} (a :: w) ↔ ∃ mid ∈ M.step q a, qf ∈ M.evalFrom {mid} w := by
  rw [NFA.evalFrom_cons, nfa_mem_evalFrom_iff]
  simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left]

private theorem mul_add_eq_inj {a b m r₁ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (h : a * m + r₁ = b * m + r₂) : a = b ∧ r₁ = r₂ := by
  have ha : a = b := by
    rcases lt_trichotomy a b with hab | hab | hab
    · have : (a + 1) * m ≤ b * m := Nat.mul_le_mul_right m hab
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · exact hab
    · have : (b + 1) * m ≤ a * m := Nat.mul_le_mul_right m hab
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  subst ha; exact ⟨rfl, by omega⟩

/-! #### Component 5: Detecting `≥ 2` differences between consecutive length-`n` blocks -/

/-- State layout for `twoDiffNFA q n`:
- `0`: start (self-loop on all letters)
- `1`: acceptSink (self-loop on all letters)
- `waitB a d rem` (`a < q`, `d < n`, `rem < n`): `2 + ((a * n + d) * n + rem)`
- `waitA' a b d rem` (`a, b < q`, `d < n`, `rem < n`):
    `2 + q * n * n + (((a * q + b) * n + d) * n + rem)`
- `waitB' b rem` (`b < q`, `rem < n`):
    `2 + q * n * n + q * q * n * n + (b * n + rem)` -/
@[expose] def tdWaitB (n a d rem : ℕ) : ℕ :=
  2 + ((a * n + d) * n + rem)

/-- State index for waiting to verify the first changed symbol `a'` in `twoDiffNFA`. -/
@[expose] def tdWaitA' (q n a b d rem : ℕ) : ℕ :=
  2 + q * n * n + (((a * q + b) * n + d) * n + rem)

/-- State index for waiting to verify the second changed symbol `b'` in `twoDiffNFA`. -/
@[expose] def tdWaitB' (q n b rem : ℕ) : ℕ :=
  2 + q * n * n + q * q * n * n + (b * n + rem)

/-- Total state count of `twoDiffNFA q n`. -/
@[expose] def tdNumStates (q n : ℕ) : ℕ :=
  2 + q * n * n + q * q * n * n + q * n

/-- Polynomial-size NFA (for fixed `q`) detecting two positions `p < p + d` inside the same
length-`n` block that BOTH change `n + 1` steps later. -/
@[expose] def twoDiffNFA (q n : ℕ) : NFAInstance where
  alphaSize := q + 1
  numStates := tdNumStates q n
  start := [0]
  accept := [1]
  trans :=
    -- start self-loop & sink self-loop
    ((List.range (q + 1)).map fun c => (0, c, 0)) ++
    ((List.range (q + 1)).map fun c => (1, c, 1)) ++
    -- start --a--> waitB(a, d, d - 1) for 1 ≤ d < n
    ((List.range q).flatMap fun a =>
      ((List.range n).filter (fun d => decide (1 ≤ d))).map fun d =>
        (0, a, tdWaitB n a d (d - 1))) ++
    -- waitB countdown (non-# letters)
    ((List.range q).flatMap fun a =>
      ((List.range n).filter (fun d => decide (1 ≤ d))).flatMap fun d =>
        (List.range d).flatMap fun rem =>
          if rem == 0 then
            (List.range q).map fun b => (tdWaitB n a d 0, b, tdWaitA' q n a b d (n - d))
          else
            (List.range q).map fun c => (tdWaitB n a d rem, c, tdWaitB n a d (rem - 1))) ++
    -- waitA' countdown (any letter) and mismatch check at rem = 0
    ((List.range q).flatMap fun a =>
      (List.range q).flatMap fun b =>
        ((List.range n).filter (fun d => decide (1 ≤ d))).flatMap fun d =>
          (List.range (n - d + 1)).flatMap fun rem =>
            if rem == 0 then
              ((List.range q).filter (fun a' => decide (a' ≠ a))).map fun a' =>
                (tdWaitA' q n a b d 0, a', tdWaitB' q n b (d - 1))
            else
              (List.range (q + 1)).map fun c =>
                (tdWaitA' q n a b d rem, c, tdWaitA' q n a b d (rem - 1))) ++
    -- waitB' countdown (any letter) and mismatch check at rem = 0
    ((List.range q).flatMap fun b =>
      (List.range n).flatMap fun rem =>
        if rem == 0 then
          ((List.range q).filter (fun b' => decide (b' ≠ b))).map fun b' =>
            (tdWaitB' q n b 0, b', 1)
        else
          (List.range (q + 1)).map fun c =>
            (tdWaitB' q n b rem, c, tdWaitB' q n b (rem - 1)))

private theorem tdWaitB_lt {q n a d rem : ℕ} (ha : a < q) (hd : d < n) (hrem : rem < n) :
    tdWaitB n a d rem < 2 + q * n * n := by
  unfold tdWaitB
  have h1 : a * n + d < q * n := by
    have : (a + 1) * n ≤ q * n := Nat.mul_le_mul_right n ha
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : (a * n + d) * n + rem < q * n * n := by
    have : (a * n + d + 1) * n ≤ q * n * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  omega

private theorem tdWaitA'_lt {q n a b d rem : ℕ} (ha : a < q) (hb : b < q) (hd : d < n)
    (hrem : rem < n) :
    tdWaitA' q n a b d rem < 2 + q * n * n + q * q * n * n := by
  unfold tdWaitA'
  have h1 : a * q + b < q * q := by
    have : (a + 1) * q ≤ q * q := Nat.mul_le_mul_right q ha
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : (a * q + b) * n + d < q * q * n := by
    have : (a * q + b + 1) * n ≤ q * q * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h3 : ((a * q + b) * n + d) * n + rem < q * q * n * n := by
    have : ((a * q + b) * n + d + 1) * n ≤ q * q * n * n := Nat.mul_le_mul_right n h2
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  omega

theorem tdWaitB'_lt {q n b rem : ℕ} (hb : b < q) (hrem : rem < n) :
    tdWaitB' q n b rem < tdNumStates q n := by
  unfold tdWaitB' tdNumStates
  have h1 : b * n + rem < q * n := by
    have : (b + 1) * n ≤ q * n := Nat.mul_le_mul_right n hb
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  omega

private theorem tdWaitB_inj {n a₁ d₁ r₁ a₂ d₂ r₂ : ℕ}
    (hd₁ : d₁ < n) (hr₁ : r₁ < n) (hd₂ : d₂ < n) (hr₂ : r₂ < n)
    (h : tdWaitB n a₁ d₁ r₁ = tdWaitB n a₂ d₂ r₂) : a₁ = a₂ ∧ d₁ = d₂ ∧ r₁ = r₂ := by
  unfold tdWaitB at h
  have h0 : (a₁ * n + d₁) * n + r₁ = (a₂ * n + d₂) * n + r₂ := by omega
  obtain ⟨h1, rfl⟩ := mul_add_eq_inj hr₁ hr₂ h0
  obtain ⟨rfl, rfl⟩ := mul_add_eq_inj hd₁ hd₂ h1
  exact ⟨rfl, rfl, rfl⟩

private theorem tdWaitA'_inj {q n a₁ b₁ d₁ r₁ a₂ b₂ d₂ r₂ : ℕ}
    (hb₁ : b₁ < q) (hd₁ : d₁ < n) (hr₁ : r₁ < n)
    (hb₂ : b₂ < q) (hd₂ : d₂ < n) (hr₂ : r₂ < n)
    (h : tdWaitA' q n a₁ b₁ d₁ r₁ = tdWaitA' q n a₂ b₂ d₂ r₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ r₁ = r₂ := by
  unfold tdWaitA' at h
  have h0 : ((a₁ * q + b₁) * n + d₁) * n + r₁ = ((a₂ * q + b₂) * n + d₂) * n + r₂ := by omega
  obtain ⟨h1, rfl⟩ := mul_add_eq_inj hr₁ hr₂ h0
  obtain ⟨h2, rfl⟩ := mul_add_eq_inj hd₁ hd₂ h1
  obtain ⟨rfl, rfl⟩ := mul_add_eq_inj hb₁ hb₂ h2
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem tdWaitB'_inj {q n b₁ r₁ b₂ r₂ : ℕ} (hr₁ : r₁ < n) (hr₂ : r₂ < n)
    (h : tdWaitB' q n b₁ r₁ = tdWaitB' q n b₂ r₂) : b₁ = b₂ ∧ r₁ = r₂ := by
  unfold tdWaitB' at h
  exact mul_add_eq_inj hr₁ hr₂ (by omega)

/-- Exact language characterization of `twoDiffNFA q n`. -/
theorem twoDiffNFA_language (q n : ℕ) :
    (twoDiffNFA q n).language =
      {z : List (Fin (q + 1)) |
        ∃ (p d : ℕ) (_ : 1 ≤ d) (_ : d < n) (_ : p + n + 1 + d < z.length),
          (z[p]'(by omega)).val < q ∧
          (∀ (t : ℕ), 1 ≤ t → (_ : t < d) → (z[p + t]'(by omega)).val < q) ∧
          (z[p + d]'(by omega)).val < q ∧
          (z[p + n + 1]'(by omega)).val < q ∧
          (z[p + n + 1]'(by omega)).val ≠ (z[p]'(by omega)).val ∧
          (z[p + n + 1 + d]'(by omega)).val < q ∧
          (z[p + n + 1 + d]'(by omega)).val ≠ (z[p + d]'(by omega)).val} := by
  set N := twoDiffNFA q n
  have hNnum : N.numStates = tdNumStates q n := rfl
  have h1lt : 1 < N.numStates := by rw [hNnum]; unfold tdNumStates; omega
  have h0lt : 0 < N.numStates := by omega
  have hsink : ∀ u : List (Fin (q + 1)),
      ⟨1, h1lt⟩ ∈ N.toNFA.evalFrom {⟨1, h1lt⟩} u := by
    intro u
    induction u with
    | nil => exact Set.mem_singleton _
    | cons c u ih =>
      refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).mpr ⟨⟨1, h1lt⟩, ?_, ih⟩
      refine (N.mem_toNFA_step _ _ c).mpr ?_
      simp only [N, twoDiffNFA, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; right
      exact ⟨c.val, c.isLt, rfl⟩
  -- Characterize acceptance from `waitB'(b, rem)`.
  have hwaitB' : ∀ (rem : ℕ) (b : ℕ) (hb : b < q) (hrem : rem < n) (u : List (Fin (q + 1))),
      ⟨1, h1lt⟩ ∈ N.toNFA.evalFrom {⟨tdWaitB' q n b rem, hNnum.symm ▸ tdWaitB'_lt hb hrem⟩} u ↔
        ∃ hlen : rem < u.length, (u[rem]'hlen).val < q ∧ (u[rem]'hlen).val ≠ b := by
    intro rem
    induction rem with
    | zero =>
      intro b hb hrem u
      cases u with
      | nil =>
        change (⟨1, h1lt⟩ : Fin N.numStates) ∈ ({_} : Set (Fin N.numStates)) ↔ _
        simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_nil, not_lt_zero,
          IsEmpty.exists_iff, iff_false]
        unfold tdWaitB'; omega
      | cons c u =>
        refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).trans ?_
        have hst : ∀ s : Fin N.numStates,
            s ∈ N.toNFA.step ⟨tdWaitB' q n b 0, hNnum.symm ▸ tdWaitB'_lt hb hrem⟩ c ↔
              s.val = 1 ∧ c.val < q ∧ c.val ≠ b := by
          intro s
          refine (N.mem_toNFA_step _ s c).trans ?_
          simp only [N, twoDiffNFA, List.mem_append,
            List.mem_map, List.mem_range, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
            Prod.mk.injEq]
          constructor
          · rintro (((((⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) | ⟨_, _, _, _, h1, _, _⟩) |
              ⟨a0, ha0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
              ⟨a0, ha0, b0, hb0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
              ⟨b0, hb0, r0, hr0, hm⟩)
            · unfold tdWaitB' at h1; omega
            · unfold tdWaitB' at h1; omega
            · unfold tdWaitB' at h1; omega
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha0 hd0 (by omega : 0 < n)
                unfold tdWaitB' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha0 hd0 (by omega : r0 < n)
                unfold tdWaitB' at h1; omega
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitA'_lt ha0 hb0 hd0 (by omega : 0 < n)
                unfold tdWaitB' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitA'_lt ha0 hb0 hd0 (by omega : r0 < n)
                unfold tdWaitB' at h1; omega
            · split_ifs at hm with hr0z
              · simp only [beq_iff_eq] at hr0z; subst hr0z
                simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
                  Prod.mk.injEq] at hm
                obtain ⟨b', ⟨hb', hneb⟩, h1, h2, h3⟩ := hm
                obtain ⟨rfl, _⟩ := tdWaitB'_inj hr0 hrem h1
                exact ⟨h3.symm, h2 ▸ hb', h2 ▸ hneb⟩
              · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
                obtain ⟨_, _, h1, _, _⟩ := hm
                obtain ⟨_, hr0eq⟩ := tdWaitB'_inj hr0 hrem h1
                simp [hr0eq] at hr0z
          · rintro ⟨hs1, hcq, hne⟩
            right
            refine ⟨b, hb, 0, hrem, ?_⟩
            simp only [beq_self_eq_true, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq, Prod.mk.injEq]
            exact ⟨c.val, ⟨hcq, hne⟩, trivial, rfl, hs1.symm⟩
        constructor
        · rintro ⟨s, hs, _⟩
          obtain ⟨_, hcq, hne⟩ := (hst s).mp hs
          exact ⟨Nat.succ_pos _, hcq, hne⟩
        · rintro ⟨_, hcq, hne⟩
          exact ⟨⟨1, h1lt⟩, (hst _).mpr ⟨rfl, hcq, hne⟩, hsink u⟩
    | succ rem ih =>
      intro b hb hrem u
      cases u with
      | nil =>
        change (⟨1, h1lt⟩ : Fin N.numStates) ∈ ({_} : Set (Fin N.numStates)) ↔ _
        simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_nil, not_lt_zero,
          IsEmpty.exists_iff, iff_false]
        unfold tdWaitB'; omega
      | cons c u =>
        refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).trans ?_
        have hst : ∀ s : Fin N.numStates,
            s ∈ N.toNFA.step ⟨tdWaitB' q n b (rem + 1), hNnum.symm ▸ tdWaitB'_lt hb hrem⟩ c ↔
              s.val = tdWaitB' q n b rem := by
          intro s
          refine (N.mem_toNFA_step _ s c).trans ?_
          simp only [N, twoDiffNFA, List.mem_append,
            List.mem_map, List.mem_range, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
            Prod.mk.injEq]
          constructor
          · rintro (((((⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) | ⟨_, _, _, _, h1, _, _⟩) |
              ⟨a0, ha0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
              ⟨a0, ha0, b0, hb0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
              ⟨b0, hb0, r0, hr0, hm⟩)
            · unfold tdWaitB' at h1; omega
            · unfold tdWaitB' at h1; omega
            · unfold tdWaitB' at h1; omega
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha0 hd0 (by omega : 0 < n); unfold tdWaitB' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha0 hd0 (by omega : r0 < n); unfold tdWaitB' at h1; omega
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitA'_lt ha0 hb0 hd0 (by omega : 0 < n); unfold tdWaitB' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitA'_lt ha0 hb0 hd0 (by omega : r0 < n); unfold tdWaitB' at h1; omega
            · split_ifs at hm with hr0z
              · simp only [beq_iff_eq] at hr0z; subst hr0z
                simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
                  Prod.mk.injEq] at hm
                obtain ⟨_, _, h1, _, _⟩ := hm
                obtain ⟨_, hreq⟩ := tdWaitB'_inj hr0 hrem h1
                omega
              · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
                obtain ⟨_, _, h1, _, h3⟩ := hm
                obtain ⟨rfl, rfl⟩ := tdWaitB'_inj hr0 hrem h1
                simpa using h3.symm
          · intro hs
            right
            refine ⟨b, hb, rem + 1, hrem, ?_⟩
            have hnz : (rem + 1 == 0) = false := by simp
            simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range,
              Prod.mk.injEq, Nat.add_sub_cancel]
            exact ⟨c.val, c.isLt, trivial, rfl, hs.symm⟩
        constructor
        · rintro ⟨s, hs, hrest⟩
          have hseq : s = ⟨tdWaitB' q n b rem, hNnum.symm ▸ tdWaitB'_lt hb (by omega)⟩ :=
            Fin.ext ((hst s).mp hs)
          rw [hseq] at hrest
          obtain ⟨hlen, hlt, hne⟩ := (ih b hb (by omega) u).mp hrest
          exact ⟨Nat.succ_lt_succ hlen, hlt, hne⟩
        · rintro ⟨hlen, hlt, hne⟩
          refine ⟨⟨tdWaitB' q n b rem, hNnum.symm ▸ tdWaitB'_lt hb (by omega)⟩, (hst _).mpr rfl, ?_⟩
          exact (ih b hb (by omega) u).mpr ⟨Nat.lt_of_succ_lt_succ hlen, hlt, hne⟩
  -- Characterize acceptance from `waitA'(a, b, d, rem)`.
  have hwaitA' : ∀ (rem : ℕ) (a b d : ℕ) (ha : a < q) (hb : b < q) (hd1 : 1 ≤ d) (hd : d < n)
      (hrem : rem ≤ n - d) (u : List (Fin (q + 1))),
      ⟨1, h1lt⟩ ∈ N.toNFA.evalFrom
          {⟨tdWaitA' q n a b d rem,
            lt_of_lt_of_le (tdWaitA'_lt ha hb hd (by omega))
              (by rw [hNnum]; unfold tdNumStates; omega)⟩} u ↔
        ∃ hlen : rem + d < u.length,
          (u[rem]'(by omega)).val < q ∧ (u[rem]'(by omega)).val ≠ a ∧
          (u[rem + d]'hlen).val < q ∧ (u[rem + d]'hlen).val ≠ b := by
    intro rem
    induction rem with
    | zero =>
      intro a b d ha hb hd1 hd hrem u
      cases u with
      | nil =>
        change (⟨1, h1lt⟩ : Fin N.numStates) ∈ ({_} : Set (Fin N.numStates)) ↔ _
        simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_nil]
        constructor
        · intro h; unfold tdWaitA' at h; omega
        · rintro ⟨hlen, _⟩; omega
      | cons c u =>
        refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).trans ?_
        have hst : ∀ s : Fin N.numStates,
            s ∈ N.toNFA.step
              ⟨tdWaitA' q n a b d 0,
                lt_of_lt_of_le (tdWaitA'_lt ha hb hd (by omega))
                  (by rw [hNnum]; unfold tdNumStates; omega)⟩
              c ↔ s.val = tdWaitB' q n b (d - 1) ∧ c.val < q ∧ c.val ≠ a := by
          intro s
          refine (N.mem_toNFA_step _ s c).trans ?_
          simp only [N, twoDiffNFA, List.mem_append,
            List.mem_map, List.mem_range, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
            Prod.mk.injEq]
          constructor
          · rintro (((((⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) | ⟨_, _, _, _, h1, _, _⟩) |
              ⟨a0, ha0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
              ⟨a0, ha0, b0, hb0, d0, ⟨hd0, hd01⟩, r0, hr0, hm⟩) |
              ⟨b0, hb0, r0, hr0, hm⟩)
            · unfold tdWaitA' at h1; omega
            · unfold tdWaitA' at h1; omega
            · unfold tdWaitA' at h1; omega
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha0 hd0 (by omega : 0 < n); unfold tdWaitA' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha0 hd0 (by omega : r0 < n); unfold tdWaitA' at h1; omega
            · split_ifs at hm with hr0z
              · simp only [beq_iff_eq] at hr0z; subst hr0z
                simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
                  Prod.mk.injEq] at hm
                obtain ⟨a', ⟨ha', hnea⟩, h1, h2, h3⟩ := hm
                obtain ⟨rfl, rfl, rfl, _⟩ := tdWaitA'_inj hb0 hd0 (by omega) hb hd (by omega) h1
                exact ⟨h3.symm, h2 ▸ ha', h2 ▸ hnea⟩
              · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
                obtain ⟨_, _, h1, _, _⟩ := hm
                obtain ⟨_, _, _, hr0eq⟩ := tdWaitA'_inj hb0 hd0 (by omega) hb hd (by omega) h1
                simp [hr0eq] at hr0z
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitA'_lt ha hb hd (by omega : 0 < n); unfold tdWaitB' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitA'_lt ha hb hd (by omega : 0 < n); unfold tdWaitB' at h1; omega
          · rintro ⟨hs, hcq, hne⟩
            left; right
            refine ⟨a, ha, b, hb, d, ⟨hd, hd1⟩, 0, by omega, ?_⟩
            simp only [beq_self_eq_true, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq, Prod.mk.injEq]
            exact ⟨c.val, ⟨hcq, hne⟩, trivial, rfl, hs.symm⟩
        constructor
        · rintro ⟨s, hs, hrest⟩
          obtain ⟨hsval, hcq, hne⟩ := (hst s).mp hs
          have hseq : s = ⟨tdWaitB' q n b (d - 1), hNnum.symm ▸ tdWaitB'_lt hb (by omega)⟩ :=
            Fin.ext hsval
          rw [hseq] at hrest
          obtain ⟨hlen, hblt, hbne⟩ := (hwaitB' (d - 1) b hb (by omega) u).mp hrest
          refine ⟨by simp; omega, hcq, hne, ?_, ?_⟩
          · have hd_eq : 0 + d = (d - 1) + 1 := by omega
            simp only [hd_eq, List.getElem_cons_succ]; exact hblt
          · have hd_eq : 0 + d = (d - 1) + 1 := by omega
            simp only [hd_eq, List.getElem_cons_succ]; exact hbne
        · rintro ⟨hlen, hcq, hne, hblt, hbne⟩
          refine ⟨⟨tdWaitB' q n b (d - 1), hNnum.symm ▸ tdWaitB'_lt hb (by omega)⟩,
            (hst _).mpr ⟨rfl, hcq, hne⟩, ?_⟩
          refine (hwaitB' (d - 1) b hb (by omega) u).mpr ⟨by simp at hlen; omega, ?_, ?_⟩
          · have : (c :: u)[0 + d]'hlen = u[d - 1]'(by simp at hlen; omega) := by
              cases d with
              | zero => omega
              | succ d' => simp
            rwa [← this]
          · have : (c :: u)[0 + d]'hlen = u[d - 1]'(by simp at hlen; omega) := by
              cases d with
              | zero => omega
              | succ d' => simp
            rwa [← this]
    | succ rem ih =>
      intro a b d ha hb hd1 hd hrem u
      cases u with
      | nil =>
        change (⟨1, h1lt⟩ : Fin N.numStates) ∈ ({_} : Set (Fin N.numStates)) ↔ _
        simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_nil]
        constructor
        · intro h; unfold tdWaitA' at h; omega
        · rintro ⟨hlen, _⟩; omega
      | cons c u =>
        refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).trans ?_
        have hst : ∀ s : Fin N.numStates,
            s ∈ N.toNFA.step
              ⟨tdWaitA' q n a b d (rem + 1),
                lt_of_lt_of_le (tdWaitA'_lt ha hb hd (by omega))
                  (by rw [hNnum]; unfold tdNumStates; omega)⟩
              c ↔ s.val = tdWaitA' q n a b d rem := by
          intro s
          refine (N.mem_toNFA_step _ s c).trans ?_
          simp only [N, twoDiffNFA, List.mem_append,
            List.mem_map, List.mem_range, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
            Prod.mk.injEq]
          constructor
          · rintro (((((⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) | ⟨_, _, _, _, h1, _, _⟩) |
              ⟨a0, ha0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
              ⟨a0, ha0, b0, hb0, d0, ⟨hd0, hd01⟩, r0, hr0, hm⟩) |
              ⟨b0, hb0, r0, hr0, hm⟩)
            · unfold tdWaitA' at h1; omega
            · unfold tdWaitA' at h1; omega
            · unfold tdWaitA' at h1; omega
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha0 hd0 (by omega : 0 < n); unfold tdWaitA' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha0 hd0 (by omega : r0 < n); unfold tdWaitA' at h1; omega
            · split_ifs at hm with hr0z
              · simp only [beq_iff_eq] at hr0z; subst hr0z
                simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
                  Prod.mk.injEq] at hm
                obtain ⟨_, _, h1, _, _⟩ := hm
                obtain ⟨_, _, _, hreq⟩ := tdWaitA'_inj hb0 hd0 (by omega) hb hd (by omega) h1
                omega
              · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
                obtain ⟨_, _, h1, _, h3⟩ := hm
                obtain ⟨rfl, rfl, rfl, rfl⟩ := tdWaitA'_inj hb0 hd0 (by omega) hb hd (by omega) h1
                simpa using h3.symm
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitA'_lt ha hb hd (by omega : rem + 1 < n); unfold tdWaitB' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitA'_lt ha hb hd (by omega : rem + 1 < n); unfold tdWaitB' at h1; omega
          · intro hs
            left; right
            refine ⟨a, ha, b, hb, d, ⟨hd, hd1⟩, rem + 1, by omega, ?_⟩
            have hnz : (rem + 1 == 0) = false := by simp
            simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range,
              Prod.mk.injEq, Nat.add_sub_cancel]
            exact ⟨c.val, c.isLt, trivial, rfl, hs.symm⟩
        constructor
        · rintro ⟨s, hs, hrest⟩
          have hseq : s = ⟨tdWaitA' q n a b d rem,
              lt_of_lt_of_le (tdWaitA'_lt ha hb hd (by omega))
                (by rw [hNnum]; unfold tdNumStates; omega)⟩ :=
            Fin.ext ((hst s).mp hs)
          rw [hseq] at hrest
          obtain ⟨hlen, h1, h2, h3, h4⟩ := (ih a b d ha hb hd1 hd (by omega) u).mp hrest
          refine ⟨by simp; omega, h1, h2, ?_, ?_⟩
          · simp only [Nat.add_right_comm _ 1, List.getElem_cons_succ]; exact h3
          · simp only [Nat.add_right_comm _ 1, List.getElem_cons_succ]; exact h4
        · rintro ⟨hlen, h1, h2, h3, h4⟩
          refine ⟨⟨tdWaitA' q n a b d rem,
              lt_of_lt_of_le (tdWaitA'_lt ha hb hd (by omega))
                (by rw [hNnum]; unfold tdNumStates; omega)⟩,
            (hst _).mpr rfl, ?_⟩
          refine (ih a b d ha hb hd1 hd (by omega) u).mpr ⟨by simp at hlen; omega, h1, h2, ?_, ?_⟩
          · simp only [Nat.add_right_comm _ 1, List.getElem_cons_succ] at h3; exact h3
          · simp only [Nat.add_right_comm _ 1, List.getElem_cons_succ] at h4; exact h4
  -- Characterize acceptance from `waitB(a, d, rem)`.
  have hwaitB : ∀ (rem : ℕ) (a d : ℕ) (ha : a < q) (hd1 : 1 ≤ d) (hd : d < n)
      (hrem : rem < d) (u : List (Fin (q + 1))),
      ⟨1, h1lt⟩ ∈ N.toNFA.evalFrom
          {⟨tdWaitB n a d rem,
            lt_of_lt_of_le (tdWaitB_lt ha hd (by omega))
              (by rw [hNnum]; unfold tdNumStates; omega)⟩} u ↔
        ∃ hlen : rem + n + 1 < u.length,
          (∀ (t : ℕ) (_ : t < rem), (u[t]'(by omega)).val < q) ∧
          (u[rem]'(by omega)).val < q ∧
          (u[rem + (n + 1 - d)]'(by omega)).val < q ∧
          (u[rem + (n + 1 - d)]'(by omega)).val ≠ a ∧
          (u[rem + n + 1]'hlen).val < q ∧
          (u[rem + n + 1]'hlen).val ≠ (u[rem]'(by omega)).val := by
    intro rem
    induction rem with
    | zero =>
      intro a d ha hd1 hd hrem u
      cases u with
      | nil =>
        change (⟨1, h1lt⟩ : Fin N.numStates) ∈ ({_} : Set (Fin N.numStates)) ↔ _
        simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_nil]
        constructor
        · intro h; unfold tdWaitB at h; omega
        · rintro ⟨hlen, _⟩; omega
      | cons c u =>
        refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).trans ?_
        have hst : ∀ s : Fin N.numStates,
            s ∈ N.toNFA.step
              ⟨tdWaitB n a d 0,
                lt_of_lt_of_le (tdWaitB_lt ha hd (by omega))
                  (by rw [hNnum]; unfold tdNumStates; omega)⟩
              c ↔ c.val < q ∧ s.val = tdWaitA' q n a c.val d (n - d) := by
          intro s
          refine (N.mem_toNFA_step _ s c).trans ?_
          simp only [N, twoDiffNFA, List.mem_append,
            List.mem_map, List.mem_range, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
            Prod.mk.injEq]
          constructor
          · rintro (((((⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) | ⟨_, _, _, _, h1, _, _⟩) |
              ⟨a0, ha0, d0, ⟨hd0, hd01⟩, r0, hr0, hm⟩) |
              ⟨a0, ha0, b0, hb0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
              ⟨b0, hb0, r0, hr0, hm⟩)
            · unfold tdWaitB at h1; omega
            · unfold tdWaitB at h1; omega
            · unfold tdWaitB at h1; omega
            · split_ifs at hm with hr0z
              · simp only [beq_iff_eq] at hr0z; subst hr0z
                simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
                obtain ⟨b0, hb0, h1, h2, h3⟩ := hm
                obtain ⟨rfl, rfl, _⟩ := tdWaitB_inj hd0 (by omega) hd (by omega) h1
                exact ⟨h2 ▸ hb0, h2 ▸ h3.symm⟩
              · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
                obtain ⟨_, _, h1, _, _⟩ := hm
                obtain ⟨_, _, hr0eq⟩ := tdWaitB_inj hd0 (by omega) hd (by omega) h1
                simp [hr0eq] at hr0z
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha hd (by omega : 0 < n); unfold tdWaitA' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha hd (by omega : 0 < n); unfold tdWaitA' at h1; omega
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha hd (by omega : 0 < n); unfold tdWaitB' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha hd (by omega : 0 < n); unfold tdWaitB' at h1; omega
          · rintro ⟨hcq, hs⟩
            left; left; right
            refine ⟨a, ha, d, ⟨hd, hd1⟩, 0, hrem, ?_⟩
            simp only [beq_self_eq_true, ↓reduceIte, List.mem_map, List.mem_range, Prod.mk.injEq]
            exact ⟨c.val, hcq, trivial, rfl, hs.symm⟩
        constructor
        · rintro ⟨s, hs, hrest⟩
          obtain ⟨hcq, hsval⟩ := (hst s).mp hs
          have hseq : s = ⟨tdWaitA' q n a c.val d (n - d),
              lt_of_lt_of_le (tdWaitA'_lt ha hcq hd (by omega))
                (by rw [hNnum]; unfold tdNumStates; omega)⟩ :=
            Fin.ext hsval
          rw [hseq] at hrest
          obtain ⟨hlen, h1, h2, h3, h4⟩ :=
            (hwaitA' (n - d) a c.val d ha hcq hd1 hd le_rfl u).mp hrest
          have hlen' : 0 + n + 1 < (c :: u).length := by simp; omega
          have hidx1 : 0 + (n + 1 - d) = (n - d) + 1 := by omega
          have hidx2 : n - d + d = n := by omega
          refine ⟨hlen', fun t ht => absurd ht (Nat.not_lt_zero _), hcq, ?_, ?_, ?_, ?_⟩
          · simpa [hidx1] using h1
          · simpa [hidx1] using h2
          · simpa [hidx2] using h3
          · simpa [hidx2] using h4
        · rintro ⟨hlen, _, hcq, h1, h2, h3, h4⟩
          have hidx1 : 0 + (n + 1 - d) = (n - d) + 1 := by omega
          have hidx2 : n - d + d = n := by omega
          refine ⟨⟨tdWaitA' q n a c.val d (n - d),
              lt_of_lt_of_le (tdWaitA'_lt ha hcq hd (by omega))
                (by rw [hNnum]; unfold tdNumStates; omega)⟩,
            (hst _).mpr ⟨hcq, rfl⟩, ?_⟩
          refine (hwaitA' (n - d) a c.val d ha hcq hd1 hd le_rfl u).mpr ⟨by simp at hlen; omega,
            ?_, ?_, ?_, ?_⟩
          · simpa [hidx1] using h1
          · simpa [hidx1] using h2
          · simpa [hidx2] using h3
          · simpa [hidx2] using h4
    | succ rem ih =>
      intro a d ha hd1 hd hrem u
      cases u with
      | nil =>
        change (⟨1, h1lt⟩ : Fin N.numStates) ∈ ({_} : Set (Fin N.numStates)) ↔ _
        simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_nil]
        constructor
        · intro h; unfold tdWaitB at h; omega
        · rintro ⟨hlen, _⟩; omega
      | cons c u =>
        refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).trans ?_
        have hst : ∀ s : Fin N.numStates,
            s ∈ N.toNFA.step
              ⟨tdWaitB n a d (rem + 1),
                lt_of_lt_of_le (tdWaitB_lt ha hd (by omega))
                  (by rw [hNnum]; unfold tdNumStates; omega)⟩
              c ↔ c.val < q ∧ s.val = tdWaitB n a d rem := by
          intro s
          refine (N.mem_toNFA_step _ s c).trans ?_
          simp only [N, twoDiffNFA, List.mem_append,
            List.mem_map, List.mem_range, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
            Prod.mk.injEq]
          constructor
          · rintro (((((⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) | ⟨_, _, _, _, h1, _, _⟩) |
              ⟨a0, ha0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
              ⟨a0, ha0, b0, hb0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
              ⟨b0, hb0, r0, hr0, hm⟩)
            · unfold tdWaitB at h1; omega
            · unfold tdWaitB at h1; omega
            · unfold tdWaitB at h1; omega
            · split_ifs at hm with hr0z
              · simp only [beq_iff_eq] at hr0z; subst hr0z
                simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
                obtain ⟨_, _, h1, _, _⟩ := hm
                obtain ⟨_, _, hreq⟩ := tdWaitB_inj hd0 (by omega) hd (by omega) h1
                omega
              · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
                obtain ⟨c0, hc0, h1, h2, h3⟩ := hm
                obtain ⟨rfl, rfl, rfl⟩ := tdWaitB_inj hd0 (by omega) hd (by omega) h1
                exact ⟨h2 ▸ hc0, by simpa using h3.symm⟩
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha hd (by omega : rem + 1 < n); unfold tdWaitA' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha hd (by omega : rem + 1 < n); unfold tdWaitA' at h1; omega
            · split_ifs at hm <;> simp only [List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq, Prod.mk.injEq] at hm
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha hd (by omega : rem + 1 < n); unfold tdWaitB' at h1; omega
              · obtain ⟨_, _, h1, _, _⟩ := hm
                have := tdWaitB_lt ha hd (by omega : rem + 1 < n); unfold tdWaitB' at h1; omega
          · rintro ⟨hcq, hs⟩
            left; left; right
            refine ⟨a, ha, d, ⟨hd, hd1⟩, rem + 1, hrem, ?_⟩
            have hnz : (rem + 1 == 0) = false := by simp
            simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range,
              Prod.mk.injEq, Nat.add_sub_cancel]
            exact ⟨c.val, hcq, trivial, rfl, hs.symm⟩
        constructor
        · rintro ⟨s, hs, hrest⟩
          obtain ⟨hcq, hsval⟩ := (hst s).mp hs
          have hseq : s = ⟨tdWaitB n a d rem,
              lt_of_lt_of_le (tdWaitB_lt ha hd (by omega))
                (by rw [hNnum]; unfold tdNumStates; omega)⟩ :=
            Fin.ext hsval
          rw [hseq] at hrest
          obtain ⟨hlen, hall, h1, h2, h3, h4, h5⟩ := (ih a d ha hd1 hd (by omega) u).mp hrest
          refine ⟨by simp; omega, ?_, h1, ?_, ?_, ?_, ?_⟩
          · intro t ht
            cases t with
            | zero => exact hcq
            | succ t' => exact hall t' (by omega)
          · have he : rem + 1 + (n + 1 - d) = (rem + (n + 1 - d)) + 1 := by omega
            simp only [he, List.getElem_cons_succ]; exact h2
          · have he : rem + 1 + (n + 1 - d) = (rem + (n + 1 - d)) + 1 := by omega
            simp only [he, List.getElem_cons_succ]; exact h3
          · have he : rem + 1 + n + 1 = (rem + n + 1) + 1 := by omega
            simp only [he, List.getElem_cons_succ]; exact h4
          · have he : rem + 1 + n + 1 = (rem + n + 1) + 1 := by omega
            simp only [he, List.getElem_cons_succ]; exact h5
        · rintro ⟨hlen, hall, h1, h2, h3, h4, h5⟩
          have hcq : c.val < q := hall 0 (Nat.succ_pos _)
          refine ⟨⟨tdWaitB n a d rem,
              lt_of_lt_of_le (tdWaitB_lt ha hd (by omega))
                (by rw [hNnum]; unfold tdNumStates; omega)⟩,
            (hst _).mpr ⟨hcq, rfl⟩, ?_⟩
          refine (ih a d ha hd1 hd (by omega) u).mpr ⟨by simp at hlen; omega,
            fun t ht => hall (t + 1) (by omega), h1, ?_, ?_, ?_, ?_⟩
          · have he : rem + 1 + (n + 1 - d) = (rem + (n + 1 - d)) + 1 := by omega
            simp only [he, List.getElem_cons_succ] at h2; exact h2
          · have he : rem + 1 + (n + 1 - d) = (rem + (n + 1 - d)) + 1 := by omega
            simp only [he, List.getElem_cons_succ] at h3; exact h3
          · have he : rem + 1 + n + 1 = (rem + n + 1) + 1 := by omega
            simp only [he, List.getElem_cons_succ] at h4; exact h4
          · have he : rem + 1 + n + 1 = (rem + n + 1) + 1 := by omega
            simp only [he, List.getElem_cons_succ] at h5; exact h5
  -- Finally, characterize acceptance from `0` (`start`).
  have hfrom0 : ∀ u : List (Fin (q + 1)),
      ⟨1, h1lt⟩ ∈ N.toNFA.evalFrom {⟨0, h0lt⟩} u ↔
        ∃ (p d : ℕ) (_ : 1 ≤ d) (_ : d < n) (_ : p + n + 1 + d < u.length),
          (u[p]'(by omega)).val < q ∧
          (∀ (t : ℕ), 1 ≤ t → (_ : t < d) → (u[p + t]'(by omega)).val < q) ∧
          (u[p + d]'(by omega)).val < q ∧
          (u[p + n + 1]'(by omega)).val < q ∧
          (u[p + n + 1]'(by omega)).val ≠ (u[p]'(by omega)).val ∧
          (u[p + n + 1 + d]'(by omega)).val < q ∧
          (u[p + n + 1 + d]'(by omega)).val ≠ (u[p + d]'(by omega)).val := by
    intro u
    induction u with
    | nil =>
      change (⟨1, h1lt⟩ : Fin N.numStates) ∈ ({_} : Set (Fin N.numStates)) ↔ _
      simp only [Set.mem_singleton_iff, Fin.ext_iff, List.length_nil]
      constructor
      · intro h; omega
      · rintro ⟨_, _, _, _, hlen, _⟩; omega
    | cons c u ih =>
      refine (nfa_mem_evalFrom_cons N.toNFA _ c u _).trans ?_
      have hst0 : ∀ s : Fin N.numStates, s ∈ N.toNFA.step ⟨0, h0lt⟩ c ↔
          s.val = 0 ∨ (c.val < q ∧ ∃ d, 1 ≤ d ∧ d < n ∧ s.val = tdWaitB n c.val d (d - 1)) := by
        intro s
        refine (N.mem_toNFA_step _ s c).trans ?_
        simp only [N, twoDiffNFA, List.mem_append,
          List.mem_map, List.mem_range, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
          Prod.mk.injEq]
        constructor
        · rintro (((((⟨_, _, _, _, h3⟩ | ⟨_, _, h1, _, _⟩) | ⟨a0, ha0, d0, ⟨hd0, hd01⟩, _, h2,
          h3⟩) |
            ⟨a0, ha0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
            ⟨a0, ha0, b0, hb0, d0, ⟨hd0, _⟩, r0, hr0, hm⟩) |
            ⟨b0, hb0, r0, hr0, hm⟩)
          · exact Or.inl h3.symm
          · omega
          · exact Or.inr ⟨h2 ▸ ha0, d0, hd01, hd0, h2 ▸ h3.symm⟩
          · split_ifs at hm <;> simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
            · obtain ⟨_, _, h1, _, _⟩ := hm; unfold tdWaitB at h1; omega
            · obtain ⟨_, _, h1, _, _⟩ := hm; unfold tdWaitB at h1; omega
          · split_ifs at hm <;> simp only [List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq, Prod.mk.injEq] at hm
            · obtain ⟨_, _, h1, _, _⟩ := hm; unfold tdWaitA' at h1; omega
            · obtain ⟨_, _, h1, _, _⟩ := hm; unfold tdWaitA' at h1; omega
          · split_ifs at hm <;> simp only [List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq, Prod.mk.injEq] at hm
            · obtain ⟨_, _, h1, _, _⟩ := hm; unfold tdWaitB' at h1; omega
            · obtain ⟨_, _, h1, _, _⟩ := hm; unfold tdWaitB' at h1; omega
        · rintro (hs0 | ⟨hcq, d, hd1, hd, hs⟩)
          · left; left; left; left; left; exact ⟨c.val, c.isLt, trivial, rfl, hs0.symm⟩
          · left; left; left; right; exact ⟨c.val, hcq, d, ⟨hd, hd1⟩, trivial, rfl, hs.symm⟩
      constructor
      · rintro ⟨s, hs, hrest⟩
        rcases (hst0 s).mp hs with hs0 | ⟨hcq, d, hd1, hd, hsval⟩
        · have hseq : s = ⟨0, h0lt⟩ := Fin.ext hs0
          rw [hseq] at hrest
          obtain ⟨p, d, hd1, hd, hlen, h1, hall, h2, h3, h4, h5, h6⟩ := ih.mp hrest
          refine ⟨p + 1, d, hd1, hd, by simp; omega, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro t ht1 htd
            have := hall t ht1 htd
            have he : p + 1 + t = (p + t) + 1 := by omega
            simp only [he, List.getElem_cons_succ]; exact this
          · have he : p + 1 + d = (p + d) + 1 := by omega
            simp only [he, List.getElem_cons_succ]; exact h2
          · have he : p + 1 + n + 1 = (p + n + 1) + 1 := by omega
            simp only [he, List.getElem_cons_succ]; exact h3
          · have he : p + 1 + n + 1 = (p + n + 1) + 1 := by omega
            simp only [he, List.getElem_cons_succ]; exact h4
          · have he : p + 1 + n + 1 + d = (p + n + 1 + d) + 1 := by omega
            simp only [he, List.getElem_cons_succ]; exact h5
          · have he1 : p + 1 + n + 1 + d = (p + n + 1 + d) + 1 := by omega
            have he2 : p + 1 + d = (p + d) + 1 := by omega
            simp only [he1, he2, List.getElem_cons_succ]; exact h6
        · have hseq : s = ⟨tdWaitB n c.val d (d - 1),
              lt_of_lt_of_le (tdWaitB_lt hcq hd (by omega))
                (by rw [hNnum]; unfold tdNumStates; omega)⟩ :=
            Fin.ext hsval
          rw [hseq] at hrest
          obtain ⟨hlen, hall, h1, h2, h3, h4, h5⟩ :=
            (hwaitB (d - 1) c.val d hcq hd1 hd (by omega) u).mp hrest
          have hlen' : 0 + n + 1 + d < (c :: u).length := by simp; omega
          have hidx_d : 0 + d = (d - 1) + 1 := by omega
          have hidx_n1 : 0 + n + 1 = (d - 1 + (n + 1 - d)) + 1 := by omega
          have hidx_n1d : 0 + n + 1 + d = (d - 1 + n + 1) + 1 := by omega
          refine ⟨0, d, hd1, hd, hlen', hcq, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro t ht1 htd
            have ht' : 0 + t = (t - 1) + 1 := by omega
            simp only [ht', List.getElem_cons_succ]
            exact hall (t - 1) (by omega)
          · simp only [hidx_d, List.getElem_cons_succ]; exact h1
          · simp only [hidx_n1, List.getElem_cons_succ]; exact h2
          · simp only [hidx_n1, List.getElem_cons_succ, List.getElem_cons_zero]; exact h3
          · simp only [hidx_n1d, List.getElem_cons_succ]; exact h4
          · simp only [hidx_n1d, hidx_d, List.getElem_cons_succ]; exact h5
      · rintro ⟨p, d, hd1, hd, hlen, h1, hall, h2, h3, h4, h5, h6⟩
        cases p with
        | zero =>
          have hidx_d : 0 + d = (d - 1) + 1 := by omega
          have hidx_n1 : 0 + n + 1 = (d - 1 + (n + 1 - d)) + 1 := by omega
          have hidx_n1d : 0 + n + 1 + d = (d - 1 + n + 1) + 1 := by omega
          refine ⟨⟨tdWaitB n c.val d (d - 1),
              lt_of_lt_of_le (tdWaitB_lt h1 hd (by omega))
                (by rw [hNnum]; unfold tdNumStates; omega)⟩,
            (hst0 _).mpr (Or.inr ⟨h1, d, hd1, hd, rfl⟩), ?_⟩
          refine (hwaitB (d - 1) c.val d h1 hd1 hd (by omega) u).mpr
            ⟨by simp at hlen; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro t ht
            have := hall (t + 1) (Nat.succ_pos _) (by omega)
            have ht' : 0 + (t + 1) = t + 1 := Nat.zero_add _
            simp only [ht', List.getElem_cons_succ] at this
            exact this
          · simp only [hidx_d, List.getElem_cons_succ] at h2; exact h2
          · simp only [hidx_n1, List.getElem_cons_succ] at h3; exact h3
          · simp only [hidx_n1, List.getElem_cons_succ, List.getElem_cons_zero] at h4; exact h4
          · simp only [hidx_n1d, List.getElem_cons_succ] at h5; exact h5
          · simp only [hidx_n1d, hidx_d, List.getElem_cons_succ] at h6; exact h6
        | succ p' =>
          refine ⟨⟨0, h0lt⟩, (hst0 _).mpr (Or.inl rfl), ih.mpr
            ⟨p', d, hd1, hd, by simp at hlen; omega, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
          · intro t ht1 htd
            have := hall t ht1 htd
            have he : p' + 1 + t = (p' + t) + 1 := by omega
            simp only [he, List.getElem_cons_succ] at this; exact this
          · have he : p' + 1 + d = (p' + d) + 1 := by omega
            simp only [he, List.getElem_cons_succ] at h2; exact h2
          · have he : p' + 1 + n + 1 = (p' + n + 1) + 1 := by omega
            simp only [he, List.getElem_cons_succ] at h3; exact h3
          · have he : p' + 1 + n + 1 = (p' + n + 1) + 1 := by omega
            simp only [he, List.getElem_cons_succ] at h4; exact h4
          · have he : p' + 1 + n + 1 + d = (p' + n + 1 + d) + 1 := by omega
            simp only [he, List.getElem_cons_succ] at h5; exact h5
          · have he1 : p' + 1 + n + 1 + d = (p' + n + 1 + d) + 1 := by omega
            have he2 : p' + 1 + d = (p' + d) + 1 := by omega
            simp only [he1, he2, List.getElem_cons_succ] at h6; exact h6
  refine Set.ext fun (z : List (Fin (q + 1))) => ?_
  have hmem : (z : List (Fin N.alphaSize)) ∈ N.language ↔
      ∃ qf ∈ N.toNFA.accept, qf ∈ N.toNFA.evalFrom N.toNFA.start z :=
    (N.mem_language_iff z).trans (NFA.mem_accepts (M := N.toNFA) (x := z))
  refine hmem.trans ?_
  have hstep_start : (∃ qf ∈ N.toNFA.accept, qf ∈ N.toNFA.evalFrom N.toNFA.start z) ↔
      ⟨1, h1lt⟩ ∈ N.toNFA.evalFrom {⟨0, h0lt⟩} z := by
    constructor
    · rintro ⟨qf, hqfa, hqfe⟩
      have hqf_eq : qf = ⟨1, h1lt⟩ := by
        have hm := (N.mem_toNFA_accept qf).mp hqfa
        simp only [N, twoDiffNFA, List.mem_singleton] at hm
        exact Fin.ext hm
      obtain ⟨s0, hs0, hfe⟩ := (nfa_mem_evalFrom_iff N.toNFA N.toNFA.start z qf).mp hqfe
      have hs0_eq : s0 = ⟨0, h0lt⟩ := by
        have hm := (N.mem_toNFA_start s0).mp hs0
        simp only [N, twoDiffNFA, List.mem_singleton] at hm
        exact Fin.ext hm
      rwa [hqf_eq, hs0_eq] at hfe
    · intro h
      have h1a : (⟨1, h1lt⟩ : Fin N.numStates) ∈ N.toNFA.accept :=
        (N.mem_toNFA_accept _).mpr (by simp [N, twoDiffNFA])
      have h0s : (⟨0, h0lt⟩ : Fin N.numStates) ∈ N.toNFA.start :=
        (N.mem_toNFA_start _).mpr (by simp [N, twoDiffNFA])
      exact ⟨⟨1, h1lt⟩, h1a,
        (nfa_mem_evalFrom_iff N.toNFA N.toNFA.start z _).mpr ⟨⟨0, h0lt⟩, h0s, h⟩⟩
  exact hstep_start.trans (hfrom0 z)

/-- Universal 1-state NFA over `Fin a`. -/
@[expose] def univNFA (a : ℕ) : NFAInstance where
  alphaSize := a
  numStates := 1
  start := [0]
  accept := [0]
  trans := (List.range a).map fun c => (0, c, 0)

/-- `(univNFA a).language = Set.univ`. -/
theorem univNFA_language (a : ℕ) : (univNFA a).language = Set.univ := by
  set N := univNFA a
  have hNnum : N.numStates = 1 := rfl
  have h0lt : 0 < N.numStates := by rw [hNnum]; omega
  have heval : ∀ w : List (Fin a),
      ⟨0, h0lt⟩ ∈ N.toNFA.evalFrom {⟨0, h0lt⟩} w := by
    intro w
    induction w with
    | nil => exact Set.mem_singleton _
    | cons c w ih =>
      refine (nfa_mem_evalFrom_cons N.toNFA _ c w _).mpr ⟨⟨0, h0lt⟩, ?_, ih⟩
      refine (N.mem_toNFA_step _ _ c).mpr ?_
      simp only [N, univNFA, List.mem_map, List.mem_range, Prod.mk.injEq]
      exact ⟨c.val, c.isLt, trivial, rfl, trivial⟩
  refine Set.ext fun (w : List (Fin a)) => ?_
  have hmem : (w : List (Fin N.alphaSize)) ∈ N.language ↔
      ∃ qf ∈ N.toNFA.accept, qf ∈ N.toNFA.evalFrom N.toNFA.start w :=
    (N.mem_language_iff w).trans (NFA.mem_accepts (M := N.toNFA) (x := w))
  refine hmem.trans ⟨fun _ => Set.mem_univ w, fun _ => ?_⟩
  have h0a : (⟨0, h0lt⟩ : Fin N.numStates) ∈ N.toNFA.accept :=
    (N.mem_toNFA_accept _).mpr (by simp [N, univNFA])
  have h0s : (⟨0, h0lt⟩ : Fin N.numStates) ∈ N.toNFA.start :=
    (N.mem_toNFA_start _).mpr (by simp [N, univNFA])
  exact ⟨⟨0, h0lt⟩, h0a,
    (nfa_mem_evalFrom_iff N.toNFA N.toNFA.start w _).mpr ⟨⟨0, h0lt⟩, h0s, heval w⟩⟩

/-- Empty 0-state NFA over `Fin a`. -/
@[expose] def emptyNFA (a : ℕ) : NFAInstance where
  alphaSize := a
  numStates := 0
  start := []
  accept := []
  trans := []

/-- `(emptyNFA a).language = ∅`. -/
theorem emptyNFA_language (a : ℕ) : (emptyNFA a).language = ∅ := by
  set N := emptyNFA a
  refine Set.ext fun (w : List (Fin a)) => ?_
  have hmem : (w : List (Fin N.alphaSize)) ∈ N.language ↔
      ∃ qf ∈ N.toNFA.accept, qf ∈ N.toNFA.evalFrom N.toNFA.start w :=
    (N.mem_language_iff w).trans (NFA.mem_accepts (M := N.toNFA) (x := w))
  refine hmem.trans ⟨?_, fun h => h.elim⟩
  rintro ⟨q, _, _⟩
  exact Fin.elim0 q

end Papers.arxiv_1512_08168
