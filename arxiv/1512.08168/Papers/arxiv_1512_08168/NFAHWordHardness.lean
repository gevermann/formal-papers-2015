module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.Hardness
public import Papers.arxiv_1512_08168.Defs
public import Papers.arxiv_1512_08168.Hardness
public import Papers.arxiv_1512_08168.NFAUnivPSPACE
public import Papers.arxiv_1512_08168.NFAHWordGadgets
public import Papers.arxiv_1512_08168.NFAHWordTwoDiff

import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# PSPACE-Completeness of NFA Universality (`nfaUniversality_pspaceComplete`)

Assembles `hwordInvalidNFA`, proves its exact equivalence with `HWord` non-reachability and
polynomial-time computability, and establishes `PSPACEComplete encNFA NFAUniversality`.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Polynomial-size NFA accepting every string over `Fin (q + 1)` that is NOT a valid
`H`-word reconfiguration history from `x.source` to `x.target`. -/
def hwordInvalidNFA (q : ℕ) (H : Digraph (Fin q)) [DecidableRel H.Adj]
    (x : NCL.HWord.Instance q) : NFAInstance :=
  if decide (x.source.length ≠ x.target.length) then univNFA (q + 1)
  else if x.source.isEmpty then emptyNFA (q + 1)
  else
    let n := x.source.length
    ((goodFramingDFA q n).complement.toNFAInstance).union
      (((goodStartDFA q x.source).complement.toNFAInstance).union
        ((badEndNFA q x.target).union
          ((badEdgeNFA q H).union (twoDiffNFA q n))))

/-- Helper: indexing inside a well-framed history `# b_0 # b_1 # ... # b_m #`. -/
private theorem goodFraming_getElem {q n : ℕ} (bs : List (List (Fin q)))
    (hball : ∀ b ∈ bs, b.length = n) :
    let z : List (Fin (q + 1)) :=
      ⟨q, Nat.lt_succ_self q⟩ :: bs.flatMap fun b =>
        b.map (fun c => ⟨c.val, by omega⟩) ++ [⟨q, Nat.lt_succ_self q⟩]
    z.length = bs.length * (n + 1) + 1 ∧
    (∀ k (_ : k ≤ bs.length) {hlt : k * (n + 1) < z.length}, (z[k * (n + 1)]'hlt).val = q) ∧
    (∀ k (hk : k < bs.length) i (hi : i < n) {hlt : k * (n + 1) + 1 + i < z.length},
      (z[k * (n + 1) + 1 + i]'hlt).val =
        ((bs[k]'hk)[i]'(by rw [hball _ (List.getElem_mem hk)]; exact hi)).val) := by
  induction bs with
  | nil =>
    refine ⟨by simp, fun k hk hlt => ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; simp
  | cons b bs ih =>
    have hb : b.length = n := hball b List.mem_cons_self
    obtain ⟨hlen, hhash, hchar⟩ := ih (fun x hx => hball x (List.mem_cons_of_mem _ hx))
    have hflat : (b :: bs).flatMap (fun b =>
        b.map (fun c => (⟨c.val, by omega⟩ : Fin (q + 1))) ++ [⟨q, Nat.lt_succ_self q⟩]) =
        b.map (fun c => ⟨c.val, by omega⟩) ++
          (⟨q, Nat.lt_succ_self q⟩ :: bs.flatMap fun b =>
            b.map (fun c => ⟨c.val, by omega⟩) ++ [⟨q, Nat.lt_succ_self q⟩]) := by
      simp [List.flatMap_cons, List.append_assoc]
    have hlen' : ((⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) :: (b :: bs).flatMap fun b =>
        b.map (fun c => ⟨c.val, by omega⟩) ++ [⟨q, Nat.lt_succ_self q⟩]).length =
        (b :: bs).length * (n + 1) + 1 := by
      rw [hflat, List.length_cons, List.length_append, List.length_map, hb, hlen,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    refine ⟨hlen', ?_, ?_⟩
    · intro k hk hlt
      cases k with
      | zero => simp
      | succ k' =>
        have hlt_sub : (k' + 1) * (n + 1) - 1 <
            (b.map (fun c : Fin q => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
              ((⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) :: bs.flatMap fun b =>
                b.map (fun c : Fin q => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
                  [⟨q, Nat.lt_succ_self q⟩])).length := by
          have : 1 ≤ (k' + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [← hflat]
          rw [List.length_cons] at hlt
          omega
        have hstep :
            (((⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) :: (b :: bs).flatMap fun b =>
              b.map (fun c : Fin q => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
                [⟨q, Nat.lt_succ_self q⟩])[(k' + 1) * (n + 1)]'hlt).val =
            ((b.map (fun c : Fin q => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
              ((⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) :: bs.flatMap fun b =>
                b.map (fun c : Fin q => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
                  [⟨q, Nat.lt_succ_self q⟩]))[(k' + 1) * (n + 1) - 1]'hlt_sub).val := by
          simp only [hflat]
          congr 1
        rw [hstep]
        have hge : (b.map fun c => (⟨c.val, by omega⟩ : Fin (q + 1))).length ≤
            (k' + 1) * (n + 1) - 1 := by
          simp only [List.length_map, hb, Nat.add_mul, Nat.one_mul]; omega
        rw [List.getElem_append_right hge]
        have hsub : (k' + 1) * (n + 1) - 1 -
            (b.map fun c => (⟨c.val, by omega⟩ : Fin (q + 1))).length = k' * (n + 1) := by
          simp only [List.length_map, hb, Nat.add_mul, Nat.one_mul]; omega
        simp only [hsub]
        exact hhash k' (by simp at hk; omega)
    · intro k hk i hi hlt
      cases k with
      | zero =>
        have he : 0 * (n + 1) + 1 + i = i + 1 := by omega
        simp only [he, hflat, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [hb, hi])]
        simp
      | succ k' =>
        have he : (k' + 1) * (n + 1) + 1 + i = ((k' + 1) * (n + 1) + i) + 1 := by omega
        simp only [he, hflat, List.getElem_cons_succ]
        have hge : (b.map fun c => (⟨c.val, by omega⟩ : Fin (q + 1))).length ≤
            (k' + 1) * (n + 1) + i := by
          simp only [List.length_map, hb, Nat.add_mul, Nat.one_mul]; omega
        rw [List.getElem_append_right hge]
        have hsub : (k' + 1) * (n + 1) + i -
            (b.map fun c => (⟨c.val, by omega⟩ : Fin (q + 1))).length = k' * (n + 1) + 1 + i := by
          simp only [List.length_map, hb, Nat.add_mul, Nat.one_mul]; omega
        simp only [hsub]
        exact hchar k' (by simp at hk; omega) i hi

/-- `hwordInvalidNFA q H x` is universal iff `x ∉ NCL.HWord.language H`. -/
theorem hwordInvalidNFA_mem_iff (q : ℕ) (H : Digraph (Fin q)) [DecidableRel H.Adj]
    (x : NCL.HWord.Instance q) :
    hwordInvalidNFA q H x ∈ NFAUniversality ↔ x ∉ NCL.HWord.language H := by
  rw [mem_nfaUniversality_iff]
  by_cases hlen : x.source.length ≠ x.target.length
  · have hN : hwordInvalidNFA q H x = univNFA (q + 1) := by simp [hwordInvalidNFA, hlen]
    rw [hN, univNFA_language]
    simp only [true_iff]
    rintro ⟨t, ht, _, _⟩
    have := congrArg List.length ht
    simp only [List.length_ofFn] at this
    exact hlen this
  · push Not at hlen
    by_cases hemp : x.source.isEmpty
    · have hN : hwordInvalidNFA q H x = emptyNFA (q + 1) := by simp [hwordInvalidNFA, hlen, hemp]
      rw [hN, emptyNFA_language]
      have hs : x.source = [] := List.isEmpty_iff.mp hemp
      have ht : x.target = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hs]; rfl)
      have hs0 : x.source.length = 0 := by simp [hs]
      have hin : x ∈ NCL.HWord.language H := by
        refine ⟨x.source.get, ?_, fun i _ _ => Fin.elim0 (hs0 ▸ i), .refl⟩
        simp [hs, ht]
      refine ⟨fun h => ?_, fun h => absurd hin h⟩
      exfalso
      have hmem : ([] : List (Fin (q + 1))) ∈ (∅ : Set (List (Fin (q + 1)))) := by
        rw [show (∅ : Set (List (Fin (q + 1)))) = Set.univ from h]
        trivial
      exact hmem
    · set n := x.source.length
      have hN : hwordInvalidNFA q H x =
          ((goodFramingDFA q n).complement.toNFAInstance).union
            (((goodStartDFA q x.source).complement.toNFAInstance).union
              ((badEndNFA q x.target).union
                ((badEdgeNFA q H).union (twoDiffNFA q n)))) := by
        simp [hwordInvalidNFA, hlen, hemp, n]
      rw [hN]
      have hn1 : 1 ≤ n := by
        have : x.source ≠ [] := fun h => hemp (by simp [h])
        exact List.length_pos_iff.mpr this
      have hlang :
          (((goodFramingDFA q n).complement.toNFAInstance).union
            (((goodStartDFA q x.source).complement.toNFAInstance).union
              ((badEndNFA q x.target).union
                ((badEdgeNFA q H).union (twoDiffNFA q n))))).language =
          (goodFramingDFA q n).languageᶜ ∪ (goodStartDFA q x.source).languageᶜ ∪
            (badEndNFA q x.target).language ∪ (badEdgeNFA q H).language ∪
            (twoDiffNFA q n).language := by
        have hu1 := NFAInstance.union_language (badEdgeNFA q H) (twoDiffNFA q n) rfl
        have hu2 := NFAInstance.union_language (badEndNFA q x.target)
          ((badEdgeNFA q H).union (twoDiffNFA q n)) rfl
        have hu3 := NFAInstance.union_language (goodStartDFA q x.source).complement.toNFAInstance
          ((badEndNFA q x.target).union ((badEdgeNFA q H).union (twoDiffNFA q n))) rfl
        have hu4 := NFAInstance.union_language (goodFramingDFA q n).complement.toNFAInstance
          (((goodStartDFA q x.source).complement.toNFAInstance).union
            ((badEndNFA q x.target).union ((badEdgeNFA q H).union (twoDiffNFA q n)))) rfl
        dsimp only at hu1 hu2 hu3 hu4
        rw [hu4, hu3, hu2, hu1,
          DFAInstance.toNFAInstance_language, DFAInstance.complement_language,
          DFAInstance.toNFAInstance_language, DFAInstance.complement_language]
        ext z
        change (z ∈ (goodFramingDFA q n).languageᶜ ∨ (z ∈ (goodStartDFA q x.source).languageᶜ ∨
          (z ∈ (badEndNFA q x.target).language ∨
            (z ∈ (badEdgeNFA q H).language ∨ z ∈ (twoDiffNFA q n).language)))) ↔
          ((((z ∈ (goodFramingDFA q n).languageᶜ ∨ z ∈ (goodStartDFA q x.source).languageᶜ) ∨
            z ∈ (badEndNFA q x.target).language) ∨ z ∈ (badEdgeNFA q H).language) ∨
            z ∈ (twoDiffNFA q n).language)
        tauto
      rw [hlang]
      -- Equivalently: `¬ (L = univ)` iff `∃ z ∉ L`, iff `x ∈ HWord.language H`!
      rw [← not_iff_not, not_not]
      constructor
      · intro hnotU
        have hex : ∃ z : List (Fin (q + 1)),
            z ∈ (goodFramingDFA q n).language ∧
            z ∈ (goodStartDFA q x.source).language ∧
            z ∉ (badEndNFA q x.target).language ∧
            z ∉ (badEdgeNFA q H).language ∧
            z ∉ (twoDiffNFA q n).language := by
          by_contra hall
          apply hnotU
          ext z
          change ((((z ∉ (goodFramingDFA q n).language ∨ z ∉ (goodStartDFA q x.source).language) ∨
            z ∈ (badEndNFA q x.target).language) ∨ z ∈ (badEdgeNFA q H).language) ∨
            z ∈ (twoDiffNFA q n).language) ↔ True
          rw [iff_true]
          by_contra hnot
          apply hall
          refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩ <;> tauto
        obtain ⟨z, hfr, hst, hend, hedge, hdiff⟩ := hex
        rw [goodFramingDFA_language q n hn1] at hfr
        obtain ⟨bs, hbs_ne, hball, rfl⟩ := (isGoodFraming_iff q n z).mp hfr
        obtain ⟨hzlen, hzhash, hzchar⟩ := goodFraming_getElem bs hball
        -- Extract vector sequence `v k : Fin n → Fin q`.
        let vec : ∀ k (hk : k < bs.length), Fin n → Fin q := fun k hk i =>
          (bs[k]'hk)[i.val]'(by rw [hball _ (List.getElem_mem hk)]; exact i.isLt)
        -- First block equals `x.source`.
        have h0lt : 0 < bs.length := List.length_pos_iff.mpr hbs_ne
        have hv0 : vec 0 h0lt = x.source.get := by
          rw [goodStartDFA_language] at hst
          obtain ⟨suf, hsuf⟩ := hst
          funext i
          have hget := congrArg (fun l : List (Fin (q + 1)) =>
            l[1 + i.val]?) hsuf
          have h1 :
              ((⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) ::
                x.source.map (fun c => (⟨c.val, by omega⟩ : Fin (q + 1))) ++ suf)[1 + i.val]? =
              some ⟨(x.source.get i).val, by omega⟩ := by
            rw [Nat.add_comm 1 i.val]
            simp only [List.cons_append, List.getElem?_cons_succ]
            rw [List.getElem?_append_left (by simp only [List.length_map]; exact i.isLt),
              List.getElem?_map, List.getElem?_eq_getElem i.isLt]
            rfl
          have h2 : ((⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) :: bs.flatMap fun b =>
              b.map (fun c => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
                [⟨q, Nat.lt_succ_self q⟩])[1 + i.val]? =
              some ⟨(vec 0 h0lt i).val, by omega⟩ := by
            have hlt_z : 0 * (n + 1) + 1 + i.val <
                ((⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) :: bs.flatMap fun b =>
                  b.map (fun c => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
                    [⟨q, Nat.lt_succ_self q⟩]).length := by
              rw [hzlen]
              have hmul : 1 * (n + 1) ≤ bs.length * (n + 1) := Nat.mul_le_mul_right _ h0lt
              omega
            rw [show 1 + i.val = 0 * (n + 1) + 1 + i.val by omega, List.getElem?_eq_getElem hlt_z]
            congr 1; ext; exact hzchar 0 h0lt i.val i.isLt
          rw [h1, h2] at hget
          exact Fin.ext (congrArg Fin.val (Option.some.inj hget)).symm
        -- Last block equals `x.target`.
        have hlast_lt : bs.length - 1 < bs.length := by omega
        have hvlast : List.ofFn (vec (bs.length - 1) hlast_lt) = x.target := by
          apply List.ext_getElem (by simp [n, hlen])
          intro i hi _
          simp only [List.getElem_ofFn]
          by_contra hne
          apply hend
          rw [badEndNFA_language]
          have hit : i < x.target.length := by omega
          have hlen_t : x.target.length = n := hlen.symm
          refine ⟨i, hit, by rw [hzlen]; have : 1 * (n + 1) ≤ bs.length * (n + 1) :=
            Nat.mul_le_mul_right _ h0lt; omega, ?_⟩
          have hidx : (bs.length * (n + 1) + 1) - 1 - (x.target.length - i) =
              (bs.length - 1) * (n + 1) + 1 + i := by
            have h1 : bs.length = (bs.length - 1) + 1 := by omega
            conv_lhs => rw [h1, Nat.add_mul, Nat.one_mul]
            omega
          have hzc := hzchar (bs.length - 1) hlast_lt i (by omega)
            (hlt := by
              rw [hzlen]
              have h1 : bs.length = (bs.length - 1) + 1 := by omega
              conv_rhs => rw [h1, Nat.add_mul, Nat.one_mul]
              omega)
          have heq_idx :
              ((⟨q, Nat.lt_succ_self q⟩ :: bs.flatMap fun b =>
                b.map (fun c => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
                  [⟨q, Nat.lt_succ_self q⟩]).length - 1 - (x.target.length - i)) =
              (bs.length - 1) * (n + 1) + 1 + i := by rw [hzlen, hidx]
          intro heq
          apply hne
          apply Fin.ext
          simp only [heq_idx] at heq
          exact hzc.symm.trans heq
        -- Every block is `Legal H`.
        have hlegal : ∀ k (hk : k < bs.length), NCL.HWord.Legal H (vec k hk) := by
          intro k hk i j hij
          by_contra hnot
          apply hedge
          rw [badEdgeNFA_language]
          have h1 : k * (n + 1) + 1 + i.val + 1 <
              (⟨q, Nat.lt_succ_self q⟩ :: bs.flatMap fun b =>
                b.map (fun c => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
                  [⟨q, Nat.lt_succ_self q⟩]).length := by
            rw [hzlen]
            have hm : (k + 1) * (n + 1) ≤ bs.length * (n + 1) := Nat.mul_le_mul_right _ hk
            rw [Nat.add_mul, Nat.one_mul] at hm
            have := j.isLt; omega
          refine ⟨k * (n + 1) + 1 + i.val, h1, vec k hk i, vec k hk j,
            hzchar k hk i.val i.isLt, ?_, hnot⟩
          have hj_eq : k * (n + 1) + 1 + i.val + 1 = k * (n + 1) + 1 + j.val := by omega
          simpa [hj_eq] using hzchar k hk j.val j.isLt
        -- Consecutive blocks differ in at most 1 position, hence `Reachable H`.
        have hstep_reach : ∀ k (hk : k + 1 < bs.length),
            NCL.HWord.Reachable H (vec k (by omega)) (vec (k + 1) hk) := by
          intro k hk
          by_cases heq : vec k (by omega) = vec (k + 1) hk
          · rw [heq]
          · have hex : ∃ i : Fin n, vec k (by omega) i ≠ vec (k + 1) hk i := by
              by_contra hall; push Not at hall; exact heq (funext hall)
            obtain ⟨i₀, hi₀⟩ := hex
            refine NCL.HWord.reachable_of_eq_off (hlegal k (by omega)) (hlegal (k + 1) hk) i₀ ?_
            intro j hj
            by_contra hne_j
            apply hdiff
            rw [twoDiffNFA_language]
            -- Order `i₀` and `j`: `lo < hi`.
            have hne_val : i₀.val ≠ j.val := fun h => hj (Fin.ext h).symm
            let lo : Fin n := if i₀.val < j.val then i₀ else j
            let hi : Fin n := if i₀.val < j.val then j else i₀
            have hlo_lt_hi : lo.val < hi.val := by
              simp only [lo, hi]; split_ifs <;> omega
            have hlo_ne : vec k (by omega) lo ≠ vec (k + 1) hk lo := by
              simp only [lo]; split_ifs <;> assumption
            have hhi_ne : vec k (by omega) hi ≠ vec (k + 1) hk hi := by
              simp only [hi]; split_ifs <;> assumption
            set p := k * (n + 1) + 1 + lo.val
            set d := hi.val - lo.val
            have hd1 : 1 ≤ d := by omega
            have hd : d < n := by have := hi.isLt; omega
            have hpd : p + d = k * (n + 1) + 1 + hi.val := by omega
            have hpn1 : p + n + 1 = (k + 1) * (n + 1) + 1 + lo.val := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have hpn1d : p + n + 1 + d = (k + 1) * (n + 1) + 1 + hi.val := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have hlen_ok : p + n + 1 + d <
                (⟨q, Nat.lt_succ_self q⟩ :: bs.flatMap fun b =>
                  b.map (fun c => (⟨c.val, by omega⟩ : Fin (q + 1))) ++
                    [⟨q, Nat.lt_succ_self q⟩]).length := by
              rw [hzlen, hpn1d]
              have hm : (k + 1 + 1) * (n + 1) ≤ bs.length * (n + 1) := Nat.mul_le_mul_right _ hk
              rw [Nat.add_mul, Nat.one_mul] at hm
              have := hi.isLt; omega
            refine ⟨p, d, hd1, hd, hlen_ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hzchar k (by omega) lo.val lo.isLt]; exact (vec k (by omega) lo).isLt
            · intro t ht1 htd
              have hpt : p + t = k * (n + 1) + 1 + (lo.val + t) := by omega
              have hlt_n : lo.val + t < n := by have := hi.isLt; omega
              simp only [hpt]
              rw [hzchar k (by omega) (lo.val + t) hlt_n]
              exact (vec k (by omega) ⟨lo.val + t, hlt_n⟩).isLt
            · simp only [hpd]
              rw [hzchar k (by omega) hi.val hi.isLt]; exact (vec k (by omega) hi).isLt
            · simp only [hpn1]
              rw [hzchar (k + 1) hk lo.val lo.isLt]; exact (vec (k + 1) hk lo).isLt
            · simp only [hpn1]
              rw [hzchar (k + 1) hk lo.val lo.isLt, hzchar k (by omega) lo.val lo.isLt]
              exact fun h => hlo_ne (Fin.ext h.symm)
            · simp only [hpn1d]
              rw [hzchar (k + 1) hk hi.val hi.isLt]; exact (vec (k + 1) hk hi).isLt
            · simp only [hpn1d, hpd]
              rw [hzchar (k + 1) hk hi.val hi.isLt, hzchar k (by omega) hi.val hi.isLt]
              exact fun h => hhi_ne (Fin.ext h.symm)
        have hreach_all : ∀ m (hm : m < bs.length),
            NCL.HWord.Reachable H (vec 0 h0lt) (vec m hm) := by
          intro m
          induction m with
          | zero => intro _; exact .refl
          | succ m ih => intro hm; exact (ih (by omega)).trans (hstep_reach m hm)
        refine ⟨vec (bs.length - 1) hlast_lt, hvlast, ?_, ?_⟩
        · rw [← hv0]; exact hlegal 0 h0lt
        · rw [← hv0]; exact hreach_all (bs.length - 1) hlast_lt
      · -- Reverse direction: a valid `HWord` path yields a string `z` rejected by all 5 NFAs.
        rintro ⟨tvec, htvec, hleg0, hreach⟩
        -- Extract a nonempty sequence of legal vectors `vs` from `x.source.get` to `tvec`.
        have hex_seq : ∀ {u v : Fin n → Fin q},
            NCL.HWord.Legal H u → NCL.HWord.Reachable H u v →
            ∃ bs : List (Fin n → Fin q), bs ≠ [] ∧
              bs.head? = some u ∧ bs.getLast? = some v ∧
              (∀ w ∈ bs, NCL.HWord.Legal H w) ∧
              bs.IsChain (NCL.HWord.Step H) := by
          intro u v hu hr
          induction hr with
          | refl => exact ⟨[u], List.cons_ne_nil _ _, rfl, rfl, by simp [hu],
            List.isChain_singleton _⟩
          | @tail b c _ hstep ih =>
            obtain ⟨bs, hbs, hhd, hlt, hleg, hch⟩ := ih
            refine ⟨bs ++ [c], by simp, ?_, by simp, ?_, ?_⟩
            · cases bs with
              | nil => exact absurd rfl hbs
              | cons _ _ => simpa using hhd
            · rintro w hw
              rw [List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | rfl
              · exact hleg w hw
              · exact hstep.legal_right
            · rw [List.isChain_append]
              refine ⟨hch, List.isChain_singleton _, fun x hx y hy => ?_⟩
              rw [hlt] at hx
              simp only [Option.mem_def, Option.some.injEq] at hx
              simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
              subst hx; subst hy; exact hstep
        obtain ⟨vs, hvs_ne, hvs_hd, hvs_last, hvs_leg, hvs_ch⟩ := hex_seq hleg0 hreach
        let bs : List (List (Fin q)) := vs.map List.ofFn
        have hbs_ne : bs ≠ [] := by simp [bs, hvs_ne]
        have hball : ∀ b ∈ bs, b.length = n := by
          intro b hb
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
          simp
        let z : List (Fin (q + 1)) :=
          ⟨q, Nat.lt_succ_self q⟩ :: bs.flatMap fun b =>
            b.map (fun c => ⟨c.val, by omega⟩) ++ [⟨q, Nat.lt_succ_self q⟩]
        obtain ⟨hzlen, hzhash, hzchar⟩ := goodFraming_getElem bs hball
        intro huniv
        have hz_in : z ∈ (goodFramingDFA q n).languageᶜ ∪ (goodStartDFA q x.source).languageᶜ ∪
            (badEndNFA q x.target).language ∪ (badEdgeNFA q H).language ∪
            (twoDiffNFA q n).language := by rw [huniv]; trivial
        change ((((z ∉ (goodFramingDFA q n).language ∨ z ∉ (goodStartDFA q x.source).language) ∨
          z ∈ (badEndNFA q x.target).language) ∨ z ∈ (badEdgeNFA q H).language) ∨
          z ∈ (twoDiffNFA q n).language) at hz_in
        rcases hz_in with (((h1 | h2) | h3) | h4) | h5
        · -- Contradicts `goodFramingDFA`.
          apply h1
          rw [goodFramingDFA_language q n hn1]
          exact (isGoodFraming_iff q n z).mpr ⟨bs, hbs_ne, hball, rfl⟩
        · -- Contradicts `goodStartDFA`.
          apply h2
          rw [goodStartDFA_language]
          rcases vs with _ | ⟨v0, vs'⟩
          · exact absurd rfl hvs_ne
          · simp only [List.head?_cons, Option.some.injEq] at hvs_hd
            subst hvs_hd
            have hof : List.ofFn x.source.get = x.source := List.ofFn_get _
            simp only [z, bs, List.map_cons, List.flatMap_cons, hof]
            refine ⟨[⟨q, Nat.lt_succ_self q⟩] ++ (vs'.map List.ofFn).flatMap fun b =>
                b.map (fun c => ⟨c.val, by omega⟩) ++ [⟨q, Nat.lt_succ_self q⟩], ?_⟩
            simp [List.append_assoc]
        · -- Contradicts `badEndNFA`.
          rw [badEndNFA_language] at h3
          obtain ⟨i, hi, _, hne⟩ := h3
          have hbs_pos : 0 < bs.length := List.length_pos_iff.mpr hbs_ne
          have hlast_lt : bs.length - 1 < bs.length := by omega
          have hidx : z.length - 1 - (x.target.length - i) = (bs.length - 1) * (n + 1) + 1 + i := by
            rw [hzlen]
            have h1 : bs.length = (bs.length - 1) + 1 := by omega
            conv_lhs => rw [h1, Nat.add_mul, Nat.one_mul]
            omega
          have hzc := hzchar (bs.length - 1) hlast_lt i (by omega)
            (hlt := by
              rw [hzlen]
              have h1 : bs.length = (bs.length - 1) + 1 := by omega
              conv_rhs => rw [h1, Nat.add_mul, Nat.one_mul]
              omega)
          have hvlast_eq : vs[bs.length - 1]'(by
              simp only [bs, List.length_map] at hbs_pos ⊢; omega) = tvec := by
            have hgl := List.getLast?_eq_some_getLast hvs_ne
            rw [hvs_last, Option.some.injEq] at hgl
            rw [hgl, List.getLast_eq_getElem]
            congr 1; simp [bs]
          have hb_last : (bs[bs.length - 1]'hlast_lt)[i]'(by
              rw [hball _ (List.getElem_mem hlast_lt)]; omega) = x.target[i]'hi := by
            simp only [bs, List.getElem_map, hvlast_eq, List.getElem_ofFn]
            have := congrArg (fun l : List (Fin q) => l[i]?) htvec
            rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by omega)),
              List.getElem?_eq_getElem hi] at this
            exact Option.some.inj this
          apply hne
          simp only [hidx]
          exact hzc.trans (congrArg Fin.val hb_last)
        · -- Contradicts `badEdgeNFA`.
          rw [badEdgeNFA_language] at h4
          obtain ⟨p, hp, a, b, ha, hb, hnot⟩ := h4
          set k := p / (n + 1)
          set r := p % (n + 1)
          have hp_eq : p = k * (n + 1) + r := by rw [Nat.mul_comm, Nat.div_add_mod]
          have hr_lt : r < n + 1 := Nat.mod_lt p (Nat.succ_pos n)
          have hk_le : k ≤ bs.length := by
            rw [hzlen] at hp
            by_contra hgt
            have : (bs.length + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          by_cases hr0 : r = 0
          · have hp0 : p = k * (n + 1) := by omega
            simp only [hp0] at ha
            rw [hzhash k hk_le] at ha
            exact absurd ha.symm (Nat.ne_of_lt a.isLt)
          · have hk_lt : k < bs.length := by
              by_contra hge
              have hkeq : k = bs.length := by omega
              rw [hkeq] at hp_eq
              rw [hzlen] at hp; omega
            by_cases hrn : r = n
            · have hp1 : p + 1 = (k + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
              simp only [hp1] at hb
              rw [hzhash (k + 1) (by omega)] at hb
              exact absurd hb.symm (Nat.ne_of_lt b.isLt)
            · have hpi : p = k * (n + 1) + 1 + (r - 1) := by omega
              have hpj : p + 1 = k * (n + 1) + 1 + r := by omega
              simp only [hpi] at ha
              simp only [hpj] at hb
              rw [hzchar k hk_lt (r - 1) (by omega)] at ha
              rw [hzchar k hk_lt r (by omega)] at hb
              have hk_vs : k < vs.length := by simpa [bs] using hk_lt
              have hvk : NCL.HWord.Legal H (vs[k]'hk_vs) :=
                hvs_leg _ (List.getElem_mem _)
              have hadj := hvk ⟨r - 1, by omega⟩ ⟨r, by omega⟩ (by simp; omega)
              have ha' : (vs[k]'hk_vs) ⟨r - 1, by omega⟩ = a :=
                Fin.ext (by simpa [bs] using ha)
              have hb' : (vs[k]'hk_vs) ⟨r, by omega⟩ = b :=
                Fin.ext (by simpa [bs] using hb)
              rw [ha', hb'] at hadj
              exact hnot hadj
        · -- Contradicts `twoDiffNFA`.
          rw [twoDiffNFA_language] at h5
          obtain ⟨p, d, hd1, hd, hlen_ok, hpq, hallq, hpdq, _, hne1, _, hne2⟩ := h5
          set k := p / (n + 1)
          set r := p % (n + 1)
          have hp_eq : p = k * (n + 1) + r := by rw [Nat.mul_comm, Nat.div_add_mod]
          have hr_lt : r < n + 1 := Nat.mod_lt p (Nat.succ_pos n)
          have hk1_lt : k + 1 < bs.length := by
            rw [hzlen] at hlen_ok
            by_contra hge
            have : bs.length * (n + 1) ≤ (k + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          have hr_pos : 1 ≤ r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            have hp0 : p = k * (n + 1) := by omega
            simp only [hp0] at hpq
            rw [hzhash k (by omega)] at hpq
            exact Nat.lt_irrefl q hpq
          -- Show `r + d ≤ n`: otherwise `(k + 1) * (n + 1)` falls in `[p + 1, p + d]`.
          have hrd_le : r + d ≤ n := by
            by_contra hgt
            set t := n + 1 - r
            have ht1 : 1 ≤ t := by omega
            have htd : t ≤ d := by omega
            have hpt : p + t = (k + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
            by_cases hteq : t = d
            · simp only [← hteq, hpt] at hpdq
              rw [hzhash (k + 1) (by omega)] at hpdq
              exact Nat.lt_irrefl q hpdq
            · have hlt := hallq t ht1 (by omega)
              simp only [hpt] at hlt
              rw [hzhash (k + 1) (by omega)] at hlt
              exact Nat.lt_irrefl q hlt
          -- Now `i = r - 1 < j = r - 1 + d < n` both lie in block `k`, and differ in block `k + 1`!
          have hp1 : p = k * (n + 1) + 1 + (r - 1) := by omega
          have hp2 : p + d = k * (n + 1) + 1 + (r - 1 + d) := by omega
          have hp3 : p + n + 1 = (k + 1) * (n + 1) + 1 + (r - 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hp4 : p + n + 1 + d = (k + 1) * (n + 1) + 1 + (r - 1 + d) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hk1_vs : k + 1 < vs.length := by simpa [bs] using hk1_lt
          have hstep : NCL.HWord.Step H (vs[k]'(by omega)) (vs[k + 1]'hk1_vs) :=
            List.isChain_iff_getElem.mp hvs_ch k hk1_vs
          obtain ⟨_, _, idx, _, heq_off⟩ := hstep
          have hne_i : (vs[k]'(by omega)) ⟨r - 1, by omega⟩ ≠
              (vs[k + 1]'hk1_vs) ⟨r - 1, by omega⟩ := by
            intro h
            apply hne1
            simp only [hp3]
            simp only [hp1]
            rw [hzchar (k + 1) hk1_lt (r - 1) (by omega), hzchar k (by omega) (r - 1) (by omega)]
            simpa [bs] using congrArg Fin.val h.symm
          have hne_j : (vs[k]'(by omega)) ⟨r - 1 + d, by omega⟩ ≠
              (vs[k + 1]'hk1_vs) ⟨r - 1 + d, by omega⟩ := by
            intro h
            apply hne2
            simp only [hp4]
            simp only [hp2]
            rw [hzchar (k + 1) hk1_lt (r - 1 + d) (by omega),
              hzchar k (by omega) (r - 1 + d) (by omega)]
            simpa [bs] using congrArg Fin.val h.symm
          have hi_eq : (⟨r - 1, by omega⟩ : Fin n) = idx := by
            by_contra hne; exact hne_i (heq_off _ hne)
          have hj_eq : (⟨r - 1 + d, by omega⟩ : Fin n) = idx := by
            by_contra hne; exact hne_j (heq_off _ hne)
          have := congrArg Fin.val (hi_eq.trans hj_eq.symm)
          simp only at this
          omega

/-! #### Polynomial-Time Certificates for `hwordInvalidNFA` (fixed `q, H`) -/

private theorem computableInPolyTime_goodFramingDFA (q : ℕ) :
    ComputableInPolyTime (goodFramingDFA q) encUnary encDFA := by
  have hn4 := unary_add' (id' (encIn := encUnary)) (const 4)
  have hacc : ComputableInPolyTime (fun n : ℕ => (List.range (n + 4)).map (· == n + 2))
      encUnary encBits :=
    mapToBitsWithInput (ComputableInPolyTime.range.comp hn4)
      (unary_beq (snd _ _) (unary_add' (fst _ _) (const 2)))
  have htr : ComputableInPolyTime
      (fun n : ℕ => (List.range (n + 4)).map fun s =>
        (List.range (q + 1)).map fun c =>
          if s == 0 then if c == q then 1 else n + 3
          else if decide (1 ≤ s) && decide (s ≤ n) then if c == q then n + 3 else s + 1
          else if s == n + 1 then if c == q then n + 2 else n + 3
          else if s == n + 2 then if c == q then n + 3 else 2
          else n + 3)
      encUnary (encList (encList encNat)) := by
    let encX := encPair (encPair encUnary encUnary) encUnary
    have hn : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) encX encUnary := (fst _ _).fst'
    have hs : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) encX encUnary := (fst _ _).snd'
    have hc : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.2) encX encUnary := snd _ _
    have hq := const (encIn := encX) (encOut := encUnary) q
    have hn1 := unary_add' hn (const 1)
    have hn2 := unary_add' hn (const 2)
    have hn3 := unary_add' hn (const 3)
    have hs1 := unary_add' hs (const 1)
    have hval : ComputableInPolyTime
        (fun x : (ℕ × ℕ) × ℕ =>
          if x.1.2 == 0 then if x.2 == q then 1 else x.1.1 + 3
          else if decide (1 ≤ x.1.2) && decide (x.1.2 ≤ x.1.1) then
            if x.2 == q then x.1.1 + 3 else x.1.2 + 1
          else if x.1.2 == x.1.1 + 1 then if x.2 == q then x.1.1 + 2 else x.1.1 + 3
          else if x.1.2 == x.1.1 + 2 then if x.2 == q then x.1.1 + 3 else 2
          else x.1.1 + 3) encX encUnary :=
      ComputableInPolyTime.ite' (unary_beq hs (const 0))
        (ComputableInPolyTime.ite' (unary_beq hc hq) (const 1) hn3)
        (ComputableInPolyTime.ite' (bool_and' (unary_le' (const 1) hs) (unary_le' hs hn))
          (ComputableInPolyTime.ite' (unary_beq hc hq) hn3 hs1)
          (ComputableInPolyTime.ite' (unary_beq hs hn1)
            (ComputableInPolyTime.ite' (unary_beq hc hq) hn2 hn3)
            (ComputableInPolyTime.ite' (unary_beq hs hn2)
              (ComputableInPolyTime.ite' (unary_beq hc hq) hn3 (const 2))
              hn3)))
    have hrow := mapWith (unary_to_binary.comp hval) id' (const (List.range (q + 1)))
    exact (mapWith hrow id' (ComputableInPolyTime.range.comp hn4)).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_dfa_mk (const (q + 1)) (unary_add' id' (const 3))
    (const 0) hacc htr).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_finVal (q : ℕ) :
    ComputableInPolyTime (Fin.val : Fin q → ℕ) (encFinEnum (Fin q)) encUnary :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_goodStartDFA (q : ℕ) :
    ComputableInPolyTime (goodStartDFA q) (NCL.HWord.encWord q) encDFA := by
  have hsVals : ComputableInPolyTime (fun s : List (Fin q) => s.map Fin.val)
      (NCL.HWord.encWord q) (encList encUnary) :=
    map (computableInPolyTime_finVal q)
  have hn : ComputableInPolyTime (fun s : List (Fin q) => s.length)
      (NCL.HWord.encWord q) encUnary :=
    length (enc := encFinEnum (Fin q)) (encL := NCL.HWord.encWord q)
  have hn3 := unary_add' hn (const 3)
  have hacc : ComputableInPolyTime
      (fun s : List (Fin q) => (List.range (s.length + 3)).map (· == s.length + 1))
      (NCL.HWord.encWord q) encBits :=
    mapToBitsWithInput (ComputableInPolyTime.range.comp hn3)
      (unary_beq (snd _ _) (unary_add' (hn.comp (fst _ _)) (const 1)))
  have htr : ComputableInPolyTime
      (fun s : List (Fin q) => (List.range (s.length + 3)).map fun st =>
        (List.range (q + 1)).map fun c =>
          if st == 0 then if c == q then 1 else s.length + 2
          else if decide (1 ≤ st) && decide (st ≤ s.length) then
            if c == (s.map Fin.val).getD (st - 1) (q + 1) then st + 1 else s.length + 2
          else if st == s.length + 1 then s.length + 1
          else s.length + 2)
      (NCL.HWord.encWord q) (encList (encList encNat)) := by
    have hr3 : ComputableInPolyTime (fun s : List (Fin q) => List.range (s.length + 3))
        (NCL.HWord.encWord q) (encList encUnary) :=
      ComputableInPolyTime.range.comp hn3
    let encX := encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary
    have hn' : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × ℕ) × ℕ => x.1.1.1) encX encUnary :=
      (fst _ _).fst'.fst'
    have hsv' : ComputableInPolyTime
        (fun x : ((ℕ × List ℕ) × ℕ) × ℕ => x.1.1.2) encX (encList encUnary) := (fst _ _).fst'.snd'
    have hst' : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × ℕ) × ℕ => x.1.2) encX encUnary :=
      (fst _ _).snd'
    have hc' : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × ℕ) × ℕ => x.2) encX encUnary :=
      snd _ _
    have hq := const (encIn := encX) (encOut := encUnary) q
    have hget := listGetDWithInput hsv' (unary_sub' hst' (const 1)) (q + 1)
    have hval : ComputableInPolyTime
        (fun x : ((ℕ × List ℕ) × ℕ) × ℕ =>
          if x.1.2 == 0 then if x.2 == q then 1 else x.1.1.1 + 2
          else if decide (1 ≤ x.1.2) && decide (x.1.2 ≤ x.1.1.1) then
            if x.2 == x.1.1.2.getD (x.1.2 - 1) (q + 1) then x.1.2 + 1 else x.1.1.1 + 2
          else if x.1.2 == x.1.1.1 + 1 then x.1.1.1 + 1
          else x.1.1.1 + 2) encX encUnary :=
      ComputableInPolyTime.ite' (unary_beq hst' (const 0))
        (ComputableInPolyTime.ite' (unary_beq hc' hq) (const 1) (unary_add' hn' (const 2)))
        (ComputableInPolyTime.ite' (bool_and' (unary_le' (const 1) hst') (unary_le' hst' hn'))
          (ComputableInPolyTime.ite' (unary_beq hc' hget)
            (unary_add' hst' (const 1)) (unary_add' hn' (const 2)))
          (ComputableInPolyTime.ite' (unary_beq hst' (unary_add' hn' (const 1)))
            (unary_add' hn' (const 1)) (unary_add' hn' (const 2))))
    have hrow := mapWith (unary_to_binary.comp hval) id' (const (List.range (q + 1)))
    exact (mapWith hrow (hn.prod hsVals) hr3).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_dfa_mk (const (q + 1)) (unary_add' hn (const 2))
    (const 0) hacc htr).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_badEndNFA (q : ℕ) :
    ComputableInPolyTime (badEndNFA q) (NCL.HWord.encWord q) encNFA := by
  let encT := encPair encNat (encPair encNat encNat)
  have htVals : ComputableInPolyTime (fun t : List (Fin q) => t.map Fin.val)
      (NCL.HWord.encWord q) (encList encUnary) :=
    map (computableInPolyTime_finVal q)
  have hn : ComputableInPolyTime (fun t : List (Fin q) => t.length)
      (NCL.HWord.encWord q) encUnary :=
    length (enc := encFinEnum (Fin q)) (encL := NCL.HWord.encWord q)
  have hrn : ComputableInPolyTime (fun t : List (Fin q) => List.range t.length)
      (NCL.HWord.encWord q) (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  have ht1 : ComputableInPolyTime
      (fun _ : List (Fin q) => (List.range (q + 1)).map fun c => (0, c, 0))
      (NCL.HWord.encWord q) (encList encT) := const _
  have ht2 : ComputableInPolyTime
      (fun t : List (Fin q) => (List.range t.length).flatMap fun i =>
        ((List.range (q + 1)).filter fun c => decide (c ≠ (t.map Fin.val).getD i (q + 1))).map
          fun c => (0, c, 1 + (t.length - i)))
      (NCL.HWord.encWord q) (encList encT) := by
    have hfilt : ComputableInPolyTime
        (fun p : (ℕ × List ℕ) × ℕ =>
          (List.range (q + 1)).filter fun c => decide (c ≠ p.1.2.getD p.2 (q + 1)))
        (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) :=
      filterWith
        ((bool_not.comp (unary_beq (snd _ _) (fst _ _))).of_enc_eq
          (g := fun p : ℕ × ℕ => decide (p.2 ≠ p.1)) fun p => by
          by_cases h : p.2 = p.1 <;> simp [h])
        (listGetDWithInput (fst _ _).snd' (snd _ _) (q + 1))
        (const (List.range (q + 1)))
    have hcell : ComputableInPolyTime
        (fun p : ℕ × ℕ => (0, p.2, p.1))
        (encPair encUnary encUnary) encT :=
      (const 0).prod ((unary_to_binary.comp (snd _ _)).prod (unary_to_binary.comp (fst _ _)))
    have hrow := mapWith hcell
      (unary_add' (const 1) (unary_sub' (fst _ _).fst' (snd _ _))) hfilt
    exact (flatMapWith hrow (hn.prod htVals) hrn).of_enc_eq fun _ => rfl
  have ht3 : ComputableInPolyTime
      (fun t : List (Fin q) => (List.range t.length).flatMap fun r =>
        (List.range (q + 1)).map fun c => (1 + (r + 1), c, 1 + r))
      (NCL.HWord.encWord q) (encList encT) := by
    have hcell : ComputableInPolyTime
        (fun p : ℕ × ℕ => (1 + (p.1 + 1), p.2, 1 + p.1))
        (encPair encUnary encUnary) encT :=
      (unary_to_binary.comp (unary_add' (const 1) (unary_add' (fst _ _) (const 1)))).prod
        ((unary_to_binary.comp (snd _ _)).prod
          (unary_to_binary.comp (unary_add' (const 1) (fst _ _))))
    have hrow := mapWith hcell (snd encBool encUnary)
      (const (List.range (q + 1)))
    exact (flatMapWith hrow (const false) hrn).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_nfa_mk (const (q + 1)) (unary_add' hn (const 2))
    (const [0]) (const [1])
    ((listAppend encT).comp (((listAppend encT).comp (ht1.prod ht2)).prod ht3))).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_twoDiffNFA (q : ℕ) :
    ComputableInPolyTime (twoDiffNFA q) encUnary encNFA := by
  let encT := encPair encNat (encPair encNat encNat)
  have hQ : ComputableInPolyTime (fun n : ℕ => 2 + q * n * n + q * q * n * n + q * n)
      encUnary encUnary :=
    unary_add'
      (unary_add'
        (unary_add' (const 2) (unary_mul' (unary_mul' (const q) id') id'))
        (unary_mul' (unary_mul' (const (q * q)) id') id'))
      (unary_mul' (const q) id')
  have hdList : ComputableInPolyTime
      (fun n : ℕ => (List.range n).filter (fun d => decide (1 ≤ d))) encUnary (encList encUnary) :=
    filterWith (encP := encBool) (encA := encUnary)
      (unary_le' (const (encIn := encPair encBool encUnary) 1) (snd _ _))
      (const (encIn := encUnary) false) ComputableInPolyTime.range
  have ht01 : ComputableInPolyTime
      (fun _ : ℕ =>
        ((List.range (q + 1)).map fun c => (0, c, 0)) ++
          ((List.range (q + 1)).map fun c => (1, c, 1))) encUnary (encList encT) := const _
  have htStart : ComputableInPolyTime
      (fun n : ℕ => (List.range q).flatMap fun a =>
        ((List.range n).filter (fun d => decide (1 ≤ d))).map fun d =>
          (0, a, 2 + ((a * n + d) * n + (d - 1)))) encUnary (encList encT) := by
    let encX := encPair (encPair encUnary encUnary) encUnary
    have hn : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) encX encUnary := (fst _ _).fst'
    have ha : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) encX encUnary := (fst _ _).snd'
    have hd : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.2) encX encUnary := snd _ _
    have hdest := unary_add' (const 2)
      (unary_add' (unary_mul' (unary_add' (unary_mul' ha hn) hd) hn) (unary_sub' hd (const 1)))
    have hcell : ComputableInPolyTime
        (fun x : (ℕ × ℕ) × ℕ => (0, x.1.2, 2 + ((x.1.2 * x.1.1 + x.2) * x.1.1 + (x.2 - 1))))
        encX encT :=
      (const 0).prod ((unary_to_binary.comp ha).prod (unary_to_binary.comp hdest))
    have hrow := mapWith hcell id' (hdList.comp (fst _ _))
    exact (flatMapWith hrow id' (const (List.range q))).of_enc_eq fun _ => rfl
  have htWaitB : ComputableInPolyTime
      (fun n : ℕ => (List.range q).flatMap fun a =>
        ((List.range n).filter (fun d => decide (1 ≤ d))).flatMap fun d =>
          (List.range d).flatMap fun rem =>
            if rem == 0 then
              (List.range q).map fun b =>
                (2 + ((a * n + d) * n + 0), b,
                  2 + q * n * n + (((a * q + b) * n + d) * n + (n - d)))
            else
              (List.range q).map fun c =>
                (2 + ((a * n + d) * n + rem), c, 2 + ((a * n + d) * n + (rem - 1))))
      encUnary (encList encT) := by
    let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
    have hcase0 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
          (List.range q).map fun b =>
            (2 + ((x.1.1.2 * x.1.1.1 + x.1.2) * x.1.1.1 + 0), b,
              2 + q * x.1.1.1 * x.1.1.1 +
                (((x.1.1.2 * q + b) * x.1.1.1 + x.1.2) * x.1.1.1 + (x.1.1.1 - x.1.2))))
        encP (encList encT) := by
      let encY := encPair encP encUnary
      have hn : ComputableInPolyTime (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.1) encY encUnary :=
        (fst _ _).fst'.fst'.fst'
      have ha : ComputableInPolyTime (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.2) encY encUnary :=
        (fst _ _).fst'.fst'.snd'
      have hd : ComputableInPolyTime (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.2) encY encUnary :=
        (fst _ _).fst'.snd'
      have hb : ComputableInPolyTime (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => y.2) encY encUnary :=
        snd _ _
      have hsrc := unary_add' (const 2)
        (unary_add' (unary_mul' (unary_add' (unary_mul' ha hn) hd) hn) (const 0))
      have hdst := unary_add'
        (unary_add' (const 2) (unary_mul' (unary_mul' (const q) hn) hn))
        (unary_add'
          (unary_mul' (unary_add' (unary_mul' (unary_add' (unary_mul' ha (const q)) hb) hn) hd) hn)
          (unary_sub' hn hd))
      have hcell := (unary_to_binary.comp hsrc).prod
        ((unary_to_binary.comp hb).prod (unary_to_binary.comp hdst))
      exact (mapWith hcell id' (const (List.range q))).of_enc_eq fun _ => rfl
    have hcase1 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
          (List.range q).map fun c =>
            (2 + ((x.1.1.2 * x.1.1.1 + x.1.2) * x.1.1.1 + x.2), c,
              2 + ((x.1.1.2 * x.1.1.1 + x.1.2) * x.1.1.1 + (x.2 - 1))))
        encP (encList encT) := by
      let encY := encPair encP encUnary
      have hn : ComputableInPolyTime (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.1) encY encUnary :=
        (fst _ _).fst'.fst'.fst'
      have ha : ComputableInPolyTime (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.2) encY encUnary :=
        (fst _ _).fst'.fst'.snd'
      have hd : ComputableInPolyTime (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.2) encY encUnary :=
        (fst _ _).fst'.snd'
      have hr : ComputableInPolyTime (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => y.1.2) encY encUnary :=
        (fst _ _).snd'
      have hc : ComputableInPolyTime (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => y.2) encY encUnary :=
        snd _ _
      have hbase := unary_mul' (unary_add' (unary_mul' ha hn) hd) hn
      have hsrc := unary_add' (const 2) (unary_add' hbase hr)
      have hdst := unary_add' (const 2) (unary_add' hbase (unary_sub' hr (const 1)))
      have hcell := (unary_to_binary.comp hsrc).prod
        ((unary_to_binary.comp hc).prod (unary_to_binary.comp hdst))
      exact (mapWith hcell id' (const (List.range q))).of_enc_eq fun _ => rfl
    have hrem := ComputableInPolyTime.ite' (unary_beq (snd _ _) (const 0)) hcase0 hcase1
    have hdLoop := flatMapWith hrem id' (ComputableInPolyTime.range.comp (snd _ _))
    have haLoop := flatMapWith hdLoop id' (hdList.comp (fst _ _))
    exact (flatMapWith haLoop id' (const (List.range q))).of_enc_eq fun _ => rfl
  have htWaitA' : ComputableInPolyTime
      (fun n : ℕ => (List.range q).flatMap fun a =>
        (List.range q).flatMap fun b =>
          ((List.range n).filter (fun d => decide (1 ≤ d))).flatMap fun d =>
            (List.range (n - d + 1)).flatMap fun rem =>
              if rem == 0 then
                ((List.range q).filter (fun a' => decide (a' ≠ a))).map fun a' =>
                  (2 + q * n * n + (((a * q + b) * n + d) * n + 0), a',
                    2 + q * n * n + q * q * n * n + (b * n + (d - 1)))
              else
                (List.range (q + 1)).map fun c =>
                  (2 + q * n * n + (((a * q + b) * n + d) * n + rem), c,
                    2 + q * n * n + (((a * q + b) * n + d) * n + (rem - 1))))
      encUnary (encList encT) := by
    let encP := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary
    have hcase0 : ComputableInPolyTime
        (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
          ((List.range q).filter (fun a' => decide (a' ≠ x.1.1.1.2))).map fun a' =>
            (2 + q * x.1.1.1.1 * x.1.1.1.1 +
                (((x.1.1.1.2 * q + x.1.1.2) * x.1.1.1.1 + x.1.2) * x.1.1.1.1 + 0),
              a',
              2 + q * x.1.1.1.1 * x.1.1.1.1 + q * q * x.1.1.1.1 * x.1.1.1.1 +
                (x.1.1.2 * x.1.1.1.1 + (x.1.2 - 1))))
        encP (encList encT) := by
      have hfilt : ComputableInPolyTime
          (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
            (List.range q).filter (fun a' => decide (a' ≠ x.1.1.1.2)))
          encP (encList encUnary) :=
        filterWith ((bool_not.comp (unary_beq (snd _ _) (fst _ _))).of_enc_eq
            (g := fun p : ℕ × ℕ => decide (p.2 ≠ p.1)) fun p => by
            by_cases h : p.2 = p.1 <;> simp [h]) (fst _ _).fst'.fst'.snd' (const (List.range q))
      let encY := encPair encP encUnary
      have hn : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.1.1) encY encUnary :=
        (fst _ _).fst'.fst'.fst'.fst'
      have ha : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.1.2) encY encUnary :=
        (fst _ _).fst'.fst'.fst'.snd'
      have hb : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.2) encY encUnary :=
        (fst _ _).fst'.fst'.snd'
      have hd : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.2) encY encUnary :=
        (fst _ _).fst'.snd'
      have ha' : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.2) encY encUnary := snd _ _
      have hqnn := unary_add' (const 2) (unary_mul' (unary_mul' (const q) hn) hn)
      have hsrc := unary_add' hqnn
        (unary_add'
          (unary_mul' (unary_add' (unary_mul' (unary_add' (unary_mul' ha (const q)) hb) hn) hd) hn)
          (const 0))
      have hdst := unary_add'
        (unary_add' hqnn (unary_mul' (unary_mul' (const (q * q)) hn) hn))
        (unary_add' (unary_mul' hb hn) (unary_sub' hd (const 1)))
      have hcell := (unary_to_binary.comp hsrc).prod
        ((unary_to_binary.comp ha').prod (unary_to_binary.comp hdst))
      exact (mapWith hcell id' hfilt).of_enc_eq fun _ => rfl
    have hcase1 : ComputableInPolyTime
        (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
          (List.range (q + 1)).map fun c =>
            (2 + q * x.1.1.1.1 * x.1.1.1.1 +
                (((x.1.1.1.2 * q + x.1.1.2) * x.1.1.1.1 + x.1.2) * x.1.1.1.1 + x.2),
              c,
              2 + q * x.1.1.1.1 * x.1.1.1.1 +
                (((x.1.1.1.2 * q + x.1.1.2) * x.1.1.1.1 + x.1.2) * x.1.1.1.1 + (x.2 - 1))))
        encP (encList encT) := by
      let encY := encPair encP encUnary
      have hn : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.1.1) encY encUnary :=
        (fst _ _).fst'.fst'.fst'.fst'
      have ha : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.1.2) encY encUnary :=
        (fst _ _).fst'.fst'.fst'.snd'
      have hb : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.2) encY encUnary :=
        (fst _ _).fst'.fst'.snd'
      have hd : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.2) encY encUnary :=
        (fst _ _).fst'.snd'
      have hr : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.2) encY encUnary := (fst _ _).snd'
      have hc : ComputableInPolyTime
          (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.2) encY encUnary := snd _ _
      have hqnn := unary_add' (const 2) (unary_mul' (unary_mul' (const q) hn) hn)
      have hmid := unary_mul'
        (unary_add' (unary_mul' (unary_add' (unary_mul' ha (const q)) hb) hn) hd) hn
      have hsrc := unary_add' hqnn (unary_add' hmid hr)
      have hdst := unary_add' hqnn (unary_add' hmid (unary_sub' hr (const 1)))
      have hcell := (unary_to_binary.comp hsrc).prod
        ((unary_to_binary.comp hc).prod (unary_to_binary.comp hdst))
      exact (mapWith hcell id' (const (List.range (q + 1)))).of_enc_eq fun _ => rfl
    have hrem := ComputableInPolyTime.ite' (unary_beq (snd _ _) (const 0)) hcase0 hcase1
    have hdLoop := flatMapWith hrem id'
      (ComputableInPolyTime.range.comp
        (unary_add' (unary_sub' (fst _ _).fst'.fst' (snd _ _)) (const 1)))
    have hbLoop := flatMapWith hdLoop id' (hdList.comp (fst _ _).fst')
    have haLoop := flatMapWith hbLoop id' (const (List.range q))
    exact (flatMapWith haLoop id' (const (List.range q))).of_enc_eq fun _ => rfl
  have htWaitB' : ComputableInPolyTime
      (fun n : ℕ => (List.range q).flatMap fun b =>
        (List.range n).flatMap fun rem =>
          if rem == 0 then
            ((List.range q).filter (fun b' => decide (b' ≠ b))).map fun b' =>
              (2 + q * n * n + q * q * n * n + (b * n + 0), b', 1)
          else
            (List.range (q + 1)).map fun c =>
              (2 + q * n * n + q * q * n * n + (b * n + rem), c,
                2 + q * n * n + q * q * n * n + (b * n + (rem - 1))))
      encUnary (encList encT) := by
    let encP := encPair (encPair encUnary encUnary) encUnary
    have hcase0 : ComputableInPolyTime
        (fun x : (ℕ × ℕ) × ℕ =>
          ((List.range q).filter (fun b' => decide (b' ≠ x.1.2))).map fun b' =>
            (2 + q * x.1.1 * x.1.1 + q * q * x.1.1 * x.1.1 + (x.1.2 * x.1.1 + 0), b', 1))
        encP (encList encT) := by
      have hfilt : ComputableInPolyTime
          (fun x : (ℕ × ℕ) × ℕ => (List.range q).filter (fun b' => decide (b' ≠ x.1.2)))
          encP (encList encUnary) :=
        filterWith ((bool_not.comp (unary_beq (snd _ _) (fst _ _))).of_enc_eq
            (g := fun p : ℕ × ℕ => decide (p.2 ≠ p.1)) fun p => by
            by_cases h : p.2 = p.1 <;> simp [h]) (fst _ _).snd' (const (List.range q))
      let encY := encPair encP encUnary
      have hn : ComputableInPolyTime (fun y : ((ℕ × ℕ) × ℕ) × ℕ => y.1.1.1) encY encUnary :=
        (fst _ _).fst'.fst'
      have hb : ComputableInPolyTime (fun y : ((ℕ × ℕ) × ℕ) × ℕ => y.1.1.2) encY encUnary :=
        (fst _ _).fst'.snd'
      have hb' : ComputableInPolyTime (fun y : ((ℕ × ℕ) × ℕ) × ℕ => y.2) encY encUnary := snd _ _
      have hsrc := unary_add'
        (unary_add' (unary_add' (const 2) (unary_mul' (unary_mul' (const q) hn) hn))
          (unary_mul' (unary_mul' (const (q * q)) hn) hn))
        (unary_add' (unary_mul' hb hn) (const 0))
      have hcell := (unary_to_binary.comp hsrc).prod
        ((unary_to_binary.comp hb').prod (const (encOut := encNat) 1))
      exact (mapWith hcell id' hfilt).of_enc_eq fun _ => rfl
    have hcase1 : ComputableInPolyTime
        (fun x : (ℕ × ℕ) × ℕ =>
          (List.range (q + 1)).map fun c =>
            (2 + q * x.1.1 * x.1.1 + q * q * x.1.1 * x.1.1 + (x.1.2 * x.1.1 + x.2), c,
              2 + q * x.1.1 * x.1.1 + q * q * x.1.1 * x.1.1 + (x.1.2 * x.1.1 + (x.2 - 1))))
        encP (encList encT) := by
      let encY := encPair encP encUnary
      have hn : ComputableInPolyTime (fun y : ((ℕ × ℕ) × ℕ) × ℕ => y.1.1.1) encY encUnary :=
        (fst _ _).fst'.fst'
      have hb : ComputableInPolyTime (fun y : ((ℕ × ℕ) × ℕ) × ℕ => y.1.1.2) encY encUnary :=
        (fst _ _).fst'.snd'
      have hr : ComputableInPolyTime (fun y : ((ℕ × ℕ) × ℕ) × ℕ => y.1.2) encY encUnary :=
        (fst _ _).snd'
      have hc : ComputableInPolyTime (fun y : ((ℕ × ℕ) × ℕ) × ℕ => y.2) encY encUnary := snd _ _
      have hbase := unary_add'
        (unary_add' (const 2) (unary_mul' (unary_mul' (const q) hn) hn))
        (unary_mul' (unary_mul' (const (q * q)) hn) hn)
      have hsrc := unary_add' hbase (unary_add' (unary_mul' hb hn) hr)
      have hdst := unary_add' hbase (unary_add' (unary_mul' hb hn) (unary_sub' hr (const 1)))
      have hcell := (unary_to_binary.comp hsrc).prod
        ((unary_to_binary.comp hc).prod (unary_to_binary.comp hdst))
      exact (mapWith hcell id' (const (List.range (q + 1)))).of_enc_eq fun _ => rfl
    have hrem := ComputableInPolyTime.ite' (unary_beq (snd _ _) (const 0)) hcase0 hcase1
    have hbLoop := flatMapWith hrem id' (ComputableInPolyTime.range.comp (fst _ _))
    exact (flatMapWith hbLoop id' (const (List.range q))).of_enc_eq fun _ => rfl
  have hallT :=
    (listAppend encT).comp
      (((listAppend encT).comp
        (((listAppend encT).comp
          (((listAppend encT).comp (ht01.prod htStart)).prod htWaitB)).prod htWaitA')).prod
        htWaitB')
  exact (computableInPolyTime_nfa_mk (const (q + 1)) hQ (const [0]) (const [1]) hallT).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_hwordInvalidNFA (q : ℕ) (H : Digraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (hwordInvalidNFA q H) (NCL.HWord.encInstance q) encNFA := by
  unfold hwordInvalidNFA
  have hsrc : ComputableInPolyTime NCL.HWord.Instance.source
      (NCL.HWord.encInstance q) (NCL.HWord.encWord q) :=
    NCL.HWord.encInstance_source_polyTime q id'
  have htgt : ComputableInPolyTime NCL.HWord.Instance.target
      (NCL.HWord.encInstance q) (NCL.HWord.encWord q) :=
    NCL.HWord.encInstance_target_polyTime q id'
  have hslen : ComputableInPolyTime (fun x : NCL.HWord.Instance q => x.source.length)
      (NCL.HWord.encInstance q) encUnary :=
    (length (enc := encFinEnum (Fin q)) (encL := NCL.HWord.encWord q)).comp hsrc
  have htlen : ComputableInPolyTime (fun x : NCL.HWord.Instance q => x.target.length)
      (NCL.HWord.encInstance q) encUnary :=
    (length (enc := encFinEnum (Fin q)) (encL := NCL.HWord.encWord q)).comp htgt
  have hne : ComputableInPolyTime
      (fun x : NCL.HWord.Instance q => decide (x.source.length ≠ x.target.length))
      (NCL.HWord.encInstance q) encBool :=
    (bool_not.comp (unary_beq hslen htlen)).of_enc_eq fun x => by
      by_cases h : x.source.length = x.target.length <;> simp [h]
  have hemp : ComputableInPolyTime (fun x : NCL.HWord.Instance q => x.source.isEmpty)
      (NCL.HWord.encInstance q) encBool :=
    (listIsEmpty' (encFinEnum (Fin q))).comp hsrc
  have h1 : ComputableInPolyTime
      (fun x : NCL.HWord.Instance q => (goodFramingDFA q x.source.length).complement.toNFAInstance)
      (NCL.HWord.encInstance q) encNFA :=
    computableInPolyTime_dfa_toNFAInstance.comp
      (computableInPolyTime_dfa_complement.comp
        ((computableInPolyTime_goodFramingDFA q).comp hslen))
  have h2 : ComputableInPolyTime
      (fun x : NCL.HWord.Instance q => (goodStartDFA q x.source).complement.toNFAInstance)
      (NCL.HWord.encInstance q) encNFA :=
    computableInPolyTime_dfa_toNFAInstance.comp
      (computableInPolyTime_dfa_complement.comp
        ((computableInPolyTime_goodStartDFA q).comp hsrc))
  have h3 : ComputableInPolyTime
      (fun x : NCL.HWord.Instance q => badEndNFA q x.target)
      (NCL.HWord.encInstance q) encNFA :=
    (computableInPolyTime_badEndNFA q).comp htgt
  have h4 : ComputableInPolyTime
      (fun _ : NCL.HWord.Instance q => badEdgeNFA q H)
      (NCL.HWord.encInstance q) encNFA := const _
  have h5 : ComputableInPolyTime
      (fun x : NCL.HWord.Instance q => twoDiffNFA q x.source.length)
      (NCL.HWord.encInstance q) encNFA :=
    (computableInPolyTime_twoDiffNFA q).comp hslen
  have hunion := computableInPolyTime_nfa_union.comp
    (h1.prod (computableInPolyTime_nfa_union.comp
      (h2.prod (computableInPolyTime_nfa_union.comp
        (h3.prod (computableInPolyTime_nfa_union.comp (h4.prod h5)))))))
  exact ComputableInPolyTime.ite' hne (const _)
    (ComputableInPolyTime.ite' hemp (const _) hunion)

/-- `NFAUniversality` is `PSPACE`-hard (Meyer–Stockmeyer 1972 / Hunt 1973, cited `main.tex:317`). -/
theorem nfaUniversality_pspaceHard :
    PSPACEHard encNFA NFAUniversality := by
  classical
  obtain ⟨q, H, _, hhard⟩ := NCL.HWord.exists_language_pspaceHard
  have hcompl_hard : PSPACEHard (NCL.HWord.encInstance q) (NCL.HWord.language H)ᶜ :=
    PolyTimeHard.compl (fun _ _ hA => compl_mem_PSPACE hA) hhard
  exact hcompl_hard.trans
    ⟨hwordInvalidNFA q H, computableInPolyTime_hwordInvalidNFA q H,
      fun x => (hwordInvalidNFA_mem_iff q H x).symm⟩

/-- `NFAUniversality` is `PSPACE`-complete. -/
theorem nfaUniversality_pspaceComplete :
    PSPACEComplete encNFA NFAUniversality :=
  ⟨nfaUniversality_mem_PSPACE, nfaUniversality_pspaceHard⟩

end Papers.arxiv_1512_08168
