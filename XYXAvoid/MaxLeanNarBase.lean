/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanSigmaBase

import Mathlib.Tactic

/-!
# Pure-Kernel Shared Narayana Descent Engine (`nar`, `W_alpha`, `W_beta`, `W_gamma`)

This module formalizes the exact algebraic, coding, synchronization, and witnessed
descent machinery for the Narayana fixed point `nar = fNar^ω(0)` (`0 ↦ 01, 1 ↦ 2, 2 ↦ 0`)
and its three binary morphic images `W_alpha = α(nar)`, `W_beta = β(nar)`, `W_gamma = γ(nar)`:

1. **5-Bigram Invariant `ValidNar` & Neighborhood Extension**:
   - `validNar_of_isFactorInf_nar`: every factor of `nar` satisfies `ValidNar`
     (`00, 01, 10, 12, 20`).
   - `fNar_strictly_expanding_on_validNar`: every `ValidNar` word of length `≥ 3` strictly
     expands under `fNar`.
   - `isFactorInf_nar_has_neighbors`: every finite factor of `nar` occurs with both a left
     neighbor and a right neighbor in `nar` (since `fNar^4([0]) = [0,1,2] ++ [0] ++ [0,1]`).
2. **1-Letter Synchronization of `fNar` & Exact `inNarF`**:
   - Every position of `applyMorph fNar w` whose character is not `1` (or whose left
     neighbor is not `0`) is a codeword boundary.
   - `nar_long_decomp`: every factor `X` of `nar` of length `≥ 3` decomposes uniquely as
     `X = s ++ applyMorph fNar X' ++ p` with `s ∈ [[], [1]]`, `p ∈ [[], [0]]`, `X' ≠ []`,
     `X'.length < X.length`, aligned with codeword boundaries in every embedding.
   - `inNarF` (`nar6Trie` + 1-letter recursive desub) with `isFactorInf_nar_imp_inNarF`.
   - Exact lossless outer covers `lcovNar` and `rcovNar` with 3-bit neighbor masks `Fin 8`.
3. **Level-0 Coding & Synchronization (`α`, `β`, `γ`)**:
   - `applyMorph_beta_injective_on_validNar` via 3-bit `betaHeadTag` (complementing
     `applyMorph_alpha_injective` and `applyMorph_gamma_injective` already in `Descent.lean`).
   - Exact synchronizing cuts for `α` (`m = 2`, `L = 4`), `β` (`m = 3`, `L = 7`),
     and `γ` (`m = 4`, `L = 8`) over `ValidNar`.
-/

@[expose] public section

namespace XYXAvoid

section NarBigramAndNeighbors

private theorem isFactorInf_of_isFactor_nar {α : Type*} {u v : List α} {W : ℕ → α}
    (huv : IsFactor u v) (hv : IsFactorInf v W) : IsFactorInf u W := by
  rw [isFactorInf_iff_exists_prefix] at hv ⊢
  rcases hv with ⟨n, hn⟩
  exact ⟨n, isFactor_trans huv hn⟩

/-- The exact 5 length-2 factors occurring in `nar`: `00, 01, 10, 12, 20`. -/
def narBigram (a b : Fin 3) : Bool :=
  match a.val, b.val with
  | 0, 0 => true
  | 0, 1 => true
  | 1, 0 => true
  | 1, 2 => true
  | 2, 0 => true
  | _, _ => false

/-- `ValidNar w` holds when every adjacent pair in `w` belongs to `narBigram`. -/
def ValidNar : List (Fin 3) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => narBigram a b = true ∧ ValidNar (b :: t)

theorem validNar_tail {a : Fin 3} {t : List (Fin 3)} (h : ValidNar (a :: t)) : ValidNar t := by
  cases t with
  | nil => trivial
  | cons _ _ => exact h.2

theorem validNar_of_append_left {u v : List (Fin 3)} (h : ValidNar (u ++ v)) : ValidNar u := by
  induction u with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b s =>
      simp only [List.cons_append] at h
      exact ⟨h.1, ih h.2⟩

theorem validNar_of_append_right {u v : List (Fin 3)} (h : ValidNar (u ++ v)) : ValidNar v := by
  induction u with
  | nil => exact h
  | cons a t ih =>
    simp only [List.cons_append] at h
    exact ih (validNar_tail h)

theorem validNar_of_isFactor {u w : List (Fin 3)} (hw : ValidNar w) (hfac : IsFactor u w) :
    ValidNar u := by
  rcases hfac with ⟨p, s, rfl⟩
  exact validNar_of_append_right (validNar_of_append_left hw)

private theorem validNar_fNar_single (a : Fin 3) : ValidNar (fNar a) := by
  fin_cases a <;> simp [fNar, ValidNar, narBigram]

private theorem validNar_append_boundary {u v : List (Fin 3)}
    (hu : ValidNar u) (hv : ValidNar v)
    (hbd : ∀ a b, u.getLast? = some a → v.head? = some b → narBigram a b = true) :
    ValidNar (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases v with
      | nil => trivial
      | cons y ys => exact ⟨hbd x y rfl rfl, hv⟩
    | cons x₂ xs' =>
      simp only [List.cons_append]
      refine ⟨hu.1, ih hu.2 ?_⟩
      intro a b hlast hhead
      exact hbd a b (by simpa using hlast) hhead

private theorem fNar_boundary_bigram :
    ∀ a b x y : Fin 3, narBigram a b = true →
      (fNar a).getLast? = some x → (fNar b).head? = some y → narBigram x y = true := by
  decide

private theorem fNar_head_eq_applyMorph_head {a : Fin 3} {t : List (Fin 3)} :
    (applyMorph fNar (a :: t)).head? = (fNar a).head? := by
  simp only [applyMorph_cons]
  cases h : fNar a with
  | nil => exact (fNar_nonempty a h).elim
  | cons x xs => rfl

theorem validNar_applyMorph_fNar {w : List (Fin 3)} (hw : ValidNar w) :
    ValidNar (applyMorph fNar w) := by
  induction w with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => simpa [applyMorph_singleton] using validNar_fNar_single a
    | cons b s =>
      simp only [applyMorph_cons]
      apply validNar_append_boundary (validNar_fNar_single a) (ih hw.2)
      intro x y hx hy
      rw [fNar_head_eq_applyMorph_head] at hy
      exact fNar_boundary_bigram a b x y hw.1 hx hy

theorem validNar_iterMorph_fNar (n : ℕ) : ValidNar (iterMorph fNar n [0]) := by
  induction n with
  | zero => trivial
  | succ n ih => exact validNar_applyMorph_fNar ih

theorem exists_iter_nar_of_isFactorInf {u : List (Fin 3)} (h : IsFactorInf u nar) :
    ∃ n : ℕ, IsFactor u (applyMorph fNar (iterMorph fNar n [0])) := by
  rcases isFactorInf_iff_exists_prefix.mp h with ⟨k, hk⟩
  have hlt : k ≤ (iterMorph fNar (k + 1) [0]).length := by
    have h1 := lt_iterMorph_length fNar 0 fNar_nonempty fNar_prolongable (k + 1)
    omega
  have hpref : prefixOf nar k <+: iterMorph fNar (k + 1) [0] := by
    unfold nar
    rw [fixedPoint_prefix_take fNar 0 fNar_nonempty fNar_prolongable (k + 1) k hlt]
    exact List.take_prefix k _
  exact ⟨k, isFactor_of_prefix hk hpref⟩

theorem isFactorInf_nar_of_iter {u : List (Fin 3)} {n : ℕ}
    (h : IsFactor u (iterMorph fNar n [0])) : IsFactorInf u nar :=
  fixedPoint_isFactorInf_of_iter fNar 0 fNar_nonempty fNar_prolongable h

/-- Every finite factor of `nar` satisfies the 5-bigram invariant `ValidNar`. -/
theorem validNar_of_isFactorInf_nar {u : List (Fin 3)} (h : IsFactorInf u nar) : ValidNar u := by
  rcases exists_iter_nar_of_isFactorInf h with ⟨n, hn⟩
  exact validNar_of_isFactor (validNar_iterMorph_fNar (n + 1)) hn

private theorem nar_triple_has_len2 :
    ∀ a b c : Fin 3, narBigram a b = true → narBigram b c = true →
      (fNar a).length + (fNar b).length + (fNar c).length ≥ 4 := by
  decide

/-- Every `ValidNar` word of length `≥ 3` strictly expands under `fNar`. -/
theorem fNar_strictly_expanding_on_validNar {u : List (Fin 3)} (hu : ValidNar u)
    (hlen : 3 ≤ u.length) : u.length < (applyMorph fNar u).length := by
  match u with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | a :: b :: c :: rest =>
    have h4 := nar_triple_has_len2 a b c hu.1 hu.2.1
    have hrest := applyMorph_length_ge fNar fNar_nonempty rest
    simp only [applyMorph_cons, List.length_append, List.length_cons]
    omega

private theorem iterMorph_fNar_4 :
    iterMorph fNar 4 [0] = [0, 1, 2] ++ [0] ++ [0, 1] := by
  decide

private theorem iterMorph_fNar_add (m n : ℕ) (w : List (Fin 3)) :
    iterMorph fNar (m + n) w = iterMorph fNar m (iterMorph fNar n w) := by
  induction m with
  | zero => simp [iterMorph]
  | succ m ih =>
    rw [Nat.succ_add, iterMorph_succ, iterMorph_succ, ih]

private theorem iterMorph_fNar_ne_nil (n : ℕ) {w : List (Fin 3)} (hw : w ≠ []) :
    iterMorph fNar n w ≠ [] := by
  induction n with
  | zero => exact hw
  | succ n ih => exact applyMorph_ne_nil fNar fNar_nonempty ih

/-- **Interior Embedding Lemma**: every finite factor `u` of `nar` occurs inside
`applyMorph fNar (iterMorph fNar n [0])` with a non-empty prefix AND non-empty suffix,
and hence inside `iterMorph fNar m [0]` with both a left neighbor and a right neighbor. -/
theorem exists_interior_iter_nar_of_isFactorInf {u : List (Fin 3)} (h : IsFactorInf u nar) :
    ∃ (n : ℕ) (a b : Fin 3) (pref suf : List (Fin 3)),
      applyMorph fNar (iterMorph fNar n [0]) = (pref ++ [a]) ++ u ++ ([b] ++ suf) := by
  rcases exists_iter_nar_of_isFactorInf h with ⟨k, ⟨p, s, heq⟩⟩
  have hiter : iterMorph fNar (k + 1 + 4) [0] =
      iterMorph fNar (k + 1) [0, 1, 2] ++ iterMorph fNar (k + 1) [0] ++ iterMorph fNar (k + 1) [0, 1] := by
    rw [iterMorph_fNar_add, iterMorph_fNar_4, iterMorph_append, iterMorph_append]
  have hneL : iterMorph fNar (k + 1) [0, 1, 2] ≠ [] := iterMorph_fNar_ne_nil _ (by decide)
  have hneR : iterMorph fNar (k + 1) [0, 1] ≠ [] := iterMorph_fNar_ne_nil _ (by decide)
  have hL : iterMorph fNar (k + 1) [0, 1, 2] ++ p ≠ [] := by
    intro h0; exact hneL (List.append_eq_nil_iff.mp h0).1
  have hR : s ++ iterMorph fNar (k + 1) [0, 1] ≠ [] := by
    intro h0; exact hneR (List.append_eq_nil_iff.mp h0).2
  let bigL := iterMorph fNar (k + 1) [0, 1, 2] ++ p
  let bigR := s ++ iterMorph fNar (k + 1) [0, 1]
  have hspL : bigL = bigL.dropLast ++ [bigL.getLast hL] := (List.dropLast_append_getLast hL).symm
  cases hbigR : bigR with
  | nil => exact (hR hbigR).elim
  | cons b suf =>
    refine ⟨k + 4, bigL.getLast hL, b, bigL.dropLast, suf, ?_⟩
    have hstep : applyMorph fNar (iterMorph fNar (k + 4) [0]) = iterMorph fNar (k + 1 + 4) [0] := by
      have : k + 1 + 4 = (k + 4) + 1 := by omega
      rw [this]
      exact (iterMorph_succ fNar (k + 4) [0]).symm
    rw [hstep, hiter, iterMorph_succ fNar k [0], heq]
    have h1 : iterMorph fNar (k + 1) [0, 1, 2] ++ (p ++ u ++ s) ++ iterMorph fNar (k + 1) [0, 1] =
        bigL ++ u ++ bigR := by
      simp [bigL, bigR, List.append_assoc]
    rw [h1]
    conv_lhs => rw [hspL, hbigR]
    simp [List.append_assoc]

theorem isFactorInf_nar_has_neighbors {u : List (Fin 3)} (h : IsFactorInf u nar) :
    ∃ a b : Fin 3, IsFactorInf ([a] ++ u ++ [b]) nar := by
  rcases exists_interior_iter_nar_of_isFactorInf h with ⟨n, a, b, pref, suf, heq⟩
  refine ⟨a, b, isFactorInf_nar_of_iter (n := n + 1) ⟨pref, suf, ?_⟩⟩
  rw [iterMorph_succ, heq]
  simp [List.append_assoc]

end NarBigramAndNeighbors

section NarTrieAndSync

/-- Prefix-closed ternary trie storing finite words over `Fin 3`. -/
inductive TernTrie where
  | empty : TernTrie
  | node (ok : Bool) (c0 c1 c2 : TernTrie) : TernTrie

def TernTrie.mem : TernTrie → List (Fin 3) → Bool
  | .empty, _ => false
  | .node ok _ _ _, [] => ok
  | .node _ c0 c1 c2, a :: rest =>
    match a.val with
    | 0 => c0.mem rest
    | 1 => c1.mem rest
    | _ => c2.mem rest

/-- Exact ternary trie of all `49` factors of `nar` of length `≤ 6`. -/
def nar6Trie : TernTrie :=
  let E := TernTrie.empty
  let N := TernTrie.node
  N true
    (N true
      (N true E (N true (N true E (N true E E (N true E E E)) E) E (N true (N true (N true E E E) E E) E E)) E)
      (N true (N true E (N true E E (N true (N true E E E) E E)) E) E
        (N true (N true (N true E (N true E E E) E) (N true E E (N true E E E)) E) E E))
      E)
    (N true
      (N true E (N true E E (N true (N true (N true E E E) (N true E E E) E) E E)) E)
      E
      (N true (N true (N true E (N true (N true E E E) E (N true E E E)) E) (N true E E (N true (N true E E E) E E)) E) E E))
    (N true
      (N true (N true E (N true (N true E (N true E E E) E) E (N true (N true E E E) E E)) E)
        (N true E E (N true (N true (N true E E E) E E) E E)) E)
      E E)

/-- Peel off codewords from the left and right of `w` around a factor `u` of `applyMorph f w`. -/
private theorem factor_of_applyMorph_tight {α β : Type*} (f : α → List β)
    {u : List β} {w : List α} (hfac : IsFactor u (applyMorph f w)) :
    ∃ v : List α, IsFactor v w ∧
      ∃ p s : List β, applyMorph f v = p ++ u ++ s ∧
        (∀ a rest, v = a :: rest → p.length < (f a).length) ∧
        (∀ init b, v = init ++ [b] → s.length < (f b).length) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rcases hfac with ⟨p, s, heq⟩
    cases w with
    | nil =>
      refine ⟨[], ⟨[], [], by simp⟩, p, s, heq, ?_, ?_⟩
      · intro _ _ h; cases h
      · intro init b h; have := congrArg List.length h; simp at this
    | cons a rest =>
      by_cases hleft : (f a).length ≤ p.length
      · have hpref : f a ++ applyMorph f rest = p ++ (u ++ s) := by
          simpa [applyMorph_cons, List.append_assoc] using heq
        have hdrop : applyMorph f rest = p.drop (f a).length ++ u ++ s := by
          have := congrArg (List.drop (f a).length) hpref
          rw [List.drop_left, List.drop_append_of_le_length hleft] at this
          simpa [List.append_assoc] using this
        rcases ih rest.length (by simp at hn; omega) ⟨p.drop (f a).length, s, hdrop⟩ rfl with
          ⟨v, hv, p', s', heq', hl', hr'⟩
        rcases hv with ⟨wp, ws, rfl⟩
        exact ⟨v, ⟨a :: wp, ws, by simp⟩, p', s', heq', hl', hr'⟩
      · have hne : (a :: rest) ≠ [] := List.cons_ne_nil a rest
        let init := (a :: rest).dropLast
        let b := (a :: rest).getLast hne
        have hsplit : a :: rest = init ++ [b] := (List.dropLast_append_getLast hne).symm
        by_cases hright : (f b).length ≤ s.length
        · have heq2 : applyMorph f init ++ f b = (p ++ u) ++ s := by
            have h1 : applyMorph f (a :: rest) = applyMorph f init ++ f b := by
              conv_lhs => rw [hsplit]
              rw [applyMorph_append, applyMorph_singleton]
            rw [← h1]; simpa [List.append_assoc] using heq
          have hlen_init : (applyMorph f init).length = p.length + u.length + (s.length - (f b).length) := by
            have hl := congrArg List.length heq2
            simp only [List.length_append] at hl
            omega
          have htake : applyMorph f init = p ++ u ++ s.take (s.length - (f b).length) := by
            have h1 := congrArg (List.take (applyMorph f init).length) heq2
            rw [List.take_left, hlen_init] at h1
            have hp1 : p.length + u.length + (s.length - (f b).length) =
                (p ++ u).length + (s.length - (f b).length) := by simp
            rw [hp1, List.take_append] at h1
            have hpu : (p ++ u).take ((p ++ u).length + (s.length - (f b).length)) = p ++ u :=
              List.take_of_length_le (by omega)
            have hsub : (p ++ u).length + (s.length - (f b).length) - (p ++ u).length = s.length - (f b).length := by omega
            rw [hpu, hsub] at h1
            simpa [List.append_assoc] using h1
          have hinit_lt : init.length < n := by
            have hl := congrArg List.length hsplit
            simp only [List.length_cons, List.length_append] at hl
            simp only [List.length_cons] at hn
            omega
          rcases ih init.length hinit_lt ⟨p, s.take (s.length - (f b).length), htake⟩ rfl with
            ⟨v, hv, p', s', heq', hl', hr'⟩
          rcases hv with ⟨wp, ws, hinit_eq⟩
          exact ⟨v, ⟨wp, ws ++ [b], by rw [hsplit, hinit_eq]; simp [List.append_assoc]⟩, p', s', heq', hl', hr'⟩
        · refine ⟨a :: rest, ⟨[], [], by simp⟩, p, s, heq, ?_, ?_⟩
          · intro a' rest' h
            have ha' : a' = a := (List.cons.inj h).1.symm
            subst ha'; omega
          · intro init' b' h
            have hb' : b' = b := by
              have h1 := congrArg (fun l => l.getLast?) h
              have h2 := congrArg (fun l => l.getLast?) hsplit
              rw [h1] at h2
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton, Option.some.injEq] at h2
              exact h2
            subst hb'; omega

/-- Every factor of `applyMorph fNar w` of length `≤ 6` lies inside `applyMorph fNar v`
for some factor `v` of `w` of length `≤ 6`. -/
private theorem factor_of_applyMorph_fNar_le6 {u w : List (Fin 3)}
    (hu : u.length ≤ 6) (hfac : IsFactor u (applyMorph fNar w)) :
    ∃ v : List (Fin 3), IsFactor v w ∧ v.length ≤ 6 ∧ IsFactor u (applyMorph fNar v) := by
  rcases factor_of_applyMorph_tight fNar hfac with ⟨v, hv, p, s, heq, hleft, hright⟩
  refine ⟨v, hv, ?_, ⟨p, s, heq⟩⟩
  by_contra hgt
  push Not at hgt
  cases v with
  | nil => simp at hgt
  | cons a rest =>
    have hne : rest ≠ [] := by intro h0; subst h0; simp at hgt
    let mid := rest.dropLast
    let z := rest.getLast hne
    have hsp : rest = mid ++ [z] := (List.dropLast_append_getLast hne).symm
    have hfull : a :: rest = (a :: mid) ++ [z] := by simp [hsp]
    have hp := hleft a rest rfl
    have hs := hright (a :: mid) z hfull
    have hmid_len : 5 ≤ mid.length := by
      have hl := congrArg List.length hsp; simp at hl hgt; omega
    have hmid_img := applyMorph_length_ge fNar fNar_nonempty mid
    have hlen_eq : (applyMorph fNar (a :: rest)).length = p.length + u.length + s.length := by
      rw [heq]; simp [Nat.add_assoc]
    have hlen_split : (applyMorph fNar (a :: rest)).length =
        (fNar a).length + (applyMorph fNar mid).length + (fNar z).length := by
      rw [hfull, applyMorph_append, applyMorph_cons, applyMorph_singleton]; simp [Nat.add_assoc]
    -- Wait: with |mid| = 5, could |p| = 1, |s| = 1, |u| = 6? No: |fNar a| <= 2, |fNar z| <= 2, so
    -- |fNar a| + |applyMorph mid| + |fNar z| >= (p.len+1) + 5 + (s.len+1) = p.len + s.len + 7 > p.len + 6 + s.len!
    omega

private def checkAllNarFactorsLe6 (w : List (Fin 3)) : Bool :=
  (List.range (w.length + 1)).all fun i =>
    (List.range 7).all fun k =>
      if i + k ≤ w.length then nar6Trie.mem ((w.drop i).take k) else true

private theorem nar6Trie_of_checkAll {w u : List (Fin 3)}
    (hchk : checkAllNarFactorsLe6 w = true) (hu : u.length ≤ 6) (hfac : IsFactor u w) :
    nar6Trie.mem u = true := by
  rcases hfac with ⟨p, s, rfl⟩
  have hi : p.length < (p ++ u ++ s).length + 1 := by simp
  have hk : u.length < 7 := by omega
  have h1 := List.all_eq_true.mp hchk p.length (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 u.length (List.mem_range.mpr hk)
  have hle : p.length + u.length ≤ (p ++ u ++ s).length := by simp
  simp only [hle, ↓reduceIte] at h2
  have hext : ((p ++ u ++ s).drop p.length).take u.length = u := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  rwa [hext] at h2

private def nar6Words : List (List (Fin 3)) :=
  let rec go : ℕ → List (Fin 3) → TernTrie → List (List (Fin 3))
    | 0, _, _ => []
    | _, _, .empty => []
    | fuel + 1, pref, .node ok c0 c1 c2 =>
      (if ok then [pref] else []) ++
      go fuel (pref ++ [0]) c0 ++ go fuel (pref ++ [1]) c1 ++ go fuel (pref ++ [2]) c2
  go 8 [] nar6Trie

private theorem mem_nar6Words_of_trie :
    ∀ (fuel : ℕ) (pref u : List (Fin 3)) (t : TernTrie),
      u.length < fuel → t.mem u = true → pref ++ u ∈ nar6Words.go fuel pref t := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hlt; omega
  | succ fuel ih =>
    intro pref u t hlt hmem
    cases t with
    | empty => cases hmem
    | node ok c0 c1 c2 =>
      cases u with
      | nil =>
        simp only [TernTrie.mem] at hmem
        simp [nar6Words.go, hmem]
      | cons a rest =>
        simp only [List.length_cons] at hlt
        simp only [nar6Words.go, List.mem_append]
        have hlt' : rest.length < fuel := by omega
        fin_cases a
        · simp only [TernTrie.mem] at hmem
          have hm := ih (pref ++ [0]) rest c0 hlt' hmem
          left; left; right; simpa [List.append_assoc] using hm
        · simp only [TernTrie.mem] at hmem
          have hm := ih (pref ++ [1]) rest c1 hlt' hmem
          left; right; simpa [List.append_assoc] using hm
        · simp only [TernTrie.mem] at hmem
          have hm := ih (pref ++ [2]) rest c2 hlt' hmem
          right; simpa [List.append_assoc] using hm

private theorem nar6Trie_closed_fNar :
    nar6Words.all (fun v => checkAllNarFactorsLe6 (applyMorph fNar v)) = true :=
  rfl

private theorem nar6Trie_iterMorph_fNar (n : ℕ) :
    ∀ u : List (Fin 3), u.length ≤ 6 → IsFactor u (iterMorph fNar n [0]) →
      nar6Trie.mem u = true := by
  induction n with
  | zero =>
    intro u _ hfac
    rcases hfac with ⟨p, s, heq⟩
    have hlen : p.length + u.length + s.length = 1 := by
      have := congrArg List.length heq
      simp only [iterMorph, List.length_singleton, List.length_append] at this
      omega
    cases u with
    | nil => rfl
    | cons a t =>
      cases t with
      | nil =>
        cases p with
        | nil =>
          cases s with
          | nil =>
            simp only [iterMorph, List.nil_append, List.append_nil, List.cons.injEq] at heq
            rcases heq with ⟨rfl, _⟩; rfl
          | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
        | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
      | cons _ _ => simp only [List.length_cons] at hlen; omega
  | succ n ih =>
    intro u hu hfac
    rw [iterMorph_succ] at hfac
    rcases factor_of_applyMorph_fNar_le6 hu hfac with ⟨v, hv_fac, hv_len, hu_img⟩
    have hv_mem : nar6Trie.mem v = true := ih v hv_len hv_fac
    have hv_in : v ∈ nar6Words := by
      simpa [nar6Words] using mem_nar6Words_of_trie 8 [] v nar6Trie (by omega) hv_mem
    have hall := List.all_eq_true.mp nar6Trie_closed_fNar v hv_in
    exact nar6Trie_of_checkAll hall hu hu_img

/-- Every finite factor of `nar` of length `≤ 6` belongs to `nar6Trie`. -/
theorem isFactorInf_nar_le6 {u : List (Fin 3)} (hu : u.length ≤ 6)
    (hfac : IsFactorInf u nar) : nar6Trie.mem u = true := by
  rcases exists_iter_nar_of_isFactorInf hfac with ⟨n, hn⟩
  exact nar6Trie_iterMorph_fNar (n + 1) u hu hn

/-! ### 1-Letter Synchronization of `fNar` -/

/-- If `applyMorph fNar w = pref ++ a :: suf` with `a ≠ 1`, then `pref.length` is a
codeword boundary of `applyMorph fNar w`. -/
theorem fNar_boundary_of_ne_one :
    ∀ (w pref suf : List (Fin 3)) (a : Fin 3),
      applyMorph fNar w = pref ++ a :: suf → a ≠ 1 → IsBoundary fNar w pref.length := by
  intro w
  induction w with
  | nil =>
    intro pref suf a heq _
    simp only [applyMorph_nil] at heq
    have := congrArg List.length heq; simp at this
  | cons c rest ih =>
    intro pref suf a heq ha
    simp only [applyMorph_cons] at heq
    by_cases hp : pref.length = 0
    · have hpn : pref = [] := List.eq_nil_of_length_eq_zero hp
      subst hpn
      exact ⟨[], c :: rest, rfl, rfl⟩
    · by_cases hge : (fNar c).length ≤ pref.length
      · have htake : pref.take (fNar c).length = fNar c := by
          have h1 := congrArg (List.take (fNar c).length) heq
          rw [List.take_left, List.take_append_of_le_length hge] at h1
          exact h1.symm
        have hdrop : applyMorph fNar rest = pref.drop (fNar c).length ++ a :: suf := by
          have h1 := congrArg (List.drop (fNar c).length) heq
          rw [List.drop_left, List.drop_append_of_le_length hge] at h1
          exact h1
        rcases ih (pref.drop (fNar c).length) suf a hdrop ha with ⟨w₁, w₂, hreq, hl1⟩
        refine ⟨c :: w₁, w₂, by simp [hreq], ?_⟩
        simp only [applyMorph_cons, List.length_append, hl1, List.length_drop]
        omega
      · -- `0 < pref.length < (fNar c).length`, which forces `c = 0`, `pref = [0]`, `a = 1`, contradicting `ha`!
        fin_cases c
        · -- fNar 0 = [0, 1]
          dsimp only at hge heq
          have hplen : pref.length = 1 := by simp [fNar] at hge; omega
          cases pref with
          | nil => simp at hplen
          | cons x xs =>
            cases xs with
            | cons _ _ => simp at hplen
            | nil =>
              simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at heq
              exact (ha heq.2.1.symm).elim
        · change ¬ 1 ≤ pref.length at hge; omega
        · change ¬ 1 ≤ pref.length at hge; omega

/-- If `applyMorph fNar w = pref ++ [1] ++ suf`, then `pref.length + 1` is a
codeword boundary of `applyMorph fNar w` (since `1` only ends `fNar 0 = [0, 1]`). -/
theorem fNar_boundary_after_one :
    ∀ (w pref suf : List (Fin 3)),
      applyMorph fNar w = pref ++ 1 :: suf → IsBoundary fNar w (pref.length + 1) := by
  intro w
  induction w with
  | nil =>
    intro pref suf heq
    simp only [applyMorph_nil] at heq
    have := congrArg List.length heq; simp at this
  | cons c rest ih =>
    intro pref suf heq
    simp only [applyMorph_cons] at heq
    by_cases hge : (fNar c).length ≤ pref.length
    · have hdrop : applyMorph fNar rest = pref.drop (fNar c).length ++ 1 :: suf := by
        have h1 := congrArg (List.drop (fNar c).length) heq
        rw [List.drop_left, List.drop_append_of_le_length hge] at h1
        exact h1
      rcases ih (pref.drop (fNar c).length) suf hdrop with ⟨w₁, w₂, hreq, hl1⟩
      refine ⟨c :: w₁, w₂, by simp [hreq], ?_⟩
      simp only [applyMorph_cons, List.length_append, hl1, List.length_drop]
      omega
    · fin_cases c
      · -- fNar 0 = [0, 1]
        cases pref with
        | nil => simp [fNar] at heq
        | cons x xs =>
          cases xs with
          | nil => exact ⟨[0], rest, rfl, by simp [fNar]⟩
          | cons _ _ => simp [fNar] at hge
      · cases pref with
        | nil => simp [fNar] at heq
        | cons _ _ => simp [fNar] at hge
      · cases pref with
        | nil => simp [fNar] at heq
        | cons _ _ => simp [fNar] at hge

/-- If `applyMorph fNar w = pref ++ [a] ++ suf` with `a ≠ 0`, then `pref.length + 1` is a
codeword boundary of `applyMorph fNar w` (since only `0` can precede an internal cut). -/
theorem fNar_boundary_after_ne_zero :
    ∀ (w pref suf : List (Fin 3)) (a : Fin 3),
      applyMorph fNar w = pref ++ [a] ++ suf → a ≠ 0 → IsBoundary fNar w (pref.length + 1) := by
  intro w pref suf a heq ha
  cases suf with
  | nil =>
    refine ⟨w, [], by simp, ?_⟩
    have := congrArg List.length heq; simp at this; omega
  | cons b bs =>
    by_cases hb : b = 1
    · subst hb
      -- Wait: if `b = 1` follows `a`, then `a` MUST be `0`! Contradiction with `ha`!
      exfalso
      have hb_end := fNar_boundary_after_one w (pref ++ [a]) bs (by simpa [List.append_assoc] using heq)
      -- Actually prove directly by induction that `1` is always preceded by `0` in `applyMorph fNar w`!
      have h01 : ∀ (u p s : List (Fin 3)), applyMorph fNar u = p ++ a :: 1 :: s → a = 0 := by
        intro u; induction u with
        | nil => intro p s h; simp [applyMorph] at h
        | cons c t iht =>
          intro p s h; simp only [applyMorph_cons] at h
          by_cases hge : (fNar c).length ≤ p.length
          · have hd := congrArg (List.drop (fNar c).length) h
            rw [List.drop_left, List.drop_append_of_le_length hge] at hd
            exact iht (p.drop (fNar c).length) s hd
          · fin_cases c
            · cases p with
              | nil => simp [fNar] at h; exact h.1.symm
              | cons _ xs =>
                cases xs with
                | nil =>
                  simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at h
                  have h1 : applyMorph fNar t = 1 :: s := h.2.2
                  cases t with
                  | nil => simp [applyMorph] at h1
                  | cons d ds => fin_cases d <;> simp [applyMorph_cons, fNar] at h1
                | cons _ _ => simp [fNar] at hge
            · cases p with
              | nil =>
                simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at h
                cases t with
                | nil => simp [applyMorph] at h
                | cons d ds => fin_cases d <;> simp [applyMorph_cons, fNar] at h
              | cons _ _ => simp [fNar] at hge
            · cases p with
              | nil =>
                simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at h
                cases t with
                | nil => simp [applyMorph] at h
                | cons d ds => fin_cases d <;> simp [applyMorph_cons, fNar] at h
              | cons _ _ => simp [fNar] at hge
      exact ha (h01 w pref bs (by simpa [List.append_assoc] using heq))
    · have := fNar_boundary_of_ne_one w (pref ++ [a]) bs b (by simpa [List.append_assoc] using heq) hb
      simpa using this

/-- Exact deterministic left-to-right parser for `applyMorph fNar` (`0 ↦ 01, 1 ↦ 2, 2 ↦ 0`). -/
def parseNar : List (Fin 3) → Option (List (Fin 3))
  | [] => some []
  | 2 :: rest => (parseNar rest).map (1 :: ·)
  | 0 :: 1 :: rest => (parseNar rest).map (0 :: ·)
  | 0 :: rest => (parseNar rest).map (2 :: ·)
  | 1 :: _ => none

theorem parseNar_applyMorph (w : List (Fin 3)) :
    parseNar (applyMorph fNar w) = some w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    fin_cases a
    · simp only [applyMorph_cons, fNar, List.cons_append, List.nil_append, parseNar, ih, Option.map_some]; rfl
    · simp only [applyMorph_cons, fNar, List.cons_append, List.nil_append, parseNar, ih, Option.map_some]; rfl
    · cases t with
      | nil => rfl
      | cons b bs =>
        fin_cases b
        · simp only [applyMorph_cons, fNar, List.cons_append, List.nil_append] at ih ⊢
          rw [show (0 : Fin 3) :: 0 :: 1 :: applyMorph fNar bs = 0 :: (0 :: 1 :: applyMorph fNar bs) from rfl]
          simp only [parseNar, ih, Option.map_some]; rfl
        · simp only [applyMorph_cons, fNar, List.cons_append, List.nil_append] at ih ⊢
          rw [show parseNar (0 :: 2 :: applyMorph fNar bs) = (parseNar (2 :: applyMorph fNar bs)).map (2 :: ·) from rfl, ih]
          rfl
        · simp only [applyMorph_cons, fNar, List.cons_append, List.nil_append] at ih ⊢
          rw [show parseNar (0 :: 0 :: applyMorph fNar bs) = (parseNar (0 :: applyMorph fNar bs)).map (2 :: ·) from rfl, ih]
          rfl

theorem parseNar_sound {u w : List (Fin 3)} (h : parseNar u = some w) :
    applyMorph fNar w = u := by
  fun_induction parseNar u generalizing w with
  | case1 => cases h; rfl
  | case2 rest ih =>
    cases hp : parseNar rest with
    | none => simp [hp] at h
    | some w' =>
      simp only [hp, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_cons, fNar, ih hp]
  | case3 rest ih =>
    cases hp : parseNar rest with
    | none => simp [hp] at h
    | some w' =>
      simp only [hp, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_cons, fNar, ih hp]
  | case4 rest hnot1 ih =>
    cases hp : parseNar rest with
    | none => simp [hp] at h
    | some w' =>
      simp only [hp, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_cons, fNar, ih hp]
  | case5 => cases h

/-- Fuel-bounded recursive factor predicate for `nar` using `nar6Trie` + 1-letter desub. -/
def inNarF_go : ℕ → List (Fin 3) → Bool
  | 0, u => nar6Trie.mem u
  | fuel + 1, u =>
    if u.length ≤ 6 then nar6Trie.mem u
    else
      let cL := if u.head? == some 1 then 1 else 0
      let cR := if u.getLast? == some 0 then u.length - 1 else u.length
      match parseNar ((u.drop cL).take (cR - cL)) with
      | none => false
      | some mid =>
        let ls : List (List (Fin 3)) := if cL == 1 then [[0]] else [[]]
        let rs : List (List (Fin 3)) := if cR < u.length then [[0], [2]] else [[]]
        ls.any fun l => rs.any fun r => inNarF_go fuel (l ++ mid ++ r)

def inNarF (u : List (Fin 3)) : Bool :=
  inNarF_go u.length u

/-- **Long-Factor 1-Letter Synchronization Decomposition for `nar`**:
Every factor `X` of `nar` of length `≥ 3` decomposes cleanly as
`X = s ++ applyMorph fNar X' ++ p` with `s ∈ [[], [1]]`, `p ∈ [[], [0]]`, `X' ≠ []`,
`X'.length < X.length`, aligned with codeword boundaries in EVERY occurrence! -/
def narPS : List (List (Fin 3)) := [[], [1]]
def narPP : List (List (Fin 3)) := [[], [0]]

def narHeadSi (X : List (Fin 3)) : Fin 2 :=
  if X.head? == some 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩

def narLastPi (X : List (Fin 3)) : Fin 2 :=
  if X.getLast? == some 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

theorem nar_long_decomp_exact {X : List (Fin 3)} (hlen : 3 ≤ X.length) (hfac : IsFactorInf X nar) :
    let si := narHeadSi X
    let pi := narLastPi X
    ∃ X' : List (Fin 3),
      X' ≠ [] ∧
      X'.length < X.length ∧
      X = narPS[si.val] ++ applyMorph fNar X' ++ narPP[pi.val] ∧
      ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ X ++ suf →
        IsBoundary fNar w (pref.length + (narPS[si.val]).length) ∧
        IsBoundary fNar w (pref.length + (narPS[si.val]).length + (applyMorph fNar X').length) := by
  dsimp only
  let si := narHeadSi X
  let pi := narLastPi X
  let cL := (narPS[si.val]).length
  let cR := X.length - (narPP[pi.val]).length
  have hcL_le : cL ≤ 1 := by dsimp [cL, si, narHeadSi]; split <;> simp [narPS]
  have hcR_ge : 2 ≤ cR := by dsimp [cR, pi, narLastPi]; split <;> simp [narPP] <;> omega
  have hbd_all : ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ X ++ suf →
      IsBoundary fNar w (pref.length + cL) ∧ IsBoundary fNar w (pref.length + cR) := by
    intro w pref suf heq
    constructor
    · cases hX : X with
      | nil => simp [hX] at hlen
      | cons x xs =>
        by_cases hx : x = 1
        · subst hx
          have hsi : cL = 1 := by simp [cL, si, narHeadSi, hX, narPS]
          rw [hsi]
          exact fNar_boundary_after_one w pref (xs ++ suf) (by simpa [hX, List.append_assoc] using heq)
        · have hsi : cL = 0 := by
            have hbq : ((some x : Option (Fin 3)) == some 1) = false := by
              simp [beq_false_of_ne hx]
            simp [cL, si, narHeadSi, hX, hbq, narPS]
          rw [hsi, Nat.add_zero]
          exact fNar_boundary_of_ne_one w pref (xs ++ suf) x (by simpa [hX, List.append_assoc] using heq) hx
    · have hXne : X ≠ [] := by intro h0; subst h0; simp at hlen
      let init := X.dropLast
      have hXsp : X = init ++ [X.getLast hXne] := (List.dropLast_append_getLast hXne).symm
      have hlast : X.getLast? = some (X.getLast hXne) := List.getLast?_eq_some_getLast hXne
      have hinit_len : init.length + 1 = X.length := by
        have := congrArg List.length hXsp; simp at this; omega
      by_cases hz : X.getLast hXne = 0
      · have hpi : cR = init.length := by simp [cR, pi, narLastPi, hlast, hz, narPP]; omega
        rw [hpi]
        have heq' : applyMorph fNar w = (pref ++ init) ++ (0 : Fin 3) :: suf := by
          rw [heq, hXsp, hz]; simp [List.append_assoc]
        have hb := fNar_boundary_of_ne_one w (pref ++ init) suf 0 heq' (by decide)
        simpa [List.length_append] using hb
      · have hbq : ((some (X.getLast hXne) : Option (Fin 3)) == some 0) = false := by
          simp [beq_false_of_ne hz]
        have hpi : cR = init.length + 1 := by simp [cR, pi, narLastPi, hlast, hbq, narPP]; omega
        rw [hpi]
        have heq' : applyMorph fNar w = (pref ++ init) ++ [X.getLast hXne] ++ suf := by
          conv_lhs => rw [heq, hXsp]
          simp [List.append_assoc]
        have hb := fNar_boundary_after_ne_zero w (pref ++ init) suf (X.getLast hXne) heq' hz
        simpa [List.length_append, Nat.add_assoc] using hb
  rcases exists_iter_nar_of_isFactorInf hfac with ⟨k, ⟨pref0, suf0, heq0⟩⟩
  have hbd0 := hbd_all (iterMorph fNar k [0]) pref0 suf0 heq0
  rcases boundary_slice fNar_nonempty (by omega) hbd0.1 hbd0.2 with
    ⟨w₁, X', w₂, hw_eq, hl1, hl2, hmid_eq⟩
  have hslice : ((applyMorph fNar (iterMorph fNar k [0])).drop (pref0.length + cL)).take
      ((pref0.length + cR) - (pref0.length + cL)) = (X.drop cL).take (cR - cL) := by
    have hsub : pref0.length + cR - (pref0.length + cL) = cR - cL := by omega
    rw [hsub, heq0, List.append_assoc, ← List.drop_drop, List.drop_left,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  rw [hslice] at hmid_eq
  have hX_split : X = narPS[si.val] ++ applyMorph fNar X' ++ narPP[pi.val] := by
    have htakeL : X.take cL = narPS[si.val] := by
      cases hX : X with
      | nil => simp [hX] at hlen
      | cons x xs =>
        by_cases hx : x = 1
        · subst hx; simp [cL, si, narHeadSi, hX, narPS]
        · have hbq : ((some x : Option (Fin 3)) == some 1) = false := by simp [beq_false_of_ne hx]
          simp [cL, si, narHeadSi, hX, hbq, narPS]
    have hdropR : X.drop cR = narPP[pi.val] := by
      have hXne : X ≠ [] := by intro h0; subst h0; simp at hlen
      let init := X.dropLast
      have hXsp : X = init ++ [X.getLast hXne] := (List.dropLast_append_getLast hXne).symm
      have hlast : X.getLast? = some (X.getLast hXne) := List.getLast?_eq_some_getLast hXne
      have hinit_len : init.length + 1 = X.length := by
        have := congrArg List.length hXsp; simp at this; omega
      by_cases hz : X.getLast hXne = 0
      · have hpi : pi = ⟨1, by decide⟩ := by simp [pi, narLastPi, hlast, hz]
        have hcR : cR = init.length := by simp [cR, hpi, narPP]; omega
        rw [hXsp, hcR, List.drop_left, hz, hpi]; rfl
      · have hbq : ((some (X.getLast hXne) : Option (Fin 3)) == some 0) = false := by simp [beq_false_of_ne hz]
        have hpi : pi = ⟨0, by decide⟩ := by simp [pi, narLastPi, hlast, hbq]
        have hcR : cR = X.length := by simp [cR, hpi, narPP]
        rw [hcR, List.drop_length, hpi]; rfl
    have hmid_full : X.take cL ++ (X.drop cL).take (cR - cL) ++ X.drop cR = X := by
      have h1 : (X.drop cL).take (cR - cL) ++ X.drop cR = X.drop cL := by
        have hd : X.drop cR = (X.drop cL).drop (cR - cL) := by
          rw [List.drop_drop]; congr 1; omega
        rw [hd, List.take_append_drop]
      rw [List.append_assoc, h1, List.take_append_drop]
    rw [← htakeL, hmid_eq, ← hdropR, hmid_full]
  have hX'_len_eq : (applyMorph fNar X').length = cR - cL := by
    rw [hmid_eq]; simp; omega
  have hX'_ne : X' ≠ [] := by
    intro h0; subst h0; simp only [applyMorph_nil, List.length_nil] at hX'_len_eq; omega
  have hX'_valid : ValidNar X' :=
    validNar_of_isFactor (validNar_iterMorph_fNar k) ⟨w₁, w₂, hw_eq⟩
  have hX'_lt : X'.length < X.length := by
    have hge := applyMorph_length_ge fNar fNar_nonempty X'
    by_cases hsp : cL + (narPP[pi.val]).length ≥ 1
    · omega
    · have hlen_eq : (applyMorph fNar X').length = X.length := by omega
      by_cases h3 : 3 ≤ X'.length
      · have := fNar_strictly_expanding_on_validNar hX'_valid h3; omega
      · omega
  refine ⟨X', hX'_ne, hX'_lt, hX_split, ?_⟩
  intro w pref suf heq
  have hbd := hbd_all w pref suf heq
  have hposR : pref.length + (narPS[si.val]).length + (applyMorph fNar X').length = pref.length + cR := by
    have hcL_def : cL = (narPS[si.val]).length := rfl
    omega
  exact ⟨hbd.1, hposR ▸ hbd.2⟩

theorem nar_long_decomp {X : List (Fin 3)} (hlen : 3 ≤ X.length) (hfac : IsFactorInf X nar) :
    ∃ (si pi : Fin 2) (X' : List (Fin 3)),
      X' ≠ [] ∧ X'.length < X.length ∧
      X = narPS[si.val] ++ applyMorph fNar X' ++ narPP[pi.val] ∧
      ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ X ++ suf →
        IsBoundary fNar w (pref.length + (narPS[si.val]).length) ∧
        IsBoundary fNar w (pref.length + (narPS[si.val]).length + (applyMorph fNar X').length) := by
  rcases nar_long_decomp_exact hlen hfac with ⟨X', h1, h2, h3, h4⟩
  exact ⟨narHeadSi X, narLastPi X, X', h1, h2, h3, h4⟩

private theorem applyMorph_fNar_length_le (w : List (Fin 3)) :
    (applyMorph fNar w).length ≤ 2 * w.length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    have ha : (fNar a).length ≤ 2 := by fin_cases a <;> decide
    simp only [applyMorph_cons, List.length_append, List.length_cons]; omega

private theorem fNar_last_letter_eq {a : Fin 3} {w : List (Fin 3)} (hw : [a] <:+ applyMorph fNar w) :
    ∃ init b, w = init ++ [b] ∧ [a] <:+ fNar b := by
  cases w with
  | nil =>
    rcases hw with ⟨p, hp⟩
    simp only [applyMorph_nil, List.append_eq_nil_iff] at hp; cases hp.2
  | cons x xs =>
    have hne : (x :: xs) ≠ [] := List.cons_ne_nil x xs
    let init := (x :: xs).dropLast
    let b := (x :: xs).getLast hne
    have hsp : x :: xs = init ++ [b] := (List.dropLast_append_getLast hne).symm
    refine ⟨init, b, hsp, ?_⟩
    rw [hsp, applyMorph_append, applyMorph_singleton] at hw
    rcases hw with ⟨p, hp⟩
    have hb_ge : 1 ≤ (fNar b).length := List.length_pos_of_ne_nil (fNar_nonempty b)
    have hplen : (applyMorph fNar init).length ≤ p.length := by
      have := congrArg List.length hp; simp at this; omega
    have hd := congrArg (List.drop (applyMorph fNar init).length) hp
    rw [List.drop_left, List.drop_append_of_le_length hplen] at hd
    exact ⟨p.drop (applyMorph fNar init).length, hd⟩

private theorem fNar_first_letter_eq {a : Fin 3} {w : List (Fin 3)} (hw : [a] <+: applyMorph fNar w) :
    ∃ b tail, w = b :: tail ∧ [a] <+: fNar b := by
  cases w with
  | nil =>
    rcases hw with ⟨s, hs⟩
    simp only [applyMorph_nil, List.append_eq_nil_iff] at hs; cases hs.1
  | cons b tail =>
    refine ⟨b, tail, rfl, ?_⟩
    rcases hw with ⟨s, hs⟩
    simp only [applyMorph_cons] at hs
    have hb_ge : 1 ≤ (fNar b).length := List.length_pos_of_ne_nil (fNar_nonempty b)
    refine ⟨s.take ((fNar b).length - 1), ?_⟩
    have h1 : [a] ++ s.take ((fNar b).length - 1) = ([a] ++ s).take (fNar b).length := by
      rw [List.take_append, List.take_of_length_le (l := [a]) (by simp; omega)]
      simp
    rw [h1, hs, List.take_left]

/-- Soundness of `inNarF`: every finite factor of `nar` passes `inNarF`. -/
private theorem inNarF_go_sound (n : ℕ) :
    ∀ u : List (Fin 3), u.length ≤ n → IsFactorInf u nar → inNarF_go n u = true := by
  induction n with
  | zero => intro u hu hfac; exact isFactorInf_nar_le6 (by omega) hfac
  | succ n ih =>
    intro u hu hfac
    unfold inNarF_go
    by_cases h6 : u.length ≤ 6
    · simp only [h6, ↓reduceIte]; exact isFactorInf_nar_le6 h6 hfac
    · simp only [h6, ↓reduceIte]
      have h7 : 7 ≤ u.length := by omega
      rcases nar_long_decomp_exact (by omega) hfac with ⟨mid, hne, _, heq_u, hbd_all⟩
      let cL := if u.head? == some 1 then 1 else 0
      let cR := if u.getLast? == some 0 then u.length - 1 else u.length
      have hcL_eq : cL = (narPS[(narHeadSi u).val]).length := by
        dsimp [cL, narHeadSi]; split <;> rfl
      have hcR_eq : cR = u.length - (narPP[(narLastPi u).val]).length := by
        dsimp [cR, narLastPi]; split <;> simp [narPP]
      have hmid_slice : (u.drop cL).take (cR - cL) = applyMorph fNar mid := by
        have hlen_u : u.length = cL + (applyMorph fNar mid).length + (narPP[(narLastPi u).val]).length := by
          have := congrArg List.length heq_u
          simp only [List.length_append] at this
          omega
        have hsub : cR - cL = (applyMorph fNar mid).length := by omega
        rw [hsub, heq_u, hcL_eq, List.append_assoc, List.drop_left, List.take_left]
      rw [hmid_slice, parseNar_applyMorph]
      rcases exists_iter_nar_of_isFactorInf hfac with ⟨k, ⟨pref, suf, heq_w⟩⟩
      let w := iterMorph fNar k [0]
      have hbd := hbd_all w pref suf heq_w
      rcases boundary_slice fNar_nonempty (by omega) hbd.1 hbd.2 with
        ⟨w₁, mid', w₂, hw_eq, hl1, hl2, hmid'_eq⟩
      have hslice' : ((applyMorph fNar w).drop (pref.length + (narPS[(narHeadSi u).val]).length)).take
          (pref.length + (narPS[(narHeadSi u).val]).length + (applyMorph fNar mid).length -
            (pref.length + (narPS[(narHeadSi u).val]).length)) = applyMorph fNar mid := by
        have hsub : pref.length + (narPS[(narHeadSi u).val]).length + (applyMorph fNar mid).length -
            (pref.length + (narPS[(narHeadSi u).val]).length) = (applyMorph fNar mid).length := by omega
        rw [hsub]
        have heq_f : applyMorph fNar w =
            (pref ++ narPS[(narHeadSi u).val]) ++ (applyMorph fNar mid ++ (narPP[(narLastPi u).val] ++ suf)) := by
          conv_lhs => rw [heq_w, heq_u]
          simp [List.append_assoc]
        have hplen : (pref ++ narPS[(narHeadSi u).val]).length = pref.length + (narPS[(narHeadSi u).val]).length := by simp
        rw [heq_f, ← hplen, List.drop_left, List.take_left]
      rw [hslice'] at hmid'_eq
      have hmid_eq : mid' = mid := applyMorph_fNar_injective hmid'_eq
      rw [hmid_eq] at hw_eq hl2
      -- Extract left letter `l` (`[]` or `[0]`) and right letter `r` (`[]` or `[0]`/`[2]`)
      have hexL : ∃ l ∈ (if cL == 1 then [[0]] else [[]]), l <:+ w₁ ∧ l.length = cL := by
        by_cases hc1 : cL = 1
        · have hps1 : narPS[(narHeadSi u).val] = [1] := by
            by_cases hh : (u.head? == some 1) = true
            · simp [narHeadSi, hh, narPS]
            · simp [cL, hh] at hc1
          have h1_suf : [(1 : Fin 3)] <:+ applyMorph fNar w₁ := by
            have heq_f : applyMorph fNar w =
                (pref ++ [1]) ++ (applyMorph fNar mid ++ narPP[(narLastPi u).val] ++ suf) := by
              conv_lhs => rw [heq_w, heq_u, hps1]
              simp [List.append_assoc]
            have ht := congrArg (List.take (applyMorph fNar w₁).length) heq_f
            have hwt : (applyMorph fNar w).take (applyMorph fNar w₁).length = applyMorph fNar w₁ := by
              rw [hw_eq, applyMorph_append, applyMorph_append, List.append_assoc, List.take_left]
            rw [hwt] at ht
            have hlenL : (pref ++ [(1 : Fin 3)]).length = (applyMorph fNar w₁).length := by
              rw [hl1, hps1]; simp
            rw [← hlenL, List.take_left] at ht
            exact ⟨pref, ht.symm⟩
          rcases fNar_last_letter_eq h1_suf with ⟨init, b, hw1_eq, hb1⟩
          have hb0 : b = 0 := by
            fin_cases b
            · rfl
            · exact absurd hb1 (by decide)
            · exact absurd hb1 (by decide)
          subst hb0
          exact ⟨[0], by simp [hc1], ⟨init, hw1_eq.symm⟩, by simp [hc1]⟩
        · have hc0 : cL = 0 := by
            by_cases hh : (u.head? == some 1) = true
            · simp [cL, hh] at hc1
            · simp [cL, hh]
          exact ⟨[], by simp [hc0], List.nil_suffix, by simp [hc0]⟩
      have hexR : ∃ r ∈ (if cR < u.length then [[0], [2]] else [[]]), r <+: w₂ ∧ r.length = u.length - cR := by
        by_cases hcr : cR < u.length
        · have hpp1 : narPP[(narLastPi u).val] = [0] := by
            by_cases hl : (u.getLast? == some 0) = true
            · simp [narLastPi, hl, narPP]
            · simp [cR, hl] at hcr
          have h0_pref : [(0 : Fin 3)] <+: applyMorph fNar w₂ := by
            have heq_f : applyMorph fNar w =
                (pref ++ narPS[(narHeadSi u).val] ++ applyMorph fNar mid) ++ ([0] ++ suf) := by
              conv_lhs => rw [heq_w, heq_u, hpp1]
              simp [List.append_assoc]
            have hd := congrArg (List.drop (applyMorph fNar (w₁ ++ mid)).length) heq_f
            have hwd : (applyMorph fNar w).drop (applyMorph fNar (w₁ ++ mid)).length = applyMorph fNar w₂ := by
              have happ : applyMorph fNar w = applyMorph fNar (w₁ ++ mid) ++ applyMorph fNar w₂ := by
                rw [hw_eq, applyMorph_append]
              rw [happ, List.drop_left]
            rw [hwd] at hd
            have hlenR : (pref ++ narPS[(narHeadSi u).val] ++ applyMorph fNar mid).length =
                (applyMorph fNar (w₁ ++ mid)).length := by
              rw [hl2]; simp only [List.length_append]
            rw [← hlenR, List.drop_left] at hd
            exact ⟨suf, hd.symm⟩
          rcases fNar_first_letter_eq h0_pref with ⟨b, tail, hw2_eq, hb0⟩
          have hcr_sub : u.length - cR = 1 := by
            by_cases hl : (u.getLast? == some 0) = true
            · simp [cR, hl]; omega
            · simp [cR, hl] at hcr
          fin_cases b
          · exact ⟨[0], by simp [hcr], ⟨tail, hw2_eq.symm⟩, by simp [hcr_sub]⟩
          · exact absurd hb0 (by decide)
          · exact ⟨[2], by simp [hcr], ⟨tail, hw2_eq.symm⟩, by simp [hcr_sub]⟩
        · have hcreq : cR = u.length := by
            by_cases hl : (u.getLast? == some 0) = true
            · exfalso; simp only [cR, hl, ↓reduceIte] at hcr; omega
            · simp [cR, hl]
          exact ⟨[], by simp [hcr], List.nil_prefix, by simp [hcreq]⟩
      rcases hexL with ⟨l, hl_mem, ⟨w₁', hw₁'⟩, hl_len⟩
      rcases hexR with ⟨r, hr_mem, ⟨w₂', hw₂'⟩, hr_len⟩
      rw [List.any_eq_true]; refine ⟨l, hl_mem, ?_⟩
      rw [List.any_eq_true]; refine ⟨r, hr_mem, ?_⟩
      have hmid_val : ValidNar mid := validNar_of_isFactor (validNar_iterMorph_fNar k) ⟨w₁, w₂, hw_eq⟩
      have hmid_img_len : (applyMorph fNar mid).length = u.length - cL - (u.length - cR) := by
        have := congrArg List.length heq_u; simp only [List.length_append] at this; omega
      have hmid_ge3 : 3 ≤ mid.length := by
        have h2 := applyMorph_fNar_length_le mid
        have hcL1 : cL ≤ 1 := by dsimp [cL]; split <;> omega
        have hcR1 : u.length - cR ≤ 1 := by dsimp [cR]; split <;> omega
        omega
      have hmid_lt : mid.length < (applyMorph fNar mid).length :=
        fNar_strictly_expanding_on_validNar hmid_val hmid_ge3
      apply ih (l ++ mid ++ r)
      · simp only [List.length_append]; omega
      · apply isFactorInf_nar_of_iter (n := k)
        exact ⟨w₁', w₂', by rw [← hw₁', ← hw₂'] at hw_eq; simpa [w, List.append_assoc] using hw_eq⟩

/-- Every finite factor of `nar` passes `inNarF`. -/
theorem isFactorInf_nar_imp_inNarF {u : List (Fin 3)} (h : IsFactorInf u nar) :
    inNarF u = true :=
  inNarF_go_sound u.length u (Nat.le_refl _) h

end NarTrieAndSync

section NarNeighborMasksAndCovers

/-- 3-bit neighbor mask over `Fin 3` (`7` = all 3 letters allowed). -/
def hasBit3 (m : ℕ) (a : Fin 3) : Bool :=
  match a.val with
  | 0 => m % 2 == 1
  | 1 => (m / 2) % 2 == 1
  | _ => (m / 4) % 2 == 1

theorem hasBit3_seven (a : Fin 3) : hasBit3 7 a = true := by
  fin_cases a <;> rfl

def validBothNar (u : List (Fin 3)) (lmask rmask : ℕ) : Bool :=
  (List.finRange 3).any fun a =>
    hasBit3 lmask a &&
    (List.finRange 3).any fun b =>
      hasBit3 rmask b && inNarF (a :: u ++ [b])

theorem validBothNar_sound {u : List (Fin 3)} {lmask rmask : ℕ} {a b : Fin 3}
    (ha : hasBit3 lmask a = true) (hb : hasBit3 rmask b = true)
    (hfac : IsFactorInf (a :: u ++ [b]) nar) :
    validBothNar u lmask rmask = true := by
  unfold validBothNar
  rw [List.any_eq_true]
  refine ⟨a, List.mem_finRange a, ?_⟩
  simp only [ha, Bool.true_and, List.any_eq_true]
  have hin : inNarF (a :: (u ++ [b])) = true := by
    simpa [List.cons_append] using isFactorInf_nar_imp_inNarF hfac
  exact ⟨b, List.mem_finRange b, by simp [hb, hin]⟩

def normLmaskNar (l : List (Fin 3)) (lmask : ℕ) : ℕ :=
  let v0 := inNarF (0 :: l)
  let v1 := inNarF (1 :: l)
  let v2 := inNarF (2 :: l)
  let b0 := hasBit3 lmask 0 && v0
  let b1 := hasBit3 lmask 1 && v1
  let b2 := hasBit3 lmask 2 && v2
  let valid := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
  let allV := (if v0 then 1 else 0) + (if v1 then 2 else 0) + (if v2 then 4 else 0)
  if valid == 0 then 0 else if valid == allV then 7 else valid

def normRmaskNar (r : List (Fin 3)) (rmask : ℕ) : ℕ :=
  let v0 := inNarF (r ++ [0])
  let v1 := inNarF (r ++ [1])
  let v2 := inNarF (r ++ [2])
  let b0 := hasBit3 rmask 0 && v0
  let b1 := hasBit3 rmask 1 && v1
  let b2 := hasBit3 rmask 2 && v2
  let valid := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
  let allV := (if v0 then 1 else 0) + (if v1 then 2 else 0) + (if v2 then 4 else 0)
  if valid == 0 then 0 else if valid == allV then 7 else valid

private theorem mask3_norm_aux (v0 v1 v2 h0 h1 h2 : Bool) (a : Fin 3) :
    let b0 := h0 && v0; let b1 := h1 && v1; let b2 := h2 && v2
    let valid := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
    let allV := (if v0 then 1 else 0) + (if v1 then 2 else 0) + (if v2 then 4 else 0)
    let res := if valid == 0 then 0 else if valid == allV then 7 else valid
    (match a.val with | 0 => b0 | 1 => b1 | _ => b2) = true →
    res ≠ 0 ∧ hasBit3 res a = true := by
  revert v0 v1 v2 h0 h1 h2 a; decide

theorem normLmaskNar_sound {l : List (Fin 3)} {lmask : ℕ} {a : Fin 3}
    (ha : hasBit3 lmask a = true) (hfac : IsFactorInf (a :: l) nar) :
    normLmaskNar l lmask ≠ 0 ∧ hasBit3 (normLmaskNar l lmask) a = true := by
  have hin : inNarF (a :: l) = true := isFactorInf_nar_imp_inNarF hfac
  apply mask3_norm_aux (inNarF (0 :: l)) (inNarF (1 :: l)) (inNarF (2 :: l))
    (hasBit3 lmask 0) (hasBit3 lmask 1) (hasBit3 lmask 2) a
  fin_cases a <;> exact Bool.and_eq_true _ _ |>.mpr ⟨ha, hin⟩

theorem normRmaskNar_sound {r : List (Fin 3)} {rmask : ℕ} {b : Fin 3}
    (hb : hasBit3 rmask b = true) (hfac : IsFactorInf (r ++ [b]) nar) :
    normRmaskNar r rmask ≠ 0 ∧ hasBit3 (normRmaskNar r rmask) b = true := by
  have hin : inNarF (r ++ [b]) = true := isFactorInf_nar_imp_inNarF hfac
  apply mask3_norm_aux (inNarF (r ++ [0])) (inNarF (r ++ [1])) (inNarF (r ++ [2]))
    (hasBit3 rmask 0) (hasBit3 rmask 1) (hasBit3 rmask 2) b
  fin_cases b <;> exact Bool.and_eq_true _ _ |>.mpr ⟨hb, hin⟩

/-- Right-to-left parser of `t.reverse` for `lcovNar`: returns `(revUpper, openOne)`. -/
def parseNarRev : List (Fin 3) → Option (List (Fin 3) × Bool)
  | [] => some ([], false)
  | 2 :: rest => (parseNarRev rest).map fun (u, o) => (1 :: u, o)
  | 0 :: rest => (parseNarRev rest).map fun (u, o) => (2 :: u, o)
  | [1] => some ([0], true)
  | 1 :: 0 :: rest => (parseNarRev rest).map fun (u, o) => (0 :: u, o)
  | 1 :: _ => none

/-- Exact lossless left cover `lcovNar` for `(t, lmask)` under `fNar`. -/
def lcovNar (t : List (Fin 3)) (lmask : ℕ) : Option (List (Fin 3) × ℕ) :=
  match parseNarRev t.reverse with
  | none => none
  | some (revU, true) =>
    let u := revU.reverse
    if hasBit3 lmask 0 && inNarF u then some (u, 7) else none
  | some (revU, false) =>
    let u := revU.reverse
    let nmask := (if hasBit3 lmask 1 then 1 else 0) +
                 (if hasBit3 lmask 2 then 2 else 0) +
                 (if hasBit3 lmask 0 then 4 else 0)
    let nm := normLmaskNar u nmask
    if nm == 0 then none else some (u, nm)

private theorem fNar_cancel_last_one {u w : List (Fin 3)}
    (h : u ++ [1] <:+ applyMorph fNar w) :
    ∃ init : List (Fin 3), w = init ++ [0] ∧ u <:+ applyMorph fNar init ++ [0] := by
  have h1 : [(1 : Fin 3)] <:+ applyMorph fNar w := by
    rcases h with ⟨p, hp⟩; exact ⟨p ++ u, by simpa [List.append_assoc] using hp⟩
  rcases fNar_last_letter_eq h1 with ⟨init, b, hw, hb⟩
  have hb0 : b = 0 := by
    fin_cases b
    · rfl
    · exact absurd hb (by decide)
    · exact absurd hb (by decide)
  subst hb0
  refine ⟨init, hw, ?_⟩
  rcases h with ⟨p, hp⟩
  rw [hw, applyMorph_append, applyMorph_singleton] at hp
  have hcancel : (p ++ u) ++ [1] = (applyMorph fNar init ++ [0]) ++ [1] := by
    simpa [fNar, List.append_assoc] using hp
  exact ⟨p, List.append_cancel_right hcancel⟩

private theorem fNar_cancel_last_two {u w : List (Fin 3)}
    (h : u ++ [2] <:+ applyMorph fNar w) :
    ∃ init : List (Fin 3), w = init ++ [1] ∧ u <:+ applyMorph fNar init := by
  have h2 : [(2 : Fin 3)] <:+ applyMorph fNar w := by
    rcases h with ⟨p, hp⟩; exact ⟨p ++ u, by simpa [List.append_assoc] using hp⟩
  rcases fNar_last_letter_eq h2 with ⟨init, b, hw, hb⟩
  have hb1 : b = 1 := by
    fin_cases b
    · exact absurd hb (by decide)
    · rfl
    · exact absurd hb (by decide)
  subst hb1
  refine ⟨init, hw, ?_⟩
  rcases h with ⟨p, hp⟩
  rw [hw, applyMorph_append, applyMorph_singleton] at hp
  have hcancel : (p ++ u) ++ [2] = applyMorph fNar init ++ [2] := by
    simpa [fNar, List.append_assoc] using hp
  exact ⟨p, List.append_cancel_right hcancel⟩

private theorem fNar_cancel_last_zero {u w : List (Fin 3)}
    (h : u ++ [0] <:+ applyMorph fNar w) :
    ∃ init : List (Fin 3), w = init ++ [2] ∧ u <:+ applyMorph fNar init := by
  have h0 : [(0 : Fin 3)] <:+ applyMorph fNar w := by
    rcases h with ⟨p, hp⟩; exact ⟨p ++ u, by simpa [List.append_assoc] using hp⟩
  rcases fNar_last_letter_eq h0 with ⟨init, b, hw, hb⟩
  have hb2 : b = 2 := by
    fin_cases b
    · exact absurd hb (by decide)
    · exact absurd hb (by decide)
    · rfl
  subst hb2
  refine ⟨init, hw, ?_⟩
  rcases h with ⟨p, hp⟩
  rw [hw, applyMorph_append, applyMorph_singleton] at hp
  have hcancel : (p ++ u) ++ [0] = applyMorph fNar init ++ [0] := by
    simpa [fNar, List.append_assoc] using hp
  exact ⟨p, List.append_cancel_right hcancel⟩

private theorem parseNarRev_complete_go :
    ∀ (n : ℕ) (tr : List (Fin 3)) (a : Fin 3) (w : List (Fin 3)),
      tr.length ≤ n →
      [a] ++ tr.reverse <:+ applyMorph fNar w →
      ∃ revU openOne, parseNarRev tr = some (revU, openOne) ∧
        (openOne = true → a = 0 ∧ revU.reverse <:+ w) ∧
        (openOne = false → ∃ a' : Fin 3, [a] <:+ fNar a' ∧ a' :: revU.reverse <:+ w) := by
  intro n
  induction n with
  | zero =>
    intro tr a w hlen hsuf
    cases tr with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.reverse_nil, List.append_nil] at hsuf
      rcases fNar_last_letter_eq hsuf with ⟨init, b, hw, hb⟩
      refine ⟨[], false, rfl, (fun h => by cases h), (fun _ => ⟨b, hb, ⟨init, hw.symm⟩⟩)⟩
  | succ n ih =>
    intro tr a w hlen hsuf
    cases tr with
    | nil =>
      simp only [List.reverse_nil, List.append_nil] at hsuf
      rcases fNar_last_letter_eq hsuf with ⟨init, b, hw, hb⟩
      refine ⟨[], false, rfl, (fun h => by cases h), (fun _ => ⟨b, hb, ⟨init, hw.symm⟩⟩)⟩
    | cons c rest =>
      simp only [List.reverse_cons, ← List.append_assoc] at hsuf
      simp only [List.length_cons] at hlen
      fin_cases c
      · -- c = 0
        rcases fNar_cancel_last_zero hsuf with ⟨init, hw, hsuf'⟩
        rcases ih rest a init (by omega) hsuf' with ⟨revU, openOne, hp, ht, hf⟩
        refine ⟨2 :: revU, openOne, by simp [parseNarRev, hp], ?_, ?_⟩
        · intro ho; rcases ht ho with ⟨ha0, ⟨p, hp'⟩⟩
          exact ⟨ha0, ⟨p, by rw [List.reverse_cons, hw, ← hp', List.append_assoc]⟩⟩
        · intro ho; rcases hf ho with ⟨a', ha', ⟨p, hp'⟩⟩
          exact ⟨a', ha', ⟨p, by rw [List.reverse_cons, hw, ← hp']; simp [List.append_assoc]⟩⟩
      · -- c = 1
        rcases fNar_cancel_last_one hsuf with ⟨init, hw, hsuf'⟩
        cases rest with
        | nil =>
          rcases hsuf' with ⟨p, hp⟩
          have ha0 : a = 0 := by
            have := congrArg List.getLast? hp
            simp only [List.reverse_nil, List.append_nil] at this
            have h1 : (p ++ [a]).getLast? = some a := by simp
            have h2 : (applyMorph fNar init ++ [0]).getLast? = some 0 := by simp
            rw [h1, h2] at this; exact Option.some.inj this
          refine ⟨[0], true, rfl, (fun _ => ⟨ha0, ⟨init, hw.symm⟩⟩), (fun h => by cases h)⟩
        | cons d rest' =>
          simp only [List.reverse_cons, ← List.append_assoc] at hsuf'
          rcases hsuf' with ⟨p, hp⟩
          have hd0 : d = 0 := by
            have := congrArg List.getLast? hp
            have h1 : (p ++ ([a] ++ rest'.reverse ++ [d])).getLast? = some d := by
              rw [show p ++ ([a] ++ rest'.reverse ++ [d]) = (p ++ [a] ++ rest'.reverse) ++ [d] by simp [List.append_assoc]]
              exact List.getLast?_concat
            have h2 : (applyMorph fNar init ++ [0]).getLast? = some 0 := by simp
            rw [h1, h2] at this; exact Option.some.inj this
          subst hd0
          have hsuf'' : [a] ++ rest'.reverse <:+ applyMorph fNar init := by
            have hcancel : (p ++ ([a] ++ rest'.reverse)) ++ [0] = applyMorph fNar init ++ [0] := by
              simpa [List.append_assoc] using hp
            exact ⟨p, List.append_cancel_right hcancel⟩
          simp only [List.length_cons] at hlen
          rcases ih rest' a init (by omega) hsuf'' with ⟨revU, openOne, hp', ht, hf⟩
          refine ⟨0 :: revU, openOne, by simp [parseNarRev, hp'], ?_, ?_⟩
          · intro ho; rcases ht ho with ⟨ha0, ⟨p', hp''⟩⟩
            exact ⟨ha0, ⟨p', by rw [List.reverse_cons, hw, ← hp'', List.append_assoc]⟩⟩
          · intro ho; rcases hf ho with ⟨a', ha', ⟨p', hp''⟩⟩
            exact ⟨a', ha', ⟨p', by rw [List.reverse_cons, hw, ← hp'']; simp [List.append_assoc]⟩⟩
      · -- c = 2
        rcases fNar_cancel_last_two hsuf with ⟨init, hw, hsuf'⟩
        rcases ih rest a init (by omega) hsuf' with ⟨revU, openOne, hp, ht, hf⟩
        refine ⟨1 :: revU, openOne, by simp [parseNarRev, hp], ?_, ?_⟩
        · intro ho; rcases ht ho with ⟨ha0, ⟨p, hp'⟩⟩
          exact ⟨ha0, ⟨p, by rw [List.reverse_cons, hw, ← hp', List.append_assoc]⟩⟩
        · intro ho; rcases hf ho with ⟨a', ha', ⟨p, hp'⟩⟩
          exact ⟨a', ha', ⟨p, by rw [List.reverse_cons, hw, ← hp']; simp [List.append_assoc]⟩⟩

/-- **Soundness of `lcovNar`**: if `w` sits inside `a₀ :: w` in `nar` (so every suffix of `w`
has a left neighbor in `a₀ :: w`), `[a] ++ t <:+ applyMorph fNar w`, and `hasBit3 lmask a = true`,
then `lcovNar t lmask = some (l', lmask')` with `∃ a' : Fin 3, hasBit3 lmask' a' = true ∧ a' :: l' <:+ a₀ :: w`. -/
theorem lcovNar_sound {t w : List (Fin 3)} {a a₀ : Fin 3} {lmask : ℕ}
    (hw : IsFactorInf (a₀ :: w) nar)
    (ha : hasBit3 lmask a = true)
    (hsuf : [a] ++ t <:+ applyMorph fNar w) :
    ∃ l' lmask', lcovNar t lmask = some (l', lmask') ∧
      ∃ a' : Fin 3, hasBit3 lmask' a' = true ∧ a' :: l' <:+ a₀ :: w := by
  have hsuf_rev : [a] ++ t.reverse.reverse <:+ applyMorph fNar w := by simpa using hsuf
  rcases parseNarRev_complete_go t.reverse.length t.reverse a w (Nat.le_refl _) hsuf_rev with
    ⟨revU, openOne, hp, ht, hf⟩
  unfold lcovNar
  rw [hp]
  cases openOne with
  | true =>
    rcases ht rfl with ⟨rfl, ⟨p, hp'⟩⟩
    have hu_fac : IsFactorInf revU.reverse nar :=
      isFactorInf_of_isFactor_nar ⟨a₀ :: p, [], by simp [hp']⟩ hw
    have hin : inNarF revU.reverse = true := isFactorInf_nar_imp_inNarF hu_fac
    simp only [ha, hin, Bool.and_self, ↓reduceIte]
    refine ⟨revU.reverse, 7, rfl, ?_⟩
    have hne : a₀ :: p ≠ [] := List.cons_ne_nil a₀ p
    let a' := (a₀ :: p).getLast hne
    have hsp : a₀ :: p = (a₀ :: p).dropLast ++ [a'] := (List.dropLast_append_getLast hne).symm
    refine ⟨a', hasBit3_seven a', (a₀ :: p).dropLast, ?_⟩
    have h1 : a₀ :: w = (a₀ :: p) ++ revU.reverse := by simp [← hp']
    rw [h1, hsp]; simp [List.append_assoc]
  | false =>
    rcases hf rfl with ⟨a', ha', ⟨p, hp'⟩⟩
    have hbit : hasBit3 ((if hasBit3 lmask 1 then 1 else 0) +
        (if hasBit3 lmask 2 then 2 else 0) + (if hasBit3 lmask 0 then 4 else 0)) a' = true := by
      have hmask_aux : ∀ (b0 b1 b2 : Bool) (a a' : Fin 3),
          [a] <:+ fNar a' → (match a.val with | 0 => b0 | 1 => b1 | _ => b2) = true →
          hasBit3 ((if b1 then 1 else 0) + (if b2 then 2 else 0) + (if b0 then 4 else 0)) a' = true := by
        decide
      apply hmask_aux (hasBit3 lmask 0) (hasBit3 lmask 1) (hasBit3 lmask 2) a a' ha'
      fin_cases a <;> simpa [hasBit3] using ha
    have hfac_a' : IsFactorInf (a' :: revU.reverse) nar :=
      isFactorInf_of_isFactor_nar ⟨a₀ :: p, [], by simp [hp']⟩ hw
    rcases normLmaskNar_sound hbit hfac_a' with ⟨hne0, hba'⟩
    have hbeq : (normLmaskNar revU.reverse _ == 0) = false := beq_false_of_ne hne0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨revU.reverse, _, rfl, a', hba', a₀ :: p, ?_⟩
    simp [hp']

/-- Left-to-right parser of `t` for `rcovNar`: returns `(out, trailZero)`. -/
def parseNarPref : List (Fin 3) → Option (List (Fin 3) × Bool)
  | [] => some ([], false)
  | 2 :: rest => (parseNarPref rest).map fun (u, tz) => (1 :: u, tz)
  | 0 :: 1 :: rest => (parseNarPref rest).map fun (u, tz) => (0 :: u, tz)
  | [0] => some ([], true)
  | 0 :: rest => (parseNarPref rest).map fun (u, tz) => (2 :: u, tz)
  | 1 :: _ => none

/-- Exact lossless right cover `rcovNar` for `(t, rmask)` under `fNar`. -/
def rcovNar (t : List (Fin 3)) (rmask : ℕ) : Option (List (Fin 3) × ℕ) :=
  match parseNarPref t with
  | none => none
  | some (out, true) =>
    let ok0 := hasBit3 rmask 1 && inNarF (out ++ [0])
    let ok2 := hasBit3 rmask 0 && inNarF (out ++ [2, 0])
    if !ok0 && !ok2 then none
    else if ok0 && !ok2 then some (out ++ [0], 7)
    else if !ok0 && ok2 then some (out ++ [2], 7)
    else
      let nm := normRmaskNar out 5
      if nm == 0 then none else some (out, nm)
  | some (out, false) =>
    let nmask := (if hasBit3 rmask 0 then 5 else 0) + (if hasBit3 rmask 2 then 2 else 0)
    let nm := normRmaskNar out nmask
    if nm == 0 then none else some (out, nm)

private theorem parseNarPref_complete_go :
    ∀ (n : ℕ) (t : List (Fin 3)) (b : Fin 3) (w : List (Fin 3)),
      t.length ≤ n →
      ValidNar w →
      t ++ [b] <+: applyMorph fNar w →
      ∃ out tz, parseNarPref t = some (out, tz) ∧
        (tz = true →
          (b = 1 ∧ out ++ [0] <+: w) ∨
          (b = 0 ∧ out ++ [2, 0] <+: w)) ∧
        (tz = false →
          ∃ b' : Fin 3, [b] <+: fNar b' ∧ out ++ [b'] <+: w) := by
  intro n
  induction n with
  | zero =>
    intro t b w hlen _ hpref
    cases t with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.nil_append] at hpref
      rcases fNar_first_letter_eq hpref with ⟨b', tail, hw, hb'⟩
      refine ⟨[], false, rfl, (fun h => by cases h), (fun _ => ⟨b', hb', ⟨tail, hw.symm⟩⟩)⟩
  | succ n ih =>
    intro t b w hlen hval hpref
    cases t with
    | nil =>
      simp only [List.nil_append] at hpref
      rcases fNar_first_letter_eq hpref with ⟨b', tail, hw, hb'⟩
      refine ⟨[], false, rfl, (fun h => by cases h), (fun _ => ⟨b', hb', ⟨tail, hw.symm⟩⟩)⟩
    | cons c rest =>
      simp only [List.length_cons] at hlen
      cases w with
      | nil =>
        rcases hpref with ⟨s, hs⟩
        simp only [applyMorph_nil, List.cons_append] at hs; cases hs
      | cons x xs =>
        rcases hpref with ⟨s, hs⟩
        simp only [applyMorph_cons, List.cons_append] at hs
        fin_cases c
        · -- c = 0
          cases rest with
          | nil =>
            -- t = [0], [0, b] <+: fNar x ++ applyMorph fNar xs
            fin_cases x
            · -- x = 0, fNar 0 = [0, 1] => b = 1
              simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at hs
              refine ⟨[], true, rfl, (fun _ => Or.inl ⟨hs.2.1, ⟨xs, rfl⟩⟩), (fun h => by cases h)⟩
            · simp [fNar] at hs
            · -- x = 2, fNar 2 = [0] => [b] <+: applyMorph fNar xs, and ValidNar (2 :: xs) forces xs = 0 :: xs'!
              simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at hs
              cases xs with
              | nil => simp [applyMorph] at hs
              | cons y ys =>
                have hy0 : y = 0 := by
                  have hbg := hval.1
                  fin_cases y <;> simp [narBigram] at hbg ⊢
                subst hy0
                simp only [applyMorph_cons, fNar, List.cons_append, List.nil_append, List.cons.injEq] at hs
                refine ⟨[], true, rfl, (fun _ => Or.inr ⟨hs.2.1, ⟨ys, rfl⟩⟩), (fun h => by cases h)⟩
          | cons d rest' =>
            fin_cases d
            · -- t = 0 :: 0 :: rest' => x MUST be 2!
              dsimp only at hlen hs ⊢
              fin_cases x
              · simp [fNar] at hs
              · simp [fNar] at hs
              · simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at hs
                have hlen' : (0 :: rest').length ≤ n := by simp only [List.length_cons] at hlen ⊢; omega
                rcases ih (0 :: rest') b xs hlen' (validNar_tail hval) ⟨s, hs.2⟩ with
                  ⟨out, tz, hp, ht, hf⟩
                refine ⟨2 :: out, tz, ?_, ?_, ?_⟩
                · change parseNarPref (0 :: 0 :: rest') = some (2 :: out, tz)
                  rw [show parseNarPref (0 :: 0 :: rest') = (parseNarPref (0 :: rest')).map (fun (u, tz) => (2 :: u, tz)) from rfl, hp]; rfl
                · intro htz; rcases ht htz with ⟨hb1, ⟨s', hs'⟩⟩ | ⟨hb0, ⟨s', hs'⟩⟩
                  · exact Or.inl ⟨hb1, ⟨s', by simpa using hs'⟩⟩
                  · exact Or.inr ⟨hb0, ⟨s', by simpa using hs'⟩⟩
                · intro htz; rcases hf htz with ⟨b', hb', ⟨s', hs'⟩⟩
                  exact ⟨b', hb', ⟨s', by simpa using hs'⟩⟩
            · -- t = 0 :: 1 :: rest' => x MUST be 0!
              dsimp only at hlen hs ⊢
              fin_cases x
              · simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at hs
                simp only [List.length_cons] at hlen
                rcases ih rest' b xs (by omega) (validNar_tail hval) ⟨s, hs.2.2⟩ with
                  ⟨out, tz, hp, ht, hf⟩
                refine ⟨0 :: out, tz, by simp [parseNarPref, hp], ?_, ?_⟩
                · intro htz; rcases ht htz with ⟨hb1, ⟨s', hs'⟩⟩ | ⟨hb0, ⟨s', hs'⟩⟩
                  · exact Or.inl ⟨hb1, ⟨s', by simpa using hs'⟩⟩
                  · exact Or.inr ⟨hb0, ⟨s', by simpa using hs'⟩⟩
                · intro htz; rcases hf htz with ⟨b', hb', ⟨s', hs'⟩⟩
                  exact ⟨b', hb', ⟨s', by simpa using hs'⟩⟩
              · simp [fNar] at hs
              · -- x = 2 => applyMorph fNar xs starts with 1, impossible!
                simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at hs
                cases xs with
                | nil => simp [applyMorph] at hs
                | cons y ys => fin_cases y <;> simp [applyMorph_cons, fNar] at hs
            · -- t = 0 :: 2 :: rest' => x MUST be 2!
              dsimp only at hlen hs ⊢
              fin_cases x
              · simp [fNar] at hs
              · simp [fNar] at hs
              · simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at hs
                have hlen' : (2 :: rest').length ≤ n := by simp only [List.length_cons] at hlen ⊢; omega
                rcases ih (2 :: rest') b xs hlen' (validNar_tail hval) ⟨s, hs.2⟩ with
                  ⟨out, tz, hp, ht, hf⟩
                refine ⟨2 :: out, tz, ?_, ?_, ?_⟩
                · change parseNarPref (0 :: 2 :: rest') = some (2 :: out, tz)
                  rw [show parseNarPref (0 :: 2 :: rest') = (parseNarPref (2 :: rest')).map (fun (u, tz) => (2 :: u, tz)) from rfl, hp]; rfl
                · intro htz; rcases ht htz with ⟨hb1, ⟨s', hs'⟩⟩ | ⟨hb0, ⟨s', hs'⟩⟩
                  · exact Or.inl ⟨hb1, ⟨s', by simpa using hs'⟩⟩
                  · exact Or.inr ⟨hb0, ⟨s', by simpa using hs'⟩⟩
                · intro htz; rcases hf htz with ⟨b', hb', ⟨s', hs'⟩⟩
                  exact ⟨b', hb', ⟨s', by simpa using hs'⟩⟩
        · -- c = 1: impossible at start of applyMorph fNar!
          fin_cases x <;> simp [fNar] at hs
        · -- c = 2: x MUST be 1!
          fin_cases x
          · simp [fNar] at hs
          · simp only [fNar, List.cons_append, List.nil_append, List.cons.injEq] at hs
            rcases ih rest b xs (by omega) (validNar_tail hval) ⟨s, hs.2⟩ with
              ⟨out, tz, hp, ht, hf⟩
            refine ⟨1 :: out, tz, by simp [parseNarPref, hp], ?_, ?_⟩
            · intro htz; rcases ht htz with ⟨hb1, ⟨s', hs'⟩⟩ | ⟨hb0, ⟨s', hs'⟩⟩
              · exact Or.inl ⟨hb1, ⟨s', by simpa using hs'⟩⟩
              · exact Or.inr ⟨hb0, ⟨s', by simpa using hs'⟩⟩
            · intro htz; rcases hf htz with ⟨b', hb', ⟨s', hs'⟩⟩
              exact ⟨b', hb', ⟨s', by simpa using hs'⟩⟩
          · simp [fNar] at hs

/-- **Soundness of `rcovNar`**: if `w ++ [b₀]` is a factor of `nar`, `t ++ [b] <+: applyMorph fNar w`,
and `hasBit3 rmask b = true`, then `rcovNar t rmask = some (r', rmask')` with
`∃ b' : Fin 3, hasBit3 rmask' b' = true ∧ r' ++ [b'] <+: w ++ [b₀]`. -/
theorem rcovNar_sound {t w : List (Fin 3)} {b b₀ : Fin 3} {rmask : ℕ}
    (hw : IsFactorInf (w ++ [b₀]) nar)
    (hb : hasBit3 rmask b = true)
    (hpref : t ++ [b] <+: applyMorph fNar w) :
    ∃ r' rmask', rcovNar t rmask = some (r', rmask') ∧
      ∃ b' : Fin 3, hasBit3 rmask' b' = true ∧ r' ++ [b'] <+: w ++ [b₀] := by
  have hw_fac : IsFactorInf w nar := isFactorInf_of_isFactor_nar ⟨[], [b₀], rfl⟩ hw
  have hval : ValidNar w := validNar_of_isFactorInf_nar hw_fac
  rcases parseNarPref_complete_go t.length t b w (Nat.le_refl _) hval hpref with
    ⟨out, tz, hp, ht, hf⟩
  unfold rcovNar
  rw [hp]
  cases tz with
  | true =>
    rcases ht rfl with ⟨rfl, ⟨s, hs⟩⟩ | ⟨rfl, ⟨s, hs⟩⟩
    · have hfac0 : IsFactorInf (out ++ [0]) nar :=
        isFactorInf_of_isFactor_nar ⟨[], s ++ [b₀], by rw [← hs]; simp [List.append_assoc]⟩ hw
      have hok0 : (hasBit3 rmask 1 && inNarF (out ++ [0])) = true := by
        simp [hb, isFactorInf_nar_imp_inNarF hfac0]
      by_cases hok2 : (hasBit3 rmask 0 && inNarF (out ++ [2, 0])) = true
      · have hbit0 : hasBit3 5 0 = true := rfl
        rcases normRmaskNar_sound hbit0 hfac0 with ⟨hne0, hbm⟩
        have hbeq : (normRmaskNar out 5 == 0) = false := beq_false_of_ne hne0
        simp only [hok0, hok2, Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte, hbeq,
          Bool.false_eq_true]
        refine ⟨out, normRmaskNar out 5, rfl, 0, hbm, s ++ [b₀], ?_⟩
        rw [← hs]; simp [List.append_assoc]
      · have hok2f : (hasBit3 rmask 0 && inNarF (out ++ [2, 0])) = false := Bool.eq_false_iff.mpr hok2
        simp only [hok0, hok2f, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_self, ↓reduceIte]
        refine ⟨out ++ [0], 7, rfl, ?_⟩
        cases s with
        | nil =>
          refine ⟨b₀, hasBit3_seven b₀, [], ?_⟩
          rw [← hs]; simp
        | cons b' bs =>
          refine ⟨b', hasBit3_seven b', bs ++ [b₀], ?_⟩
          rw [← hs]; simp [List.append_assoc]
    · have hfac20 : IsFactorInf (out ++ [2, 0]) nar :=
        isFactorInf_of_isFactor_nar ⟨[], s ++ [b₀], by rw [← hs]; simp [List.append_assoc]⟩ hw
      have hfac2 : IsFactorInf (out ++ [2]) nar :=
        isFactorInf_of_isFactor_nar ⟨[], [0], by simp [List.append_assoc]⟩ hfac20
      have hok2 : (hasBit3 rmask 0 && inNarF (out ++ [2, 0])) = true := by
        simp [hb, isFactorInf_nar_imp_inNarF hfac20]
      by_cases hok0 : (hasBit3 rmask 1 && inNarF (out ++ [0])) = true
      · have hbit2 : hasBit3 5 2 = true := rfl
        rcases normRmaskNar_sound hbit2 hfac2 with ⟨hne0, hbm⟩
        have hbeq : (normRmaskNar out 5 == 0) = false := beq_false_of_ne hne0
        simp only [hok0, hok2, Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte, hbeq,
          Bool.false_eq_true]
        refine ⟨out, normRmaskNar out 5, rfl, 2, hbm, 0 :: (s ++ [b₀]), ?_⟩
        rw [← hs]; simp [List.append_assoc]
      · have hok0f : (hasBit3 rmask 1 && inNarF (out ++ [0])) = false := Bool.eq_false_iff.mpr hok0
        simp only [hok0f, hok2, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self, ↓reduceIte]
        refine ⟨out ++ [2], 7, rfl, 0, hasBit3_seven 0, s ++ [b₀], ?_⟩
        rw [← hs]; simp [List.append_assoc]
  | false =>
    rcases hf rfl with ⟨b', hb', ⟨s, hs⟩⟩
    have hbit : hasBit3 ((if hasBit3 rmask 0 then 5 else 0) + (if hasBit3 rmask 2 then 2 else 0)) b' = true := by
      have hmask_aux : ∀ (b0 b1 b2 : Bool) (b b' : Fin 3),
          [b] <+: fNar b' → (match b.val with | 0 => b0 | 1 => b1 | _ => b2) = true →
          hasBit3 ((if b0 then 5 else 0) + (if b2 then 2 else 0)) b' = true := by
        decide
      apply hmask_aux (hasBit3 rmask 0) (hasBit3 rmask 1) (hasBit3 rmask 2) b b' hb'
      fin_cases b <;> simpa [hasBit3] using hb
    have hfac_b' : IsFactorInf (out ++ [b']) nar :=
      isFactorInf_of_isFactor_nar ⟨[], s ++ [b₀], by rw [← hs]; simp [List.append_assoc]⟩ hw
    rcases normRmaskNar_sound hbit hfac_b' with ⟨hne0, hbb'⟩
    have hbeq : (normRmaskNar out _ == 0) = false := beq_false_of_ne hne0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨out, _, rfl, b', hbb', s ++ [b₀], ?_⟩
    rw [← hs]; simp [List.append_assoc]

end NarNeighborMasksAndCovers

section BetaUniqueDecipherability

/-- 3-bit lookahead head tag uniquely identifying the leading letter of any `ValidNar`
word under `beta` (`0 ↦ 01, 1 ↦ 0, 2 ↦ 0110`). -/
def betaHeadTag : List Bool → Option (Fin 3)
  | [false] => some 1
  | false :: false :: _ => some 1
  | [false, true] => some 0
  | false :: true :: false :: _ => some 0
  | false :: true :: true :: _ => some 2
  | _ => none

private theorem betaHeadTag_of_len2 (a a₁ : Fin 3) (h : narBigram a a₁ = true) :
    betaHeadTag (beta a ++ beta a₁) = some a := by
  revert a a₁ h; decide

private theorem betaHeadTag_of_len3_prefix (a a₁ a₂ : Fin 3)
    (h1 : narBigram a a₁ = true) (h2 : narBigram a₁ a₂ = true) :
    ∀ s : List Bool, betaHeadTag (beta a ++ beta a₁ ++ beta a₂ ++ s) = some a := by
  intro s
  have h3 : ∀ (p : List Bool), p.length ≥ 3 → betaHeadTag (p ++ s) = betaHeadTag (p.take 3) := by
    intro p hp
    match p with
    | b0 :: b1 :: b2 :: rest => cases b0 <;> cases b1 <;> cases b2 <;> rfl
    | [] | [_] | [_, _] => simp at hp
  have hlen : (beta a ++ beta a₁ ++ beta a₂).length ≥ 3 := by
    revert a a₁ a₂ h1 h2; decide
  have htag : betaHeadTag ((beta a ++ beta a₁ ++ beta a₂).take 3) = some a := by
    revert a a₁ a₂ h1 h2; decide
  rw [h3 _ hlen, htag]

private theorem betaHeadTag_applyMorph (a : Fin 3) (u : List (Fin 3)) (hu : ValidNar (a :: u)) :
    betaHeadTag (applyMorph beta (a :: u)) = some a := by
  cases u with
  | nil =>
    simp only [applyMorph_cons, applyMorph_nil, List.append_nil]
    fin_cases a <;> rfl
  | cons a₁ u₁ =>
    cases u₁ with
    | nil =>
      simp only [applyMorph_cons, applyMorph_nil, List.append_nil]
      exact betaHeadTag_of_len2 a a₁ hu.1
    | cons a₂ u₂ =>
      simp only [applyMorph_cons, ← List.append_assoc]
      exact betaHeadTag_of_len3_prefix a a₁ a₂ hu.1 hu.2.1 (applyMorph beta u₂)

/-- **Unique Decipherability of `β` on `ValidNar` Words**:
Any two `ValidNar` words with equal `β`-images are equal. -/
theorem applyMorph_beta_injective_on_validNar {u v : List (Fin 3)}
    (hu : ValidNar u) (hv : ValidNar v) (heq : applyMorph beta u = applyMorph beta v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b vs =>
      simp only [applyMorph_nil, applyMorph_cons] at heq
      exact (beta_nonempty b (List.append_eq_nil_iff.mp heq.symm).1).elim
  | cons a us ih =>
    cases v with
    | nil =>
      simp only [applyMorph_nil, applyMorph_cons] at heq
      exact (beta_nonempty a (List.append_eq_nil_iff.mp heq).1).elim
    | cons b vs =>
      have h1 := betaHeadTag_applyMorph a us hu
      have h2 := betaHeadTag_applyMorph b vs hv
      rw [heq] at h1
      have hab : a = b := Option.some.inj (h1.symm.trans h2)
      subst hab
      simp only [applyMorph_cons] at heq
      rw [ih (validNar_tail hu) (validNar_tail hv) (List.append_cancel_left heq)]

end BetaUniqueDecipherability

section WitnessedNarChecker

/-- A Narayana fragment constraint over `Fin 3` with 3-bit outer neighbor masks `(lmask, rmask)`. -/
structure NFrag where
  vars : List (Fin 4)
  gaps : List (List (Fin 3))
  l : List (Fin 3)
  r : List (Fin 3)
  lmask : ℕ
  rmask : ℕ
  deriving BEq, DecidableEq

/-- An all-free (`lmask = 0`) Narayana descent state. -/
abbrev NState := List NFrag

/-- Evaluate the body `X_{v_0} ++ g_1 ++ ... ++ X_{v_m}` under `h : Fin 4 → List (Fin 3)`. -/
def evalNBody (h : Fin 4 → List (Fin 3)) : List (Fin 4) → List (List (Fin 3)) → List (Fin 3)
  | [], _ => []
  | [v], _ => h v
  | v :: vs, g :: gs => h v ++ g ++ evalNBody h vs gs
  | v :: _, [] => h v

def NFrag.wf (f : NFrag) : Bool :=
  !f.vars.isEmpty && decide (f.gaps.length + 1 == f.vars.length)

/-- Exact satisfaction predicate for `NFrag`: both outer neighbor letters `(a, b)` satisfy the
3-bit masks `(f.lmask, f.rmask)` and `[a] ++ f.l ++ evalNBody h f.vars f.gaps ++ f.r ++ [b]`
occurs as a contiguous factor of `nar`. -/
def SatNFrag (h : Fin 4 → List (Fin 3)) (f : NFrag) : Prop :=
  ∃ a b : Fin 3,
    hasBit3 f.lmask a = true ∧ hasBit3 f.rmask b = true ∧
    IsFactorInf ([a] ++ f.l ++ evalNBody h f.vars f.gaps ++ f.r ++ [b]) nar

def hasVarNState (st : NState) (v : Fin 4) : Bool :=
  st.any fun f => f.vars.any fun u => u == v

theorem hasVarNState_eq_true (st : NState) (v : Fin 4) :
    hasVarNState st v = true ↔ ∃ f ∈ st, v ∈ f.vars := by
  simp only [hasVarNState, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨f, hf, u, hu, rfl⟩; exact ⟨f, hf, hu⟩
  · rintro ⟨f, hf, hv⟩; exact ⟨f, hf, v, hv, rfl⟩

def narActiveMask (st : NState) : ℕ :=
  (if hasVarNState st 0 then 1 else 0) +
  (if hasVarNState st 1 then 2 else 0) +
  (if hasVarNState st 2 then 4 else 0) +
  (if hasVarNState st 3 then 8 else 0)

theorem hasBit4_narActiveMask (st : NState) (v : Fin 4) :
    hasBit4 (narActiveMask st) v = true ↔ ∃ f ∈ st, v ∈ f.vars := by
  rw [narActiveMask, hasBit4_of_bools]
  fin_cases v <;> exact hasVarNState_eq_true st _

/-- Total length of active variables of `st` under `h`. -/
def narMeasure (st : NState) (h : Fin 4 → List (Fin 3)) : ℕ :=
  ∑ v : Fin 4, if hasBit4 (narActiveMask st) v then (h v).length else 0

/-- Satisfaction of an all-free Narayana state `st` at total active-variable length `μ`. -/
def SatNState (st : NState) (μ : ℕ) : Prop :=
  ∃ h : Fin 4 → List (Fin 3),
    (∀ v, h v ≠ []) ∧
    narMeasure st h = μ ∧
    ∀ f ∈ st, SatNFrag h f

def isSuffixFin3 (u w : List (Fin 3)) : Bool :=
  decide (u.length ≤ w.length) && (w.drop (w.length - u.length) == u)

def isPrefixFin3 (u w : List (Fin 3)) : Bool :=
  decide (u.length ≤ w.length) && (w.take u.length == u)

theorem isSuffixFin3_iff (u w : List (Fin 3)) : isSuffixFin3 u w = true ↔ u <:+ w := by
  simp only [isSuffixFin3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hle, hdrop⟩
    refine ⟨w.take (w.length - u.length), ?_⟩
    have htd := List.take_append_drop (w.length - u.length) w
    rwa [hdrop] at htd
  · rintro ⟨p, rfl⟩
    refine ⟨by simp, ?_⟩
    have hsub : (p ++ u).length - u.length = p.length := by simp
    rw [hsub, List.drop_left]

theorem isPrefixFin3_iff (u w : List (Fin 3)) : isPrefixFin3 u w = true ↔ u <+: w := by
  simp only [isPrefixFin3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hle, htake⟩
    refine ⟨w.drop u.length, ?_⟩
    have htd := List.take_append_drop u.length w
    rwa [htake] at htd
  · rintro ⟨s, rfl⟩
    exact ⟨by simp, List.take_left⟩

def mask3Subset (m₁ m₂ : ℕ) : Bool :=
  (!hasBit3 m₁ 0 || hasBit3 m₂ 0) &&
  (!hasBit3 m₁ 1 || hasBit3 m₂ 1) &&
  (!hasBit3 m₁ 2 || hasBit3 m₂ 2)

theorem mask3Subset_sound {m₁ m₂ : ℕ} (h : mask3Subset m₁ m₂ = true) {a : Fin 3}
    (ha : hasBit3 m₁ a = true) : hasBit3 m₂ a = true := by
  simp only [mask3Subset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  fin_cases a
  · change hasBit3 m₁ 0 = true at ha
    rcases h.1.1 with h0 | h1
    · rw [ha] at h0; cases h0
    · exact h1
  · change hasBit3 m₁ 1 = true at ha
    rcases h.1.2 with h0 | h1
    · rw [ha] at h0; cases h0
    · exact h1
  · change hasBit3 m₁ 2 = true at ha
    rcases h.2 with h0 | h1
    · rw [ha] at h0; cases h0
    · exact h1

/-- Fragment subsumption check (`sf` implies `uf` under variable renaming `ren`). -/
def checkNFragSub (ren : Fin 4 → Fin 4) (sf uf : NFrag) : Bool :=
  (uf.vars.map ren == sf.vars) &&
  (uf.gaps == sf.gaps) &&
  isSuffixFin3 uf.l sf.l &&
  isPrefixFin3 uf.r sf.r &&
  (if sf.l.length == uf.l.length then mask3Subset sf.lmask uf.lmask
   else match sf.l[sf.l.length - uf.l.length - 1]? with
        | some c => hasBit3 uf.lmask c
        | none => false) &&
  (if sf.r.length == uf.r.length then mask3Subset sf.rmask uf.rmask
   else match sf.r[uf.r.length]? with
        | some c => hasBit3 uf.rmask c
        | none => false)

/-- State subsumption check pointing into the verified all-free `nar` table `tbl`. -/
def checkSubNar (tbl : BinMap NState) (cur : NState) (sw : SubWit) : Bool :=
  match tbl.get sw.target with
  | none => false
  | some tgt =>
    let ren := applyRen4 sw.r0 sw.r1 sw.r2 sw.r3
    let actT := narActiveMask tgt
    let actC := narActiveMask cur
    ((List.finRange 4).all fun u =>
      if hasBit4 actT u then
        hasBit4 actC (ren u) &&
        ((List.finRange 4).all fun v =>
          if hasBit4 actT v && (ren u == ren v) then u == v else true)
      else true) &&
    (sw.fmap.length == tgt.length) &&
    (List.range tgt.length).all fun i =>
      match tgt[i]?, sw.fmap[i]? with
      | some uf, some si =>
        match cur[si]? with
        | some sf => checkNFragSub ren sf uf
        | none => false
      | _, _ => false

private theorem evalNBody_map_ren (h : Fin 4 → List (Fin 3)) (ren : Fin 4 → Fin 4)
    (vs : List (Fin 4)) (gs : List (List (Fin 3))) :
    evalNBody (h ∘ ren) vs gs = evalNBody h (vs.map ren) gs := by
  induction vs generalizing gs with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => rfl
    | cons v2 vs' =>
      cases gs with
      | nil => rfl
      | cons g gs' =>
        simp only [List.map_cons, evalNBody, Function.comp_apply]
        rw [ih gs']; rfl

private theorem satNFrag_of_checkNFragSub {h h' : Fin 4 → List (Fin 3)} {ren : Fin 4 → Fin 4}
    {sf uf : NFrag} (hchk : checkNFragSub ren sf uf = true)
    (hag : ∀ u ∈ uf.vars, h' u = h (ren u)) (hsat : SatNFrag h sf) : SatNFrag h' uf := by
  simp only [checkNFragSub, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hveq, hgeq⟩, hlsuf⟩, hrpref⟩, hlm⟩, hrm⟩
  rcases hsat with ⟨a, b, ha, hb, hfac⟩
  have heval : evalNBody h' uf.vars uf.gaps = evalNBody h sf.vars sf.gaps := by
    have hbody_eq : ∀ (vs : List (Fin 4)) (gs : List (List (Fin 3))),
        (∀ u ∈ vs, h' u = h (ren u)) → evalNBody h' vs gs = evalNBody (h ∘ ren) vs gs := by
      intro vs; induction vs with
      | nil => intro _ _; rfl
      | cons v vs ih =>
        intro gs hg; cases vs with
        | nil => exact hg v List.mem_cons_self
        | cons v2 vs' =>
          cases gs with
          | nil => exact hg v List.mem_cons_self
          | cons g gs' =>
            simp only [evalNBody, Function.comp_apply]
            rw [hg v List.mem_cons_self, ih gs' (fun u hu => hg u (List.mem_cons_of_mem _ hu))]
    rw [hbody_eq _ _ hag, evalNBody_map_ren, hveq, hgeq]
  rcases (isSuffixFin3_iff _ _).mp hlsuf with ⟨pl, hpl⟩
  rcases (isPrefixFin3_iff _ _).mp hrpref with ⟨sr, hsr⟩
  have hleft : ∃ a' : Fin 3, hasBit3 uf.lmask a' = true ∧ ∃ preL, [a] ++ sf.l = preL ++ ([a'] ++ uf.l) := by
    by_cases hlen : sf.l.length = uf.l.length
    · simp only [hlen, ↓reduceIte] at hlm
      have hpl0 : pl = [] := by
        have := congrArg List.length hpl; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hpl0; simp only [List.nil_append] at hpl
      exact ⟨a, mask3Subset_sound hlm ha, [], by simp [hpl]⟩
    · simp only [hlen, ↓reduceIte] at hlm
      have hpl_len : pl.length + uf.l.length = sf.l.length := by
        have := congrArg List.length hpl; simpa [List.length_append] using this
      have hpl_pos : 0 < pl.length := by omega
      have hidx : sf.l.length - uf.l.length - 1 = pl.length - 1 := by omega
      have hlt : pl.length - 1 < sf.l.length := by omega
      have hget : sf.l[sf.l.length - uf.l.length - 1]? = some sf.l[pl.length - 1] := by
        rw [hidx]; exact List.getElem?_eq_getElem hlt
      rw [hget] at hlm
      have hpl_ne : pl ≠ [] := by intro h0; subst h0; simp at hpl_pos
      let c := pl.getLast hpl_ne
      have hpl_sp : pl = pl.dropLast ++ [c] := (List.dropLast_append_getLast hpl_ne).symm
      have hc_eq : sf.l[pl.length - 1] = c := by
        have h1 : sf.l[pl.length - 1] = (pl ++ uf.l)[pl.length - 1]'(by rw [hpl]; exact hlt) := by
          simp [hpl]
        rw [h1, List.getElem_append_left (by omega)]
        exact (List.getLast_eq_getElem hpl_ne).symm
      rw [hc_eq] at hlm
      refine ⟨c, hlm, [a] ++ pl.dropLast, ?_⟩
      rw [← hpl, hpl_sp]; simp [List.append_assoc]
  have hright : ∃ b' : Fin 3, hasBit3 uf.rmask b' = true ∧ ∃ sufR, sf.r ++ [b] = (uf.r ++ [b']) ++ sufR := by
    by_cases hlen : sf.r.length = uf.r.length
    · simp only [hlen, ↓reduceIte] at hrm
      have hsr0 : sr = [] := by
        have := congrArg List.length hsr; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hsr0; simp only [List.append_nil] at hsr
      exact ⟨b, mask3Subset_sound hrm hb, [], by simp [hsr]⟩
    · simp only [hlen, ↓reduceIte] at hrm
      have hsr_len : uf.r.length + sr.length = sf.r.length := by
        have := congrArg List.length hsr; simpa [List.length_append] using this
      have hsr_pos : 0 < sr.length := by omega
      cases hsr_c : sr with
      | nil => rw [hsr_c] at hsr_pos; simp at hsr_pos
      | cons c cs =>
        have hlt : uf.r.length < sf.r.length := by omega
        have hget : sf.r[uf.r.length]? = some c := by
          rw [List.getElem?_eq_getElem hlt]
          congr 1
          have h1 : sf.r[uf.r.length] = (uf.r ++ (c :: cs))[uf.r.length]'(by rw [← hsr_c, hsr]; exact hlt) := by
            simp [← hsr_c, hsr]
          rw [h1, List.getElem_append_right (Nat.le_refl _)]
          simp
        rw [hget] at hrm
        refine ⟨c, hrm, cs ++ [b], ?_⟩
        rw [← hsr, hsr_c]; simp [List.append_assoc]
  rcases hleft with ⟨a', ha', preL, hpreL⟩
  rcases hright with ⟨b', hb', sufR, hsufR⟩
  refine ⟨a', b', ha', hb', ?_⟩
  apply isFactorInf_of_isFactor_nar _ hfac
  refine ⟨preL, sufR, ?_⟩
  rw [heval]
  have h1 : [a] ++ sf.l ++ evalNBody h sf.vars sf.gaps ++ sf.r ++ [b] =
      ([a] ++ sf.l) ++ evalNBody h sf.vars sf.gaps ++ (sf.r ++ [b]) := by simp [List.append_assoc]
  rw [h1, hpreL, hsufR]
  simp [List.append_assoc]

theorem checkSubNar_sound {tbl : BinMap NState} {cur : NState} {sw : SubWit}
    {h : Fin 4 → List (Fin 3)}
    (hchk : checkSubNar tbl cur sw = true)
    (hne : ∀ v, h v ≠ [])
    (hfrags : ∀ f ∈ cur, SatNFrag h f)
    (htgt_dead : ∀ tgt, tbl.get sw.target = some tgt →
      ∀ μ' : ℕ, μ' ≤ narMeasure cur h → ¬ SatNState tgt μ') :
    False := by
  unfold checkSubNar at hchk
  cases hget : tbl.get sw.target with
  | none => simp [hget] at hchk
  | some tgt =>
    simp only [hget, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq, List.mem_range] at hchk
    rcases hchk with ⟨⟨hvars, hflen⟩, hfmap⟩
    let ren := applyRen4 sw.r0 sw.r1 sw.r2 sw.r3
    let h' : Fin 4 → List (Fin 3) := fun u =>
      if hasBit4 (narActiveMask tgt) u then h (ren u) else [0]
    have h'_ne : ∀ u, h' u ≠ [] := by
      intro u; dsimp [h']; split
      · exact hne _
      · decide
    have h'_meas : narMeasure tgt h' ≤ narMeasure cur h := by
      unfold narMeasure
      let sT : Finset (Fin 4) := Finset.univ.filter fun u => hasBit4 (narActiveMask tgt) u = true
      let sC : Finset (Fin 4) := Finset.univ.filter fun v => hasBit4 (narActiveMask cur) v = true
      have hsumT : (∑ u : Fin 4, if hasBit4 (narActiveMask tgt) u = true then (h' u).length else 0) =
          ∑ u ∈ sT, (h (ren u)).length := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u hu
        have hact : hasBit4 (narActiveMask tgt) u = true := (Finset.mem_filter.mp hu).2
        simp [h', hact]
      have hsumC : (∑ v : Fin 4, if hasBit4 (narActiveMask cur) v = true then (h v).length else 0) =
          ∑ v ∈ sC, (h v).length := by
        rw [← Finset.sum_filter]
      rw [hsumT, hsumC]
      have hinj : Set.InjOn ren sT := by
        intro u hu v hv heq
        have hu' : hasBit4 (narActiveMask tgt) u = true := (Finset.mem_filter.mp hu).2
        have hv' : hasBit4 (narActiveMask tgt) v = true := (Finset.mem_filter.mp hv).2
        have h2 := hvars u
        simp only [hu', ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
          true_implies] at h2
        have h3 := h2.2 v
        have heq' : applyRen4 sw.r0 sw.r1 sw.r2 sw.r3 u = applyRen4 sw.r0 sw.r1 sw.r2 sw.r3 v := heq
        simp only [hv', heq', and_self, ↓reduceIte, beq_iff_eq] at h3
        exact h3
      have hsub : sT.image ren ⊆ sC := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        have hu' : hasBit4 (narActiveMask tgt) u = true := (Finset.mem_filter.mp hu).2
        have h2 := hvars u
        simp only [hu', ↓reduceIte, Bool.and_eq_true] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1⟩
      calc
        ∑ u ∈ sT, (h (ren u)).length = ∑ v ∈ sT.image ren, (h v).length :=
          (Finset.sum_image (f := fun v => (h v).length) (g := ren) hinj).symm
        _ ≤ ∑ v ∈ sC, (h v).length := Finset.sum_le_sum_of_subset hsub
    have h'_frags : ∀ uf ∈ tgt, SatNFrag h' uf := by
      intro uf huf
      rcases List.mem_iff_getElem.mp huf with ⟨i, hi, rfl⟩
      have hfi := hfmap i hi
      have hgetT : tgt[i]? = some tgt[i] := List.getElem?_eq_getElem hi
      have hsi_lt : i < sw.fmap.length := by omega
      have hgetM : sw.fmap[i]? = some sw.fmap[i] := List.getElem?_eq_getElem hsi_lt
      simp only [hgetT, hgetM] at hfi
      cases hgetC : cur[sw.fmap[i]]? with
      | none => simp [hgetC] at hfi
      | some sf =>
        simp only [hgetC] at hfi
        have hag : ∀ u ∈ tgt[i].vars, h' u = h (ren u) := by
          intro u hu
          have hact : hasBit4 (narActiveMask tgt) u = true :=
            (hasBit4_narActiveMask tgt u).mpr ⟨tgt[i], List.getElem_mem hi, hu⟩
          simp [h', hact]
        exact satNFrag_of_checkNFragSub hfi hag (hfrags sf (List.mem_of_getElem? hgetC))
    exact htgt_dead tgt hget (narMeasure tgt h') h'_meas ⟨h', h'_ne, rfl, h'_frags⟩

/-! ### Short Substitution on `NFrag` and `NState` -/

def substNBody (var : Fin 4) (val : List (Fin 3)) :
    List (Fin 4) → List (List (Fin 3)) →
      Option (List (Fin 3) × List (Fin 4) × List (List (Fin 3)) × List (Fin 3))
  | [], _ => some ([], [], [], [])
  | [v], _ =>
    if v == var then some (val, [], [], [])
    else some ([], [v], [], [])
  | v :: v₂ :: vs, g :: gs =>
    match substNBody var val (v₂ :: vs) gs with
    | none => none
    | some (lead, vars', gaps', trail) =>
      if v == var then
        some (val ++ g ++ lead, vars', gaps', trail)
      else
        match vars' with
        | [] => some ([], [v], [], g ++ lead)
        | _ :: _ =>
          let gap := g ++ lead
          if inNarF gap then some ([], v :: vars', gap :: gaps', trail)
          else none
  | v :: _, [] =>
    if v == var then some (val, [], [], [])
    else some ([], [v], [], [])

def substNFrag (f : NFrag) (var : Fin 4) (val : List (Fin 3)) : Option (Option NFrag) :=
  match substNBody var val f.vars f.gaps with
  | none => none
  | some (lead, vars', gaps', trail) =>
    match vars' with
    | [] => if validBothNar (f.l ++ lead ++ f.r) f.lmask f.rmask then some none else none
    | _ :: _ =>
      let nl := f.l ++ lead
      let nr := trail ++ f.r
      let nlm := normLmaskNar nl f.lmask
      let nrm := normRmaskNar nr f.rmask
      if nlm != 0 && nrm != 0 then some (some ⟨vars', gaps', nl, nr, nlm, nrm⟩)
      else none

def substNState (st : NState) (var : Fin 4) (val : List (Fin 3)) : Option NState :=
  match st with
  | [] => some []
  | f :: fs =>
    match substNFrag f var val with
    | none => none
    | some none => substNState fs var val
    | some (some f') => (substNState fs var val).map (f' :: ·)

private theorem substNBody_sound (h : Fin 4 → List (Fin 3)) (var : Fin 4) (val : List (Fin 3))
    (hvar : h var = val) :
    ∀ (vars : List (Fin 4)) (gaps : List (List (Fin 3))),
      IsFactorInf (evalNBody h vars gaps) nar →
      ∃ lead vars' gaps' trail,
        substNBody var val vars gaps = some (lead, vars', gaps', trail) ∧
        (∀ u ∈ vars', u ≠ var ∧ u ∈ vars) ∧
        (vars' = [] → evalNBody h vars gaps = lead) ∧
        (vars' ≠ [] → evalNBody h vars gaps = lead ++ evalNBody h vars' gaps' ++ trail) := by
  intro vars
  induction vars with
  | nil => intro _ _; exact ⟨[], [], [], [], rfl, by simp, fun _ => rfl, fun hne => (hne rfl).elim⟩
  | cons v rest ih =>
    intro gaps hfac
    cases rest with
    | nil =>
      by_cases hv : v = var
      · subst hv
        refine ⟨val, [], [], [], by simp [substNBody], by simp, fun _ => ?_, fun hne => (hne rfl).elim⟩
        simpa [evalNBody] using hvar
      · have hbeq : (v == var) = false := beq_false_of_ne hv
        refine ⟨[], [v], [], [], by simp [substNBody, hbeq], ?_, (fun hne => by cases hne), fun _ => ?_⟩
        · intro u hu; simp at hu; subst hu; exact ⟨hv, List.mem_cons_self⟩
        · simp [evalNBody]
    | cons v₂ vs =>
      cases gaps with
      | nil =>
        by_cases hv : v = var
        · subst hv
          refine ⟨val, [], [], [], by simp [substNBody], by simp, fun _ => ?_, fun hne => (hne rfl).elim⟩
          simpa [evalNBody] using hvar
        · have hbeq : (v == var) = false := beq_false_of_ne hv
          refine ⟨[], [v], [], [], by simp [substNBody, hbeq], ?_, (fun hne => by cases hne), fun _ => ?_⟩
          · intro u hu; simp at hu; subst hu; exact ⟨hv, List.mem_cons_self⟩
          · simp [evalNBody]
      | cons g gs =>
        have hfac_tail : IsFactorInf (evalNBody h (v₂ :: vs) gs) nar :=
          isFactorInf_of_isFactor_nar ⟨h v ++ g, [], by simp [evalNBody, List.append_assoc]⟩ hfac
        rcases ih gs hfac_tail with ⟨lead, vars', gaps', trail, hsub, hmem, hnil, hcons⟩
        by_cases hv : v = var
        · subst hv
          refine ⟨val ++ g ++ lead, vars', gaps', trail, by simp [substNBody, hsub], ?_, ?_, ?_⟩
          · intro u hu; rcases hmem u hu with ⟨hne, hm⟩; exact ⟨hne, List.mem_cons_of_mem _ hm⟩
          · intro h0; simp only [evalNBody, hvar, hnil h0, List.append_assoc]
          · intro hne; simp only [evalNBody, hvar, hcons hne, List.append_assoc]
        · have hbeq : (v == var) = false := beq_false_of_ne hv
          cases vars' with
          | nil =>
            refine ⟨[], [v], [], g ++ lead, by simp [substNBody, hsub, hbeq], ?_,
              (fun hne => by cases hne), fun _ => ?_⟩
            · intro u hu; simp at hu; subst hu; exact ⟨hv, List.mem_cons_self⟩
            · simp only [evalNBody, hnil rfl, List.nil_append, List.append_assoc]
          | cons u us =>
            have hne : u :: us ≠ [] := List.cons_ne_nil u us
            have hgap_fac : IsFactorInf (g ++ lead) nar := by
              have hfull : evalNBody h (v :: v₂ :: vs) (g :: gs) =
                  h v ++ (g ++ lead) ++ (evalNBody h (u :: us) gaps' ++ trail) := by
                simp only [evalNBody, hcons hne, List.append_assoc]
              rw [hfull] at hfac
              exact isFactorInf_of_isFactor_nar ⟨h v, evalNBody h (u :: us) gaps' ++ trail, rfl⟩ hfac
            have hin_gap : inNarF (g ++ lead) = true := isFactorInf_nar_imp_inNarF hgap_fac
            refine ⟨[], v :: u :: us, (g ++ lead) :: gaps', trail,
              by simp [substNBody, hsub, hbeq, hin_gap], ?_, (fun h0 => by cases h0), fun _ => ?_⟩
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact ⟨hv, List.mem_cons_self⟩
              · rcases hmem w hw' with ⟨hne', hm'⟩
                exact ⟨hne', List.mem_cons_of_mem _ hm'⟩
            · simp only [evalNBody, hcons hne, List.nil_append, List.append_assoc]

theorem substNFrag_sound {h : Fin 4 → List (Fin 3)} {var : Fin 4} {val : List (Fin 3)} {f : NFrag}
    (hvar : h var = val) (hsat : SatNFrag h f) :
    match substNFrag f var val with
    | none => False
    | some none => True
    | some (some f') => SatNFrag h f' ∧ ∀ u ∈ f'.vars, u ≠ var ∧ u ∈ f.vars := by
  rcases hsat with ⟨a, b, ha, hb, hfac⟩
  have hbody_fac : IsFactorInf (evalNBody h f.vars f.gaps) nar :=
    isFactorInf_of_isFactor_nar ⟨[a] ++ f.l, f.r ++ [b], by simp [List.append_assoc]⟩ hfac
  rcases substNBody_sound h var val hvar f.vars f.gaps hbody_fac with
    ⟨lead, vars', gaps', trail, hsub, hmem, hnil, hcons⟩
  unfold substNFrag
  rw [hsub]
  cases vars' with
  | nil =>
    have heq := hnil rfl
    have hfac' : IsFactorInf (a :: (f.l ++ lead ++ f.r) ++ [b]) nar := by
      simpa [heq, List.append_assoc] using hfac
    have hv := validBothNar_sound ha hb hfac'
    simp only [hv, ↓reduceIte]
  | cons u us =>
    have heq := hcons (List.cons_ne_nil u us)
    have hfac' : IsFactorInf ([a] ++ (f.l ++ lead) ++ evalNBody h (u :: us) gaps' ++ (trail ++ f.r) ++ [b]) nar := by
      simpa [heq, List.append_assoc] using hfac
    have hfacL : IsFactorInf (a :: (f.l ++ lead)) nar :=
      isFactorInf_of_isFactor_nar ⟨[], evalNBody h (u :: us) gaps' ++ (trail ++ f.r) ++ [b],
        by simp [List.append_assoc]⟩ hfac'
    have hfacR : IsFactorInf ((trail ++ f.r) ++ [b]) nar :=
      isFactorInf_of_isFactor_nar ⟨[a] ++ (f.l ++ lead) ++ evalNBody h (u :: us) gaps', [],
        by simp [List.append_assoc]⟩ hfac'
    rcases normLmaskNar_sound ha hfacL with ⟨hl_ne, ha'⟩
    rcases normRmaskNar_sound hb hfacR with ⟨hr_ne, hb'⟩
    have hbl : (normLmaskNar (f.l ++ lead) f.lmask != 0) = true := bne_iff_ne.mpr hl_ne
    have hbr : (normRmaskNar (trail ++ f.r) f.rmask != 0) = true := bne_iff_ne.mpr hr_ne
    simp only [hbl, hbr, Bool.and_self, ↓reduceIte]
    exact ⟨⟨a, b, ha', hb', hfac'⟩, hmem⟩

theorem substNState_sound {h : Fin 4 → List (Fin 3)} {st : NState} {var : Fin 4} {val : List (Fin 3)}
    (hvar : h var = val) (hact : hasBit4 (narActiveMask st) var = true)
    (hne : ∀ v, h v ≠ [])
    (hfrags : ∀ f ∈ st, SatNFrag h f) :
    ∃ st', substNState st var val = some st' ∧
      narMeasure st' h < narMeasure st h ∧
      (∀ u : Fin 4, hasBit4 (narActiveMask st') u = true → hasBit4 (narActiveMask st) u = true) ∧
      ∀ f' ∈ st', SatNFrag h f' := by
  have aux : ∀ (fs : NState), (∀ f ∈ fs, SatNFrag h f) →
      ∃ fs', substNState fs var val = some fs' ∧
        (∀ f' ∈ fs', SatNFrag h f') ∧
        (∀ f' ∈ fs', ∀ u ∈ f'.vars, u ≠ var ∧ ∃ f ∈ fs, u ∈ f.vars) := by
    intro fs
    induction fs with
    | nil => intro _; exact ⟨[], rfl, by simp, by simp⟩
    | cons f rest ih =>
      intro hs
      have h1 := substNFrag_sound hvar (hs f List.mem_cons_self)
      rcases ih (fun f' hf' => hs f' (List.mem_cons_of_mem _ hf')) with ⟨fs', hgo, hsat', hmem'⟩
      unfold substNState
      cases hsf : substNFrag f var val with
      | none => rw [hsf] at h1; exact h1.elim
      | some of' =>
        rw [hsf] at h1
        cases of' with
        | none =>
          refine ⟨fs', hgo, hsat', fun f' hf' u hu => ?_⟩
          rcases hmem' f' hf' u hu with ⟨hne', f0, hf0, hu0⟩
          exact ⟨hne', f0, List.mem_cons_of_mem _ hf0, hu0⟩
        | some f' =>
          simp only [hgo, Option.map_some]
          refine ⟨f' :: fs', rfl, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact h1.1
            · exact hsat' x hx'
          · intro x hx u hu
            rcases List.mem_cons.mp hx with rfl | hx'
            · rcases h1.2 u hu with ⟨hne', hu'⟩
              exact ⟨hne', f, List.mem_cons_self, hu'⟩
            · rcases hmem' x hx' u hu with ⟨hne', f0, hf0, hu0⟩
              exact ⟨hne', f0, List.mem_cons_of_mem _ hf0, hu0⟩
  rcases aux st hfrags with ⟨st', hgo, hsat', hmem'⟩
  have hsub_act : ∀ u : Fin 4, hasBit4 (narActiveMask st') u = true →
      u ≠ var ∧ hasBit4 (narActiveMask st) u = true := by
    intro u hu
    rcases (hasBit4_narActiveMask st' u).mp hu with ⟨f', hf', hu'⟩
    rcases hmem' f' hf' u hu' with ⟨hne', f0, hf0, hu0⟩
    exact ⟨hne', (hasBit4_narActiveMask st u).mpr ⟨f0, hf0, hu0⟩⟩
  have hmeas_lt : narMeasure st' h < narMeasure st h := by
    unfold narMeasure
    apply Finset.sum_lt_sum
    · intro u _
      by_cases hu' : hasBit4 (narActiveMask st') u = true
      · have hu := (hsub_act u hu').2
        simp [hu', hu]
      · simp [hu']
    · refine ⟨var, Finset.mem_univ var, ?_⟩
      have hvar' : hasBit4 (narActiveMask st') var = false := by
        cases h0 : hasBit4 (narActiveMask st') var with
        | false => rfl
        | true => exact ((hsub_act var h0).1 rfl).elim
      simp only [hvar', Bool.false_eq_true, ↓reduceIte, hact]
      exact List.length_pos_of_ne_nil (hne var)
  exact ⟨st', hgo, hmeas_lt, fun u hu => (hsub_act u hu).2, hsat'⟩

/-! ### Half-Variable Narayana Desubstitution (`NarDesubTree`) & Local Freeze+Desub (`NarTree`) -/

def decodeNar (t : List (Fin 3)) : Option (List (Fin 3)) :=
  match parseNar t with
  | some d => if inNarF d then some d else none
  | none => none

def desubNFrag (a : HalfAsg) (f : NFrag) : Option NFrag :=
  let rec goGaps : List (Fin 4) → List (List (Fin 3)) → Option (List (List (Fin 3)))
    | [_], [] => some []
    | u :: w :: rest, g :: gs =>
      match a.getP u, a.getS w with
      | some pi, some si =>
        match narPP[pi]?, narPS[si]? with
        | some p, some s =>
          match decodeNar (p ++ g ++ s) with
          | some d => (goGaps (w :: rest) gs).map (d :: ·)
          | none => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  match f.vars.head?, f.vars.getLast? with
  | some v0, some vk =>
    match a.getS v0, a.getP vk with
    | some si, some pi =>
      match narPS[si]?, narPP[pi]? with
      | some s0, some pk =>
        match lcovNar (f.l ++ s0) f.lmask, rcovNar (pk ++ f.r) f.rmask, goGaps f.vars f.gaps with
        | some (nl, nlm), some (nr, nrm), some ngaps => some ⟨f.vars, ngaps, nl, nr, nlm, nrm⟩
        | _, _, _ => none
      | _, _ => none
    | _, _ => none
  | _, _ => none

def desubNState (a : HalfAsg) (st : NState) : Option NState :=
  match st with
  | [] => some []
  | f :: fs =>
    match desubNFrag a f with
    | none => none
    | some f' => (desubNState a fs).map (f' :: ·)

/-- Pure binary half-variable desubstitution decision tree for `fNar` (`|PS| = |PP| = 2`). -/
inductive NarDesubTree where
  | deadLcov (fi : ℕ) : NarDesubTree
  | deadRcov (fi : ℕ) : NarDesubTree
  | deadGap (fi q : ℕ) : NarDesubTree
  | branchS (v : Fin 4) (c0 c1 : NarDesubTree) : NarDesubTree
  | branchP (v : Fin 4) (c0 c1 : NarDesubTree) : NarDesubTree
  | done (sw : SubWit) : NarDesubTree

def checkNarDesubTree (tbl : BinMap NState) (st : NState) (lmask : ℕ) :
    HalfAsg → NarDesubTree → Bool
  | a, .deadLcov fi =>
    match st[fi]? with
    | none => false
    | some f =>
      match f.vars.head? with
      | none => false
      | some v0 =>
        hasBit4 lmask v0 &&
        match a.getS v0 with
        | some si =>
          match narPS[si]? with
          | some s0 => (lcovNar (f.l ++ s0) f.lmask).isNone
          | none => false
        | none => false
  | a, .deadRcov fi =>
    match st[fi]? with
    | none => false
    | some f =>
      decide (f.gaps.length + 1 == f.vars.length) &&
      match f.vars.getLast? with
      | none => false
      | some vk =>
        hasBit4 lmask vk &&
        match a.getP vk with
        | some pi =>
          match narPP[pi]? with
          | some pk => (rcovNar (pk ++ f.r) f.rmask).isNone
          | none => false
        | none => false
  | a, .deadGap fi q =>
    match st[fi]? with
    | none => false
    | some f =>
      decide (f.gaps.length + 1 == f.vars.length) &&
      match f.vars[q]?, f.vars[q + 1]?, f.gaps[q]? with
      | some u, some v, some g =>
        hasBit4 lmask u && hasBit4 lmask v &&
        match a.getP u, a.getS v with
        | some pi, some si =>
          match narPP[pi]?, narPS[si]? with
          | some p, some s => (decodeNar (p ++ g ++ s)).isNone
          | _, _ => false
        | _, _ => false
      | _, _, _ => false
  | a, .branchS v c0 c1 =>
    hasBit4 lmask v &&
    checkNarDesubTree tbl st lmask (a.setS v 0) c0 &&
    checkNarDesubTree tbl st lmask (a.setS v 1) c1
  | a, .branchP v c0 c1 =>
    hasBit4 lmask v &&
    checkNarDesubTree tbl st lmask (a.setP v 0) c0 &&
    checkNarDesubTree tbl st lmask (a.setP v 1) c1
  | a, .done sw =>
    ((List.finRange 4).any fun v => hasBit4 (narActiveMask st) v) &&
    ((List.finRange 4).all fun v => !hasBit4 (narActiveMask st) v || hasBit4 lmask v) &&
    match desubNState a st with
    | some st' => checkSubNar tbl st' sw
    | none => false

private theorem evalNBody_head_split (h : Fin 4 → List (Fin 3)) {v : Fin 4} {vs : List (Fin 4)}
    {gs : List (List (Fin 3))} :
    ∃ suf, evalNBody h (v :: vs) gs = h v ++ suf := by
  cases vs with
  | nil => exact ⟨[], by simp [evalNBody]⟩
  | cons v2 vs' =>
    cases gs with
    | nil => exact ⟨[], by simp [evalNBody]⟩
    | cons g gs' => exact ⟨g ++ evalNBody h (v2 :: vs') gs', by simp [evalNBody, List.append_assoc]⟩

private theorem evalNBody_last_split (h : Fin 4 → List (Fin 3)) :
    ∀ (vs : List (Fin 4)) (gs : List (List (Fin 3))) (vk : Fin 4),
      gs.length + 1 = vs.length → vs.getLast? = some vk →
      ∃ pref, evalNBody h vs gs = pref ++ h vk := by
  intro vs; induction vs with
  | nil => intro _ _ _ hlast; cases hlast
  | cons v rest ih =>
    intro gs vk hlen hlast
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      exact ⟨[], by simp [evalNBody]⟩
    | cons v2 vs' =>
      cases gs with
      | nil => simp at hlen
      | cons g gs' =>
        have hlast' : (v2 :: vs').getLast? = some vk := by simpa using hlast
        rcases ih gs' vk (by simp at hlen ⊢; omega) hlast' with ⟨pref, hpref⟩
        exact ⟨h v ++ g ++ pref, by simp [evalNBody, hpref, List.append_assoc]⟩

private theorem evalNBody_gap_split (h : Fin 4 → List (Fin 3)) :
    ∀ (vs : List (Fin 4)) (gs : List (List (Fin 3))) (q : ℕ) (u w : Fin 4) (g : List (Fin 3)),
      gs.length + 1 = vs.length →
      vs[q]? = some u → vs[q + 1]? = some w → gs[q]? = some g →
      ∃ pref suf, evalNBody h vs gs = pref ++ h u ++ g ++ h w ++ suf := by
  intro vs; induction vs with
  | nil => intro _ _ _ _ _ _ hu; simp at hu
  | cons v rest ih =>
    intro gs q u w g hlen hu hw hg
    cases rest with
    | nil => simp at hw
    | cons v2 vs' =>
      cases gs with
      | nil => simp at hlen
      | cons g0 gs' =>
        cases q with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu hg
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hw
          subst hu; subst hw; subst hg
          rcases evalNBody_head_split h (v := v2) (vs := vs') (gs := gs') with ⟨suf, hsuf⟩
          exact ⟨[], suf, by simp [evalNBody, hsuf, List.append_assoc]⟩
        | succ q' =>
          simp only [List.getElem?_cons_succ] at hu hw hg
          rcases ih gs' q' u w g (by simp at hlen ⊢; omega) hu hw hg with ⟨pref, suf, hsp⟩
          exact ⟨h v ++ g0 ++ pref, suf, by simp [evalNBody, hsp, List.append_assoc]⟩

def HalfAsg.matchesNar (a : HalfAsg) (sVal pVal : Fin 4 → Fin 2) : Prop :=
  (∀ v si, a.getS v = some si → si = (sVal v).val) ∧
  (∀ v pi, a.getP v = some pi → pi = (pVal v).val)

private theorem halfAsg_matchesNar_setS {a : HalfAsg} {sVal pVal : Fin 4 → Fin 2}
    (hm : a.matchesNar sVal pVal) (v : Fin 4) :
    (a.setS v (sVal v).val).matchesNar sVal pVal := by
  refine ⟨fun u si hu => ?_, fun u pi hu => hm.2 u pi ?_⟩
  · by_cases huv : u = v
    · subst huv
      have h1 : (a.setS u (sVal u).val).getS u = some (sVal u).val := by
        fin_cases u <;> rfl
      rw [h1] at hu; exact (Option.some.inj hu).symm
    · have h1 : (a.setS v (sVal v).val).getS u = a.getS u := by
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | rfl
      rw [h1] at hu; exact hm.1 u si hu
  · have h1 : (a.setS v (sVal v).val).getP u = a.getP u := by
      fin_cases v <;> rfl
    rwa [h1] at hu

private theorem halfAsg_matchesNar_setP {a : HalfAsg} {sVal pVal : Fin 4 → Fin 2}
    (hm : a.matchesNar sVal pVal) (v : Fin 4) :
    (a.setP v (pVal v).val).matchesNar sVal pVal := by
  refine ⟨fun u si hu => hm.1 u si ?_, fun u pi hu => ?_⟩
  · have h1 : (a.setP v (pVal v).val).getS u = a.getS u := by
      fin_cases v <;> rfl
    rwa [h1] at hu
  · by_cases huv : u = v
    · subst huv
      have h1 : (a.setP u (pVal u).val).getP u = some (pVal u).val := by
        fin_cases u <;> rfl
      rw [h1] at hu; exact (Option.some.inj hu).symm
    · have h1 : (a.setP v (pVal v).val).getP u = a.getP u := by
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | rfl
      rw [h1] at hu; exact hm.2 u pi hu

private theorem desubNFrag_body_aux {h h' : Fin 4 → List (Fin 3)}
    {sVal pVal : Fin 4 → Fin 2} {a : HalfAsg}
    (hm : a.matchesNar sVal pVal) :
    ∀ (vs : List (Fin 4)) (gs ng : List (List (Fin 3))) (a0 ak : Fin 4),
      vs.head? = some a0 → vs.getLast? = some ak →
      (∀ v ∈ vs, h v = narPS[(sVal v).val] ++ applyMorph fNar (h' v) ++ narPP[(pVal v).val]) →
      desubNFrag.goGaps a vs gs = some ng →
      evalNBody h vs gs =
        narPS[(sVal a0).val] ++ applyMorph fNar (evalNBody h' vs ng) ++ narPP[(pVal ak).val] := by
  intro vs; induction vs with
  | nil => intro _ _ _ _ h1; cases h1
  | cons u rest ih =>
    intro gs ng a0 ak h1 h2 hd hgo
    simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h2; subst h2
      cases gs with
      | cons _ _ => simp [desubNFrag.goGaps] at hgo
      | nil =>
        simp only [desubNFrag.goGaps, Option.some.injEq] at hgo; subst hgo
        simpa [evalNBody] using hd u List.mem_cons_self
    | cons w ws =>
      cases gs with
      | nil => simp [desubNFrag.goGaps] at hgo
      | cons g gs' =>
        unfold desubNFrag.goGaps at hgo
        cases hpu : a.getP u with
        | none => simp [hpu] at hgo
        | some piu =>
          cases hsw : a.getS w with
          | none => simp [hpu, hsw] at hgo
          | some siw =>
            have hpiu : piu = (pVal u).val := hm.2 u piu hpu
            have hsiw : siw = (sVal w).val := hm.1 w siw hsw
            subst hpiu; subst hsiw
            have hgP : narPP[(pVal u).val]? = some narPP[(pVal u).val] := List.getElem?_eq_getElem (pVal u).isLt
            have hgS : narPS[(sVal w).val]? = some narPS[(sVal w).val] := List.getElem?_eq_getElem (sVal w).isLt
            simp only [hpu, hsw, hgP, hgS] at hgo
            cases hdec : decodeNar (narPP[(pVal u).val] ++ g ++ narPS[(sVal w).val]) with
            | none => rw [hdec] at hgo; cases hgo
            | some d =>
              rw [hdec] at hgo
              cases hgo' : desubNFrag.goGaps a (w :: ws) gs' with
              | none => rw [hgo'] at hgo; cases hgo
              | some ng' =>
                simp only [hgo', Option.map_some, Option.some.injEq] at hgo; subst hgo
                have hd_parse : applyMorph fNar d = narPP[(pVal u).val] ++ g ++ narPS[(sVal w).val] := by
                  unfold decodeNar at hdec
                  cases hp : parseNar (narPP[(pVal u).val] ++ g ++ narPS[(sVal w).val]) with
                  | none => rw [hp] at hdec; cases hdec
                  | some d' =>
                    rw [hp] at hdec
                    by_cases hin : inNarF d' = true
                    · simp only [hin, ↓reduceIte, Option.some.injEq] at hdec
                      subst hdec; exact parseNar_sound hp
                    · simp [hin] at hdec
                have hlast' : (w :: ws).getLast? = some ak := by simpa using h2
                have htail := ih gs' ng' w ak rfl hlast'
                  (fun v hv => hd v (List.mem_cons_of_mem _ hv)) hgo'
                have hhead := hd u List.mem_cons_self
                simp only [evalNBody, applyMorph_append, hhead, htail, hd_parse, List.append_assoc]

private theorem desubNFrag_goGaps_len {a : HalfAsg} :
    ∀ (vs : List (Fin 4)) (gs ng : List (List (Fin 3))),
      desubNFrag.goGaps a vs gs = some ng → gs.length + 1 = vs.length := by
  intro vs; induction vs with
  | nil => intro _ _ h; simp [desubNFrag.goGaps] at h
  | cons u rest ih =>
    intro gs ng h
    cases rest with
    | nil => cases gs <;> simp [desubNFrag.goGaps] at h ⊢
    | cons w' ws' =>
      cases gs with
      | nil => simp [desubNFrag.goGaps] at h
      | cons g gs' =>
        unfold desubNFrag.goGaps at h
        cases hpu : a.getP u with
        | none => simp [hpu] at h
        | some piu =>
          cases hsw : a.getS w' with
          | none => simp [hpu, hsw] at h
          | some siw =>
            simp only [hpu, hsw] at h
            cases hgP : narPP[piu]? with
            | none => simp [hgP] at h
            | some pp =>
              cases hgS : narPS[siw]? with
              | none => simp [hgP, hgS] at h
              | some ps =>
                simp only [hgP, hgS] at h
                cases hd' : decodeNar (pp ++ g ++ ps) with
                | none => rw [hd'] at h; cases h
                | some d =>
                  rw [hd'] at h
                  cases hr : desubNFrag.goGaps a (w' :: ws') gs' with
                  | none => rw [hr] at h; cases h
                  | some ng' => have := ih gs' ng' hr; simp only [List.length_cons] at this ⊢; omega

private theorem desubNFrag_sat_aux {h h' : Fin 4 → List (Fin 3)}
    {sVal pVal : Fin 4 → Fin 2} {f : NFrag} {v0 vk : Fin 4}
    {nl nr : List (Fin 3)} {nlm nrm : ℕ} {ngaps : List (List (Fin 3))}
    (hdecomp : ∀ v ∈ f.vars,
      h v = narPS[(sVal v).val] ++ applyMorph fNar (h' v) ++ narPP[(pVal v).val] ∧
      ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ h v ++ suf →
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length) ∧
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length + (applyMorph fNar (h' v)).length))
    (hhd : f.vars.head? = some v0) (hlt : f.vars.getLast? = some vk)
    (hflen_ok : f.gaps.length + 1 = f.vars.length)
    (hbeq : evalNBody h f.vars f.gaps =
      narPS[(sVal v0).val] ++ applyMorph fNar (evalNBody h' f.vars ngaps) ++ narPP[(pVal vk).val])
    (hlc : lcovNar (f.l ++ narPS[(sVal v0).val]) f.lmask = some (nl, nlm))
    (hrc : rcovNar (narPP[(pVal vk).val] ++ f.r) f.rmask = some (nr, nrm))
    (hsat : SatNFrag h f) :
    SatNFrag h' { vars := f.vars, gaps := ngaps, l := nl, r := nr, lmask := nlm, rmask := nrm } := by
  rcases hsat with ⟨aL, bR, haL, hbR, hsat_fac⟩
  rcases exists_iter_nar_of_isFactorInf hsat_fac with ⟨k, ⟨pref, suf, heq⟩⟩
  let w := iterMorph fNar k [0]
  have hw_int : IsFactorInf w nar := isFactorInf_nar_of_iter (n := k) ⟨[], [], by simp [w]⟩
  rcases isFactorInf_nar_has_neighbors hw_int with ⟨a₀, b₀, hw_nb⟩
  have hv0_mem : v0 ∈ f.vars := List.mem_of_head? hhd
  have hvk_mem : vk ∈ f.vars := List.mem_of_getLast? hlt
  have hb_start : IsBoundary fNar w (pref.length + 1 + f.l.length + (narPS[(sVal v0).val]).length) := by
    cases hvs : f.vars with
    | nil => rw [hvs] at hhd; cases hhd
    | cons v0' vs' =>
      rw [hvs, List.head?_cons, Option.some.injEq] at hhd; subst hhd
      rcases evalNBody_head_split h (v := v0') (vs := vs') (gs := f.gaps) with ⟨bsuf, hbsuf⟩
      have heq' : applyMorph fNar w = (pref ++ [aL] ++ f.l) ++ h v0' ++ (bsuf ++ f.r ++ [bR] ++ suf) := by
        rw [heq, hvs, hbsuf]; simp [List.append_assoc]
      have h1 := ((hdecomp v0' hv0_mem).2 w (pref ++ [aL] ++ f.l) (bsuf ++ f.r ++ [bR] ++ suf) heq').1
      have hpos : (pref ++ [aL] ++ f.l).length + (narPS[(sVal v0').val]).length =
          pref.length + 1 + f.l.length + (narPS[(sVal v0').val]).length := by
        simp only [List.length_append, List.length_singleton]
      rwa [hpos] at h1
  have hb_end : IsBoundary fNar w
      (pref.length + 1 + f.l.length + (narPS[(sVal v0).val]).length +
        (applyMorph fNar (evalNBody h' f.vars ngaps)).length) := by
    rcases evalNBody_last_split h f.vars f.gaps vk hflen_ok hlt with ⟨bpref, hbpref⟩
    have heq' : applyMorph fNar w = (pref ++ [aL] ++ f.l ++ bpref) ++ h vk ++ (f.r ++ [bR] ++ suf) := by
      rw [heq, hbpref]; simp [List.append_assoc]
    have h2 := ((hdecomp vk hvk_mem).2 w (pref ++ [aL] ++ f.l ++ bpref) (f.r ++ [bR] ++ suf) heq').2
    have hlen_body : (bpref ++ h vk).length =
        (narPS[(sVal v0).val]).length + (applyMorph fNar (evalNBody h' f.vars ngaps)).length +
        (narPP[(pVal vk).val]).length := by
      rw [← hbpref, hbeq]; simp [Nat.add_assoc]
    have hvk_len : (h vk).length =
        (narPS[(sVal vk).val]).length + (applyMorph fNar (h' vk)).length +
        (narPP[(pVal vk).val]).length := by
      rw [(hdecomp vk hvk_mem).1]; simp [Nat.add_assoc]
    have hpos_eq : (pref ++ [aL] ++ f.l ++ bpref).length + (narPS[(sVal vk).val]).length +
        (applyMorph fNar (h' vk)).length =
        pref.length + 1 + f.l.length + (narPS[(sVal v0).val]).length +
        (applyMorph fNar (evalNBody h' f.vars ngaps)).length := by
      simp only [List.length_append, List.length_singleton] at hlen_body ⊢; omega
    rwa [hpos_eq] at h2
  rcases boundary_slice fNar_nonempty (by omega) hb_start hb_end with
    ⟨w₁, w_mid, w₂, hw_eq, hl1, hl2, hmid_eq⟩
  have hslice : ((applyMorph fNar w).drop (pref.length + 1 + f.l.length + (narPS[(sVal v0).val]).length)).take
      (pref.length + 1 + f.l.length + (narPS[(sVal v0).val]).length +
        (applyMorph fNar (evalNBody h' f.vars ngaps)).length -
        (pref.length + 1 + f.l.length + (narPS[(sVal v0).val]).length)) =
      applyMorph fNar (evalNBody h' f.vars ngaps) := by
    have hsub : pref.length + 1 + f.l.length + (narPS[(sVal v0).val]).length +
        (applyMorph fNar (evalNBody h' f.vars ngaps)).length -
        (pref.length + 1 + f.l.length + (narPS[(sVal v0).val]).length) =
        (applyMorph fNar (evalNBody h' f.vars ngaps)).length := by omega
    rw [hsub]
    have heq_f : applyMorph fNar w =
        (pref ++ [aL] ++ f.l ++ narPS[(sVal v0).val]) ++
        (applyMorph fNar (evalNBody h' f.vars ngaps) ++
         (narPP[(pVal vk).val] ++ f.r ++ [bR] ++ suf)) := by
      rw [heq, hbeq]; simp [List.append_assoc]
    have hplen : (pref ++ [aL] ++ f.l ++ narPS[(sVal v0).val]).length =
        pref.length + 1 + f.l.length + (narPS[(sVal v0).val]).length := by
      simp only [List.length_append, List.length_singleton]
    rw [heq_f, ← hplen, List.drop_left, List.take_left]
  rw [hslice] at hmid_eq
  have hwmid : w_mid = evalNBody h' f.vars ngaps := applyMorph_fNar_injective hmid_eq
  subst hwmid
  have hw₁_nb : IsFactorInf (a₀ :: w₁) nar :=
    isFactorInf_of_isFactor_nar ⟨[], evalNBody h' f.vars ngaps ++ w₂ ++ [b₀],
      by rw [hw_eq]; simp [List.append_assoc]⟩ hw_nb
  have hw₂_nb : IsFactorInf (w₂ ++ [b₀]) nar :=
    isFactorInf_of_isFactor_nar ⟨[a₀] ++ w₁ ++ evalNBody h' f.vars ngaps, [],
      by rw [hw_eq]; simp [List.append_assoc]⟩ hw_nb
  have hl_suf : [aL] ++ (f.l ++ narPS[(sVal v0).val]) <:+ applyMorph fNar w₁ := by
    have heq_f : applyMorph fNar w =
        (pref ++ ([aL] ++ (f.l ++ narPS[(sVal v0).val]))) ++
        (applyMorph fNar (evalNBody h' f.vars ngaps) ++ narPP[(pVal vk).val] ++ f.r ++ [bR] ++ suf) := by
      rw [heq, hbeq]; simp [List.append_assoc]
    have ht := congrArg (List.take (applyMorph fNar w₁).length) heq_f
    have hwt : (applyMorph fNar w).take (applyMorph fNar w₁).length = applyMorph fNar w₁ := by
      rw [hw_eq, applyMorph_append, applyMorph_append, List.append_assoc, List.take_left]
    rw [hwt] at ht
    have hlenL : (pref ++ ([aL] ++ (f.l ++ narPS[(sVal v0).val]))).length = (applyMorph fNar w₁).length := by
      rw [hl1]; simp only [List.length_append, List.length_singleton]; omega
    rw [← hlenL, List.take_left] at ht
    exact ⟨pref, ht.symm⟩
  have hr_pref : (narPP[(pVal vk).val] ++ f.r) ++ [bR] <+: applyMorph fNar w₂ := by
    have heq_f : applyMorph fNar w =
        (pref ++ [aL] ++ f.l ++ narPS[(sVal v0).val] ++ applyMorph fNar (evalNBody h' f.vars ngaps)) ++
        (((narPP[(pVal vk).val] ++ f.r) ++ [bR]) ++ suf) := by
      rw [heq, hbeq]; simp [List.append_assoc]
    have hd := congrArg (List.drop (applyMorph fNar (w₁ ++ evalNBody h' f.vars ngaps)).length) heq_f
    have hwd : (applyMorph fNar w).drop (applyMorph fNar (w₁ ++ evalNBody h' f.vars ngaps)).length =
        applyMorph fNar w₂ := by
      have happ : applyMorph fNar w =
          applyMorph fNar (w₁ ++ evalNBody h' f.vars ngaps) ++ applyMorph fNar w₂ := by
        rw [hw_eq, applyMorph_append]
      rw [happ, List.drop_left]
    rw [hwd] at hd
    have hlenR : (pref ++ [aL] ++ f.l ++ narPS[(sVal v0).val] ++
        applyMorph fNar (evalNBody h' f.vars ngaps)).length =
        (applyMorph fNar (w₁ ++ evalNBody h' f.vars ngaps)).length := by
      rw [hl2]; simp only [List.length_append, List.length_singleton]
    rw [← hlenR, List.drop_left] at hd
    exact ⟨suf, hd.symm⟩
  rcases lcovNar_sound hw₁_nb haL hl_suf with ⟨nl', nlm', hnl'_eq, a', ha', w₁p, hw₁p⟩
  rcases rcovNar_sound hw₂_nb hbR hr_pref with ⟨nr', nrm', hnr'_eq, b', hb', w₂s, hw₂s⟩
  have hlpair : (nl', nlm') = (nl, nlm) := Option.some.inj (hnl'_eq.symm.trans hlc)
  have hrpair : (nr', nrm') = (nr, nrm) := Option.some.inj (hnr'_eq.symm.trans hrc)
  rcases Prod.mk.inj hlpair with ⟨rfl, rfl⟩
  rcases Prod.mk.inj hrpair with ⟨rfl, rfl⟩
  refine ⟨a', b', ha', hb', ?_⟩
  apply isFactorInf_of_isFactor_nar _ hw_nb
  refine ⟨w₁p, w₂s, ?_⟩
  have hfull : [a₀] ++ w ++ [b₀] = (a₀ :: w₁) ++ evalNBody h' f.vars ngaps ++ (w₂ ++ [b₀]) := by
    rw [hw_eq]; simp [List.append_assoc]
  rw [hfull, ← hw₁p, ← hw₂s]
  simp [List.append_assoc]

private theorem desubNFrag_sound {h h' : Fin 4 → List (Fin 3)}
    {sVal pVal : Fin 4 → Fin 2} {a : HalfAsg} {f f' : NFrag}
    (hm : a.matchesNar sVal pVal)
    (hdecomp : ∀ v ∈ f.vars,
      h v = narPS[(sVal v).val] ++ applyMorph fNar (h' v) ++ narPP[(pVal v).val] ∧
      ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ h v ++ suf →
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length) ∧
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length + (applyMorph fNar (h' v)).length))
    (hsat : SatNFrag h f)
    (hdes : desubNFrag a f = some f') :
    SatNFrag h' f' ∧ f'.vars = f.vars := by
  unfold desubNFrag at hdes
  cases hhd : f.vars.head? with
  | none => simp [hhd] at hdes
  | some v0 =>
    cases hlt : f.vars.getLast? with
    | none => simp [hhd, hlt] at hdes
    | some vk =>
      simp only [hhd, hlt] at hdes
      cases hgs : a.getS v0 with
      | none => simp [hgs] at hdes
      | some si =>
        cases hgp : a.getP vk with
        | none => simp [hgs, hgp] at hdes
        | some pi =>
          have hsi : si = (sVal v0).val := hm.1 v0 si hgs
          have hpi : pi = (pVal vk).val := hm.2 vk pi hgp
          subst hsi; subst hpi
          have hgetPS : narPS[(sVal v0).val]? = some narPS[(sVal v0).val] := List.getElem?_eq_getElem (sVal v0).isLt
          have hgetPP : narPP[(pVal vk).val]? = some narPP[(pVal vk).val] := List.getElem?_eq_getElem (pVal vk).isLt
          simp only [hgs, hgp, hgetPS, hgetPP] at hdes
          cases hlc : lcovNar (f.l ++ narPS[(sVal v0).val]) f.lmask with
          | none => simp [hlc] at hdes
          | some lres =>
            rcases lres with ⟨nl, nlm⟩
            cases hrc : rcovNar (narPP[(pVal vk).val] ++ f.r) f.rmask with
            | none => simp [hlc, hrc] at hdes
            | some rres =>
              rcases rres with ⟨nr, nrm⟩
              cases hgg : desubNFrag.goGaps a f.vars f.gaps with
              | none => simp [hlc, hrc, hgg] at hdes
              | some ngaps =>
                simp only [hlc, hrc, hgg, Option.some.injEq] at hdes
                subst hdes
                refine ⟨?_, rfl⟩
                exact desubNFrag_sat_aux hdecomp hhd hlt (desubNFrag_goGaps_len f.vars f.gaps ngaps hgg)
                  (desubNFrag_body_aux hm f.vars f.gaps ngaps v0 vk hhd hlt (fun v hv => (hdecomp v hv).1) hgg)
                  hlc hrc hsat

private theorem checkNarDesub_deadLcov_sound
    {tbl : BinMap NState} {st : NState} {lmask : ℕ} {h h' : Fin 4 → List (Fin 3)}
    {sVal pVal : Fin 4 → Fin 2}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = narPS[(sVal v).val] ++ applyMorph fNar (h' v) ++ narPP[(pVal v).val] ∧
      ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ h v ++ suf →
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length) ∧
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length + (applyMorph fNar (h' v)).length))
    (hfrags : ∀ f ∈ st, SatNFrag h f)
    {fi : ℕ} {a : HalfAsg} (hm : a.matchesNar sVal pVal)
    (hchk : checkNarDesubTree tbl st lmask a (.deadLcov fi) = true) : False := by
  unfold checkNarDesubTree at hchk
  cases hf : st[fi]? with
  | none => simp [hf] at hchk
  | some f =>
    simp only [hf] at hchk
    cases hhd : f.vars.head? with
    | none => simp [hhd] at hchk
    | some v0 =>
      simp only [hhd, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hlv0, hrest⟩
      cases hgs : a.getS v0 with
      | none => simp [hgs] at hrest
      | some si =>
        have hsi : si = (sVal v0).val := hm.1 v0 si hgs; subst hsi
        have hgPS : narPS[(sVal v0).val]? = some narPS[(sVal v0).val] := List.getElem?_eq_getElem (sVal v0).isLt
        simp only [hgs, hgPS, Option.isNone_iff_eq_none] at hrest
        rcases hfrags f (List.mem_of_getElem? hf) with ⟨aL, bR, haL, _, hsat_fac⟩
        rcases exists_iter_nar_of_isFactorInf hsat_fac with ⟨k, ⟨pref, suf, heq⟩⟩
        let w := iterMorph fNar k [0]
        have hw_int : IsFactorInf w nar := isFactorInf_nar_of_iter (n := k) ⟨[], [], by simp [w]⟩
        rcases isFactorInf_nar_has_neighbors hw_int with ⟨a₀, b₀, hw_nb⟩
        cases hvs : f.vars with
        | nil => rw [hvs] at hhd; cases hhd
        | cons v0' vs' =>
          rw [hvs, List.head?_cons, Option.some.injEq] at hhd; subst hhd
          rcases evalNBody_head_split h (v := v0') (vs := vs') (gs := f.gaps) with ⟨bsuf, hbsuf⟩
          have heq' : applyMorph fNar w = (pref ++ [aL] ++ f.l) ++ h v0' ++ (bsuf ++ f.r ++ [bR] ++ suf) := by
            rw [heq, hvs, hbsuf]; simp [List.append_assoc]
          have hdecomp := hlong v0' hlv0
          have hb := (hdecomp.2.2.2 w (pref ++ [aL] ++ f.l) (bsuf ++ f.r ++ [bR] ++ suf) heq').1
          rcases hb with ⟨w₁, w₂, hw_eq, hl1⟩
          have hw₁_nb : IsFactorInf (a₀ :: w₁) nar :=
            isFactorInf_of_isFactor_nar ⟨[], w₂ ++ [b₀], by rw [hw_eq]; simp [List.append_assoc]⟩ hw_nb
          have hl_suf : [aL] ++ (f.l ++ narPS[(sVal v0').val]) <:+ applyMorph fNar w₁ := by
            have heq2 : applyMorph fNar w =
                (pref ++ ([aL] ++ (f.l ++ narPS[(sVal v0').val]))) ++
                (applyMorph fNar (h' v0') ++ narPP[(pVal v0').val] ++ bsuf ++ f.r ++ [bR] ++ suf) := by
              rw [heq', hdecomp.2.2.1]; simp [List.append_assoc]
            have ht := congrArg (List.take (applyMorph fNar w₁).length) heq2
            have hwt : (applyMorph fNar w).take (applyMorph fNar w₁).length = applyMorph fNar w₁ := by
              rw [hw_eq, applyMorph_append, List.take_left]
            rw [hwt] at ht
            have hlenL : (pref ++ ([aL] ++ (f.l ++ narPS[(sVal v0').val]))).length = (applyMorph fNar w₁).length := by
              rw [hl1]; simp only [List.length_append, List.length_singleton]; omega
            rw [← hlenL, List.take_left] at ht
            exact ⟨pref, ht.symm⟩
          rcases lcovNar_sound hw₁_nb haL hl_suf with ⟨_, _, hsome, _⟩
          rw [hsome] at hrest; cases hrest

private theorem checkNarDesub_deadRcov_sound
    {tbl : BinMap NState} {st : NState} {lmask : ℕ} {h h' : Fin 4 → List (Fin 3)}
    {sVal pVal : Fin 4 → Fin 2}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = narPS[(sVal v).val] ++ applyMorph fNar (h' v) ++ narPP[(pVal v).val] ∧
      ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ h v ++ suf →
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length) ∧
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length + (applyMorph fNar (h' v)).length))
    (hfrags : ∀ f ∈ st, SatNFrag h f)
    {fi : ℕ} {a : HalfAsg} (hm : a.matchesNar sVal pVal)
    (hchk : checkNarDesubTree tbl st lmask a (.deadRcov fi) = true) : False := by
  unfold checkNarDesubTree at hchk
  cases hf : st[fi]? with
  | none => simp [hf] at hchk
  | some f =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨hlen_ok, hchk⟩
    cases hlt : f.vars.getLast? with
    | none => simp [hlt] at hchk
    | some vk =>
      simp only [hlt, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hlvk, hrest⟩
      cases hgp : a.getP vk with
      | none => simp [hgp] at hrest
      | some pi =>
        have hpi : pi = (pVal vk).val := hm.2 vk pi hgp; subst hpi
        have hgPP : narPP[(pVal vk).val]? = some narPP[(pVal vk).val] := List.getElem?_eq_getElem (pVal vk).isLt
        simp only [hgp, hgPP, Option.isNone_iff_eq_none] at hrest
        rcases hfrags f (List.mem_of_getElem? hf) with ⟨aL, bR, _, hbR, hsat_fac⟩
        rcases exists_iter_nar_of_isFactorInf hsat_fac with ⟨k, ⟨pref, suf, heq⟩⟩
        let w := iterMorph fNar k [0]
        have hw_int : IsFactorInf w nar := isFactorInf_nar_of_iter (n := k) ⟨[], [], by simp [w]⟩
        rcases isFactorInf_nar_has_neighbors hw_int with ⟨a₀, b₀, hw_nb⟩
        rcases evalNBody_last_split h f.vars f.gaps vk hlen_ok hlt with ⟨bpref, hbpref⟩
        have heq' : applyMorph fNar w = (pref ++ [aL] ++ f.l ++ bpref) ++ h vk ++ (f.r ++ [bR] ++ suf) := by
          rw [heq, hbpref]; simp [List.append_assoc]
        have hdecomp := hlong vk hlvk
        have hb := (hdecomp.2.2.2 w (pref ++ [aL] ++ f.l ++ bpref) (f.r ++ [bR] ++ suf) heq').2
        rcases hb with ⟨w₁, w₂, hw_eq, hl1⟩
        have hw₂_nb : IsFactorInf (w₂ ++ [b₀]) nar :=
          isFactorInf_of_isFactor_nar ⟨[a₀] ++ w₁, [], by rw [hw_eq]; simp [List.append_assoc]⟩ hw_nb
        have hr_pref : (narPP[(pVal vk).val] ++ f.r) ++ [bR] <+: applyMorph fNar w₂ := by
          have heq2 : applyMorph fNar w =
              ((pref ++ [aL] ++ f.l ++ bpref) ++ narPS[(sVal vk).val] ++ applyMorph fNar (h' vk)) ++
              (((narPP[(pVal vk).val] ++ f.r) ++ [bR]) ++ suf) := by
            rw [heq', hdecomp.2.2.1]; simp [List.append_assoc]
          have hd := congrArg (List.drop (applyMorph fNar w₁).length) heq2
          have hwd : (applyMorph fNar w).drop (applyMorph fNar w₁).length = applyMorph fNar w₂ := by
            rw [hw_eq, applyMorph_append, List.drop_left]
          rw [hwd] at hd
          have hlenL : ((pref ++ [aL] ++ f.l ++ bpref) ++ narPS[(sVal vk).val] ++ applyMorph fNar (h' vk)).length =
              (applyMorph fNar w₁).length := by
            rw [hl1]; simp only [List.length_append, List.length_singleton]
          rw [← hlenL, List.drop_left] at hd
          exact ⟨suf, hd.symm⟩
        rcases rcovNar_sound hw₂_nb hbR hr_pref with ⟨_, _, hsome, _⟩
        rw [hsome] at hrest; cases hrest

private theorem checkNarDesub_deadGap_sound
    {tbl : BinMap NState} {st : NState} {lmask : ℕ} {h h' : Fin 4 → List (Fin 3)}
    {sVal pVal : Fin 4 → Fin 2}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = narPS[(sVal v).val] ++ applyMorph fNar (h' v) ++ narPP[(pVal v).val] ∧
      ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ h v ++ suf →
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length) ∧
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length + (applyMorph fNar (h' v)).length))
    (hfrags : ∀ f ∈ st, SatNFrag h f)
    {fi q : ℕ} {a : HalfAsg} (hm : a.matchesNar sVal pVal)
    (hchk : checkNarDesubTree tbl st lmask a (.deadGap fi q) = true) : False := by
  unfold checkNarDesubTree at hchk
  cases hf : st[fi]? with
  | none => simp [hf] at hchk
  | some f =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨hlen_ok, hchk⟩
    cases hu : f.vars[q]? with
    | none => simp [hu] at hchk
    | some u =>
      cases hv : f.vars[q + 1]? with
      | none => simp [hu, hv] at hchk
      | some v =>
        cases hg : f.gaps[q]? with
        | none => simp [hu, hv, hg] at hchk
        | some g =>
          simp only [hu, hv, hg, Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨hlu, hlv⟩, hrest⟩
          cases hgp : a.getP u with
          | none => simp [hgp] at hrest
          | some pi =>
            cases hgs : a.getS v with
            | none => simp [hgp, hgs] at hrest
            | some si =>
              have hpi : pi = (pVal u).val := hm.2 u pi hgp; subst hpi
              have hsi : si = (sVal v).val := hm.1 v si hgs; subst hsi
              have hgPP : narPP[(pVal u).val]? = some narPP[(pVal u).val] := List.getElem?_eq_getElem (pVal u).isLt
              have hgPS : narPS[(sVal v).val]? = some narPS[(sVal v).val] := List.getElem?_eq_getElem (sVal v).isLt
              simp only [hgp, hgs, hgPP, hgPS, Option.isNone_iff_eq_none] at hrest
              rcases hfrags f (List.mem_of_getElem? hf) with ⟨aL, bR, _, _, hsat_fac⟩
              rcases exists_iter_nar_of_isFactorInf hsat_fac with ⟨k, ⟨pref, suf, heq⟩⟩
              let w := iterMorph fNar k [0]
              rcases evalNBody_gap_split h f.vars f.gaps q u v g hlen_ok hu hv hg with ⟨bpref, bsuf, hsp⟩
              have heq_u : applyMorph fNar w = (pref ++ [aL] ++ f.l ++ bpref) ++ h u ++ (g ++ h v ++ bsuf ++ f.r ++ [bR] ++ suf) := by
                rw [heq, hsp]; simp [List.append_assoc]
              have heq_v : applyMorph fNar w = (pref ++ [aL] ++ f.l ++ bpref ++ h u ++ g) ++ h v ++ (bsuf ++ f.r ++ [bR] ++ suf) := by
                rw [heq, hsp]; simp [List.append_assoc]
              have hdu := hlong u hlu
              have hdv := hlong v hlv
              have hb1 := (hdu.2.2.2 w (pref ++ [aL] ++ f.l ++ bpref) (g ++ h v ++ bsuf ++ f.r ++ [bR] ++ suf) heq_u).2
              have hb2 := (hdv.2.2.2 w (pref ++ [aL] ++ f.l ++ bpref ++ h u ++ g) (bsuf ++ f.r ++ [bR] ++ suf) heq_v).1
              have hu_len : (h u).length = (narPS[(sVal u).val]).length + (applyMorph fNar (h' u)).length + (narPP[(pVal u).val]).length := by
                rw [hdu.2.2.1]; simp [Nat.add_assoc]
              have hle : (pref ++ [aL] ++ f.l ++ bpref).length + (narPS[(sVal u).val]).length + (applyMorph fNar (h' u)).length ≤
                  (pref ++ [aL] ++ f.l ++ bpref ++ h u ++ g).length + (narPS[(sVal v).val]).length := by
                simp only [List.length_append]; omega
              rcases boundary_slice fNar_nonempty hle hb1 hb2 with ⟨w₁, w_mid, w₂, hw_eq, _, _, hmid_eq⟩
              have hslice_gap : ((applyMorph fNar w).drop
                  ((pref ++ [aL] ++ f.l ++ bpref).length + (narPS[(sVal u).val]).length + (applyMorph fNar (h' u)).length)).take
                  ((pref ++ [aL] ++ f.l ++ bpref ++ h u ++ g).length + (narPS[(sVal v).val]).length -
                    ((pref ++ [aL] ++ f.l ++ bpref).length + (narPS[(sVal u).val]).length + (applyMorph fNar (h' u)).length)) =
                  narPP[(pVal u).val] ++ g ++ narPS[(sVal v).val] := by
                have heq_mid : applyMorph fNar w =
                    ((pref ++ [aL] ++ f.l ++ bpref) ++ narPS[(sVal u).val] ++ applyMorph fNar (h' u)) ++
                    ((narPP[(pVal u).val] ++ g ++ narPS[(sVal v).val]) ++
                     (applyMorph fNar (h' v) ++ narPP[(pVal v).val] ++ bsuf ++ f.r ++ [bR] ++ suf)) := by
                  rw [heq_u, hdu.2.2.1, hdv.2.2.1]; simp [List.append_assoc]
                have hlp : ((pref ++ [aL] ++ f.l ++ bpref) ++ narPS[(sVal u).val] ++ applyMorph fNar (h' u)).length =
                    (pref ++ [aL] ++ f.l ++ bpref).length + (narPS[(sVal u).val]).length + (applyMorph fNar (h' u)).length := by
                  simp only [List.length_append, List.length_singleton]
                have hlg : (pref ++ [aL] ++ f.l ++ bpref ++ h u ++ g).length + (narPS[(sVal v).val]).length -
                    ((pref ++ [aL] ++ f.l ++ bpref).length + (narPS[(sVal u).val]).length + (applyMorph fNar (h' u)).length) =
                    (narPP[(pVal u).val] ++ g ++ narPS[(sVal v).val]).length := by
                  simp only [List.length_append]; omega
                rw [hlg, heq_mid, ← hlp, List.drop_left, List.take_left]
              rw [hslice_gap] at hmid_eq
              have hwmid_fac : IsFactorInf w_mid nar :=
                isFactorInf_nar_of_iter (n := k) ⟨w₁, w₂, by simpa [w] using hw_eq⟩
              have hdec : decodeNar (narPP[(pVal u).val] ++ g ++ narPS[(sVal v).val]) = some w_mid := by
                simp only [decodeNar, ← hmid_eq, parseNar_applyMorph,
                  isFactorInf_nar_imp_inNarF hwmid_fac, ↓reduceIte]
              rw [hdec] at hrest; cases hrest

private theorem checkNarDesub_done_sound
    {tbl : BinMap NState} {st : NState} {lmask : ℕ} {h h' : Fin 4 → List (Fin 3)}
    {sVal pVal : Fin 4 → Fin 2}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = narPS[(sVal v).val] ++ applyMorph fNar (h' v) ++ narPP[(pVal v).val] ∧
      ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ h v ++ suf →
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length) ∧
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length + (applyMorph fNar (h' v)).length))
    (hfrags : ∀ f ∈ st, SatNFrag h f)
    (htgt_dead : ∀ idx tgt, tbl.get idx = some tgt →
      ∀ μ' : ℕ, μ' < narMeasure st h → ¬ SatNState tgt μ')
    {sw : SubWit} {a : HalfAsg} (hm : a.matchesNar sVal pVal)
    (hchk : checkNarDesubTree tbl st lmask a (.done sw) = true) : False := by
  unfold checkNarDesubTree at hchk
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
    true_implies, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨v_act, hv_act⟩, hall_long⟩, hdes_sub⟩
  cases hdes : desubNState a st with
  | none => simp [hdes] at hdes_sub
  | some st' =>
    simp only [hdes] at hdes_sub
    have hlong_act : ∀ v : Fin 4, hasBit4 (narActiveMask st) v = true → hasBit4 lmask v = true := by
      intro v hv
      rcases hall_long v with hna | hl
      · rw [hv] at hna; cases hna
      · exact hl
    have haux : ∀ (fs fs' : NState),
        (∀ f ∈ fs, SatNFrag h f) →
        (∀ f ∈ fs, ∀ v ∈ f.vars, hasBit4 lmask v = true) →
        desubNState a fs = some fs' →
        (∀ f' ∈ fs', SatNFrag h' f') ∧
        (∀ v : Fin 4, (∃ f' ∈ fs', v ∈ f'.vars) ↔ (∃ f ∈ fs, v ∈ f.vars)) := by
      intro fs; induction fs with
      | nil =>
        intro fs' _ _ hgo; simp only [desubNState, Option.some.injEq] at hgo; subst hgo
        exact ⟨by simp, by simp⟩
      | cons f rest ih =>
        intro fs' hsat_fs hlm_fs hgo
        unfold desubNState at hgo
        cases hdf : desubNFrag a f with
        | none => simp [hdf] at hgo
        | some f0 =>
          simp only [hdf] at hgo
          cases hrest : desubNState a rest with
          | none => simp [hrest] at hgo
          | some fs0 =>
            simp only [hrest, Option.map_some, Option.some.injEq] at hgo; subst hgo
            have h1 := desubNFrag_sound hm
              (fun v hv => (hlong v (hlm_fs f List.mem_cons_self v hv)).2.2)
              (hsat_fs f List.mem_cons_self) hdf
            have h2 := ih fs0 (fun x hx => hsat_fs x (List.mem_cons_of_mem _ hx))
              (fun x hx => hlm_fs x (List.mem_cons_of_mem _ hx)) hrest
            refine ⟨?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact h1.1
              · exact h2.1 x hx'
            · intro v
              constructor
              · rintro ⟨x, hx, hvx⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨f, List.mem_cons_self, h1.2 ▸ hvx⟩
                · rcases (h2.2 v).mp ⟨x, hx', hvx⟩ with ⟨y, hy, hvy⟩
                  exact ⟨y, List.mem_cons_of_mem _ hy, hvy⟩
              · rintro ⟨x, hx, hvx⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨f0, List.mem_cons_self, h1.2.symm ▸ hvx⟩
                · rcases (h2.2 v).mpr ⟨x, hx', hvx⟩ with ⟨y, hy, hvy⟩
                  exact ⟨y, List.mem_cons_of_mem _ hy, hvy⟩
    have hres := haux st st' hfrags
      (fun f hf v hv => hlong_act v ((hasBit4_narActiveMask st v).mpr ⟨f, hf, hv⟩)) hdes
    let h'' : Fin 4 → List (Fin 3) := fun v =>
      if hasBit4 (narActiveMask st) v then h' v else [0]
    have h''_ne : ∀ v, h'' v ≠ [] := by
      intro v; dsimp [h'']; split
      · rename_i hva; exact (hlong v (hlong_act v hva)).1
      · decide
    have h''_sat : ∀ f' ∈ st', SatNFrag h'' f' := by
      intro f' hf'
      have hag : ∀ v ∈ f'.vars, h'' v = h' v := by
        intro v hv
        have hva : hasBit4 (narActiveMask st) v = true :=
          (hasBit4_narActiveMask st v).mpr ((hres.2 v).mp ⟨f', hf', hv⟩)
        simp [h'', hva]
      have hbeq : ∀ (vs : List (Fin 4)) (gs : List (List (Fin 3))),
          (∀ v ∈ vs, h'' v = h' v) → evalNBody h'' vs gs = evalNBody h' vs gs := by
        intro vs; induction vs with
        | nil => intro _ _; rfl
        | cons v vs ih =>
          intro gs hg; cases vs with
          | nil => exact hg v List.mem_cons_self
          | cons v2 vs' =>
            cases gs with
            | nil => exact hg v List.mem_cons_self
            | cons g gs' =>
              simp only [evalNBody]
              rw [hg v List.mem_cons_self, ih gs' (fun u hu => hg u (List.mem_cons_of_mem _ hu))]
      rcases hres.1 f' hf' with ⟨aL, bR, haL, hbR, hfac⟩
      exact ⟨aL, bR, haL, hbR, by rwa [hbeq f'.vars f'.gaps hag]⟩
    have hmeas_lt : narMeasure st' h'' < narMeasure st h := by
      unfold narMeasure
      have hact_eq : ∀ v : Fin 4, hasBit4 (narActiveMask st') v = hasBit4 (narActiveMask st) v := by
        intro v
        cases h1 : hasBit4 (narActiveMask st') v with
        | true =>
          exact ((hasBit4_narActiveMask st v).mpr ((hres.2 v).mp ((hasBit4_narActiveMask st' v).mp h1))).symm
        | false =>
          cases h2 : hasBit4 (narActiveMask st) v with
          | false => rfl
          | true =>
            have := (hasBit4_narActiveMask st' v).mpr ((hres.2 v).mpr ((hasBit4_narActiveMask st v).mp h2))
            rw [h1] at this; cases this
      apply Finset.sum_lt_sum
      · intro v _
        rw [hact_eq v]
        by_cases hva : hasBit4 (narActiveMask st) v = true
        · simp only [hva, ↓reduceIte, h'']
          exact Nat.le_of_lt (hlong v (hlong_act v hva)).2.1
        · simp [hva]
      · refine ⟨v_act, Finset.mem_univ v_act, ?_⟩
        rw [hact_eq v_act]
        simp only [hv_act, ↓reduceIte, h'']
        exact (hlong v_act (hlong_act v_act hv_act)).2.1
    exact checkSubNar_sound hdes_sub h''_ne h''_sat
      (fun tgt hget μ' hμ' => htgt_dead sw.target tgt hget μ' (Nat.lt_of_le_of_lt hμ' hmeas_lt))

theorem checkNarDesubTree_sound
    {tbl : BinMap NState} {st : NState} {lmask : ℕ} {h h' : Fin 4 → List (Fin 3)}
    {sVal pVal : Fin 4 → Fin 2}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧ (h' v).length < (h v).length ∧
      h v = narPS[(sVal v).val] ++ applyMorph fNar (h' v) ++ narPP[(pVal v).val] ∧
      ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ h v ++ suf →
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length) ∧
        IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length + (applyMorph fNar (h' v)).length))
    (hfrags : ∀ f ∈ st, SatNFrag h f)
    (htgt_dead : ∀ idx tgt, tbl.get idx = some tgt →
      ∀ μ' : ℕ, μ' < narMeasure st h → ¬ SatNState tgt μ')
    (dt : NarDesubTree) :
    ∀ a : HalfAsg, a.matchesNar sVal pVal → checkNarDesubTree tbl st lmask a dt = true → False := by
  induction dt with
  | deadLcov fi => intro a hm hchk; exact checkNarDesub_deadLcov_sound hlong hfrags hm hchk
  | deadRcov fi => intro a hm hchk; exact checkNarDesub_deadRcov_sound hlong hfrags hm hchk
  | deadGap fi q => intro a hm hchk; exact checkNarDesub_deadGap_sound hlong hfrags hm hchk
  | done sw => intro a hm hchk; exact checkNarDesub_done_sound hlong hfrags htgt_dead hm hchk
  | branchS v c0 c1 ih0 ih1 =>
    intro a hm hchk
    simp only [checkNarDesubTree, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨_, hc0⟩, hc1⟩
    rcases hsv : sVal v with ⟨val, hlt⟩
    have hcases : val = 0 ∨ val = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ih0 (a.setS v 0) (by simpa [hsv] using halfAsg_matchesNar_setS hm v) hc0
    · exact ih1 (a.setS v 1) (by simpa [hsv] using halfAsg_matchesNar_setS hm v) hc1
  | branchP v c0 c1 ih0 ih1 =>
    intro a hm hchk
    simp only [checkNarDesubTree, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨_, hc0⟩, hc1⟩
    rcases hpv : pVal v with ⟨val, hlt⟩
    have hcases : val = 0 ∨ val = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ih0 (a.setP v 0) (by simpa [hpv] using halfAsg_matchesNar_setP hm v) hc0
    · exact ih1 (a.setP v 1) (by simpa [hpv] using halfAsg_matchesNar_setP hm v) hc1

-- Local Freeze+Desub refutation tree for an all-free Narayana state (zero `lmask ≠ 0` states stored!).
mutual
inductive NarBranch where
  | deadFrag (fi : ℕ) : NarBranch
  | sub (sw : SubWit) : NarBranch
  | tree (t : NarTree) : NarBranch

inductive NarTree where
  | freeze (v : Fin 4) (longT : NarTree)
      (b0 b1 b2 b00 b01 b10 b12 b20 : NarBranch) : NarTree
  | desub (dt : NarDesubTree) : NarTree
end

mutual
def checkNarBranch (tbl : BinMap NState) (st : NState) (lmask : ℕ)
    (v : Fin 4) (val : List (Fin 3)) : NarBranch → Bool
  | .deadFrag fi =>
    match st[fi]? with
    | some f => (substNFrag f v val).isNone
    | none => false
  | .sub sw =>
    match substNState st v val with
    | some st' => checkSubNar tbl st' sw
    | none => false
  | .tree t =>
    match substNState st v val with
    | some st' => checkNarTree tbl st' lmask t
    | none => false

def checkNarTree (tbl : BinMap NState) (st : NState) (lmask : ℕ) : NarTree → Bool
  | .freeze v longT b0 b1 b2 b00 b01 b10 b12 b20 =>
    hasBit4 (narActiveMask st) v && !hasBit4 lmask v &&
    checkNarTree tbl st (setBit4 lmask v) longT &&
    checkNarBranch tbl st lmask v [0] b0 &&
    checkNarBranch tbl st lmask v [1] b1 &&
    checkNarBranch tbl st lmask v [2] b2 &&
    checkNarBranch tbl st lmask v [0, 0] b00 &&
    checkNarBranch tbl st lmask v [0, 1] b01 &&
    checkNarBranch tbl st lmask v [1, 0] b10 &&
    checkNarBranch tbl st lmask v [1, 2] b12 &&
    checkNarBranch tbl st lmask v [2, 0] b20
  | .desub dt => checkNarDesubTree tbl st lmask {} dt
end

def checkNarRoot (tbl : BinMap NState) (st : NState) (tr : NarTree) : Bool :=
  st.all NFrag.wf && checkNarTree tbl st 0 tr

private theorem nar_short_cases {u : List (Fin 3)} (hne : u ≠ []) (hle : u.length ≤ 2)
    (hfac : IsFactorInf u nar) :
    u = [0] ∨ u = [1] ∨ u = [2] ∨ u = [0, 0] ∨ u = [0, 1] ∨ u = [1, 0] ∨ u = [1, 2] ∨ u = [2, 0] := by
  have hval := validNar_of_isFactorInf_nar hfac
  match u with
  | [] => exact (hne rfl).elim
  | [a] => fin_cases a <;> simp
  | [a, b] =>
    have hbg := hval.1
    fin_cases a <;> fin_cases b <;> simp [narBigram] at hbg ⊢
  | _ :: _ :: _ :: _ => simp at hle

private theorem var_isFactorInf_nar_of_active {h : Fin 4 → List (Fin 3)} {st : NState} {v : Fin 4}
    (hwf : ∀ f ∈ st, f.gaps.length + 1 = f.vars.length)
    (hact : hasBit4 (narActiveMask st) v = true)
    (hfrags : ∀ f ∈ st, SatNFrag h f) : IsFactorInf (h v) nar := by
  rcases (hasBit4_narActiveMask st v).mp hact with ⟨f, hf, hv⟩
  have aux : ∀ (vs : List (Fin 4)) (gs : List (List (Fin 3))),
      gs.length + 1 = vs.length → v ∈ vs → IsFactor (h v) (evalNBody h vs gs) := by
    intro vs; induction vs with
    | nil => intro _ _ h0; cases h0
    | cons a rest ih =>
      intro gs hlen hmem
      cases rest with
      | nil =>
        rcases List.mem_cons.mp hmem with rfl | h0
        · exact ⟨[], [], by simp [evalNBody]⟩
        · cases h0
      | cons b bs =>
        cases gs with
        | nil => simp at hlen
        | cons g gs' =>
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact ⟨[], g ++ evalNBody h (b :: bs) gs', by simp [evalNBody]⟩
          · rcases ih gs' (by simp at hlen ⊢; omega) hmem' with ⟨p, s, heq⟩
            exact ⟨h a ++ g ++ p, s, by simp [evalNBody, ← heq, List.append_assoc]⟩
  rcases hfrags f hf with ⟨aL, bR, _, _, hfac⟩
  exact isFactorInf_of_isFactor_nar (isFactor_trans (aux f.vars f.gaps (hwf f hf) hv)
    ⟨[aL] ++ f.l, f.r ++ [bR], by simp [List.append_assoc]⟩) hfac

private theorem substNBody_wf {var : Fin 4} {val : List (Fin 3)} :
    ∀ (vars : List (Fin 4)) (gaps : List (List (Fin 3))) lead vars' gaps' trail,
      gaps.length + 1 = vars.length →
      substNBody var val vars gaps = some (lead, vars', gaps', trail) →
      vars' ≠ [] → gaps'.length + 1 = vars'.length := by
  intro vars; induction vars with
  | nil => intro _ _ _ _ _ h0; simp at h0
  | cons v rest ih =>
    intro gaps lead vars' gaps' trail hlen hsub hne
    cases rest with
    | nil =>
      by_cases hv : v = var
      · subst hv; simp [substNBody] at hsub; rcases hsub with ⟨_, rfl, _, _⟩; exact (hne rfl).elim
      · have hbq : (v == var) = false := beq_false_of_ne hv
        simp [substNBody, hbq] at hsub; rcases hsub with ⟨_, rfl, rfl, _⟩; rfl
    | cons v₂ vs =>
      cases gaps with
      | nil => simp at hlen
      | cons g gs =>
        unfold substNBody at hsub
        cases hs : substNBody var val (v₂ :: vs) gs with
        | none => simp [hs] at hsub
        | some res =>
          rcases res with ⟨ld, vs', gs', tr⟩
          simp only [hs] at hsub
          by_cases hv : v = var
          · subst hv; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsub
            rcases hsub with ⟨_, rfl, rfl, _⟩
            exact ih gs ld vs' gs' tr (by simp at hlen ⊢; omega) hs hne
          · have hbq : (v == var) = false := beq_false_of_ne hv
            simp only [hbq, Bool.false_eq_true, ↓reduceIte] at hsub
            cases vs' with
            | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hsub
              rcases hsub with ⟨_, rfl, rfl, _⟩; rfl
            | cons u us =>
              by_cases hin : inNarF (g ++ ld) = true
              · simp only [hin, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsub
                rcases hsub with ⟨_, rfl, rfl, _⟩
                have htail := ih gs ld (u :: us) gs' tr (by simp only [List.length_cons] at hlen ⊢; omega) hs (List.cons_ne_nil u us)
                simp only [List.length_cons] at htail ⊢; omega
              · simp [hin] at hsub

private theorem substNState_wf {st st' : NState} {var : Fin 4} {val : List (Fin 3)}
    (hwf : ∀ f ∈ st, f.gaps.length + 1 = f.vars.length)
    (hsub : substNState st var val = some st') :
    ∀ f' ∈ st', f'.gaps.length + 1 = f'.vars.length := by
  induction st generalizing st' with
  | nil => simp [substNState] at hsub; subst hsub; simp
  | cons f rest ih =>
    unfold substNState at hsub
    cases hsf : substNFrag f var val with
    | none => simp [hsf] at hsub
    | some of' =>
      cases of' with
      | none =>
        simp only [hsf] at hsub
        exact ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) hsub
      | some f' =>
        simp only [hsf] at hsub
        cases hsr : substNState rest var val with
        | none => simp [hsr] at hsub
        | some rest' =>
          simp only [hsr, Option.map_some, Option.some.injEq] at hsub; subst hsub
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · unfold substNFrag at hsf
            cases hsb : substNBody var val f.vars f.gaps with
            | none => simp [hsb] at hsf
            | some res =>
              rcases res with ⟨ld, vs', gs', tr⟩
              simp only [hsb] at hsf
              cases vs' with
              | nil =>
                by_cases hv : validBothNar (f.l ++ ld ++ f.r) f.lmask f.rmask = true
                · simp at hsf
                · simp at hsf
              | cons u us =>
                by_cases hnm : (normLmaskNar (f.l ++ ld) f.lmask != 0 && normRmaskNar (tr ++ f.r) f.rmask != 0) = true
                · simp only [hnm, ↓reduceIte, Option.some.injEq] at hsf; subst hsf
                  exact substNBody_wf f.vars f.gaps ld (u :: us) gs' tr (hwf f List.mem_cons_self) hsb (List.cons_ne_nil u us)
                · simp [hnm] at hsf
          · exact ih (fun y hy => hwf y (List.mem_cons_of_mem _ hy)) hsr x hx'

private theorem build_nar_long_decomps {h : Fin 4 → List (Fin 3)} {st : NState} {lmask : ℕ}
    (hwf : ∀ f ∈ st, f.gaps.length + 1 = f.vars.length)
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true → 3 ≤ (h v).length)
    (hfrags : ∀ f ∈ st, SatNFrag h f)
    (hact_long : ∀ v : Fin 4, hasBit4 lmask v = true → hasBit4 (narActiveMask st) v = true) :
    ∃ (sVal pVal : Fin 4 → Fin 2) (h' : Fin 4 → List (Fin 3)),
      ∀ v : Fin 4, hasBit4 lmask v = true →
        h' v ≠ [] ∧ (h' v).length < (h v).length ∧
        h v = narPS[(sVal v).val] ++ applyMorph fNar (h' v) ++ narPP[(pVal v).val] ∧
        ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ h v ++ suf →
          IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length) ∧
          IsBoundary fNar w (pref.length + (narPS[(sVal v).val]).length + (applyMorph fNar (h' v)).length) := by
  have hchoice : ∀ v : Fin 4, ∃ (si pi : Fin 2) (x' : List (Fin 3)),
      hasBit4 lmask v = true →
        x' ≠ [] ∧ x'.length < (h v).length ∧
        h v = narPS[si.val] ++ applyMorph fNar x' ++ narPP[pi.val] ∧
        ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ h v ++ suf →
          IsBoundary fNar w (pref.length + (narPS[si.val]).length) ∧
          IsBoundary fNar w (pref.length + (narPS[si.val]).length + (applyMorph fNar x').length) := by
    intro v
    by_cases hlv : hasBit4 lmask v = true
    · have hX := var_isFactorInf_nar_of_active hwf (hact_long v hlv) hfrags
      rcases nar_long_decomp (hlong v hlv) hX with ⟨si, pi, x', hne, hlt, heq, hbd⟩
      exact ⟨si, pi, x', fun _ => ⟨hne, hlt, heq, hbd⟩⟩
    · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, [], fun h => absurd h hlv⟩
  choose sVal pVal h' hspec using hchoice
  exact ⟨sVal, pVal, h', hspec⟩

mutual
private theorem checkNarBranch_sound
    {tbl : BinMap NState} {h : Fin 4 → List (Fin 3)} {μ₀ : ℕ}
    (hne : ∀ u, h u ≠ [])
    (htgt_dead : ∀ idx tgt, tbl.get idx = some tgt → ∀ μ' < μ₀, ¬ SatNState tgt μ') :
    ∀ (b : NarBranch) (st : NState) (lmask : ℕ) (v : Fin 4) (val : List (Fin 3)),
      narMeasure st h ≤ μ₀ →
      (∀ f ∈ st, f.gaps.length + 1 = f.vars.length) →
      (∀ u : Fin 4, hasBit4 lmask u = true → IsFactorInf (h u) nar ∧ 3 ≤ (h u).length) →
      hasBit4 (narActiveMask st) v = true →
      h v = val →
      (∀ f ∈ st, SatNFrag h f) →
      checkNarBranch tbl st lmask v val b = true → False
  | .deadFrag fi, st, _, v, val, _, _, _, _, hvar, hfrags, hchk => by
    unfold checkNarBranch at hchk
    cases hf : st[fi]? with
    | none => simp [hf] at hchk
    | some f =>
      simp only [hf, Option.isNone_iff_eq_none] at hchk
      have hs := substNFrag_sound hvar (hfrags f (List.mem_of_getElem? hf))
      rw [hchk] at hs; exact hs
  | .sub sw, st, _, v, val, hle, _, _, hact, hvar, hfrags, hchk => by
    unfold checkNarBranch at hchk
    rcases substNState_sound hvar hact hne hfrags with ⟨st', hsub, hlt, _, hsat'⟩
    rw [hsub] at hchk
    exact checkSubNar_sound hchk hne hsat'
      (fun tgt hget μ' hμ' => htgt_dead sw.target tgt hget μ' (by omega))
  | .tree t, st, lmask, v, val, hle, hwf, hlm, hact, hvar, hfrags, hchk => by
    unfold checkNarBranch at hchk
    rcases substNState_sound hvar hact hne hfrags with ⟨st', hsub, hlt, hsub_act, hsat'⟩
    rw [hsub] at hchk
    -- Note: every variable in `lmask` might no longer be active in `st'` if all its fragments disappeared!
    -- Wait: `lmask` only marks vars `≥ 3`, so `3 ≤ (h u).length` STILL holds; we only need `hasBit4 (narActiveMask st') u`
    -- for `build_nar_long_decomps`! Since `narActiveMask st'` is a subset of `narActiveMask st`, we restrict to active vars of `st'`!
    exact checkNarTree_sound hne htgt_dead t st' lmask (Nat.le_trans (Nat.le_of_lt hlt) hle)
      (substNState_wf hwf hsub) hlm hsat' hchk

/-- Soundness of `checkNarTree` for any `lmask` whose marked variables satisfy `IsFactorInf (h u) nar` and `3 ≤ (h u).length`. -/
theorem checkNarTree_sound
    {tbl : BinMap NState} {h : Fin 4 → List (Fin 3)} {μ₀ : ℕ}
    (hne : ∀ u, h u ≠ [])
    (htgt_dead : ∀ idx tgt, tbl.get idx = some tgt → ∀ μ' < μ₀, ¬ SatNState tgt μ') :
    ∀ (t : NarTree) (st : NState) (lmask : ℕ),
      narMeasure st h ≤ μ₀ →
      (∀ f ∈ st, f.gaps.length + 1 = f.vars.length) →
      (∀ u : Fin 4, hasBit4 lmask u = true → IsFactorInf (h u) nar ∧ 3 ≤ (h u).length) →
      (∀ f ∈ st, SatNFrag h f) →
      checkNarTree tbl st lmask t = true → False
  | .desub dt, st, lmask, hle, _, hlm, hfrags, hchk => by
    have hchoice : ∀ v : Fin 4, ∃ (si pi : Fin 2) (x' : List (Fin 3)),
        hasBit4 lmask v = true →
          x' ≠ [] ∧ x'.length < (h v).length ∧
          h v = narPS[si.val] ++ applyMorph fNar x' ++ narPP[pi.val] ∧
          ∀ (w pref suf : List (Fin 3)), applyMorph fNar w = pref ++ h v ++ suf →
            IsBoundary fNar w (pref.length + (narPS[si.val]).length) ∧
            IsBoundary fNar w (pref.length + (narPS[si.val]).length + (applyMorph fNar x').length) := by
      intro v
      by_cases hlv : hasBit4 lmask v = true
      · rcases nar_long_decomp (hlm v hlv).2 (hlm v hlv).1 with ⟨si, pi, x', h1, h2, h3, h4⟩
        exact ⟨si, pi, x', fun _ => ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, [], fun h => absurd h hlv⟩
    choose sVal pVal h' hspec using hchoice
    have hm0 : ({} : HalfAsg).matchesNar sVal pVal := by
      refine ⟨?_, ?_⟩
      · intro v _ h; fin_cases v <;> cases h
      · intro v _ h; fin_cases v <;> cases h
    exact checkNarDesubTree_sound hspec hfrags
      (fun idx tgt hget μ' hμ' => htgt_dead idx tgt hget μ' (Nat.lt_of_lt_of_le hμ' hle))
      dt {} hm0 hchk
  | .freeze v longT b0 b1 b2 b00 b01 b10 b12 b20, st, lmask, hle, hwf, hlm, hfrags, hchk => by
    simp only [checkNarTree, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv_act, _⟩, hlongT⟩, hb0⟩, hb1⟩, hb2⟩, hb00⟩, hb01⟩, hb10⟩, hb12⟩, hb20⟩
    have hv_fac : IsFactorInf (h v) nar := var_isFactorInf_nar_of_active hwf hv_act hfrags
    by_cases hlen : (h v).length ≤ 2
    · rcases nar_short_cases (hne v) hlen hv_fac with h0 | h1 | h2 | h00 | h01 | h10 | h12 | h20
      · exact checkNarBranch_sound hne htgt_dead b0 st lmask v [0] hle hwf hlm hv_act h0 hfrags hb0
      · exact checkNarBranch_sound hne htgt_dead b1 st lmask v [1] hle hwf hlm hv_act h1 hfrags hb1
      · exact checkNarBranch_sound hne htgt_dead b2 st lmask v [2] hle hwf hlm hv_act h2 hfrags hb2
      · exact checkNarBranch_sound hne htgt_dead b00 st lmask v [0, 0] hle hwf hlm hv_act h00 hfrags hb00
      · exact checkNarBranch_sound hne htgt_dead b01 st lmask v [0, 1] hle hwf hlm hv_act h01 hfrags hb01
      · exact checkNarBranch_sound hne htgt_dead b10 st lmask v [1, 0] hle hwf hlm hv_act h10 hfrags hb10
      · exact checkNarBranch_sound hne htgt_dead b12 st lmask v [1, 2] hle hwf hlm hv_act h12 hfrags hb12
      · exact checkNarBranch_sound hne htgt_dead b20 st lmask v [2, 0] hle hwf hlm hv_act h20 hfrags hb20
    · have hlm' : ∀ u : Fin 4, hasBit4 (setBit4 lmask v) u = true → IsFactorInf (h u) nar ∧ 3 ≤ (h u).length := by
        intro u hu
        simp only [hasBit4_setBit4, Bool.or_eq_true, decide_eq_true_eq] at hu
        rcases hu with hu0 | rfl
        · exact hlm u hu0
        · exact ⟨hv_fac, by omega⟩
      exact checkNarTree_sound hne htgt_dead longT st (setBit4 lmask v) hle hwf hlm' hfrags hlongT
end

/-- Check a contiguous slice `start .. start + chunk.length - 1` of verified `(state, tree)` pairs. -/
def checkNarSlice (tbl : BinMap NState) (start : ℕ) (chunk : List NarTree) : Bool :=
  (List.range chunk.length).all fun k =>
    match tbl.get (start + k), chunk[k]? with
    | some st, some tr => checkNarRoot tbl st tr
    | _, _ => false

theorem nar_step_of_checkSlice {tbl : BinMap NState} {start : ℕ}
    {chunk : List NarTree} (h : checkNarSlice tbl start chunk = true) :
    ∀ i, start ≤ i → i < start + chunk.length →
      ∃ st tr, tbl.get i = some st ∧ checkNarRoot tbl st tr = true := by
  intro i hlo hhi
  have hk : i - start < chunk.length := by omega
  have hall := List.all_eq_true.mp h (i - start) (List.mem_range.mpr hk)
  have hi : start + (i - start) = i := by omega
  rw [hi] at hall
  have hget : chunk[i - start]? = some chunk[i - start] := List.getElem?_eq_getElem hk
  rw [hget] at hall
  cases htbl : tbl.get i with
  | none => simp [htbl] at hall
  | some st =>
    simp only [htbl] at hall
    exact ⟨st, chunk[i - start], rfl, hall⟩

/-- **Master Shared Narayana Library Unsatisfiability Theorem**:
If every state stored in `tbl` (`0 .. n-1`) passes `checkNarRoot`, then NO state in `tbl`
is satisfiable in `nar` at ANY variable length `μ : ℕ`! -/
theorem nar_table_unsat_of_cert (tbl : BinMap NState) (n : ℕ)
    (hstep : ∀ i < n, ∃ st tr, tbl.get i = some st ∧ checkNarRoot tbl st tr = true)
    (htbl_bound : ∀ i st, tbl.get i = some st → i < n) :
    ∀ idx st, tbl.get idx = some st → ∀ μ : ℕ, ¬ SatNState st μ := by
  have hno : ∀ μ : ℕ, ∀ idx st, tbl.get idx = some st → ¬ SatNState st μ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro idx st hget hsat
      have hlt : idx < n := htbl_bound idx st hget
      rcases hstep idx hlt with ⟨st', tr, hget', hchk⟩
      have heq : st = st' := Option.some.inj (hget.symm.trans hget')
      subst heq
      simp only [checkNarRoot, Bool.and_eq_true, List.all_eq_true] at hchk
      have hwf : ∀ f ∈ st, f.gaps.length + 1 = f.vars.length := by
        intro f hf
        have h1 := hchk.1 f hf
        simp only [NFrag.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
        exact h1.2
      rcases hsat with ⟨h, hne, hmeas, hfrags⟩
      exact checkNarTree_sound hne (fun j tgt hj μ' hμ' => ih μ' hμ' j tgt hj)
        tr st 0 (Nat.le_of_eq hmeas) hwf
        (fun u hu => by fin_cases u <;> simp [hasBit4] at hu)
        hfrags hchk.2
  intro idx st hget μ
  exact hno μ idx st hget

end WitnessedNarChecker

end XYXAvoid
