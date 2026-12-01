/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanNarBase

import Mathlib.Tactic

/-!
# Pure-Kernel Level-0 Bridge (`W_alpha = α(nar)`, `W_beta = β(nar)`, `W_gamma = γ(nar)`)

This module bridges binary `xyx`-formula occurrences in `W_alpha`, `W_beta`, and `W_gamma`
down to the shared pure-kernel Narayana library (`nar_table_unsat_of_cert` in `MaxLeanNarBase`):

1. **Generic Morphic Factor Extraction & Minimal Preimage Bounds**:
   - `exists_interior_iter_nar_of_isFactorInf_morph`: every factor of `g(nar)` embeds inside
     `applyMorph g w` where `a₀ :: w ++ [b₀]` is a factor of `iterMorph fNar (n + 4) [0]`.
   - `exists_short_preimage_of_isFactor`: every nonempty binary factor `u` of `applyMorph g w`
     is covered by a factor `w'` of `w` satisfying `gMin * (w'.length - 2) + 2 ≤ u.length`.
2. **Generic Outer Covers (`lcovG_cands`, `rcovG_cands`, `weakLcovG`, `weakRcovG`)**:
   - Exact complete backtracking cover enumeration over `Fin 3` with 3-bit neighbor masks.
3. **Generic Synchronizing Morphism Specification (`L0Spec` / `L0SpecProof`)**:
   - Unified `g_long_decomp`, exact arbitrary-length binary factor checker `inGF`,
     `substL0State`, `desubL0State`, `L0DesubTree`, `L0ShortTree`, `L0Tree`, and
     `avoids_L0_of_cert`.
4. **Concrete Instances**:
   - `alphaSpec` (`0 ↦ 0, 1 ↦ 11, 2 ↦ 01`; `m = 2, L = 4`),
   - `betaSpec` (`0 ↦ 01, 1 ↦ 0, 2 ↦ 0110`; `m = 3, L = 7`),
   - `gammaSpec` (`0 ↦ 001, 1 ↦ 1001, 2 ↦ 101`; `m = 4, L = 8`).
-/

@[expose] public section

namespace XYXAvoid

section Level0Bridge

private theorem isFactorInf_of_isFactor {α : Type*} {u v : List α} {W : ℕ → α}
    (huv : IsFactor u v) (hv : IsFactorInf v W) : IsFactorInf u W := by
  rw [isFactorInf_iff_exists_prefix] at hv ⊢
  rcases hv with ⟨n, hn⟩
  exact ⟨n, isFactor_trans huv hn⟩

private theorem evalSBody_head_split (h : Fin 4 → List Bool) {v : Fin 4} {vs : List (Fin 4)}
    {gs : List (List Bool)} :
    ∃ suf, evalSBody h (v :: vs) gs = h v ++ suf := by
  cases vs with
  | nil => exact ⟨[], by simp [evalSBody]⟩
  | cons v2 vs' =>
    cases gs with
    | nil => exact ⟨[], by simp [evalSBody]⟩
    | cons g gs' => exact ⟨g ++ evalSBody h (v2 :: vs') gs', by simp [evalSBody, List.append_assoc]⟩

private theorem evalSBody_last_split (h : Fin 4 → List Bool) :
    ∀ (vs : List (Fin 4)) (gs : List (List Bool)) (vk : Fin 4),
      gs.length + 1 = vs.length → vs.getLast? = some vk →
      ∃ pref, evalSBody h vs gs = pref ++ h vk := by
  intro vs
  induction vs with
  | nil => intro _ _ _ hlast; cases hlast
  | cons v rest ih =>
    intro gs vk hlen hlast
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨[], by simp [evalSBody]⟩
    | cons v2 vs' =>
      cases gs with
      | nil => simp at hlen
      | cons g gs' =>
        have hlast' : (v2 :: vs').getLast? = some vk := by simpa using hlast
        rcases ih gs' vk (by simp at hlen ⊢; omega) hlast' with ⟨pref, hpref⟩
        exact ⟨h v ++ g ++ pref, by simp [evalSBody, hpref, List.append_assoc]⟩

private theorem evalSBody_gap_split (h : Fin 4 → List Bool) :
    ∀ (vs : List (Fin 4)) (gs : List (List Bool)) (q : ℕ) (u w : Fin 4) (g : List Bool),
      gs.length + 1 = vs.length →
      vs[q]? = some u → vs[q + 1]? = some w → gs[q]? = some g →
      ∃ pref suf, evalSBody h vs gs = pref ++ h u ++ g ++ h w ++ suf := by
  intro vs
  induction vs with
  | nil => intro _ _ _ _ _ _ hu; simp at hu
  | cons v rest ih =>
    intro gs q u w g hlen hu hw hg
    cases rest with
    | nil =>
      cases q with
      | zero => simp at hw
      | succ _ => simp at hu
    | cons v2 vs' =>
      cases gs with
      | nil => simp at hlen
      | cons g0 gs' =>
        cases q with
        | zero =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hu hw hg
          subst hu; subst hw; subst hg
          rcases evalSBody_head_split h (v := v2) (vs := vs') (gs := gs') with ⟨suf, hsuf⟩
          exact ⟨[], suf, by simp [evalSBody, hsuf, List.append_assoc]⟩
        | succ q' =>
          simp only [List.getElem?_cons_succ] at hu hw hg
          rcases ih gs' q' u w g (by simp at hlen ⊢; omega) hu hw hg with ⟨pref, suf, hsp⟩
          exact ⟨h v ++ g0 ++ pref, suf, by simp [evalSBody, hsp, List.append_assoc]⟩

/-! ### 1. Interior Factor Extraction & Short Preimages -/

private theorem iterMorph_fNar_four_split (n : ℕ) :
    iterMorph fNar (n + 4) [0] =
      iterMorph fNar n [0, 1, 2] ++ iterMorph fNar n [0] ++ iterMorph fNar n [0, 1] := by
  have h4 : iterMorph fNar 4 [0] = [0, 1, 2, 0, 0, 1] := by decide
  have hshift : ∀ k (w : List (Fin 3)), iterMorph fNar (k + 4) w = iterMorph fNar k (iterMorph fNar 4 w) := by
    intro k; induction k with
    | zero => intro w; rfl
    | succ k ih => intro w; rw [Nat.succ_add, iterMorph_succ, ih]; rfl
  rw [hshift n [0], h4]
  change iterMorph fNar n ([0, 1, 2] ++ [0] ++ [0, 1]) = _
  rw [iterMorph_append, iterMorph_append]

theorem exists_interior_iter_nar_of_isFactorInf_morph {g : Fin 3 → List Bool}
    (hg : ∀ a, g a ≠ []) {u : List Bool} (h : IsFactorInf u (applyMorphInf g hg nar)) :
    ∃ (n : ℕ) (a₀ b₀ : Fin 3) (w : List (Fin 3)),
      IsFactor (a₀ :: w ++ [b₀]) (iterMorph fNar (n + 4) [0]) ∧
      IsFactor u (applyMorph g w) := by
  rcases isFactorInf_iff_exists_prefix.mp h with ⟨k, hk⟩
  have hle : k ≤ (applyMorph g (prefixOf nar k)).length := by
    have h1 := applyMorph_length_ge g hg (prefixOf nar k)
    simp only [prefixOf_length] at h1; omega
  have hpref1 : prefixOf (applyMorphInf g hg nar) k <+: applyMorph g (prefixOf nar k) := by
    rw [applyMorphInf_prefix_take g hg nar k k hle]
    exact List.take_prefix k _
  have hlek : k ≤ (iterMorph fNar k [0]).length := by
    have hlt := lt_iterMorph_length fNar 0 fNar_nonempty fNar_prolongable k
    omega
  have hpref2 : prefixOf nar k <+: iterMorph fNar k [0] := by
    unfold nar
    rw [fixedPoint_prefix_take fNar 0 fNar_nonempty fNar_prolongable k k hlek]
    exact List.take_prefix k _
  have hfac_w : IsFactor u (applyMorph g (iterMorph fNar k [0])) :=
    isFactor_of_prefix hk (hpref1.trans (applyMorph_prefix_of_prefix g hpref2))
  let L := iterMorph fNar k [0, 1, 2]
  let R := iterMorph fNar k [0, 1]
  have hLne : L ≠ [] := iterMorph_ne_nil fNar fNar_nonempty k (by decide)
  have hRne : R ≠ [] := iterMorph_ne_nil fNar fNar_nonempty k (by decide)
  let a₀ := L.getLast hLne
  let b₀ := R.head hRne
  have hLsp : L = L.dropLast ++ [a₀] := (List.dropLast_append_getLast hLne).symm
  have hRsp : R = b₀ :: R.tail := (List.cons_head_tail hRne).symm
  refine ⟨k, a₀, b₀, iterMorph fNar k [0], ?_, hfac_w⟩
  refine ⟨L.dropLast, R.tail, ?_⟩
  rw [iterMorph_fNar_four_split k]
  change L ++ iterMorph fNar k [0] ++ R = L.dropLast ++ (a₀ :: iterMorph fNar k [0] ++ [b₀]) ++ R.tail
  rw [hLsp, hRsp]
  simp [List.append_assoc]

private theorem applyMorph_length_ge_mul {g : Fin 3 → List Bool} {gMin : ℕ}
    (hmin : ∀ a, gMin ≤ (g a).length) (w : List (Fin 3)) :
    gMin * w.length ≤ (applyMorph g w).length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    have ha := hmin a
    simp only [applyMorph_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

theorem exists_short_preimage_of_isFactor {g : Fin 3 → List Bool} {gMin : ℕ}
    (hmin : ∀ a, gMin ≤ (g a).length) {u : List Bool} {w : List (Fin 3)}
    (hfac : IsFactor u (applyMorph g w)) :
    ∃ w' : List (Fin 3), IsFactor w' w ∧ IsFactor u (applyMorph g w') ∧
      (w'.length ≤ 2 ∨ gMin * (w'.length - 2) + 2 ≤ u.length) := by
  have haux : ∀ n : ℕ, ∀ w' : List (Fin 3), w'.length = n →
      IsFactor w' w → IsFactor u (applyMorph g w') →
      ∃ w'' : List (Fin 3), IsFactor w'' w ∧ IsFactor u (applyMorph g w'') ∧
        (w''.length ≤ 2 ∨ gMin * (w''.length - 2) + 2 ≤ u.length) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w' hlen hfw' hfu'
      by_cases hle2 : w'.length ≤ 2
      · exact ⟨w', hfw', hfu', Or.inl hle2⟩
      · rcases hfu' with ⟨pref, suf, heq⟩
        cases w' with
        | nil => simp at hle2
        | cons a t =>
          have htne : t ≠ [] := by intro ht; subst ht; simp at hle2
          let mid := t.dropLast
          let b := t.getLast htne
          have htsp : t = mid ++ [b] := (List.dropLast_append_getLast htne).symm
          by_cases hp : (g a).length ≤ pref.length
          · -- Drop leading letter `a`
            have hfac_t : IsFactor u (applyMorph g t) := by
              refine ⟨pref.drop (g a).length, suf, ?_⟩
              have hd := congrArg (List.drop (g a).length) heq
              rw [applyMorph_cons, List.drop_left, List.append_assoc, List.drop_append_of_le_length hp] at hd
              simpa [List.append_assoc] using hd
            have hft : IsFactor t w := by
              rcases hfw' with ⟨p0, s0, rfl⟩
              exact ⟨p0 ++ [a], s0, by simp [List.append_assoc]⟩
            exact ih t.length (by simp at hlen; omega) t rfl hft hfac_t
          · by_cases hs : (g b).length ≤ suf.length
            · -- Drop trailing letter `b`
              have hfac_ab : IsFactor u (applyMorph g (a :: mid)) := by
                have htot : applyMorph g (a :: t) = applyMorph g (a :: mid) ++ g b := by
                  rw [htsp]; simp [applyMorph_cons, applyMorph_append, List.append_assoc]
                have hpre_len : (pref ++ u ++ suf.take (suf.length - (g b).length)).length =
                    (applyMorph g (a :: mid)).length := by
                  have h1 := congrArg List.length heq
                  rw [htot] at h1
                  simp only [List.length_append, List.length_take] at h1 ⊢; omega
                refine ⟨pref, suf.take (suf.length - (g b).length), ?_⟩
                have ht1 := congrArg (List.take (applyMorph g (a :: mid)).length) heq
                rw [htot, List.take_left] at ht1
                have hsuf_sp : suf = suf.take (suf.length - (g b).length) ++ suf.drop (suf.length - (g b).length) :=
                  (List.take_append_drop _ _).symm
                have heq2 : pref ++ u ++ suf = (pref ++ u ++ suf.take (suf.length - (g b).length)) ++ suf.drop (suf.length - (g b).length) := by
                  conv_lhs => rw [hsuf_sp]
                  simp [List.append_assoc]
                rw [heq2, ← hpre_len, List.take_left] at ht1
                exact ht1
              have hfm : IsFactor (a :: mid) w := by
                rcases hfw' with ⟨p0, s0, rfl⟩
                refine ⟨p0, b :: s0, ?_⟩
                rw [htsp]; simp [List.append_assoc]
              have hmlt : (a :: mid).length < n := by
                have htl : t.length = mid.length + 1 := by rw [htsp]; simp
                simp only [List.length_cons] at hlen ⊢; omega
              exact ih (a :: mid).length hmlt (a :: mid) rfl hfm hfac_ab
            · -- Both `a` and `b` are strictly necessary!
              refine ⟨a :: t, hfw', ⟨pref, suf, heq⟩, Or.inr ?_⟩
              have h1 := congrArg List.length heq
              have htot : applyMorph g (a :: t) = g a ++ applyMorph g mid ++ g b := by
                rw [htsp]; simp [applyMorph_cons, applyMorph_append, List.append_assoc]
              rw [htot] at h1
              simp only [List.length_append] at h1
              have hmid_ge := applyMorph_length_ge_mul hmin mid
              have hmid_len : (a :: t).length - 2 = mid.length := by
                have htl : t.length = mid.length + 1 := by rw [htsp]; simp
                simp only [List.length_cons]; omega
              rw [hmid_len]; omega
  exact haux w.length w rfl ⟨[], [], by simp⟩ hfac

/-! ### 2. Generic Complete Outer Covers (`lcovG_cands`, `rcovG_cands`, `weakLcovG`, `weakRcovG`) -/

def lcovG_cands_go (g : Fin 3 → List Bool) : ℕ → List Bool → List (List (Fin 3))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, t =>
    (List.finRange 3).flatMap fun c =>
      let gc := g c
      if t.length ≤ gc.length then
        if isSuffixBool t gc then [[c]] else []
      else
        if isSuffixBool gc t then
          (lcovG_cands_go g fuel (t.take (t.length - gc.length))).map (· ++ [c])
        else []

def lcovG_cands (g : Fin 3 → List Bool) (t : List Bool) : List (List (Fin 3)) :=
  lcovG_cands_go g t.length t

theorem lcovG_cands_go_complete {g : Fin 3 → List Bool} (hg : ∀ c, g c ≠ []) :
    ∀ (w : List (Fin 3)) (fuel : ℕ) (t : List Bool),
      t.length ≤ fuel → t <:+ applyMorph g w →
      ∃ u ∈ lcovG_cands_go g fuel t, u <:+ w := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro fuel t _ hsuf
    simp only [applyMorph_nil] at hsuf
    rcases hsuf with ⟨p, hp⟩
    have ht : t = [] := (List.append_eq_nil_iff.mp hp).2
    subst ht
    exact ⟨[], by cases fuel <;> simp [lcovG_cands_go], List.suffix_refl []⟩
  | append_singleton init c ih =>
    intro fuel t hfuel hsuf
    cases t with
    | nil =>
      exact ⟨[], by cases fuel <;> simp [lcovG_cands_go], List.nil_suffix⟩
    | cons x xs =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel' =>
        rw [applyMorph_append, applyMorph_singleton] at hsuf
        by_cases hle : (x :: xs).length ≤ (g c).length
        · have ht_gc : x :: xs <:+ g c := by
            rcases hsuf with ⟨p, hp⟩
            have hdrop := congrArg (List.drop (applyMorph g init).length) hp
            rw [List.drop_left] at hdrop
            have hplen : (applyMorph g init).length ≤ p.length := by
              have hlen := congrArg List.length hp
              simp only [List.length_append] at hlen; omega
            rw [List.drop_append_of_le_length hplen] at hdrop
            exact ⟨p.drop (applyMorph g init).length, hdrop⟩
          refine ⟨[c], ?_, ⟨init, rfl⟩⟩
          simp only [lcovG_cands_go, List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨c, by simp only [hle, ↓reduceIte, (isSuffixBool_iff _ _).mpr ht_gc, List.mem_singleton]⟩
        · have hgc_lt : (g c).length < (x :: xs).length := by omega
          have hgc_t : g c <:+ x :: xs := by
            rcases hsuf with ⟨p, hp⟩
            have hlen := congrArg List.length hp
            simp only [List.length_append] at hlen
            have hle_p : p.length ≤ (applyMorph g init).length := by omega
            have h1 : (p ++ (x :: xs)).drop ((applyMorph g init).length) =
                (x :: xs).drop ((applyMorph g init).length - p.length) := by
              rw [List.drop_append]
              have : p.drop (applyMorph g init).length = [] := List.drop_eq_nil_of_le hle_p
              rw [this, List.nil_append]
            have hd2 := congrArg (List.drop (applyMorph g init).length) hp
            rw [h1, List.drop_left] at hd2
            exact ⟨(x :: xs).take ((applyMorph g init).length - p.length), by
              rw [← hd2]; exact List.take_append_drop _ _⟩
          have htake_suf : (x :: xs).take ((x :: xs).length - (g c).length) <:+ applyMorph g init := by
            rcases hsuf with ⟨p, hp⟩
            rcases hgc_t with ⟨q, hq⟩
            have hqlen : q.length = (x :: xs).length - (g c).length := by
              have := congrArg List.length hq; simp only [List.length_append] at this; omega
            have hqeq : (x :: xs).take ((x :: xs).length - (g c).length) = q := by
              rw [← hqlen, ← hq, List.take_left]
            rw [hqeq]
            rw [← hq, ← List.append_assoc] at hp
            exact ⟨p, List.append_inj_left' hp rfl⟩
          have hgc_pos : 1 ≤ (g c).length := List.length_pos_of_ne_nil (hg c)
          have hf' : ((x :: xs).take ((x :: xs).length - (g c).length)).length ≤ fuel' := by
            simp only [List.length_take, List.length_cons] at hfuel ⊢; omega
          rcases ih fuel' ((x :: xs).take ((x :: xs).length - (g c).length)) hf' htake_suf with ⟨u, hu_mem, hu_suf⟩
          refine ⟨u ++ [c], ?_, ?_⟩
          · simp only [lcovG_cands_go, List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨c, ?_⟩
            simp only [hle, ↓reduceIte, (isSuffixBool_iff _ _).mpr hgc_t, List.mem_map]
            exact ⟨u, hu_mem, rfl⟩
          · rcases hu_suf with ⟨p, rfl⟩
            exact ⟨p, by simp [List.append_assoc]⟩

theorem lcovG_cands_complete {g : Fin 3 → List Bool} (hg : ∀ c, g c ≠ [])
    {w : List (Fin 3)} {t : List Bool} (hsuf : t <:+ applyMorph g w) :
    ∃ u ∈ lcovG_cands g t, u <:+ w :=
  lcovG_cands_go_complete hg w t.length t (Nat.le_refl _) hsuf

def rcovG_cands_go (g : Fin 3 → List Bool) : ℕ → List Bool → List (List (Fin 3))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, t =>
    (List.finRange 3).flatMap fun c =>
      let gc := g c
      if t.length ≤ gc.length then
        if isPrefixBool t gc then [[c]] else []
      else
        if isPrefixBool gc t then
          (rcovG_cands_go g fuel (t.drop gc.length)).map (c :: ·)
        else []

def rcovG_cands (g : Fin 3 → List Bool) (t : List Bool) : List (List (Fin 3)) :=
  rcovG_cands_go g t.length t

theorem rcovG_cands_go_complete {g : Fin 3 → List Bool} (hg : ∀ c, g c ≠ []) :
    ∀ (w : List (Fin 3)) (fuel : ℕ) (t : List Bool),
      t.length ≤ fuel → t <+: applyMorph g w →
      ∃ u ∈ rcovG_cands_go g fuel t, u <+: w := by
  intro w
  induction w with
  | nil =>
    intro fuel t _ hpref
    simp only [applyMorph_nil] at hpref
    rcases hpref with ⟨s, hs⟩
    have ht : t = [] := (List.append_eq_nil_iff.mp hs).1
    subst ht
    exact ⟨[], by cases fuel <;> simp [rcovG_cands_go], List.prefix_refl []⟩
  | cons c rest ih =>
    intro fuel t hfuel hpref
    cases t with
    | nil =>
      exact ⟨[], by cases fuel <;> simp [rcovG_cands_go], List.nil_prefix⟩
    | cons x xs =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel' =>
        rw [applyMorph_cons] at hpref
        by_cases hle : (x :: xs).length ≤ (g c).length
        · have ht_gc : x :: xs <+: g c := by
            rcases hpref with ⟨s, hs⟩
            have h2 := congrArg (List.take (g c).length) hs
            rw [List.take_left, List.take_append] at h2
            have htk : (x :: xs).take (g c).length = x :: xs := List.take_of_length_le hle
            rw [htk] at h2
            exact ⟨s.take ((g c).length - (x :: xs).length), h2⟩
          refine ⟨[c], ?_, ⟨rest, rfl⟩⟩
          simp only [rcovG_cands_go, List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨c, by simp only [hle, ↓reduceIte, (isPrefixBool_iff _ _).mpr ht_gc, List.mem_singleton]⟩
        · have hgc_lt : (g c).length < (x :: xs).length := by omega
          have hgc_t : g c <+: x :: xs := by
            rcases hpref with ⟨s, hs⟩
            have ht1 := congrArg (List.take (g c).length) hs
            rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hgc_lt)] at ht1
            have ht2 := List.take_append_drop (g c).length (x :: xs)
            rw [ht1] at ht2
            exact ⟨(x :: xs).drop (g c).length, ht2⟩
          have hdrop_pref : (x :: xs).drop (g c).length <+: applyMorph g rest := by
            rcases hpref with ⟨s, hs⟩
            have hd := congrArg (List.drop (g c).length) hs
            rw [List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hgc_lt)] at hd
            exact ⟨s, hd⟩
          have hgc_pos : 1 ≤ (g c).length := List.length_pos_of_ne_nil (hg c)
          have hf' : ((x :: xs).drop (g c).length).length ≤ fuel' := by
            simp only [List.length_drop, List.length_cons] at hfuel ⊢; omega
          rcases ih fuel' ((x :: xs).drop (g c).length) hf' hdrop_pref with ⟨u, hu_mem, hu_pref⟩
          refine ⟨c :: u, ?_, ?_⟩
          · simp only [rcovG_cands_go, List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨c, ?_⟩
            simp only [hle, ↓reduceIte, (isPrefixBool_iff _ _).mpr hgc_t, List.mem_map]
            exact ⟨u, hu_mem, rfl⟩
          · rcases hu_pref with ⟨s, rfl⟩
            exact ⟨s, rfl⟩

theorem rcovG_cands_complete {g : Fin 3 → List Bool} (hg : ∀ c, g c ≠ [])
    {w : List (Fin 3)} {t : List Bool} (hpref : t <+: applyMorph g w) :
    ∃ u ∈ rcovG_cands g t, u <+: w :=
  rcovG_cands_go_complete hg w t.length t (Nat.le_refl _) hpref

/-! ### 3. Common Prefix / Suffix & Generic `weakLcovG` / `weakRcovG` -/

def commonPrefixFin3 : List (Fin 3) → List (Fin 3) → List (Fin 3)
  | a :: xs, b :: ys => if a == b then a :: commonPrefixFin3 xs ys else []
  | _, _ => []

theorem commonPrefixFin3_prefix_left (u v : List (Fin 3)) : commonPrefixFin3 u v <+: u := by
  induction u generalizing v with
  | nil => simp [commonPrefixFin3]
  | cons a xs ih =>
    cases v with
    | nil => simp [commonPrefixFin3]
    | cons b ys =>
      unfold commonPrefixFin3
      split
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

theorem commonPrefixFin3_prefix_right (u v : List (Fin 3)) : commonPrefixFin3 u v <+: v := by
  induction u generalizing v with
  | nil => simp [commonPrefixFin3]
  | cons a xs ih =>
    cases v with
    | nil => simp [commonPrefixFin3]
    | cons b ys =>
      unfold commonPrefixFin3
      split
      · rename_i heq
        simp only [beq_iff_eq] at heq; subst heq
        exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

def commonSuffixFin3 (u v : List (Fin 3)) : List (Fin 3) :=
  (commonPrefixFin3 u.reverse v.reverse).reverse

theorem commonSuffixFin3_suffix_left (u v : List (Fin 3)) : commonSuffixFin3 u v <:+ u := by
  have h := commonPrefixFin3_prefix_left u.reverse v.reverse
  rcases h with ⟨t, ht⟩
  refine ⟨t.reverse, ?_⟩
  have hr := congrArg List.reverse ht
  simpa [commonSuffixFin3, List.reverse_append] using hr

theorem commonSuffixFin3_suffix_right (u v : List (Fin 3)) : commonSuffixFin3 u v <:+ v := by
  have h := commonPrefixFin3_prefix_right u.reverse v.reverse
  rcases h with ⟨t, ht⟩
  refine ⟨t.reverse, ?_⟩
  have hr := congrArg List.reverse ht
  simpa [commonSuffixFin3, List.reverse_append] using hr

private theorem foldl_commonPrefix_prefix (u0 : List (Fin 3)) (xs : List (List (Fin 3))) :
    xs.foldl commonPrefixFin3 u0 <+: u0 ∧
    ∀ u ∈ xs, xs.foldl commonPrefixFin3 u0 <+: u := by
  induction xs generalizing u0 with
  | nil => exact ⟨List.prefix_refl _, by simp⟩
  | cons x rest ih =>
    have h1 := ih (commonPrefixFin3 u0 x)
    refine ⟨h1.1.trans (commonPrefixFin3_prefix_left u0 x), ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact h1.1.trans (commonPrefixFin3_prefix_right u0 u)
    · exact h1.2 u hu'

private theorem foldl_commonSuffix_suffix (u0 : List (Fin 3)) (xs : List (List (Fin 3))) :
    xs.foldl commonSuffixFin3 u0 <:+ u0 ∧
    ∀ u ∈ xs, xs.foldl commonSuffixFin3 u0 <:+ u := by
  induction xs generalizing u0 with
  | nil => exact ⟨List.suffix_refl _, by simp⟩
  | cons x rest ih =>
    have h1 := ih (commonSuffixFin3 u0 x)
    refine ⟨h1.1.trans (commonSuffixFin3_suffix_left u0 x), ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact h1.1.trans (commonSuffixFin3_suffix_right u0 u)
    · exact h1.2 u hu'

private theorem hasBit3_iff_testBit (n : ℕ) (a : Fin 3) :
    hasBit3 n a = true ↔ n.testBit a.val = true := by
  fin_cases a
  · simp [hasBit3, Nat.testBit_zero]
  · simp [hasBit3, Nat.testBit_succ, Nat.testBit_zero]
  · simp [hasBit3, Nat.testBit_succ, Nat.testBit_zero, Nat.div_div_eq_div_mul]

private theorem hasBit3_or_left {m₁ m₂ : ℕ} {a : Fin 3} (h : hasBit3 m₁ a = true) :
    hasBit3 (m₁ ||| m₂) a = true := by
  rw [hasBit3_iff_testBit] at h ⊢
  rw [Nat.testBit_or, h]; rfl

private theorem hasBit3_or_right {m₁ m₂ : ℕ} {a : Fin 3} (h : hasBit3 m₂ a = true) :
    hasBit3 (m₁ ||| m₂) a = true := by
  rw [Nat.or_comm]
  exact hasBit3_or_left h

private theorem hasBit3_single (a : Fin 3) : hasBit3 (1 <<< a.val) a = true := by
  fin_cases a <;> decide

private theorem foldl_or_hasBit3 {α : Type} (f : α → ℕ) (xs : List α) (init : ℕ) {a : Fin 3}
    (h : hasBit3 init a = true ∨ ∃ x ∈ xs, hasBit3 (f x) a = true) :
    hasBit3 (xs.foldl (fun acc x => acc ||| f x) init) a = true := by
  induction xs generalizing init with
  | nil =>
    rcases h with h0 | ⟨_, hx, _⟩
    · exact h0
    · cases hx
  | cons x rest ih =>
    apply ih
    rcases h with h0 | ⟨y, hy, hya⟩
    · exact Or.inl (hasBit3_or_left h0)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl (hasBit3_or_right hya)
      · exact Or.inr ⟨y, hy', hya⟩

def weakLcovG (g : Fin 3 → List Bool) (t : List Bool) : Option (List (Fin 3) × ℕ) :=
  if t.isEmpty then some ([], 7)
  else
    let cs := (lcovG_cands g t).filter inNarF
    match cs with
    | [] => none
    | u0 :: rest =>
      let s := rest.foldl commonSuffixFin3 u0
      let rawMask := cs.foldl (fun acc u =>
        if s.length < u.length then
          match u[u.length - s.length - 1]? with
          | some c => acc ||| (1 <<< c.val)
          | none => acc ||| 7
        else acc ||| 7) 0
      let m := normLmaskNar s rawMask
      if m == 0 then none else some (s, m)

theorem weakLcovG_sound {g : Fin 3 → List Bool} (hg : ∀ c, g c ≠ [])
    {t : List Bool} {w : List (Fin 3)} {a₀ : Fin 3}
    (hfac : IsFactorInf (a₀ :: w) nar) (hsuf : t <:+ applyMorph g w) :
    ∃ l lm, weakLcovG g t = some (l, lm) ∧
      ∃ a : Fin 3, hasBit3 lm a = true ∧ (a :: l) <:+ (a₀ :: w) := by
  unfold weakLcovG
  cases t with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    rcases w.eq_nil_or_concat with rfl | ⟨w', c, rfl⟩
    · exact ⟨[], 7, rfl, a₀, hasBit3_seven a₀, List.suffix_refl _⟩
    · refine ⟨[], 7, rfl, c, hasBit3_seven c, ⟨a₀ :: w', ?_⟩⟩
      simp
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rcases lcovG_cands_complete hg hsuf with ⟨u, hu_mem, hu_suf⟩
    have hu_fac : IsFactorInf u nar := by
      rcases hu_suf with ⟨p, rfl⟩
      exact isFactorInf_of_isFactor ⟨a₀ :: p, [], by simp⟩ hfac
    have hu_in : u ∈ (lcovG_cands g (x :: xs)).filter inNarF :=
      List.mem_filter.mpr ⟨hu_mem, isFactorInf_nar_imp_inNarF hu_fac⟩
    cases hcs : (lcovG_cands g (x :: xs)).filter inNarF with
    | nil => rw [hcs] at hu_in; cases hu_in
    | cons u0 rest =>
      rw [hcs] at hu_in
      let s := rest.foldl commonSuffixFin3 u0
      have hs_u : s <:+ u := by
        have hfold := foldl_commonSuffix_suffix u0 rest
        rcases List.mem_cons.mp hu_in with rfl | hmem
        · exact hfold.1
        · exact hfold.2 u hmem
      have hs_w : s <:+ w := hs_u.trans hu_suf
      rcases hs_w with ⟨pw, hpw⟩
      -- Character immediately before `s` in `a₀ :: w = (a₀ :: pw) ++ s`
      have hne_ap : a₀ :: pw ≠ [] := List.cons_ne_nil _ _
      let a := (a₀ :: pw).getLast hne_ap
      have hap_sp : a₀ :: pw = (a₀ :: pw).dropLast ++ [a] := (List.dropLast_append_getLast hne_ap).symm
      have has_suf : (a :: s) <:+ (a₀ :: w) := by
        refine ⟨(a₀ :: pw).dropLast, ?_⟩
        rw [← hpw]
        change (a₀ :: pw).dropLast ++ ([a] ++ s) = (a₀ :: pw) ++ s
        rw [← List.append_assoc, ← hap_sp]
      let fmask : List (Fin 3) → ℕ := fun u' =>
        if s.length < u'.length then
          match u'[u'.length - s.length - 1]? with
          | some c => 1 <<< c.val
          | none => 7
        else 7
      have hraw_eq : (u0 :: rest).foldl (fun acc u' =>
          if s.length < u'.length then
            match u'[u'.length - s.length - 1]? with
            | some c => acc ||| (1 <<< c.val)
            | none => acc ||| 7
          else acc ||| 7) 0 =
          (u0 :: rest).foldl (fun acc u' => acc ||| fmask u') 0 := by
        congr 1; funext acc u'; dsimp [fmask]; split <;> [split <;> rfl; rfl]
      have ha_raw : hasBit3 ((u0 :: rest).foldl (fun acc u' => acc ||| fmask u') 0) a = true := by
        apply foldl_or_hasBit3
        right
        refine ⟨u, hu_in, ?_⟩
        dsimp [fmask]
        by_cases hlt : s.length < u.length
        · simp only [hlt, ↓reduceIte]
          have hidx_lt : u.length - s.length - 1 < u.length := by omega
          rw [List.getElem?_eq_getElem hidx_lt]
          -- Show `u[u.length - s.length - 1] = a`
          rcases hs_u with ⟨pu, hpu⟩
          rcases hu_suf with ⟨pw', hpw'⟩
          have hp_eq : pw = pw' ++ pu := by
            have h1 : pw ++ s = (pw' ++ pu) ++ s := by
              rw [hpw, ← hpw', ← hpu, List.append_assoc]
            exact List.append_inj_left' h1 rfl
          have hpu_ne : pu ≠ [] := by
            intro hnil; subst hnil; simp at hpu; subst hpu; omega
          have hpu_len : pu.length = u.length - s.length := by
            have := congrArg List.length hpu; simp only [List.length_append] at this; omega
          have hget_u : u[u.length - s.length - 1]'hidx_lt = pu.getLast hpu_ne := by
            have h1 : u[u.length - s.length - 1]'hidx_lt = (pu ++ s)[u.length - s.length - 1]'(by rw [hpu]; exact hidx_lt) := by
              congr 1; exact hpu.symm
            rw [h1, List.getElem_append_left (by omega)]
            rw [List.getLast_eq_getElem]
            congr 1; omega
          have ha_eq : a = pu.getLast hpu_ne := by
            dsimp [a]
            have hcons : a₀ :: pw = (a₀ :: pw') ++ pu := by rw [hp_eq]; rfl
            have hgl : (a₀ :: pw).getLast hne_ap = ((a₀ :: pw') ++ pu).getLast (by rw [← hcons]; exact hne_ap) := by
              congr 1
            rw [hgl, List.getLast_append_of_ne_nil _ hpu_ne]
          rw [hget_u, ← ha_eq]
          exact hasBit3_single a
        · simp only [hlt, ↓reduceIte]
          exact hasBit3_seven a
      have has_fac : IsFactorInf (a :: s) nar := by
        rcases has_suf with ⟨p, hp⟩
        exact isFactorInf_of_isFactor ⟨p, [], by simpa using hp.symm⟩ hfac
      rcases normLmaskNar_sound ha_raw has_fac with ⟨hm_ne, ha_norm⟩
      have hbeq : (normLmaskNar s ((u0 :: rest).foldl (fun acc u' => acc ||| fmask u') 0) == 0) = false :=
        beq_false_of_ne hm_ne
      refine ⟨s, normLmaskNar s ((u0 :: rest).foldl (fun acc u' => acc ||| fmask u') 0), ?_, a, ha_norm, has_suf⟩
      dsimp only []
      rw [hraw_eq, hbeq]
      rfl

def weakRcovG (g : Fin 3 → List Bool) (t : List Bool) : Option (List (Fin 3) × ℕ) :=
  if t.isEmpty then some ([], 7)
  else
    let cs := (rcovG_cands g t).filter inNarF
    match cs with
    | [] => none
    | u0 :: rest =>
      let p := rest.foldl commonPrefixFin3 u0
      let rawMask := cs.foldl (fun acc u =>
        if p.length < u.length then
          match u[p.length]? with
          | some c => acc ||| (1 <<< c.val)
          | none => acc ||| 7
        else acc ||| 7) 0
      let m := normRmaskNar p rawMask
      if m == 0 then none else some (p, m)

theorem weakRcovG_sound {g : Fin 3 → List Bool} (hg : ∀ c, g c ≠ [])
    {t : List Bool} {w : List (Fin 3)} {b₀ : Fin 3}
    (hfac : IsFactorInf (w ++ [b₀]) nar) (hpref : t <+: applyMorph g w) :
    ∃ r rm, weakRcovG g t = some (r, rm) ∧
      ∃ b : Fin 3, hasBit3 rm b = true ∧ (r ++ [b]) <+: (w ++ [b₀]) := by
  unfold weakRcovG
  cases t with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    cases w with
    | nil => exact ⟨[], 7, rfl, b₀, hasBit3_seven b₀, List.prefix_refl _⟩
    | cons c rest =>
      exact ⟨[], 7, rfl, c, hasBit3_seven c, ⟨rest ++ [b₀], rfl⟩⟩
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rcases rcovG_cands_complete hg hpref with ⟨u, hu_mem, hu_pref⟩
    have hu_fac : IsFactorInf u nar := by
      rcases hu_pref with ⟨s, rfl⟩
      exact isFactorInf_of_isFactor ⟨[], s ++ [b₀], by simp [List.append_assoc]⟩ hfac
    have hu_in : u ∈ (rcovG_cands g (x :: xs)).filter inNarF :=
      List.mem_filter.mpr ⟨hu_mem, isFactorInf_nar_imp_inNarF hu_fac⟩
    cases hcs : (rcovG_cands g (x :: xs)).filter inNarF with
    | nil => rw [hcs] at hu_in; cases hu_in
    | cons u0 rest =>
      rw [hcs] at hu_in
      let p := rest.foldl commonPrefixFin3 u0
      have hp_u : p <+: u := by
        have hfold := foldl_commonPrefix_prefix u0 rest
        rcases List.mem_cons.mp hu_in with rfl | hmem
        · exact hfold.1
        · exact hfold.2 u hmem
      have hp_w : p <+: w := hp_u.trans hu_pref
      rcases hp_w with ⟨sw, hsw⟩
      have hne_sb : sw ++ [b₀] ≠ [] := by simp
      let b := (sw ++ [b₀]).head hne_sb
      have hsb_sp : sw ++ [b₀] = b :: (sw ++ [b₀]).tail := (List.cons_head_tail hne_sb).symm
      have hpb_pref : (p ++ [b]) <+: (w ++ [b₀]) := by
        refine ⟨(sw ++ [b₀]).tail, ?_⟩
        conv_rhs => rw [← hsw, List.append_assoc, hsb_sp]
        simp [List.append_assoc]
      let fmask : List (Fin 3) → ℕ := fun u' =>
        if p.length < u'.length then
          match u'[p.length]? with
          | some c => 1 <<< c.val
          | none => 7
        else 7
      have hraw_eq : (u0 :: rest).foldl (fun acc u' =>
          if p.length < u'.length then
            match u'[p.length]? with
            | some c => acc ||| (1 <<< c.val)
            | none => acc ||| 7
          else acc ||| 7) 0 =
          (u0 :: rest).foldl (fun acc u' => acc ||| fmask u') 0 := by
        congr 1; funext acc u'; dsimp [fmask]; split <;> [split <;> rfl; rfl]
      have hb_raw : hasBit3 ((u0 :: rest).foldl (fun acc u' => acc ||| fmask u') 0) b = true := by
        apply foldl_or_hasBit3
        right
        refine ⟨u, hu_in, ?_⟩
        dsimp [fmask]
        by_cases hlt : p.length < u.length
        · simp only [hlt, ↓reduceIte]
          rw [List.getElem?_eq_getElem hlt]
          rcases hp_u with ⟨su, hsu⟩
          rcases hu_pref with ⟨sw', hsw'⟩
          have hsw_eq : sw = su ++ sw' := by
            have h1 : p ++ sw = p ++ (su ++ sw') := by
              rw [hsw, ← hsw', ← hsu, List.append_assoc]
            exact List.append_cancel_left h1
          have hsu_ne : su ≠ [] := by
            intro hnil; subst hnil; simp at hsu; subst hsu; omega
          have hget_u : u[p.length]'hlt = su.head hsu_ne := by
            have h1 : u[p.length]'hlt = (p ++ su)[p.length]'(by rw [hsu]; exact hlt) := by
              congr 1; exact hsu.symm
            rw [h1, List.getElem_append_right (Nat.le_refl _)]
            simp [List.head_eq_getElem]
          have hb_eq : b = su.head hsu_ne := by
            dsimp [b]
            have hconc : sw ++ [b₀] = su ++ (sw' ++ [b₀]) := by rw [hsw_eq, List.append_assoc]
            have hhd : (sw ++ [b₀]).head hne_sb = (su ++ (sw' ++ [b₀])).head (by rw [← hconc]; exact hne_sb) := by
              congr 1
            rw [hhd, List.head_append_of_ne_nil hsu_ne]
          rw [hget_u, ← hb_eq]
          exact hasBit3_single b
        · simp only [hlt, ↓reduceIte]
          exact hasBit3_seven b
      have hpb_fac : IsFactorInf (p ++ [b]) nar := by
        rcases hpb_pref with ⟨s, hs⟩
        exact isFactorInf_of_isFactor ⟨[], s, by simpa using hs.symm⟩ hfac
      rcases normRmaskNar_sound hb_raw hpb_fac with ⟨hm_ne, hb_norm⟩
      have hbeq : (normRmaskNar p ((u0 :: rest).foldl (fun acc u' => acc ||| fmask u') 0) == 0) = false :=
        beq_false_of_ne hm_ne
      refine ⟨p, normRmaskNar p ((u0 :: rest).foldl (fun acc u' => acc ||| fmask u') 0), ?_, b, hb_norm, hpb_pref⟩
      dsimp only []
      rw [hraw_eq, hbeq]
      rfl

/-! ### 4. Generic Level-0 Synchronizing Morphism Specification (`L0Spec` / `L0SpecProof`) -/

structure L0Spec where
  g : Fin 3 → List Bool
  gMin : ℕ
  mSync : ℕ
  L : ℕ
  maxCL : ℕ
  minCR : ℕ
  gPS : List (List Bool)
  gPP : List (List Bool)
  cutG : List Bool → Option (ℕ × ℕ)
  parseG : List Bool → Option (List (Fin 3))
  shortTrie : BoolTrie

structure L0SpecProof (sp : L0Spec) where
  hg_min : ∀ a : Fin 3, sp.gMin ≤ (sp.g a).length
  hg_pos : 1 ≤ sp.gMin
  hms_pos : 1 ≤ sp.mSync
  hm_le_L : sp.mSync ≤ sp.L
  hgPS_ne : 0 < sp.gPS.length
  hgPP_ne : 0 < sp.gPP.length
  hL_gt : sp.mSync + sp.maxCL < sp.L + sp.minCR
  hmaxCL : sp.maxCL ≤ sp.mSync
  hminCR : sp.minCR ≤ sp.mSync
  hshort_trie : ∀ {u : List Bool}, u.length < sp.L →
    IsFactorInf u (applyMorphInf sp.g (fun a => List.ne_nil_of_length_pos (by have := hg_min a; omega)) nar) →
    sp.shortTrie.mem u = true
  hsync : ∀ {w : List (Fin 3)} {p : ℕ}, ValidNar w →
    p + sp.mSync ≤ (applyMorph sp.g w).length →
    ∃ cL cR, sp.cutG (((applyMorph sp.g w).drop p).take sp.mSync) = some (cL, cR) ∧
      cL ≤ sp.maxCL ∧ sp.minCR ≤ cR ∧ cR ≤ sp.mSync ∧
      IsBoundary sp.g w (p + cL) ∧ IsBoundary sp.g w (p + cR) ∧
      ((((applyMorph sp.g w).drop p).take sp.mSync).take cL) ∈ sp.gPS ∧
      ((((applyMorph sp.g w).drop p).take sp.mSync).drop cR) ∈ sp.gPP
  hparse_apply : ∀ (w : List (Fin 3)), sp.parseG (applyMorph sp.g w) = some w
  hparse_sound : ∀ {u : List Bool} {w : List (Fin 3)}, sp.parseG u = some w → applyMorph sp.g w = u

theorem L0SpecProof.hg_ne {sp : L0Spec} (pf : L0SpecProof sp) : ∀ a : Fin 3, sp.g a ≠ [] :=
  fun a => List.ne_nil_of_length_pos (by have := pf.hg_min a; have := pf.hg_pos; omega)

/-- Generic decidable check for `hsync` over all `ValidNar` words of lengths 1, 2, 3. -/
def isCutInG (g : Fin 3 → List Bool) (w : List (Fin 3)) (pos : ℕ) : Bool :=
  let rec go (acc : ℕ) : List (Fin 3) → Bool
    | [] => acc == pos
    | a :: rest => (acc == pos) || go (acc + (g a).length) rest
  go 0 w

private theorem isCutInG_go_sound (g : Fin 3 → List Bool) (w : List (Fin 3)) (acc pos : ℕ)
    (h : isCutInG.go g pos acc w = true) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ acc + (applyMorph g w₁).length = pos := by
  induction w generalizing acc with
  | nil =>
    simp only [isCutInG.go, beq_iff_eq] at h
    exact ⟨[], [], rfl, by simpa using h⟩
  | cons a rest ih =>
    simp only [isCutInG.go, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hr
    · exact ⟨[], a :: rest, rfl, by simp⟩
    · rcases ih (acc + (g a).length) hr with ⟨w₁, w₂, rfl, hlen⟩
      exact ⟨a :: w₁, w₂, rfl, by simp [applyMorph_cons]; omega⟩

private theorem isBoundary_of_isCutInG {g : Fin 3 → List Bool} {w rest : List (Fin 3)} {pos : ℕ}
    (h : isCutInG g w pos = true) : IsBoundary g (w ++ rest) pos := by
  rcases isCutInG_go_sound g w 0 pos h with ⟨w₁, w₂, rfl, hlen⟩
  exact ⟨w₁, w₂ ++ rest, by simp [List.append_assoc], by omega⟩

def checkSyncOne (sp : L0Spec) (w : List (Fin 3)) : Bool :=
  let img := applyMorph sp.g w
  let headLen := match w with | a :: _ => (sp.g a).length | [] => 0
  (List.range headLen).all fun p =>
    if p + sp.mSync ≤ img.length then
      let win := (img.drop p).take sp.mSync
      match sp.cutG win with
      | some (cL, cR) =>
        decide (cL ≤ sp.maxCL) && decide (sp.minCR ≤ cR) && decide (cR ≤ sp.mSync) &&
        isCutInG sp.g w (p + cL) && isCutInG sp.g w (p + cR) &&
        sp.gPS.contains (win.take cL) && sp.gPP.contains (win.drop cR)
      | none => false
    else true

def checkSyncG (sp : L0Spec) : Bool :=
  (List.finRange 3).all (fun a => checkSyncOne sp [a]) &&
  (List.finRange 3).all (fun a => (List.finRange 3).all fun b =>
    !narBigram a b || checkSyncOne sp [a, b]) &&
  (List.finRange 3).all (fun a => (List.finRange 3).all fun b => (List.finRange 3).all fun c =>
    !(narBigram a b && narBigram b c) || checkSyncOne sp [a, b, c])

theorem g_sync_window_of_decide {sp : L0Spec}
    (hmin : ∀ a : Fin 3, sp.gMin ≤ (sp.g a).length)
    (hms_pos : 1 ≤ sp.mSync)
    (hms_le : sp.mSync ≤ 2 * sp.gMin + 1)
    (hchk : checkSyncG sp = true) :
    ∀ {w : List (Fin 3)} {p : ℕ}, ValidNar w →
      p + sp.mSync ≤ (applyMorph sp.g w).length →
      ∃ cL cR, sp.cutG (((applyMorph sp.g w).drop p).take sp.mSync) = some (cL, cR) ∧
        cL ≤ sp.maxCL ∧ sp.minCR ≤ cR ∧ cR ≤ sp.mSync ∧
        IsBoundary sp.g w (p + cL) ∧ IsBoundary sp.g w (p + cR) ∧
        ((((applyMorph sp.g w).drop p).take sp.mSync).take cL) ∈ sp.gPS ∧
        ((((applyMorph sp.g w).drop p).take sp.mSync).drop cR) ∈ sp.gPP := by
  simp only [checkSyncG, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hchk1, hchk2⟩, hchk3⟩
  have hstep_from_one : ∀ (pref rest : List (Fin 3)) (p : ℕ),
      checkSyncOne sp pref = true →
      (match pref with | a :: _ => p < (sp.g a).length | [] => False) →
      p + sp.mSync ≤ (applyMorph sp.g pref).length →
      ∃ cL cR, sp.cutG (((applyMorph sp.g (pref ++ rest)).drop p).take sp.mSync) = some (cL, cR) ∧
        cL ≤ sp.maxCL ∧ sp.minCR ≤ cR ∧ cR ≤ sp.mSync ∧
        IsBoundary sp.g (pref ++ rest) (p + cL) ∧ IsBoundary sp.g (pref ++ rest) (p + cR) ∧
        ((((applyMorph sp.g (pref ++ rest)).drop p).take sp.mSync).take cL) ∈ sp.gPS ∧
        ((((applyMorph sp.g (pref ++ rest)).drop p).take sp.mSync).drop cR) ∈ sp.gPP := by
    intro pref rest p h1 hp_head hp_le
    cases pref with
    | nil => cases hp_head
    | cons a pref' =>
      have htake_eq : ((applyMorph sp.g ((a :: pref') ++ rest)).drop p).take sp.mSync =
          ((applyMorph sp.g (a :: pref')).drop p).take sp.mSync := by
        rw [applyMorph_append, List.drop_append]
        have hlen : sp.mSync ≤ ((applyMorph sp.g (a :: pref')).drop p).length := by
          simp only [List.length_drop]; omega
        rw [List.take_append_of_le_length hlen]
      have hall := List.all_eq_true.mp h1 p (List.mem_range.mpr hp_head)
      simp only [hp_le, ↓reduceIte] at hall
      cases hcut : sp.cutG (((applyMorph sp.g (a :: pref')).drop p).take sp.mSync) with
      | none => rw [hcut] at hall; simp at hall
      | some cr =>
        rcases cr with ⟨cL, cR⟩
        rw [hcut] at hall
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
        rcases hall with ⟨⟨⟨⟨⟨⟨hcL, hcR1⟩, hcR2⟩, hbL⟩, hbR⟩, hps⟩, hpp⟩
        rw [htake_eq]
        exact ⟨cL, cR, hcut, hcL, hcR1, hcR2,
          isBoundary_of_isCutInG hbL, isBoundary_of_isCutInG hbR,
          List.contains_iff_mem.mp hps, List.contains_iff_mem.mp hpp⟩
  intro w
  induction w with
  | nil => intro p _ hp; simp only [applyMorph_nil, List.length_nil] at hp; omega
  | cons a rest ih =>
    intro p hval hp
    by_cases hle : (sp.g a).length ≤ p
    · have hp' : (p - (sp.g a).length) + sp.mSync ≤ (applyMorph sp.g rest).length := by
        simp only [applyMorph_cons, List.length_append] at hp; omega
      rcases ih (validNar_tail hval) hp' with ⟨cL, cR, hcut, hcL, hcR1, hcR2, hbL, hbR, hps, hpp⟩
      have hdrop : (applyMorph sp.g (a :: rest)).drop p = (applyMorph sp.g rest).drop (p - (sp.g a).length) := by
        rw [applyMorph_cons, List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
      rw [hdrop]
      refine ⟨cL, cR, hcut, hcL, hcR1, hcR2, ?_, ?_, hps, hpp⟩
      · rcases hbL with ⟨w₁, w₂, rfl, hlen⟩
        exact ⟨a :: w₁, w₂, rfl, by simp [applyMorph_cons]; omega⟩
      · rcases hbR with ⟨w₁, w₂, rfl, hlen⟩
        exact ⟨a :: w₁, w₂, rfl, by simp [applyMorph_cons]; omega⟩
    · have hp_lt : p < (sp.g a).length := by omega
      cases rest with
      | nil =>
        have h1 := List.all_eq_true.mp hchk1 a (List.mem_finRange a)
        simpa using hstep_from_one [a] [] p h1 hp_lt hp
      | cons b rest' =>
        cases rest' with
        | nil =>
          have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk2 a (List.mem_finRange a)) b (List.mem_finRange b)
          simp only [hval.1, Bool.not_true, Bool.false_or] at h2
          simpa using hstep_from_one [a, b] [] p h2 hp_lt hp
        | cons c rest'' =>
          have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk3 a (List.mem_finRange a)) b (List.mem_finRange b)) c (List.mem_finRange c)
          simp only [hval.1, hval.2.1, Bool.and_self, Bool.not_true, Bool.false_or] at h3
          have hlen3 : p + sp.mSync ≤ (applyMorph sp.g [a, b, c]).length := by
            have hb := hmin b; have hc := hmin c
            simp only [applyMorph_cons, applyMorph_nil, List.append_nil, List.length_append]
            omega
          exact hstep_from_one [a, b, c] rest'' p h3 hp_lt hlen3

/-- Enumerate all words of exact length `n` accepted by `nar6Trie`. -/
def allNarWordsEq : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 =>
    (allNarWordsEq n).flatMap fun w =>
      (List.finRange 3).filterMap fun c =>
        let wc := c :: w
        if nar6Trie.mem wc then some wc else none

/-- Enumerate all words of length `≤ n` accepted by `nar6Trie` (no duplicates!). -/
def allNarWordsLe : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => allNarWordsLe n ++ allNarWordsEq (n + 1)

private theorem mem_allNarWordsEq {u : List (Fin 3)} {n : ℕ} (hlen : u.length = n)
    (hfac : IsFactorInf u nar) (hn6 : n ≤ 6) : u ∈ allNarWordsEq n := by
  induction n generalizing u with
  | zero =>
    have hu : u = [] := List.eq_nil_of_length_eq_zero hlen
    subst hu; simp [allNarWordsEq]
  | succ n ih =>
    cases u with
    | nil => simp at hlen
    | cons c rest =>
      simp only [allNarWordsEq, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
      have hrest_fac : IsFactorInf rest nar :=
        isFactorInf_of_isFactor ⟨[c], [], by simp⟩ hfac
      refine ⟨rest, ih (by simp at hlen; omega) hrest_fac (by omega), c, ?_⟩
      have hmem : nar6Trie.mem (c :: rest) = true := isFactorInf_nar_le6 (by omega) hfac
      simp [hmem]

private theorem mem_allNarWordsLe {u : List (Fin 3)} {n : ℕ} (hlen : u.length ≤ n)
    (hfac : IsFactorInf u nar) (hn6 : n ≤ 6) : u ∈ allNarWordsLe n := by
  induction n generalizing u with
  | zero =>
    have hu : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hu; simp [allNarWordsLe]
  | succ n ih =>
    by_cases hlt : u.length ≤ n
    · exact List.mem_append_left _ (ih hlt hfac (by omega))
    · exact List.mem_append_right _ (mem_allNarWordsEq (by omega) hfac hn6)

def checkAllFactorsInShortTrie (sp : L0Spec) (w : List (Fin 3)) : Bool :=
  let img := applyMorph sp.g w
  (List.range (img.length + 1)).all fun i =>
    (List.range sp.L).all fun len =>
      if i + len ≤ img.length then
        sp.shortTrie.mem ((img.drop i).take len)
      else true

def checkShortTrieG (sp : L0Spec) (maxNarLen : ℕ) : Bool :=
  (allNarWordsLe maxNarLen).all (checkAllFactorsInShortTrie sp)

theorem hshort_trie_of_decide {sp : L0Spec} {maxNarLen : ℕ}
    (hg_min : ∀ a : Fin 3, sp.gMin ≤ (sp.g a).length)
    (hg_pos : 1 ≤ sp.gMin)
    (hmax6 : maxNarLen ≤ 6)
    (hbound : 2 ≤ maxNarLen ∧ sp.L - 1 < sp.gMin * (maxNarLen - 1) + 2)
    (hchk : checkShortTrieG sp maxNarLen = true) :
    ∀ {u : List Bool}, u.length < sp.L →
      IsFactorInf u (applyMorphInf sp.g (fun a => List.ne_nil_of_length_pos (by have := hg_min a; omega)) nar) →
      sp.shortTrie.mem u = true := by
  intro u hu_lt hfac
  rcases exists_interior_iter_nar_of_isFactorInf_morph _ hfac with ⟨n, a₀, b₀, w, hfw, hfu⟩
  rcases exists_short_preimage_of_isFactor hg_min hfu with ⟨w', hfw', hfu', hlen'⟩
  have hw'_len : w'.length ≤ maxNarLen := by
    rcases hlen' with h2 | hmul
    · omega
    · by_contra hgt
      have hge : maxNarLen + 1 ≤ w'.length := by omega
      have h1 : sp.gMin * (maxNarLen - 1) ≤ sp.gMin * (w'.length - 2) :=
        Nat.mul_le_mul_left sp.gMin (by omega)
      omega
  have hw'_nar : IsFactorInf w' nar := by
    have h1 : IsFactor w' (a₀ :: w ++ [b₀]) := by
      rcases hfw' with ⟨p, s, rfl⟩
      exact ⟨a₀ :: p, s ++ [b₀], by simp [List.append_assoc]⟩
    exact isFactorInf_nar_of_iter (isFactor_trans h1 hfw)
  have hw'_mem : w' ∈ allNarWordsLe maxNarLen := mem_allNarWordsLe hw'_len hw'_nar hmax6
  have hw'_ok := List.all_eq_true.mp hchk w' hw'_mem
  rcases hfu' with ⟨p, s, hp⟩
  have hpi : p.length < (applyMorph sp.g w').length + 1 := by
    have := congrArg List.length hp; simp only [List.length_append] at this; omega
  have hres := List.all_eq_true.mp (List.all_eq_true.mp hw'_ok p.length (List.mem_range.mpr hpi)) u.length (List.mem_range.mpr hu_lt)
  have hle_tot : p.length + u.length ≤ (applyMorph sp.g w').length := by
    have := congrArg List.length hp; simp only [List.length_append] at this; omega
  simp only [hle_tot, ↓reduceIte] at hres
  have hslice : ((applyMorph sp.g w').drop p.length).take u.length = u := by
    rw [hp, List.append_assoc, List.drop_left, List.take_left]
  rwa [hslice] at hres

/-! ### 5. Generic `g_long_decomp` & Exact `inGF` -/

theorem g_long_decomp {sp : L0Spec} (pf : L0SpecProof sp) {u : List Bool}
    (hlen : sp.L ≤ u.length)
    (hfac : IsFactorInf u (applyMorphInf sp.g pf.hg_ne nar)) :
    ∃ (si : Fin sp.gPS.length) (pi : Fin sp.gPP.length) (x' : List (Fin 3)),
      x' ≠ [] ∧
      u = sp.gPS[si.val] ++ applyMorph sp.g x' ++ sp.gPP[pi.val] ∧
      ∀ (w : List (Fin 3)) (pref suf : List Bool),
        ValidNar w → applyMorph sp.g w = pref ++ u ++ suf →
        IsBoundary sp.g w (pref.length + (sp.gPS[si.val]).length) ∧
        IsBoundary sp.g w (pref.length + (sp.gPS[si.val]).length + (applyMorph sp.g x').length) := by
  have hm_le_L : sp.mSync ≤ sp.L := pf.hm_le_L
  rcases exists_interior_iter_nar_of_isFactorInf_morph pf.hg_ne hfac with ⟨n₀, a₀, b₀, w₀, hfw₀, ⟨p₀, s₀, heq₀⟩⟩
  have hval₀ : ValidNar w₀ := by
    have h1 : IsFactor w₀ (a₀ :: w₀ ++ [b₀]) := ⟨[a₀], [b₀], by simp⟩
    exact validNar_of_isFactor (validNar_iterMorph_fNar (n₀ + 4)) (isFactor_trans h1 hfw₀)
  have hpL₀ : p₀.length + sp.mSync ≤ (applyMorph sp.g w₀).length := by
    have := congrArg List.length heq₀; simp only [List.length_append] at this; omega
  have hpR₀ : (p₀.length + u.length - sp.mSync) + sp.mSync ≤ (applyMorph sp.g w₀).length := by
    have := congrArg List.length heq₀; simp only [List.length_append] at this; omega
  rcases pf.hsync hval₀ hpL₀ with ⟨cL, _, hcutL, hcL_le, _, _, hbL₀, _, hps_mem, _⟩
  rcases pf.hsync hval₀ hpR₀ with ⟨_, cR, hcutR, _, hcR_ge, hcR_le, _, hbR₀, _, hpp_mem⟩
  have hwinL_eq : ((applyMorph sp.g w₀).drop p₀.length).take sp.mSync = u.take sp.mSync := by
    rw [heq₀, List.append_assoc, List.drop_left, List.take_append_of_le_length (by omega)]
  have hwinR_eq : ((applyMorph sp.g w₀).drop (p₀.length + u.length - sp.mSync)).take sp.mSync =
      u.drop (u.length - sp.mSync) := by
    have h1 : p₀.length + u.length - sp.mSync = p₀.length + (u.length - sp.mSync) := by omega
    rw [h1, heq₀, List.append_assoc, ← List.drop_drop, List.drop_left]
    rw [List.drop_append_of_le_length (by omega)]
    have hdl : (u.drop (u.length - sp.mSync)).length = sp.mSync := by simp; omega
    rw [List.take_append_of_le_length (by omega)]
    exact List.take_of_length_le (by omega)
  rw [hwinL_eq] at hcutL hps_mem
  rw [hwinR_eq] at hcutR hpp_mem
  have hcut_lt : cL < u.length - sp.mSync + cR := by
    have := pf.hL_gt; omega
  have hle_pos : p₀.length + cL ≤ p₀.length + u.length - sp.mSync + cR := by omega
  rcases boundary_slice pf.hg_ne hle_pos hbL₀ hbR₀ with ⟨_, x', _, hw₀_eq, _, _, hmid_eq⟩
  have hmid_slice : ((applyMorph sp.g w₀).drop (p₀.length + cL)).take
      ((p₀.length + u.length - sp.mSync + cR) - (p₀.length + cL)) =
      (u.drop cL).take (u.length - sp.mSync + cR - cL) := by
    have hdiff : (p₀.length + u.length - sp.mSync + cR) - (p₀.length + cL) =
        u.length - sp.mSync + cR - cL := by omega
    rw [hdiff, heq₀, List.append_assoc, ← List.drop_drop, List.drop_left]
    rw [List.drop_append_of_le_length (by have := pf.hmaxCL; omega)]
    have hdl : u.length - sp.mSync + cR - cL ≤ (u.drop cL).length := by simp; omega
    rw [List.take_append_of_le_length hdl]
  rw [hmid_slice] at hmid_eq
  have hx'_ne : x' ≠ [] := by
    intro hnil; subst hnil
    have h1 := congrArg List.length hmid_eq
    simp only [applyMorph_nil, List.length_nil, List.length_take, List.length_drop] at h1
    omega
  have hu_decomp : u = (u.take sp.mSync).take cL ++ applyMorph sp.g x' ++ (u.drop (u.length - sp.mSync)).drop cR := by
    rw [hmid_eq]
    have h1 : (u.take sp.mSync).take cL = u.take cL := by
      rw [List.take_take, Nat.min_eq_left (by have := pf.hmaxCL; omega)]
    have h2 : (u.drop (u.length - sp.mSync)).drop cR = u.drop (u.length - sp.mSync + cR) := by
      rw [List.drop_drop]
    rw [h1, h2]
    have h3 : u.take cL ++ (u.drop cL).take (u.length - sp.mSync + cR - cL) =
        u.take (u.length - sp.mSync + cR) := by
      have hsp := List.take_append_drop cL (u.take (u.length - sp.mSync + cR))
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hcut_lt), List.drop_take] at hsp
      exact hsp
    rw [h3, List.take_append_drop]
  rcases List.mem_iff_getElem.mp hps_mem with ⟨si, hsi_lt, hsi_eq⟩
  rcases List.mem_iff_getElem.mp hpp_mem with ⟨pi, hpi_lt, hpi_eq⟩
  refine ⟨⟨si, hsi_lt⟩, ⟨pi, hpi_lt⟩, x', hx'_ne, ?_, ?_⟩
  · rw [hsi_eq, hpi_eq]; exact hu_decomp
  · intro w pref suf hval heq
    have hpL : pref.length + sp.mSync ≤ (applyMorph sp.g w).length := by
      have := congrArg List.length heq; simp only [List.length_append] at this; omega
    have hpR : (pref.length + u.length - sp.mSync) + sp.mSync ≤ (applyMorph sp.g w).length := by
      have := congrArg List.length heq; simp only [List.length_append] at this; omega
    rcases pf.hsync hval hpL with ⟨cL', _, hcutL', _, _, _, hbL, _, _, _⟩
    rcases pf.hsync hval hpR with ⟨_, cR', hcutR', _, _, _, _, hbR, _, _⟩
    have hwL : ((applyMorph sp.g w).drop pref.length).take sp.mSync = u.take sp.mSync := by
      rw [heq, List.append_assoc, List.drop_left, List.take_append_of_le_length (by omega)]
    have hwR : ((applyMorph sp.g w).drop (pref.length + u.length - sp.mSync)).take sp.mSync =
        u.drop (u.length - sp.mSync) := by
      have h1 : pref.length + u.length - sp.mSync = pref.length + (u.length - sp.mSync) := by omega
      rw [h1, heq, List.append_assoc, ← List.drop_drop, List.drop_left]
      rw [List.drop_append_of_le_length (by omega)]
      have hdl : (u.drop (u.length - sp.mSync)).length = sp.mSync := by simp; omega
      rw [List.take_append_of_le_length (by omega)]
      exact List.take_of_length_le (by omega)
    rw [hwL, hcutL, Option.some.injEq, Prod.mk.injEq] at hcutL'
    rw [hwR, hcutR, Option.some.injEq, Prod.mk.injEq] at hcutR'
    have hcL_eq : cL' = cL := hcutL'.1.symm
    have hcR_eq : cR' = cR := hcutR'.2.symm
    rw [hcL_eq] at hbL
    rw [hcR_eq] at hbR
    have hps_len : (sp.gPS[si]'hsi_lt).length = cL := by
      rw [hsi_eq]; simp only [List.length_take]; have := pf.hmaxCL; omega
    have hpp_len : (sp.gPP[pi]'hpi_lt).length = sp.mSync - cR := by
      rw [hpi_eq]; simp only [List.length_drop]; omega
    have hgx_len : (applyMorph sp.g x').length = u.length - sp.mSync + cR - cL := by
      have h1 := congrArg List.length hu_decomp
      rw [← hsi_eq, ← hpi_eq] at h1
      simp only [List.length_append] at h1; omega
    rw [hps_len, hgx_len]
    refine ⟨hbL, ?_⟩
    have hpos : pref.length + cL + (u.length - sp.mSync + cR - cL) = pref.length + u.length - sp.mSync + cR := by omega
    rwa [hpos]

/-- Exact arbitrary-length binary factor checker for `applyMorphInf sp.g _ nar`. -/
def inGF (sp : L0Spec) (u : List Bool) : Bool :=
  if u.length < sp.L then sp.shortTrie.mem u
  else
    match sp.cutG (u.take sp.mSync), sp.cutG (u.drop (u.length - sp.mSync)) with
    | some (cL, _), some (_, cR) =>
      let midEnd := u.length - sp.mSync + cR
      if cL ≤ midEnd then
        match sp.parseG ((u.drop cL).take (midEnd - cL)) with
        | some d =>
          (lcovG_cands sp.g (u.take cL)).any fun l =>
            (rcovG_cands sp.g (u.drop midEnd)).any fun r =>
              inNarF (l ++ d ++ r)
        | none => false
      else false
    | _, _ => false

theorem isFactorInf_g_imp_inGF {sp : L0Spec} (pf : L0SpecProof sp) {u : List Bool}
    (hfac : IsFactorInf u (applyMorphInf sp.g pf.hg_ne nar)) : inGF sp u = true := by
  unfold inGF
  by_cases hlt : u.length < sp.L
  · simp only [hlt, ↓reduceIte]
    exact pf.hshort_trie hlt hfac
  · simp only [hlt, ↓reduceIte]
    have hge : sp.L ≤ u.length := by omega
    have hm_le_L : sp.mSync ≤ sp.L := pf.hm_le_L
    rcases exists_interior_iter_nar_of_isFactorInf_morph pf.hg_ne hfac with ⟨n, a₀, b₀, w, hfw, ⟨pref, suf, heq⟩⟩
    have hval : ValidNar w := by
      have h1 : IsFactor w (a₀ :: w ++ [b₀]) := ⟨[a₀], [b₀], by simp⟩
      exact validNar_of_isFactor (validNar_iterMorph_fNar (n + 4)) (isFactor_trans h1 hfw)
    have hpL : pref.length + sp.mSync ≤ (applyMorph sp.g w).length := by
      have := congrArg List.length heq; simp only [List.length_append] at this; omega
    have hpR : (pref.length + u.length - sp.mSync) + sp.mSync ≤ (applyMorph sp.g w).length := by
      have := congrArg List.length heq; simp only [List.length_append] at this; omega
    rcases pf.hsync hval hpL with ⟨cL, r1, hcutL, hcL_le, _, _, hbL, _, _, _⟩
    rcases pf.hsync hval hpR with ⟨l2, cR, hcutR, _, hcR_ge, hcR_le, _, hbR, _, _⟩
    have hwL : ((applyMorph sp.g w).drop pref.length).take sp.mSync = u.take sp.mSync := by
      rw [heq, List.append_assoc, List.drop_left, List.take_append_of_le_length (by omega)]
    have hwR : ((applyMorph sp.g w).drop (pref.length + u.length - sp.mSync)).take sp.mSync =
        u.drop (u.length - sp.mSync) := by
      have h1 : pref.length + u.length - sp.mSync = pref.length + (u.length - sp.mSync) := by omega
      rw [h1, heq, List.append_assoc, ← List.drop_drop, List.drop_left]
      rw [List.drop_append_of_le_length (by omega)]
      have hdl : (u.drop (u.length - sp.mSync)).length = sp.mSync := by simp; omega
      rw [List.take_append_of_le_length (by omega)]
      exact List.take_of_length_le (by omega)
    rw [hwL] at hcutL; rw [hwR] at hcutR
    rw [hcutL, hcutR]
    have hcut_le : cL ≤ u.length - sp.mSync + cR := by have := pf.hL_gt; omega
    simp only [hcut_le, ↓reduceIte]
    have hle_pos : pref.length + cL ≤ pref.length + u.length - sp.mSync + cR := by omega
    rcases boundary_slice pf.hg_ne hle_pos hbL hbR with ⟨w₁, d, w₂, hw_eq, hl1, hl2, hmid_eq⟩
    have hmid_slice : ((applyMorph sp.g w).drop (pref.length + cL)).take
        ((pref.length + u.length - sp.mSync + cR) - (pref.length + cL)) =
        (u.drop cL).take (u.length - sp.mSync + cR - cL) := by
      have hdiff : (pref.length + u.length - sp.mSync + cR) - (pref.length + cL) =
          u.length - sp.mSync + cR - cL := by omega
      rw [hdiff, heq, List.append_assoc, ← List.drop_drop, List.drop_left]
      rw [List.drop_append_of_le_length (by have := pf.hmaxCL; omega)]
      have hdl : u.length - sp.mSync + cR - cL ≤ (u.drop cL).length := by simp; omega
      rw [List.take_append_of_le_length hdl]
    rw [hmid_slice] at hmid_eq
    have hparse : sp.parseG ((u.drop cL).take (u.length - sp.mSync + cR - cL)) = some d := by
      rw [← hmid_eq]; exact pf.hparse_apply d
    rw [hparse]
    -- Left cover of `u.take cL` in `applyMorph sp.g w₁` and right cover of `u.drop (u.length - sp.mSync + cR)` in `applyMorph sp.g w₂`
    have hl_suf : u.take cL <:+ applyMorph sp.g w₁ := by
      have h1 : applyMorph sp.g w₁ = pref ++ u.take cL := by
        have ht := congrArg (List.take (pref.length + cL)) heq
        conv_lhs at ht => rw [hw_eq, applyMorph_append, applyMorph_append, List.append_assoc, ← hl1, List.take_left]
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)] at ht
        simp only [Nat.add_sub_cancel_left] at ht
        rw [List.take_append_of_le_length (by have := pf.hmaxCL; omega)] at ht
        exact ht
      exact ⟨pref, h1.symm⟩
    have hr_pref : u.drop (u.length - sp.mSync + cR) <+: applyMorph sp.g w₂ := by
      have h1 : applyMorph sp.g w₂ = u.drop (u.length - sp.mSync + cR) ++ suf := by
        have hd := congrArg (List.drop (pref.length + u.length - sp.mSync + cR)) heq
        conv_lhs at hd => rw [hw_eq, applyMorph_append, applyMorph_append, ← applyMorph_append, ← hl2, List.drop_left]
        have hpos : pref.length + u.length - sp.mSync + cR = pref.length + (u.length - sp.mSync + cR) := by omega
        rw [hpos, List.append_assoc, ← List.drop_drop, List.drop_left] at hd
        rw [List.drop_append_of_le_length (by omega)] at hd
        exact hd
      exact ⟨suf, h1.symm⟩
    rcases lcovG_cands_complete pf.hg_ne hl_suf with ⟨l, hl_mem, hl_w1⟩
    rcases rcovG_cands_complete pf.hg_ne hr_pref with ⟨r, hr_mem, hr_w2⟩
    simp only [List.any_eq_true]
    refine ⟨l, hl_mem, r, hr_mem, ?_⟩
    apply isFactorInf_nar_imp_inNarF
    rcases hl_w1 with ⟨p1, hp1⟩
    rcases hr_w2 with ⟨s2, hs2⟩
    have hfac_ldr : IsFactor (l ++ d ++ r) (a₀ :: w ++ [b₀]) := by
      refine ⟨a₀ :: p1, s2 ++ [b₀], ?_⟩
      rw [hw_eq, ← hp1, ← hs2]; simp [List.append_assoc]
    exact isFactorInf_nar_of_iter (isFactor_trans hfac_ldr hfw)

/-! ### 6. Level-0 Fragment Substitution, Desubstitution & Witnessed Tree Checker -/

def SatL0Frag (g : Fin 3 → List Bool) (hg : ∀ a, g a ≠ [])
    (h : Fin 4 → List Bool) (f : SFrag) : Prop :=
  IsFactorInf (f.l ++ evalSBody h f.vars f.gaps ++ f.r) (applyMorphInf g hg nar)

def substL0Body (sp : L0Spec) (var : Fin 4) (val : List Bool) :
    List (Fin 4) → List (List Bool) → Option (List Bool × List (Fin 4) × List (List Bool) × List Bool)
  | [], _ => some ([], [], [], [])
  | [v], _ =>
    if v == var then some ([], [], [], val)
    else some ([], [v], [], [])
  | v :: _v2 :: _vs, [] =>
    if v == var then some ([], [], [], val)
    else some ([], [v], [], [])
  | v :: v2 :: vs, g :: gs =>
    match substL0Body sp var val (v2 :: vs) gs with
    | none => none
    | some (lead, vs', gs', trail) =>
      if v == var then
        match vs' with
        | [] => some ([], [], [], val ++ g ++ trail)
        | _ :: _ => some (val ++ g ++ lead, vs', gs', trail)
      else
        match vs' with
        | [] => some ([], [v], [], g ++ trail)
        | _ :: _ =>
          let gap := g ++ lead
          if inGF sp gap then some ([], v :: vs', gap :: gs', trail)
          else none

def substL0Frag (sp : L0Spec) (f : SFrag) (var : Fin 4) (val : List Bool) : Option (Option SFrag) :=
  match substL0Body sp var val f.vars f.gaps with
  | none => none
  | some (lead, vs', gs', trail) =>
    match vs' with
    | [] => if inGF sp (f.l ++ trail ++ f.r) then some none else none
    | _ :: _ =>
      let nl := f.l ++ lead
      let nr := trail ++ f.r
      if inGF sp nl && inGF sp nr then some (some ⟨vs', gs', nl, nr⟩)
      else none

def substL0State (sp : L0Spec) (st : List SFrag) (var : Fin 4) (val : List Bool) : Option (List SFrag) :=
  match st with
  | [] => some []
  | f :: rest =>
    match substL0Frag sp f var val with
    | none => none
    | some none => substL0State sp rest var val
    | some (some f') => (substL0State sp rest var val).map (f' :: ·)

private theorem substL0Body_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {h : Fin 4 → List Bool} {var : Fin 4} {val : List Bool}
    (hvar : h var = val) :
    ∀ (vs : List (Fin 4)) (gs : List (List Bool)) (pref suf : List Bool),
      IsFactorInf (pref ++ evalSBody h vs gs ++ suf) (applyMorphInf sp.g pf.hg_ne nar) →
      ∃ lead vs' gs' trail,
        substL0Body sp var val vs gs = some (lead, vs', gs', trail) ∧
        (vs' = [] → evalSBody h vs gs = trail) ∧
        (vs' ≠ [] → evalSBody h vs gs = lead ++ evalSBody h vs' gs' ++ trail) := by
  intro vs
  induction vs with
  | nil =>
    intro gs _ _ _
    exact ⟨[], [], [], [], rfl, fun _ => rfl, fun h => (h rfl).elim⟩
  | cons v rest ih =>
    intro gs pref suf hfac
    cases rest with
    | nil =>
      by_cases hv : v = var
      · subst hv
        refine ⟨[], [], [], val, ?_, ?_, fun h => (h rfl).elim⟩
        · simp [substL0Body]
        · intro _; simp [evalSBody, hvar]
      · have hbq : (v == var) = false := beq_false_of_ne hv
        refine ⟨[], [v], [], [], ?_, (fun h => by cases h), ?_⟩
        · simp [substL0Body, hbq]
        · intro _; simp [evalSBody]
    | cons v2 vs =>
      cases gs with
      | nil =>
        by_cases hv : v = var
        · subst hv
          refine ⟨[], [], [], val, ?_, ?_, fun h => (h rfl).elim⟩
          · simp [substL0Body]
          · intro _; simp [evalSBody, hvar]
        · have hbq : (v == var) = false := beq_false_of_ne hv
          refine ⟨[], [v], [], [], ?_, (fun h => by cases h), ?_⟩
          · simp [substL0Body, hbq]
          · intro _; simp [evalSBody]
      | cons g gs' =>
        have hfac' : IsFactorInf ((pref ++ h v ++ g) ++ evalSBody h (v2 :: vs) gs' ++ suf)
            (applyMorphInf sp.g pf.hg_ne nar) := by
          simpa [evalSBody, List.append_assoc] using hfac
        rcases ih gs' (pref ++ h v ++ g) suf hfac' with ⟨lead, vs', gs'', trail, hsub, hnil, hne⟩
        by_cases hv : v = var
        · subst hv
          cases vs' with
          | nil =>
            refine ⟨[], [], [], val ++ g ++ trail, ?_, ?_, fun h => (h rfl).elim⟩
            · simp [substL0Body, hsub]
            · intro _; simp [evalSBody, hvar, hnil rfl, List.append_assoc]
          | cons u us =>
            refine ⟨val ++ g ++ lead, u :: us, gs'', trail, ?_, (fun h => by cases h), ?_⟩
            · simp [substL0Body, hsub]
            · intro _; simp [evalSBody, hvar, hne (List.cons_ne_nil u us), List.append_assoc]
        · have hbq : (v == var) = false := beq_false_of_ne hv
          cases vs' with
          | nil =>
            refine ⟨[], [v], [], g ++ trail, ?_, (fun h => by cases h), ?_⟩
            · simp [substL0Body, hsub, hbq]
            · intro _; simp [evalSBody, hnil rfl, List.append_assoc]
          | cons u us =>
            have hgap_fac : IsFactorInf (g ++ lead) (applyMorphInf sp.g pf.hg_ne nar) := by
              have hbody := hne (List.cons_ne_nil u us)
              have hev : pref ++ evalSBody h (v :: v2 :: vs) (g :: gs') ++ suf =
                  (pref ++ h v) ++ (g ++ lead) ++ (evalSBody h (u :: us) gs'' ++ trail ++ suf) := by
                simp only [evalSBody, hbody, List.append_assoc]
              exact isFactorInf_of_isFactor ⟨pref ++ h v, evalSBody h (u :: us) gs'' ++ trail ++ suf, hev⟩ hfac
            have hgap_in : inGF sp (g ++ lead) = true := isFactorInf_g_imp_inGF pf hgap_fac
            refine ⟨[], v :: u :: us, (g ++ lead) :: gs'', trail, ?_, (fun h => by cases h), ?_⟩
            · simp [substL0Body, hsub, hbq, hgap_in]
            · intro _; simp [evalSBody, hne (List.cons_ne_nil u us), List.append_assoc]

theorem substL0Frag_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {h : Fin 4 → List Bool} {var : Fin 4} {val : List Bool} {f : SFrag}
    (hvar : h var = val) (hsat : SatL0Frag sp.g pf.hg_ne h f) :
    match substL0Frag sp f var val with
    | none => False
    | some none => True
    | some (some f') => SatL0Frag sp.g pf.hg_ne h f' := by
  unfold substL0Frag
  rcases substL0Body_sound pf hvar f.vars f.gaps f.l f.r hsat with ⟨lead, vs', gs', trail, hsub, hnil, hne⟩
  rw [hsub]
  cases vs' with
  | nil =>
    have hwhole : f.l ++ trail ++ f.r = f.l ++ evalSBody h f.vars f.gaps ++ f.r := by
      rw [hnil rfl]
    have hin : inGF sp (f.l ++ trail ++ f.r) = true := by
      rw [hwhole]; exact isFactorInf_g_imp_inGF pf hsat
    simp only [hin, ↓reduceIte]
  | cons u us =>
    have hbody := hne (List.cons_ne_nil u us)
    have hsat' : IsFactorInf ((f.l ++ lead) ++ evalSBody h (u :: us) gs' ++ (trail ++ f.r))
        (applyMorphInf sp.g pf.hg_ne nar) := by
      simpa [SatL0Frag, hbody, List.append_assoc] using hsat
    have hl_in : inGF sp (f.l ++ lead) = true :=
      isFactorInf_g_imp_inGF pf (isFactorInf_of_isFactor ⟨[], evalSBody h (u :: us) gs' ++ (trail ++ f.r), by simp [List.append_assoc]⟩ hsat')
    have hr_in : inGF sp (trail ++ f.r) = true :=
      isFactorInf_g_imp_inGF pf (isFactorInf_of_isFactor ⟨(f.l ++ lead) ++ evalSBody h (u :: us) gs', [], by simp [List.append_assoc]⟩ hsat')
    simp only [hl_in, hr_in, Bool.and_self, ↓reduceIte]
    exact hsat'

private theorem substL0Body_wf (sp : L0Spec) (var : Fin 4) (val : List Bool) :
    ∀ (vs : List (Fin 4)) (gs : List (List Bool)) (lead : List Bool)
      (vs' : List (Fin 4)) (gs' : List (List Bool)) (trail : List Bool),
      gs.length + 1 = vs.length →
      substL0Body sp var val vs gs = some (lead, vs', gs', trail) →
      vs' ≠ [] → gs'.length + 1 = vs'.length := by
  intro vs
  induction vs with
  | nil => intro _ _ _ _ _ hlen; simp at hlen
  | cons v rest ih =>
    intro gs lead vs' gs' trail hlen hsub hne
    cases rest with
    | nil =>
      by_cases hv : v = var
      · subst hv; simp [substL0Body] at hsub
        rcases hsub with ⟨_, rfl, _, _⟩; exact (hne rfl).elim
      · have hbq : (v == var) = false := beq_false_of_ne hv
        simp [substL0Body, hbq] at hsub
        rcases hsub with ⟨_, rfl, rfl, _⟩; rfl
    | cons v2 vs =>
      cases gs with
      | nil => simp at hlen
      | cons g gs0 =>
        unfold substL0Body at hsub
        cases hs : substL0Body sp var val (v2 :: vs) gs0 with
        | none => simp [hs] at hsub
        | some res =>
          rcases res with ⟨ld, vs0, gs0', tr⟩
          simp only [hs] at hsub
          by_cases hv : v = var
          · subst hv; simp only [beq_self_eq_true, ↓reduceIte] at hsub
            cases vs0 with
            | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hsub
              rcases hsub with ⟨_, rfl, _, _⟩; exact (hne rfl).elim
            | cons u us =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hsub
              rcases hsub with ⟨_, rfl, rfl, _⟩
              exact ih gs0 ld (u :: us) gs0' tr (by simp at hlen ⊢; omega) hs (List.cons_ne_nil u us)
          · have hbq : (v == var) = false := beq_false_of_ne hv
            simp only [hbq, Bool.false_eq_true, ↓reduceIte] at hsub
            cases vs0 with
            | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hsub
              rcases hsub with ⟨_, rfl, rfl, _⟩; rfl
            | cons u us =>
              by_cases hin : inGF sp (g ++ ld) = true
              · simp only [hin, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsub
                rcases hsub with ⟨_, rfl, rfl, _⟩
                have := ih gs0 ld (u :: us) gs0' tr (by simp at hlen ⊢; omega) hs (List.cons_ne_nil u us)
                simp only [List.length_cons] at this ⊢; omega
              · simp [hin] at hsub

theorem substL0State_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {h : Fin 4 → List Bool} {st : List SFrag} {var : Fin 4} {val : List Bool}
    (hvar : h var = val)
    (hwf : ∀ f ∈ st, f.gaps.length + 1 = f.vars.length)
    (hfrags : ∀ f ∈ st, SatL0Frag sp.g pf.hg_ne h f) :
    ∃ st', substL0State sp st var val = some st' ∧
      (∀ f' ∈ st', f'.gaps.length + 1 = f'.vars.length) ∧
      (∀ f' ∈ st', SatL0Frag sp.g pf.hg_ne h f') := by
  induction st with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons f rest ih =>
    have hf_sat := substL0Frag_sound pf hvar (hfrags f List.mem_cons_self)
    rcases ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hfrags x (List.mem_cons_of_mem _ hx))
      with ⟨rest', hrest, hwf_r, hsat_r⟩
    unfold substL0State
    cases hsf : substL0Frag sp f var val with
    | none => rw [hsf] at hf_sat; exact hf_sat.elim
    | some of' =>
      cases of' with
      | none =>
        exact ⟨rest', hrest, hwf_r, hsat_r⟩
      | some f' =>
        rw [hsf] at hf_sat
        simp only [hrest, Option.map_some]
        refine ⟨f' :: rest', rfl, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · unfold substL0Frag at hsf
            cases hsb : substL0Body sp var val f.vars f.gaps with
            | none => simp [hsb] at hsf
            | some res =>
              rcases res with ⟨ld, vs', gs', tr⟩
              simp only [hsb] at hsf
              cases vs' with
              | nil =>
                by_cases h1 : inGF sp (f.l ++ tr ++ f.r) = true <;> simp at hsf
              | cons u us =>
                by_cases h1 : (inGF sp (f.l ++ ld) && inGF sp (tr ++ f.r)) = true
                · simp only [h1, ↓reduceIte, Option.some.injEq] at hsf; subst hsf
                  exact substL0Body_wf sp var val f.vars f.gaps ld (u :: us) gs' tr (hwf f List.mem_cons_self) hsb (List.cons_ne_nil u us)
                · simp [h1] at hsf
          · exact hwf_r x hx'
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hf_sat
          · exact hsat_r x hx'

def decodeG (sp : L0Spec) (t : List Bool) : Option (List (Fin 3)) :=
  match sp.parseG t with
  | some d => if inNarF d then some d else none
  | none => none

def desubL0Frag (sp : L0Spec) (a : HalfAsg) (f : SFrag) : Option NFrag :=
  let rec goGaps : List (Fin 4) → List (List Bool) → Option (List (List (Fin 3)))
    | [_], [] => some []
    | u :: w :: ws, g :: gs =>
      match a.getP u, a.getS w with
      | some piu, some siw =>
        match sp.gPP[piu]?, sp.gPS[siw]? with
        | some pp, some ps =>
          match decodeG sp (pp ++ g ++ ps) with
          | some d => (goGaps (w :: ws) gs).map (d :: ·)
          | none => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  match f.vars.head?, f.vars.getLast? with
  | some v0, some vk =>
    match a.getS v0, a.getP vk with
    | some si0, some pik =>
      match sp.gPS[si0]?, sp.gPP[pik]? with
      | some ps0, some ppk =>
        match goGaps f.vars f.gaps, weakLcovG sp.g (f.l ++ ps0), weakRcovG sp.g (ppk ++ f.r) with
        | some ngaps, some (nl, nlm), some (nr, nrm) =>
          some ⟨f.vars, ngaps, nl, nr, nlm, nrm⟩
        | _, _, _ => none
      | _, _ => none
    | _, _ => none
  | _, _ => none

def desubL0State (sp : L0Spec) (a : HalfAsg) (st : List SFrag) : Option NState :=
  let rec go : List SFrag → Option NState
    | [] => some []
    | f :: rest =>
      match desubL0Frag sp a f, go rest with
      | some f', some rest' => some (f' :: rest')
      | _, _ => none
  go st

def HalfAsg.matchesL0 {sp : L0Spec} (a : HalfAsg)
    (sVal : Fin 4 → Fin sp.gPS.length) (pVal : Fin 4 → Fin sp.gPP.length) : Prop :=
  (∀ v si, a.getS v = some si → si = (sVal v).val) ∧
  (∀ v pi, a.getP v = some pi → pi = (pVal v).val)

private theorem desubL0Frag_body_aux {sp : L0Spec} (pf : L0SpecProof sp)
    {h : Fin 4 → List Bool} {h' : Fin 4 → List (Fin 3)}
    {sVal : Fin 4 → Fin sp.gPS.length} {pVal : Fin 4 → Fin sp.gPP.length}
    {a : HalfAsg} (hm : a.matchesL0 sVal pVal) :
    ∀ (vs : List (Fin 4)) (gs : List (List Bool)) (ng : List (List (Fin 3)))
      (a0 ak : Fin 4),
      vs.head? = some a0 → vs.getLast? = some ak →
      (∀ v ∈ vs, h v = sp.gPS[(sVal v).val] ++ applyMorph sp.g (h' v) ++ sp.gPP[(pVal v).val]) →
      desubL0Frag.goGaps sp a vs gs = some ng →
      evalSBody h vs gs =
        sp.gPS[(sVal a0).val] ++ applyMorph sp.g (evalNBody h' vs ng) ++ sp.gPP[(pVal ak).val] := by
  intro vs
  induction vs with
  | nil => intro _ _ _ _ h1; simp at h1
  | cons u rest ih =>
    intro gs ng a0 ak h1 h2 hd hgo
    simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h2; subst h2
      cases gs with
      | nil =>
        simp only [desubL0Frag.goGaps, Option.some.injEq] at hgo; subst hgo
        simpa [evalSBody, evalNBody] using hd u List.mem_cons_self
      | cons _ _ => simp [desubL0Frag.goGaps] at hgo
    | cons w ws =>
      cases gs with
      | nil => simp [desubL0Frag.goGaps] at hgo
      | cons g gs' =>
        unfold desubL0Frag.goGaps at hgo
        cases hpu : a.getP u with
        | none => simp [hpu] at hgo
        | some piu =>
          cases hsw : a.getS w with
          | none => simp [hpu, hsw] at hgo
          | some siw =>
            have hpiu : piu = (pVal u).val := hm.2 u piu hpu
            have hsiw : siw = (sVal w).val := hm.1 w siw hsw
            subst hpiu; subst hsiw
            have hgP : sp.gPP[(pVal u).val]? = some sp.gPP[(pVal u).val] := List.getElem?_eq_getElem (pVal u).isLt
            have hgS : sp.gPS[(sVal w).val]? = some sp.gPS[(sVal w).val] := List.getElem?_eq_getElem (sVal w).isLt
            simp only [hpu, hsw, hgP, hgS] at hgo
            cases hdec : decodeG sp (sp.gPP[(pVal u).val] ++ g ++ sp.gPS[(sVal w).val]) with
            | none => rw [hdec] at hgo; cases hgo
            | some d =>
              rw [hdec] at hgo
              cases hgo' : desubL0Frag.goGaps sp a (w :: ws) gs' with
              | none => rw [hgo'] at hgo; cases hgo
              | some ng' =>
                simp only [hgo', Option.map_some, Option.some.injEq] at hgo; subst hgo
                have hd_parse : applyMorph sp.g d = sp.gPP[(pVal u).val] ++ g ++ sp.gPS[(sVal w).val] := by
                  unfold decodeG at hdec
                  cases hp : sp.parseG (sp.gPP[(pVal u).val] ++ g ++ sp.gPS[(sVal w).val]) with
                  | none => rw [hp] at hdec; cases hdec
                  | some d' =>
                    rw [hp] at hdec
                    by_cases hin : inNarF d' = true
                    · simp only [hin, ↓reduceIte, Option.some.injEq] at hdec
                      subst hdec; exact pf.hparse_sound hp
                    · simp [hin] at hdec
                have hlast' : (w :: ws).getLast? = some ak := by simpa using h2
                have htail := ih gs' ng' w ak rfl hlast'
                  (fun v hv => hd v (List.mem_cons_of_mem _ hv)) hgo'
                have hhead := hd u List.mem_cons_self
                simp only [evalSBody, evalNBody, applyMorph_append, hhead, htail, hd_parse, List.append_assoc]

private theorem desubL0Frag_goGaps_len (sp : L0Spec) (a : HalfAsg) :
    ∀ (vs : List (Fin 4)) (gs : List (List Bool)) (ng : List (List (Fin 3))),
      desubL0Frag.goGaps sp a vs gs = some ng → gs.length + 1 = vs.length := by
  intro vs; induction vs with
  | nil => intro _ _ h; simp [desubL0Frag.goGaps] at h
  | cons u rest ih =>
    intro gs ng h
    cases rest with
    | nil => cases gs <;> simp [desubL0Frag.goGaps] at h ⊢
    | cons w' ws' =>
      cases gs with
      | nil => simp [desubL0Frag.goGaps] at h
      | cons g gs' =>
        unfold desubL0Frag.goGaps at h
        cases hpu : a.getP u with
        | none => simp [hpu] at h
        | some piu =>
          cases hsw : a.getS w' with
          | none => simp [hpu, hsw] at h
          | some siw =>
            simp only [hpu, hsw] at h
            cases hgP : sp.gPP[piu]? with
            | none => simp [hgP] at h
            | some pp =>
              cases hgS : sp.gPS[siw]? with
              | none => simp [hgP, hgS] at h
              | some ps =>
                simp only [hgP, hgS] at h
                cases hd' : decodeG sp (pp ++ g ++ ps) with
                | none => rw [hd'] at h; cases h
                | some d =>
                  rw [hd'] at h
                  cases hr : desubL0Frag.goGaps sp a (w' :: ws') gs' with
                  | none => rw [hr] at h; cases h
                  | some ng' =>
                    have := ih gs' ng' hr
                    simp only [List.length_cons] at this ⊢; omega

private theorem desubL0Frag_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {h : Fin 4 → List Bool} {h' : Fin 4 → List (Fin 3)}
    {sVal : Fin 4 → Fin sp.gPS.length} {pVal : Fin 4 → Fin sp.gPP.length}
    {a : HalfAsg} {f : SFrag} {nf : NFrag}
    (hm : a.matchesL0 sVal pVal)
    (hdecomp : ∀ v ∈ f.vars,
      h v = sp.gPS[(sVal v).val] ++ applyMorph sp.g (h' v) ++ sp.gPP[(pVal v).val] ∧
      ∀ (w : List (Fin 3)) (pref suf : List Bool),
        ValidNar w → applyMorph sp.g w = pref ++ h v ++ suf →
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length) ∧
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length + (applyMorph sp.g (h' v)).length))
    (hsat : SatL0Frag sp.g pf.hg_ne h f)
    (hdes : desubL0Frag sp a f = some nf) :
    SatNFrag h' nf ∧ nf.vars = f.vars := by
  unfold desubL0Frag at hdes
  cases hhd : f.vars.head? with
  | none => simp [hhd] at hdes
  | some v0 =>
    cases hlt : f.vars.getLast? with
    | none => simp [hhd, hlt] at hdes
    | some vk =>
      simp only [hhd, hlt] at hdes
      cases hgs : a.getS v0 with
      | none => simp [hgs] at hdes
      | some si0 =>
        cases hgp : a.getP vk with
        | none => simp [hgs, hgp] at hdes
        | some pik =>
          have hsi0 : si0 = (sVal v0).val := hm.1 v0 si0 hgs
          have hpik : pik = (pVal vk).val := hm.2 vk pik hgp
          subst hsi0; subst hpik
          have hgPS0 : sp.gPS[(sVal v0).val]? = some sp.gPS[(sVal v0).val] :=
            List.getElem?_eq_getElem (sVal v0).isLt
          have hgPPk : sp.gPP[(pVal vk).val]? = some sp.gPP[(pVal vk).val] :=
            List.getElem?_eq_getElem (pVal vk).isLt
          simp only [hgs, hgp, hgPS0, hgPPk] at hdes
          cases hgg : desubL0Frag.goGaps sp a f.vars f.gaps with
          | none => simp [hgg] at hdes
          | some ngaps =>
            cases hlc : weakLcovG sp.g (f.l ++ sp.gPS[(sVal v0).val]) with
            | none => simp [hgg, hlc] at hdes
            | some lc =>
              cases hrc : weakRcovG sp.g (sp.gPP[(pVal vk).val] ++ f.r) with
              | none => simp [hgg, hlc, hrc] at hdes
              | some rc =>
                rcases lc with ⟨nl, nlm⟩
                rcases rc with ⟨nr, nrm⟩
                simp only [hgg, hlc, hrc, Option.some.injEq] at hdes
                subst hdes
                have hbeq := desubL0Frag_body_aux pf hm f.vars f.gaps ngaps v0 vk hhd hlt
                  (fun v hv => (hdecomp v hv).1) hgg
                rcases exists_interior_iter_nar_of_isFactorInf_morph pf.hg_ne hsat with ⟨n, a₀, b₀, w, hfw, ⟨pref, suf, heq⟩⟩
                have hval : ValidNar w := by
                  have h1 : IsFactor w (a₀ :: w ++ [b₀]) := ⟨[a₀], [b₀], by simp⟩
                  exact validNar_of_isFactor (validNar_iterMorph_fNar (n + 4)) (isFactor_trans h1 hfw)
                have hv0_mem : v0 ∈ f.vars := List.mem_of_head? hhd
                have hvk_mem : vk ∈ f.vars := List.mem_of_getLast? hlt
                have hb_start : IsBoundary sp.g w (pref.length + f.l.length + (sp.gPS[(sVal v0).val]).length) := by
                  cases hvs : f.vars with
                  | nil => rw [hvs] at hhd; cases hhd
                  | cons v0' vs' =>
                    rw [hvs, List.head?_cons, Option.some.injEq] at hhd; subst hhd
                    rcases evalSBody_head_split h (v := v0') (vs := vs') (gs := f.gaps) with ⟨bsuf, hbsuf⟩
                    have heq' : applyMorph sp.g w = (pref ++ f.l) ++ h v0' ++ (bsuf ++ f.r ++ suf) := by
                      rw [heq, hvs, hbsuf]; simp [List.append_assoc]
                    have h1 := ((hdecomp v0' hv0_mem).2 w (pref ++ f.l) (bsuf ++ f.r ++ suf) hval heq').1
                    simpa [List.length_append, Nat.add_assoc] using h1
                have hflen_ok : f.gaps.length + 1 = f.vars.length :=
                  desubL0Frag_goGaps_len sp a f.vars f.gaps ngaps hgg
                have hb_end : IsBoundary sp.g w
                    (pref.length + f.l.length + (sp.gPS[(sVal v0).val]).length +
                      (applyMorph sp.g (evalNBody h' f.vars ngaps)).length) := by
                  rcases evalSBody_last_split h f.vars f.gaps vk hflen_ok hlt with ⟨bpref, hbpref⟩
                  have heq' : applyMorph sp.g w = (pref ++ f.l ++ bpref) ++ h vk ++ (f.r ++ suf) := by
                    rw [heq, hbpref]; simp [List.append_assoc]
                  have h2 := ((hdecomp vk hvk_mem).2 w (pref ++ f.l ++ bpref) (f.r ++ suf) hval heq').2
                  have hlen_body : (bpref ++ h vk).length =
                      (sp.gPS[(sVal v0).val]).length + (applyMorph sp.g (evalNBody h' f.vars ngaps)).length +
                      (sp.gPP[(pVal vk).val]).length := by
                    rw [← hbpref, hbeq]; simp [Nat.add_assoc]
                  have hvk_len : (h vk).length =
                      (sp.gPS[(sVal vk).val]).length + (applyMorph sp.g (h' vk)).length +
                      (sp.gPP[(pVal vk).val]).length := by
                    rw [(hdecomp vk hvk_mem).1]; simp [Nat.add_assoc]
                  have hpos_eq : (pref ++ f.l ++ bpref).length + (sp.gPS[(sVal vk).val]).length +
                      (applyMorph sp.g (h' vk)).length =
                      pref.length + f.l.length + (sp.gPS[(sVal v0).val]).length +
                      (applyMorph sp.g (evalNBody h' f.vars ngaps)).length := by
                    simp only [List.length_append] at hlen_body hvk_len ⊢; omega
                  rwa [hpos_eq] at h2
                rcases boundary_slice pf.hg_ne (Nat.le_add_right _ _) hb_start hb_end with
                  ⟨w₁, w_mid, w₂, hw_eq, hl1, hl2, hmid_eq⟩
                have hslice_eq : ((applyMorph sp.g w).drop
                    (pref.length + f.l.length + (sp.gPS[(sVal v0).val]).length)).take
                    ((pref.length + f.l.length + (sp.gPS[(sVal v0).val]).length +
                      (applyMorph sp.g (evalNBody h' f.vars ngaps)).length) -
                     (pref.length + f.l.length + (sp.gPS[(sVal v0).val]).length)) =
                    applyMorph sp.g (evalNBody h' f.vars ngaps) := by
                  have hsub_len : (pref.length + f.l.length + (sp.gPS[(sVal v0).val]).length +
                      (applyMorph sp.g (evalNBody h' f.vars ngaps)).length) -
                     (pref.length + f.l.length + (sp.gPS[(sVal v0).val]).length) =
                     (applyMorph sp.g (evalNBody h' f.vars ngaps)).length := by omega
                  rw [hsub_len]
                  have heq2 : applyMorph sp.g w =
                      (pref ++ f.l ++ sp.gPS[(sVal v0).val]) ++
                      (applyMorph sp.g (evalNBody h' f.vars ngaps) ++ (sp.gPP[(pVal vk).val] ++ f.r ++ suf)) := by
                    rw [heq, hbeq]; simp [List.append_assoc]
                  have hlp : (pref ++ f.l ++ sp.gPS[(sVal v0).val]).length =
                      pref.length + f.l.length + (sp.gPS[(sVal v0).val]).length := by simp [Nat.add_assoc]
                  rw [heq2, ← hlp, List.drop_left, List.take_left]
                rw [hslice_eq] at hmid_eq
                have hmid_w : w_mid = evalNBody h' f.vars ngaps := by
                  have h1 := pf.hparse_apply w_mid
                  rw [hmid_eq] at h1
                  exact Option.some.inj (h1.symm.trans (pf.hparse_apply (evalNBody h' f.vars ngaps)))
                rw [hmid_w] at hw_eq
                have hw1_fac : IsFactorInf (a₀ :: w₁) nar := by
                  have h1 : IsFactor (a₀ :: w₁) (a₀ :: w ++ [b₀]) :=
                    ⟨[], evalNBody h' f.vars ngaps ++ w₂ ++ [b₀], by rw [hw_eq]; simp [List.append_assoc]⟩
                  exact isFactorInf_nar_of_iter (isFactor_trans h1 hfw)
                have hw2_fac : IsFactorInf (w₂ ++ [b₀]) nar := by
                  have h1 : IsFactor (w₂ ++ [b₀]) (a₀ :: w ++ [b₀]) :=
                    ⟨a₀ :: (w₁ ++ evalNBody h' f.vars ngaps), [], by rw [hw_eq]; simp [List.append_assoc]⟩
                  exact isFactorInf_nar_of_iter (isFactor_trans h1 hfw)
                have hl_suf : f.l ++ sp.gPS[(sVal v0).val] <:+ applyMorph sp.g w₁ := by
                  have heq2 : applyMorph sp.g w =
                      (pref ++ (f.l ++ sp.gPS[(sVal v0).val])) ++
                      (applyMorph sp.g (evalNBody h' f.vars ngaps) ++ sp.gPP[(pVal vk).val] ++ f.r ++ suf) := by
                    rw [heq, hbeq]; simp [List.append_assoc]
                  have ht := congrArg (List.take (applyMorph sp.g w₁).length) heq2
                  rw [hw_eq, applyMorph_append, applyMorph_append, List.append_assoc, List.take_left] at ht
                  have hlenL : (pref ++ (f.l ++ sp.gPS[(sVal v0).val])).length = (applyMorph sp.g w₁).length := by
                    rw [hl1]; simp [Nat.add_assoc]
                  rw [← hlenL, List.take_left] at ht
                  exact ⟨pref, ht.symm⟩
                have hr_pref : sp.gPP[(pVal vk).val] ++ f.r <+: applyMorph sp.g w₂ := by
                  have heq2 : applyMorph sp.g w =
                      (pref ++ f.l ++ sp.gPS[(sVal v0).val] ++ applyMorph sp.g (evalNBody h' f.vars ngaps)) ++
                      ((sp.gPP[(pVal vk).val] ++ f.r) ++ suf) := by
                    rw [heq, hbeq]; simp [List.append_assoc]
                  have hd := congrArg (List.drop ((applyMorph sp.g w₁).length + (applyMorph sp.g (evalNBody h' f.vars ngaps)).length)) heq2
                  have hwd : (applyMorph sp.g w).drop ((applyMorph sp.g w₁).length + (applyMorph sp.g (evalNBody h' f.vars ngaps)).length) =
                      applyMorph sp.g w₂ := by
                    rw [hw_eq, applyMorph_append, applyMorph_append, ← List.length_append, List.drop_left]
                  rw [hwd] at hd
                  have hlenL : (pref ++ f.l ++ sp.gPS[(sVal v0).val] ++ applyMorph sp.g (evalNBody h' f.vars ngaps)).length =
                      (applyMorph sp.g w₁).length + (applyMorph sp.g (evalNBody h' f.vars ngaps)).length := by
                    rw [hl1]; simp [Nat.add_assoc]
                  rw [← hlenL, List.drop_left] at hd
                  exact ⟨suf, hd.symm⟩
                rcases weakLcovG_sound pf.hg_ne hw1_fac hl_suf with ⟨nl', nlm', hlc', aL, haL, haL_suf⟩
                rcases weakRcovG_sound pf.hg_ne hw2_fac hr_pref with ⟨nr', nrm', hrc', bR, hbR, hbR_pref⟩
                rw [hlc] at hlc'; simp only [Option.some.injEq, Prod.mk.injEq] at hlc'
                rcases hlc' with ⟨rfl, rfl⟩
                rw [hrc] at hrc'; simp only [Option.some.injEq, Prod.mk.injEq] at hrc'
                rcases hrc' with ⟨rfl, rfl⟩
                refine ⟨⟨aL, bR, haL, hbR, ?_⟩, rfl⟩
                rcases haL_suf with ⟨p1, hp1⟩
                rcases hbR_pref with ⟨s2, hs2⟩
                have hfac_nf : IsFactor ([aL] ++ nl ++ evalNBody h' f.vars ngaps ++ nr ++ [bR]) (a₀ :: w ++ [b₀]) := by
                  refine ⟨p1, s2, ?_⟩
                  have h1 : a₀ :: w ++ [b₀] = (a₀ :: w₁) ++ evalNBody h' f.vars ngaps ++ (w₂ ++ [b₀]) := by
                    rw [hw_eq]; simp [List.append_assoc]
                  rw [h1, ← hp1, ← hs2]; simp [List.append_assoc]
                exact isFactorInf_nar_of_iter (isFactor_trans hfac_nf hfw)

/-! ### 7. Level-0 Desubstitution Tree & Branching Tree Checker -/

inductive L0DesubTree where
  | deadLcov (fi : ℕ) : L0DesubTree
  | deadRcov (fi : ℕ) : L0DesubTree
  | deadGap (fi q : ℕ) : L0DesubTree
  | done (sw : SubWit) : L0DesubTree
  | branchS (v : Fin 4) (chs : List L0DesubTree) : L0DesubTree
  | branchP (v : Fin 4) (chs : List L0DesubTree) : L0DesubTree

def l0ActiveMask (st : List SFrag) : ℕ :=
  (if hasVarSFrags st 0 then 1 else 0) +
  (if hasVarSFrags st 1 then 2 else 0) +
  (if hasVarSFrags st 2 then 4 else 0) +
  (if hasVarSFrags st 3 then 8 else 0)

theorem hasBit4_l0ActiveMask (st : List SFrag) (v : Fin 4) :
    hasBit4 (l0ActiveMask st) v = true ↔ ∃ f ∈ st, v ∈ f.vars := by
  rw [l0ActiveMask, hasBit4_of_bools]
  fin_cases v <;> exact hasVarSFrags_eq_true st _

mutual
def checkL0DesubTree (sp : L0Spec) (narTbl : BinMap NState) (st : List SFrag) (lmask : ℕ)
    (a : HalfAsg) : L0DesubTree → Bool
  | .deadLcov fi =>
    match st[fi]? with
    | none => false
    | some f =>
      match f.vars.head? with
      | none => false
      | some v0 =>
        hasBit4 lmask v0 &&
        match a.getS v0 with
        | some si =>
          match sp.gPS[si]? with
          | some s => (weakLcovG sp.g (f.l ++ s)).isNone
          | none => false
        | none => false
  | .deadRcov fi =>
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
          match sp.gPP[pi]? with
          | some pk => (weakRcovG sp.g (pk ++ f.r)).isNone
          | none => false
        | none => false
  | .deadGap fi q =>
    match st[fi]? with
    | none => false
    | some f =>
      decide (f.gaps.length + 1 == f.vars.length) &&
      match f.vars[q]?, f.vars[q + 1]?, f.gaps[q]? with
      | some u, some w, some g =>
        hasBit4 lmask u && hasBit4 lmask w &&
        match a.getP u, a.getS w with
        | some pi, some si =>
          match sp.gPP[pi]?, sp.gPS[si]? with
          | some p, some s => (decodeG sp (p ++ g ++ s)).isNone
          | _, _ => false
        | _, _ => false
      | _, _, _ => false
  | .done sw =>
    ((List.finRange 4).all fun v => !hasBit4 (l0ActiveMask st) v || hasBit4 lmask v) &&
    match desubL0State sp a st with
    | some st' => checkSubNar narTbl st' sw
    | none => false
  | .branchS v chs =>
    hasBit4 lmask v && (chs.length == sp.gPS.length) &&
    checkL0DesubChildren sp narTbl st lmask v true 0 a chs
  | .branchP v chs =>
    hasBit4 lmask v && (chs.length == sp.gPP.length) &&
    checkL0DesubChildren sp narTbl st lmask v false 0 a chs

def checkL0DesubChildren (sp : L0Spec) (narTbl : BinMap NState) (st : List SFrag) (lmask : ℕ)
    (v : Fin 4) (isS : Bool) (idx : ℕ) (a : HalfAsg) : List L0DesubTree → Bool
  | [] => true
  | ch :: rest =>
    let a' := if isS then a.setS v idx else a.setP v idx
    checkL0DesubTree sp narTbl st lmask a' ch &&
    checkL0DesubChildren sp narTbl st lmask v isS (idx + 1) a rest
end

private theorem checkL0DesubTree_deadLcov_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {narTbl : BinMap NState} {st : List SFrag} {lmask : ℕ}
    {h : Fin 4 → List Bool} {h' : Fin 4 → List (Fin 3)}
    {sVal : Fin 4 → Fin sp.gPS.length} {pVal : Fin 4 → Fin sp.gPP.length}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧
      h v = sp.gPS[(sVal v).val] ++ applyMorph sp.g (h' v) ++ sp.gPP[(pVal v).val] ∧
      ∀ (w : List (Fin 3)) (pref suf : List Bool), ValidNar w → applyMorph sp.g w = pref ++ h v ++ suf →
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length) ∧
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length + (applyMorph sp.g (h' v)).length))
    (hfrags : ∀ f ∈ st, SatL0Frag sp.g pf.hg_ne h f)
    {fi : ℕ} {a : HalfAsg} (hm : a.matchesL0 sVal pVal)
    (hchk : checkL0DesubTree sp narTbl st lmask a (.deadLcov fi) = true) : False := by
  unfold checkL0DesubTree at hchk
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
        have hsi : si = (sVal v0).val := hm.1 v0 si hgs
        subst hsi
        have hgPS : sp.gPS[(sVal v0).val]? = some sp.gPS[(sVal v0).val] :=
          List.getElem?_eq_getElem (sVal v0).isLt
        simp only [hgs, hgPS, Option.isNone_iff_eq_none] at hrest
        have hsat := hfrags f (List.mem_of_getElem? hf)
        rcases exists_interior_iter_nar_of_isFactorInf_morph pf.hg_ne hsat with ⟨n, a₀, b₀, w, hfw, ⟨pref, suf, heq⟩⟩
        have hval : ValidNar w := validNar_of_isFactor (validNar_iterMorph_fNar (n + 4))
          (isFactor_trans ⟨[a₀], [b₀], by simp⟩ hfw)
        cases hvs : f.vars with
        | nil => rw [hvs] at hhd; cases hhd
        | cons v0' vs' =>
          rw [hvs, List.head?_cons, Option.some.injEq] at hhd; subst hhd
          rcases evalSBody_head_split h (v := v0') (vs := vs') (gs := f.gaps) with ⟨bsuf, hbsuf⟩
          have heq' : applyMorph sp.g w = (pref ++ f.l) ++ h v0' ++ (bsuf ++ f.r ++ suf) := by
            rw [heq, hvs, hbsuf]; simp [List.append_assoc]
          have hdecomp := hlong v0' hlv0
          have hb := (hdecomp.2.2 w (pref ++ f.l) (bsuf ++ f.r ++ suf) hval heq').1
          rcases hb with ⟨w₁, w₂, hw_eq, hl1⟩
          have hw₁_fac : IsFactorInf (a₀ :: w₁) nar :=
            isFactorInf_nar_of_iter (isFactor_trans ⟨[], w₂ ++ [b₀], by rw [hw_eq]; simp [List.append_assoc]⟩ hfw)
          have hl_suf : f.l ++ sp.gPS[(sVal v0').val] <:+ applyMorph sp.g w₁ := by
            have heq2 : applyMorph sp.g w =
                (pref ++ (f.l ++ sp.gPS[(sVal v0').val])) ++
                (applyMorph sp.g (h' v0') ++ sp.gPP[(pVal v0').val] ++ bsuf ++ f.r ++ suf) := by
              rw [heq', hdecomp.2.1]; simp [List.append_assoc]
            have ht := congrArg (List.take (applyMorph sp.g w₁).length) heq2
            rw [hw_eq, applyMorph_append, List.take_left] at ht
            have hlenL : (pref ++ (f.l ++ sp.gPS[(sVal v0').val])).length = (applyMorph sp.g w₁).length := by
              rw [hl1]; simp [Nat.add_assoc]
            rw [← hlenL, List.take_left] at ht
            exact ⟨pref, ht.symm⟩
          rcases weakLcovG_sound pf.hg_ne hw₁_fac hl_suf with ⟨_, _, hsome, _⟩
          rw [hsome] at hrest; cases hrest

private theorem checkL0DesubTree_deadRcov_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {narTbl : BinMap NState} {st : List SFrag} {lmask : ℕ}
    {h : Fin 4 → List Bool} {h' : Fin 4 → List (Fin 3)}
    {sVal : Fin 4 → Fin sp.gPS.length} {pVal : Fin 4 → Fin sp.gPP.length}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧
      h v = sp.gPS[(sVal v).val] ++ applyMorph sp.g (h' v) ++ sp.gPP[(pVal v).val] ∧
      ∀ (w : List (Fin 3)) (pref suf : List Bool), ValidNar w → applyMorph sp.g w = pref ++ h v ++ suf →
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length) ∧
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length + (applyMorph sp.g (h' v)).length))
    (hfrags : ∀ f ∈ st, SatL0Frag sp.g pf.hg_ne h f)
    {fi : ℕ} {a : HalfAsg} (hm : a.matchesL0 sVal pVal)
    (hchk : checkL0DesubTree sp narTbl st lmask a (.deadRcov fi) = true) : False := by
  unfold checkL0DesubTree at hchk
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
        have hpi : pi = (pVal vk).val := hm.2 vk pi hgp
        subst hpi
        have hgPP : sp.gPP[(pVal vk).val]? = some sp.gPP[(pVal vk).val] :=
          List.getElem?_eq_getElem (pVal vk).isLt
        simp only [hgp, hgPP, Option.isNone_iff_eq_none] at hrest
        have hsat := hfrags f (List.mem_of_getElem? hf)
        rcases exists_interior_iter_nar_of_isFactorInf_morph pf.hg_ne hsat with ⟨n, a₀, b₀, w, hfw, ⟨pref, suf, heq⟩⟩
        have hval : ValidNar w := validNar_of_isFactor (validNar_iterMorph_fNar (n + 4))
          (isFactor_trans ⟨[a₀], [b₀], by simp⟩ hfw)
        rcases evalSBody_last_split h f.vars f.gaps vk hlen_ok hlt with ⟨bpref, hbpref⟩
        have heq' : applyMorph sp.g w = (pref ++ f.l ++ bpref) ++ h vk ++ (f.r ++ suf) := by
          rw [heq, hbpref]; simp [List.append_assoc]
        have hdecomp := hlong vk hlvk
        have hb := (hdecomp.2.2 w (pref ++ f.l ++ bpref) (f.r ++ suf) hval heq').2
        rcases hb with ⟨w₁, w₂, hw_eq, hl1⟩
        have hw₂_fac : IsFactorInf (w₂ ++ [b₀]) nar :=
          isFactorInf_nar_of_iter (isFactor_trans ⟨a₀ :: w₁, [], by rw [hw_eq]; simp [List.append_assoc]⟩ hfw)
        have hr_pref : sp.gPP[(pVal vk).val] ++ f.r <+: applyMorph sp.g w₂ := by
          have heq2 : applyMorph sp.g w =
              ((pref ++ f.l ++ bpref) ++ sp.gPS[(sVal vk).val] ++ applyMorph sp.g (h' vk)) ++
              ((sp.gPP[(pVal vk).val] ++ f.r) ++ suf) := by
            rw [heq', hdecomp.2.1]; simp [List.append_assoc]
          have hd := congrArg (List.drop (applyMorph sp.g w₁).length) heq2
          rw [hw_eq, applyMorph_append, List.drop_left] at hd
          have hlenL : ((pref ++ f.l ++ bpref) ++ sp.gPS[(sVal vk).val] ++ applyMorph sp.g (h' vk)).length =
              (applyMorph sp.g w₁).length := by
            rw [hl1]; simp [Nat.add_assoc]
          rw [← hlenL, List.drop_left] at hd
          exact ⟨suf, hd.symm⟩
        rcases weakRcovG_sound pf.hg_ne hw₂_fac hr_pref with ⟨_, _, hsome, _⟩
        rw [hsome] at hrest; cases hrest

private theorem checkL0DesubTree_deadGap_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {narTbl : BinMap NState} {st : List SFrag} {lmask : ℕ}
    {h : Fin 4 → List Bool} {h' : Fin 4 → List (Fin 3)}
    {sVal : Fin 4 → Fin sp.gPS.length} {pVal : Fin 4 → Fin sp.gPP.length}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧
      h v = sp.gPS[(sVal v).val] ++ applyMorph sp.g (h' v) ++ sp.gPP[(pVal v).val] ∧
      ∀ (w : List (Fin 3)) (pref suf : List Bool), ValidNar w → applyMorph sp.g w = pref ++ h v ++ suf →
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length) ∧
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length + (applyMorph sp.g (h' v)).length))
    (hfrags : ∀ f ∈ st, SatL0Frag sp.g pf.hg_ne h f)
    {fi q : ℕ} {a : HalfAsg} (hm : a.matchesL0 sVal pVal)
    (hchk : checkL0DesubTree sp narTbl st lmask a (.deadGap fi q) = true) : False := by
  unfold checkL0DesubTree at hchk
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
              have hpi : pi = (pVal u).val := hm.2 u pi hgp
              have hsi : si = (sVal v).val := hm.1 v si hgs
              subst hpi; subst hsi
              have hgPP : sp.gPP[(pVal u).val]? = some sp.gPP[(pVal u).val] :=
                List.getElem?_eq_getElem (pVal u).isLt
              have hgPS : sp.gPS[(sVal v).val]? = some sp.gPS[(sVal v).val] :=
                List.getElem?_eq_getElem (sVal v).isLt
              simp only [hgp, hgs, hgPP, hgPS, Option.isNone_iff_eq_none] at hrest
              have hsat := hfrags f (List.mem_of_getElem? hf)
              rcases exists_interior_iter_nar_of_isFactorInf_morph pf.hg_ne hsat with ⟨n, a₀, b₀, w, hfw, ⟨pref, suf, heq⟩⟩
              have hval : ValidNar w := validNar_of_isFactor (validNar_iterMorph_fNar (n + 4))
                (isFactor_trans ⟨[a₀], [b₀], by simp⟩ hfw)
              rcases evalSBody_gap_split h f.vars f.gaps q u v g hlen_ok hu hv hg with ⟨bpref, bsuf, hsp⟩
              have hdu := hlong u hlu
              have hdv := hlong v hlv
              have heq_u : applyMorph sp.g w = (pref ++ f.l ++ bpref) ++ h u ++ (g ++ h v ++ bsuf ++ f.r ++ suf) := by
                rw [heq, hsp]; simp [List.append_assoc]
              have heq_v : applyMorph sp.g w = (pref ++ f.l ++ bpref ++ h u ++ g) ++ h v ++ (bsuf ++ f.r ++ suf) := by
                rw [heq, hsp]; simp [List.append_assoc]
              have hb1 := (hdu.2.2 w _ _ hval heq_u).2
              have hb2 := (hdv.2.2 w _ _ hval heq_v).1
              have hlen_u : (h u).length =
                  (sp.gPS[(sVal u).val]).length + (applyMorph sp.g (h' u)).length + (sp.gPP[(pVal u).val]).length := by
                rw [hdu.2.1]; simp [Nat.add_assoc]
              have hle_pos : (pref ++ f.l ++ bpref).length + (sp.gPS[(sVal u).val]).length +
                  (applyMorph sp.g (h' u)).length ≤
                  (pref ++ f.l ++ bpref ++ h u ++ g).length + (sp.gPS[(sVal v).val]).length := by
                simp only [List.length_append]; omega
              rcases boundary_slice pf.hg_ne hle_pos hb1 hb2 with
                ⟨w₁, w_mid, w₂, hw_eq, _, _, hmid_eq⟩
              have hslice_gap : ((applyMorph sp.g w).drop
                  ((pref ++ f.l ++ bpref).length + (sp.gPS[(sVal u).val]).length + (applyMorph sp.g (h' u)).length)).take
                  ((pref ++ f.l ++ bpref ++ h u ++ g).length + (sp.gPS[(sVal v).val]).length -
                    ((pref ++ f.l ++ bpref).length + (sp.gPS[(sVal u).val]).length + (applyMorph sp.g (h' u)).length)) =
                  sp.gPP[(pVal u).val] ++ g ++ sp.gPS[(sVal v).val] := by
                have heq_mid : applyMorph sp.g w =
                    ((pref ++ f.l ++ bpref) ++ sp.gPS[(sVal u).val] ++ applyMorph sp.g (h' u)) ++
                    ((sp.gPP[(pVal u).val] ++ g ++ sp.gPS[(sVal v).val]) ++
                     (applyMorph sp.g (h' v) ++ sp.gPP[(pVal v).val] ++ bsuf ++ f.r ++ suf)) := by
                  rw [heq_u, hdu.2.1, hdv.2.1]; simp [List.append_assoc]
                have hlp : ((pref ++ f.l ++ bpref) ++ sp.gPS[(sVal u).val] ++ applyMorph sp.g (h' u)).length =
                    (pref ++ f.l ++ bpref).length + (sp.gPS[(sVal u).val]).length + (applyMorph sp.g (h' u)).length := by
                  simp [Nat.add_assoc]
                have hlg : (pref ++ f.l ++ bpref ++ h u ++ g).length + (sp.gPS[(sVal v).val]).length -
                    ((pref ++ f.l ++ bpref).length + (sp.gPS[(sVal u).val]).length + (applyMorph sp.g (h' u)).length) =
                    (sp.gPP[(pVal u).val] ++ g ++ sp.gPS[(sVal v).val]).length := by
                  simp only [List.length_append]; omega
                rw [hlg, heq_mid, ← hlp, List.drop_left, List.take_left]
              rw [hslice_gap] at hmid_eq
              have hwmid_fac : IsFactorInf w_mid nar :=
                isFactorInf_nar_of_iter (isFactor_trans ⟨a₀ :: w₁, w₂ ++ [b₀], by rw [hw_eq]; simp [List.append_assoc]⟩ hfw)
              have hdec : decodeG sp (sp.gPP[(pVal u).val] ++ g ++ sp.gPS[(sVal v).val]) = some w_mid := by
                simp only [decodeG, ← hmid_eq, pf.hparse_apply w_mid,
                  isFactorInf_nar_imp_inNarF hwmid_fac, ↓reduceIte]
              rw [hdec] at hrest; cases hrest

private theorem checkL0DesubTree_done_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {narTbl : BinMap NState} {st : List SFrag} {lmask : ℕ}
    {h : Fin 4 → List Bool} {h' : Fin 4 → List (Fin 3)}
    {sVal : Fin 4 → Fin sp.gPS.length} {pVal : Fin 4 → Fin sp.gPP.length}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧
      h v = sp.gPS[(sVal v).val] ++ applyMorph sp.g (h' v) ++ sp.gPP[(pVal v).val] ∧
      ∀ (w : List (Fin 3)) (pref suf : List Bool), ValidNar w → applyMorph sp.g w = pref ++ h v ++ suf →
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length) ∧
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length + (applyMorph sp.g (h' v)).length))
    (hfrags : ∀ f ∈ st, SatL0Frag sp.g pf.hg_ne h f)
    (htbl : ∀ idx tgt, narTbl.get idx = some tgt → ∀ μ : ℕ, ¬ SatNState tgt μ)
    {sw : SubWit} {a : HalfAsg} (hm : a.matchesL0 sVal pVal)
    (hchk : checkL0DesubTree sp narTbl st lmask a (.done sw) = true) : False := by
  unfold checkL0DesubTree at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨hall_long, hdes_sub⟩
  cases hdes : desubL0State sp a st with
  | none => simp [hdes] at hdes_sub
  | some st' =>
    simp only [hdes] at hdes_sub
    have hlong_act : ∀ v : Fin 4, hasBit4 (l0ActiveMask st) v = true → hasBit4 lmask v = true := by
      intro v hv
      rcases hall_long v with hna | hl
      · rw [hv] at hna; cases hna
      · exact hl
    have haux : ∀ (fs : List SFrag) (fs' : NState),
        (∀ f ∈ fs, SatL0Frag sp.g pf.hg_ne h f) →
        (∀ f ∈ fs, ∀ v ∈ f.vars, hasBit4 lmask v = true) →
        desubL0State.go sp a fs = some fs' →
        (∀ f' ∈ fs', SatNFrag h' f') ∧
        (∀ v : Fin 4, (∃ f' ∈ fs', v ∈ f'.vars) ↔ (∃ f ∈ fs, v ∈ f.vars)) := by
      intro fs
      induction fs with
      | nil =>
        intro fs' _ _ hgo; simp only [desubL0State.go, Option.some.injEq] at hgo; subst hgo
        exact ⟨by simp, by simp⟩
      | cons f fs ih =>
        intro fs' hsat_fs hlm_fs hgo
        unfold desubL0State.go at hgo
        cases hdf : desubL0Frag sp a f with
        | none => simp [hdf] at hgo
        | some f0 =>
          cases hgo' : desubL0State.go sp a fs with
          | none => simp [hdf, hgo'] at hgo
          | some fs0 =>
            simp only [hdf, hgo', Option.some.injEq] at hgo; subst hgo
            have hf0 := desubL0Frag_sound pf hm
              (fun v hv => let d := hlong v (hlm_fs f List.mem_cons_self v hv); ⟨d.2.1, d.2.2⟩)
              (hsat_fs f List.mem_cons_self) hdf
            have htail := ih fs0 (fun g hg => hsat_fs g (List.mem_cons_of_mem _ hg))
              (fun g hg => hlm_fs g (List.mem_cons_of_mem _ hg)) hgo'
            refine ⟨?_, ?_⟩
            · intro g hg
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact hf0.1
              · exact htail.1 g hg'
            · intro v
              constructor
              · rintro ⟨g, hg, hv⟩
                rcases List.mem_cons.mp hg with rfl | hg'
                · exact ⟨f, List.mem_cons_self, hf0.2 ▸ hv⟩
                · rcases (htail.2 v).mp ⟨g, hg', hv⟩ with ⟨g', hg'', hv'⟩
                  exact ⟨g', List.mem_cons_of_mem _ hg'', hv'⟩
              · rintro ⟨g, hg, hv⟩
                rcases List.mem_cons.mp hg with rfl | hg'
                · exact ⟨f0, List.mem_cons_self, hf0.2.symm ▸ hv⟩
                · rcases (htail.2 v).mpr ⟨g, hg', hv⟩ with ⟨g', hg'', hv'⟩
                  exact ⟨g', List.mem_cons_of_mem _ hg'', hv'⟩
    unfold desubL0State at hdes
    have hres := haux st st' hfrags
      (fun f hf v hv => hlong_act v ((hasBit4_l0ActiveMask st v).mpr ⟨f, hf, hv⟩)) hdes
    let h'' : Fin 4 → List (Fin 3) := fun v =>
      if hasBit4 (l0ActiveMask st) v then h' v else [0]
    have h''_ne : ∀ v, h'' v ≠ [] := by
      intro v; dsimp [h'']; split
      · rename_i hva; exact (hlong v (hlong_act v hva)).1
      · decide
    have h''_sat : ∀ f' ∈ st', SatNFrag h'' f' := by
      intro f' hf'
      have hagree : ∀ v ∈ f'.vars, h'' v = h' v := by
        intro v hv
        have hva : hasBit4 (l0ActiveMask st) v = true :=
          (hasBit4_l0ActiveMask st v).mpr ((hres.2 v).mp ⟨f', hf', hv⟩)
        simp [h'', hva]
      have hbeq : ∀ (vs : List (Fin 4)) (gs : List (List (Fin 3))),
          (∀ v ∈ vs, h'' v = h' v) → evalNBody h'' vs gs = evalNBody h' vs gs := by
        intro vs; induction vs with
        | nil => intro _ _; rfl
        | cons v vs ih =>
          intro gs hag; cases vs with
          | nil => exact hag v List.mem_cons_self
          | cons v2 vs' =>
            cases gs with
            | nil => exact hag v List.mem_cons_self
            | cons g gs' =>
              simp only [evalNBody]
              rw [hag v List.mem_cons_self, ih gs' (fun u hu => hag u (List.mem_cons_of_mem _ hu))]
      unfold SatNFrag
      rw [hbeq f'.vars f'.gaps hagree]
      exact hres.1 f' hf'
    exact checkSubNar_sound hdes_sub h''_ne h''_sat (fun tgt hget μ' _ => htbl sw.target tgt hget μ')

mutual
theorem checkL0DesubTree_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {narTbl : BinMap NState} {st : List SFrag} {lmask : ℕ}
    {h : Fin 4 → List Bool} {h' : Fin 4 → List (Fin 3)}
    {sVal : Fin 4 → Fin sp.gPS.length} {pVal : Fin 4 → Fin sp.gPP.length}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧
      h v = sp.gPS[(sVal v).val] ++ applyMorph sp.g (h' v) ++ sp.gPP[(pVal v).val] ∧
      ∀ (w : List (Fin 3)) (pref suf : List Bool), ValidNar w → applyMorph sp.g w = pref ++ h v ++ suf →
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length) ∧
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length + (applyMorph sp.g (h' v)).length))
    (hfrags : ∀ f ∈ st, SatL0Frag sp.g pf.hg_ne h f)
    (htbl : ∀ idx tgt, narTbl.get idx = some tgt → ∀ μ : ℕ, ¬ SatNState tgt μ) :
    ∀ (dt : L0DesubTree) (a : HalfAsg), a.matchesL0 sVal pVal →
      checkL0DesubTree sp narTbl st lmask a dt = true → False
  | .deadLcov _, _, hm, hchk => checkL0DesubTree_deadLcov_sound pf hlong hfrags hm hchk
  | .deadRcov _, _, hm, hchk => checkL0DesubTree_deadRcov_sound pf hlong hfrags hm hchk
  | .deadGap _ _, _, hm, hchk => checkL0DesubTree_deadGap_sound pf hlong hfrags hm hchk
  | .done _, _, hm, hchk => checkL0DesubTree_done_sound pf hlong hfrags htbl hm hchk
  | .branchS v chs, a, hm, hchk => by
    unfold checkL0DesubTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨_, hlen⟩, hchs⟩
    exact checkL0DesubChildren_sound pf hlong hfrags htbl v true 0 chs a hm hchs (by simp; omega)
  | .branchP v chs, a, hm, hchk => by
    unfold checkL0DesubTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨_, hlen⟩, hchs⟩
    exact checkL0DesubChildren_sound pf hlong hfrags htbl v false 0 chs a hm hchs (by simp; omega)

theorem checkL0DesubChildren_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {narTbl : BinMap NState} {st : List SFrag} {lmask : ℕ}
    {h : Fin 4 → List Bool} {h' : Fin 4 → List (Fin 3)}
    {sVal : Fin 4 → Fin sp.gPS.length} {pVal : Fin 4 → Fin sp.gPP.length}
    (hlong : ∀ v : Fin 4, hasBit4 lmask v = true →
      h' v ≠ [] ∧
      h v = sp.gPS[(sVal v).val] ++ applyMorph sp.g (h' v) ++ sp.gPP[(pVal v).val] ∧
      ∀ (w : List (Fin 3)) (pref suf : List Bool), ValidNar w → applyMorph sp.g w = pref ++ h v ++ suf →
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length) ∧
        IsBoundary sp.g w (pref.length + (sp.gPS[(sVal v).val]).length + (applyMorph sp.g (h' v)).length))
    (hfrags : ∀ f ∈ st, SatL0Frag sp.g pf.hg_ne h f)
    (htbl : ∀ idx tgt, narTbl.get idx = some tgt → ∀ μ : ℕ, ¬ SatNState tgt μ)
    (v : Fin 4) (isS : Bool) :
    ∀ (idx : ℕ) (chs : List L0DesubTree) (a : HalfAsg),
      a.matchesL0 sVal pVal →
      checkL0DesubChildren sp narTbl st lmask v isS idx a chs = true →
      (if isS then (sVal v).val else (pVal v).val) ∈ Set.Ico idx (idx + chs.length) → False
  | idx, [], _, _, _, hmem => by simp at hmem
  | idx, ch :: rest, a, hm, hchk, hmem => by
    unfold checkL0DesubChildren at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hch, hrest⟩
    simp only [Set.mem_Ico, List.length_cons] at hmem
    cases isS with
    | true =>
      simp only [↓reduceIte] at hch hmem
      by_cases heq : (sVal v).val = idx
      · have hm' : (a.setS v idx).matchesL0 sVal pVal := by
          rw [← heq]
          constructor
          · intro w si hget
            fin_cases v <;> fin_cases w <;> simp [HalfAsg.setS, HalfAsg.getS] at hget ⊢
            all_goals first | exact hget.symm | exact hm.1 _ _ hget
          · intro w pi hget
            fin_cases v <;> fin_cases w <;> simp [HalfAsg.setS, HalfAsg.getP] at hget ⊢
            all_goals exact hm.2 _ _ hget
        exact checkL0DesubTree_sound pf hlong hfrags htbl ch (a.setS v idx) hm' hch
      · exact checkL0DesubChildren_sound pf hlong hfrags htbl v true (idx + 1) rest a hm hrest
          (by simp only [↓reduceIte, Set.mem_Ico]; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hch hmem
      by_cases heq : (pVal v).val = idx
      · have hm' : (a.setP v idx).matchesL0 sVal pVal := by
          rw [← heq]
          constructor
          · intro w si hget
            fin_cases v <;> fin_cases w <;> simp [HalfAsg.setP, HalfAsg.getS] at hget ⊢
            all_goals exact hm.1 _ _ hget
          · intro w pi hget
            fin_cases v <;> fin_cases w <;> simp [HalfAsg.setP, HalfAsg.getP] at hget ⊢
            all_goals first | exact hget.symm | exact hm.2 _ _ hget
        exact checkL0DesubTree_sound pf hlong hfrags htbl ch (a.setP v idx) hm' hch
      · exact checkL0DesubChildren_sound pf hlong hfrags htbl v false (idx + 1) rest a hm hrest
          (by simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ico]; omega)
end

mutual
inductive L0HereWit where
  | deadFrag (fi : ℕ) : L0HereWit
  | tree (t : L0Tree) : L0HereWit

inductive L0ShortTree where
  | pruneF : L0ShortTree
  | pruneL (fi gi : ℕ) : L0ShortTree
  | pruneR (fi gi : ℕ) : L0ShortTree
  | leaf (here : L0HereWit) : L0ShortTree
  | node (here : Option L0HereWit) (c0 c1 : L0ShortTree) : L0ShortTree

inductive L0Tree where
  | desub (dt : L0DesubTree) : L0Tree
  | freeze (v : Fin 4) (isPref : Bool) (longT : L0Tree) (shortT : L0ShortTree) : L0Tree
end

mutual
def checkL0HereWit (sp : L0Spec) (narTbl : BinMap NState) (st : List SFrag) (lmask : ℕ)
    (v : Fin 4) (val : List Bool) : L0HereWit → Bool
  | .deadFrag fi =>
    match st[fi]? with
    | some f => (substL0Frag sp f v val).isNone
    | none => false
  | .tree t =>
    match substL0State sp st v val with
    | some st' => checkL0Tree sp narTbl st' lmask t
    | none => false

def checkL0ShortTree (sp : L0Spec) (narTbl : BinMap NState) (st : List SFrag) (lmask : ℕ)
    (v : Fin 4) (isPref : Bool) (p : List Bool) : L0ShortTree → Bool
  | .pruneF => decide (p.length < sp.L) && !sp.shortTrie.mem p
  | .pruneL fi gi =>
    isPref &&
    match st[fi]? with
    | some f =>
      match getLeftCtx f v gi with
      | some lc => !inGF sp (lc ++ p)
      | none => false
    | none => false
  | .pruneR fi gi =>
    !isPref &&
    match st[fi]? with
    | some f =>
      match getRightCtx f v gi with
      | some rc => !inGF sp (p ++ rc)
      | none => false
    | none => false
  | .leaf here =>
    decide (p.length + 1 == sp.L) && checkL0HereWit sp narTbl st lmask v p here
  | .node here c0 c1 =>
    let okHere := match here with
      | none => p.isEmpty
      | some hw => checkL0HereWit sp narTbl st lmask v p hw
    let p0 := if isPref then p ++ [false] else false :: p
    let p1 := if isPref then p ++ [true] else true :: p
    okHere && checkL0ShortTree sp narTbl st lmask v isPref p0 c0 &&
      checkL0ShortTree sp narTbl st lmask v isPref p1 c1

def checkL0Tree (sp : L0Spec) (narTbl : BinMap NState) (st : List SFrag) (lmask : ℕ) :
    L0Tree → Bool
  | .desub dt => checkL0DesubTree sp narTbl st lmask {} dt
  | .freeze v isPref longT shortT =>
    hasBit4 (l0ActiveMask st) v && !hasBit4 lmask v &&
    checkL0Tree sp narTbl st (setBit4 lmask v) longT &&
    checkL0ShortTree sp narTbl st lmask v isPref [] shortT
end

private theorem evalSBody_mem_factor (h : Fin 4 → List Bool) :
    ∀ (vs : List (Fin 4)) (gs : List (List Bool)),
      gs.length + 1 = vs.length → ∀ v ∈ vs, IsFactor (h v) (evalSBody h vs gs) := by
  intro vs
  induction vs with
  | nil => intro _ _ _ hv; cases hv
  | cons u rest ih =>
    intro gs hlen v hv
    cases rest with
    | nil =>
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨[], [], by simp [evalSBody]⟩
      · cases hv'
    | cons u2 us =>
      cases gs with
      | nil => simp at hlen
      | cons g gs' =>
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨[], g ++ evalSBody h (u2 :: us) gs', by simp [evalSBody]⟩
        · rcases ih gs' (by simp at hlen ⊢; omega) v hv' with ⟨p, s, hp⟩
          exact ⟨h u ++ g ++ p, s, by simp [evalSBody, ← hp, List.append_assoc]⟩

private theorem var_isFactorInf_g_of_active {g : Fin 3 → List Bool} {hg : ∀ a, g a ≠ []}
    {h : Fin 4 → List Bool} {st : List SFrag} {v : Fin 4}
    (hwf : ∀ f ∈ st, f.gaps.length + 1 = f.vars.length)
    (hact : hasBit4 (l0ActiveMask st) v = true)
    (hfrags : ∀ f ∈ st, SatL0Frag g hg h f) :
    IsFactorInf (h v) (applyMorphInf g hg nar) := by
  rcases (hasBit4_l0ActiveMask st v).mp hact with ⟨f, hf, hv⟩
  have h1 := evalSBody_mem_factor h f.vars f.gaps (hwf f hf) v hv
  rcases h1 with ⟨p, s, hp⟩
  have hsat := hfrags f hf
  refine isFactorInf_of_isFactor ⟨f.l ++ p, s ++ f.r, ?_⟩ hsat
  rw [hp]; simp [List.append_assoc]

private theorem getLeftCtx_factor_g {g : Fin 3 → List Bool} {hg : ∀ a, g a ≠ []}
    {h : Fin 4 → List Bool} {f : SFrag} {v : Fin 4} {gi : ℕ} {lc p : List Bool}
    (hsat : SatL0Frag g hg h f) (hctx : getLeftCtx f v gi = some lc) (hp : p <+: h v) :
    IsFactorInf (lc ++ p) (applyMorphInf g hg nar) := by
  unfold getLeftCtx at hctx
  by_cases h0 : gi = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte] at hctx
    cases hvs : f.vars with
    | nil => rw [hvs] at hctx; simp at hctx
    | cons v0 vs' =>
      rw [hvs] at hctx; simp only [List.head?_cons] at hctx
      by_cases hv : v0 = v
      · subst hv
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx; subst hctx
        rcases evalSBody_head_split h (v := v0) (vs := vs') (gs := f.gaps) with ⟨bsuf, hbsuf⟩
        rcases hp with ⟨pt, hpt⟩
        apply isFactorInf_of_isFactor _ hsat
        refine ⟨[], pt ++ bsuf ++ f.r, ?_⟩
        rw [hvs, hbsuf, ← hpt]; simp [List.append_assoc]
      · simp [beq_false_of_ne hv] at hctx
  · have hb0 : (gi == 0) = false := beq_false_of_ne h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hctx
    by_cases hlen : f.gaps.length + 1 = f.vars.length
    · simp only [hlen, beq_self_eq_true, decide_true, ↓reduceIte] at hctx
      cases hw : f.vars[gi - 1 + 1]? with
      | none => simp [hw] at hctx
      | some w =>
        cases hgg : f.gaps[gi - 1]? with
        | none => simp [hw, hgg] at hctx
        | some gap =>
          simp only [hw, hgg] at hctx
          by_cases hwv : w = v
          · subst hwv
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx; subst hctx
            have hq_lt : gi - 1 < f.vars.length := by
              have := (List.getElem?_eq_some_iff.mp hgg).1; omega
            have hu : f.vars[gi - 1]? = some f.vars[gi - 1] := List.getElem?_eq_getElem hq_lt
            rcases evalSBody_gap_split h f.vars f.gaps (gi - 1) f.vars[gi - 1] w gap hlen hu hw hgg with
              ⟨bpref, bsuf, hsp⟩
            rcases hp with ⟨pt, hpt⟩
            apply isFactorInf_of_isFactor _ hsat
            refine ⟨f.l ++ bpref ++ h f.vars[gi - 1], pt ++ bsuf ++ f.r, ?_⟩
            rw [hsp, ← hpt]; simp [List.append_assoc]
          · simp [beq_false_of_ne hwv] at hctx
    · simp [beq_false_of_ne hlen] at hctx

private theorem getRightCtx_factor_g {g : Fin 3 → List Bool} {hg : ∀ a, g a ≠ []}
    {h : Fin 4 → List Bool} {f : SFrag} {v : Fin 4} {gi : ℕ} {rc p : List Bool}
    (hsat : SatL0Frag g hg h f) (hctx : getRightCtx f v gi = some rc) (hp : p <:+ h v) :
    IsFactorInf (p ++ rc) (applyMorphInf g hg nar) := by
  unfold getRightCtx at hctx
  by_cases h0 : gi = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte] at hctx
    by_cases hlen : f.gaps.length + 1 = f.vars.length
    · simp only [hlen, beq_self_eq_true, decide_true, ↓reduceIte] at hctx
      cases hlt : f.vars.getLast? with
      | none => simp [hlt] at hctx
      | some vk =>
        simp only [hlt] at hctx
        by_cases hkv : vk = v
        · subst hkv
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx; subst hctx
          rcases evalSBody_last_split h f.vars f.gaps vk hlen hlt with ⟨bpref, hbpref⟩
          rcases hp with ⟨pl, hpl⟩
          apply isFactorInf_of_isFactor _ hsat
          refine ⟨f.l ++ bpref ++ pl, [], ?_⟩
          rw [hbpref, ← hpl]; simp [List.append_assoc]
        · simp [beq_false_of_ne hkv] at hctx
    · simp [beq_false_of_ne hlen] at hctx
  · have hb0 : (gi == 0) = false := beq_false_of_ne h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hctx
    by_cases hlen : f.gaps.length + 1 = f.vars.length
    · simp only [hlen, beq_self_eq_true, decide_true, ↓reduceIte] at hctx
      cases hu : f.vars[gi - 1]? with
      | none => simp [hu] at hctx
      | some u =>
        cases hgg : f.gaps[gi - 1]? with
        | none => simp [hu, hgg] at hctx
        | some gap =>
          simp only [hu, hgg] at hctx
          by_cases huv : u = v
          · subst huv
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hctx; subst hctx
            have hq_lt : gi - 1 + 1 < f.vars.length := by
              have := (List.getElem?_eq_some_iff.mp hgg).1; omega
            have hw : f.vars[gi - 1 + 1]? = some f.vars[gi - 1 + 1] := List.getElem?_eq_getElem hq_lt
            rcases evalSBody_gap_split h f.vars f.gaps (gi - 1) u f.vars[gi - 1 + 1] gap hlen hu hw hgg with
              ⟨bpref, bsuf, hsp⟩
            rcases hp with ⟨pl, hpl⟩
            apply isFactorInf_of_isFactor _ hsat
            refine ⟨f.l ++ bpref ++ pl, h f.vars[gi - 1 + 1] ++ bsuf ++ f.r, ?_⟩
            rw [hsp, ← hpl]; simp [List.append_assoc]
          · simp [beq_false_of_ne huv] at hctx
    · simp [beq_false_of_ne hlen] at hctx

mutual
theorem checkL0HereWit_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {narTbl : BinMap NState} {h : Fin 4 → List Bool}
    (hne : ∀ u, h u ≠ [])
    (htbl : ∀ idx tgt, narTbl.get idx = some tgt → ∀ μ : ℕ, ¬ SatNState tgt μ) :
    ∀ (hw : L0HereWit) (st : List SFrag) (lmask : ℕ) (v : Fin 4) (val : List Bool),
      (∀ f ∈ st, f.gaps.length + 1 = f.vars.length) →
      (∀ u : Fin 4, hasBit4 lmask u = true →
        IsFactorInf (h u) (applyMorphInf sp.g pf.hg_ne nar) ∧ sp.L ≤ (h u).length) →
      h v = val →
      (∀ f ∈ st, SatL0Frag sp.g pf.hg_ne h f) →
      checkL0HereWit sp narTbl st lmask v val hw = true → False
  | .deadFrag fi, st, _, v, val, _, _, hvar, hfrags, hchk => by
    unfold checkL0HereWit at hchk
    cases hf : st[fi]? with
    | none => simp [hf] at hchk
    | some f =>
      simp only [hf, Option.isNone_iff_eq_none] at hchk
      have hs := substL0Frag_sound pf hvar (hfrags f (List.mem_of_getElem? hf))
      rw [hchk] at hs; exact hs
  | .tree t, st, lmask, v, val, hwf, hlm, hvar, hfrags, hchk => by
    unfold checkL0HereWit at hchk
    rcases substL0State_sound pf hvar hwf hfrags with ⟨st', hsub, hwf', hsat'⟩
    rw [hsub] at hchk
    exact checkL0Tree_sound pf hne htbl t st' lmask hwf' hlm hsat' hchk

theorem checkL0ShortTree_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {narTbl : BinMap NState} {h : Fin 4 → List Bool}
    (hne : ∀ u, h u ≠ [])
    (htbl : ∀ idx tgt, narTbl.get idx = some tgt → ∀ μ : ℕ, ¬ SatNState tgt μ) :
    ∀ (t : L0ShortTree) (st : List SFrag) (lmask : ℕ) (v : Fin 4) (isPref : Bool) (p : List Bool),
      (∀ f ∈ st, f.gaps.length + 1 = f.vars.length) →
      (∀ u : Fin 4, hasBit4 lmask u = true →
        IsFactorInf (h u) (applyMorphInf sp.g pf.hg_ne nar) ∧ sp.L ≤ (h u).length) →
      hasBit4 (l0ActiveMask st) v = true →
      (h v).length < sp.L →
      (if isPref then p <+: h v else p <:+ h v) →
      (∀ f ∈ st, SatL0Frag sp.g pf.hg_ne h f) →
      checkL0ShortTree sp narTbl st lmask v isPref p t = true → False
  | .pruneF, st, _, v, isPref, p, hwf, _, hact, _, hp, hfrags, hchk => by
    simp only [checkL0ShortTree, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    have hv_fac := var_isFactorInf_g_of_active hwf hact hfrags
    have hp_fac : IsFactorInf p (applyMorphInf sp.g pf.hg_ne nar) := by
      cases isPref with
      | true =>
        simp only [↓reduceIte] at hp; rcases hp with ⟨s, hs⟩
        exact isFactorInf_of_isFactor ⟨[], s, by simpa using hs.symm⟩ hv_fac
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨pr, hpr⟩
        exact isFactorInf_of_isFactor ⟨pr, [], by simpa using hpr.symm⟩ hv_fac
    have hmem := pf.hshort_trie hchk.1 hp_fac
    rw [hmem] at hchk; cases hchk.2
  | .pruneL fi gi, st, _, v, isPref, p, _, _, _, _, hp, hfrags, hchk => by
    unfold checkL0ShortTree at hchk
    cases isPref with
    | false => simp at hchk
    | true =>
      simp only [Bool.true_and] at hchk
      simp only [↓reduceIte] at hp
      cases hf : st[fi]? with
      | none => simp [hf] at hchk
      | some f =>
        simp only [hf] at hchk
        cases hctx : getLeftCtx f v gi with
        | none => simp [hctx] at hchk
        | some lc =>
          simp only [hctx, Bool.not_eq_true'] at hchk
          have hfac := getLeftCtx_factor_g (hfrags f (List.mem_of_getElem? hf)) hctx hp
          have hin := isFactorInf_g_imp_inGF pf hfac
          rw [hin] at hchk; cases hchk
  | .pruneR fi gi, st, _, v, isPref, p, _, _, _, _, hp, hfrags, hchk => by
    unfold checkL0ShortTree at hchk
    cases isPref with
    | true => simp at hchk
    | false =>
      simp only [Bool.not_false, Bool.true_and] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      cases hf : st[fi]? with
      | none => simp [hf] at hchk
      | some f =>
        simp only [hf] at hchk
        cases hctx : getRightCtx f v gi with
        | none => simp [hctx] at hchk
        | some rc =>
          simp only [hctx, Bool.not_eq_true'] at hchk
          have hfac := getRightCtx_factor_g (hfrags f (List.mem_of_getElem? hf)) hctx hp
          have hin := isFactorInf_g_imp_inGF pf hfac
          rw [hin] at hchk; cases hchk
  | .leaf here, st, lmask, v, isPref, p, hwf, hlm, _, hshort, hp, hfrags, hchk => by
    simp only [checkL0ShortTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    have hpeq : h v = p := by
      cases isPref with
      | true =>
        simp only [↓reduceIte] at hp; rcases hp with ⟨s, hs⟩
        have hs0 : s.length = 0 := by have := congrArg List.length hs; simp at this; omega
        have hsn : s = [] := List.eq_nil_of_length_eq_zero hs0
        subst hsn; simpa using hs.symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨pr, hpr⟩
        have hp0 : pr.length = 0 := by have := congrArg List.length hpr; simp at this; omega
        have hpn : pr = [] := List.eq_nil_of_length_eq_zero hp0
        subst hpn; simpa using hpr.symm
    exact checkL0HereWit_sound pf hne htbl here st lmask v p hwf hlm hpeq hfrags hchk.2
  | .node here c0 c1, st, lmask, v, isPref, p, hwf, hlm, hact, hshort, hp, hfrags, hchk => by
    unfold checkL0ShortTree at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hokHere, hc0⟩, hc1⟩
    by_cases hpeq : h v = p
    · cases here with
      | none =>
        have hnil : p = [] := List.isEmpty_iff.mp hokHere
        rw [hnil] at hpeq
        exact hne v hpeq
      | some hw =>
        exact checkL0HereWit_sound pf hne htbl hw st lmask v p hwf hlm hpeq hfrags hokHere
    · cases isPref with
      | true =>
        simp only [↓reduceIte] at hp hc0 hc1
        rcases hp with ⟨s, hs⟩
        cases s with
        | nil => exact hpeq (by simpa using hs.symm)
        | cons b bs =>
          cases b with
          | false =>
            exact checkL0ShortTree_sound pf hne htbl c0 st lmask v true (p ++ [false]) hwf hlm hact hshort
              ⟨bs, by simpa [List.append_assoc] using hs⟩ hfrags hc0
          | true =>
            exact checkL0ShortTree_sound pf hne htbl c1 st lmask v true (p ++ [true]) hwf hlm hact hshort
              ⟨bs, by simpa [List.append_assoc] using hs⟩ hfrags hc1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp hc0 hc1
        rcases hp with ⟨pr, hpr⟩
        cases pr with
        | nil => exact hpeq (by simpa using hpr.symm)
        | cons x xs =>
          have hne_pr : (x :: xs) ≠ [] := List.cons_ne_nil x xs
          let init := (x :: xs).dropLast
          have hsp : x :: xs = init ++ [(x :: xs).getLast hne_pr] := (List.dropLast_append_getLast hne_pr).symm
          rw [hsp] at hpr
          cases hb : (x :: xs).getLast hne_pr with
          | false =>
            rw [hb] at hpr
            exact checkL0ShortTree_sound pf hne htbl c0 st lmask v false (false :: p) hwf hlm hact hshort
              ⟨init, by simpa [List.append_assoc] using hpr⟩ hfrags hc0
          | true =>
            rw [hb] at hpr
            exact checkL0ShortTree_sound pf hne htbl c1 st lmask v false (true :: p) hwf hlm hact hshort
              ⟨init, by simpa [List.append_assoc] using hpr⟩ hfrags hc1

theorem checkL0Tree_sound {sp : L0Spec} (pf : L0SpecProof sp)
    {narTbl : BinMap NState} {h : Fin 4 → List Bool}
    (hne : ∀ u, h u ≠ [])
    (htbl : ∀ idx tgt, narTbl.get idx = some tgt → ∀ μ : ℕ, ¬ SatNState tgt μ) :
    ∀ (t : L0Tree) (st : List SFrag) (lmask : ℕ),
      (∀ f ∈ st, f.gaps.length + 1 = f.vars.length) →
      (∀ u : Fin 4, hasBit4 lmask u = true →
        IsFactorInf (h u) (applyMorphInf sp.g pf.hg_ne nar) ∧ sp.L ≤ (h u).length) →
      (∀ f ∈ st, SatL0Frag sp.g pf.hg_ne h f) →
      checkL0Tree sp narTbl st lmask t = true → False
  | .desub dt, st, lmask, _, hlm, hfrags, hchk => by
    have hchoice : ∀ v : Fin 4, ∃ (si : Fin sp.gPS.length) (pi : Fin sp.gPP.length) (x' : List (Fin 3)),
        hasBit4 lmask v = true →
          x' ≠ [] ∧
          h v = sp.gPS[si.val] ++ applyMorph sp.g x' ++ sp.gPP[pi.val] ∧
          ∀ (w : List (Fin 3)) (pref suf : List Bool), ValidNar w → applyMorph sp.g w = pref ++ h v ++ suf →
            IsBoundary sp.g w (pref.length + (sp.gPS[si.val]).length) ∧
            IsBoundary sp.g w (pref.length + (sp.gPS[si.val]).length + (applyMorph sp.g x').length) := by
      intro v
      by_cases hlv : hasBit4 lmask v = true
      · rcases g_long_decomp pf (hlm v hlv).2 (hlm v hlv).1 with ⟨si, pi, x', h1, h2, h3⟩
        exact ⟨si, pi, x', fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨⟨0, pf.hgPS_ne⟩, ⟨0, pf.hgPP_ne⟩, [], fun h => absurd h hlv⟩
    choose sVal pVal h' hspec using hchoice
    have hm0 : ({} : HalfAsg).matchesL0 sVal pVal := by
      refine ⟨?_, ?_⟩
      · intro v _ h; cases v with | mk val isLt => interval_cases val <;> cases h
      · intro v _ h; cases v with | mk val isLt => interval_cases val <;> cases h
    exact checkL0DesubTree_sound pf hspec hfrags htbl dt {} hm0 hchk
  | .freeze v isPref longT shortT, st, lmask, hwf, hlm, hfrags, hchk => by
    simp only [checkL0Tree, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨hv_act, _⟩, hlongT⟩, hshortT⟩
    have hv_fac := var_isFactorInf_g_of_active hwf hv_act hfrags
    by_cases hlt : (h v).length < sp.L
    · have hp_nil : (if isPref then [] <+: h v else [] <:+ h v) := by cases isPref <;> simp
      exact checkL0ShortTree_sound pf hne htbl shortT st lmask v isPref [] hwf hlm hv_act hlt hp_nil hfrags hshortT
    · have hlm' : ∀ u : Fin 4, hasBit4 (setBit4 lmask v) u = true →
          IsFactorInf (h u) (applyMorphInf sp.g pf.hg_ne nar) ∧ sp.L ≤ (h u).length := by
        intro u hu
        simp only [hasBit4_setBit4, Bool.or_eq_true, decide_eq_true_eq] at hu
        rcases hu with hu0 | rfl
        · exact hlm u hu0
        · exact ⟨hv_fac, by omega⟩
      exact checkL0Tree_sound pf hne htbl longT st (setBit4 lmask v) hwf hlm' hfrags hlongT
end

/-- **Master Level-0 Avoidance Theorem**: reduces any 4-variable `xyx`-digraph avoidance on
`W_alpha`, `W_beta`, or `W_gamma` directly to the shared verified Narayana library `narTbl`! -/
theorem avoids_L0_of_cert {sp : L0Spec} (pf : L0SpecProof sp)
    {narTbl : BinMap NState}
    (htbl : ∀ idx st, narTbl.get idx = some st → ∀ μ : ℕ, ¬ SatNState st μ)
    {m : Mask4} {frags : List SFrag} {t : L0Tree}
    (hinit : ∀ f ∈ frags, ∃ u v : Fin 4, (maskToDigraph m).adj u v ∧
      f = ⟨[u, v, u], [[], []], [], []⟩)
    (hchk : checkL0Tree sp narTbl frags 0 t = true) :
    AvoidsDigraphInf (maskToDigraph m) (applyMorphInf sp.g pf.hg_ne nar) := by
  rintro ⟨h, hne, hadj⟩
  have hwf : ∀ f ∈ frags, f.gaps.length + 1 = f.vars.length := by
    intro f hf; rcases hinit f hf with ⟨u, v, _, rfl⟩; rfl
  have hfrags : ∀ f ∈ frags, SatL0Frag sp.g pf.hg_ne h f := by
    intro f hf
    rcases hinit f hf with ⟨u, v, huv, rfl⟩
    simp only [SatL0Frag, evalSBody, List.nil_append, List.append_nil]
    simpa [List.append_assoc] using hadj u v huv
  exact checkL0Tree_sound pf hne htbl t frags 0 hwf
    (fun u hu => by fin_cases u <;> exact absurd hu (by decide)) hfrags hchk

/-- O(1)-heartbeat structural combinators for splitting large `L0DesubTree` / `L0Tree` certificates. -/
theorem checkL0DesubChildren_cons_of {sp : L0Spec} {narTbl : BinMap NState} {st : List SFrag}
    {lmask : ℕ} {v : Fin 4} {isS : Bool} {idx : ℕ} {a : HalfAsg}
    {ch : L0DesubTree} {rest : List L0DesubTree}
    (h1 : checkL0DesubTree sp narTbl st lmask (if isS then a.setS v idx else a.setP v idx) ch = true)
    (h2 : checkL0DesubChildren sp narTbl st lmask v isS (idx + 1) a rest = true) :
    checkL0DesubChildren sp narTbl st lmask v isS idx a (ch :: rest) = true := by
  unfold checkL0DesubChildren; dsimp only; rw [h1, h2]; rfl

theorem checkL0DesubTree_branchS_of {sp : L0Spec} {narTbl : BinMap NState} {st : List SFrag}
    {lmask : ℕ} {a : HalfAsg} {v : Fin 4} {chs : List L0DesubTree}
    (hm : (hasBit4 lmask v && (chs.length == sp.gPS.length)) = true)
    (hc : checkL0DesubChildren sp narTbl st lmask v true 0 a chs = true) :
    checkL0DesubTree sp narTbl st lmask a (.branchS v chs) = true := by
  unfold checkL0DesubTree; rw [hm, hc]; rfl

theorem checkL0DesubTree_branchP_of {sp : L0Spec} {narTbl : BinMap NState} {st : List SFrag}
    {lmask : ℕ} {a : HalfAsg} {v : Fin 4} {chs : List L0DesubTree}
    (hm : (hasBit4 lmask v && (chs.length == sp.gPP.length)) = true)
    (hc : checkL0DesubChildren sp narTbl st lmask v false 0 a chs = true) :
    checkL0DesubTree sp narTbl st lmask a (.branchP v chs) = true := by
  unfold checkL0DesubTree; rw [hm, hc]; rfl

theorem checkL0Tree_desub_of {sp : L0Spec} {narTbl : BinMap NState} {st : List SFrag}
    {lmask : ℕ} {dt : L0DesubTree}
    (h : checkL0DesubTree sp narTbl st lmask {} dt = true) :
    checkL0Tree sp narTbl st lmask (.desub dt) = true := h

theorem checkL0Tree_freeze_of {sp : L0Spec} {narTbl : BinMap NState} {st : List SFrag}
    {lmask : ℕ} {v : Fin 4} {isPref : Bool} {longT : L0Tree} {shortT : L0ShortTree}
    (hv : (hasBit4 (l0ActiveMask st) v && !hasBit4 lmask v) = true)
    (hl : checkL0Tree sp narTbl st (setBit4 lmask v) longT = true)
    (hs : checkL0ShortTree sp narTbl st lmask v isPref [] shortT = true) :
    checkL0Tree sp narTbl st lmask (.freeze v isPref longT shortT) = true := by
  unfold checkL0Tree; rw [hv, hl, hs]; rfl

theorem checkL0ShortTree_node_of {sp : L0Spec} {narTbl : BinMap NState} {st : List SFrag}
    {lmask : ℕ} {v : Fin 4} {isPref : Bool} {p : List Bool} {here : Option L0HereWit}
    {c0 c1 : L0ShortTree}
    (hh : (match here with | none => p.isEmpty | some hw => checkL0HereWit sp narTbl st lmask v p hw) = true)
    (h0 : checkL0ShortTree sp narTbl st lmask v isPref (if isPref then p ++ [false] else false :: p) c0 = true)
    (h1 : checkL0ShortTree sp narTbl st lmask v isPref (if isPref then p ++ [true] else true :: p) c1 = true) :
    checkL0ShortTree sp narTbl st lmask v isPref p (.node here c0 c1) = true := by
  cases here <;> unfold checkL0ShortTree <;> dsimp only at hh ⊢ <;> rw [hh, h0, h1] <;> rfl

theorem checkL0ShortTree_leaf_of {sp : L0Spec} {narTbl : BinMap NState} {st : List SFrag}
    {lmask : ℕ} {v : Fin 4} {isPref : Bool} {p : List Bool} {here : L0HereWit}
    (hl : decide (p.length + 1 == sp.L) = true)
    (hh : checkL0HereWit sp narTbl st lmask v p here = true) :
    checkL0ShortTree sp narTbl st lmask v isPref p (.leaf here) = true := by
  unfold checkL0ShortTree; rw [hl, hh]; rfl

theorem checkL0HereWit_tree_of {sp : L0Spec} {narTbl : BinMap NState} {st st' : List SFrag}
    {lmask : ℕ} {v : Fin 4} {val : List Bool} {t : L0Tree}
    (hsub : substL0State sp st v val = some st')
    (ht : checkL0Tree sp narTbl st' lmask t = true) :
    checkL0HereWit sp narTbl st lmask v val (.tree t) = true := by
  unfold checkL0HereWit; rw [hsub]; exact ht

end Level0Bridge

/-! ### 8. Concrete Morphism Specifications & Proofs (`α`, `β`, `γ`) -/

section ConcreteL0Specs

def alphaShortTrie : BoolTrie :=
  BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty)))

def betaShortTrie : BoolTrie :=
  BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty)) (BoolTrie.empty)))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty)) (BoolTrie.empty))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty))) (BoolTrie.empty)) (BoolTrie.empty)))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty)))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty))) (BoolTrie.empty)) (BoolTrie.empty))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty))) (BoolTrie.empty)) (BoolTrie.empty)))

def gammaShortTrie : BoolTrie :=
  BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)))) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty))) (BoolTrie.empty)))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty)))) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty)) (BoolTrie.empty))) (BoolTrie.empty)))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty))) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty))) (BoolTrie.empty)))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)))) (BoolTrie.empty)) (BoolTrie.empty))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty)) (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty)) (BoolTrie.empty)))) (BoolTrie.node true (BoolTrie.node true (BoolTrie.node true (BoolTrie.empty) (BoolTrie.node true (BoolTrie.empty) (BoolTrie.empty))) (BoolTrie.empty)) (BoolTrie.empty))) (BoolTrie.empty)))

def cutAlpha : List Bool → Option (ℕ × ℕ)
  | [false, false] => some (0, 2)
  | [false, true]  => some (0, 0)
  | [true, false]  => some (1, 1)
  | [true, true]   => some (0, 2)
  | _ => none

def parseAlphaRev : List Bool → Option (List (Fin 3))
  | [] => some []
  | false :: r => (parseAlphaRev r).map (0 :: ·)
  | true :: true :: r => (parseAlphaRev r).map (1 :: ·)
  | true :: false :: r => (parseAlphaRev r).map (2 :: ·)
  | _ => none

def parseAlpha (u : List Bool) : Option (List (Fin 3)) :=
  (parseAlphaRev u.reverse).map List.reverse

private theorem parseAlphaRev_applyMorph (w : List (Fin 3)) :
    parseAlphaRev (applyMorph alpha w).reverse = some w.reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton init a ih =>
    rw [applyMorph_append, applyMorph_singleton, List.reverse_append, List.reverse_append]
    fin_cases a <;> simp [alpha, parseAlphaRev, ih]

theorem parseAlpha_applyMorph (w : List (Fin 3)) :
    parseAlpha (applyMorph alpha w) = some w := by
  simp [parseAlpha, parseAlphaRev_applyMorph]

private theorem parseAlphaRev_sound {u : List Bool} {w : List (Fin 3)}
    (h : parseAlphaRev u = some w) : (applyMorph alpha w.reverse).reverse = u := by
  fun_induction parseAlphaRev u generalizing w with
  | case1 => cases h; rfl
  | case2 r ih =>
    cases hr : parseAlphaRev r with
    | none => rw [hr] at h; cases h
    | some w' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_append, alpha, ih hr]
  | case3 r ih =>
    cases hr : parseAlphaRev r with
    | none => rw [hr] at h; cases h
    | some w' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_append, alpha, ih hr]
  | case4 r ih =>
    cases hr : parseAlphaRev r with
    | none => rw [hr] at h; cases h
    | some w' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_append, alpha, ih hr]
  | case5 => cases h

theorem parseAlpha_sound {u : List Bool} {w : List (Fin 3)}
    (h : parseAlpha u = some w) : applyMorph alpha w = u := by
  unfold parseAlpha at h
  cases hr : parseAlphaRev u.reverse with
  | none => rw [hr] at h; cases h
  | some wr =>
    simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
    have hs := parseAlphaRev_sound hr
    have hr2 := congrArg List.reverse hs
    simpa using hr2

def alphaSpec : L0Spec where
  g := alpha
  gMin := 1
  mSync := 2
  L := 4
  maxCL := 1
  minCR := 0
  gPS := [[], [true]]
  gPP := [[], [false], [false, true]]
  cutG := cutAlpha
  parseG := parseAlpha
  shortTrie := alphaShortTrie

def cutBeta : List Bool → Option (ℕ × ℕ)
  | [false, false, true]  => some (1, 1)
  | [false, true, false]  => some (0, 2)
  | [false, true, true]   => some (0, 0)
  | [true, false, false]  => some (2, 2)
  | [true, false, true]   => some (1, 3)
  | [true, true, false]   => some (3, 3)
  | _ => none

def parseBeta : List Bool → Option (List (Fin 3))
  | [] => some []
  | [false] => some [1]
  | [false, true] => some [0]
  | false :: false :: r => (parseBeta (false :: r)).map (1 :: ·)
  | false :: true :: false :: r => (parseBeta (false :: r)).map (0 :: ·)
  | false :: true :: true :: false :: r => (parseBeta r).map (2 :: ·)
  | _ => none

private theorem applyMorph_beta_head_false {a : Fin 3} {rest : List (Fin 3)} :
    ∃ t, applyMorph beta (a :: rest) = false :: t := by
  cases a with | mk val isLt => interval_cases val <;> exact ⟨_, rfl⟩

theorem parseBeta_applyMorph (w : List (Fin 3)) :
    parseBeta (applyMorph beta w) = some w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => cases a with | mk val isLt => interval_cases val <;> rfl
    | cons b bs =>
      rcases applyMorph_beta_head_false (a := b) (rest := bs) with ⟨t, ht⟩
      rw [applyMorph_cons, ht]
      cases a with
      | mk val isLt =>
        interval_cases val
        · change (parseBeta (false :: t)).map (0 :: ·) = some (0 :: b :: bs)
          rw [← ht, ih]; rfl
        · change (parseBeta (false :: t)).map (1 :: ·) = some (1 :: b :: bs)
          rw [← ht, ih]; rfl
        · change (parseBeta (false :: t)).map (2 :: ·) = some (2 :: b :: bs)
          rw [← ht, ih]; rfl

theorem parseBeta_sound {u : List Bool} {w : List (Fin 3)}
    (h : parseBeta u = some w) : applyMorph beta w = u := by
  fun_induction parseBeta u generalizing w with
  | case1 => cases h; rfl
  | case2 => cases h; rfl
  | case3 => cases h; rfl
  | case4 r ih =>
    cases hr : parseBeta (false :: r) with
    | none => rw [hr] at h; cases h
    | some w' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_cons, beta, ih hr]
  | case5 r ih =>
    cases hr : parseBeta (false :: r) with
    | none => rw [hr] at h; cases h
    | some w' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_cons, beta, ih hr]
  | case6 r ih =>
    cases hr : parseBeta r with
    | none => rw [hr] at h; cases h
    | some w' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_cons, beta, ih hr]
  | case7 => cases h

def betaSpec : L0Spec where
  g := beta
  gMin := 1
  mSync := 3
  L := 7
  maxCL := 3
  minCR := 0
  gPS := [[], [false], [true], [true, false], [true, true, false]]
  gPP := [[], [false], [false, true], [false, true, true]]
  cutG := cutBeta
  parseG := parseBeta
  shortTrie := betaShortTrie

def cutGamma : List Bool → Option (ℕ × ℕ)
  | [false, false, true, false] => some (3, 3)
  | [false, false, true, true]  => some (3, 3)
  | [false, true, false, false] => some (2, 2)
  | [false, true, true, false]  => some (2, 2)
  | [true, false, false, true]  => some (4, 4)
  | [true, false, true, false]  => some (0, 3)
  | [true, true, false, false]  => some (1, 1)
  | [true, true, false, true]   => some (1, 4)
  | _ => none

def parseGamma : List Bool → Option (List (Fin 3))
  | [] => some []
  | false :: false :: true :: r => (parseGamma r).map (0 :: ·)
  | true :: false :: false :: true :: r => (parseGamma r).map (1 :: ·)
  | true :: false :: true :: r => (parseGamma r).map (2 :: ·)
  | _ => none

theorem parseGamma_applyMorph (w : List (Fin 3)) :
    parseGamma (applyMorph gamma w) = some w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    fin_cases a <;> simp [applyMorph_cons, gamma, parseGamma, ih]

theorem parseGamma_sound {u : List Bool} {w : List (Fin 3)}
    (h : parseGamma u = some w) : applyMorph gamma w = u := by
  fun_induction parseGamma u generalizing w with
  | case1 => cases h; rfl
  | case2 r ih =>
    cases hr : parseGamma r with
    | none => rw [hr] at h; cases h
    | some w' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_cons, gamma, ih hr]
  | case3 r ih =>
    cases hr : parseGamma r with
    | none => rw [hr] at h; cases h
    | some w' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_cons, gamma, ih hr]
  | case4 r ih =>
    cases hr : parseGamma r with
    | none => rw [hr] at h; cases h
    | some w' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
      simp [applyMorph_cons, gamma, ih hr]
  | case5 => cases h

def gammaSpec : L0Spec where
  g := gamma
  gMin := 3
  mSync := 4
  L := 8
  maxCL := 4
  minCR := 1
  gPS := [[], [false, false, true], [false, true], [true], [true, false, false, true]]
  gPP := [[], [false], [false, false], [true], [true, false], [true, false, false]]
  cutG := cutGamma
  parseG := parseGamma
  shortTrie := gammaShortTrie

theorem alphaSpec_sync_ok : checkSyncG alphaSpec = true := rfl
theorem alphaSpec_short_ok : checkShortTrieG alphaSpec 3 = true := rfl

theorem alphaSpecProof : L0SpecProof alphaSpec where
  hg_min := by intro a; fin_cases a <;> decide
  hg_pos := by decide
  hms_pos := by decide
  hm_le_L := by decide
  hgPS_ne := by decide
  hgPP_ne := by decide
  hL_gt := by decide
  hmaxCL := by decide
  hminCR := by decide
  hshort_trie := hshort_trie_of_decide
    (by intro a; fin_cases a <;> decide) (by decide) (by decide) (by decide) alphaSpec_short_ok
  hsync := g_sync_window_of_decide
    (by intro a; fin_cases a <;> decide) (by decide) (by decide) alphaSpec_sync_ok
  hparse_apply := parseAlpha_applyMorph
  hparse_sound := parseAlpha_sound

theorem betaSpec_sync_ok : checkSyncG betaSpec = true := rfl

private theorem betaSpec_short_le4_ok : checkShortTrieG betaSpec 4 = true := rfl
private theorem betaSpec_short_eq5_ok : (allNarWordsEq 5).all (checkAllFactorsInShortTrie betaSpec) = true := rfl
private theorem betaSpec_short_eq6_ok : (allNarWordsEq 6).all (checkAllFactorsInShortTrie betaSpec) = true := rfl

theorem betaSpec_short_ok : checkShortTrieG betaSpec 6 = true := by
  unfold checkShortTrieG
  rw [allNarWordsLe, List.all_append, allNarWordsLe, List.all_append]
  change checkShortTrieG betaSpec 4 && (allNarWordsEq 5).all (checkAllFactorsInShortTrie betaSpec) &&
    (allNarWordsEq 6).all (checkAllFactorsInShortTrie betaSpec) = true
  rw [betaSpec_short_le4_ok, betaSpec_short_eq5_ok, betaSpec_short_eq6_ok]
  rfl

theorem betaSpecProof : L0SpecProof betaSpec where
  hg_min := by intro a; fin_cases a <;> decide
  hg_pos := by decide
  hms_pos := by decide
  hm_le_L := by decide
  hgPS_ne := by decide
  hgPP_ne := by decide
  hL_gt := by decide
  hmaxCL := by decide
  hminCR := by decide
  hshort_trie := hshort_trie_of_decide
    (by intro a; fin_cases a <;> decide) (by decide) (by decide) (by decide) betaSpec_short_ok
  hsync := g_sync_window_of_decide
    (by intro a; fin_cases a <;> decide) (by decide) (by decide) betaSpec_sync_ok
  hparse_apply := parseBeta_applyMorph
  hparse_sound := parseBeta_sound

theorem gammaSpec_sync_ok : checkSyncG gammaSpec = true := rfl
theorem gammaSpec_short_ok : checkShortTrieG gammaSpec 3 = true := rfl

theorem gammaSpecProof : L0SpecProof gammaSpec where
  hg_min := by intro a; fin_cases a <;> decide
  hg_pos := by decide
  hms_pos := by decide
  hm_le_L := by decide
  hgPS_ne := by decide
  hgPP_ne := by decide
  hL_gt := by decide
  hmaxCL := by decide
  hminCR := by decide
  hshort_trie := hshort_trie_of_decide
    (by intro a; fin_cases a <;> decide) (by decide) (by decide) (by decide) gammaSpec_short_ok
  hsync := g_sync_window_of_decide
    (by intro a; fin_cases a <;> decide) (by decide) (by decide) gammaSpec_sync_ok
  hparse_apply := parseGamma_applyMorph
  hparse_sound := parseGamma_sound

end ConcreteL0Specs

end XYXAvoid
