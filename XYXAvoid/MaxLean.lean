/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.FewestFragments
public import XYXAvoid.MaxLeanPairS1G5
public import XYXAvoid.MaxLeanPairG2G5
public import XYXAvoid.MaxLeanPairG3G5
public import XYXAvoid.MaxLeanPairG5S10
public import XYXAvoid.MaxLeanPairG3S10
public import XYXAvoid.MaxLeanPairG4S10
public import XYXAvoid.MaxLeanPairG2S10
public import XYXAvoid.MaxLeanSigmaS10
public import XYXAvoid.MaxLeanNarAlpha
public import XYXAvoid.MaxLeanNarBeta
public import XYXAvoid.MaxLeanNarGamma

import Mathlib.Tactic

/-!
# Unconditional Pure-Kernel Classification of 4-Variable `xyx`-Formulas

This module assembles all pure-kernel Lean 4 certificates in `XYXAvoid` to discharge
every hypothesis of the 4-variable `xyx`-formula classification unconditionally
(`0 sorry`, `0 native_decide`, `0` custom axioms, `0` external certificates):

1. **Five Maximal Unavoidable Digraphs (`five_maximal_unavoidable`)**:
   - `M1_not_avoidable2` .. `M5_not_avoidable2` via prefix-tree refutations.
   - Plugged into `r10_2_1_le8_unavoidable` to obtain unconditional
     `r10_2_1_le8_unavoidable_uncond` ("Eight do not").
2. **Minimum Fragments = 9 (`min_avoidable_fragments_eq_9`)**:
   - `W_sigma_avoids_S1` (plus `W_alpha_avoids_S1`, `W_gamma_avoids_S1`, `W_sigma_avoids_S10`)
     gives `S1_avoidable2` ("Nine suffice") alongside `r10_2_1_le8_unavoidable_uncond`.
3. **Seven Minimal 2-Avoidable Digraphs (`seven_minimal_2avoidable`)**:
   - All 11 Narayana certificates (`W_alpha` avoids `{S1,G2,G3,G4,G6}`, `W_beta` avoids `{G4,G5,G6}`,
     `W_gamma` avoids `{S1,G6,S10}`) via the shared pure-kernel Narayana descent library.
   - Plugged with `five_maximal_unavoidable` into `r16_1_1_classification` to obtain the
     unconditional classification `r16_1_1_classification_uncond` and exact `12 / 205` partition
     of the `217` non-empty `S_4` isomorphism classes (`card_avoidable2_classes_4`,
     `card_unavoidable2_classes_4`, `card_avoidable2_9_arcs_4`).
4. **Joint Avoidance & Complete Compatibility Graph**:
   - `joint7_unavoidable`: no single infinite binary word avoids all 7 minimal classes.
   - `W_alpha_beta_gamma_cover_min7` & `three_words_cover_min7`: 3 words suffice.
   - `no_two_words_cover_min7`: 2 words never suffice (via pairwise-incompatible `{G2, G5, S10}`).
   - `min7PairCompatible_iff`: exact classification of all `21` unordered pairs of `min7Graph`
     (`14` compatible covered by the 3 cliques, `7` incompatible proved unavoidable).
-/

@[expose] public section

namespace XYXAvoid

section UnconditionalClassification

/-- `G2` (9 arcs) is 2-avoidable (witnessed by `W_alpha`). -/
theorem G2_avoidable2 : Avoidable2 G2_graph :=
  ⟨W_alpha, W_alpha_avoids_G2⟩

/-- `G3` (9 arcs) is 2-avoidable (witnessed by `W_alpha`). -/
theorem G3_avoidable2 : Avoidable2 G3_graph :=
  ⟨W_alpha, W_alpha_avoids_G3⟩

/-- `G4` (9 arcs) is 2-avoidable (witnessed by `W_alpha` and `W_beta`). -/
theorem G4_avoidable2 : Avoidable2 G4_graph :=
  ⟨W_alpha, W_alpha_avoids_G4⟩

/-- `G5` (9 arcs) is 2-avoidable (witnessed by `W_beta`). -/
theorem G5_avoidable2 : Avoidable2 G5_graph :=
  ⟨W_beta, W_beta_avoids_G5⟩

/-- `G6` (9 arcs) is 2-avoidable (witnessed by `W_alpha`, `W_beta`, and `W_gamma`). -/
theorem G6_avoidable2 : Avoidable2 G6_graph :=
  ⟨W_alpha, W_alpha_avoids_G6⟩

/-- `S10` (10 arcs) is 2-avoidable (witnessed by `W_sigma` and `W_gamma`). -/
theorem S10_avoidable2 : Avoidable2 S10_graph :=
  ⟨W_gamma, W_gamma_avoids_S10⟩

/-- All 7 minimal 4-vertex digraphs (`S1, G2, G3, G4, G5, G6, S10`) are unconditionally 2-avoidable. -/
theorem seven_minimal_2avoidable : ∀ i : Fin 7, Avoidable2 (min7Graph i) := by
  intro i
  fin_cases i
  · exact S1_avoidable2
  · exact G2_avoidable2
  · exact G3_avoidable2
  · exact G4_avoidable2
  · exact G5_avoidable2
  · exact G6_avoidable2
  · exact S10_avoidable2

/-- **Unconditional R16-1-1 Complete 4-Variable Classification Theorem**:
a loopless 4-vertex digraph `G` is 2-avoidable if and only if at least one of the 7 minimal
digraphs `S1, G2, G3, G4, G5, G6, S10` embeds into `G`. -/
theorem r16_1_1_classification_uncond (G : LooplessDigraph (Fin 4)) :
    Avoidable2 G ↔ ∃ i : Fin 7, Nonempty (DigraphEmb (min7Graph i) G) :=
  r16_1_1_classification seven_minimal_2avoidable five_maximal_unavoidable G

/-- Mask-level characterization: `maskToDigraph m` is 2-avoidable iff `m` lies above `min7`. -/
theorem avoidable2_mask_iff (m : Mask4) :
    Avoidable2 (maskToDigraph m) ↔ isAboveMin7 m := by
  rw [r16_1_1_classification_uncond]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (embedsMask_iff_nonempty_emb (min7Masks i) m).mpr hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (embedsMask_iff_nonempty_emb (min7Masks i) m).mp hi⟩

/-- **Unconditional Exact Count of 2-Avoidable Classes (`12` of `217`)**. -/
theorem card_avoidable2_classes_4 :
    letI := Classical.decPred (fun c : Mask4 => Avoidable2 (maskToDigraph c))
    (nonemptyClasses4.filter (fun c => Avoidable2 (maskToDigraph c))).card = 12 := by
  classical
  have heq : nonemptyClasses4.filter (fun c => Avoidable2 (maskToDigraph c)) = avoidableClasses4 := by
    ext c
    simp only [avoidableClasses4, Finset.mem_filter, avoidable2_mask_iff]
  rw [heq]
  exact card_avoidable_classes

/-- **Unconditional Exact Count of Unavoidable Classes (`205` of `217`)**. -/
theorem card_unavoidable2_classes_4 :
    letI := Classical.decPred (fun c : Mask4 => ¬ Avoidable2 (maskToDigraph c))
    (nonemptyClasses4.filter (fun c => ¬ Avoidable2 (maskToDigraph c))).card = 205 := by
  refine Eq.trans (congrArg Finset.card ?_) card_unavoidable_classes
  ext c
  simp only [unavoidableClasses4, Finset.mem_filter, avoidable2_mask_iff]

/-- **Unconditional Exact Count of 9-Arc 2-Avoidable Classes (`6`)**. -/
theorem card_avoidable2_9_arcs_4 :
    letI := Classical.decPred (fun c : Mask4 => arcCount c.val = 9 ∧ Avoidable2 (maskToDigraph c))
    (nonemptyClasses4.filter (fun c => arcCount c.val = 9 ∧ Avoidable2 (maskToDigraph c))).card = 6 := by
  refine Eq.trans (congrArg Finset.card ?_) card_avoidable_9_arcs
  ext c
  simp only [avoidableClasses4, Finset.mem_filter, avoidable2_mask_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩

/-! ### Joint Avoidance & Complete Pairwise Compatibility Graph on `min7Graph` -/

/-- No single infinite binary word avoids all 7 minimal 2-avoidable 4-variable digraphs. -/
theorem joint7_unavoidable :
    ∀ W : ℕ → Bool, ∃ i : Fin 7, OccursDigraphInf (min7Graph i) W := by
  intro W
  rcases pair_G2_G5_unavoidable W with h2 | h5
  · exact ⟨1, h2⟩
  · exact ⟨4, h5⟩

/-- The three Narayana morphic words `W_alpha, W_beta, W_gamma` cover all 7 minimal classes. -/
theorem W_alpha_beta_gamma_cover_min7 :
    ∀ i : Fin 7,
      AvoidsDigraphInf (min7Graph i) W_alpha ∨
      AvoidsDigraphInf (min7Graph i) W_beta ∨
      AvoidsDigraphInf (min7Graph i) W_gamma := by
  intro i
  fin_cases i
  · exact Or.inl W_alpha_avoids_S1
  · exact Or.inl W_alpha_avoids_G2
  · exact Or.inl W_alpha_avoids_G3
  · exact Or.inl W_alpha_avoids_G4
  · exact Or.inr (Or.inl W_beta_avoids_G5)
  · exact Or.inl W_alpha_avoids_G6
  · exact Or.inr (Or.inr W_gamma_avoids_S10)

/-- Three infinite binary words suffice to cover all 7 minimal 2-avoidable classes. -/
theorem three_words_cover_min7 :
    ∃ W₁ W₂ W₃ : ℕ → Bool, ∀ i : Fin 7,
      AvoidsDigraphInf (min7Graph i) W₁ ∨
      AvoidsDigraphInf (min7Graph i) W₂ ∨
      AvoidsDigraphInf (min7Graph i) W₃ :=
  ⟨W_alpha, W_beta, W_gamma, W_alpha_beta_gamma_cover_min7⟩

/-- Two infinite binary words NEVER suffice to cover all 7 minimal 2-avoidable classes
(since `{G2, G5, S10}` forms a pairwise-incompatible triangle). -/
theorem no_two_words_cover_min7 :
    ∀ W₁ W₂ : ℕ → Bool, ¬ ∀ i : Fin 7,
      AvoidsDigraphInf (min7Graph i) W₁ ∨ AvoidsDigraphInf (min7Graph i) W₂ := by
  intro W₁ W₂ hcov
  have h2 := hcov 1
  have h5 := hcov 4
  have h10 := hcov 6
  rcases h2 with h2a | h2b
  · rcases h5 with h5a | h5b
    · rcases pair_G2_G5_unavoidable W₁ with o | o
      · exact h2a o
      · exact h5a o
    · rcases h10 with h10a | h10b
      · rcases pair_G2_S10_unavoidable W₁ with o | o
        · exact h2a o
        · exact h10a o
      · rcases pair_G5_S10_unavoidable W₂ with o | o
        · exact h5b o
        · exact h10b o
  · rcases h5 with h5a | h5b
    · rcases h10 with h10a | h10b
      · rcases pair_G5_S10_unavoidable W₁ with o | o
        · exact h5a o
        · exact h10a o
      · rcases pair_G2_S10_unavoidable W₂ with o | o
        · exact h2b o
        · exact h10b o
    · rcases pair_G2_G5_unavoidable W₂ with o | o
      · exact h2b o
      · exact h5b o

/-- Two minimal classes `i, j : Fin 7` are jointly 2-avoidable (`min7PairCompatible i j`)
when a single infinite binary word avoids both. -/
def min7PairCompatible (i j : Fin 7) : Prop :=
  ∃ W : ℕ → Bool, AvoidsDigraphInf (min7Graph i) W ∧ AvoidsDigraphInf (min7Graph j) W

/-- **Complete Compatibility Graph on the 7 Minimal Classes (`14` compatible pairs covered
by the 3 maximal cliques `{S1,G2,G3,G4,G6}`, `{G4,G5,G6}`, `{S1,G6,S10}`, and `7`
incompatible pairs proved unavoidable)**. -/
theorem min7PairCompatible_iff (i j : Fin 7) :
    min7PairCompatible i j ↔
      ¬ ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
         (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
         (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
         (i = 4 ∧ j = 6) ∨ (i = 6 ∧ j = 4) ∨
         (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) ∨
         (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) ∨
         (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1)) := by
  fin_cases i <;> fin_cases j
  all_goals constructor
  all_goals try (intro ⟨W, h1, h2⟩ _; rcases pair_S1_G5_unavoidable W with o | o <;> first | exact h1 o | exact h2 o)
  all_goals try (intro ⟨W, h1, h2⟩ _; rcases pair_G2_G5_unavoidable W with o | o <;> first | exact h1 o | exact h2 o)
  all_goals try (intro ⟨W, h1, h2⟩ _; rcases pair_G3_G5_unavoidable W with o | o <;> first | exact h1 o | exact h2 o)
  all_goals try (intro ⟨W, h1, h2⟩ _; rcases pair_G5_S10_unavoidable W with o | o <;> first | exact h1 o | exact h2 o)
  all_goals try (intro ⟨W, h1, h2⟩ _; rcases pair_G3_S10_unavoidable W with o | o <;> first | exact h1 o | exact h2 o)
  all_goals try (intro ⟨W, h1, h2⟩ _; rcases pair_G4_S10_unavoidable W with o | o <;> first | exact h1 o | exact h2 o)
  all_goals try (intro ⟨W, h1, h2⟩ _; rcases pair_G2_S10_unavoidable W with o | o <;> first | exact h1 o | exact h2 o)
  all_goals try (intro h; exact absurd (by decide) h)
  all_goals try (intro _ h; exact absurd h (by decide))
  all_goals intro _
  all_goals first
    | exact ⟨W_alpha, W_alpha_avoids_S1, W_alpha_avoids_S1⟩
    | exact ⟨W_alpha, W_alpha_avoids_S1, W_alpha_avoids_G2⟩
    | exact ⟨W_alpha, W_alpha_avoids_S1, W_alpha_avoids_G3⟩
    | exact ⟨W_alpha, W_alpha_avoids_S1, W_alpha_avoids_G4⟩
    | exact ⟨W_alpha, W_alpha_avoids_S1, W_alpha_avoids_G6⟩
    | exact ⟨W_gamma, W_gamma_avoids_S1, W_gamma_avoids_S10⟩
    | exact ⟨W_alpha, W_alpha_avoids_G2, W_alpha_avoids_S1⟩
    | exact ⟨W_alpha, W_alpha_avoids_G2, W_alpha_avoids_G2⟩
    | exact ⟨W_alpha, W_alpha_avoids_G2, W_alpha_avoids_G3⟩
    | exact ⟨W_alpha, W_alpha_avoids_G2, W_alpha_avoids_G4⟩
    | exact ⟨W_alpha, W_alpha_avoids_G2, W_alpha_avoids_G6⟩
    | exact ⟨W_alpha, W_alpha_avoids_G3, W_alpha_avoids_S1⟩
    | exact ⟨W_alpha, W_alpha_avoids_G3, W_alpha_avoids_G2⟩
    | exact ⟨W_alpha, W_alpha_avoids_G3, W_alpha_avoids_G3⟩
    | exact ⟨W_alpha, W_alpha_avoids_G3, W_alpha_avoids_G4⟩
    | exact ⟨W_alpha, W_alpha_avoids_G3, W_alpha_avoids_G6⟩
    | exact ⟨W_alpha, W_alpha_avoids_G4, W_alpha_avoids_S1⟩
    | exact ⟨W_alpha, W_alpha_avoids_G4, W_alpha_avoids_G2⟩
    | exact ⟨W_alpha, W_alpha_avoids_G4, W_alpha_avoids_G3⟩
    | exact ⟨W_alpha, W_alpha_avoids_G4, W_alpha_avoids_G4⟩
    | exact ⟨W_beta,  W_beta_avoids_G4,  W_beta_avoids_G5⟩
    | exact ⟨W_alpha, W_alpha_avoids_G4, W_alpha_avoids_G6⟩
    | exact ⟨W_beta,  W_beta_avoids_G5,  W_beta_avoids_G4⟩
    | exact ⟨W_beta,  W_beta_avoids_G5,  W_beta_avoids_G5⟩
    | exact ⟨W_beta,  W_beta_avoids_G5,  W_beta_avoids_G6⟩
    | exact ⟨W_alpha, W_alpha_avoids_G6, W_alpha_avoids_S1⟩
    | exact ⟨W_alpha, W_alpha_avoids_G6, W_alpha_avoids_G2⟩
    | exact ⟨W_alpha, W_alpha_avoids_G6, W_alpha_avoids_G3⟩
    | exact ⟨W_alpha, W_alpha_avoids_G6, W_alpha_avoids_G4⟩
    | exact ⟨W_beta,  W_beta_avoids_G6,  W_beta_avoids_G5⟩
    | exact ⟨W_alpha, W_alpha_avoids_G6, W_alpha_avoids_G6⟩
    | exact ⟨W_gamma, W_gamma_avoids_G6, W_gamma_avoids_S10⟩
    | exact ⟨W_gamma, W_gamma_avoids_S10, W_gamma_avoids_S1⟩
    | exact ⟨W_gamma, W_gamma_avoids_S10, W_gamma_avoids_G6⟩
    | exact ⟨W_gamma, W_gamma_avoids_S10, W_gamma_avoids_S10⟩

end UnconditionalClassification

end XYXAvoid
