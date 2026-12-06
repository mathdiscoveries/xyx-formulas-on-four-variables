/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLean

import Mathlib.Tactic

/-!
# Unconditional Pure-Kernel Four-Variable Classification (`xyx-formulas-on-four-variables`)

Assembles 1-to-1 headline alignment bundles for all 8/8 proved main results of
`xyx-formulas-on-four-variables` unconditionally inside the pure Lean 4 kernel
(`0 sorry`, `0 native_decide`, standard 3 axioms only; excluding the open Conjecture on `F_{G_3}`):

1. `four_var_classification_uncond`: complete 4-variable classification iff embedding of `min7Graph`.
2. `four_var_le8_unavoidable_uncond`: all loopless 4-vertex digraphs with `≤ 8` arcs are unavoidable.
3. `lem_mask_dichotomy_complete`: exclusive dichotomy into above `min7` or below `max5`.
4. `lem_card_classes_complete`: exact `217` non-empty / `218` total `S_4` classes.
5. `lem_card_avoidable_complete`: exact `12` avoidable, `205` unavoidable, and `6` nine-arc
   avoidable classes (both structurally and semantically for `Avoidable2`).
6. `freeze_or_desub_soundness`: two-move lexicographic morphism-descent soundness.
7. `prop_boundary_certs_uncond`: all 5 maximal unavoidable digraphs `M1..M5` are not 2-avoidable,
   and all 11 Narayana certificates (`W_alpha`, `W_beta`, `W_gamma`) plus `W_sigma` (`S1, S10`)
   hold unconditionally.
8. `prop_joint_avoidance_uncond`: joint unavoidability of all 7 minimal classes, complete 14/7
   pairwise compatibility graph (`min7PairCompatible_iff`), 3-word cover by `{W_alpha, W_beta,
   W_gamma}`, and impossibility of any 2-word cover.
-/

@[expose] public section

namespace XYXAvoid

section FourVariables

/-- Exact partition-cardinality bundle for Lemma 5 (`lem:card-avoidable`): both the upward
closure (`avoidableClasses4`) and the semantic `Avoidable2` filter on `nonemptyClasses4` have
exact cardinalities `12` avoidable, `205` unavoidable, and `6` with `9` arcs. -/
theorem lem_card_avoidable_complete :
    avoidableClasses4.card = 12 ∧
    unavoidableClasses4.card = 205 ∧
    (avoidableClasses4.filter (fun c => arcCount c.val = 9)).card = 6 ∧
    (letI := Classical.decPred (fun c : Mask4 => Avoidable2 (maskToDigraph c))
     (nonemptyClasses4.filter (fun c => Avoidable2 (maskToDigraph c))).card = 12) ∧
    (letI := Classical.decPred (fun c : Mask4 => ¬ Avoidable2 (maskToDigraph c))
     (nonemptyClasses4.filter (fun c => ¬ Avoidable2 (maskToDigraph c))).card = 205) ∧
    (letI := Classical.decPred (fun c : Mask4 => arcCount c.val = 9 ∧ Avoidable2 (maskToDigraph c))
     (nonemptyClasses4.filter (fun c => arcCount c.val = 9 ∧ Avoidable2 (maskToDigraph c))).card = 6) :=
  ⟨card_avoidable_classes, card_unavoidable_classes, card_avoidable_9_arcs,
   card_avoidable2_classes_4, card_unavoidable2_classes_4, card_avoidable2_9_arcs_4⟩

/-- Complete unconditional boundary-certificate bundle for Proposition 7 (`prop:certificates`):
all 5 maximal digraphs `M1..M5` are not 2-avoidable, all 11 Narayana avoidance pairs for
`W_alpha, W_beta, W_gamma` hold, and `W_sigma` avoids `S1` and `S10`. -/
theorem prop_boundary_certs_uncond :
    (∀ j : Fin 5, ¬ Avoidable2 (max5Graph j)) ∧
    (AvoidsDigraphInf S1_graph W_alpha ∧ AvoidsDigraphInf G2_graph W_alpha ∧
     AvoidsDigraphInf G3_graph W_alpha ∧ AvoidsDigraphInf G4_graph W_alpha ∧
     AvoidsDigraphInf G6_graph W_alpha) ∧
    (AvoidsDigraphInf G4_graph W_beta ∧ AvoidsDigraphInf G5_graph W_beta ∧
     AvoidsDigraphInf G6_graph W_beta) ∧
    (AvoidsDigraphInf S1_graph W_gamma ∧ AvoidsDigraphInf G6_graph W_gamma ∧
     AvoidsDigraphInf S10_graph W_gamma) ∧
    (AvoidsDigraphInf S1_graph W_sigma ∧ AvoidsDigraphInf S10_graph W_sigma) :=
  ⟨five_maximal_unavoidable,
   ⟨W_alpha_avoids_S1, W_alpha_avoids_G2, W_alpha_avoids_G3, W_alpha_avoids_G4, W_alpha_avoids_G6⟩,
   ⟨W_beta_avoids_G4, W_beta_avoids_G5, W_beta_avoids_G6⟩,
   ⟨W_gamma_avoids_S1, W_gamma_avoids_G6, W_gamma_avoids_S10⟩,
   ⟨W_sigma_avoids_S1, W_sigma_avoids_S10⟩⟩

/-- Complete unconditional joint-avoidance and 3-word cover bundle for Proposition 8
(`prop:joint-avoidance`): no single infinite binary word avoids all 7 minimal classes,
the exact 21-pair compatibility graph splits into 14 compatible and 7 incompatible pairs,
`{W_alpha, W_beta, W_gamma}` covers all 7 minimal classes, and no 2 binary words suffice. -/
theorem prop_joint_avoidance_uncond :
    (∀ W : ℕ → Bool, ∃ i : Fin 7, OccursDigraphInf (min7Graph i) W) ∧
    (∀ i j : Fin 7, min7PairCompatible i j ↔
      ¬ ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
         (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
         (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
         (i = 4 ∧ j = 6) ∨ (i = 6 ∧ j = 4) ∨
         (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) ∨
         (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) ∨
         (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1))) ∧
    (∀ i : Fin 7,
      AvoidsDigraphInf (min7Graph i) W_alpha ∨
      AvoidsDigraphInf (min7Graph i) W_beta ∨
      AvoidsDigraphInf (min7Graph i) W_gamma) ∧
    (∀ W₁ W₂ : ℕ → Bool, ¬ ∀ i : Fin 7,
      AvoidsDigraphInf (min7Graph i) W₁ ∨ AvoidsDigraphInf (min7Graph i) W₂) :=
  ⟨joint7_unavoidable, min7PairCompatible_iff, W_alpha_beta_gamma_cover_min7, no_two_words_cover_min7⟩

/-- Complete coding-injectivity bundle for Narayana's word and the three binary images
`alpha`, `beta`, `gamma`. -/
theorem nar_coding_complete :
    IsSuffixCode fNar ∧ Function.Injective (applyMorph fNar) ∧
    IsSuffixCode alpha ∧ Function.Injective (applyMorph alpha) ∧
    IsPrefixCode gamma ∧ Function.Injective (applyMorph gamma) ∧
    (∀ u v : List (Fin 3), ValidNar u → ValidNar v →
      applyMorph beta u = applyMorph beta v → u = v) :=
  ⟨fNar_isSuffixCode, applyMorph_fNar_injective,
   alpha_isSuffixCode, applyMorph_alpha_injective,
   gamma_isPrefixCode, applyMorph_gamma_injective,
   fun _ _ hu hv heq => applyMorph_beta_injective_on_validNar hu hv heq⟩

end FourVariables

end XYXAvoid
