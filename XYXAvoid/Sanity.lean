/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.ChallengeBridge

import Mathlib.Tactic

/-!
# Sanity and Non-Vacuity Calibration Suite for `XYXAvoid`

Pure-kernel hypothesis-satisfiability / binder-inhabitation witnesses for all 4 quantified compared theorems and
affirmative/negative definition calibration tests for every public definition
stated in `Challenge.lean`. `Challenge.lean` itself keeps its 8 intentional
Palomar Comparator specification `sorry` placeholders, which `Solution.lean`
proves. This sanity suite and the library modules it imports, including
`XYXAvoid.ChallengeBridge`, contain zero `sorry` and use standard axioms only.
-/

@[expose] public section

namespace XYXAvoidSanity

open XYXAvoid.Challenge

/-! ### Hypothesis-Satisfiability / Binder-Inhabitation Witnesses for All 4 Quantified Compared Theorems -/

theorem four_var_classification_uncond_nonvacuous :
    ∃ (_G : LooplessDigraph (Fin 4)), True :=
  ⟨S1_graph, trivial⟩

theorem four_var_le8_unavoidable_uncond_nonvacuous :
    ∃ (m : Mask4) (_ : arcCount m.val ≤ 8), True :=
  ⟨0, by decide, trivial⟩

theorem lem_mask_dichotomy_complete_nonvacuous :
    ∃ (_m : Mask4), True :=
  ⟨0, trivial⟩

private def liftedS1.{u} : LooplessDigraph (ULift.{u} (Fin 4)) where
  adj u v := S1_graph.adj u.down v.down
  loopless u := S1_graph.loopless u.down

theorem freeze_or_desub_soundness_nonvacuous.{u_1, u_2, u_3} :
    ∃ (V : Type u_1) (α : Type u_2) (State : Type u_3)
      (_ : Fintype V) (G : LooplessDigraph V) (W : ℕ → α)
      (freeVars : State → ℕ) (Sat : State → ℕ → Prop) (Cert : Set State) (s₀ : State)
      (_ : s₀ ∈ Cert)
      (_ : ∀ (h : V → List α), (∀ (v : V), h v ≠ []) →
        (∀ (u v : V), G.adj u v → IsFactorInf (h u ++ h v ++ h u) W) → Sat s₀ (occMeasure h))
      (_ : ∀ s ∈ Cert, ∀ (μ : ℕ), Sat s μ →
        (∃ s' ∈ Cert, freeVars s' < freeVars s ∧ ∃ (μ' : ℕ), Sat s' μ') ∨
        ∃ s' ∈ Cert, freeVars s' = freeVars s ∧ ∃ μ' < μ, Sat s' μ'), True := by
  refine ⟨ULift.{u_1} (Fin 4), ULift.{u_2} Bool, ULift.{u_3} Unit, inferInstance,
    liftedS1.{u_1}, fun i => ULift.up (W_alpha i), fun _ => 0, fun _ _ => False,
    {ULift.up ()}, ULift.up (), Set.mem_singleton _, ?_, fun _ _ _ h => h.elim, trivial⟩
  intro h hne hocc
  have hav : AvoidsDigraphInf S1_graph W_alpha := prop_boundary_certs_uncond.2.1.1
  apply hav
  refine ⟨fun v => (h (ULift.up v)).map ULift.down, ?_, ?_⟩
  · intro v hnil
    exact hne (ULift.up v) (List.map_eq_nil_iff.mp hnil)
  · intro u v huv
    obtain ⟨i, hi⟩ := hocc (ULift.up u) (ULift.up v) huv
    refine ⟨i, fun j hj => ?_⟩
    have hlen : ((h (ULift.up u)).map ULift.down ++ (h (ULift.up v)).map ULift.down ++
        (h (ULift.up u)).map ULift.down).length =
        (h (ULift.up u) ++ h (ULift.up v) ++ h (ULift.up u)).length := by
      simp
    have hj' : j < (h (ULift.up u) ++ h (ULift.up v) ++ h (ULift.up u)).length := hlen ▸ hj
    have hstep := congrArg ULift.down (hi j hj')
    have hget : ((h (ULift.up u)).map ULift.down ++ (h (ULift.up v)).map ULift.down ++
        (h (ULift.up u)).map ULift.down)[j]'hj =
        ((h (ULift.up u) ++ h (ULift.up v) ++ h (ULift.up u))[j]'hj').down := by
      have hmap : (h (ULift.up u)).map ULift.down ++ (h (ULift.up v)).map ULift.down ++
          (h (ULift.up u)).map ULift.down =
          (h (ULift.up u) ++ h (ULift.up v) ++ h (ULift.up u)).map ULift.down := by
        simp [List.map_append]
      simp only [hmap, List.getElem_map]
    rw [hget]
    exact hstep

private theorem hasBit_zero_eq_false (k : Fin 12) : hasBit 0 k = false := by
  simp [hasBit]

/-! ### Affirmative and Negative Definition Calibration Tests -/

theorem prefixOf_pos : prefixOf (fun _ : ℕ => false) 2 = [false, false] := rfl
theorem prefixOf_neg : prefixOf (fun _ : ℕ => false) 2 ≠ [true] := by decide

theorem isFactorInf_pos : IsFactorInf [false] (fun _ : ℕ => false) :=
  ⟨0, fun j hj => by
    have : j = 0 := by simpa using hj
    subst this
    rfl⟩

theorem isFactorInf_neg : ¬ IsFactorInf [true] (fun _ : ℕ => false) := by
  rintro ⟨i, hi⟩
  have h0 := hi 0 (by decide)
  simp at h0

theorem looplessDigraph_pos : S1_graph.adj 0 1 := ⟨by decide, rfl⟩
theorem looplessDigraph_neg : ¬ S1_graph.adj 0 0 := S1_graph.loopless 0

theorem digraphEmb_pos : Nonempty (DigraphEmb S1_graph S1_graph) :=
  ⟨⟨Equiv.refl _, fun h => h⟩⟩

theorem digraphEmb_neg : ¬ Nonempty (DigraphEmb S1_graph (maskToDigraph 0)) := by
  rintro ⟨e⟩
  have h01 : S1_graph.adj 0 1 := ⟨by decide, rfl⟩
  have hm := e.map_adj h01
  exact Bool.false_ne_true (hasBit_zero_eq_false _ ▸ hm.2)

theorem occursDigraphInf_pos : OccursDigraphInf (maskToDigraph 0) (fun _ : ℕ => false) :=
  ⟨fun _ => [false], fun _ => List.cons_ne_nil _ _, fun _ _ h =>
    absurd (hasBit_zero_eq_false _ ▸ h.2) Bool.false_ne_true⟩

theorem occursDigraphInf_neg : ¬ OccursDigraphInf S1_graph W_alpha :=
  prop_boundary_certs_uncond.2.1.1

theorem avoidsDigraphInf_pos : AvoidsDigraphInf S1_graph W_alpha :=
  prop_boundary_certs_uncond.2.1.1

theorem avoidsDigraphInf_neg : ¬ AvoidsDigraphInf (maskToDigraph 0) (fun _ : ℕ => false) :=
  fun h => h occursDigraphInf_pos

theorem avoidable2_pos : Avoidable2 S1_graph :=
  ⟨W_alpha, prop_boundary_certs_uncond.2.1.1⟩

theorem avoidable2_neg : ¬ Avoidable2 (maskToDigraph 0) :=
  four_var_le8_unavoidable_uncond 0 (by decide)

theorem occMeasure_pos : occMeasure (fun _ : Fin 2 => [false]) = 2 := by decide
theorem occMeasure_neg : occMeasure (fun _ : Fin 2 => [false]) ≠ 0 := by decide

theorem pow2_pos : pow2 0 = 1 := rfl
theorem pow2_neg : pow2 0 ≠ 2 := by decide

theorem hasBit_pos : hasBit 1 0 = true := rfl
theorem hasBit_neg : hasBit 0 0 ≠ true := by decide

theorem packBits_pos : packBits (fun _ => false) = 0 := rfl
theorem packBits_neg : packBits (fun _ => true) ≠ 0 := by decide

theorem arcOfIdx_pos : arcOfIdx 0 = (0, 1) := rfl
theorem arcOfIdx_neg : arcOfIdx 0 ≠ (1, 0) := by decide

theorem idxOfArc_pos : idxOfArc 0 1 = 0 := rfl
theorem idxOfArc_neg : idxOfArc 1 0 ≠ 0 := by decide

theorem maskToDigraph_pos : (maskToDigraph 1).adj 0 1 := ⟨by decide, rfl⟩
theorem maskToDigraph_neg : ¬ (maskToDigraph 0).adj 0 1 :=
  fun h => Bool.false_ne_true (hasBit_zero_eq_false _ ▸ h.2)

theorem arcCount_pos : arcCount 511 = 9 := by decide
theorem arcCount_neg : arcCount 511 ≠ 8 := by decide

theorem mkPerm4_pos : mkPerm4 0 1 2 3 0 = 0 := rfl
theorem mkPerm4_neg : mkPerm4 1 0 2 3 0 ≠ 0 := by decide

theorem perm4Fun_pos : perm4Fun 0 0 = 0 := rfl
theorem perm4Fun_neg : perm4Fun 6 0 ≠ 0 := by decide

theorem perm4InvIdx_pos : perm4InvIdx 0 = 0 := rfl
theorem perm4InvIdx_neg : perm4InvIdx 1 ≠ 0 := by decide

theorem permArc_pos : permArc 0 0 = 0 := rfl
theorem permArc_neg : permArc 1 1 ≠ 1 := by decide

theorem permArcInv_pos : permArcInv 0 0 = 0 := rfl
theorem permArcInv_neg : permArcInv 1 1 ≠ 1 := by decide

theorem permMaskNat_pos : permMaskNat 0 0 = 0 := rfl
theorem permMaskNat_neg : permMaskNat 0 1 ≠ 0 := by decide

theorem canon4Val_pos : canon4Val 0 = 0 := rfl
theorem canon4Val_neg : canon4Val 1 ≠ 0 := by decide

theorem canon4_pos : canon4 0 = 0 := rfl
theorem canon4_neg : canon4 1 ≠ 0 := by decide

theorem allClasses4_pos : allClasses4.card = 218 := lem_card_classes_complete.2
theorem allClasses4_neg : allClasses4.card ≠ 217 := by rw [lem_card_classes_complete.2]; decide

theorem nonemptyClasses4_pos : nonemptyClasses4.card = 217 := lem_card_classes_complete.1
theorem nonemptyClasses4_neg : nonemptyClasses4.card ≠ 218 := by rw [lem_card_classes_complete.1]; decide

theorem masks_pos :
    S1_mask.val = 511 ∧ G2_mask.val = 2303 ∧ G3_mask.val = 895 ∧ G4_mask.val = 3295 ∧
    G5_mask.val = 1887 ∧ G6_mask.val = 3511 ∧ S10_mask.val = 3455 ∧
    M1_mask.val = 1791 ∧ M2_mask.val = 1407 ∧ M3_mask.val = 2431 ∧
    M4_mask.val = 3423 ∧ M5_mask.val = 3487 := by decide

theorem S1_mask_neg : S1_mask ≠ 0 := by decide
theorem G2_mask_neg : G2_mask ≠ 0 := by decide
theorem G3_mask_neg : G3_mask ≠ 0 := by decide
theorem G4_mask_neg : G4_mask ≠ 0 := by decide
theorem G5_mask_neg : G5_mask ≠ 0 := by decide
theorem G6_mask_neg : G6_mask ≠ 0 := by decide
theorem S10_mask_neg : S10_mask ≠ 0 := by decide
theorem M1_mask_neg : M1_mask ≠ 0 := by decide
theorem M2_mask_neg : M2_mask ≠ 0 := by decide
theorem M3_mask_neg : M3_mask ≠ 0 := by decide
theorem M4_mask_neg : M4_mask ≠ 0 := by decide
theorem M5_mask_neg : M5_mask ≠ 0 := by decide

theorem min7Masks_pos : min7Masks 0 = S1_mask := rfl
theorem min7Masks_neg : min7Masks 0 ≠ G2_mask := by decide

theorem max5Masks_pos : max5Masks 0 = M1_mask := rfl
theorem max5Masks_neg : max5Masks 0 ≠ M2_mask := by decide

theorem graphs_pos :
    S1_graph.adj 0 1 ∧ G2_graph.adj 0 1 ∧ G3_graph.adj 0 1 ∧ G4_graph.adj 0 1 ∧
    G5_graph.adj 0 1 ∧ G6_graph.adj 0 1 ∧ S10_graph.adj 0 1 :=
  ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

theorem S1_graph_neg : ¬ S1_graph.adj 0 0 := S1_graph.loopless 0
theorem G2_graph_neg : ¬ G2_graph.adj 0 0 := G2_graph.loopless 0
theorem G3_graph_neg : ¬ G3_graph.adj 0 0 := G3_graph.loopless 0
theorem G4_graph_neg : ¬ G4_graph.adj 0 0 := G4_graph.loopless 0
theorem G5_graph_neg : ¬ G5_graph.adj 0 0 := G5_graph.loopless 0
theorem G6_graph_neg : ¬ G6_graph.adj 0 0 := G6_graph.loopless 0
theorem S10_graph_neg : ¬ S10_graph.adj 0 0 := S10_graph.loopless 0

theorem min7Graph_pos : (min7Graph 0).adj 0 1 := ⟨by decide, rfl⟩
theorem min7Graph_neg : ¬ (min7Graph 0).adj 0 0 := (min7Graph 0).loopless 0

theorem max5Graph_pos : (max5Graph 0).adj 0 1 := ⟨by decide, rfl⟩
theorem max5Graph_neg : ¬ (max5Graph 0).adj 0 0 := (max5Graph 0).loopless 0

theorem isAboveMin7_pos : isAboveMin7 S1_mask :=
  ⟨0, ⟨⟨Equiv.refl _, fun h => h⟩⟩⟩

theorem isAboveMin7_neg : ¬ isAboveMin7 0 := by
  have hd := lem_mask_dichotomy_complete 0
  have hb : isBelowMax5 0 :=
    ⟨0, ⟨⟨Equiv.refl _, fun h => absurd (hasBit_zero_eq_false _ ▸ h.2) Bool.false_ne_true⟩⟩⟩
  exact fun ha => hd.2 ⟨ha, hb⟩

theorem isBelowMax5_pos : isBelowMax5 M1_mask :=
  ⟨0, ⟨⟨Equiv.refl _, fun h => h⟩⟩⟩

theorem isBelowMax5_neg : ¬ isBelowMax5 S1_mask := by
  have hd := lem_mask_dichotomy_complete S1_mask
  exact fun hb => hd.2 ⟨isAboveMin7_pos, hb⟩

theorem avoidableClasses4_pos : avoidableClasses4.card = 12 := lem_card_avoidable_complete.1
theorem avoidableClasses4_neg : avoidableClasses4.card ≠ 0 := by rw [lem_card_avoidable_complete.1]; decide

theorem unavoidableClasses4_pos : unavoidableClasses4.card = 205 := lem_card_avoidable_complete.2.1
theorem unavoidableClasses4_neg : unavoidableClasses4.card ≠ 0 := by rw [lem_card_avoidable_complete.2.1]; decide

theorem applyMorph_pos : applyMorph fNar [0] = [0, 1] := rfl
theorem applyMorph_neg : applyMorph fNar [0] ≠ [0] := by decide

theorem iterMorph_pos : iterMorph fNar 1 [0] = [0, 1] := rfl
theorem iterMorph_neg : iterMorph fNar 1 [0] ≠ [0] := by decide

theorem fNar_pos : fNar 0 = [0, 1] := rfl
theorem fNar_neg : fNar 0 ≠ [2] := by decide

theorem nar_pos : nar 0 = 0 := rfl
theorem nar_neg : nar 1 ≠ 0 := by decide

theorem alpha_pos : alpha 0 = [false] := rfl
theorem alpha_neg : alpha 0 ≠ [true] := by decide

theorem beta_pos : beta 0 = [false, true] := rfl
theorem beta_neg : beta 0 ≠ [false] := by decide

theorem gamma_pos : gamma 0 = [false, false, true] := rfl
theorem gamma_neg : gamma 0 ≠ [true] := by decide

theorem W_alpha_pos : W_alpha 0 = false := rfl
theorem W_alpha_neg : W_alpha 0 ≠ true := by decide

theorem W_beta_pos : W_beta 0 = false := rfl
theorem W_beta_neg : W_beta 0 ≠ true := by decide

theorem W_gamma_pos : W_gamma 0 = false := rfl
theorem W_gamma_neg : W_gamma 0 ≠ true := by decide

theorem fSigma_pos : fSigma false = [false, false, true, false, true, true] := rfl
theorem fSigma_neg : fSigma false ≠ [true] := by decide

theorem W_sigma_pos : W_sigma 0 = false := rfl
theorem W_sigma_neg : W_sigma 0 ≠ true := by decide

theorem min7PairCompatible_pos : min7PairCompatible 0 0 :=
  ⟨W_alpha, prop_boundary_certs_uncond.2.1.1, prop_boundary_certs_uncond.2.1.1⟩

theorem min7PairCompatible_neg : ¬ min7PairCompatible 0 4 := by
  rw [prop_joint_avoidance_uncond.2.1 0 4]
  decide

end XYXAvoidSanity
