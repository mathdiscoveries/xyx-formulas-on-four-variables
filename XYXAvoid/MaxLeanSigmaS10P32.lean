/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanSigmaHelpers
public import XYXAvoid.MaxLeanSigmaS10Tbl

import Mathlib.Tactic

/-!
# Pure-Kernel `W_sigma` Verification Part 32 for `S10` (states 2770..2869)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P32

private abbrev F := false
private abbrev T := true
private abbrev A0 : HalfAsg := {}
private abbrev SF := SFrag.mk
private abbrev SS := SState.mk
private abbrev SW := SubWit.mk
private abbrev DL := DesubTree.deadLcov
private abbrev DR := DesubTree.deadRcov
private abbrev DG := DesubTree.deadGap
private abbrev BS := DesubTree.branchS
private abbrev BP := DesubTree.branchP
private abbrev DN := DesubTree.done
private abbrev DF := HereWit.deadFrag
private abbrev HS := HereWit.sub
private abbrev HD := HereWit.deadDesub
private abbrev PF := ShortTree.pruneF12
private abbrev PL := ShortTree.pruneL
private abbrev PR := ShortTree.pruneR
private abbrev SL := ShortTree.leaf
private abbrev SN := ShortTree.node
private abbrev LS := LongWit.sub
private abbrev LD := LongWit.deadDesub
private abbrev MF := SigmaMove.freeze
private abbrev MD := SigmaMove.desub

private def sl0 : List SigmaMove := [
  (MF 2 T (LS (SW 3516 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2770 sl0 = true := rfl

private def st_2771 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T]] [] [T])] 3)
private def h2 : HereWit := (DF 7)
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_2771 2 [F] h2 = true := rfl
private def h4 : HereWit := (DF 7)
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_2771 2 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_2771 2 T [F,F,F] t5 = true := rfl
private def h7 : HereWit := (DF 7)
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_2771 2 [F,F,T] h7 = true := rfl
private def t8 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3518 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF) PF))) PF) PF)))
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_2771 2 T [F,F,T,F] t8 = true := rfl
private def t9 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3519 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 3520 0 1 0 0 [0,1,3,2,7,4,5,6])))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_2771 2 T [F,F,T,T] t9 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_2771 2 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_2771 2 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def t10 : ShortTree := (PL 7 0)
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_2771 2 T [F,T] t10 = true := rfl
private def t1 : ShortTree := SN (some h2) t3 t10
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_2771 2 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t10_ok
private def t11 : ShortTree := (PL 7 0)
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_2771 2 T [T] t11 = true := rfl
private def t0 : ShortTree := SN none t1 t11
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_2771 2 T [] t0 = true := checkShortTree_node_of rfl t1_ok t11_ok
private theorem st_2771_ok : ∃ st mv, certSigmaS10Tbl.get 2771 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2771) (mv := MF 2 T (LS (SW 3517 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2772 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T])] 3)
private def t12 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3522 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_2772 2 T [] t12 = true := rfl
private theorem st_2772_ok : ∃ st mv, certSigmaS10Tbl.get 2772 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2772) (mv := MF 2 T (LS (SW 3521 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t12) rfl (checkSigmaMove_freeze_of rfl rfl t12_ok)

private def st_2773 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def h15 : HereWit := (DF 7)
private theorem h15_ok : checkHereWit certSigmaS10Tbl st_2773 2 [F] h15 = true := rfl
private def h17 : HereWit := (DF 7)
private theorem h17_ok : checkHereWit certSigmaS10Tbl st_2773 2 [F,F] h17 = true := rfl
private def t18 : ShortTree := PF
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_2773 2 T [F,F,F] t18 = true := rfl
private def h20 : HereWit := (DF 7)
private theorem h20_ok : checkHereWit certSigmaS10Tbl st_2773 2 [F,F,T] h20 = true := rfl
private def t21 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 3518 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_2773 2 T [F,F,T,F] t21 = true := rfl
private def t22 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 3524 0 1 0 0 [0,1,3,2,7,4,5,6])))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_2773 2 T [F,F,T,T] t22 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t22
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_2773 2 T [F,F,T] t19 = true := checkShortTree_node_of h20_ok t21_ok t22_ok
private def t16 : ShortTree := SN (some h17) t18 t19
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_2773 2 T [F,F] t16 = true := checkShortTree_node_of h17_ok t18_ok t19_ok
private def t23 : ShortTree := (PL 7 0)
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_2773 2 T [F,T] t23 = true := rfl
private def t14 : ShortTree := SN (some h15) t16 t23
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_2773 2 T [F] t14 = true := checkShortTree_node_of h15_ok t16_ok t23_ok
private def t24 : ShortTree := (PL 7 0)
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_2773 2 T [T] t24 = true := rfl
private def t13 : ShortTree := SN none t14 t24
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_2773 2 T [] t13 = true := checkShortTree_node_of rfl t14_ok t24_ok
private theorem st_2773_ok : ∃ st mv, certSigmaS10Tbl.get 2773 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2773) (mv := MF 2 T (LS (SW 3523 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t13) rfl (checkSigmaMove_freeze_of rfl rfl t13_ok)

private def st_2774 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def h27 : HereWit := (DF 7)
private theorem h27_ok : checkHereWit certSigmaS10Tbl st_2774 2 [F] h27 = true := rfl
private def h29 : HereWit := (DF 7)
private theorem h29_ok : checkHereWit certSigmaS10Tbl st_2774 2 [F,F] h29 = true := rfl
private def t30 : ShortTree := PF
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_2774 2 T [F,F,F] t30 = true := rfl
private def h32 : HereWit := (DF 7)
private theorem h32_ok : checkHereWit certSigmaS10Tbl st_2774 2 [F,F,T] h32 = true := rfl
private def t33 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 3519 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 3522 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF))) PF) PF)))
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_2774 2 T [F,F,T,F] t33 = true := rfl
private def t34 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_2774 2 T [F,F,T,T] t34 = true := rfl
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_2774 2 T [F,F,T] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_2774 2 T [F,F] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t35 : ShortTree := (PL 7 0)
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_2774 2 T [F,T] t35 = true := rfl
private def t26 : ShortTree := SN (some h27) t28 t35
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_2774 2 T [F] t26 = true := checkShortTree_node_of h27_ok t28_ok t35_ok
private def t36 : ShortTree := (PL 7 0)
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_2774 2 T [T] t36 = true := rfl
private def t25 : ShortTree := SN none t26 t36
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_2774 2 T [] t25 = true := checkShortTree_node_of rfl t26_ok t36_ok
private theorem st_2774_ok : ∃ st mv, certSigmaS10Tbl.get 2774 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2774) (mv := MF 2 T (LS (SW 3525 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t25) rfl (checkSigmaMove_freeze_of rfl rfl t25_ok)

private def st_2775 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def h39 : HereWit := (DF 7)
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_2775 2 [F] h39 = true := rfl
private def h41 : HereWit := (DF 7)
private theorem h41_ok : checkHereWit certSigmaS10Tbl st_2775 2 [F,F] h41 = true := rfl
private def t42 : ShortTree := PF
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_2775 2 T [F,F,F] t42 = true := rfl
private def h44 : HereWit := (DF 7)
private theorem h44_ok : checkHereWit certSigmaS10Tbl st_2775 2 [F,F,T] h44 = true := rfl
private def t45 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 3520 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3524 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF) PF))) PF) PF)))
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_2775 2 T [F,F,T,F] t45 = true := rfl
private def t46 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_2775 2 T [F,F,T,T] t46 = true := rfl
private def t43 : ShortTree := SN (some h44) t45 t46
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_2775 2 T [F,F,T] t43 = true := checkShortTree_node_of h44_ok t45_ok t46_ok
private def t40 : ShortTree := SN (some h41) t42 t43
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_2775 2 T [F,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t43_ok
private def t47 : ShortTree := (PL 7 0)
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_2775 2 T [F,T] t47 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t47
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_2775 2 T [F] t38 = true := checkShortTree_node_of h39_ok t40_ok t47_ok
private def t48 : ShortTree := (PL 7 0)
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_2775 2 T [T] t48 = true := rfl
private def t37 : ShortTree := SN none t38 t48
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_2775 2 T [] t37 = true := checkShortTree_node_of rfl t38_ok t48_ok
private theorem st_2775_ok : ∃ st mv, certSigmaS10Tbl.get 2775 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2775) (mv := MF 2 T (LS (SW 3526 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t37) rfl (checkSigmaMove_freeze_of rfl rfl t37_ok)

private def st_2776 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T])] 3)
private def h51 : HereWit := (DF 7)
private theorem h51_ok : checkHereWit certSigmaS10Tbl st_2776 2 [F] h51 = true := rfl
private def h53 : HereWit := (DF 9)
private theorem h53_ok : checkHereWit certSigmaS10Tbl st_2776 2 [F,F] h53 = true := rfl
private def t54 : ShortTree := PF
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_2776 2 F [F,F,F] t54 = true := rfl
private def h56 : HereWit := (DF 7)
private theorem h56_ok : checkHereWit certSigmaS10Tbl st_2776 2 [T,F,F] h56 = true := rfl
private def t57 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3528 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (HS (SW 3529 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF))) PF) PF))) PF)
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_2776 2 F [F,T,F,F] t57 = true := rfl
private def t58 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3530 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_2776 2 F [T,T,F,F] t58 = true := rfl
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_2776 2 F [T,F,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def t52 : ShortTree := SN (some h53) t54 t55
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_2776 2 F [F,F] t52 = true := checkShortTree_node_of h53_ok t54_ok t55_ok
private def t59 : ShortTree := (PR 7 0)
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_2776 2 F [T,F] t59 = true := rfl
private def t50 : ShortTree := SN (some h51) t52 t59
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_2776 2 F [F] t50 = true := checkShortTree_node_of h51_ok t52_ok t59_ok
private def t60 : ShortTree := (PR 7 0)
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_2776 2 F [T] t60 = true := rfl
private def t49 : ShortTree := SN none t50 t60
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_2776 2 F [] t49 = true := checkShortTree_node_of rfl t50_ok t60_ok
private theorem st_2776_ok : ∃ st mv, certSigmaS10Tbl.get 2776 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2776) (mv := MF 2 F (LS (SW 3527 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t49) rfl (checkSigmaMove_freeze_of rfl rfl t49_ok)

private def st_2777 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def t61 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3532 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF) (PR 7 0))) (PR 7 0)) (PR 7 0))
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_2777 2 F [] t61 = true := rfl
private theorem st_2777_ok : ∃ st mv, certSigmaS10Tbl.get 2777 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2777) (mv := MF 2 F (LS (SW 3531 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t61) rfl (checkSigmaMove_freeze_of rfl rfl t61_ok)

private def st_2778 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def h64 : HereWit := (DF 7)
private theorem h64_ok : checkHereWit certSigmaS10Tbl st_2778 2 [F] h64 = true := rfl
private def h66 : HereWit := (DF 7)
private theorem h66_ok : checkHereWit certSigmaS10Tbl st_2778 2 [F,F] h66 = true := rfl
private def t67 : ShortTree := PF
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_2778 2 F [F,F,F] t67 = true := rfl
private def h69 : HereWit := (DF 7)
private theorem h69_ok : checkHereWit certSigmaS10Tbl st_2778 2 [T,F,F] h69 = true := rfl
private def t70 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_2778 2 F [F,T,F,F] t70 = true := rfl
private def t71 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3529 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3534 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_2778 2 F [T,T,F,F] t71 = true := rfl
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_2778 2 F [T,F,F] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t65 : ShortTree := SN (some h66) t67 t68
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_2778 2 F [F,F] t65 = true := checkShortTree_node_of h66_ok t67_ok t68_ok
private def t72 : ShortTree := (PR 7 0)
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_2778 2 F [T,F] t72 = true := rfl
private def t63 : ShortTree := SN (some h64) t65 t72
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_2778 2 F [F] t63 = true := checkShortTree_node_of h64_ok t65_ok t72_ok
private def t73 : ShortTree := (PR 7 0)
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_2778 2 F [T] t73 = true := rfl
private def t62 : ShortTree := SN none t63 t73
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_2778 2 F [] t62 = true := checkShortTree_node_of rfl t63_ok t73_ok
private theorem st_2778_ok : ∃ st mv, certSigmaS10Tbl.get 2778 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2778) (mv := MF 2 F (LS (SW 3533 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t62) rfl (checkSigmaMove_freeze_of rfl rfl t62_ok)

private def st_2779 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 3)
private def t74 : ShortTree := (SN none (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 9 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (HS (SW 3536 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SL (DF 3)))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1)))
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_2779 2 T [] t74 = true := rfl
private theorem st_2779_ok : ∃ st mv, certSigmaS10Tbl.get 2779 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2779) (mv := MF 2 T (LS (SW 3535 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t74) rfl (checkSigmaMove_freeze_of rfl rfl t74_ok)

private def st_2780 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def h77 : HereWit := (DF 7)
private theorem h77_ok : checkHereWit certSigmaS10Tbl st_2780 2 [F] h77 = true := rfl
private def h79 : HereWit := (DF 7)
private theorem h79_ok : checkHereWit certSigmaS10Tbl st_2780 2 [F,F] h79 = true := rfl
private def t80 : ShortTree := PF
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_2780 2 F [F,F,F] t80 = true := rfl
private def h82 : HereWit := (DF 7)
private theorem h82_ok : checkHereWit certSigmaS10Tbl st_2780 2 [T,F,F] h82 = true := rfl
private def t83 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 9)) PF))) PF) PF))) PF)
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_2780 2 F [F,T,F,F] t83 = true := rfl
private def t84 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3528 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 3)) (SN (some (HS (SW 3532 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_2780 2 F [T,T,F,F] t84 = true := rfl
private def t81 : ShortTree := SN (some h82) t83 t84
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_2780 2 F [T,F,F] t81 = true := checkShortTree_node_of h82_ok t83_ok t84_ok
private def t78 : ShortTree := SN (some h79) t80 t81
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_2780 2 F [F,F] t78 = true := checkShortTree_node_of h79_ok t80_ok t81_ok
private def t85 : ShortTree := (PR 7 0)
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_2780 2 F [T,F] t85 = true := rfl
private def t76 : ShortTree := SN (some h77) t78 t85
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_2780 2 F [F] t76 = true := checkShortTree_node_of h77_ok t78_ok t85_ok
private def t86 : ShortTree := (PR 7 0)
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_2780 2 F [T] t86 = true := rfl
private def t75 : ShortTree := SN none t76 t86
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_2780 2 F [] t75 = true := checkShortTree_node_of rfl t76_ok t86_ok
private theorem st_2780_ok : ∃ st mv, certSigmaS10Tbl.get 2780 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2780) (mv := MF 2 F (LS (SW 3537 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t75) rfl (checkSigmaMove_freeze_of rfl rfl t75_ok)

private def st_2781 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def h89 : HereWit := (DF 7)
private theorem h89_ok : checkHereWit certSigmaS10Tbl st_2781 2 [F] h89 = true := rfl
private def h91 : HereWit := (DF 7)
private theorem h91_ok : checkHereWit certSigmaS10Tbl st_2781 2 [F,F] h91 = true := rfl
private def t92 : ShortTree := PF
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_2781 2 F [F,F,F] t92 = true := rfl
private def h94 : HereWit := (DF 7)
private theorem h94_ok : checkHereWit certSigmaS10Tbl st_2781 2 [T,F,F] h94 = true := rfl
private def t95 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (HS (SW 3534 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF))) PF) PF))) PF)
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_2781 2 F [F,T,F,F] t95 = true := rfl
private def t96 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3530 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_2781 2 F [T,T,F,F] t96 = true := rfl
private def t93 : ShortTree := SN (some h94) t95 t96
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_2781 2 F [T,F,F] t93 = true := checkShortTree_node_of h94_ok t95_ok t96_ok
private def t90 : ShortTree := SN (some h91) t92 t93
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_2781 2 F [F,F] t90 = true := checkShortTree_node_of h91_ok t92_ok t93_ok
private def t97 : ShortTree := (PR 7 0)
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_2781 2 F [T,F] t97 = true := rfl
private def t88 : ShortTree := SN (some h89) t90 t97
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_2781 2 F [F] t88 = true := checkShortTree_node_of h89_ok t90_ok t97_ok
private def t98 : ShortTree := (PR 7 0)
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_2781 2 F [T] t98 = true := rfl
private def t87 : ShortTree := SN none t88 t98
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_2781 2 F [] t87 = true := checkShortTree_node_of rfl t88_ok t98_ok
private theorem st_2781_ok : ∃ st mv, certSigmaS10Tbl.get 2781 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2781) (mv := MF 2 F (LS (SW 3538 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t87) rfl (checkSigmaMove_freeze_of rfl rfl t87_ok)

private def st_2782 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def t99 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3536 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 7 0))
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_2782 2 F [] t99 = true := rfl
private theorem st_2782_ok : ∃ st mv, certSigmaS10Tbl.get 2782 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2782) (mv := MF 2 F (LS (SW 3539 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t99) rfl (checkSigmaMove_freeze_of rfl rfl t99_ok)

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 3540 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2783 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 2 T (LS (SW 3541 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2784 sl2 = true := rfl

private def st_2785 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T]] [] [T])] 3)
private def h102 : HereWit := (DF 7)
private theorem h102_ok : checkHereWit certSigmaS10Tbl st_2785 2 [F] h102 = true := rfl
private def h104 : HereWit := (DF 7)
private theorem h104_ok : checkHereWit certSigmaS10Tbl st_2785 2 [F,F] h104 = true := rfl
private def t105 : ShortTree := PF
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_2785 2 T [F,F,F] t105 = true := rfl
private def h107 : HereWit := (DF 7)
private theorem h107_ok : checkHereWit certSigmaS10Tbl st_2785 2 [F,F,T] h107 = true := rfl
private def t108 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3543 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF) PF))) PF) PF)))
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_2785 2 T [F,F,T,F] t108 = true := rfl
private def t109 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3544 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 3545 1 0 0 0 [4,7,6,5,0,2,1,3])))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_2785 2 T [F,F,T,T] t109 = true := rfl
private def t106 : ShortTree := SN (some h107) t108 t109
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_2785 2 T [F,F,T] t106 = true := checkShortTree_node_of h107_ok t108_ok t109_ok
private def t103 : ShortTree := SN (some h104) t105 t106
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_2785 2 T [F,F] t103 = true := checkShortTree_node_of h104_ok t105_ok t106_ok
private def t110 : ShortTree := (PL 7 0)
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_2785 2 T [F,T] t110 = true := rfl
private def t101 : ShortTree := SN (some h102) t103 t110
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_2785 2 T [F] t101 = true := checkShortTree_node_of h102_ok t103_ok t110_ok
private def t111 : ShortTree := (PL 7 0)
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_2785 2 T [T] t111 = true := rfl
private def t100 : ShortTree := SN none t101 t111
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_2785 2 T [] t100 = true := checkShortTree_node_of rfl t101_ok t111_ok
private theorem st_2785_ok : ∃ st mv, certSigmaS10Tbl.get 2785 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2785) (mv := MF 2 T (LS (SW 3542 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t100) rfl (checkSigmaMove_freeze_of rfl rfl t100_ok)

private def st_2786 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 1)
private def h114 : HereWit := (DF 5)
private theorem h114_ok : checkHereWit certSigmaS10Tbl st_2786 1 [F] h114 = true := rfl
private def h116 : HereWit := (DF 5)
private theorem h116_ok : checkHereWit certSigmaS10Tbl st_2786 1 [F,F] h116 = true := rfl
private def t117 : ShortTree := PF
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_2786 1 T [F,F,F] t117 = true := rfl
private def h119 : HereWit := (DF 5)
private theorem h119_ok : checkHereWit certSigmaS10Tbl st_2786 1 [F,F,T] h119 = true := rfl
private def t120 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 6)) PF) PF))) PF) PF)))
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_2786 1 T [F,F,T,F] t120 = true := rfl
private def t121 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (HS (SW 3547 0 0 0 0 [0,1,2,3,4])))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_2786 1 T [F,F,T,T] t121 = true := rfl
private def t118 : ShortTree := SN (some h119) t120 t121
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_2786 1 T [F,F,T] t118 = true := checkShortTree_node_of h119_ok t120_ok t121_ok
private def t115 : ShortTree := SN (some h116) t117 t118
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_2786 1 T [F,F] t115 = true := checkShortTree_node_of h116_ok t117_ok t118_ok
private def t122 : ShortTree := (PL 5 0)
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_2786 1 T [F,T] t122 = true := rfl
private def t113 : ShortTree := SN (some h114) t115 t122
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_2786 1 T [F] t113 = true := checkShortTree_node_of h114_ok t115_ok t122_ok
private def t123 : ShortTree := (PL 5 0)
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_2786 1 T [T] t123 = true := rfl
private def t112 : ShortTree := SN none t113 t123
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_2786 1 T [] t112 = true := checkShortTree_node_of rfl t113_ok t123_ok
private theorem st_2786_ok : ∃ st mv, certSigmaS10Tbl.get 2786 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2786) (mv := MF 1 T (LS (SW 3546 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t112) rfl (checkSigmaMove_freeze_of rfl rfl t112_ok)

private def st_2787 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 1)
private def h126 : HereWit := (DF 5)
private theorem h126_ok : checkHereWit certSigmaS10Tbl st_2787 1 [F] h126 = true := rfl
private def h128 : HereWit := (DF 5)
private theorem h128_ok : checkHereWit certSigmaS10Tbl st_2787 1 [F,F] h128 = true := rfl
private def t129 : ShortTree := PF
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_2787 1 T [F,F,F] t129 = true := rfl
private def h131 : HereWit := (DF 5)
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_2787 1 [F,F,T] h131 = true := rfl
private def t132 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 8)) PF) PF))) PF) PF)))
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_2787 1 T [F,F,T,F] t132 = true := rfl
private def t133 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 6))) (PL 6 0))) PF) PF)) PF) PF)
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_2787 1 T [F,F,T,T] t133 = true := rfl
private def t130 : ShortTree := SN (some h131) t132 t133
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_2787 1 T [F,F,T] t130 = true := checkShortTree_node_of h131_ok t132_ok t133_ok
private def t127 : ShortTree := SN (some h128) t129 t130
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_2787 1 T [F,F] t127 = true := checkShortTree_node_of h128_ok t129_ok t130_ok
private def t134 : ShortTree := (PL 5 0)
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_2787 1 T [F,T] t134 = true := rfl
private def t125 : ShortTree := SN (some h126) t127 t134
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_2787 1 T [F] t125 = true := checkShortTree_node_of h126_ok t127_ok t134_ok
private def t135 : ShortTree := (PL 5 0)
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_2787 1 T [T] t135 = true := rfl
private def t124 : ShortTree := SN none t125 t135
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_2787 1 T [] t124 = true := checkShortTree_node_of rfl t125_ok t135_ok
private theorem st_2787_ok : ∃ st mv, certSigmaS10Tbl.get 2787 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2787) (mv := MF 1 T (LS (SW 3548 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t124) rfl (checkSigmaMove_freeze_of rfl rfl t124_ok)

private def st_2788 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 1)
private def t137 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 8)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (HS (SW 3550 0 0 0 0 [0,1,2,4,3]))) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_2788 1 F [F] t137 = true := rfl
private def t138 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) (PR 4 2))
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_2788 1 F [T] t138 = true := rfl
private def t136 : ShortTree := SN none t137 t138
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_2788 1 F [] t136 = true := checkShortTree_node_of rfl t137_ok t138_ok
private theorem st_2788_ok : ∃ st mv, certSigmaS10Tbl.get 2788 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2788) (mv := MF 1 F (LS (SW 3549 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t136) rfl (checkSigmaMove_freeze_of rfl rfl t136_ok)

private def st_2789 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 1)
private def h141 : HereWit := (DF 4)
private theorem h141_ok : checkHereWit certSigmaS10Tbl st_2789 1 [F] h141 = true := rfl
private def h143 : HereWit := (DF 4)
private theorem h143_ok : checkHereWit certSigmaS10Tbl st_2789 1 [F,F] h143 = true := rfl
private def t144 : ShortTree := PF
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_2789 1 T [F,F,F] t144 = true := rfl
private def h146 : HereWit := (DF 4)
private theorem h146_ok : checkHereWit certSigmaS10Tbl st_2789 1 [F,F,T] h146 = true := rfl
private def t147 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 5)) PF) PF))) PF) PF)))
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_2789 1 T [F,F,T,F] t147 = true := rfl
private def t148 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 2800 0 0 0 0 [0,1,4,2,3])))) (PL 5 0))) PF) PF)) PF) PF)
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_2789 1 T [F,F,T,T] t148 = true := rfl
private def t145 : ShortTree := SN (some h146) t147 t148
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_2789 1 T [F,F,T] t145 = true := checkShortTree_node_of h146_ok t147_ok t148_ok
private def t142 : ShortTree := SN (some h143) t144 t145
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_2789 1 T [F,F] t142 = true := checkShortTree_node_of h143_ok t144_ok t145_ok
private def t149 : ShortTree := (PL 4 0)
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_2789 1 T [F,T] t149 = true := rfl
private def t140 : ShortTree := SN (some h141) t142 t149
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_2789 1 T [F] t140 = true := checkShortTree_node_of h141_ok t142_ok t149_ok
private def t150 : ShortTree := (PL 4 0)
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_2789 1 T [T] t150 = true := rfl
private def t139 : ShortTree := SN none t140 t150
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_2789 1 T [] t139 = true := checkShortTree_node_of rfl t140_ok t150_ok
private theorem st_2789_ok : ∃ st mv, certSigmaS10Tbl.get 2789 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2789) (mv := MF 1 T (LS (SW 3551 0 1 0 0 [0,1,2,3,4,5,6,7])) t139) rfl (checkSigmaMove_freeze_of rfl rfl t139_ok)

private def st_2790 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 0)
private def t152 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_2790 0 F [F] t152 = true := rfl
private def t153 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_2790 0 F [T] t153 = true := rfl
private def t151 : ShortTree := SN none t152 t153
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_2790 0 F [] t151 = true := checkShortTree_node_of rfl t152_ok t153_ok
private theorem st_2790_ok : ∃ st mv, certSigmaS10Tbl.get 2790 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2790) (mv := MF 0 F (LS (SW 3552 0 0 0 0 [0,1,2,3,4])) t151) rfl (checkSigmaMove_freeze_of rfl rfl t151_ok)

private def st_2791 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T])] 1)
private def h156 : HereWit := (DF 4)
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_2791 1 [F] h156 = true := rfl
private def h158 : HereWit := (DF 4)
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_2791 1 [F,F] h158 = true := rfl
private def t159 : ShortTree := PF
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2791 1 T [F,F,F] t159 = true := rfl
private def h161 : HereWit := (DF 4)
private theorem h161_ok : checkHereWit certSigmaS10Tbl st_2791 1 [F,F,T] h161 = true := rfl
private def t162 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3554 0 0 0 0 [0,4,1,3,2]))) PF) PF))) PF) PF)))
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_2791 1 T [F,F,T,F] t162 = true := rfl
private def t163 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 5))) (PL 5 0))) PF) PF)) PF) PF)
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_2791 1 T [F,F,T,T] t163 = true := rfl
private def t160 : ShortTree := SN (some h161) t162 t163
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_2791 1 T [F,F,T] t160 = true := checkShortTree_node_of h161_ok t162_ok t163_ok
private def t157 : ShortTree := SN (some h158) t159 t160
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_2791 1 T [F,F] t157 = true := checkShortTree_node_of h158_ok t159_ok t160_ok
private def t164 : ShortTree := (PL 4 0)
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_2791 1 T [F,T] t164 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t164
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_2791 1 T [F] t155 = true := checkShortTree_node_of h156_ok t157_ok t164_ok
private def t165 : ShortTree := (PL 4 0)
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_2791 1 T [T] t165 = true := rfl
private def t154 : ShortTree := SN none t155 t165
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_2791 1 T [] t154 = true := checkShortTree_node_of rfl t155_ok t165_ok
private theorem st_2791_ok : ∃ st mv, certSigmaS10Tbl.get 2791 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2791) (mv := MF 1 T (LS (SW 3553 1 0 0 0 [4,5,7,6,0,1,3,2])) t154) rfl (checkSigmaMove_freeze_of rfl rfl t154_ok)

private def st_2792 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T])] 1)
private def t167 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (HS (SW 3556 0 0 0 0 [0,4,1,3,2]))) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2790 0 0 0 0 [0,4,1,3,2]))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_2792 1 F [F] t167 = true := rfl
private def t168 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) (PR 3 2))
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_2792 1 F [T] t168 = true := rfl
private def t166 : ShortTree := SN none t167 t168
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_2792 1 F [] t166 = true := checkShortTree_node_of rfl t167_ok t168_ok
private theorem st_2792_ok : ∃ st mv, certSigmaS10Tbl.get 2792 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2792) (mv := MF 1 F (LS (SW 3555 1 0 0 0 [4,5,7,6,0,1,3,2])) t166) rfl (checkSigmaMove_freeze_of rfl rfl t166_ok)

private def st_2793 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 0)
private def t170 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_2793 0 F [F] t170 = true := rfl
private def t171 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_2793 0 F [T] t171 = true := rfl
private def t169 : ShortTree := SN none t170 t171
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_2793 0 F [] t169 = true := checkShortTree_node_of rfl t170_ok t171_ok
private theorem st_2793_ok : ∃ st mv, certSigmaS10Tbl.get 2793 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2793) (mv := MF 0 F (LS (SW 3557 0 0 0 0 [0,1,2,3,4])) t169) rfl (checkSigmaMove_freeze_of rfl rfl t169_ok)

private def st_2794 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T])] 3)
private def t172 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3559 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_2794 2 T [] t172 = true := rfl
private theorem st_2794_ok : ∃ st mv, certSigmaS10Tbl.get 2794 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2794) (mv := MF 2 T (LS (SW 3558 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t172) rfl (checkSigmaMove_freeze_of rfl rfl t172_ok)

private def sl3 : List SigmaMove := [
  (MF 1 T (LS (SW 3560 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SL (DF 5))) (PL 6 0))) PF) PF)) PF) PF))) (PL 5 0)) (PL 5 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2795 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 3561 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 5 0))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2796 sl4 = true := rfl

private def st_2797 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def h175 : HereWit := (DF 7)
private theorem h175_ok : checkHereWit certSigmaS10Tbl st_2797 2 [F] h175 = true := rfl
private def h177 : HereWit := (DF 7)
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_2797 2 [F,F] h177 = true := rfl
private def t178 : ShortTree := PF
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_2797 2 T [F,F,F] t178 = true := rfl
private def h180 : HereWit := (DF 7)
private theorem h180_ok : checkHereWit certSigmaS10Tbl st_2797 2 [F,F,T] h180 = true := rfl
private def t181 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 3563 1 0 0 0 [7,4,6,5,0,2,3,1]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_2797 2 T [F,F,T,F] t181 = true := rfl
private def t182 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (HS (SW 3564 1 0 0 0 [4,7,6,5,0,2,1,3])))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_2797 2 T [F,F,T,T] t182 = true := rfl
private def t179 : ShortTree := SN (some h180) t181 t182
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_2797 2 T [F,F,T] t179 = true := checkShortTree_node_of h180_ok t181_ok t182_ok
private def t176 : ShortTree := SN (some h177) t178 t179
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_2797 2 T [F,F] t176 = true := checkShortTree_node_of h177_ok t178_ok t179_ok
private def t183 : ShortTree := (PL 7 0)
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_2797 2 T [F,T] t183 = true := rfl
private def t174 : ShortTree := SN (some h175) t176 t183
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_2797 2 T [F] t174 = true := checkShortTree_node_of h175_ok t176_ok t183_ok
private def t184 : ShortTree := (PL 7 0)
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_2797 2 T [T] t184 = true := rfl
private def t173 : ShortTree := SN none t174 t184
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_2797 2 T [] t173 = true := checkShortTree_node_of rfl t174_ok t184_ok
private theorem st_2797_ok : ∃ st mv, certSigmaS10Tbl.get 2797 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2797) (mv := MF 2 T (LS (SW 3562 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t173) rfl (checkSigmaMove_freeze_of rfl rfl t173_ok)

private def st_2798 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 1)
private def t186 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 5)) PF) PF)) PF))) (PR 5 0)) PF))) (PR 5 0))
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_2798 1 F [F] t186 = true := rfl
private def t187 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (HS (SW 3566 0 0 0 0 [0,1,4,2,3]))) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) (PR 4 2))
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_2798 1 F [T] t187 = true := rfl
private def t185 : ShortTree := SN none t186 t187
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_2798 1 F [] t185 = true := checkShortTree_node_of rfl t186_ok t187_ok
private theorem st_2798_ok : ∃ st mv, certSigmaS10Tbl.get 2798 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2798) (mv := MF 1 F (LS (SW 3565 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t185) rfl (checkSigmaMove_freeze_of rfl rfl t185_ok)

private def st_2799 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 1)
private def t189 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_2799 1 F [F] t189 = true := rfl
private def t190 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2793 0 0 0 0 [4,0,1,3,2]))) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) (PR 3 2))
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_2799 1 F [T] t190 = true := rfl
private def t188 : ShortTree := SN none t189 t190
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_2799 1 F [] t188 = true := checkShortTree_node_of rfl t189_ok t190_ok
private theorem st_2799_ok : ∃ st mv, certSigmaS10Tbl.get 2799 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2799) (mv := MF 1 F (LS (SW 3567 0 1 0 0 [0,1,2,3,4,5,6,7])) t188) rfl (checkSigmaMove_freeze_of rfl rfl t188_ok)

private def st_2800 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 0)
private def t192 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_2800 0 F [F] t192 = true := rfl
private def t193 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_2800 0 F [T] t193 = true := rfl
private def t191 : ShortTree := SN none t192 t193
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_2800 0 F [] t191 = true := checkShortTree_node_of rfl t192_ok t193_ok
private theorem st_2800_ok : ∃ st mv, certSigmaS10Tbl.get 2800 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2800) (mv := MF 0 F (LS (SW 3568 0 0 0 0 [0,1,2,3,4])) t191) rfl (checkSigmaMove_freeze_of rfl rfl t191_ok)

private def st_2801 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T])] 3)
private def h196 : HereWit := (DF 7)
private theorem h196_ok : checkHereWit certSigmaS10Tbl st_2801 2 [F] h196 = true := rfl
private def h198 : HereWit := (DF 7)
private theorem h198_ok : checkHereWit certSigmaS10Tbl st_2801 2 [F,F] h198 = true := rfl
private def t199 : ShortTree := PF
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_2801 2 T [F,F,F] t199 = true := rfl
private def h201 : HereWit := (DF 7)
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_2801 2 [F,F,T] h201 = true := rfl
private def t202 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 2787 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 2795 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3570 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF) PF))) PF) PF)))
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_2801 2 T [F,F,T,F] t202 = true := rfl
private def t203 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_2801 2 T [F,F,T,T] t203 = true := rfl
private def t200 : ShortTree := SN (some h201) t202 t203
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_2801 2 T [F,F,T] t200 = true := checkShortTree_node_of h201_ok t202_ok t203_ok
private def t197 : ShortTree := SN (some h198) t199 t200
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_2801 2 T [F,F] t197 = true := checkShortTree_node_of h198_ok t199_ok t200_ok
private def t204 : ShortTree := (PL 7 0)
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_2801 2 T [F,T] t204 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t204
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_2801 2 T [F] t195 = true := checkShortTree_node_of h196_ok t197_ok t204_ok
private def t205 : ShortTree := (PL 7 0)
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_2801 2 T [T] t205 = true := rfl
private def t194 : ShortTree := SN none t195 t205
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_2801 2 T [] t194 = true := checkShortTree_node_of rfl t195_ok t205_ok
private theorem st_2801_ok : ∃ st mv, certSigmaS10Tbl.get 2801 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2801) (mv := MF 2 T (LS (SW 3569 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t194) rfl (checkSigmaMove_freeze_of rfl rfl t194_ok)

private def st_2802 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T])] 1)
private def h208 : HereWit := (DF 4)
private theorem h208_ok : checkHereWit certSigmaS10Tbl st_2802 1 [F] h208 = true := rfl
private def h210 : HereWit := (DF 4)
private theorem h210_ok : checkHereWit certSigmaS10Tbl st_2802 1 [F,F] h210 = true := rfl
private def t211 : ShortTree := PF
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_2802 1 T [F,F,F] t211 = true := rfl
private def h213 : HereWit := (DF 4)
private theorem h213_ok : checkHereWit certSigmaS10Tbl st_2802 1 [F,F,T] h213 = true := rfl
private def t214 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3572 0 0 0 0 [4,0,1,3,2]))) PF) PF))) PF) PF)))
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_2802 1 T [F,F,T,F] t214 = true := rfl
private def t215 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 5))) (PL 5 0))) PF) PF)) PF) PF)
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_2802 1 T [F,F,T,T] t215 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t215
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_2802 1 T [F,F,T] t212 = true := checkShortTree_node_of h213_ok t214_ok t215_ok
private def t209 : ShortTree := SN (some h210) t211 t212
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_2802 1 T [F,F] t209 = true := checkShortTree_node_of h210_ok t211_ok t212_ok
private def t216 : ShortTree := (PL 4 0)
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_2802 1 T [F,T] t216 = true := rfl
private def t207 : ShortTree := SN (some h208) t209 t216
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_2802 1 T [F] t207 = true := checkShortTree_node_of h208_ok t209_ok t216_ok
private def t217 : ShortTree := (PL 4 0)
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_2802 1 T [T] t217 = true := rfl
private def t206 : ShortTree := SN none t207 t217
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_2802 1 T [] t206 = true := checkShortTree_node_of rfl t207_ok t217_ok
private theorem st_2802_ok : ∃ st mv, certSigmaS10Tbl.get 2802 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2802) (mv := MF 1 T (LS (SW 3571 1 0 0 0 [4,5,7,6,0,3,1,2])) t206) rfl (checkSigmaMove_freeze_of rfl rfl t206_ok)

private def sl5 : List SigmaMove := [
  (MF 1 T (LS (SW 3573 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 5 0))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2803 sl5 = true := rfl

private def st_2804 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T])] 3)
private def h220 : HereWit := (DF 7)
private theorem h220_ok : checkHereWit certSigmaS10Tbl st_2804 2 [F] h220 = true := rfl
private def h222 : HereWit := (DF 7)
private theorem h222_ok : checkHereWit certSigmaS10Tbl st_2804 2 [F,F] h222 = true := rfl
private def t223 : ShortTree := PF
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_2804 2 T [F,F,F] t223 = true := rfl
private def h225 : HereWit := (DF 7)
private theorem h225_ok : checkHereWit certSigmaS10Tbl st_2804 2 [F,F,T] h225 = true := rfl
private def t226 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 2788 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2798 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF) PF))) PF) PF)))
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_2804 2 T [F,F,T,F] t226 = true := rfl
private def t227 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3575 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_2804 2 T [F,F,T,T] t227 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_2804 2 T [F,F,T] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t221 : ShortTree := SN (some h222) t223 t224
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_2804 2 T [F,F] t221 = true := checkShortTree_node_of h222_ok t223_ok t224_ok
private def t228 : ShortTree := (PL 7 0)
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_2804 2 T [F,T] t228 = true := rfl
private def t219 : ShortTree := SN (some h220) t221 t228
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_2804 2 T [F] t219 = true := checkShortTree_node_of h220_ok t221_ok t228_ok
private def t229 : ShortTree := (PL 7 0)
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_2804 2 T [T] t229 = true := rfl
private def t218 : ShortTree := SN none t219 t229
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_2804 2 T [] t218 = true := checkShortTree_node_of rfl t219_ok t229_ok
private theorem st_2804_ok : ∃ st mv, certSigmaS10Tbl.get 2804 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2804) (mv := MF 2 T (LS (SW 3574 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t218) rfl (checkSigmaMove_freeze_of rfl rfl t218_ok)

private def st_2805 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T])] 1)
private def t231 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (HS (SW 3577 0 0 0 0 [4,0,1,3,2]))) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 3566 0 0 0 0 [4,0,1,3,2]))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_2805 1 F [F] t231 = true := rfl
private def t232 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) (PR 3 2))
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_2805 1 F [T] t232 = true := rfl
private def t230 : ShortTree := SN none t231 t232
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_2805 1 F [] t230 = true := checkShortTree_node_of rfl t231_ok t232_ok
private theorem st_2805_ok : ∃ st mv, certSigmaS10Tbl.get 2805 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2805) (mv := MF 1 F (LS (SW 3576 1 0 0 0 [4,5,7,6,0,3,1,2])) t230) rfl (checkSigmaMove_freeze_of rfl rfl t230_ok)

private def st_2806 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 1)
private def t234 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_2806 1 F [F] t234 = true := rfl
private def t235 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3550 0 0 0 0 [4,0,3,1,2]))) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) (PR 3 2))
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_2806 1 F [T] t235 = true := rfl
private def t233 : ShortTree := SN none t234 t235
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_2806 1 F [] t233 = true := checkShortTree_node_of rfl t234_ok t235_ok
private theorem st_2806_ok : ∃ st mv, certSigmaS10Tbl.get 2806 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2806) (mv := MF 1 F (LS (SW 3578 1 0 0 0 [4,5,7,6,0,3,1,2])) t233) rfl (checkSigmaMove_freeze_of rfl rfl t233_ok)

private def st_2807 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T])] 3)
private def h238 : HereWit := (DF 7)
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_2807 2 [F] h238 = true := rfl
private def h240 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h240_ok : checkHereWit certSigmaS10Tbl st_2807 2 [F,F] h240 = true := rfl
private def t241 : ShortTree := PF
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [F,F,F] t241 = true := rfl
private def h243 : HereWit := (DF 7)
private theorem h243_ok : checkHereWit certSigmaS10Tbl st_2807 2 [T,F,F] h243 = true := rfl
private def h245 : HereWit := (DF 3)
private theorem h245_ok : checkHereWit certSigmaS10Tbl st_2807 2 [F,T,F,F] h245 = true := rfl
private def t246 : ShortTree := (SN (some (DF 7)) PF (SN (some (HS (SW 3580 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (HS (SW 2820 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) PF))) PF) PF)))
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [F,F,T,F,F] t246 = true := rfl
private def t247 : ShortTree := PF
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [T,F,T,F,F] t247 = true := rfl
private def t244 : ShortTree := SN (some h245) t246 t247
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [F,T,F,F] t244 = true := checkShortTree_node_of h245_ok t246_ok t247_ok
private def t248 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3581 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [T,T,F,F] t248 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t248
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [T,F,F] t242 = true := checkShortTree_node_of h243_ok t244_ok t248_ok
private def t239 : ShortTree := SN (some h240) t241 t242
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [F,F] t239 = true := checkShortTree_node_of h240_ok t241_ok t242_ok
private def t249 : ShortTree := (PR 7 0)
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [T,F] t249 = true := rfl
private def t237 : ShortTree := SN (some h238) t239 t249
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [F] t237 = true := checkShortTree_node_of h238_ok t239_ok t249_ok
private def t250 : ShortTree := (PR 7 0)
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [T] t250 = true := rfl
private def t236 : ShortTree := SN none t237 t250
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_2807 2 F [] t236 = true := checkShortTree_node_of rfl t237_ok t250_ok
private theorem st_2807_ok : ∃ st mv, certSigmaS10Tbl.get 2807 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2807) (mv := MF 2 F (LS (SW 3579 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t236) rfl (checkSigmaMove_freeze_of rfl rfl t236_ok)

private def st_2808 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 1)
private def h253 : HereWit := (DF 4)
private theorem h253_ok : checkHereWit certSigmaS10Tbl st_2808 1 [F] h253 = true := rfl
private def h255 : HereWit := (DF 5)
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_2808 1 [F,F] h255 = true := rfl
private def t256 : ShortTree := PF
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_2808 1 F [F,F,F] t256 = true := rfl
private def h258 : HereWit := (DF 4)
private theorem h258_ok : checkHereWit certSigmaS10Tbl st_2808 1 [T,F,F] h258 = true := rfl
private def t259 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_2808 1 F [F,T,F,F] t259 = true := rfl
private def t260 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 5))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_2808 1 F [T,T,F,F] t260 = true := rfl
private def t257 : ShortTree := SN (some h258) t259 t260
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_2808 1 F [T,F,F] t257 = true := checkShortTree_node_of h258_ok t259_ok t260_ok
private def t254 : ShortTree := SN (some h255) t256 t257
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_2808 1 F [F,F] t254 = true := checkShortTree_node_of h255_ok t256_ok t257_ok
private def t261 : ShortTree := (PR 4 0)
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_2808 1 F [T,F] t261 = true := rfl
private def t252 : ShortTree := SN (some h253) t254 t261
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_2808 1 F [F] t252 = true := checkShortTree_node_of h253_ok t254_ok t261_ok
private def t262 : ShortTree := (PR 4 0)
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_2808 1 F [T] t262 = true := rfl
private def t251 : ShortTree := SN none t252 t262
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_2808 1 F [] t251 = true := checkShortTree_node_of rfl t252_ok t262_ok
private theorem st_2808_ok : ∃ st mv, certSigmaS10Tbl.get 2808 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2808) (mv := MF 1 F (LS (SW 3582 1 0 0 0 [4,5,7,6,0,3,1,2])) t251) rfl (checkSigmaMove_freeze_of rfl rfl t251_ok)

private def st_2809 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def h265 : HereWit := (DF 4)
private theorem h265_ok : checkHereWit certSigmaS10Tbl st_2809 1 [F] h265 = true := rfl
private def h267 : HereWit := (DF 5)
private theorem h267_ok : checkHereWit certSigmaS10Tbl st_2809 1 [F,F] h267 = true := rfl
private def t268 : ShortTree := PF
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_2809 1 F [F,F,F] t268 = true := rfl
private def h270 : HereWit := (DF 4)
private theorem h270_ok : checkHereWit certSigmaS10Tbl st_2809 1 [T,F,F] h270 = true := rfl
private def t271 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_2809 1 F [F,T,F,F] t271 = true := rfl
private def t272 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3584 0 0 0 0 [0,4,1,2,3])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_2809 1 F [T,T,F,F] t272 = true := rfl
private def t269 : ShortTree := SN (some h270) t271 t272
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_2809 1 F [T,F,F] t269 = true := checkShortTree_node_of h270_ok t271_ok t272_ok
private def t266 : ShortTree := SN (some h267) t268 t269
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_2809 1 F [F,F] t266 = true := checkShortTree_node_of h267_ok t268_ok t269_ok
private def t273 : ShortTree := (PR 4 0)
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_2809 1 F [T,F] t273 = true := rfl
private def t264 : ShortTree := SN (some h265) t266 t273
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_2809 1 F [F] t264 = true := checkShortTree_node_of h265_ok t266_ok t273_ok
private def t274 : ShortTree := (PR 4 0)
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_2809 1 F [T] t274 = true := rfl
private def t263 : ShortTree := SN none t264 t274
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_2809 1 F [] t263 = true := checkShortTree_node_of rfl t264_ok t274_ok
private theorem st_2809_ok : ∃ st mv, certSigmaS10Tbl.get 2809 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2809) (mv := MF 1 F (LS (SW 3583 1 0 0 0 [4,5,7,6,0,3,1,2])) t263) rfl (checkSigmaMove_freeze_of rfl rfl t263_ok)

private def st_2810 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 1)
private def h277 : HereWit := (DF 4)
private theorem h277_ok : checkHereWit certSigmaS10Tbl st_2810 1 [F] h277 = true := rfl
private def h279 : HereWit := (DF 5)
private theorem h279_ok : checkHereWit certSigmaS10Tbl st_2810 1 [F,F] h279 = true := rfl
private def t280 : ShortTree := PF
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_2810 1 F [F,F,F] t280 = true := rfl
private def h282 : HereWit := (DF 4)
private theorem h282_ok : checkHereWit certSigmaS10Tbl st_2810 1 [T,F,F] h282 = true := rfl
private def t283 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 3586 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) PF)
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_2810 1 F [F,T,F,F] t283 = true := rfl
private def t284 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_2810 1 F [T,T,F,F] t284 = true := rfl
private def t281 : ShortTree := SN (some h282) t283 t284
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_2810 1 F [T,F,F] t281 = true := checkShortTree_node_of h282_ok t283_ok t284_ok
private def t278 : ShortTree := SN (some h279) t280 t281
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_2810 1 F [F,F] t278 = true := checkShortTree_node_of h279_ok t280_ok t281_ok
private def t285 : ShortTree := (PR 4 0)
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_2810 1 F [T,F] t285 = true := rfl
private def t276 : ShortTree := SN (some h277) t278 t285
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_2810 1 F [F] t276 = true := checkShortTree_node_of h277_ok t278_ok t285_ok
private def t286 : ShortTree := (PR 4 0)
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_2810 1 F [T] t286 = true := rfl
private def t275 : ShortTree := SN none t276 t286
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_2810 1 F [] t275 = true := checkShortTree_node_of rfl t276_ok t286_ok
private theorem st_2810_ok : ∃ st mv, certSigmaS10Tbl.get 2810 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2810) (mv := MF 1 F (LS (SW 3585 1 0 0 0 [4,5,7,6,0,3,1,2])) t275) rfl (checkSigmaMove_freeze_of rfl rfl t275_ok)

private def st_2811 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T])] 1)
private def h289 : HereWit := (DF 4)
private theorem h289_ok : checkHereWit certSigmaS10Tbl st_2811 1 [F] h289 = true := rfl
private def h291 : HereWit := (DF 5)
private theorem h291_ok : checkHereWit certSigmaS10Tbl st_2811 1 [F,F] h291 = true := rfl
private def t292 : ShortTree := PF
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_2811 1 F [F,F,F] t292 = true := rfl
private def h294 : HereWit := (DF 4)
private theorem h294_ok : checkHereWit certSigmaS10Tbl st_2811 1 [T,F,F] h294 = true := rfl
private def t295 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 3588 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) PF)
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_2811 1 F [F,T,F,F] t295 = true := rfl
private def t296 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 5))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_2811 1 F [T,T,F,F] t296 = true := rfl
private def t293 : ShortTree := SN (some h294) t295 t296
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_2811 1 F [T,F,F] t293 = true := checkShortTree_node_of h294_ok t295_ok t296_ok
private def t290 : ShortTree := SN (some h291) t292 t293
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_2811 1 F [F,F] t290 = true := checkShortTree_node_of h291_ok t292_ok t293_ok
private def t297 : ShortTree := (PR 4 0)
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_2811 1 F [T,F] t297 = true := rfl
private def t288 : ShortTree := SN (some h289) t290 t297
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_2811 1 F [F] t288 = true := checkShortTree_node_of h289_ok t290_ok t297_ok
private def t298 : ShortTree := (PR 4 0)
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_2811 1 F [T] t298 = true := rfl
private def t287 : ShortTree := SN none t288 t298
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_2811 1 F [] t287 = true := checkShortTree_node_of rfl t288_ok t298_ok
private theorem st_2811_ok : ∃ st mv, certSigmaS10Tbl.get 2811 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2811) (mv := MF 1 F (LS (SW 3587 1 0 0 0 [4,5,7,6,0,1,3,2])) t287) rfl (checkSigmaMove_freeze_of rfl rfl t287_ok)

private def st_2812 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def h301 : HereWit := (DF 4)
private theorem h301_ok : checkHereWit certSigmaS10Tbl st_2812 1 [F] h301 = true := rfl
private def h303 : HereWit := (DF 5)
private theorem h303_ok : checkHereWit certSigmaS10Tbl st_2812 1 [F,F] h303 = true := rfl
private def t304 : ShortTree := PF
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_2812 1 F [F,F,F] t304 = true := rfl
private def h306 : HereWit := (DF 4)
private theorem h306_ok : checkHereWit certSigmaS10Tbl st_2812 1 [T,F,F] h306 = true := rfl
private def t307 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_2812 1 F [F,T,F,F] t307 = true := rfl
private def t308 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 2823 0 0 0 0 [0,1,4,2,3])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_2812 1 F [T,T,F,F] t308 = true := rfl
private def t305 : ShortTree := SN (some h306) t307 t308
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_2812 1 F [T,F,F] t305 = true := checkShortTree_node_of h306_ok t307_ok t308_ok
private def t302 : ShortTree := SN (some h303) t304 t305
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_2812 1 F [F,F] t302 = true := checkShortTree_node_of h303_ok t304_ok t305_ok
private def t309 : ShortTree := (PR 4 0)
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_2812 1 F [T,F] t309 = true := rfl
private def t300 : ShortTree := SN (some h301) t302 t309
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_2812 1 F [F] t300 = true := checkShortTree_node_of h301_ok t302_ok t309_ok
private def t310 : ShortTree := (PR 4 0)
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_2812 1 F [T] t310 = true := rfl
private def t299 : ShortTree := SN none t300 t310
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_2812 1 F [] t299 = true := checkShortTree_node_of rfl t300_ok t310_ok
private theorem st_2812_ok : ∃ st mv, certSigmaS10Tbl.get 2812 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2812) (mv := MF 1 F (LS (SW 3589 0 1 0 0 [0,1,2,3,4,5,6,7])) t299) rfl (checkSigmaMove_freeze_of rfl rfl t299_ok)

private def st_2813 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 0)
private def h313 : HereWit := (DF 0)
private theorem h313_ok : checkHereWit certSigmaS10Tbl st_2813 0 [F] h313 = true := rfl
private def h315 : HereWit := (DF 1)
private theorem h315_ok : checkHereWit certSigmaS10Tbl st_2813 0 [F,F] h315 = true := rfl
private def t316 : ShortTree := PF
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_2813 0 F [F,F,F] t316 = true := rfl
private def h318 : HereWit := (DF 0)
private theorem h318_ok : checkHereWit certSigmaS10Tbl st_2813 0 [T,F,F] h318 = true := rfl
private def t319 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_2813 0 F [F,T,F,F] t319 = true := rfl
private def t320 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_2813 0 F [T,T,F,F] t320 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t320
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_2813 0 F [T,F,F] t317 = true := checkShortTree_node_of h318_ok t319_ok t320_ok
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_2813 0 F [F,F] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def t321 : ShortTree := (PR 0 0)
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_2813 0 F [T,F] t321 = true := rfl
private def t312 : ShortTree := SN (some h313) t314 t321
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_2813 0 F [F] t312 = true := checkShortTree_node_of h313_ok t314_ok t321_ok
private def t322 : ShortTree := (PR 0 0)
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2813 0 F [T] t322 = true := rfl
private def t311 : ShortTree := SN none t312 t322
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_2813 0 F [] t311 = true := checkShortTree_node_of rfl t312_ok t322_ok
private theorem st_2813_ok : ∃ st mv, certSigmaS10Tbl.get 2813 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2813) (mv := MF 0 F (LS (SW 3590 0 0 0 0 [0,1,2,3,4])) t311) rfl (checkSigmaMove_freeze_of rfl rfl t311_ok)

private def st_2814 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T])] 1)
private def h325 : HereWit := (DF 4)
private theorem h325_ok : checkHereWit certSigmaS10Tbl st_2814 1 [F] h325 = true := rfl
private def h327 : HereWit := (DF 5)
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_2814 1 [F,F] h327 = true := rfl
private def t328 : ShortTree := PF
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_2814 1 F [F,F,F] t328 = true := rfl
private def h330 : HereWit := (DF 4)
private theorem h330_ok : checkHereWit certSigmaS10Tbl st_2814 1 [T,F,F] h330 = true := rfl
private def t331 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HS (SW 3592 0 0 0 0 [0,4,1,3,2]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 2813 0 0 0 0 [0,4,1,3,2]))) PF))) PF) PF))) PF)
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_2814 1 F [F,T,F,F] t331 = true := rfl
private def t332 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_2814 1 F [T,T,F,F] t332 = true := rfl
private def t329 : ShortTree := SN (some h330) t331 t332
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_2814 1 F [T,F,F] t329 = true := checkShortTree_node_of h330_ok t331_ok t332_ok
private def t326 : ShortTree := SN (some h327) t328 t329
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_2814 1 F [F,F] t326 = true := checkShortTree_node_of h327_ok t328_ok t329_ok
private def t333 : ShortTree := (PR 4 0)
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_2814 1 F [T,F] t333 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t333
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_2814 1 F [F] t324 = true := checkShortTree_node_of h325_ok t326_ok t333_ok
private def t334 : ShortTree := (PR 4 0)
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_2814 1 F [T] t334 = true := rfl
private def t323 : ShortTree := SN none t324 t334
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_2814 1 F [] t323 = true := checkShortTree_node_of rfl t324_ok t334_ok
private theorem st_2814_ok : ∃ st mv, certSigmaS10Tbl.get 2814 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2814) (mv := MF 1 F (LS (SW 3591 1 0 0 0 [4,5,7,6,0,1,3,2])) t323) rfl (checkSigmaMove_freeze_of rfl rfl t323_ok)

private def st_2815 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 0)
private def h337 : HereWit := (DF 0)
private theorem h337_ok : checkHereWit certSigmaS10Tbl st_2815 0 [F] h337 = true := rfl
private def h339 : HereWit := (DF 1)
private theorem h339_ok : checkHereWit certSigmaS10Tbl st_2815 0 [F,F] h339 = true := rfl
private def t340 : ShortTree := PF
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_2815 0 F [F,F,F] t340 = true := rfl
private def h342 : HereWit := (DF 0)
private theorem h342_ok : checkHereWit certSigmaS10Tbl st_2815 0 [T,F,F] h342 = true := rfl
private def t343 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_2815 0 F [F,T,F,F] t343 = true := rfl
private def t344 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_2815 0 F [T,T,F,F] t344 = true := rfl
private def t341 : ShortTree := SN (some h342) t343 t344
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_2815 0 F [T,F,F] t341 = true := checkShortTree_node_of h342_ok t343_ok t344_ok
private def t338 : ShortTree := SN (some h339) t340 t341
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_2815 0 F [F,F] t338 = true := checkShortTree_node_of h339_ok t340_ok t341_ok
private def t345 : ShortTree := (PR 0 0)
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_2815 0 F [T,F] t345 = true := rfl
private def t336 : ShortTree := SN (some h337) t338 t345
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_2815 0 F [F] t336 = true := checkShortTree_node_of h337_ok t338_ok t345_ok
private def t346 : ShortTree := (PR 0 0)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_2815 0 F [T] t346 = true := rfl
private def t335 : ShortTree := SN none t336 t346
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_2815 0 F [] t335 = true := checkShortTree_node_of rfl t336_ok t346_ok
private theorem st_2815_ok : ∃ st mv, certSigmaS10Tbl.get 2815 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2815) (mv := MF 0 F (LS (SW 3593 0 0 0 0 [0,1,2,3,4])) t335) rfl (checkSigmaMove_freeze_of rfl rfl t335_ok)

private def st_2816 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def t347 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3595 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF) (PR 7 0))) (PR 7 0)) (PR 7 0))
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_2816 2 F [] t347 = true := rfl
private theorem st_2816_ok : ∃ st mv, certSigmaS10Tbl.get 2816 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2816) (mv := MF 2 F (LS (SW 3594 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t347) rfl (checkSigmaMove_freeze_of rfl rfl t347_ok)

private def sl6 : List SigmaMove := [
  (MF 1 T (LS (SW 3596 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 5)) PF) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) (PL 4 1)) (PL 4 1))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2817 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 1 T (LS (SW 3597 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) (PL 3 1)) (PL 3 1))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2818 sl7 = true := rfl

private def st_2819 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def h350 : HereWit := (DF 7)
private theorem h350_ok : checkHereWit certSigmaS10Tbl st_2819 2 [F] h350 = true := rfl
private def h352 : HereWit := (DF 7)
private theorem h352_ok : checkHereWit certSigmaS10Tbl st_2819 2 [F,F] h352 = true := rfl
private def t353 : ShortTree := PF
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_2819 2 F [F,F,F] t353 = true := rfl
private def h355 : HereWit := (DF 7)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_2819 2 [T,F,F] h355 = true := rfl
private def t356 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_2819 2 F [F,T,F,F] t356 = true := rfl
private def t357 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3599 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3600 1 0 0 0 [4,7,6,5,0,2,1,3])))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_2819 2 F [T,T,F,F] t357 = true := rfl
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_2819 2 F [T,F,F] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t351 : ShortTree := SN (some h352) t353 t354
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_2819 2 F [F,F] t351 = true := checkShortTree_node_of h352_ok t353_ok t354_ok
private def t358 : ShortTree := (PR 7 0)
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_2819 2 F [T,F] t358 = true := rfl
private def t349 : ShortTree := SN (some h350) t351 t358
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_2819 2 F [F] t349 = true := checkShortTree_node_of h350_ok t351_ok t358_ok
private def t359 : ShortTree := (PR 7 0)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_2819 2 F [T] t359 = true := rfl
private def t348 : ShortTree := SN none t349 t359
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_2819 2 F [] t348 = true := checkShortTree_node_of rfl t349_ok t359_ok
private theorem st_2819_ok : ∃ st mv, certSigmaS10Tbl.get 2819 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2819) (mv := MF 2 F (LS (SW 3598 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t348) rfl (checkSigmaMove_freeze_of rfl rfl t348_ok)

private def st_2820 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def h362 : HereWit := (DF 5)
private theorem h362_ok : checkHereWit certSigmaS10Tbl st_2820 1 [F] h362 = true := rfl
private def h364 : HereWit := (DF 6)
private theorem h364_ok : checkHereWit certSigmaS10Tbl st_2820 1 [F,F] h364 = true := rfl
private def t365 : ShortTree := PF
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_2820 1 F [F,F,F] t365 = true := rfl
private def h367 : HereWit := (DF 5)
private theorem h367_ok : checkHereWit certSigmaS10Tbl st_2820 1 [T,F,F] h367 = true := rfl
private def t368 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 4)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_2820 1 F [F,T,F,F] t368 = true := rfl
private def t369 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (HS (SW 3586 0 0 0 0 [0,1,2,3,4])))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_2820 1 F [T,T,F,F] t369 = true := rfl
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_2820 1 F [T,F,F] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t363 : ShortTree := SN (some h364) t365 t366
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_2820 1 F [F,F] t363 = true := checkShortTree_node_of h364_ok t365_ok t366_ok
private def t370 : ShortTree := (PR 5 0)
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_2820 1 F [T,F] t370 = true := rfl
private def t361 : ShortTree := SN (some h362) t363 t370
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_2820 1 F [F] t361 = true := checkShortTree_node_of h362_ok t363_ok t370_ok
private def t371 : ShortTree := (PR 5 0)
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_2820 1 F [T] t371 = true := rfl
private def t360 : ShortTree := SN none t361 t371
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_2820 1 F [] t360 = true := checkShortTree_node_of rfl t361_ok t371_ok
private theorem st_2820_ok : ∃ st mv, certSigmaS10Tbl.get 2820 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2820) (mv := MF 1 F (LS (SW 3601 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t360) rfl (checkSigmaMove_freeze_of rfl rfl t360_ok)

private def st_2821 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 1)
private def h374 : HereWit := (DF 5)
private theorem h374_ok : checkHereWit certSigmaS10Tbl st_2821 1 [F] h374 = true := rfl
private def h376 : HereWit := (DF 5)
private theorem h376_ok : checkHereWit certSigmaS10Tbl st_2821 1 [F,F] h376 = true := rfl
private def t377 : ShortTree := PF
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_2821 1 F [F,F,F] t377 = true := rfl
private def h379 : HereWit := (DF 5)
private theorem h379_ok : checkHereWit certSigmaS10Tbl st_2821 1 [T,F,F] h379 = true := rfl
private def t380 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_2821 1 F [F,T,F,F] t380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 4)) (SN (some (HS (SW 3603 0 0 0 0 [0,1,4,2,3]))) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_2821 1 F [T,T,F,F] t381 = true := rfl
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_2821 1 F [T,F,F] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def t375 : ShortTree := SN (some h376) t377 t378
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_2821 1 F [F,F] t375 = true := checkShortTree_node_of h376_ok t377_ok t378_ok
private def t382 : ShortTree := (PR 5 0)
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_2821 1 F [T,F] t382 = true := rfl
private def t373 : ShortTree := SN (some h374) t375 t382
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_2821 1 F [F] t373 = true := checkShortTree_node_of h374_ok t375_ok t382_ok
private def t383 : ShortTree := (PR 5 0)
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_2821 1 F [T] t383 = true := rfl
private def t372 : ShortTree := SN none t373 t383
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_2821 1 F [] t372 = true := checkShortTree_node_of rfl t373_ok t383_ok
private theorem st_2821_ok : ∃ st mv, certSigmaS10Tbl.get 2821 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2821) (mv := MF 1 F (LS (SW 3602 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t372) rfl (checkSigmaMove_freeze_of rfl rfl t372_ok)

private def st_2822 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 1)
private def h386 : HereWit := (DF 4)
private theorem h386_ok : checkHereWit certSigmaS10Tbl st_2822 1 [F] h386 = true := rfl
private def h388 : HereWit := (DF 4)
private theorem h388_ok : checkHereWit certSigmaS10Tbl st_2822 1 [F,F] h388 = true := rfl
private def t389 : ShortTree := PF
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_2822 1 F [F,F,F] t389 = true := rfl
private def h391 : HereWit := (DF 4)
private theorem h391_ok : checkHereWit certSigmaS10Tbl st_2822 1 [T,F,F] h391 = true := rfl
private def t392 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_2822 1 F [F,T,F,F] t392 = true := rfl
private def t393 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2815 0 0 0 0 [4,0,1,3,2]))) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_2822 1 F [T,T,F,F] t393 = true := rfl
private def t390 : ShortTree := SN (some h391) t392 t393
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_2822 1 F [T,F,F] t390 = true := checkShortTree_node_of h391_ok t392_ok t393_ok
private def t387 : ShortTree := SN (some h388) t389 t390
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_2822 1 F [F,F] t387 = true := checkShortTree_node_of h388_ok t389_ok t390_ok
private def t394 : ShortTree := (PR 4 0)
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_2822 1 F [T,F] t394 = true := rfl
private def t385 : ShortTree := SN (some h386) t387 t394
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_2822 1 F [F] t385 = true := checkShortTree_node_of h386_ok t387_ok t394_ok
private def t395 : ShortTree := (PR 4 0)
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_2822 1 F [T] t395 = true := rfl
private def t384 : ShortTree := SN none t385 t395
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_2822 1 F [] t384 = true := checkShortTree_node_of rfl t385_ok t395_ok
private theorem st_2822_ok : ∃ st mv, certSigmaS10Tbl.get 2822 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2822) (mv := MF 1 F (LS (SW 3604 0 1 0 0 [0,1,2,3,4,5,6,7])) t384) rfl (checkSigmaMove_freeze_of rfl rfl t384_ok)

private def st_2823 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 0)
private def h398 : HereWit := (DF 0)
private theorem h398_ok : checkHereWit certSigmaS10Tbl st_2823 0 [F] h398 = true := rfl
private def h400 : HereWit := (DF 1)
private theorem h400_ok : checkHereWit certSigmaS10Tbl st_2823 0 [F,F] h400 = true := rfl
private def t401 : ShortTree := PF
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_2823 0 F [F,F,F] t401 = true := rfl
private def h403 : HereWit := (DF 0)
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_2823 0 [T,F,F] h403 = true := rfl
private def t404 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_2823 0 F [F,T,F,F] t404 = true := rfl
private def t405 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_2823 0 F [T,T,F,F] t405 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t405
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_2823 0 F [T,F,F] t402 = true := checkShortTree_node_of h403_ok t404_ok t405_ok
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_2823 0 F [F,F] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t406 : ShortTree := (PR 0 0)
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_2823 0 F [T,F] t406 = true := rfl
private def t397 : ShortTree := SN (some h398) t399 t406
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_2823 0 F [F] t397 = true := checkShortTree_node_of h398_ok t399_ok t406_ok
private def t407 : ShortTree := (PR 0 0)
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_2823 0 F [T] t407 = true := rfl
private def t396 : ShortTree := SN none t397 t407
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_2823 0 F [] t396 = true := checkShortTree_node_of rfl t397_ok t407_ok
private theorem st_2823_ok : ∃ st mv, certSigmaS10Tbl.get 2823 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2823) (mv := MF 0 F (LS (SW 3605 0 0 0 0 [0,1,2,3,4])) t396) rfl (checkSigmaMove_freeze_of rfl rfl t396_ok)

private def st_2824 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 3)
private def t408 : ShortTree := (SN none (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 9 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (HS (SW 3607 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SL (DF 3)))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1)))
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_2824 2 T [] t408 = true := rfl
private theorem st_2824_ok : ∃ st mv, certSigmaS10Tbl.get 2824 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2824) (mv := MF 2 T (LS (SW 3606 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t408) rfl (checkSigmaMove_freeze_of rfl rfl t408_ok)

private def sl8 : List SigmaMove := [
  (MF 1 F (LS (SW 3608 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) (PR 4 2))) (PR 5 0))),
  (MF 1 F (LS (SW 3609 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) (PR 3 2))) (PR 4 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 2825 sl8 = true := rfl

private def st_2827 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T])] 3)
private def h411 : HereWit := (DF 7)
private theorem h411_ok : checkHereWit certSigmaS10Tbl st_2827 2 [F] h411 = true := rfl
private def h413 : HereWit := (DF 7)
private theorem h413_ok : checkHereWit certSigmaS10Tbl st_2827 2 [F,F] h413 = true := rfl
private def t414 : ShortTree := PF
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_2827 2 F [F,F,F] t414 = true := rfl
private def h416 : HereWit := (DF 7)
private theorem h416_ok : checkHereWit certSigmaS10Tbl st_2827 2 [T,F,F] h416 = true := rfl
private def t417 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (HS (SW 3611 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF))) PF) PF))) PF)
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_2827 2 F [F,T,F,F] t417 = true := rfl
private def t418 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3580 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 3)) (SN (some (HS (SW 2817 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_2827 2 F [T,T,F,F] t418 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t418
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_2827 2 F [T,F,F] t415 = true := checkShortTree_node_of h416_ok t417_ok t418_ok
private def t412 : ShortTree := SN (some h413) t414 t415
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_2827 2 F [F,F] t412 = true := checkShortTree_node_of h413_ok t414_ok t415_ok
private def t419 : ShortTree := (PR 7 0)
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_2827 2 F [T,F] t419 = true := rfl
private def t410 : ShortTree := SN (some h411) t412 t419
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_2827 2 F [F] t410 = true := checkShortTree_node_of h411_ok t412_ok t419_ok
private def t420 : ShortTree := (PR 7 0)
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_2827 2 F [T] t420 = true := rfl
private def t409 : ShortTree := SN none t410 t420
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_2827 2 F [] t409 = true := checkShortTree_node_of rfl t410_ok t420_ok
private theorem st_2827_ok : ∃ st mv, certSigmaS10Tbl.get 2827 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2827) (mv := MF 2 F (LS (SW 3610 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t409) rfl (checkSigmaMove_freeze_of rfl rfl t409_ok)

private def st_2828 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T])] 1)
private def h423 : HereWit := (DF 4)
private theorem h423_ok : checkHereWit certSigmaS10Tbl st_2828 1 [F] h423 = true := rfl
private def h425 : HereWit := (DF 5)
private theorem h425_ok : checkHereWit certSigmaS10Tbl st_2828 1 [F,F] h425 = true := rfl
private def t426 : ShortTree := PF
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_2828 1 F [F,F,F] t426 = true := rfl
private def h428 : HereWit := (DF 4)
private theorem h428_ok : checkHereWit certSigmaS10Tbl st_2828 1 [T,F,F] h428 = true := rfl
private def t429 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 3613 0 0 0 0 [4,0,1,3,2]))) PF))) PF) PF))) PF)
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_2828 1 F [F,T,F,F] t429 = true := rfl
private def t430 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 5))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_2828 1 F [T,T,F,F] t430 = true := rfl
private def t427 : ShortTree := SN (some h428) t429 t430
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_2828 1 F [T,F,F] t427 = true := checkShortTree_node_of h428_ok t429_ok t430_ok
private def t424 : ShortTree := SN (some h425) t426 t427
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_2828 1 F [F,F] t424 = true := checkShortTree_node_of h425_ok t426_ok t427_ok
private def t431 : ShortTree := (PR 4 0)
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_2828 1 F [T,F] t431 = true := rfl
private def t422 : ShortTree := SN (some h423) t424 t431
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_2828 1 F [F] t422 = true := checkShortTree_node_of h423_ok t424_ok t431_ok
private def t432 : ShortTree := (PR 4 0)
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_2828 1 F [T] t432 = true := rfl
private def t421 : ShortTree := SN none t422 t432
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_2828 1 F [] t421 = true := checkShortTree_node_of rfl t422_ok t432_ok
private theorem st_2828_ok : ∃ st mv, certSigmaS10Tbl.get 2828 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2828) (mv := MF 1 F (LS (SW 3612 1 0 0 0 [4,5,7,6,0,3,1,2])) t421) rfl (checkSigmaMove_freeze_of rfl rfl t421_ok)

private def sl9 : List SigmaMove := [
  (MF 1 T (LS (SW 3614 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) (PL 3 1)) (PL 3 1))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 2829 sl9 = true := rfl

private def st_2830 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T])] 3)
private def h435 : HereWit := (DF 7)
private theorem h435_ok : checkHereWit certSigmaS10Tbl st_2830 2 [F] h435 = true := rfl
private def h437 : HereWit := (DF 7)
private theorem h437_ok : checkHereWit certSigmaS10Tbl st_2830 2 [F,F] h437 = true := rfl
private def t438 : ShortTree := PF
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_2830 2 F [F,F,F] t438 = true := rfl
private def h440 : HereWit := (DF 7)
private theorem h440_ok : checkHereWit certSigmaS10Tbl st_2830 2 [T,F,F] h440 = true := rfl
private def t441 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3616 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (HS (SW 2821 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF))) PF) PF))) PF)
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_2830 2 F [F,T,F,F] t441 = true := rfl
private def t442 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3581 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_2830 2 F [T,T,F,F] t442 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_2830 2 F [T,F,F] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_2830 2 F [F,F] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t443 : ShortTree := (PR 7 0)
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_2830 2 F [T,F] t443 = true := rfl
private def t434 : ShortTree := SN (some h435) t436 t443
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_2830 2 F [F] t434 = true := checkShortTree_node_of h435_ok t436_ok t443_ok
private def t444 : ShortTree := (PR 7 0)
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_2830 2 F [T] t444 = true := rfl
private def t433 : ShortTree := SN none t434 t444
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_2830 2 F [] t433 = true := checkShortTree_node_of rfl t434_ok t444_ok
private theorem st_2830_ok : ∃ st mv, certSigmaS10Tbl.get 2830 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2830) (mv := MF 2 F (LS (SW 3615 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t433) rfl (checkSigmaMove_freeze_of rfl rfl t433_ok)

private def st_2831 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def h447 : HereWit := (DF 4)
private theorem h447_ok : checkHereWit certSigmaS10Tbl st_2831 1 [F] h447 = true := rfl
private def h449 : HereWit := (DF 4)
private theorem h449_ok : checkHereWit certSigmaS10Tbl st_2831 1 [F,F] h449 = true := rfl
private def t450 : ShortTree := PF
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_2831 1 F [F,F,F] t450 = true := rfl
private def h452 : HereWit := (DF 4)
private theorem h452_ok : checkHereWit certSigmaS10Tbl st_2831 1 [T,F,F] h452 = true := rfl
private def t453 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_2831 1 F [F,T,F,F] t453 = true := rfl
private def t454 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 3584 0 0 0 0 [4,0,3,1,2]))) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_2831 1 F [T,T,F,F] t454 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t454
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_2831 1 F [T,F,F] t451 = true := checkShortTree_node_of h452_ok t453_ok t454_ok
private def t448 : ShortTree := SN (some h449) t450 t451
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_2831 1 F [F,F] t448 = true := checkShortTree_node_of h449_ok t450_ok t451_ok
private def t455 : ShortTree := (PR 4 0)
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_2831 1 F [T,F] t455 = true := rfl
private def t446 : ShortTree := SN (some h447) t448 t455
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_2831 1 F [F] t446 = true := checkShortTree_node_of h447_ok t448_ok t455_ok
private def t456 : ShortTree := (PR 4 0)
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_2831 1 F [T] t456 = true := rfl
private def t445 : ShortTree := SN none t446 t456
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_2831 1 F [] t445 = true := checkShortTree_node_of rfl t446_ok t456_ok
private theorem st_2831_ok : ∃ st mv, certSigmaS10Tbl.get 2831 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2831) (mv := MF 1 F (LS (SW 3617 1 0 0 0 [4,5,7,6,0,3,1,2])) t445) rfl (checkSigmaMove_freeze_of rfl rfl t445_ok)

private def st_2832 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T])] 1)
private def h459 : HereWit := (DF 4)
private theorem h459_ok : checkHereWit certSigmaS10Tbl st_2832 1 [F] h459 = true := rfl
private def h461 : HereWit := (DF 5)
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_2832 1 [F,F] h461 = true := rfl
private def t462 : ShortTree := PF
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_2832 1 F [F,F,F] t462 = true := rfl
private def h464 : HereWit := (DF 4)
private theorem h464_ok : checkHereWit certSigmaS10Tbl st_2832 1 [T,F,F] h464 = true := rfl
private def t465 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HS (SW 3619 0 0 0 0 [4,0,1,3,2]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 3603 0 0 0 0 [4,0,1,3,2]))) PF))) PF) PF))) PF)
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_2832 1 F [F,T,F,F] t465 = true := rfl
private def t466 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_2832 1 F [T,T,F,F] t466 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t466
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_2832 1 F [T,F,F] t463 = true := checkShortTree_node_of h464_ok t465_ok t466_ok
private def t460 : ShortTree := SN (some h461) t462 t463
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_2832 1 F [F,F] t460 = true := checkShortTree_node_of h461_ok t462_ok t463_ok
private def t467 : ShortTree := (PR 4 0)
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_2832 1 F [T,F] t467 = true := rfl
private def t458 : ShortTree := SN (some h459) t460 t467
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_2832 1 F [F] t458 = true := checkShortTree_node_of h459_ok t460_ok t467_ok
private def t468 : ShortTree := (PR 4 0)
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_2832 1 F [T] t468 = true := rfl
private def t457 : ShortTree := SN none t458 t468
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_2832 1 F [] t457 = true := checkShortTree_node_of rfl t458_ok t468_ok
private theorem st_2832_ok : ∃ st mv, certSigmaS10Tbl.get 2832 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2832) (mv := MF 1 F (LS (SW 3618 1 0 0 0 [4,5,7,6,0,3,1,2])) t457) rfl (checkSigmaMove_freeze_of rfl rfl t457_ok)

private def st_2833 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def t469 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3621 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 7 0))
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_2833 2 F [] t469 = true := rfl
private theorem st_2833_ok : ∃ st mv, certSigmaS10Tbl.get 2833 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2833) (mv := MF 2 F (LS (SW 3620 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t469) rfl (checkSigmaMove_freeze_of rfl rfl t469_ok)

private def st_2834 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[F],[F]] [F] [])] 15)
private def d470_tl : List DesubTree := []
private theorem d470_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 11 d470_tl = true := rfl
private def d471_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d471_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 10) 1 F 2 d471_tl = true := rfl
private def d472_tl : List DesubTree := []
private theorem d472_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 11 d472_tl = true := rfl
private def d473_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d473_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 10) 2 F 2 d473_tl = true := rfl
private def d474_tl : List DesubTree := []
private theorem d474_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 11 d474_tl = true := rfl
private def d475_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d475_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 10) 0 F 2 d475_tl = true := rfl
private def d476 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 668 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d476_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 10).setP 0 1) d476 = true := rfl
private def d475_l1 : List DesubTree := d476 :: d475_tl
private theorem d475_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 10) 0 F 1 d475_l1 = true := checkDesubChildren_cons_of d476_ok d475_tl_ok
private def d477 : DesubTree := (DG 0 0)
private theorem d477_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 10).setP 0 0) d477 = true := rfl
private def d475_l0 : List DesubTree := d477 :: d475_l1
private theorem d475_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 10) 0 F 0 d475_l0 = true := checkDesubChildren_cons_of d477_ok d475_l1_ok
private def d475 : DesubTree := BP 0 d475_l0
private theorem d475_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 10) d475 = true := checkDesubTree_branchP_of rfl d475_l0_ok
private def d474_l10 : List DesubTree := d475 :: d474_tl
private theorem d474_l10_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 10 d474_l10 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d478 : DesubTree := (DG 4 1)
private theorem d478_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 9) d478 = true := rfl
private def d474_l9 : List DesubTree := d478 :: d474_l10
private theorem d474_l9_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 9 d474_l9 = true := checkDesubChildren_cons_of d478_ok d474_l10_ok
private def d479_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d479_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 8) 0 F 2 d479_tl = true := rfl
private def d480 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 665 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d480_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 8).setP 0 1) d480 = true := rfl
private def d479_l1 : List DesubTree := d480 :: d479_tl
private theorem d479_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 8) 0 F 1 d479_l1 = true := checkDesubChildren_cons_of d480_ok d479_tl_ok
private def d481 : DesubTree := (DG 0 0)
private theorem d481_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 8).setP 0 0) d481 = true := rfl
private def d479_l0 : List DesubTree := d481 :: d479_l1
private theorem d479_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 8) 0 F 0 d479_l0 = true := checkDesubChildren_cons_of d481_ok d479_l1_ok
private def d479 : DesubTree := BP 0 d479_l0
private theorem d479_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 8) d479 = true := checkDesubTree_branchP_of rfl d479_l0_ok
private def d474_l8 : List DesubTree := d479 :: d474_l9
private theorem d474_l8_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 8 d474_l8 = true := checkDesubChildren_cons_of d479_ok d474_l9_ok
private def d482 : DesubTree := (DL 3)
private theorem d482_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 7) d482 = true := rfl
private def d474_l7 : List DesubTree := d482 :: d474_l8
private theorem d474_l7_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 7 d474_l7 = true := checkDesubChildren_cons_of d482_ok d474_l8_ok
private def d483 : DesubTree := (DG 4 1)
private theorem d483_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 6) d483 = true := rfl
private def d474_l6 : List DesubTree := d483 :: d474_l7
private theorem d474_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 6 d474_l6 = true := checkDesubChildren_cons_of d483_ok d474_l7_ok
private def d484 : DesubTree := (DG 4 1)
private theorem d484_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 5) d484 = true := rfl
private def d474_l5 : List DesubTree := d484 :: d474_l6
private theorem d474_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 5 d474_l5 = true := checkDesubChildren_cons_of d484_ok d474_l6_ok
private def d485 : DesubTree := (DL 3)
private theorem d485_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 4) d485 = true := rfl
private def d474_l4 : List DesubTree := d485 :: d474_l5
private theorem d474_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 4 d474_l4 = true := checkDesubChildren_cons_of d485_ok d474_l5_ok
private def d486 : DesubTree := (DG 4 1)
private theorem d486_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 3) d486 = true := rfl
private def d474_l3 : List DesubTree := d486 :: d474_l4
private theorem d474_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 3 d474_l3 = true := checkDesubChildren_cons_of d486_ok d474_l4_ok
private def d487 : DesubTree := (DG 4 1)
private theorem d487_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 2) d487 = true := rfl
private def d474_l2 : List DesubTree := d487 :: d474_l3
private theorem d474_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 2 d474_l2 = true := checkDesubChildren_cons_of d487_ok d474_l3_ok
private def d488 : DesubTree := (DL 3)
private theorem d488_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 1) d488 = true := rfl
private def d474_l1 : List DesubTree := d488 :: d474_l2
private theorem d474_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 1 d474_l1 = true := checkDesubChildren_cons_of d488_ok d474_l2_ok
private def d489 : DesubTree := (DL 3)
private theorem d489_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1).setS 1 0) d489 = true := rfl
private def d474_l0 : List DesubTree := d489 :: d474_l1
private theorem d474_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) 1 T 0 d474_l0 = true := checkDesubChildren_cons_of d489_ok d474_l1_ok
private def d474 : DesubTree := BS 1 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 1) d474 = true := checkDesubTree_branchS_of rfl d474_l0_ok
private def d473_l1 : List DesubTree := d474 :: d473_tl
private theorem d473_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 10) 2 F 1 d473_l1 = true := checkDesubChildren_cons_of d474_ok d473_tl_ok
private def d490 : DesubTree := (DG 1 1)
private theorem d490_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 10).setP 2 0) d490 = true := rfl
private def d473_l0 : List DesubTree := d490 :: d473_l1
private theorem d473_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 10) 2 F 0 d473_l0 = true := checkDesubChildren_cons_of d490_ok d473_l1_ok
private def d473 : DesubTree := BP 2 d473_l0
private theorem d473_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 10) d473 = true := checkDesubTree_branchP_of rfl d473_l0_ok
private def d472_l10 : List DesubTree := d473 :: d472_tl
private theorem d472_l10_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 10 d472_l10 = true := checkDesubChildren_cons_of d473_ok d472_tl_ok
private def d491 : DesubTree := (DG 5 0)
private theorem d491_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 9) d491 = true := rfl
private def d472_l9 : List DesubTree := d491 :: d472_l10
private theorem d472_l9_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 9 d472_l9 = true := checkDesubChildren_cons_of d491_ok d472_l10_ok
private def d492_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d492_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 8) 2 F 2 d492_tl = true := rfl
private def d493_tl : List DesubTree := []
private theorem d493_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 11 d493_tl = true := rfl
private def d494_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d494_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 10) 0 F 2 d494_tl = true := rfl
private def d495 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 667 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 668 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d495_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 10).setP 0 1) d495 = true := rfl
private def d494_l1 : List DesubTree := d495 :: d494_tl
private theorem d494_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 10) 0 F 1 d494_l1 = true := checkDesubChildren_cons_of d495_ok d494_tl_ok
private def d496 : DesubTree := (DG 0 0)
private theorem d496_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 10).setP 0 0) d496 = true := rfl
private def d494_l0 : List DesubTree := d496 :: d494_l1
private theorem d494_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 10) 0 F 0 d494_l0 = true := checkDesubChildren_cons_of d496_ok d494_l1_ok
private def d494 : DesubTree := BP 0 d494_l0
private theorem d494_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 10) d494 = true := checkDesubTree_branchP_of rfl d494_l0_ok
private def d493_l10 : List DesubTree := d494 :: d493_tl
private theorem d493_l10_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 10 d493_l10 = true := checkDesubChildren_cons_of d494_ok d493_tl_ok
private def d497 : DesubTree := (DG 4 1)
private theorem d497_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 9) d497 = true := rfl
private def d493_l9 : List DesubTree := d497 :: d493_l10
private theorem d493_l9_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 9 d493_l9 = true := checkDesubChildren_cons_of d497_ok d493_l10_ok
private def d498_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d498_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 8) 0 F 2 d498_tl = true := rfl
private def d499 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 662 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 663 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d499_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 8).setP 0 1) d499 = true := rfl
private def d498_l1 : List DesubTree := d499 :: d498_tl
private theorem d498_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 8) 0 F 1 d498_l1 = true := checkDesubChildren_cons_of d499_ok d498_tl_ok
private def d500 : DesubTree := (DG 0 0)
private theorem d500_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 8).setP 0 0) d500 = true := rfl
private def d498_l0 : List DesubTree := d500 :: d498_l1
private theorem d498_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 8) 0 F 0 d498_l0 = true := checkDesubChildren_cons_of d500_ok d498_l1_ok
private def d498 : DesubTree := BP 0 d498_l0
private theorem d498_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 8) d498 = true := checkDesubTree_branchP_of rfl d498_l0_ok
private def d493_l8 : List DesubTree := d498 :: d493_l9
private theorem d493_l8_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 8 d493_l8 = true := checkDesubChildren_cons_of d498_ok d493_l9_ok
private def d501 : DesubTree := (DL 3)
private theorem d501_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 7) d501 = true := rfl
private def d493_l7 : List DesubTree := d501 :: d493_l8
private theorem d493_l7_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 7 d493_l7 = true := checkDesubChildren_cons_of d501_ok d493_l8_ok
private def d502 : DesubTree := (DG 4 1)
private theorem d502_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 6) d502 = true := rfl
private def d493_l6 : List DesubTree := d502 :: d493_l7
private theorem d493_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 6 d493_l6 = true := checkDesubChildren_cons_of d502_ok d493_l7_ok
private def d503 : DesubTree := (DG 4 1)
private theorem d503_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 5) d503 = true := rfl
private def d493_l5 : List DesubTree := d503 :: d493_l6
private theorem d493_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 5 d493_l5 = true := checkDesubChildren_cons_of d503_ok d493_l6_ok
private def d504 : DesubTree := (DL 3)
private theorem d504_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 4) d504 = true := rfl
private def d493_l4 : List DesubTree := d504 :: d493_l5
private theorem d493_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 4 d493_l4 = true := checkDesubChildren_cons_of d504_ok d493_l5_ok
private def d505 : DesubTree := (DG 4 1)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 3) d505 = true := rfl
private def d493_l3 : List DesubTree := d505 :: d493_l4
private theorem d493_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 3 d493_l3 = true := checkDesubChildren_cons_of d505_ok d493_l4_ok
private def d506 : DesubTree := (DG 4 1)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 2) d506 = true := rfl
private def d493_l2 : List DesubTree := d506 :: d493_l3
private theorem d493_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 2 d493_l2 = true := checkDesubChildren_cons_of d506_ok d493_l3_ok
private def d507 : DesubTree := (DL 3)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 1) d507 = true := rfl
private def d493_l1 : List DesubTree := d507 :: d493_l2
private theorem d493_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 1 d493_l1 = true := checkDesubChildren_cons_of d507_ok d493_l2_ok
private def d508 : DesubTree := (DL 3)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1).setS 1 0) d508 = true := rfl
private def d493_l0 : List DesubTree := d508 :: d493_l1
private theorem d493_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) 1 T 0 d493_l0 = true := checkDesubChildren_cons_of d508_ok d493_l1_ok
private def d493 : DesubTree := BS 1 d493_l0
private theorem d493_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 1) d493 = true := checkDesubTree_branchS_of rfl d493_l0_ok
private def d492_l1 : List DesubTree := d493 :: d492_tl
private theorem d492_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 8) 2 F 1 d492_l1 = true := checkDesubChildren_cons_of d493_ok d492_tl_ok
private def d509 : DesubTree := (DG 1 1)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 10).setP 1 1).setS 3 8).setP 2 0) d509 = true := rfl
private def d492_l0 : List DesubTree := d509 :: d492_l1
private theorem d492_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 8) 2 F 0 d492_l0 = true := checkDesubChildren_cons_of d509_ok d492_l1_ok
private def d492 : DesubTree := BP 2 d492_l0
private theorem d492_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 8) d492 = true := checkDesubTree_branchP_of rfl d492_l0_ok
private def d472_l8 : List DesubTree := d492 :: d472_l9
private theorem d472_l8_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 8 d472_l8 = true := checkDesubChildren_cons_of d492_ok d472_l9_ok
private def d510 : DesubTree := (DG 5 0)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 7) d510 = true := rfl
private def d472_l7 : List DesubTree := d510 :: d472_l8
private theorem d472_l7_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 7 d472_l7 = true := checkDesubChildren_cons_of d510_ok d472_l8_ok
private def d511 : DesubTree := (DG 5 0)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 6) d511 = true := rfl
private def d472_l6 : List DesubTree := d511 :: d472_l7
private theorem d472_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 6 d472_l6 = true := checkDesubChildren_cons_of d511_ok d472_l7_ok
private def d512 : DesubTree := (DG 5 0)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 5) d512 = true := rfl
private def d472_l5 : List DesubTree := d512 :: d472_l6
private theorem d472_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 5 d472_l5 = true := checkDesubChildren_cons_of d512_ok d472_l6_ok
private def d513 : DesubTree := (DG 5 0)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 4) d513 = true := rfl
private def d472_l4 : List DesubTree := d513 :: d472_l5
private theorem d472_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 4 d472_l4 = true := checkDesubChildren_cons_of d513_ok d472_l5_ok
private def d514 : DesubTree := (DG 5 0)
private theorem d514_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 3) d514 = true := rfl
private def d472_l3 : List DesubTree := d514 :: d472_l4
private theorem d472_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 3 d472_l3 = true := checkDesubChildren_cons_of d514_ok d472_l4_ok
private def d515 : DesubTree := (DG 5 0)
private theorem d515_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 2) d515 = true := rfl
private def d472_l2 : List DesubTree := d515 :: d472_l3
private theorem d472_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 2 d472_l2 = true := checkDesubChildren_cons_of d515_ok d472_l3_ok
private def d516 : DesubTree := (DG 5 0)
private theorem d516_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 1) d516 = true := rfl
private def d472_l1 : List DesubTree := d516 :: d472_l2
private theorem d472_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 1 d472_l1 = true := checkDesubChildren_cons_of d516_ok d472_l2_ok
private def d517 : DesubTree := (DG 5 0)
private theorem d517_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 10).setP 1 1).setS 3 0) d517 = true := rfl
private def d472_l0 : List DesubTree := d517 :: d472_l1
private theorem d472_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) 3 T 0 d472_l0 = true := checkDesubChildren_cons_of d517_ok d472_l1_ok
private def d472 : DesubTree := BS 3 d472_l0
private theorem d472_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 1) d472 = true := checkDesubTree_branchS_of rfl d472_l0_ok
private def d471_l1 : List DesubTree := d472 :: d471_tl
private theorem d471_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 10) 1 F 1 d471_l1 = true := checkDesubChildren_cons_of d472_ok d471_tl_ok
private def d518 : DesubTree := (DG 0 1)
private theorem d518_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 10).setP 1 0) d518 = true := rfl
private def d471_l0 : List DesubTree := d518 :: d471_l1
private theorem d471_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 10) 1 F 0 d471_l0 = true := checkDesubChildren_cons_of d518_ok d471_l1_ok
private def d471 : DesubTree := BP 1 d471_l0
private theorem d471_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 10) d471 = true := checkDesubTree_branchP_of rfl d471_l0_ok
private def d470_l10 : List DesubTree := d471 :: d470_tl
private theorem d470_l10_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 10 d470_l10 = true := checkDesubChildren_cons_of d471_ok d470_tl_ok
private def d519_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d519_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 9) 1 F 4 d519_tl = true := rfl
private def d520_tl : List DesubTree := [(DG 5 0)]
private theorem d520_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 10 d520_tl = true := rfl
private def d521_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d521_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 9) 2 F 4 d521_tl = true := rfl
private def d522_tl : List DesubTree := [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 1)]
private theorem d522_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 9).setP 1 3).setS 3 9).setP 2 3) 1 T 0 d522_tl = true := rfl
private def d522 : DesubTree := BS 1 d522_tl
private theorem d522_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 9).setP 1 3).setS 3 9).setP 2 3) d522 = true := checkDesubTree_branchS_of rfl d522_tl_ok
private def d521_l3 : List DesubTree := d522 :: d521_tl
private theorem d521_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 9) 2 F 3 d521_l3 = true := checkDesubChildren_cons_of d522_ok d521_tl_ok
private def d523 : DesubTree := (DG 1 1)
private theorem d523_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 9).setP 1 3).setS 3 9).setP 2 2) d523 = true := rfl
private def d521_l2 : List DesubTree := d523 :: d521_l3
private theorem d521_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 9) 2 F 2 d521_l2 = true := checkDesubChildren_cons_of d523_ok d521_l3_ok
private def d524 : DesubTree := (DG 1 1)
private theorem d524_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 9).setP 1 3).setS 3 9).setP 2 1) d524 = true := rfl
private def d521_l1 : List DesubTree := d524 :: d521_l2
private theorem d521_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 9) 2 F 1 d521_l1 = true := checkDesubChildren_cons_of d524_ok d521_l2_ok
private def d525 : DesubTree := (DG 1 1)
private theorem d525_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 9).setP 1 3).setS 3 9).setP 2 0) d525 = true := rfl
private def d521_l0 : List DesubTree := d525 :: d521_l1
private theorem d521_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 9) 2 F 0 d521_l0 = true := checkDesubChildren_cons_of d525_ok d521_l1_ok
private def d521 : DesubTree := BP 2 d521_l0
private theorem d521_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 9) d521 = true := checkDesubTree_branchP_of rfl d521_l0_ok
private def d520_l9 : List DesubTree := d521 :: d520_tl
private theorem d520_l9_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 9 d520_l9 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d526 : DesubTree := (DG 5 0)
private theorem d526_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 8) d526 = true := rfl
private def d520_l8 : List DesubTree := d526 :: d520_l9
private theorem d520_l8_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 8 d520_l8 = true := checkDesubChildren_cons_of d526_ok d520_l9_ok
private def d527 : DesubTree := (DG 5 0)
private theorem d527_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 7) d527 = true := rfl
private def d520_l7 : List DesubTree := d527 :: d520_l8
private theorem d520_l7_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 7 d520_l7 = true := checkDesubChildren_cons_of d527_ok d520_l8_ok
private def d528 : DesubTree := (DG 5 0)
private theorem d528_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 6) d528 = true := rfl
private def d520_l6 : List DesubTree := d528 :: d520_l7
private theorem d520_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 6 d520_l6 = true := checkDesubChildren_cons_of d528_ok d520_l7_ok
private def d529 : DesubTree := (DG 5 0)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 5) d529 = true := rfl
private def d520_l5 : List DesubTree := d529 :: d520_l6
private theorem d520_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 5 d520_l5 = true := checkDesubChildren_cons_of d529_ok d520_l6_ok
private def d530 : DesubTree := (DG 5 0)
private theorem d530_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 4) d530 = true := rfl
private def d520_l4 : List DesubTree := d530 :: d520_l5
private theorem d520_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 4 d520_l4 = true := checkDesubChildren_cons_of d530_ok d520_l5_ok
private def d531 : DesubTree := (DG 5 0)
private theorem d531_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 3) d531 = true := rfl
private def d520_l3 : List DesubTree := d531 :: d520_l4
private theorem d520_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 3 d520_l3 = true := checkDesubChildren_cons_of d531_ok d520_l4_ok
private def d532 : DesubTree := (DG 5 0)
private theorem d532_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 2) d532 = true := rfl
private def d520_l2 : List DesubTree := d532 :: d520_l3
private theorem d520_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 2 d520_l2 = true := checkDesubChildren_cons_of d532_ok d520_l3_ok
private def d533 : DesubTree := (DG 5 0)
private theorem d533_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 1) d533 = true := rfl
private def d520_l1 : List DesubTree := d533 :: d520_l2
private theorem d520_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 1 d520_l1 = true := checkDesubChildren_cons_of d533_ok d520_l2_ok
private def d534 : DesubTree := (DG 5 0)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 9).setP 1 3).setS 3 0) d534 = true := rfl
private def d520_l0 : List DesubTree := d534 :: d520_l1
private theorem d520_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) 3 T 0 d520_l0 = true := checkDesubChildren_cons_of d534_ok d520_l1_ok
private def d520 : DesubTree := BS 3 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 3) d520 = true := checkDesubTree_branchS_of rfl d520_l0_ok
private def d519_l3 : List DesubTree := d520 :: d519_tl
private theorem d519_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 9) 1 F 3 d519_l3 = true := checkDesubChildren_cons_of d520_ok d519_tl_ok
private def d535 : DesubTree := (DG 0 1)
private theorem d535_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 2) d535 = true := rfl
private def d519_l2 : List DesubTree := d535 :: d519_l3
private theorem d519_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 9) 1 F 2 d519_l2 = true := checkDesubChildren_cons_of d535_ok d519_l3_ok
private def d536 : DesubTree := (DG 0 1)
private theorem d536_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 1) d536 = true := rfl
private def d519_l1 : List DesubTree := d536 :: d519_l2
private theorem d519_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 9) 1 F 1 d519_l1 = true := checkDesubChildren_cons_of d536_ok d519_l2_ok
private def d537 : DesubTree := (DG 0 1)
private theorem d537_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 9).setP 1 0) d537 = true := rfl
private def d519_l0 : List DesubTree := d537 :: d519_l1
private theorem d519_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 9) 1 F 0 d519_l0 = true := checkDesubChildren_cons_of d537_ok d519_l1_ok
private def d519 : DesubTree := BP 1 d519_l0
private theorem d519_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 9) d519 = true := checkDesubTree_branchP_of rfl d519_l0_ok
private def d470_l9 : List DesubTree := d519 :: d470_l10
private theorem d470_l9_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 9 d470_l9 = true := checkDesubChildren_cons_of d519_ok d470_l10_ok
private def d538_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d538_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 8) 1 F 2 d538_tl = true := rfl
private def d539_tl : List DesubTree := []
private theorem d539_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 11 d539_tl = true := rfl
private def d540_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d540_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 10) 2 F 2 d540_tl = true := rfl
private def d541_tl : List DesubTree := []
private theorem d541_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 11 d541_tl = true := rfl
private def d542_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d542_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 10) 0 F 2 d542_tl = true := rfl
private def d543 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 663 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 666 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d543_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 10).setP 0 1) d543 = true := rfl
private def d542_l1 : List DesubTree := d543 :: d542_tl
private theorem d542_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 10) 0 F 1 d542_l1 = true := checkDesubChildren_cons_of d543_ok d542_tl_ok
private def d544 : DesubTree := (DG 0 0)
private theorem d544_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 10).setP 0 0) d544 = true := rfl
private def d542_l0 : List DesubTree := d544 :: d542_l1
private theorem d542_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 10) 0 F 0 d542_l0 = true := checkDesubChildren_cons_of d544_ok d542_l1_ok
private def d542 : DesubTree := BP 0 d542_l0
private theorem d542_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 10) d542 = true := checkDesubTree_branchP_of rfl d542_l0_ok
private def d541_l10 : List DesubTree := d542 :: d541_tl
private theorem d541_l10_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 10 d541_l10 = true := checkDesubChildren_cons_of d542_ok d541_tl_ok
private def d545 : DesubTree := (DG 4 1)
private theorem d545_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 9) d545 = true := rfl
private def d541_l9 : List DesubTree := d545 :: d541_l10
private theorem d541_l9_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 9 d541_l9 = true := checkDesubChildren_cons_of d545_ok d541_l10_ok
private def d546_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d546_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 8) 0 F 2 d546_tl = true := rfl
private def d547 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d547_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 8).setP 0 1) d547 = true := rfl
private def d546_l1 : List DesubTree := d547 :: d546_tl
private theorem d546_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 8) 0 F 1 d546_l1 = true := checkDesubChildren_cons_of d547_ok d546_tl_ok
private def d548 : DesubTree := (DG 0 0)
private theorem d548_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 8).setP 0 0) d548 = true := rfl
private def d546_l0 : List DesubTree := d548 :: d546_l1
private theorem d546_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 8) 0 F 0 d546_l0 = true := checkDesubChildren_cons_of d548_ok d546_l1_ok
private def d546 : DesubTree := BP 0 d546_l0
private theorem d546_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 8) d546 = true := checkDesubTree_branchP_of rfl d546_l0_ok
private def d541_l8 : List DesubTree := d546 :: d541_l9
private theorem d541_l8_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 8 d541_l8 = true := checkDesubChildren_cons_of d546_ok d541_l9_ok
private def d549 : DesubTree := (DL 3)
private theorem d549_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 7) d549 = true := rfl
private def d541_l7 : List DesubTree := d549 :: d541_l8
private theorem d541_l7_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 7 d541_l7 = true := checkDesubChildren_cons_of d549_ok d541_l8_ok
private def d550 : DesubTree := (DG 4 1)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 6) d550 = true := rfl
private def d541_l6 : List DesubTree := d550 :: d541_l7
private theorem d541_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 6 d541_l6 = true := checkDesubChildren_cons_of d550_ok d541_l7_ok
private def d551 : DesubTree := (DG 4 1)
private theorem d551_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 5) d551 = true := rfl
private def d541_l5 : List DesubTree := d551 :: d541_l6
private theorem d541_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 5 d541_l5 = true := checkDesubChildren_cons_of d551_ok d541_l6_ok
private def d552 : DesubTree := (DL 3)
private theorem d552_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 4) d552 = true := rfl
private def d541_l4 : List DesubTree := d552 :: d541_l5
private theorem d541_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 4 d541_l4 = true := checkDesubChildren_cons_of d552_ok d541_l5_ok
private def d553 : DesubTree := (DG 4 1)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 3) d553 = true := rfl
private def d541_l3 : List DesubTree := d553 :: d541_l4
private theorem d541_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 3 d541_l3 = true := checkDesubChildren_cons_of d553_ok d541_l4_ok
private def d554 : DesubTree := (DG 4 1)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 2) d554 = true := rfl
private def d541_l2 : List DesubTree := d554 :: d541_l3
private theorem d541_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 2 d541_l2 = true := checkDesubChildren_cons_of d554_ok d541_l3_ok
private def d555 : DesubTree := (DL 3)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 1) d555 = true := rfl
private def d541_l1 : List DesubTree := d555 :: d541_l2
private theorem d541_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 1 d541_l1 = true := checkDesubChildren_cons_of d555_ok d541_l2_ok
private def d556 : DesubTree := (DL 3)
private theorem d556_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1).setS 1 0) d556 = true := rfl
private def d541_l0 : List DesubTree := d556 :: d541_l1
private theorem d541_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) 1 T 0 d541_l0 = true := checkDesubChildren_cons_of d556_ok d541_l1_ok
private def d541 : DesubTree := BS 1 d541_l0
private theorem d541_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 1) d541 = true := checkDesubTree_branchS_of rfl d541_l0_ok
private def d540_l1 : List DesubTree := d541 :: d540_tl
private theorem d540_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 10) 2 F 1 d540_l1 = true := checkDesubChildren_cons_of d541_ok d540_tl_ok
private def d557 : DesubTree := (DG 1 1)
private theorem d557_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 10).setP 2 0) d557 = true := rfl
private def d540_l0 : List DesubTree := d557 :: d540_l1
private theorem d540_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 10) 2 F 0 d540_l0 = true := checkDesubChildren_cons_of d557_ok d540_l1_ok
private def d540 : DesubTree := BP 2 d540_l0
private theorem d540_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 10) d540 = true := checkDesubTree_branchP_of rfl d540_l0_ok
private def d539_l10 : List DesubTree := d540 :: d539_tl
private theorem d539_l10_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 10 d539_l10 = true := checkDesubChildren_cons_of d540_ok d539_tl_ok
private def d558 : DesubTree := (DG 5 0)
private theorem d558_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 9) d558 = true := rfl
private def d539_l9 : List DesubTree := d558 :: d539_l10
private theorem d539_l9_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 9 d539_l9 = true := checkDesubChildren_cons_of d558_ok d539_l10_ok
private def d559_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d559_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 8) 2 F 2 d559_tl = true := rfl
private def d560_tl : List DesubTree := []
private theorem d560_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 11 d560_tl = true := rfl
private def d561_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d561_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 10) 0 F 2 d561_tl = true := rfl
private def d562 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 662 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 665 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d562_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 10).setP 0 1) d562 = true := rfl
private def d561_l1 : List DesubTree := d562 :: d561_tl
private theorem d561_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 10) 0 F 1 d561_l1 = true := checkDesubChildren_cons_of d562_ok d561_tl_ok
private def d563 : DesubTree := (DG 0 0)
private theorem d563_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 10).setP 0 0) d563 = true := rfl
private def d561_l0 : List DesubTree := d563 :: d561_l1
private theorem d561_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 10) 0 F 0 d561_l0 = true := checkDesubChildren_cons_of d563_ok d561_l1_ok
private def d561 : DesubTree := BP 0 d561_l0
private theorem d561_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 10) d561 = true := checkDesubTree_branchP_of rfl d561_l0_ok
private def d560_l10 : List DesubTree := d561 :: d560_tl
private theorem d560_l10_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 10 d560_l10 = true := checkDesubChildren_cons_of d561_ok d560_tl_ok
private def d564 : DesubTree := (DG 4 1)
private theorem d564_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 9) d564 = true := rfl
private def d560_l9 : List DesubTree := d564 :: d560_l10
private theorem d560_l9_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 9 d560_l9 = true := checkDesubChildren_cons_of d564_ok d560_l10_ok
private def d565_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d565_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 8) 0 F 2 d565_tl = true := rfl
private def d566 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DG 2 1),(DN (SW 661 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d566_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 8).setP 0 1) d566 = true := rfl
private def d565_l1 : List DesubTree := d566 :: d565_tl
private theorem d565_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 8) 0 F 1 d565_l1 = true := checkDesubChildren_cons_of d566_ok d565_tl_ok
private def d567 : DesubTree := (DG 0 0)
private theorem d567_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 8).setP 0 0) d567 = true := rfl
private def d565_l0 : List DesubTree := d567 :: d565_l1
private theorem d565_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 8) 0 F 0 d565_l0 = true := checkDesubChildren_cons_of d567_ok d565_l1_ok
private def d565 : DesubTree := BP 0 d565_l0
private theorem d565_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 8) d565 = true := checkDesubTree_branchP_of rfl d565_l0_ok
private def d560_l8 : List DesubTree := d565 :: d560_l9
private theorem d560_l8_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 8 d560_l8 = true := checkDesubChildren_cons_of d565_ok d560_l9_ok
private def d568 : DesubTree := (DL 3)
private theorem d568_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 7) d568 = true := rfl
private def d560_l7 : List DesubTree := d568 :: d560_l8
private theorem d560_l7_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 7 d560_l7 = true := checkDesubChildren_cons_of d568_ok d560_l8_ok
private def d569 : DesubTree := (DG 4 1)
private theorem d569_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 6) d569 = true := rfl
private def d560_l6 : List DesubTree := d569 :: d560_l7
private theorem d560_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 6 d560_l6 = true := checkDesubChildren_cons_of d569_ok d560_l7_ok
private def d570 : DesubTree := (DG 4 1)
private theorem d570_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 5) d570 = true := rfl
private def d560_l5 : List DesubTree := d570 :: d560_l6
private theorem d560_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 5 d560_l5 = true := checkDesubChildren_cons_of d570_ok d560_l6_ok
private def d571 : DesubTree := (DL 3)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 4) d571 = true := rfl
private def d560_l4 : List DesubTree := d571 :: d560_l5
private theorem d560_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 4 d560_l4 = true := checkDesubChildren_cons_of d571_ok d560_l5_ok
private def d572 : DesubTree := (DG 4 1)
private theorem d572_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 3) d572 = true := rfl
private def d560_l3 : List DesubTree := d572 :: d560_l4
private theorem d560_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 3 d560_l3 = true := checkDesubChildren_cons_of d572_ok d560_l4_ok
private def d573 : DesubTree := (DG 4 1)
private theorem d573_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 2) d573 = true := rfl
private def d560_l2 : List DesubTree := d573 :: d560_l3
private theorem d560_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 2 d560_l2 = true := checkDesubChildren_cons_of d573_ok d560_l3_ok
private def d574 : DesubTree := (DL 3)
private theorem d574_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 1) d574 = true := rfl
private def d560_l1 : List DesubTree := d574 :: d560_l2
private theorem d560_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 1 d560_l1 = true := checkDesubChildren_cons_of d574_ok d560_l2_ok
private def d575 : DesubTree := (DL 3)
private theorem d575_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1).setS 1 0) d575 = true := rfl
private def d560_l0 : List DesubTree := d575 :: d560_l1
private theorem d560_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) 1 T 0 d560_l0 = true := checkDesubChildren_cons_of d575_ok d560_l1_ok
private def d560 : DesubTree := BS 1 d560_l0
private theorem d560_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 1) d560 = true := checkDesubTree_branchS_of rfl d560_l0_ok
private def d559_l1 : List DesubTree := d560 :: d559_tl
private theorem d559_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 8) 2 F 1 d559_l1 = true := checkDesubChildren_cons_of d560_ok d559_tl_ok
private def d576 : DesubTree := (DG 1 1)
private theorem d576_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 8).setP 1 1).setS 3 8).setP 2 0) d576 = true := rfl
private def d559_l0 : List DesubTree := d576 :: d559_l1
private theorem d559_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 8) 2 F 0 d559_l0 = true := checkDesubChildren_cons_of d576_ok d559_l1_ok
private def d559 : DesubTree := BP 2 d559_l0
private theorem d559_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 8) d559 = true := checkDesubTree_branchP_of rfl d559_l0_ok
private def d539_l8 : List DesubTree := d559 :: d539_l9
private theorem d539_l8_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 8 d539_l8 = true := checkDesubChildren_cons_of d559_ok d539_l9_ok
private def d577 : DesubTree := (DG 5 0)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 7) d577 = true := rfl
private def d539_l7 : List DesubTree := d577 :: d539_l8
private theorem d539_l7_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 7 d539_l7 = true := checkDesubChildren_cons_of d577_ok d539_l8_ok
private def d578 : DesubTree := (DG 5 0)
private theorem d578_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 6) d578 = true := rfl
private def d539_l6 : List DesubTree := d578 :: d539_l7
private theorem d539_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 6 d539_l6 = true := checkDesubChildren_cons_of d578_ok d539_l7_ok
private def d579 : DesubTree := (DG 5 0)
private theorem d579_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 5) d579 = true := rfl
private def d539_l5 : List DesubTree := d579 :: d539_l6
private theorem d539_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 5 d539_l5 = true := checkDesubChildren_cons_of d579_ok d539_l6_ok
private def d580 : DesubTree := (DG 5 0)
private theorem d580_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 4) d580 = true := rfl
private def d539_l4 : List DesubTree := d580 :: d539_l5
private theorem d539_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 4 d539_l4 = true := checkDesubChildren_cons_of d580_ok d539_l5_ok
private def d581 : DesubTree := (DG 5 0)
private theorem d581_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 3) d581 = true := rfl
private def d539_l3 : List DesubTree := d581 :: d539_l4
private theorem d539_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 3 d539_l3 = true := checkDesubChildren_cons_of d581_ok d539_l4_ok
private def d582 : DesubTree := (DG 5 0)
private theorem d582_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 2) d582 = true := rfl
private def d539_l2 : List DesubTree := d582 :: d539_l3
private theorem d539_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 2 d539_l2 = true := checkDesubChildren_cons_of d582_ok d539_l3_ok
private def d583 : DesubTree := (DG 5 0)
private theorem d583_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 1) d583 = true := rfl
private def d539_l1 : List DesubTree := d583 :: d539_l2
private theorem d539_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 1 d539_l1 = true := checkDesubChildren_cons_of d583_ok d539_l2_ok
private def d584 : DesubTree := (DG 5 0)
private theorem d584_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 8).setP 1 1).setS 3 0) d584 = true := rfl
private def d539_l0 : List DesubTree := d584 :: d539_l1
private theorem d539_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) 3 T 0 d539_l0 = true := checkDesubChildren_cons_of d584_ok d539_l1_ok
private def d539 : DesubTree := BS 3 d539_l0
private theorem d539_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 1) d539 = true := checkDesubTree_branchS_of rfl d539_l0_ok
private def d538_l1 : List DesubTree := d539 :: d538_tl
private theorem d538_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 8) 1 F 1 d538_l1 = true := checkDesubChildren_cons_of d539_ok d538_tl_ok
private def d585 : DesubTree := (DG 0 1)
private theorem d585_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 8).setP 1 0) d585 = true := rfl
private def d538_l0 : List DesubTree := d585 :: d538_l1
private theorem d538_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 8) 1 F 0 d538_l0 = true := checkDesubChildren_cons_of d585_ok d538_l1_ok
private def d538 : DesubTree := BP 1 d538_l0
private theorem d538_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 8) d538 = true := checkDesubTree_branchP_of rfl d538_l0_ok
private def d470_l8 : List DesubTree := d538 :: d470_l9
private theorem d470_l8_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 8 d470_l8 = true := checkDesubChildren_cons_of d538_ok d470_l9_ok
private def d586 : DesubTree := (DL 0)
private theorem d586_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 7) d586 = true := rfl
private def d470_l7 : List DesubTree := d586 :: d470_l8
private theorem d470_l7_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 7 d470_l7 = true := checkDesubChildren_cons_of d586_ok d470_l8_ok
private def d587_tl : List DesubTree := [(DG 0 1)]
private theorem d587_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 6) 1 F 8 d587_tl = true := rfl
private def d588_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d588_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 7) 3 T 7 d588_tl = true := rfl
private def d589_tl : List DesubTree := [(DG 1 1)]
private theorem d589_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 6) 2 F 8 d589_tl = true := rfl
private def d590_tl : List DesubTree := [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d590_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 6).setP 1 7).setS 3 6).setP 2 7) 1 T 0 d590_tl = true := rfl
private def d590 : DesubTree := BS 1 d590_tl
private theorem d590_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 6).setP 1 7).setS 3 6).setP 2 7) d590 = true := checkDesubTree_branchS_of rfl d590_tl_ok
private def d589_l7 : List DesubTree := d590 :: d589_tl
private theorem d589_l7_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 6) 2 F 7 d589_l7 = true := checkDesubChildren_cons_of d590_ok d589_tl_ok
private def d591 : DesubTree := (DG 1 1)
private theorem d591_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 6).setP 1 7).setS 3 6).setP 2 6) d591 = true := rfl
private def d589_l6 : List DesubTree := d591 :: d589_l7
private theorem d589_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 6) 2 F 6 d589_l6 = true := checkDesubChildren_cons_of d591_ok d589_l7_ok
private def d592 : DesubTree := (DG 1 1)
private theorem d592_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 6).setP 1 7).setS 3 6).setP 2 5) d592 = true := rfl
private def d589_l5 : List DesubTree := d592 :: d589_l6
private theorem d589_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 6) 2 F 5 d589_l5 = true := checkDesubChildren_cons_of d592_ok d589_l6_ok
private def d593 : DesubTree := (DG 1 1)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 6).setP 1 7).setS 3 6).setP 2 4) d593 = true := rfl
private def d589_l4 : List DesubTree := d593 :: d589_l5
private theorem d589_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 6) 2 F 4 d589_l4 = true := checkDesubChildren_cons_of d593_ok d589_l5_ok
private def d594 : DesubTree := (DG 1 1)
private theorem d594_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 6).setP 1 7).setS 3 6).setP 2 3) d594 = true := rfl
private def d589_l3 : List DesubTree := d594 :: d589_l4
private theorem d589_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 6) 2 F 3 d589_l3 = true := checkDesubChildren_cons_of d594_ok d589_l4_ok
private def d595 : DesubTree := (DG 1 1)
private theorem d595_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 6).setP 1 7).setS 3 6).setP 2 2) d595 = true := rfl
private def d589_l2 : List DesubTree := d595 :: d589_l3
private theorem d589_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 6) 2 F 2 d589_l2 = true := checkDesubChildren_cons_of d595_ok d589_l3_ok
private def d596 : DesubTree := (DG 1 1)
private theorem d596_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 6).setP 1 7).setS 3 6).setP 2 1) d596 = true := rfl
private def d589_l1 : List DesubTree := d596 :: d589_l2
private theorem d589_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 6) 2 F 1 d589_l1 = true := checkDesubChildren_cons_of d596_ok d589_l2_ok
private def d597 : DesubTree := (DG 1 1)
private theorem d597_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 6).setP 1 7).setS 3 6).setP 2 0) d597 = true := rfl
private def d589_l0 : List DesubTree := d597 :: d589_l1
private theorem d589_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 6) 2 F 0 d589_l0 = true := checkDesubChildren_cons_of d597_ok d589_l1_ok
private def d589 : DesubTree := BP 2 d589_l0
private theorem d589_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 6) d589 = true := checkDesubTree_branchP_of rfl d589_l0_ok
private def d588_l6 : List DesubTree := d589 :: d588_tl
private theorem d588_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 7) 3 T 6 d588_l6 = true := checkDesubChildren_cons_of d589_ok d588_tl_ok
private def d598 : DesubTree := (DG 5 0)
private theorem d598_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 5) d598 = true := rfl
private def d588_l5 : List DesubTree := d598 :: d588_l6
private theorem d588_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 7) 3 T 5 d588_l5 = true := checkDesubChildren_cons_of d598_ok d588_l6_ok
private def d599 : DesubTree := (DG 5 0)
private theorem d599_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 4) d599 = true := rfl
private def d588_l4 : List DesubTree := d599 :: d588_l5
private theorem d588_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 7) 3 T 4 d588_l4 = true := checkDesubChildren_cons_of d599_ok d588_l5_ok
private def d600 : DesubTree := (DG 5 0)
private theorem d600_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 3) d600 = true := rfl
private def d588_l3 : List DesubTree := d600 :: d588_l4
private theorem d588_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 7) 3 T 3 d588_l3 = true := checkDesubChildren_cons_of d600_ok d588_l4_ok
private def d601 : DesubTree := (DG 5 0)
private theorem d601_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 2) d601 = true := rfl
private def d588_l2 : List DesubTree := d601 :: d588_l3
private theorem d588_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 7) 3 T 2 d588_l2 = true := checkDesubChildren_cons_of d601_ok d588_l3_ok
private def d602 : DesubTree := (DG 5 0)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 1) d602 = true := rfl
private def d588_l1 : List DesubTree := d602 :: d588_l2
private theorem d588_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 7) 3 T 1 d588_l1 = true := checkDesubChildren_cons_of d602_ok d588_l2_ok
private def d603 : DesubTree := (DG 5 0)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 6).setP 1 7).setS 3 0) d603 = true := rfl
private def d588_l0 : List DesubTree := d603 :: d588_l1
private theorem d588_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 7) 3 T 0 d588_l0 = true := checkDesubChildren_cons_of d603_ok d588_l1_ok
private def d588 : DesubTree := BS 3 d588_l0
private theorem d588_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 7) d588 = true := checkDesubTree_branchS_of rfl d588_l0_ok
private def d587_l7 : List DesubTree := d588 :: d587_tl
private theorem d587_l7_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 6) 1 F 7 d587_l7 = true := checkDesubChildren_cons_of d588_ok d587_tl_ok
private def d604 : DesubTree := (DG 0 1)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 6) d604 = true := rfl
private def d587_l6 : List DesubTree := d604 :: d587_l7
private theorem d587_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 6) 1 F 6 d587_l6 = true := checkDesubChildren_cons_of d604_ok d587_l7_ok
private def d605 : DesubTree := (DG 0 1)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 5) d605 = true := rfl
private def d587_l5 : List DesubTree := d605 :: d587_l6
private theorem d587_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 6) 1 F 5 d587_l5 = true := checkDesubChildren_cons_of d605_ok d587_l6_ok
private def d606 : DesubTree := (DG 0 1)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 4) d606 = true := rfl
private def d587_l4 : List DesubTree := d606 :: d587_l5
private theorem d587_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 6) 1 F 4 d587_l4 = true := checkDesubChildren_cons_of d606_ok d587_l5_ok
private def d607 : DesubTree := (DG 0 1)
private theorem d607_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 3) d607 = true := rfl
private def d587_l3 : List DesubTree := d607 :: d587_l4
private theorem d587_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 6) 1 F 3 d587_l3 = true := checkDesubChildren_cons_of d607_ok d587_l4_ok
private def d608 : DesubTree := (DG 0 1)
private theorem d608_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 2) d608 = true := rfl
private def d587_l2 : List DesubTree := d608 :: d587_l3
private theorem d587_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 6) 1 F 2 d587_l2 = true := checkDesubChildren_cons_of d608_ok d587_l3_ok
private def d609 : DesubTree := (DG 0 1)
private theorem d609_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 1) d609 = true := rfl
private def d587_l1 : List DesubTree := d609 :: d587_l2
private theorem d587_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 6) 1 F 1 d587_l1 = true := checkDesubChildren_cons_of d609_ok d587_l2_ok
private def d610 : DesubTree := (DG 0 1)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 6).setP 1 0) d610 = true := rfl
private def d587_l0 : List DesubTree := d610 :: d587_l1
private theorem d587_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 6) 1 F 0 d587_l0 = true := checkDesubChildren_cons_of d610_ok d587_l1_ok
private def d587 : DesubTree := BP 1 d587_l0
private theorem d587_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 6) d587 = true := checkDesubTree_branchP_of rfl d587_l0_ok
private def d470_l6 : List DesubTree := d587 :: d470_l7
private theorem d470_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 6 d470_l6 = true := checkDesubChildren_cons_of d587_ok d470_l7_ok
private def d611_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d611_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 5) 1 F 1 d611_tl = true := rfl
private def d612_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d612_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 5).setP 1 0) 3 T 6 d612_tl = true := rfl
private def d613_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d613_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 5).setP 1 0).setS 3 5) 2 F 1 d613_tl = true := rfl
private def d614_tl : List DesubTree := [(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d614_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0) 1 T 6 d614_tl = true := rfl
private def d615_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d615_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 5) 0 F 1 d615_tl = true := rfl
private def d616 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DN (SW 668 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d616_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 5).setP 0 0) d616 = true := rfl
private def d615_l0 : List DesubTree := d616 :: d615_tl
private theorem d615_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 5) 0 F 0 d615_l0 = true := checkDesubChildren_cons_of d616_ok d615_tl_ok
private def d615 : DesubTree := BP 0 d615_l0
private theorem d615_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 5) d615 = true := checkDesubTree_branchP_of rfl d615_l0_ok
private def d614_l5 : List DesubTree := d615 :: d614_tl
private theorem d614_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0) 1 T 5 d614_l5 = true := checkDesubChildren_cons_of d615_ok d614_tl_ok
private def d617 : DesubTree := (DL 3)
private theorem d617_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 4) d617 = true := rfl
private def d614_l4 : List DesubTree := d617 :: d614_l5
private theorem d614_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0) 1 T 4 d614_l4 = true := checkDesubChildren_cons_of d617_ok d614_l5_ok
private def d618_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d618_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 3) 0 F 1 d618_tl = true := rfl
private def d619 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DN (SW 665 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DN (SW 666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d619_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 3).setP 0 0) d619 = true := rfl
private def d618_l0 : List DesubTree := d619 :: d618_tl
private theorem d618_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 3) 0 F 0 d618_l0 = true := checkDesubChildren_cons_of d619_ok d618_tl_ok
private def d618 : DesubTree := BP 0 d618_l0
private theorem d618_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 3) d618 = true := checkDesubTree_branchP_of rfl d618_l0_ok
private def d614_l3 : List DesubTree := d618 :: d614_l4
private theorem d614_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0) 1 T 3 d614_l3 = true := checkDesubChildren_cons_of d618_ok d614_l4_ok
private def d620 : DesubTree := (DG 4 1)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 2) d620 = true := rfl
private def d614_l2 : List DesubTree := d620 :: d614_l3
private theorem d614_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0) 1 T 2 d614_l2 = true := checkDesubChildren_cons_of d620_ok d614_l3_ok
private def d621 : DesubTree := (DL 3)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 1) d621 = true := rfl
private def d614_l1 : List DesubTree := d621 :: d614_l2
private theorem d614_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0) 1 T 1 d614_l1 = true := checkDesubChildren_cons_of d621_ok d614_l2_ok
private def d622 : DesubTree := (DL 3)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0).setS 1 0) d622 = true := rfl
private def d614_l0 : List DesubTree := d622 :: d614_l1
private theorem d614_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0) 1 T 0 d614_l0 = true := checkDesubChildren_cons_of d622_ok d614_l1_ok
private def d614 : DesubTree := BS 1 d614_l0
private theorem d614_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 5).setP 2 0) d614 = true := checkDesubTree_branchS_of rfl d614_l0_ok
private def d613_l0 : List DesubTree := d614 :: d613_tl
private theorem d613_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 5).setP 1 0).setS 3 5) 2 F 0 d613_l0 = true := checkDesubChildren_cons_of d614_ok d613_tl_ok
private def d613 : DesubTree := BP 2 d613_l0
private theorem d613_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 5).setP 1 0).setS 3 5) d613 = true := checkDesubTree_branchP_of rfl d613_l0_ok
private def d612_l5 : List DesubTree := d613 :: d612_tl
private theorem d612_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 5).setP 1 0) 3 T 5 d612_l5 = true := checkDesubChildren_cons_of d613_ok d612_tl_ok
private def d623 : DesubTree := (DG 5 0)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 5).setP 1 0).setS 3 4) d623 = true := rfl
private def d612_l4 : List DesubTree := d623 :: d612_l5
private theorem d612_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 5).setP 1 0) 3 T 4 d612_l4 = true := checkDesubChildren_cons_of d623_ok d612_l5_ok
private def d624_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d624_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 5).setP 1 0).setS 3 3) 2 F 1 d624_tl = true := rfl
private def d625_tl : List DesubTree := [(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d625_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0) 1 T 6 d625_tl = true := rfl
private def d626_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d626_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 5) 0 F 1 d626_tl = true := rfl
private def d627 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DN (SW 667 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DN (SW 668 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d627_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 5).setP 0 0) d627 = true := rfl
private def d626_l0 : List DesubTree := d627 :: d626_tl
private theorem d626_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 5) 0 F 0 d626_l0 = true := checkDesubChildren_cons_of d627_ok d626_tl_ok
private def d626 : DesubTree := BP 0 d626_l0
private theorem d626_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 5) d626 = true := checkDesubTree_branchP_of rfl d626_l0_ok
private def d625_l5 : List DesubTree := d626 :: d625_tl
private theorem d625_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0) 1 T 5 d625_l5 = true := checkDesubChildren_cons_of d626_ok d625_tl_ok
private def d628 : DesubTree := (DL 3)
private theorem d628_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 4) d628 = true := rfl
private def d625_l4 : List DesubTree := d628 :: d625_l5
private theorem d625_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0) 1 T 4 d625_l4 = true := checkDesubChildren_cons_of d628_ok d625_l5_ok
private def d629_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d629_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 3) 0 F 1 d629_tl = true := rfl
private def d630 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DN (SW 662 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DN (SW 663 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d630_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 3).setP 0 0) d630 = true := rfl
private def d629_l0 : List DesubTree := d630 :: d629_tl
private theorem d629_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 3) 0 F 0 d629_l0 = true := checkDesubChildren_cons_of d630_ok d629_tl_ok
private def d629 : DesubTree := BP 0 d629_l0
private theorem d629_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 3) d629 = true := checkDesubTree_branchP_of rfl d629_l0_ok
private def d625_l3 : List DesubTree := d629 :: d625_l4
private theorem d625_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0) 1 T 3 d625_l3 = true := checkDesubChildren_cons_of d629_ok d625_l4_ok
private def d631 : DesubTree := (DG 4 1)
private theorem d631_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 2) d631 = true := rfl
private def d625_l2 : List DesubTree := d631 :: d625_l3
private theorem d625_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0) 1 T 2 d625_l2 = true := checkDesubChildren_cons_of d631_ok d625_l3_ok
private def d632 : DesubTree := (DL 3)
private theorem d632_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 1) d632 = true := rfl
private def d625_l1 : List DesubTree := d632 :: d625_l2
private theorem d625_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0) 1 T 1 d625_l1 = true := checkDesubChildren_cons_of d632_ok d625_l2_ok
private def d633 : DesubTree := (DL 3)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0).setS 1 0) d633 = true := rfl
private def d625_l0 : List DesubTree := d633 :: d625_l1
private theorem d625_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0) 1 T 0 d625_l0 = true := checkDesubChildren_cons_of d633_ok d625_l1_ok
private def d625 : DesubTree := BS 1 d625_l0
private theorem d625_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 5).setP 1 0).setS 3 3).setP 2 0) d625 = true := checkDesubTree_branchS_of rfl d625_l0_ok
private def d624_l0 : List DesubTree := d625 :: d624_tl
private theorem d624_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 5).setP 1 0).setS 3 3) 2 F 0 d624_l0 = true := checkDesubChildren_cons_of d625_ok d624_tl_ok
private def d624 : DesubTree := BP 2 d624_l0
private theorem d624_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 5).setP 1 0).setS 3 3) d624 = true := checkDesubTree_branchP_of rfl d624_l0_ok
private def d612_l3 : List DesubTree := d624 :: d612_l4
private theorem d612_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 5).setP 1 0) 3 T 3 d612_l3 = true := checkDesubChildren_cons_of d624_ok d612_l4_ok
private def d634 : DesubTree := (DG 5 0)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 5).setP 1 0).setS 3 2) d634 = true := rfl
private def d612_l2 : List DesubTree := d634 :: d612_l3
private theorem d612_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 5).setP 1 0) 3 T 2 d612_l2 = true := checkDesubChildren_cons_of d634_ok d612_l3_ok
private def d635 : DesubTree := (DG 5 0)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 5).setP 1 0).setS 3 1) d635 = true := rfl
private def d612_l1 : List DesubTree := d635 :: d612_l2
private theorem d612_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 5).setP 1 0) 3 T 1 d612_l1 = true := checkDesubChildren_cons_of d635_ok d612_l2_ok
private def d636 : DesubTree := (DG 5 0)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 5).setP 1 0).setS 3 0) d636 = true := rfl
private def d612_l0 : List DesubTree := d636 :: d612_l1
private theorem d612_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 5).setP 1 0) 3 T 0 d612_l0 = true := checkDesubChildren_cons_of d636_ok d612_l1_ok
private def d612 : DesubTree := BS 3 d612_l0
private theorem d612_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 5).setP 1 0) d612 = true := checkDesubTree_branchS_of rfl d612_l0_ok
private def d611_l0 : List DesubTree := d612 :: d611_tl
private theorem d611_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 5) 1 F 0 d611_l0 = true := checkDesubChildren_cons_of d612_ok d611_tl_ok
private def d611 : DesubTree := BP 1 d611_l0
private theorem d611_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 5) d611 = true := checkDesubTree_branchP_of rfl d611_l0_ok
private def d470_l5 : List DesubTree := d611 :: d470_l6
private theorem d470_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 5 d470_l5 = true := checkDesubChildren_cons_of d611_ok d470_l6_ok
private def d637 : DesubTree := (DL 0)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 4) d637 = true := rfl
private def d470_l4 : List DesubTree := d637 :: d470_l5
private theorem d470_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 4 d470_l4 = true := checkDesubChildren_cons_of d637_ok d470_l5_ok
private def d638_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d638_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 3) 1 F 1 d638_tl = true := rfl
private def d639_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d639_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 3).setP 1 0) 3 T 6 d639_tl = true := rfl
private def d640_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d640_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 3).setP 1 0).setS 3 5) 2 F 1 d640_tl = true := rfl
private def d641_tl : List DesubTree := [(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d641_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0) 1 T 6 d641_tl = true := rfl
private def d642_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d642_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 5) 0 F 1 d642_tl = true := rfl
private def d643 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DN (SW 663 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DN (SW 666 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d643_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 5).setP 0 0) d643 = true := rfl
private def d642_l0 : List DesubTree := d643 :: d642_tl
private theorem d642_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 5) 0 F 0 d642_l0 = true := checkDesubChildren_cons_of d643_ok d642_tl_ok
private def d642 : DesubTree := BP 0 d642_l0
private theorem d642_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 5) d642 = true := checkDesubTree_branchP_of rfl d642_l0_ok
private def d641_l5 : List DesubTree := d642 :: d641_tl
private theorem d641_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0) 1 T 5 d641_l5 = true := checkDesubChildren_cons_of d642_ok d641_tl_ok
private def d644 : DesubTree := (DL 3)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 4) d644 = true := rfl
private def d641_l4 : List DesubTree := d644 :: d641_l5
private theorem d641_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0) 1 T 4 d641_l4 = true := checkDesubChildren_cons_of d644_ok d641_l5_ok
private def d645_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d645_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 3) 0 F 1 d645_tl = true := rfl
private def d646 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DN (SW 661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DN (SW 664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d646_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 3).setP 0 0) d646 = true := rfl
private def d645_l0 : List DesubTree := d646 :: d645_tl
private theorem d645_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 3) 0 F 0 d645_l0 = true := checkDesubChildren_cons_of d646_ok d645_tl_ok
private def d645 : DesubTree := BP 0 d645_l0
private theorem d645_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 3) d645 = true := checkDesubTree_branchP_of rfl d645_l0_ok
private def d641_l3 : List DesubTree := d645 :: d641_l4
private theorem d641_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0) 1 T 3 d641_l3 = true := checkDesubChildren_cons_of d645_ok d641_l4_ok
private def d647 : DesubTree := (DG 4 1)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 2) d647 = true := rfl
private def d641_l2 : List DesubTree := d647 :: d641_l3
private theorem d641_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0) 1 T 2 d641_l2 = true := checkDesubChildren_cons_of d647_ok d641_l3_ok
private def d648 : DesubTree := (DL 3)
private theorem d648_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 1) d648 = true := rfl
private def d641_l1 : List DesubTree := d648 :: d641_l2
private theorem d641_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0) 1 T 1 d641_l1 = true := checkDesubChildren_cons_of d648_ok d641_l2_ok
private def d649 : DesubTree := (DL 3)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0).setS 1 0) d649 = true := rfl
private def d641_l0 : List DesubTree := d649 :: d641_l1
private theorem d641_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0) 1 T 0 d641_l0 = true := checkDesubChildren_cons_of d649_ok d641_l1_ok
private def d641 : DesubTree := BS 1 d641_l0
private theorem d641_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 5).setP 2 0) d641 = true := checkDesubTree_branchS_of rfl d641_l0_ok
private def d640_l0 : List DesubTree := d641 :: d640_tl
private theorem d640_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 3).setP 1 0).setS 3 5) 2 F 0 d640_l0 = true := checkDesubChildren_cons_of d641_ok d640_tl_ok
private def d640 : DesubTree := BP 2 d640_l0
private theorem d640_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 3).setP 1 0).setS 3 5) d640 = true := checkDesubTree_branchP_of rfl d640_l0_ok
private def d639_l5 : List DesubTree := d640 :: d639_tl
private theorem d639_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 3).setP 1 0) 3 T 5 d639_l5 = true := checkDesubChildren_cons_of d640_ok d639_tl_ok
private def d650 : DesubTree := (DG 5 0)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 3).setP 1 0).setS 3 4) d650 = true := rfl
private def d639_l4 : List DesubTree := d650 :: d639_l5
private theorem d639_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 3).setP 1 0) 3 T 4 d639_l4 = true := checkDesubChildren_cons_of d650_ok d639_l5_ok
private def d651_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d651_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 3).setP 1 0).setS 3 3) 2 F 1 d651_tl = true := rfl
private def d652_tl : List DesubTree := [(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d652_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0) 1 T 6 d652_tl = true := rfl
private def d653_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d653_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 5) 0 F 1 d653_tl = true := rfl
private def d654 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DN (SW 662 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DN (SW 665 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d654_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 5).setP 0 0) d654 = true := rfl
private def d653_l0 : List DesubTree := d654 :: d653_tl
private theorem d653_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 5) 0 F 0 d653_l0 = true := checkDesubChildren_cons_of d654_ok d653_tl_ok
private def d653 : DesubTree := BP 0 d653_l0
private theorem d653_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 5) d653 = true := checkDesubTree_branchP_of rfl d653_l0_ok
private def d652_l5 : List DesubTree := d653 :: d652_tl
private theorem d652_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0) 1 T 5 d652_l5 = true := checkDesubChildren_cons_of d653_ok d652_tl_ok
private def d655 : DesubTree := (DL 3)
private theorem d655_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 4) d655 = true := rfl
private def d652_l4 : List DesubTree := d655 :: d652_l5
private theorem d652_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0) 1 T 4 d652_l4 = true := checkDesubChildren_cons_of d655_ok d652_l5_ok
private def d656_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d656_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 3) 0 F 1 d656_tl = true := rfl
private def d657 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 3 [(DN (SW 661 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d657_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 3).setP 0 0) d657 = true := rfl
private def d656_l0 : List DesubTree := d657 :: d656_tl
private theorem d656_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 3) 0 F 0 d656_l0 = true := checkDesubChildren_cons_of d657_ok d656_tl_ok
private def d656 : DesubTree := BP 0 d656_l0
private theorem d656_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 3) d656 = true := checkDesubTree_branchP_of rfl d656_l0_ok
private def d652_l3 : List DesubTree := d656 :: d652_l4
private theorem d652_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0) 1 T 3 d652_l3 = true := checkDesubChildren_cons_of d656_ok d652_l4_ok
private def d658 : DesubTree := (DG 4 1)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 2) d658 = true := rfl
private def d652_l2 : List DesubTree := d658 :: d652_l3
private theorem d652_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0) 1 T 2 d652_l2 = true := checkDesubChildren_cons_of d658_ok d652_l3_ok
private def d659 : DesubTree := (DL 3)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 1) d659 = true := rfl
private def d652_l1 : List DesubTree := d659 :: d652_l2
private theorem d652_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0) 1 T 1 d652_l1 = true := checkDesubChildren_cons_of d659_ok d652_l2_ok
private def d660 : DesubTree := (DL 3)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl st_2834 (((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0).setS 1 0) d660 = true := rfl
private def d652_l0 : List DesubTree := d660 :: d652_l1
private theorem d652_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0) 1 T 0 d652_l0 = true := checkDesubChildren_cons_of d660_ok d652_l1_ok
private def d652 : DesubTree := BS 1 d652_l0
private theorem d652_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 3).setP 1 0).setS 3 3).setP 2 0) d652 = true := checkDesubTree_branchS_of rfl d652_l0_ok
private def d651_l0 : List DesubTree := d652 :: d651_tl
private theorem d651_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 3).setP 1 0).setS 3 3) 2 F 0 d651_l0 = true := checkDesubChildren_cons_of d652_ok d651_tl_ok
private def d651 : DesubTree := BP 2 d651_l0
private theorem d651_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 3).setP 1 0).setS 3 3) d651 = true := checkDesubTree_branchP_of rfl d651_l0_ok
private def d639_l3 : List DesubTree := d651 :: d639_l4
private theorem d639_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 3).setP 1 0) 3 T 3 d639_l3 = true := checkDesubChildren_cons_of d651_ok d639_l4_ok
private def d661 : DesubTree := (DG 5 0)
private theorem d661_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 3).setP 1 0).setS 3 2) d661 = true := rfl
private def d639_l2 : List DesubTree := d661 :: d639_l3
private theorem d639_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 3).setP 1 0) 3 T 2 d639_l2 = true := checkDesubChildren_cons_of d661_ok d639_l3_ok
private def d662 : DesubTree := (DG 5 0)
private theorem d662_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 3).setP 1 0).setS 3 1) d662 = true := rfl
private def d639_l1 : List DesubTree := d662 :: d639_l2
private theorem d639_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 3).setP 1 0) 3 T 1 d639_l1 = true := checkDesubChildren_cons_of d662_ok d639_l2_ok
private def d663 : DesubTree := (DG 5 0)
private theorem d663_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 3).setP 1 0).setS 3 0) d663 = true := rfl
private def d639_l0 : List DesubTree := d663 :: d639_l1
private theorem d639_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 3).setP 1 0) 3 T 0 d639_l0 = true := checkDesubChildren_cons_of d663_ok d639_l1_ok
private def d639 : DesubTree := BS 3 d639_l0
private theorem d639_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 3).setP 1 0) d639 = true := checkDesubTree_branchS_of rfl d639_l0_ok
private def d638_l0 : List DesubTree := d639 :: d638_tl
private theorem d638_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 3) 1 F 0 d638_l0 = true := checkDesubChildren_cons_of d639_ok d638_tl_ok
private def d638 : DesubTree := BP 1 d638_l0
private theorem d638_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 3) d638 = true := checkDesubTree_branchP_of rfl d638_l0_ok
private def d470_l3 : List DesubTree := d638 :: d470_l4
private theorem d470_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 3 d470_l3 = true := checkDesubChildren_cons_of d638_ok d470_l4_ok
private def d664_tl : List DesubTree := [(DG 0 1),(DG 0 1)]
private theorem d664_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 2) 1 F 7 d664_tl = true := rfl
private def d665_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d665_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 6) 3 T 3 d665_tl = true := rfl
private def d666_tl : List DesubTree := [(DG 1 1),(DG 1 1)]
private theorem d666_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 2) 2 F 7 d666_tl = true := rfl
private def d667_tl : List DesubTree := [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d667_tl_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((((A0.setS 0 2).setP 1 6).setS 3 2).setP 2 6) 1 T 0 d667_tl = true := rfl
private def d667 : DesubTree := BS 1 d667_tl
private theorem d667_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 2).setP 1 6).setS 3 2).setP 2 6) d667 = true := checkDesubTree_branchS_of rfl d667_tl_ok
private def d666_l6 : List DesubTree := d667 :: d666_tl
private theorem d666_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 2) 2 F 6 d666_l6 = true := checkDesubChildren_cons_of d667_ok d666_tl_ok
private def d668 : DesubTree := (DG 1 1)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 2).setP 1 6).setS 3 2).setP 2 5) d668 = true := rfl
private def d666_l5 : List DesubTree := d668 :: d666_l6
private theorem d666_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 2) 2 F 5 d666_l5 = true := checkDesubChildren_cons_of d668_ok d666_l6_ok
private def d669 : DesubTree := (DG 1 1)
private theorem d669_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 2).setP 1 6).setS 3 2).setP 2 4) d669 = true := rfl
private def d666_l4 : List DesubTree := d669 :: d666_l5
private theorem d666_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 2) 2 F 4 d666_l4 = true := checkDesubChildren_cons_of d669_ok d666_l5_ok
private def d670 : DesubTree := (DG 1 1)
private theorem d670_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 2).setP 1 6).setS 3 2).setP 2 3) d670 = true := rfl
private def d666_l3 : List DesubTree := d670 :: d666_l4
private theorem d666_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 2) 2 F 3 d666_l3 = true := checkDesubChildren_cons_of d670_ok d666_l4_ok
private def d671 : DesubTree := (DG 1 1)
private theorem d671_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 2).setP 1 6).setS 3 2).setP 2 2) d671 = true := rfl
private def d666_l2 : List DesubTree := d671 :: d666_l3
private theorem d666_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 2) 2 F 2 d666_l2 = true := checkDesubChildren_cons_of d671_ok d666_l3_ok
private def d672 : DesubTree := (DG 1 1)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 2).setP 1 6).setS 3 2).setP 2 1) d672 = true := rfl
private def d666_l1 : List DesubTree := d672 :: d666_l2
private theorem d666_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 2) 2 F 1 d666_l1 = true := checkDesubChildren_cons_of d672_ok d666_l2_ok
private def d673 : DesubTree := (DG 1 1)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl st_2834 ((((A0.setS 0 2).setP 1 6).setS 3 2).setP 2 0) d673 = true := rfl
private def d666_l0 : List DesubTree := d673 :: d666_l1
private theorem d666_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 2) 2 F 0 d666_l0 = true := checkDesubChildren_cons_of d673_ok d666_l1_ok
private def d666 : DesubTree := BP 2 d666_l0
private theorem d666_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 2) d666 = true := checkDesubTree_branchP_of rfl d666_l0_ok
private def d665_l2 : List DesubTree := d666 :: d665_tl
private theorem d665_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 6) 3 T 2 d665_l2 = true := checkDesubChildren_cons_of d666_ok d665_tl_ok
private def d674 : DesubTree := (DG 5 0)
private theorem d674_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 1) d674 = true := rfl
private def d665_l1 : List DesubTree := d674 :: d665_l2
private theorem d665_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 6) 3 T 1 d665_l1 = true := checkDesubChildren_cons_of d674_ok d665_l2_ok
private def d675 : DesubTree := (DG 5 0)
private theorem d675_ok : checkDesubTree certSigmaS10Tbl st_2834 (((A0.setS 0 2).setP 1 6).setS 3 0) d675 = true := rfl
private def d665_l0 : List DesubTree := d675 :: d665_l1
private theorem d665_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 6) 3 T 0 d665_l0 = true := checkDesubChildren_cons_of d675_ok d665_l1_ok
private def d665 : DesubTree := BS 3 d665_l0
private theorem d665_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 6) d665 = true := checkDesubTree_branchS_of rfl d665_l0_ok
private def d664_l6 : List DesubTree := d665 :: d664_tl
private theorem d664_l6_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 2) 1 F 6 d664_l6 = true := checkDesubChildren_cons_of d665_ok d664_tl_ok
private def d676 : DesubTree := (DG 0 1)
private theorem d676_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 5) d676 = true := rfl
private def d664_l5 : List DesubTree := d676 :: d664_l6
private theorem d664_l5_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 2) 1 F 5 d664_l5 = true := checkDesubChildren_cons_of d676_ok d664_l6_ok
private def d677 : DesubTree := (DG 0 1)
private theorem d677_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 4) d677 = true := rfl
private def d664_l4 : List DesubTree := d677 :: d664_l5
private theorem d664_l4_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 2) 1 F 4 d664_l4 = true := checkDesubChildren_cons_of d677_ok d664_l5_ok
private def d678 : DesubTree := (DG 0 1)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 3) d678 = true := rfl
private def d664_l3 : List DesubTree := d678 :: d664_l4
private theorem d664_l3_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 2) 1 F 3 d664_l3 = true := checkDesubChildren_cons_of d678_ok d664_l4_ok
private def d679 : DesubTree := (DG 0 1)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 2) d679 = true := rfl
private def d664_l2 : List DesubTree := d679 :: d664_l3
private theorem d664_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 2) 1 F 2 d664_l2 = true := checkDesubChildren_cons_of d679_ok d664_l3_ok
private def d680 : DesubTree := (DG 0 1)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 1) d680 = true := rfl
private def d664_l1 : List DesubTree := d680 :: d664_l2
private theorem d664_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 2) 1 F 1 d664_l1 = true := checkDesubChildren_cons_of d680_ok d664_l2_ok
private def d681 : DesubTree := (DG 0 1)
private theorem d681_ok : checkDesubTree certSigmaS10Tbl st_2834 ((A0.setS 0 2).setP 1 0) d681 = true := rfl
private def d664_l0 : List DesubTree := d681 :: d664_l1
private theorem d664_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 (A0.setS 0 2) 1 F 0 d664_l0 = true := checkDesubChildren_cons_of d681_ok d664_l1_ok
private def d664 : DesubTree := BP 1 d664_l0
private theorem d664_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 2) d664 = true := checkDesubTree_branchP_of rfl d664_l0_ok
private def d470_l2 : List DesubTree := d664 :: d470_l3
private theorem d470_l2_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 2 d470_l2 = true := checkDesubChildren_cons_of d664_ok d470_l3_ok
private def d682 : DesubTree := (DL 0)
private theorem d682_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 1) d682 = true := rfl
private def d470_l1 : List DesubTree := d682 :: d470_l2
private theorem d470_l1_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 1 d470_l1 = true := checkDesubChildren_cons_of d682_ok d470_l2_ok
private def d683 : DesubTree := (DL 0)
private theorem d683_ok : checkDesubTree certSigmaS10Tbl st_2834 (A0.setS 0 0) d683 = true := rfl
private def d470_l0 : List DesubTree := d683 :: d470_l1
private theorem d470_l0_ok : checkDesubChildren certSigmaS10Tbl st_2834 A0 0 T 0 d470_l0 = true := checkDesubChildren_cons_of d683_ok d470_l1_ok
private def d470 : DesubTree := BS 0 d470_l0
private theorem d470_ok : checkDesubTree certSigmaS10Tbl st_2834 A0 d470 = true := checkDesubTree_branchS_of rfl d470_l0_ok
private theorem st_2834_ok : ∃ st mv, certSigmaS10Tbl.get 2834 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2834) (mv := MD d470) rfl (checkSigmaMove_desub_of rfl d470_ok)

private def st_2835 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d684_tl : List DesubTree := []
private theorem d684_tl_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 11 d684_tl = true := rfl
private def d685_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d685_tl_ok : checkDesubChildren certSigmaS10Tbl st_2835 (A0.setS 0 10) 2 F 2 d685_tl = true := rfl
private def d686_tl : List DesubTree := []
private theorem d686_tl_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 11 d686_tl = true := rfl
private def d687_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d687_tl_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 10) 0 F 2 d687_tl = true := rfl
private def d688 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 707 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d688_ok : checkDesubTree certSigmaS10Tbl st_2835 ((((A0.setS 0 10).setP 2 1).setS 1 10).setP 0 1) d688 = true := rfl
private def d687_l1 : List DesubTree := d688 :: d687_tl
private theorem d687_l1_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 10) 0 F 1 d687_l1 = true := checkDesubChildren_cons_of d688_ok d687_tl_ok
private def d689 : DesubTree := (DR 0)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl st_2835 ((((A0.setS 0 10).setP 2 1).setS 1 10).setP 0 0) d689 = true := rfl
private def d687_l0 : List DesubTree := d689 :: d687_l1
private theorem d687_l0_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 10) 0 F 0 d687_l0 = true := checkDesubChildren_cons_of d689_ok d687_l1_ok
private def d687 : DesubTree := BP 0 d687_l0
private theorem d687_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 10) d687 = true := checkDesubTree_branchP_of rfl d687_l0_ok
private def d686_l10 : List DesubTree := d687 :: d686_tl
private theorem d686_l10_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 10 d686_l10 = true := checkDesubChildren_cons_of d687_ok d686_tl_ok
private def d690 : DesubTree := (DL 4)
private theorem d690_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 9) d690 = true := rfl
private def d686_l9 : List DesubTree := d690 :: d686_l10
private theorem d686_l9_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 9 d686_l9 = true := checkDesubChildren_cons_of d690_ok d686_l10_ok
private def d691_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d691_tl_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 8) 0 F 2 d691_tl = true := rfl
private def d692 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 704 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 705 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d692_ok : checkDesubTree certSigmaS10Tbl st_2835 ((((A0.setS 0 10).setP 2 1).setS 1 8).setP 0 1) d692 = true := rfl
private def d691_l1 : List DesubTree := d692 :: d691_tl
private theorem d691_l1_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 8) 0 F 1 d691_l1 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d693 : DesubTree := (DR 0)
private theorem d693_ok : checkDesubTree certSigmaS10Tbl st_2835 ((((A0.setS 0 10).setP 2 1).setS 1 8).setP 0 0) d693 = true := rfl
private def d691_l0 : List DesubTree := d693 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 8) 0 F 0 d691_l0 = true := checkDesubChildren_cons_of d693_ok d691_l1_ok
private def d691 : DesubTree := BP 0 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 8) d691 = true := checkDesubTree_branchP_of rfl d691_l0_ok
private def d686_l8 : List DesubTree := d691 :: d686_l9
private theorem d686_l8_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 8 d686_l8 = true := checkDesubChildren_cons_of d691_ok d686_l9_ok
private def d694 : DesubTree := (DL 4)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 7) d694 = true := rfl
private def d686_l7 : List DesubTree := d694 :: d686_l8
private theorem d686_l7_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 7 d686_l7 = true := checkDesubChildren_cons_of d694_ok d686_l8_ok
private def d695 : DesubTree := (DL 4)
private theorem d695_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 6) d695 = true := rfl
private def d686_l6 : List DesubTree := d695 :: d686_l7
private theorem d686_l6_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 6 d686_l6 = true := checkDesubChildren_cons_of d695_ok d686_l7_ok
private def d696 : DesubTree := (DL 4)
private theorem d696_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 5) d696 = true := rfl
private def d686_l5 : List DesubTree := d696 :: d686_l6
private theorem d686_l5_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 5 d686_l5 = true := checkDesubChildren_cons_of d696_ok d686_l6_ok
private def d697 : DesubTree := (DL 4)
private theorem d697_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 4) d697 = true := rfl
private def d686_l4 : List DesubTree := d697 :: d686_l5
private theorem d686_l4_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 4 d686_l4 = true := checkDesubChildren_cons_of d697_ok d686_l5_ok
private def d698 : DesubTree := (DL 4)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 3) d698 = true := rfl
private def d686_l3 : List DesubTree := d698 :: d686_l4
private theorem d686_l3_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 3 d686_l3 = true := checkDesubChildren_cons_of d698_ok d686_l4_ok
private def d699 : DesubTree := (DL 4)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 2) d699 = true := rfl
private def d686_l2 : List DesubTree := d699 :: d686_l3
private theorem d686_l2_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 2 d686_l2 = true := checkDesubChildren_cons_of d699_ok d686_l3_ok
private def d700 : DesubTree := (DL 4)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 1) d700 = true := rfl
private def d686_l1 : List DesubTree := d700 :: d686_l2
private theorem d686_l1_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 1 d686_l1 = true := checkDesubChildren_cons_of d700_ok d686_l2_ok
private def d701 : DesubTree := (DL 4)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 10).setP 2 1).setS 1 0) d701 = true := rfl
private def d686_l0 : List DesubTree := d701 :: d686_l1
private theorem d686_l0_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) 1 T 0 d686_l0 = true := checkDesubChildren_cons_of d701_ok d686_l1_ok
private def d686 : DesubTree := BS 1 d686_l0
private theorem d686_ok : checkDesubTree certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 1) d686 = true := checkDesubTree_branchS_of rfl d686_l0_ok
private def d685_l1 : List DesubTree := d686 :: d685_tl
private theorem d685_l1_ok : checkDesubChildren certSigmaS10Tbl st_2835 (A0.setS 0 10) 2 F 1 d685_l1 = true := checkDesubChildren_cons_of d686_ok d685_tl_ok
private def d702 : DesubTree := (DG 3 1)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl st_2835 ((A0.setS 0 10).setP 2 0) d702 = true := rfl
private def d685_l0 : List DesubTree := d702 :: d685_l1
private theorem d685_l0_ok : checkDesubChildren certSigmaS10Tbl st_2835 (A0.setS 0 10) 2 F 0 d685_l0 = true := checkDesubChildren_cons_of d702_ok d685_l1_ok
private def d685 : DesubTree := BP 2 d685_l0
private theorem d685_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 10) d685 = true := checkDesubTree_branchP_of rfl d685_l0_ok
private def d684_l10 : List DesubTree := d685 :: d684_tl
private theorem d684_l10_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 10 d684_l10 = true := checkDesubChildren_cons_of d685_ok d684_tl_ok
private def d703 : DesubTree := (DL 0)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 9) d703 = true := rfl
private def d684_l9 : List DesubTree := d703 :: d684_l10
private theorem d684_l9_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 9 d684_l9 = true := checkDesubChildren_cons_of d703_ok d684_l10_ok
private def d704_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d704_tl_ok : checkDesubChildren certSigmaS10Tbl st_2835 (A0.setS 0 8) 2 F 2 d704_tl = true := rfl
private def d705_tl : List DesubTree := []
private theorem d705_tl_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 11 d705_tl = true := rfl
private def d706_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d706_tl_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 10) 0 F 2 d706_tl = true := rfl
private def d707 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 702 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d707_ok : checkDesubTree certSigmaS10Tbl st_2835 ((((A0.setS 0 8).setP 2 1).setS 1 10).setP 0 1) d707 = true := rfl
private def d706_l1 : List DesubTree := d707 :: d706_tl
private theorem d706_l1_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 10) 0 F 1 d706_l1 = true := checkDesubChildren_cons_of d707_ok d706_tl_ok
private def d708 : DesubTree := (DR 0)
private theorem d708_ok : checkDesubTree certSigmaS10Tbl st_2835 ((((A0.setS 0 8).setP 2 1).setS 1 10).setP 0 0) d708 = true := rfl
private def d706_l0 : List DesubTree := d708 :: d706_l1
private theorem d706_l0_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 10) 0 F 0 d706_l0 = true := checkDesubChildren_cons_of d708_ok d706_l1_ok
private def d706 : DesubTree := BP 0 d706_l0
private theorem d706_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 10) d706 = true := checkDesubTree_branchP_of rfl d706_l0_ok
private def d705_l10 : List DesubTree := d706 :: d705_tl
private theorem d705_l10_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 10 d705_l10 = true := checkDesubChildren_cons_of d706_ok d705_tl_ok
private def d709 : DesubTree := (DL 4)
private theorem d709_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 9) d709 = true := rfl
private def d705_l9 : List DesubTree := d709 :: d705_l10
private theorem d705_l9_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 9 d705_l9 = true := checkDesubChildren_cons_of d709_ok d705_l10_ok
private def d710_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d710_tl_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 8) 0 F 2 d710_tl = true := rfl
private def d711 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d711_ok : checkDesubTree certSigmaS10Tbl st_2835 ((((A0.setS 0 8).setP 2 1).setS 1 8).setP 0 1) d711 = true := rfl
private def d710_l1 : List DesubTree := d711 :: d710_tl
private theorem d710_l1_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 8) 0 F 1 d710_l1 = true := checkDesubChildren_cons_of d711_ok d710_tl_ok
private def d712 : DesubTree := (DR 0)
private theorem d712_ok : checkDesubTree certSigmaS10Tbl st_2835 ((((A0.setS 0 8).setP 2 1).setS 1 8).setP 0 0) d712 = true := rfl
private def d710_l0 : List DesubTree := d712 :: d710_l1
private theorem d710_l0_ok : checkDesubChildren certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 8) 0 F 0 d710_l0 = true := checkDesubChildren_cons_of d712_ok d710_l1_ok
private def d710 : DesubTree := BP 0 d710_l0
private theorem d710_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 8) d710 = true := checkDesubTree_branchP_of rfl d710_l0_ok
private def d705_l8 : List DesubTree := d710 :: d705_l9
private theorem d705_l8_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 8 d705_l8 = true := checkDesubChildren_cons_of d710_ok d705_l9_ok
private def d713 : DesubTree := (DL 4)
private theorem d713_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 7) d713 = true := rfl
private def d705_l7 : List DesubTree := d713 :: d705_l8
private theorem d705_l7_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 7 d705_l7 = true := checkDesubChildren_cons_of d713_ok d705_l8_ok
private def d714 : DesubTree := (DL 4)
private theorem d714_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 6) d714 = true := rfl
private def d705_l6 : List DesubTree := d714 :: d705_l7
private theorem d705_l6_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 6 d705_l6 = true := checkDesubChildren_cons_of d714_ok d705_l7_ok
private def d715 : DesubTree := (DL 4)
private theorem d715_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 5) d715 = true := rfl
private def d705_l5 : List DesubTree := d715 :: d705_l6
private theorem d705_l5_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 5 d705_l5 = true := checkDesubChildren_cons_of d715_ok d705_l6_ok
private def d716 : DesubTree := (DL 4)
private theorem d716_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 4) d716 = true := rfl
private def d705_l4 : List DesubTree := d716 :: d705_l5
private theorem d705_l4_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 4 d705_l4 = true := checkDesubChildren_cons_of d716_ok d705_l5_ok
private def d717 : DesubTree := (DL 4)
private theorem d717_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 3) d717 = true := rfl
private def d705_l3 : List DesubTree := d717 :: d705_l4
private theorem d705_l3_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 3 d705_l3 = true := checkDesubChildren_cons_of d717_ok d705_l4_ok
private def d718 : DesubTree := (DL 4)
private theorem d718_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 2) d718 = true := rfl
private def d705_l2 : List DesubTree := d718 :: d705_l3
private theorem d705_l2_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 2 d705_l2 = true := checkDesubChildren_cons_of d718_ok d705_l3_ok
private def d719 : DesubTree := (DL 4)
private theorem d719_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 1) d719 = true := rfl
private def d705_l1 : List DesubTree := d719 :: d705_l2
private theorem d705_l1_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 1 d705_l1 = true := checkDesubChildren_cons_of d719_ok d705_l2_ok
private def d720 : DesubTree := (DL 4)
private theorem d720_ok : checkDesubTree certSigmaS10Tbl st_2835 (((A0.setS 0 8).setP 2 1).setS 1 0) d720 = true := rfl
private def d705_l0 : List DesubTree := d720 :: d705_l1
private theorem d705_l0_ok : checkDesubChildren certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) 1 T 0 d705_l0 = true := checkDesubChildren_cons_of d720_ok d705_l1_ok
private def d705 : DesubTree := BS 1 d705_l0
private theorem d705_ok : checkDesubTree certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 1) d705 = true := checkDesubTree_branchS_of rfl d705_l0_ok
private def d704_l1 : List DesubTree := d705 :: d704_tl
private theorem d704_l1_ok : checkDesubChildren certSigmaS10Tbl st_2835 (A0.setS 0 8) 2 F 1 d704_l1 = true := checkDesubChildren_cons_of d705_ok d704_tl_ok
private def d721 : DesubTree := (DG 3 1)
private theorem d721_ok : checkDesubTree certSigmaS10Tbl st_2835 ((A0.setS 0 8).setP 2 0) d721 = true := rfl
private def d704_l0 : List DesubTree := d721 :: d704_l1
private theorem d704_l0_ok : checkDesubChildren certSigmaS10Tbl st_2835 (A0.setS 0 8) 2 F 0 d704_l0 = true := checkDesubChildren_cons_of d721_ok d704_l1_ok
private def d704 : DesubTree := BP 2 d704_l0
private theorem d704_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 8) d704 = true := checkDesubTree_branchP_of rfl d704_l0_ok
private def d684_l8 : List DesubTree := d704 :: d684_l9
private theorem d684_l8_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 8 d684_l8 = true := checkDesubChildren_cons_of d704_ok d684_l9_ok
private def d722 : DesubTree := (DL 0)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 7) d722 = true := rfl
private def d684_l7 : List DesubTree := d722 :: d684_l8
private theorem d684_l7_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 7 d684_l7 = true := checkDesubChildren_cons_of d722_ok d684_l8_ok
private def d723 : DesubTree := (DL 0)
private theorem d723_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 6) d723 = true := rfl
private def d684_l6 : List DesubTree := d723 :: d684_l7
private theorem d684_l6_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 6 d684_l6 = true := checkDesubChildren_cons_of d723_ok d684_l7_ok
private def d724 : DesubTree := (DL 0)
private theorem d724_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 5) d724 = true := rfl
private def d684_l5 : List DesubTree := d724 :: d684_l6
private theorem d684_l5_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 5 d684_l5 = true := checkDesubChildren_cons_of d724_ok d684_l6_ok
private def d725 : DesubTree := (DL 0)
private theorem d725_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 4) d725 = true := rfl
private def d684_l4 : List DesubTree := d725 :: d684_l5
private theorem d684_l4_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 4 d684_l4 = true := checkDesubChildren_cons_of d725_ok d684_l5_ok
private def d726 : DesubTree := (DL 0)
private theorem d726_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 3) d726 = true := rfl
private def d684_l3 : List DesubTree := d726 :: d684_l4
private theorem d684_l3_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 3 d684_l3 = true := checkDesubChildren_cons_of d726_ok d684_l4_ok
private def d727 : DesubTree := (DL 0)
private theorem d727_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 2) d727 = true := rfl
private def d684_l2 : List DesubTree := d727 :: d684_l3
private theorem d684_l2_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 2 d684_l2 = true := checkDesubChildren_cons_of d727_ok d684_l3_ok
private def d728 : DesubTree := (DL 0)
private theorem d728_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 1) d728 = true := rfl
private def d684_l1 : List DesubTree := d728 :: d684_l2
private theorem d684_l1_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 1 d684_l1 = true := checkDesubChildren_cons_of d728_ok d684_l2_ok
private def d729 : DesubTree := (DL 0)
private theorem d729_ok : checkDesubTree certSigmaS10Tbl st_2835 (A0.setS 0 0) d729 = true := rfl
private def d684_l0 : List DesubTree := d729 :: d684_l1
private theorem d684_l0_ok : checkDesubChildren certSigmaS10Tbl st_2835 A0 0 T 0 d684_l0 = true := checkDesubChildren_cons_of d729_ok d684_l1_ok
private def d684 : DesubTree := BS 0 d684_l0
private theorem d684_ok : checkDesubTree certSigmaS10Tbl st_2835 A0 d684 = true := checkDesubTree_branchS_of rfl d684_l0_ok
private theorem st_2835_ok : ∃ st mv, certSigmaS10Tbl.get 2835 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2835) (mv := MD d684) rfl (checkSigmaMove_desub_of rfl d684_ok)

private def st_2836 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d730_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d730_tl_ok : checkDesubChildren certSigmaS10Tbl st_2836 A0 0 F 2 d730_tl = true := rfl
private def d731_tl : List DesubTree := [(DL 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])]
private theorem d731_tl_ok : checkDesubChildren certSigmaS10Tbl st_2836 (A0.setP 0 1) 0 T 9 d731_tl = true := rfl
private def d732 : DesubTree := (BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d732_ok : checkDesubTree certSigmaS10Tbl st_2836 ((A0.setP 0 1).setS 0 8) d732 = true := rfl
private def d731_l8 : List DesubTree := d732 :: d731_tl
private theorem d731_l8_ok : checkDesubChildren certSigmaS10Tbl st_2836 (A0.setP 0 1) 0 T 8 d731_l8 = true := checkDesubChildren_cons_of d732_ok d731_tl_ok
private def d733 : DesubTree := (DL 0)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl st_2836 ((A0.setP 0 1).setS 0 7) d733 = true := rfl
private def d731_l7 : List DesubTree := d733 :: d731_l8
private theorem d731_l7_ok : checkDesubChildren certSigmaS10Tbl st_2836 (A0.setP 0 1) 0 T 7 d731_l7 = true := checkDesubChildren_cons_of d733_ok d731_l8_ok
private def d734 : DesubTree := (DL 0)
private theorem d734_ok : checkDesubTree certSigmaS10Tbl st_2836 ((A0.setP 0 1).setS 0 6) d734 = true := rfl
private def d731_l6 : List DesubTree := d734 :: d731_l7
private theorem d731_l6_ok : checkDesubChildren certSigmaS10Tbl st_2836 (A0.setP 0 1) 0 T 6 d731_l6 = true := checkDesubChildren_cons_of d734_ok d731_l7_ok
private def d735 : DesubTree := (DL 0)
private theorem d735_ok : checkDesubTree certSigmaS10Tbl st_2836 ((A0.setP 0 1).setS 0 5) d735 = true := rfl
private def d731_l5 : List DesubTree := d735 :: d731_l6
private theorem d731_l5_ok : checkDesubChildren certSigmaS10Tbl st_2836 (A0.setP 0 1) 0 T 5 d731_l5 = true := checkDesubChildren_cons_of d735_ok d731_l6_ok
private def d736 : DesubTree := (DL 0)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl st_2836 ((A0.setP 0 1).setS 0 4) d736 = true := rfl
private def d731_l4 : List DesubTree := d736 :: d731_l5
private theorem d731_l4_ok : checkDesubChildren certSigmaS10Tbl st_2836 (A0.setP 0 1) 0 T 4 d731_l4 = true := checkDesubChildren_cons_of d736_ok d731_l5_ok
private def d737 : DesubTree := (DL 0)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl st_2836 ((A0.setP 0 1).setS 0 3) d737 = true := rfl
private def d731_l3 : List DesubTree := d737 :: d731_l4
private theorem d731_l3_ok : checkDesubChildren certSigmaS10Tbl st_2836 (A0.setP 0 1) 0 T 3 d731_l3 = true := checkDesubChildren_cons_of d737_ok d731_l4_ok
private def d738 : DesubTree := (DL 0)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl st_2836 ((A0.setP 0 1).setS 0 2) d738 = true := rfl
private def d731_l2 : List DesubTree := d738 :: d731_l3
private theorem d731_l2_ok : checkDesubChildren certSigmaS10Tbl st_2836 (A0.setP 0 1) 0 T 2 d731_l2 = true := checkDesubChildren_cons_of d738_ok d731_l3_ok
private def d739 : DesubTree := (DL 0)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl st_2836 ((A0.setP 0 1).setS 0 1) d739 = true := rfl
private def d731_l1 : List DesubTree := d739 :: d731_l2
private theorem d731_l1_ok : checkDesubChildren certSigmaS10Tbl st_2836 (A0.setP 0 1) 0 T 1 d731_l1 = true := checkDesubChildren_cons_of d739_ok d731_l2_ok
private def d740 : DesubTree := (DL 0)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl st_2836 ((A0.setP 0 1).setS 0 0) d740 = true := rfl
private def d731_l0 : List DesubTree := d740 :: d731_l1
private theorem d731_l0_ok : checkDesubChildren certSigmaS10Tbl st_2836 (A0.setP 0 1) 0 T 0 d731_l0 = true := checkDesubChildren_cons_of d740_ok d731_l1_ok
private def d731 : DesubTree := BS 0 d731_l0
private theorem d731_ok : checkDesubTree certSigmaS10Tbl st_2836 (A0.setP 0 1) d731 = true := checkDesubTree_branchS_of rfl d731_l0_ok
private def d730_l1 : List DesubTree := d731 :: d730_tl
private theorem d730_l1_ok : checkDesubChildren certSigmaS10Tbl st_2836 A0 0 F 1 d730_l1 = true := checkDesubChildren_cons_of d731_ok d730_tl_ok
private def d741 : DesubTree := (DR 0)
private theorem d741_ok : checkDesubTree certSigmaS10Tbl st_2836 (A0.setP 0 0) d741 = true := rfl
private def d730_l0 : List DesubTree := d741 :: d730_l1
private theorem d730_l0_ok : checkDesubChildren certSigmaS10Tbl st_2836 A0 0 F 0 d730_l0 = true := checkDesubChildren_cons_of d741_ok d730_l1_ok
private def d730 : DesubTree := BP 0 d730_l0
private theorem d730_ok : checkDesubTree certSigmaS10Tbl st_2836 A0 d730 = true := checkDesubTree_branchP_of rfl d730_l0_ok
private theorem st_2836_ok : ∃ st mv, certSigmaS10Tbl.get 2836 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2836) (mv := MD d730) rfl (checkSigmaMove_desub_of rfl d730_ok)

private def st_2837 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d742_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 6 0),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(BP 1 [(DG 3 1),(DN (SW 699 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d742_tl_ok : checkDesubChildren certSigmaS10Tbl st_2837 A0 0 T 9 d742_tl = true := rfl
private def d743 : DesubTree := (DL 0)
private theorem d743_ok : checkDesubTree certSigmaS10Tbl st_2837 (A0.setS 0 8) d743 = true := rfl
private def d742_l8 : List DesubTree := d743 :: d742_tl
private theorem d742_l8_ok : checkDesubChildren certSigmaS10Tbl st_2837 A0 0 T 8 d742_l8 = true := checkDesubChildren_cons_of d743_ok d742_tl_ok
private def d744 : DesubTree := (DL 0)
private theorem d744_ok : checkDesubTree certSigmaS10Tbl st_2837 (A0.setS 0 7) d744 = true := rfl
private def d742_l7 : List DesubTree := d744 :: d742_l8
private theorem d742_l7_ok : checkDesubChildren certSigmaS10Tbl st_2837 A0 0 T 7 d742_l7 = true := checkDesubChildren_cons_of d744_ok d742_l8_ok
private def d745 : DesubTree := (DL 0)
private theorem d745_ok : checkDesubTree certSigmaS10Tbl st_2837 (A0.setS 0 6) d745 = true := rfl
private def d742_l6 : List DesubTree := d745 :: d742_l7
private theorem d742_l6_ok : checkDesubChildren certSigmaS10Tbl st_2837 A0 0 T 6 d742_l6 = true := checkDesubChildren_cons_of d745_ok d742_l7_ok
private def d746 : DesubTree := (DL 0)
private theorem d746_ok : checkDesubTree certSigmaS10Tbl st_2837 (A0.setS 0 5) d746 = true := rfl
private def d742_l5 : List DesubTree := d746 :: d742_l6
private theorem d742_l5_ok : checkDesubChildren certSigmaS10Tbl st_2837 A0 0 T 5 d742_l5 = true := checkDesubChildren_cons_of d746_ok d742_l6_ok
private def d747 : DesubTree := (DL 0)
private theorem d747_ok : checkDesubTree certSigmaS10Tbl st_2837 (A0.setS 0 4) d747 = true := rfl
private def d742_l4 : List DesubTree := d747 :: d742_l5
private theorem d742_l4_ok : checkDesubChildren certSigmaS10Tbl st_2837 A0 0 T 4 d742_l4 = true := checkDesubChildren_cons_of d747_ok d742_l5_ok
private def d748 : DesubTree := (DL 0)
private theorem d748_ok : checkDesubTree certSigmaS10Tbl st_2837 (A0.setS 0 3) d748 = true := rfl
private def d742_l3 : List DesubTree := d748 :: d742_l4
private theorem d742_l3_ok : checkDesubChildren certSigmaS10Tbl st_2837 A0 0 T 3 d742_l3 = true := checkDesubChildren_cons_of d748_ok d742_l4_ok
private def d749 : DesubTree := (DL 0)
private theorem d749_ok : checkDesubTree certSigmaS10Tbl st_2837 (A0.setS 0 2) d749 = true := rfl
private def d742_l2 : List DesubTree := d749 :: d742_l3
private theorem d742_l2_ok : checkDesubChildren certSigmaS10Tbl st_2837 A0 0 T 2 d742_l2 = true := checkDesubChildren_cons_of d749_ok d742_l3_ok
private def d750 : DesubTree := (DL 0)
private theorem d750_ok : checkDesubTree certSigmaS10Tbl st_2837 (A0.setS 0 1) d750 = true := rfl
private def d742_l1 : List DesubTree := d750 :: d742_l2
private theorem d742_l1_ok : checkDesubChildren certSigmaS10Tbl st_2837 A0 0 T 1 d742_l1 = true := checkDesubChildren_cons_of d750_ok d742_l2_ok
private def d751 : DesubTree := (DL 0)
private theorem d751_ok : checkDesubTree certSigmaS10Tbl st_2837 (A0.setS 0 0) d751 = true := rfl
private def d742_l0 : List DesubTree := d751 :: d742_l1
private theorem d742_l0_ok : checkDesubChildren certSigmaS10Tbl st_2837 A0 0 T 0 d742_l0 = true := checkDesubChildren_cons_of d751_ok d742_l1_ok
private def d742 : DesubTree := BS 0 d742_l0
private theorem d742_ok : checkDesubTree certSigmaS10Tbl st_2837 A0 d742 = true := checkDesubTree_branchS_of rfl d742_l0_ok
private theorem st_2837_ok : ∃ st mv, certSigmaS10Tbl.get 2837 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2837) (mv := MD d742) rfl (checkSigmaMove_desub_of rfl d742_ok)

private def st_2838 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d752_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d752_tl_ok : checkDesubChildren certSigmaS10Tbl st_2838 A0 0 F 2 d752_tl = true := rfl
private def d753_tl : List DesubTree := []
private theorem d753_tl_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 11 d753_tl = true := rfl
private def d754_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d754_tl_ok : checkDesubChildren certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 10) 1 F 2 d754_tl = true := rfl
private def d755_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3627 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3629 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d755_tl_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 9 d755_tl = true := rfl
private def d756 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3623 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3625 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d756_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 8) d756 = true := rfl
private def d755_l8 : List DesubTree := d756 :: d755_tl
private theorem d755_l8_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 8 d755_l8 = true := checkDesubChildren_cons_of d756_ok d755_tl_ok
private def d757 : DesubTree := (DL 0)
private theorem d757_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 7) d757 = true := rfl
private def d755_l7 : List DesubTree := d757 :: d755_l8
private theorem d755_l7_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 7 d755_l7 = true := checkDesubChildren_cons_of d757_ok d755_l8_ok
private def d758 : DesubTree := (DL 0)
private theorem d758_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 6) d758 = true := rfl
private def d755_l6 : List DesubTree := d758 :: d755_l7
private theorem d755_l6_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 6 d755_l6 = true := checkDesubChildren_cons_of d758_ok d755_l7_ok
private def d759 : DesubTree := (DL 0)
private theorem d759_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 5) d759 = true := rfl
private def d755_l5 : List DesubTree := d759 :: d755_l6
private theorem d755_l5_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 5 d755_l5 = true := checkDesubChildren_cons_of d759_ok d755_l6_ok
private def d760 : DesubTree := (DL 0)
private theorem d760_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 4) d760 = true := rfl
private def d755_l4 : List DesubTree := d760 :: d755_l5
private theorem d755_l4_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 4 d755_l4 = true := checkDesubChildren_cons_of d760_ok d755_l5_ok
private def d761 : DesubTree := (DL 0)
private theorem d761_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 3) d761 = true := rfl
private def d755_l3 : List DesubTree := d761 :: d755_l4
private theorem d755_l3_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 3 d755_l3 = true := checkDesubChildren_cons_of d761_ok d755_l4_ok
private def d762 : DesubTree := (DL 0)
private theorem d762_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 2) d762 = true := rfl
private def d755_l2 : List DesubTree := d762 :: d755_l3
private theorem d755_l2_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 2 d755_l2 = true := checkDesubChildren_cons_of d762_ok d755_l3_ok
private def d763 : DesubTree := (DL 0)
private theorem d763_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 1) d763 = true := rfl
private def d755_l1 : List DesubTree := d763 :: d755_l2
private theorem d755_l1_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 1 d755_l1 = true := checkDesubChildren_cons_of d763_ok d755_l2_ok
private def d764 : DesubTree := (DL 0)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 0) d764 = true := rfl
private def d755_l0 : List DesubTree := d764 :: d755_l1
private theorem d755_l0_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 0 d755_l0 = true := checkDesubChildren_cons_of d764_ok d755_l1_ok
private def d755 : DesubTree := BS 0 d755_l0
private theorem d755_ok : checkDesubTree certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 1) d755 = true := checkDesubTree_branchS_of rfl d755_l0_ok
private def d754_l1 : List DesubTree := d755 :: d754_tl
private theorem d754_l1_ok : checkDesubChildren certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 10) 1 F 1 d754_l1 = true := checkDesubChildren_cons_of d755_ok d754_tl_ok
private def d765 : DesubTree := (DR 4)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 10).setP 1 0) d765 = true := rfl
private def d754_l0 : List DesubTree := d765 :: d754_l1
private theorem d754_l0_ok : checkDesubChildren certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 10) 1 F 0 d754_l0 = true := checkDesubChildren_cons_of d765_ok d754_l1_ok
private def d754 : DesubTree := BP 1 d754_l0
private theorem d754_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 10) d754 = true := checkDesubTree_branchP_of rfl d754_l0_ok
private def d753_l10 : List DesubTree := d754 :: d753_tl
private theorem d753_l10_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 10 d753_l10 = true := checkDesubChildren_cons_of d754_ok d753_tl_ok
private def d766 : DesubTree := (DG 3 0)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 9) d766 = true := rfl
private def d753_l9 : List DesubTree := d766 :: d753_l10
private theorem d753_l9_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 9 d753_l9 = true := checkDesubChildren_cons_of d766_ok d753_l10_ok
private def d767_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d767_tl_ok : checkDesubChildren certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 8) 1 F 2 d767_tl = true := rfl
private def d768_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3626 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3628 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d768_tl_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 9 d768_tl = true := rfl
private def d769 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3622 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3624 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d769_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 8) d769 = true := rfl
private def d768_l8 : List DesubTree := d769 :: d768_tl
private theorem d768_l8_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 8 d768_l8 = true := checkDesubChildren_cons_of d769_ok d768_tl_ok
private def d770 : DesubTree := (DL 0)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 7) d770 = true := rfl
private def d768_l7 : List DesubTree := d770 :: d768_l8
private theorem d768_l7_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 7 d768_l7 = true := checkDesubChildren_cons_of d770_ok d768_l8_ok
private def d771 : DesubTree := (DL 0)
private theorem d771_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 6) d771 = true := rfl
private def d768_l6 : List DesubTree := d771 :: d768_l7
private theorem d768_l6_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 6 d768_l6 = true := checkDesubChildren_cons_of d771_ok d768_l7_ok
private def d772 : DesubTree := (DL 0)
private theorem d772_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 5) d772 = true := rfl
private def d768_l5 : List DesubTree := d772 :: d768_l6
private theorem d768_l5_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 5 d768_l5 = true := checkDesubChildren_cons_of d772_ok d768_l6_ok
private def d773 : DesubTree := (DL 0)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 4) d773 = true := rfl
private def d768_l4 : List DesubTree := d773 :: d768_l5
private theorem d768_l4_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 4 d768_l4 = true := checkDesubChildren_cons_of d773_ok d768_l5_ok
private def d774 : DesubTree := (DL 0)
private theorem d774_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 3) d774 = true := rfl
private def d768_l3 : List DesubTree := d774 :: d768_l4
private theorem d768_l3_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 3 d768_l3 = true := checkDesubChildren_cons_of d774_ok d768_l4_ok
private def d775 : DesubTree := (DL 0)
private theorem d775_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 2) d775 = true := rfl
private def d768_l2 : List DesubTree := d775 :: d768_l3
private theorem d768_l2_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 2 d768_l2 = true := checkDesubChildren_cons_of d775_ok d768_l3_ok
private def d776 : DesubTree := (DL 0)
private theorem d776_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 1) d776 = true := rfl
private def d768_l1 : List DesubTree := d776 :: d768_l2
private theorem d768_l1_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 1 d768_l1 = true := checkDesubChildren_cons_of d776_ok d768_l2_ok
private def d777 : DesubTree := (DL 0)
private theorem d777_ok : checkDesubTree certSigmaS10Tbl st_2838 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 0) d777 = true := rfl
private def d768_l0 : List DesubTree := d777 :: d768_l1
private theorem d768_l0_ok : checkDesubChildren certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 0 d768_l0 = true := checkDesubChildren_cons_of d777_ok d768_l1_ok
private def d768 : DesubTree := BS 0 d768_l0
private theorem d768_ok : checkDesubTree certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 1) d768 = true := checkDesubTree_branchS_of rfl d768_l0_ok
private def d767_l1 : List DesubTree := d768 :: d767_tl
private theorem d767_l1_ok : checkDesubChildren certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 8) 1 F 1 d767_l1 = true := checkDesubChildren_cons_of d768_ok d767_tl_ok
private def d778 : DesubTree := (DR 4)
private theorem d778_ok : checkDesubTree certSigmaS10Tbl st_2838 (((A0.setP 0 1).setS 2 8).setP 1 0) d778 = true := rfl
private def d767_l0 : List DesubTree := d778 :: d767_l1
private theorem d767_l0_ok : checkDesubChildren certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 8) 1 F 0 d767_l0 = true := checkDesubChildren_cons_of d778_ok d767_l1_ok
private def d767 : DesubTree := BP 1 d767_l0
private theorem d767_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 8) d767 = true := checkDesubTree_branchP_of rfl d767_l0_ok
private def d753_l8 : List DesubTree := d767 :: d753_l9
private theorem d753_l8_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 8 d753_l8 = true := checkDesubChildren_cons_of d767_ok d753_l9_ok
private def d779 : DesubTree := (DG 3 0)
private theorem d779_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 7) d779 = true := rfl
private def d753_l7 : List DesubTree := d779 :: d753_l8
private theorem d753_l7_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 7 d753_l7 = true := checkDesubChildren_cons_of d779_ok d753_l8_ok
private def d780 : DesubTree := (DG 3 0)
private theorem d780_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 6) d780 = true := rfl
private def d753_l6 : List DesubTree := d780 :: d753_l7
private theorem d753_l6_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 6 d753_l6 = true := checkDesubChildren_cons_of d780_ok d753_l7_ok
private def d781 : DesubTree := (DG 3 0)
private theorem d781_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 5) d781 = true := rfl
private def d753_l5 : List DesubTree := d781 :: d753_l6
private theorem d753_l5_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 5 d753_l5 = true := checkDesubChildren_cons_of d781_ok d753_l6_ok
private def d782 : DesubTree := (DG 3 0)
private theorem d782_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 4) d782 = true := rfl
private def d753_l4 : List DesubTree := d782 :: d753_l5
private theorem d753_l4_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 4 d753_l4 = true := checkDesubChildren_cons_of d782_ok d753_l5_ok
private def d783 : DesubTree := (DG 3 0)
private theorem d783_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 3) d783 = true := rfl
private def d753_l3 : List DesubTree := d783 :: d753_l4
private theorem d753_l3_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 3 d753_l3 = true := checkDesubChildren_cons_of d783_ok d753_l4_ok
private def d784 : DesubTree := (DG 3 0)
private theorem d784_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 2) d784 = true := rfl
private def d753_l2 : List DesubTree := d784 :: d753_l3
private theorem d753_l2_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 2 d753_l2 = true := checkDesubChildren_cons_of d784_ok d753_l3_ok
private def d785 : DesubTree := (DG 3 0)
private theorem d785_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 1) d785 = true := rfl
private def d753_l1 : List DesubTree := d785 :: d753_l2
private theorem d753_l1_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 1 d753_l1 = true := checkDesubChildren_cons_of d785_ok d753_l2_ok
private def d786 : DesubTree := (DG 3 0)
private theorem d786_ok : checkDesubTree certSigmaS10Tbl st_2838 ((A0.setP 0 1).setS 2 0) d786 = true := rfl
private def d753_l0 : List DesubTree := d786 :: d753_l1
private theorem d753_l0_ok : checkDesubChildren certSigmaS10Tbl st_2838 (A0.setP 0 1) 2 T 0 d753_l0 = true := checkDesubChildren_cons_of d786_ok d753_l1_ok
private def d753 : DesubTree := BS 2 d753_l0
private theorem d753_ok : checkDesubTree certSigmaS10Tbl st_2838 (A0.setP 0 1) d753 = true := checkDesubTree_branchS_of rfl d753_l0_ok
private def d752_l1 : List DesubTree := d753 :: d752_tl
private theorem d752_l1_ok : checkDesubChildren certSigmaS10Tbl st_2838 A0 0 F 1 d752_l1 = true := checkDesubChildren_cons_of d753_ok d752_tl_ok
private def d787 : DesubTree := (DR 0)
private theorem d787_ok : checkDesubTree certSigmaS10Tbl st_2838 (A0.setP 0 0) d787 = true := rfl
private def d752_l0 : List DesubTree := d787 :: d752_l1
private theorem d752_l0_ok : checkDesubChildren certSigmaS10Tbl st_2838 A0 0 F 0 d752_l0 = true := checkDesubChildren_cons_of d787_ok d752_l1_ok
private def d752 : DesubTree := BP 0 d752_l0
private theorem d752_ok : checkDesubTree certSigmaS10Tbl st_2838 A0 d752 = true := checkDesubTree_branchP_of rfl d752_l0_ok
private theorem st_2838_ok : ∃ st mv, certSigmaS10Tbl.get 2838 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2838) (mv := MD d752) rfl (checkSigmaMove_desub_of rfl d752_ok)

private def st_2839 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d788_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d788_tl_ok : checkDesubChildren certSigmaS10Tbl st_2839 A0 0 F 2 d788_tl = true := rfl
private def d789_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1320 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1323 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d789_tl_ok : checkDesubChildren certSigmaS10Tbl st_2839 (A0.setP 0 1) 0 T 9 d789_tl = true := rfl
private def d790 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3630 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3631 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d790_ok : checkDesubTree certSigmaS10Tbl st_2839 ((A0.setP 0 1).setS 0 8) d790 = true := rfl
private def d789_l8 : List DesubTree := d790 :: d789_tl
private theorem d789_l8_ok : checkDesubChildren certSigmaS10Tbl st_2839 (A0.setP 0 1) 0 T 8 d789_l8 = true := checkDesubChildren_cons_of d790_ok d789_tl_ok
private def d791 : DesubTree := (DL 0)
private theorem d791_ok : checkDesubTree certSigmaS10Tbl st_2839 ((A0.setP 0 1).setS 0 7) d791 = true := rfl
private def d789_l7 : List DesubTree := d791 :: d789_l8
private theorem d789_l7_ok : checkDesubChildren certSigmaS10Tbl st_2839 (A0.setP 0 1) 0 T 7 d789_l7 = true := checkDesubChildren_cons_of d791_ok d789_l8_ok
private def d792 : DesubTree := (DL 0)
private theorem d792_ok : checkDesubTree certSigmaS10Tbl st_2839 ((A0.setP 0 1).setS 0 6) d792 = true := rfl
private def d789_l6 : List DesubTree := d792 :: d789_l7
private theorem d789_l6_ok : checkDesubChildren certSigmaS10Tbl st_2839 (A0.setP 0 1) 0 T 6 d789_l6 = true := checkDesubChildren_cons_of d792_ok d789_l7_ok
private def d793 : DesubTree := (DL 0)
private theorem d793_ok : checkDesubTree certSigmaS10Tbl st_2839 ((A0.setP 0 1).setS 0 5) d793 = true := rfl
private def d789_l5 : List DesubTree := d793 :: d789_l6
private theorem d789_l5_ok : checkDesubChildren certSigmaS10Tbl st_2839 (A0.setP 0 1) 0 T 5 d789_l5 = true := checkDesubChildren_cons_of d793_ok d789_l6_ok
private def d794 : DesubTree := (DL 0)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl st_2839 ((A0.setP 0 1).setS 0 4) d794 = true := rfl
private def d789_l4 : List DesubTree := d794 :: d789_l5
private theorem d789_l4_ok : checkDesubChildren certSigmaS10Tbl st_2839 (A0.setP 0 1) 0 T 4 d789_l4 = true := checkDesubChildren_cons_of d794_ok d789_l5_ok
private def d795 : DesubTree := (DL 0)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl st_2839 ((A0.setP 0 1).setS 0 3) d795 = true := rfl
private def d789_l3 : List DesubTree := d795 :: d789_l4
private theorem d789_l3_ok : checkDesubChildren certSigmaS10Tbl st_2839 (A0.setP 0 1) 0 T 3 d789_l3 = true := checkDesubChildren_cons_of d795_ok d789_l4_ok
private def d796 : DesubTree := (DL 0)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl st_2839 ((A0.setP 0 1).setS 0 2) d796 = true := rfl
private def d789_l2 : List DesubTree := d796 :: d789_l3
private theorem d789_l2_ok : checkDesubChildren certSigmaS10Tbl st_2839 (A0.setP 0 1) 0 T 2 d789_l2 = true := checkDesubChildren_cons_of d796_ok d789_l3_ok
private def d797 : DesubTree := (DL 0)
private theorem d797_ok : checkDesubTree certSigmaS10Tbl st_2839 ((A0.setP 0 1).setS 0 1) d797 = true := rfl
private def d789_l1 : List DesubTree := d797 :: d789_l2
private theorem d789_l1_ok : checkDesubChildren certSigmaS10Tbl st_2839 (A0.setP 0 1) 0 T 1 d789_l1 = true := checkDesubChildren_cons_of d797_ok d789_l2_ok
private def d798 : DesubTree := (DL 0)
private theorem d798_ok : checkDesubTree certSigmaS10Tbl st_2839 ((A0.setP 0 1).setS 0 0) d798 = true := rfl
private def d789_l0 : List DesubTree := d798 :: d789_l1
private theorem d789_l0_ok : checkDesubChildren certSigmaS10Tbl st_2839 (A0.setP 0 1) 0 T 0 d789_l0 = true := checkDesubChildren_cons_of d798_ok d789_l1_ok
private def d789 : DesubTree := BS 0 d789_l0
private theorem d789_ok : checkDesubTree certSigmaS10Tbl st_2839 (A0.setP 0 1) d789 = true := checkDesubTree_branchS_of rfl d789_l0_ok
private def d788_l1 : List DesubTree := d789 :: d788_tl
private theorem d788_l1_ok : checkDesubChildren certSigmaS10Tbl st_2839 A0 0 F 1 d788_l1 = true := checkDesubChildren_cons_of d789_ok d788_tl_ok
private def d799 : DesubTree := (DR 0)
private theorem d799_ok : checkDesubTree certSigmaS10Tbl st_2839 (A0.setP 0 0) d799 = true := rfl
private def d788_l0 : List DesubTree := d799 :: d788_l1
private theorem d788_l0_ok : checkDesubChildren certSigmaS10Tbl st_2839 A0 0 F 0 d788_l0 = true := checkDesubChildren_cons_of d799_ok d788_l1_ok
private def d788 : DesubTree := BP 0 d788_l0
private theorem d788_ok : checkDesubTree certSigmaS10Tbl st_2839 A0 d788 = true := checkDesubTree_branchP_of rfl d788_l0_ok
private theorem st_2839_ok : ∃ st mv, certSigmaS10Tbl.get 2839 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2839) (mv := MD d788) rfl (checkSigmaMove_desub_of rfl d788_ok)

private def st_2840 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d800_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d800_tl_ok : checkDesubChildren certSigmaS10Tbl st_2840 A0 0 F 2 d800_tl = true := rfl
private def d801_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3634 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3635 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d801_tl_ok : checkDesubChildren certSigmaS10Tbl st_2840 (A0.setP 0 1) 0 T 9 d801_tl = true := rfl
private def d802 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3632 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3633 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d802_ok : checkDesubTree certSigmaS10Tbl st_2840 ((A0.setP 0 1).setS 0 8) d802 = true := rfl
private def d801_l8 : List DesubTree := d802 :: d801_tl
private theorem d801_l8_ok : checkDesubChildren certSigmaS10Tbl st_2840 (A0.setP 0 1) 0 T 8 d801_l8 = true := checkDesubChildren_cons_of d802_ok d801_tl_ok
private def d803 : DesubTree := (DL 0)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl st_2840 ((A0.setP 0 1).setS 0 7) d803 = true := rfl
private def d801_l7 : List DesubTree := d803 :: d801_l8
private theorem d801_l7_ok : checkDesubChildren certSigmaS10Tbl st_2840 (A0.setP 0 1) 0 T 7 d801_l7 = true := checkDesubChildren_cons_of d803_ok d801_l8_ok
private def d804 : DesubTree := (DL 0)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl st_2840 ((A0.setP 0 1).setS 0 6) d804 = true := rfl
private def d801_l6 : List DesubTree := d804 :: d801_l7
private theorem d801_l6_ok : checkDesubChildren certSigmaS10Tbl st_2840 (A0.setP 0 1) 0 T 6 d801_l6 = true := checkDesubChildren_cons_of d804_ok d801_l7_ok
private def d805 : DesubTree := (DL 0)
private theorem d805_ok : checkDesubTree certSigmaS10Tbl st_2840 ((A0.setP 0 1).setS 0 5) d805 = true := rfl
private def d801_l5 : List DesubTree := d805 :: d801_l6
private theorem d801_l5_ok : checkDesubChildren certSigmaS10Tbl st_2840 (A0.setP 0 1) 0 T 5 d801_l5 = true := checkDesubChildren_cons_of d805_ok d801_l6_ok
private def d806 : DesubTree := (DL 0)
private theorem d806_ok : checkDesubTree certSigmaS10Tbl st_2840 ((A0.setP 0 1).setS 0 4) d806 = true := rfl
private def d801_l4 : List DesubTree := d806 :: d801_l5
private theorem d801_l4_ok : checkDesubChildren certSigmaS10Tbl st_2840 (A0.setP 0 1) 0 T 4 d801_l4 = true := checkDesubChildren_cons_of d806_ok d801_l5_ok
private def d807 : DesubTree := (DL 0)
private theorem d807_ok : checkDesubTree certSigmaS10Tbl st_2840 ((A0.setP 0 1).setS 0 3) d807 = true := rfl
private def d801_l3 : List DesubTree := d807 :: d801_l4
private theorem d801_l3_ok : checkDesubChildren certSigmaS10Tbl st_2840 (A0.setP 0 1) 0 T 3 d801_l3 = true := checkDesubChildren_cons_of d807_ok d801_l4_ok
private def d808 : DesubTree := (DL 0)
private theorem d808_ok : checkDesubTree certSigmaS10Tbl st_2840 ((A0.setP 0 1).setS 0 2) d808 = true := rfl
private def d801_l2 : List DesubTree := d808 :: d801_l3
private theorem d801_l2_ok : checkDesubChildren certSigmaS10Tbl st_2840 (A0.setP 0 1) 0 T 2 d801_l2 = true := checkDesubChildren_cons_of d808_ok d801_l3_ok
private def d809 : DesubTree := (DL 0)
private theorem d809_ok : checkDesubTree certSigmaS10Tbl st_2840 ((A0.setP 0 1).setS 0 1) d809 = true := rfl
private def d801_l1 : List DesubTree := d809 :: d801_l2
private theorem d801_l1_ok : checkDesubChildren certSigmaS10Tbl st_2840 (A0.setP 0 1) 0 T 1 d801_l1 = true := checkDesubChildren_cons_of d809_ok d801_l2_ok
private def d810 : DesubTree := (DL 0)
private theorem d810_ok : checkDesubTree certSigmaS10Tbl st_2840 ((A0.setP 0 1).setS 0 0) d810 = true := rfl
private def d801_l0 : List DesubTree := d810 :: d801_l1
private theorem d801_l0_ok : checkDesubChildren certSigmaS10Tbl st_2840 (A0.setP 0 1) 0 T 0 d801_l0 = true := checkDesubChildren_cons_of d810_ok d801_l1_ok
private def d801 : DesubTree := BS 0 d801_l0
private theorem d801_ok : checkDesubTree certSigmaS10Tbl st_2840 (A0.setP 0 1) d801 = true := checkDesubTree_branchS_of rfl d801_l0_ok
private def d800_l1 : List DesubTree := d801 :: d800_tl
private theorem d800_l1_ok : checkDesubChildren certSigmaS10Tbl st_2840 A0 0 F 1 d800_l1 = true := checkDesubChildren_cons_of d801_ok d800_tl_ok
private def d811 : DesubTree := (DR 0)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl st_2840 (A0.setP 0 0) d811 = true := rfl
private def d800_l0 : List DesubTree := d811 :: d800_l1
private theorem d800_l0_ok : checkDesubChildren certSigmaS10Tbl st_2840 A0 0 F 0 d800_l0 = true := checkDesubChildren_cons_of d811_ok d800_l1_ok
private def d800 : DesubTree := BP 0 d800_l0
private theorem d800_ok : checkDesubTree certSigmaS10Tbl st_2840 A0 d800 = true := checkDesubTree_branchP_of rfl d800_l0_ok
private theorem st_2840_ok : ∃ st mv, certSigmaS10Tbl.get 2840 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2840) (mv := MD d800) rfl (checkSigmaMove_desub_of rfl d800_ok)

private def st_2841 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F,F]] [F] [])] 7)
private def d812_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d812_tl_ok : checkDesubChildren certSigmaS10Tbl st_2841 A0 0 T 7 d812_tl = true := rfl
private def d813_tl : List DesubTree := [(DG 3 1)]
private theorem d813_tl_ok : checkDesubChildren certSigmaS10Tbl st_2841 (A0.setS 0 6) 2 F 8 d813_tl = true := rfl
private def d814_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 680 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d814_tl_ok : checkDesubChildren certSigmaS10Tbl st_2841 ((A0.setS 0 6).setP 2 7) 1 T 0 d814_tl = true := rfl
private def d814 : DesubTree := BS 1 d814_tl
private theorem d814_ok : checkDesubTree certSigmaS10Tbl st_2841 ((A0.setS 0 6).setP 2 7) d814 = true := checkDesubTree_branchS_of rfl d814_tl_ok
private def d813_l7 : List DesubTree := d814 :: d813_tl
private theorem d813_l7_ok : checkDesubChildren certSigmaS10Tbl st_2841 (A0.setS 0 6) 2 F 7 d813_l7 = true := checkDesubChildren_cons_of d814_ok d813_tl_ok
private def d815 : DesubTree := (DG 3 1)
private theorem d815_ok : checkDesubTree certSigmaS10Tbl st_2841 ((A0.setS 0 6).setP 2 6) d815 = true := rfl
private def d813_l6 : List DesubTree := d815 :: d813_l7
private theorem d813_l6_ok : checkDesubChildren certSigmaS10Tbl st_2841 (A0.setS 0 6) 2 F 6 d813_l6 = true := checkDesubChildren_cons_of d815_ok d813_l7_ok
private def d816 : DesubTree := (DG 3 1)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl st_2841 ((A0.setS 0 6).setP 2 5) d816 = true := rfl
private def d813_l5 : List DesubTree := d816 :: d813_l6
private theorem d813_l5_ok : checkDesubChildren certSigmaS10Tbl st_2841 (A0.setS 0 6) 2 F 5 d813_l5 = true := checkDesubChildren_cons_of d816_ok d813_l6_ok
private def d817 : DesubTree := (DG 3 1)
private theorem d817_ok : checkDesubTree certSigmaS10Tbl st_2841 ((A0.setS 0 6).setP 2 4) d817 = true := rfl
private def d813_l4 : List DesubTree := d817 :: d813_l5
private theorem d813_l4_ok : checkDesubChildren certSigmaS10Tbl st_2841 (A0.setS 0 6) 2 F 4 d813_l4 = true := checkDesubChildren_cons_of d817_ok d813_l5_ok
private def d818 : DesubTree := (DG 3 1)
private theorem d818_ok : checkDesubTree certSigmaS10Tbl st_2841 ((A0.setS 0 6).setP 2 3) d818 = true := rfl
private def d813_l3 : List DesubTree := d818 :: d813_l4
private theorem d813_l3_ok : checkDesubChildren certSigmaS10Tbl st_2841 (A0.setS 0 6) 2 F 3 d813_l3 = true := checkDesubChildren_cons_of d818_ok d813_l4_ok
private def d819 : DesubTree := (DG 3 1)
private theorem d819_ok : checkDesubTree certSigmaS10Tbl st_2841 ((A0.setS 0 6).setP 2 2) d819 = true := rfl
private def d813_l2 : List DesubTree := d819 :: d813_l3
private theorem d813_l2_ok : checkDesubChildren certSigmaS10Tbl st_2841 (A0.setS 0 6) 2 F 2 d813_l2 = true := checkDesubChildren_cons_of d819_ok d813_l3_ok
private def d820 : DesubTree := (DG 3 1)
private theorem d820_ok : checkDesubTree certSigmaS10Tbl st_2841 ((A0.setS 0 6).setP 2 1) d820 = true := rfl
private def d813_l1 : List DesubTree := d820 :: d813_l2
private theorem d813_l1_ok : checkDesubChildren certSigmaS10Tbl st_2841 (A0.setS 0 6) 2 F 1 d813_l1 = true := checkDesubChildren_cons_of d820_ok d813_l2_ok
private def d821 : DesubTree := (DG 3 1)
private theorem d821_ok : checkDesubTree certSigmaS10Tbl st_2841 ((A0.setS 0 6).setP 2 0) d821 = true := rfl
private def d813_l0 : List DesubTree := d821 :: d813_l1
private theorem d813_l0_ok : checkDesubChildren certSigmaS10Tbl st_2841 (A0.setS 0 6) 2 F 0 d813_l0 = true := checkDesubChildren_cons_of d821_ok d813_l1_ok
private def d813 : DesubTree := BP 2 d813_l0
private theorem d813_ok : checkDesubTree certSigmaS10Tbl st_2841 (A0.setS 0 6) d813 = true := checkDesubTree_branchP_of rfl d813_l0_ok
private def d812_l6 : List DesubTree := d813 :: d812_tl
private theorem d812_l6_ok : checkDesubChildren certSigmaS10Tbl st_2841 A0 0 T 6 d812_l6 = true := checkDesubChildren_cons_of d813_ok d812_tl_ok
private def d822 : DesubTree := (DL 0)
private theorem d822_ok : checkDesubTree certSigmaS10Tbl st_2841 (A0.setS 0 5) d822 = true := rfl
private def d812_l5 : List DesubTree := d822 :: d812_l6
private theorem d812_l5_ok : checkDesubChildren certSigmaS10Tbl st_2841 A0 0 T 5 d812_l5 = true := checkDesubChildren_cons_of d822_ok d812_l6_ok
private def d823 : DesubTree := (DL 0)
private theorem d823_ok : checkDesubTree certSigmaS10Tbl st_2841 (A0.setS 0 4) d823 = true := rfl
private def d812_l4 : List DesubTree := d823 :: d812_l5
private theorem d812_l4_ok : checkDesubChildren certSigmaS10Tbl st_2841 A0 0 T 4 d812_l4 = true := checkDesubChildren_cons_of d823_ok d812_l5_ok
private def d824 : DesubTree := (DL 0)
private theorem d824_ok : checkDesubTree certSigmaS10Tbl st_2841 (A0.setS 0 3) d824 = true := rfl
private def d812_l3 : List DesubTree := d824 :: d812_l4
private theorem d812_l3_ok : checkDesubChildren certSigmaS10Tbl st_2841 A0 0 T 3 d812_l3 = true := checkDesubChildren_cons_of d824_ok d812_l4_ok
private def d825 : DesubTree := (DL 0)
private theorem d825_ok : checkDesubTree certSigmaS10Tbl st_2841 (A0.setS 0 2) d825 = true := rfl
private def d812_l2 : List DesubTree := d825 :: d812_l3
private theorem d812_l2_ok : checkDesubChildren certSigmaS10Tbl st_2841 A0 0 T 2 d812_l2 = true := checkDesubChildren_cons_of d825_ok d812_l3_ok
private def d826 : DesubTree := (DL 0)
private theorem d826_ok : checkDesubTree certSigmaS10Tbl st_2841 (A0.setS 0 1) d826 = true := rfl
private def d812_l1 : List DesubTree := d826 :: d812_l2
private theorem d812_l1_ok : checkDesubChildren certSigmaS10Tbl st_2841 A0 0 T 1 d812_l1 = true := checkDesubChildren_cons_of d826_ok d812_l2_ok
private def d827 : DesubTree := (DL 0)
private theorem d827_ok : checkDesubTree certSigmaS10Tbl st_2841 (A0.setS 0 0) d827 = true := rfl
private def d812_l0 : List DesubTree := d827 :: d812_l1
private theorem d812_l0_ok : checkDesubChildren certSigmaS10Tbl st_2841 A0 0 T 0 d812_l0 = true := checkDesubChildren_cons_of d827_ok d812_l1_ok
private def d812 : DesubTree := BS 0 d812_l0
private theorem d812_ok : checkDesubTree certSigmaS10Tbl st_2841 A0 d812 = true := checkDesubTree_branchS_of rfl d812_l0_ok
private theorem st_2841_ok : ∃ st mv, certSigmaS10Tbl.get 2841 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2841) (mv := MD d812) rfl (checkSigmaMove_desub_of rfl d812_ok)

private def st_2842 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 7)
private def d828_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d828_tl_ok : checkDesubChildren certSigmaS10Tbl st_2842 A0 0 T 7 d828_tl = true := rfl
private def d829_tl : List DesubTree := [(DG 3 1)]
private theorem d829_tl_ok : checkDesubChildren certSigmaS10Tbl st_2842 (A0.setS 0 6) 2 F 8 d829_tl = true := rfl
private def d830_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3636 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d830_tl_ok : checkDesubChildren certSigmaS10Tbl st_2842 ((A0.setS 0 6).setP 2 7) 1 T 0 d830_tl = true := rfl
private def d830 : DesubTree := BS 1 d830_tl
private theorem d830_ok : checkDesubTree certSigmaS10Tbl st_2842 ((A0.setS 0 6).setP 2 7) d830 = true := checkDesubTree_branchS_of rfl d830_tl_ok
private def d829_l7 : List DesubTree := d830 :: d829_tl
private theorem d829_l7_ok : checkDesubChildren certSigmaS10Tbl st_2842 (A0.setS 0 6) 2 F 7 d829_l7 = true := checkDesubChildren_cons_of d830_ok d829_tl_ok
private def d831 : DesubTree := (DG 3 1)
private theorem d831_ok : checkDesubTree certSigmaS10Tbl st_2842 ((A0.setS 0 6).setP 2 6) d831 = true := rfl
private def d829_l6 : List DesubTree := d831 :: d829_l7
private theorem d829_l6_ok : checkDesubChildren certSigmaS10Tbl st_2842 (A0.setS 0 6) 2 F 6 d829_l6 = true := checkDesubChildren_cons_of d831_ok d829_l7_ok
private def d832 : DesubTree := (DG 3 1)
private theorem d832_ok : checkDesubTree certSigmaS10Tbl st_2842 ((A0.setS 0 6).setP 2 5) d832 = true := rfl
private def d829_l5 : List DesubTree := d832 :: d829_l6
private theorem d829_l5_ok : checkDesubChildren certSigmaS10Tbl st_2842 (A0.setS 0 6) 2 F 5 d829_l5 = true := checkDesubChildren_cons_of d832_ok d829_l6_ok
private def d833 : DesubTree := (DG 3 1)
private theorem d833_ok : checkDesubTree certSigmaS10Tbl st_2842 ((A0.setS 0 6).setP 2 4) d833 = true := rfl
private def d829_l4 : List DesubTree := d833 :: d829_l5
private theorem d829_l4_ok : checkDesubChildren certSigmaS10Tbl st_2842 (A0.setS 0 6) 2 F 4 d829_l4 = true := checkDesubChildren_cons_of d833_ok d829_l5_ok
private def d834 : DesubTree := (DG 3 1)
private theorem d834_ok : checkDesubTree certSigmaS10Tbl st_2842 ((A0.setS 0 6).setP 2 3) d834 = true := rfl
private def d829_l3 : List DesubTree := d834 :: d829_l4
private theorem d829_l3_ok : checkDesubChildren certSigmaS10Tbl st_2842 (A0.setS 0 6) 2 F 3 d829_l3 = true := checkDesubChildren_cons_of d834_ok d829_l4_ok
private def d835 : DesubTree := (DG 3 1)
private theorem d835_ok : checkDesubTree certSigmaS10Tbl st_2842 ((A0.setS 0 6).setP 2 2) d835 = true := rfl
private def d829_l2 : List DesubTree := d835 :: d829_l3
private theorem d829_l2_ok : checkDesubChildren certSigmaS10Tbl st_2842 (A0.setS 0 6) 2 F 2 d829_l2 = true := checkDesubChildren_cons_of d835_ok d829_l3_ok
private def d836 : DesubTree := (DG 3 1)
private theorem d836_ok : checkDesubTree certSigmaS10Tbl st_2842 ((A0.setS 0 6).setP 2 1) d836 = true := rfl
private def d829_l1 : List DesubTree := d836 :: d829_l2
private theorem d829_l1_ok : checkDesubChildren certSigmaS10Tbl st_2842 (A0.setS 0 6) 2 F 1 d829_l1 = true := checkDesubChildren_cons_of d836_ok d829_l2_ok
private def d837 : DesubTree := (DG 3 1)
private theorem d837_ok : checkDesubTree certSigmaS10Tbl st_2842 ((A0.setS 0 6).setP 2 0) d837 = true := rfl
private def d829_l0 : List DesubTree := d837 :: d829_l1
private theorem d829_l0_ok : checkDesubChildren certSigmaS10Tbl st_2842 (A0.setS 0 6) 2 F 0 d829_l0 = true := checkDesubChildren_cons_of d837_ok d829_l1_ok
private def d829 : DesubTree := BP 2 d829_l0
private theorem d829_ok : checkDesubTree certSigmaS10Tbl st_2842 (A0.setS 0 6) d829 = true := checkDesubTree_branchP_of rfl d829_l0_ok
private def d828_l6 : List DesubTree := d829 :: d828_tl
private theorem d828_l6_ok : checkDesubChildren certSigmaS10Tbl st_2842 A0 0 T 6 d828_l6 = true := checkDesubChildren_cons_of d829_ok d828_tl_ok
private def d838 : DesubTree := (DL 0)
private theorem d838_ok : checkDesubTree certSigmaS10Tbl st_2842 (A0.setS 0 5) d838 = true := rfl
private def d828_l5 : List DesubTree := d838 :: d828_l6
private theorem d828_l5_ok : checkDesubChildren certSigmaS10Tbl st_2842 A0 0 T 5 d828_l5 = true := checkDesubChildren_cons_of d838_ok d828_l6_ok
private def d839 : DesubTree := (DL 0)
private theorem d839_ok : checkDesubTree certSigmaS10Tbl st_2842 (A0.setS 0 4) d839 = true := rfl
private def d828_l4 : List DesubTree := d839 :: d828_l5
private theorem d828_l4_ok : checkDesubChildren certSigmaS10Tbl st_2842 A0 0 T 4 d828_l4 = true := checkDesubChildren_cons_of d839_ok d828_l5_ok
private def d840 : DesubTree := (DL 0)
private theorem d840_ok : checkDesubTree certSigmaS10Tbl st_2842 (A0.setS 0 3) d840 = true := rfl
private def d828_l3 : List DesubTree := d840 :: d828_l4
private theorem d828_l3_ok : checkDesubChildren certSigmaS10Tbl st_2842 A0 0 T 3 d828_l3 = true := checkDesubChildren_cons_of d840_ok d828_l4_ok
private def d841 : DesubTree := (DL 0)
private theorem d841_ok : checkDesubTree certSigmaS10Tbl st_2842 (A0.setS 0 2) d841 = true := rfl
private def d828_l2 : List DesubTree := d841 :: d828_l3
private theorem d828_l2_ok : checkDesubChildren certSigmaS10Tbl st_2842 A0 0 T 2 d828_l2 = true := checkDesubChildren_cons_of d841_ok d828_l3_ok
private def d842 : DesubTree := (DL 0)
private theorem d842_ok : checkDesubTree certSigmaS10Tbl st_2842 (A0.setS 0 1) d842 = true := rfl
private def d828_l1 : List DesubTree := d842 :: d828_l2
private theorem d828_l1_ok : checkDesubChildren certSigmaS10Tbl st_2842 A0 0 T 1 d828_l1 = true := checkDesubChildren_cons_of d842_ok d828_l2_ok
private def d843 : DesubTree := (DL 0)
private theorem d843_ok : checkDesubTree certSigmaS10Tbl st_2842 (A0.setS 0 0) d843 = true := rfl
private def d828_l0 : List DesubTree := d843 :: d828_l1
private theorem d828_l0_ok : checkDesubChildren certSigmaS10Tbl st_2842 A0 0 T 0 d828_l0 = true := checkDesubChildren_cons_of d843_ok d828_l1_ok
private def d828 : DesubTree := BS 0 d828_l0
private theorem d828_ok : checkDesubTree certSigmaS10Tbl st_2842 A0 d828 = true := checkDesubTree_branchS_of rfl d828_l0_ok
private theorem st_2842_ok : ∃ st mv, certSigmaS10Tbl.get 2842 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2842) (mv := MD d828) rfl (checkSigmaMove_desub_of rfl d828_ok)

private def st_2843 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F]] [F] [])] 7)
private def d844_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d844_tl_ok : checkDesubChildren certSigmaS10Tbl st_2843 A0 0 F 2 d844_tl = true := rfl
private def d845_tl : List DesubTree := []
private theorem d845_tl_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 11 d845_tl = true := rfl
private def d846_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d846_tl_ok : checkDesubChildren certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 10) 1 F 2 d846_tl = true := rfl
private def d847_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 691 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d847_tl_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 9 d847_tl = true := rfl
private def d848 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d848_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 8) d848 = true := rfl
private def d847_l8 : List DesubTree := d848 :: d847_tl
private theorem d847_l8_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 8 d847_l8 = true := checkDesubChildren_cons_of d848_ok d847_tl_ok
private def d849 : DesubTree := (DL 0)
private theorem d849_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 7) d849 = true := rfl
private def d847_l7 : List DesubTree := d849 :: d847_l8
private theorem d847_l7_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 7 d847_l7 = true := checkDesubChildren_cons_of d849_ok d847_l8_ok
private def d850 : DesubTree := (DL 0)
private theorem d850_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 6) d850 = true := rfl
private def d847_l6 : List DesubTree := d850 :: d847_l7
private theorem d847_l6_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 6 d847_l6 = true := checkDesubChildren_cons_of d850_ok d847_l7_ok
private def d851 : DesubTree := (DL 0)
private theorem d851_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 5) d851 = true := rfl
private def d847_l5 : List DesubTree := d851 :: d847_l6
private theorem d847_l5_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 5 d847_l5 = true := checkDesubChildren_cons_of d851_ok d847_l6_ok
private def d852 : DesubTree := (DL 0)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 4) d852 = true := rfl
private def d847_l4 : List DesubTree := d852 :: d847_l5
private theorem d847_l4_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 4 d847_l4 = true := checkDesubChildren_cons_of d852_ok d847_l5_ok
private def d853 : DesubTree := (DL 0)
private theorem d853_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 3) d853 = true := rfl
private def d847_l3 : List DesubTree := d853 :: d847_l4
private theorem d847_l3_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 3 d847_l3 = true := checkDesubChildren_cons_of d853_ok d847_l4_ok
private def d854 : DesubTree := (DL 0)
private theorem d854_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 2) d854 = true := rfl
private def d847_l2 : List DesubTree := d854 :: d847_l3
private theorem d847_l2_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 2 d847_l2 = true := checkDesubChildren_cons_of d854_ok d847_l3_ok
private def d855 : DesubTree := (DL 0)
private theorem d855_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 1) d855 = true := rfl
private def d847_l1 : List DesubTree := d855 :: d847_l2
private theorem d847_l1_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 1 d847_l1 = true := checkDesubChildren_cons_of d855_ok d847_l2_ok
private def d856 : DesubTree := (DL 0)
private theorem d856_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 0) d856 = true := rfl
private def d847_l0 : List DesubTree := d856 :: d847_l1
private theorem d847_l0_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 0 d847_l0 = true := checkDesubChildren_cons_of d856_ok d847_l1_ok
private def d847 : DesubTree := BS 0 d847_l0
private theorem d847_ok : checkDesubTree certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 1) d847 = true := checkDesubTree_branchS_of rfl d847_l0_ok
private def d846_l1 : List DesubTree := d847 :: d846_tl
private theorem d846_l1_ok : checkDesubChildren certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 10) 1 F 1 d846_l1 = true := checkDesubChildren_cons_of d847_ok d846_tl_ok
private def d857 : DesubTree := (DR 4)
private theorem d857_ok : checkDesubTree certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 10).setP 1 0) d857 = true := rfl
private def d846_l0 : List DesubTree := d857 :: d846_l1
private theorem d846_l0_ok : checkDesubChildren certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 10) 1 F 0 d846_l0 = true := checkDesubChildren_cons_of d857_ok d846_l1_ok
private def d846 : DesubTree := BP 1 d846_l0
private theorem d846_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 10) d846 = true := checkDesubTree_branchP_of rfl d846_l0_ok
private def d845_l10 : List DesubTree := d846 :: d845_tl
private theorem d845_l10_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 10 d845_l10 = true := checkDesubChildren_cons_of d846_ok d845_tl_ok
private def d858 : DesubTree := (DG 3 0)
private theorem d858_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 9) d858 = true := rfl
private def d845_l9 : List DesubTree := d858 :: d845_l10
private theorem d845_l9_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 9 d845_l9 = true := checkDesubChildren_cons_of d858_ok d845_l10_ok
private def d859_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d859_tl_ok : checkDesubChildren certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 8) 1 F 2 d859_tl = true := rfl
private def d860_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 690 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 692 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d860_tl_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 9 d860_tl = true := rfl
private def d861 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 688 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d861_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 8) d861 = true := rfl
private def d860_l8 : List DesubTree := d861 :: d860_tl
private theorem d860_l8_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 8 d860_l8 = true := checkDesubChildren_cons_of d861_ok d860_tl_ok
private def d862 : DesubTree := (DL 0)
private theorem d862_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 7) d862 = true := rfl
private def d860_l7 : List DesubTree := d862 :: d860_l8
private theorem d860_l7_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 7 d860_l7 = true := checkDesubChildren_cons_of d862_ok d860_l8_ok
private def d863 : DesubTree := (DL 0)
private theorem d863_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 6) d863 = true := rfl
private def d860_l6 : List DesubTree := d863 :: d860_l7
private theorem d860_l6_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 6 d860_l6 = true := checkDesubChildren_cons_of d863_ok d860_l7_ok
private def d864 : DesubTree := (DL 0)
private theorem d864_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 5) d864 = true := rfl
private def d860_l5 : List DesubTree := d864 :: d860_l6
private theorem d860_l5_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 5 d860_l5 = true := checkDesubChildren_cons_of d864_ok d860_l6_ok
private def d865 : DesubTree := (DL 0)
private theorem d865_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 4) d865 = true := rfl
private def d860_l4 : List DesubTree := d865 :: d860_l5
private theorem d860_l4_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 4 d860_l4 = true := checkDesubChildren_cons_of d865_ok d860_l5_ok
private def d866 : DesubTree := (DL 0)
private theorem d866_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 3) d866 = true := rfl
private def d860_l3 : List DesubTree := d866 :: d860_l4
private theorem d860_l3_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 3 d860_l3 = true := checkDesubChildren_cons_of d866_ok d860_l4_ok
private def d867 : DesubTree := (DL 0)
private theorem d867_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 2) d867 = true := rfl
private def d860_l2 : List DesubTree := d867 :: d860_l3
private theorem d860_l2_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 2 d860_l2 = true := checkDesubChildren_cons_of d867_ok d860_l3_ok
private def d868 : DesubTree := (DL 0)
private theorem d868_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 1) d868 = true := rfl
private def d860_l1 : List DesubTree := d868 :: d860_l2
private theorem d860_l1_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 1 d860_l1 = true := checkDesubChildren_cons_of d868_ok d860_l2_ok
private def d869 : DesubTree := (DL 0)
private theorem d869_ok : checkDesubTree certSigmaS10Tbl st_2843 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 0) d869 = true := rfl
private def d860_l0 : List DesubTree := d869 :: d860_l1
private theorem d860_l0_ok : checkDesubChildren certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 0 d860_l0 = true := checkDesubChildren_cons_of d869_ok d860_l1_ok
private def d860 : DesubTree := BS 0 d860_l0
private theorem d860_ok : checkDesubTree certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 1) d860 = true := checkDesubTree_branchS_of rfl d860_l0_ok
private def d859_l1 : List DesubTree := d860 :: d859_tl
private theorem d859_l1_ok : checkDesubChildren certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 8) 1 F 1 d859_l1 = true := checkDesubChildren_cons_of d860_ok d859_tl_ok
private def d870 : DesubTree := (DR 4)
private theorem d870_ok : checkDesubTree certSigmaS10Tbl st_2843 (((A0.setP 0 1).setS 2 8).setP 1 0) d870 = true := rfl
private def d859_l0 : List DesubTree := d870 :: d859_l1
private theorem d859_l0_ok : checkDesubChildren certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 8) 1 F 0 d859_l0 = true := checkDesubChildren_cons_of d870_ok d859_l1_ok
private def d859 : DesubTree := BP 1 d859_l0
private theorem d859_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 8) d859 = true := checkDesubTree_branchP_of rfl d859_l0_ok
private def d845_l8 : List DesubTree := d859 :: d845_l9
private theorem d845_l8_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 8 d845_l8 = true := checkDesubChildren_cons_of d859_ok d845_l9_ok
private def d871 : DesubTree := (DG 3 0)
private theorem d871_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 7) d871 = true := rfl
private def d845_l7 : List DesubTree := d871 :: d845_l8
private theorem d845_l7_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 7 d845_l7 = true := checkDesubChildren_cons_of d871_ok d845_l8_ok
private def d872 : DesubTree := (DG 3 0)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 6) d872 = true := rfl
private def d845_l6 : List DesubTree := d872 :: d845_l7
private theorem d845_l6_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 6 d845_l6 = true := checkDesubChildren_cons_of d872_ok d845_l7_ok
private def d873 : DesubTree := (DG 3 0)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 5) d873 = true := rfl
private def d845_l5 : List DesubTree := d873 :: d845_l6
private theorem d845_l5_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 5 d845_l5 = true := checkDesubChildren_cons_of d873_ok d845_l6_ok
private def d874 : DesubTree := (DG 3 0)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 4) d874 = true := rfl
private def d845_l4 : List DesubTree := d874 :: d845_l5
private theorem d845_l4_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 4 d845_l4 = true := checkDesubChildren_cons_of d874_ok d845_l5_ok
private def d875 : DesubTree := (DG 3 0)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 3) d875 = true := rfl
private def d845_l3 : List DesubTree := d875 :: d845_l4
private theorem d845_l3_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 3 d845_l3 = true := checkDesubChildren_cons_of d875_ok d845_l4_ok
private def d876 : DesubTree := (DG 3 0)
private theorem d876_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 2) d876 = true := rfl
private def d845_l2 : List DesubTree := d876 :: d845_l3
private theorem d845_l2_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 2 d845_l2 = true := checkDesubChildren_cons_of d876_ok d845_l3_ok
private def d877 : DesubTree := (DG 3 0)
private theorem d877_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 1) d877 = true := rfl
private def d845_l1 : List DesubTree := d877 :: d845_l2
private theorem d845_l1_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 1 d845_l1 = true := checkDesubChildren_cons_of d877_ok d845_l2_ok
private def d878 : DesubTree := (DG 3 0)
private theorem d878_ok : checkDesubTree certSigmaS10Tbl st_2843 ((A0.setP 0 1).setS 2 0) d878 = true := rfl
private def d845_l0 : List DesubTree := d878 :: d845_l1
private theorem d845_l0_ok : checkDesubChildren certSigmaS10Tbl st_2843 (A0.setP 0 1) 2 T 0 d845_l0 = true := checkDesubChildren_cons_of d878_ok d845_l1_ok
private def d845 : DesubTree := BS 2 d845_l0
private theorem d845_ok : checkDesubTree certSigmaS10Tbl st_2843 (A0.setP 0 1) d845 = true := checkDesubTree_branchS_of rfl d845_l0_ok
private def d844_l1 : List DesubTree := d845 :: d844_tl
private theorem d844_l1_ok : checkDesubChildren certSigmaS10Tbl st_2843 A0 0 F 1 d844_l1 = true := checkDesubChildren_cons_of d845_ok d844_tl_ok
private def d879 : DesubTree := (DR 0)
private theorem d879_ok : checkDesubTree certSigmaS10Tbl st_2843 (A0.setP 0 0) d879 = true := rfl
private def d844_l0 : List DesubTree := d879 :: d844_l1
private theorem d844_l0_ok : checkDesubChildren certSigmaS10Tbl st_2843 A0 0 F 0 d844_l0 = true := checkDesubChildren_cons_of d879_ok d844_l1_ok
private def d844 : DesubTree := BP 0 d844_l0
private theorem d844_ok : checkDesubTree certSigmaS10Tbl st_2843 A0 d844 = true := checkDesubTree_branchP_of rfl d844_l0_ok
private theorem st_2843_ok : ∃ st mv, certSigmaS10Tbl.get 2843 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2843) (mv := MD d844) rfl (checkSigmaMove_desub_of rfl d844_ok)

private def st_2844 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d880_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d880_tl_ok : checkDesubChildren certSigmaS10Tbl st_2844 A0 0 F 2 d880_tl = true := rfl
private def d881_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3639 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3640 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d881_tl_ok : checkDesubChildren certSigmaS10Tbl st_2844 (A0.setP 0 1) 0 T 9 d881_tl = true := rfl
private def d882 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3637 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3638 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d882_ok : checkDesubTree certSigmaS10Tbl st_2844 ((A0.setP 0 1).setS 0 8) d882 = true := rfl
private def d881_l8 : List DesubTree := d882 :: d881_tl
private theorem d881_l8_ok : checkDesubChildren certSigmaS10Tbl st_2844 (A0.setP 0 1) 0 T 8 d881_l8 = true := checkDesubChildren_cons_of d882_ok d881_tl_ok
private def d883 : DesubTree := (DL 0)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl st_2844 ((A0.setP 0 1).setS 0 7) d883 = true := rfl
private def d881_l7 : List DesubTree := d883 :: d881_l8
private theorem d881_l7_ok : checkDesubChildren certSigmaS10Tbl st_2844 (A0.setP 0 1) 0 T 7 d881_l7 = true := checkDesubChildren_cons_of d883_ok d881_l8_ok
private def d884 : DesubTree := (DL 0)
private theorem d884_ok : checkDesubTree certSigmaS10Tbl st_2844 ((A0.setP 0 1).setS 0 6) d884 = true := rfl
private def d881_l6 : List DesubTree := d884 :: d881_l7
private theorem d881_l6_ok : checkDesubChildren certSigmaS10Tbl st_2844 (A0.setP 0 1) 0 T 6 d881_l6 = true := checkDesubChildren_cons_of d884_ok d881_l7_ok
private def d885 : DesubTree := (DL 0)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl st_2844 ((A0.setP 0 1).setS 0 5) d885 = true := rfl
private def d881_l5 : List DesubTree := d885 :: d881_l6
private theorem d881_l5_ok : checkDesubChildren certSigmaS10Tbl st_2844 (A0.setP 0 1) 0 T 5 d881_l5 = true := checkDesubChildren_cons_of d885_ok d881_l6_ok
private def d886 : DesubTree := (DL 0)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl st_2844 ((A0.setP 0 1).setS 0 4) d886 = true := rfl
private def d881_l4 : List DesubTree := d886 :: d881_l5
private theorem d881_l4_ok : checkDesubChildren certSigmaS10Tbl st_2844 (A0.setP 0 1) 0 T 4 d881_l4 = true := checkDesubChildren_cons_of d886_ok d881_l5_ok
private def d887 : DesubTree := (DL 0)
private theorem d887_ok : checkDesubTree certSigmaS10Tbl st_2844 ((A0.setP 0 1).setS 0 3) d887 = true := rfl
private def d881_l3 : List DesubTree := d887 :: d881_l4
private theorem d881_l3_ok : checkDesubChildren certSigmaS10Tbl st_2844 (A0.setP 0 1) 0 T 3 d881_l3 = true := checkDesubChildren_cons_of d887_ok d881_l4_ok
private def d888 : DesubTree := (DL 0)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl st_2844 ((A0.setP 0 1).setS 0 2) d888 = true := rfl
private def d881_l2 : List DesubTree := d888 :: d881_l3
private theorem d881_l2_ok : checkDesubChildren certSigmaS10Tbl st_2844 (A0.setP 0 1) 0 T 2 d881_l2 = true := checkDesubChildren_cons_of d888_ok d881_l3_ok
private def d889 : DesubTree := (DL 0)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl st_2844 ((A0.setP 0 1).setS 0 1) d889 = true := rfl
private def d881_l1 : List DesubTree := d889 :: d881_l2
private theorem d881_l1_ok : checkDesubChildren certSigmaS10Tbl st_2844 (A0.setP 0 1) 0 T 1 d881_l1 = true := checkDesubChildren_cons_of d889_ok d881_l2_ok
private def d890 : DesubTree := (DL 0)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl st_2844 ((A0.setP 0 1).setS 0 0) d890 = true := rfl
private def d881_l0 : List DesubTree := d890 :: d881_l1
private theorem d881_l0_ok : checkDesubChildren certSigmaS10Tbl st_2844 (A0.setP 0 1) 0 T 0 d881_l0 = true := checkDesubChildren_cons_of d890_ok d881_l1_ok
private def d881 : DesubTree := BS 0 d881_l0
private theorem d881_ok : checkDesubTree certSigmaS10Tbl st_2844 (A0.setP 0 1) d881 = true := checkDesubTree_branchS_of rfl d881_l0_ok
private def d880_l1 : List DesubTree := d881 :: d880_tl
private theorem d880_l1_ok : checkDesubChildren certSigmaS10Tbl st_2844 A0 0 F 1 d880_l1 = true := checkDesubChildren_cons_of d881_ok d880_tl_ok
private def d891 : DesubTree := (DR 0)
private theorem d891_ok : checkDesubTree certSigmaS10Tbl st_2844 (A0.setP 0 0) d891 = true := rfl
private def d880_l0 : List DesubTree := d891 :: d880_l1
private theorem d880_l0_ok : checkDesubChildren certSigmaS10Tbl st_2844 A0 0 F 0 d880_l0 = true := checkDesubChildren_cons_of d891_ok d880_l1_ok
private def d880 : DesubTree := BP 0 d880_l0
private theorem d880_ok : checkDesubTree certSigmaS10Tbl st_2844 A0 d880 = true := checkDesubTree_branchP_of rfl d880_l0_ok
private theorem st_2844_ok : ∃ st mv, certSigmaS10Tbl.get 2844 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2844) (mv := MD d880) rfl (checkSigmaMove_desub_of rfl d880_ok)

private def st_2845 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d892_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d892_tl_ok : checkDesubChildren certSigmaS10Tbl st_2845 A0 0 F 2 d892_tl = true := rfl
private def d893_tl : List DesubTree := []
private theorem d893_tl_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 11 d893_tl = true := rfl
private def d894_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d894_tl_ok : checkDesubChildren certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 10) 1 F 2 d894_tl = true := rfl
private def d895_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3644 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3646 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d895_tl_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 9 d895_tl = true := rfl
private def d896 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3642 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3643 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d896_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 8) d896 = true := rfl
private def d895_l8 : List DesubTree := d896 :: d895_tl
private theorem d895_l8_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 8 d895_l8 = true := checkDesubChildren_cons_of d896_ok d895_tl_ok
private def d897 : DesubTree := (DL 0)
private theorem d897_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 7) d897 = true := rfl
private def d895_l7 : List DesubTree := d897 :: d895_l8
private theorem d895_l7_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 7 d895_l7 = true := checkDesubChildren_cons_of d897_ok d895_l8_ok
private def d898 : DesubTree := (DL 0)
private theorem d898_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 6) d898 = true := rfl
private def d895_l6 : List DesubTree := d898 :: d895_l7
private theorem d895_l6_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 6 d895_l6 = true := checkDesubChildren_cons_of d898_ok d895_l7_ok
private def d899 : DesubTree := (DL 0)
private theorem d899_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 5) d899 = true := rfl
private def d895_l5 : List DesubTree := d899 :: d895_l6
private theorem d895_l5_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 5 d895_l5 = true := checkDesubChildren_cons_of d899_ok d895_l6_ok
private def d900 : DesubTree := (DL 0)
private theorem d900_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 4) d900 = true := rfl
private def d895_l4 : List DesubTree := d900 :: d895_l5
private theorem d895_l4_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 4 d895_l4 = true := checkDesubChildren_cons_of d900_ok d895_l5_ok
private def d901 : DesubTree := (DL 0)
private theorem d901_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 3) d901 = true := rfl
private def d895_l3 : List DesubTree := d901 :: d895_l4
private theorem d895_l3_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 3 d895_l3 = true := checkDesubChildren_cons_of d901_ok d895_l4_ok
private def d902 : DesubTree := (DL 0)
private theorem d902_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 2) d902 = true := rfl
private def d895_l2 : List DesubTree := d902 :: d895_l3
private theorem d895_l2_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 2 d895_l2 = true := checkDesubChildren_cons_of d902_ok d895_l3_ok
private def d903 : DesubTree := (DL 0)
private theorem d903_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 1) d903 = true := rfl
private def d895_l1 : List DesubTree := d903 :: d895_l2
private theorem d895_l1_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 1 d895_l1 = true := checkDesubChildren_cons_of d903_ok d895_l2_ok
private def d904 : DesubTree := (DL 0)
private theorem d904_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 0) d904 = true := rfl
private def d895_l0 : List DesubTree := d904 :: d895_l1
private theorem d895_l0_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 0 d895_l0 = true := checkDesubChildren_cons_of d904_ok d895_l1_ok
private def d895 : DesubTree := BS 0 d895_l0
private theorem d895_ok : checkDesubTree certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 1) d895 = true := checkDesubTree_branchS_of rfl d895_l0_ok
private def d894_l1 : List DesubTree := d895 :: d894_tl
private theorem d894_l1_ok : checkDesubChildren certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 10) 1 F 1 d894_l1 = true := checkDesubChildren_cons_of d895_ok d894_tl_ok
private def d905 : DesubTree := (DR 4)
private theorem d905_ok : checkDesubTree certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 10).setP 1 0) d905 = true := rfl
private def d894_l0 : List DesubTree := d905 :: d894_l1
private theorem d894_l0_ok : checkDesubChildren certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 10) 1 F 0 d894_l0 = true := checkDesubChildren_cons_of d905_ok d894_l1_ok
private def d894 : DesubTree := BP 1 d894_l0
private theorem d894_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 10) d894 = true := checkDesubTree_branchP_of rfl d894_l0_ok
private def d893_l10 : List DesubTree := d894 :: d893_tl
private theorem d893_l10_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 10 d893_l10 = true := checkDesubChildren_cons_of d894_ok d893_tl_ok
private def d906 : DesubTree := (DG 3 0)
private theorem d906_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 9) d906 = true := rfl
private def d893_l9 : List DesubTree := d906 :: d893_l10
private theorem d893_l9_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 9 d893_l9 = true := checkDesubChildren_cons_of d906_ok d893_l10_ok
private def d907_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d907_tl_ok : checkDesubChildren certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 8) 1 F 2 d907_tl = true := rfl
private def d908_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 913 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3645 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d908_tl_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 9 d908_tl = true := rfl
private def d909 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3641 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 926 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d909_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 8) d909 = true := rfl
private def d908_l8 : List DesubTree := d909 :: d908_tl
private theorem d908_l8_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 8 d908_l8 = true := checkDesubChildren_cons_of d909_ok d908_tl_ok
private def d910 : DesubTree := (DL 0)
private theorem d910_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 7) d910 = true := rfl
private def d908_l7 : List DesubTree := d910 :: d908_l8
private theorem d908_l7_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 7 d908_l7 = true := checkDesubChildren_cons_of d910_ok d908_l8_ok
private def d911 : DesubTree := (DL 0)
private theorem d911_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 6) d911 = true := rfl
private def d908_l6 : List DesubTree := d911 :: d908_l7
private theorem d908_l6_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 6 d908_l6 = true := checkDesubChildren_cons_of d911_ok d908_l7_ok
private def d912 : DesubTree := (DL 0)
private theorem d912_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 5) d912 = true := rfl
private def d908_l5 : List DesubTree := d912 :: d908_l6
private theorem d908_l5_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 5 d908_l5 = true := checkDesubChildren_cons_of d912_ok d908_l6_ok
private def d913 : DesubTree := (DL 0)
private theorem d913_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 4) d913 = true := rfl
private def d908_l4 : List DesubTree := d913 :: d908_l5
private theorem d908_l4_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 4 d908_l4 = true := checkDesubChildren_cons_of d913_ok d908_l5_ok
private def d914 : DesubTree := (DL 0)
private theorem d914_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 3) d914 = true := rfl
private def d908_l3 : List DesubTree := d914 :: d908_l4
private theorem d908_l3_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 3 d908_l3 = true := checkDesubChildren_cons_of d914_ok d908_l4_ok
private def d915 : DesubTree := (DL 0)
private theorem d915_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 2) d915 = true := rfl
private def d908_l2 : List DesubTree := d915 :: d908_l3
private theorem d908_l2_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 2 d908_l2 = true := checkDesubChildren_cons_of d915_ok d908_l3_ok
private def d916 : DesubTree := (DL 0)
private theorem d916_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 1) d916 = true := rfl
private def d908_l1 : List DesubTree := d916 :: d908_l2
private theorem d908_l1_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 1 d908_l1 = true := checkDesubChildren_cons_of d916_ok d908_l2_ok
private def d917 : DesubTree := (DL 0)
private theorem d917_ok : checkDesubTree certSigmaS10Tbl st_2845 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 0) d917 = true := rfl
private def d908_l0 : List DesubTree := d917 :: d908_l1
private theorem d908_l0_ok : checkDesubChildren certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 0 d908_l0 = true := checkDesubChildren_cons_of d917_ok d908_l1_ok
private def d908 : DesubTree := BS 0 d908_l0
private theorem d908_ok : checkDesubTree certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 1) d908 = true := checkDesubTree_branchS_of rfl d908_l0_ok
private def d907_l1 : List DesubTree := d908 :: d907_tl
private theorem d907_l1_ok : checkDesubChildren certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 8) 1 F 1 d907_l1 = true := checkDesubChildren_cons_of d908_ok d907_tl_ok
private def d918 : DesubTree := (DR 4)
private theorem d918_ok : checkDesubTree certSigmaS10Tbl st_2845 (((A0.setP 0 1).setS 2 8).setP 1 0) d918 = true := rfl
private def d907_l0 : List DesubTree := d918 :: d907_l1
private theorem d907_l0_ok : checkDesubChildren certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 8) 1 F 0 d907_l0 = true := checkDesubChildren_cons_of d918_ok d907_l1_ok
private def d907 : DesubTree := BP 1 d907_l0
private theorem d907_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 8) d907 = true := checkDesubTree_branchP_of rfl d907_l0_ok
private def d893_l8 : List DesubTree := d907 :: d893_l9
private theorem d893_l8_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 8 d893_l8 = true := checkDesubChildren_cons_of d907_ok d893_l9_ok
private def d919 : DesubTree := (DG 3 0)
private theorem d919_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 7) d919 = true := rfl
private def d893_l7 : List DesubTree := d919 :: d893_l8
private theorem d893_l7_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 7 d893_l7 = true := checkDesubChildren_cons_of d919_ok d893_l8_ok
private def d920 : DesubTree := (DG 3 0)
private theorem d920_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 6) d920 = true := rfl
private def d893_l6 : List DesubTree := d920 :: d893_l7
private theorem d893_l6_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 6 d893_l6 = true := checkDesubChildren_cons_of d920_ok d893_l7_ok
private def d921 : DesubTree := (DG 3 0)
private theorem d921_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 5) d921 = true := rfl
private def d893_l5 : List DesubTree := d921 :: d893_l6
private theorem d893_l5_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 5 d893_l5 = true := checkDesubChildren_cons_of d921_ok d893_l6_ok
private def d922 : DesubTree := (DG 3 0)
private theorem d922_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 4) d922 = true := rfl
private def d893_l4 : List DesubTree := d922 :: d893_l5
private theorem d893_l4_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 4 d893_l4 = true := checkDesubChildren_cons_of d922_ok d893_l5_ok
private def d923 : DesubTree := (DG 3 0)
private theorem d923_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 3) d923 = true := rfl
private def d893_l3 : List DesubTree := d923 :: d893_l4
private theorem d893_l3_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 3 d893_l3 = true := checkDesubChildren_cons_of d923_ok d893_l4_ok
private def d924 : DesubTree := (DG 3 0)
private theorem d924_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 2) d924 = true := rfl
private def d893_l2 : List DesubTree := d924 :: d893_l3
private theorem d893_l2_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 2 d893_l2 = true := checkDesubChildren_cons_of d924_ok d893_l3_ok
private def d925 : DesubTree := (DG 3 0)
private theorem d925_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 1) d925 = true := rfl
private def d893_l1 : List DesubTree := d925 :: d893_l2
private theorem d893_l1_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 1 d893_l1 = true := checkDesubChildren_cons_of d925_ok d893_l2_ok
private def d926 : DesubTree := (DG 3 0)
private theorem d926_ok : checkDesubTree certSigmaS10Tbl st_2845 ((A0.setP 0 1).setS 2 0) d926 = true := rfl
private def d893_l0 : List DesubTree := d926 :: d893_l1
private theorem d893_l0_ok : checkDesubChildren certSigmaS10Tbl st_2845 (A0.setP 0 1) 2 T 0 d893_l0 = true := checkDesubChildren_cons_of d926_ok d893_l1_ok
private def d893 : DesubTree := BS 2 d893_l0
private theorem d893_ok : checkDesubTree certSigmaS10Tbl st_2845 (A0.setP 0 1) d893 = true := checkDesubTree_branchS_of rfl d893_l0_ok
private def d892_l1 : List DesubTree := d893 :: d892_tl
private theorem d892_l1_ok : checkDesubChildren certSigmaS10Tbl st_2845 A0 0 F 1 d892_l1 = true := checkDesubChildren_cons_of d893_ok d892_tl_ok
private def d927 : DesubTree := (DR 0)
private theorem d927_ok : checkDesubTree certSigmaS10Tbl st_2845 (A0.setP 0 0) d927 = true := rfl
private def d892_l0 : List DesubTree := d927 :: d892_l1
private theorem d892_l0_ok : checkDesubChildren certSigmaS10Tbl st_2845 A0 0 F 0 d892_l0 = true := checkDesubChildren_cons_of d927_ok d892_l1_ok
private def d892 : DesubTree := BP 0 d892_l0
private theorem d892_ok : checkDesubTree certSigmaS10Tbl st_2845 A0 d892 = true := checkDesubTree_branchP_of rfl d892_l0_ok
private theorem st_2845_ok : ∃ st mv, certSigmaS10Tbl.get 2845 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2845) (mv := MD d892) rfl (checkSigmaMove_desub_of rfl d892_ok)

private def st_2846 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d928_tl : List DesubTree := []
private theorem d928_tl_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 11 d928_tl = true := rfl
private def d929_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d929_tl_ok : checkDesubChildren certSigmaS10Tbl st_2846 (A0.setS 0 10) 2 F 2 d929_tl = true := rfl
private def d930_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 9 0),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d930_tl_ok : checkDesubChildren certSigmaS10Tbl st_2846 ((A0.setS 0 10).setP 2 1) 1 T 0 d930_tl = true := rfl
private def d930 : DesubTree := BS 1 d930_tl
private theorem d930_ok : checkDesubTree certSigmaS10Tbl st_2846 ((A0.setS 0 10).setP 2 1) d930 = true := checkDesubTree_branchS_of rfl d930_tl_ok
private def d929_l1 : List DesubTree := d930 :: d929_tl
private theorem d929_l1_ok : checkDesubChildren certSigmaS10Tbl st_2846 (A0.setS 0 10) 2 F 1 d929_l1 = true := checkDesubChildren_cons_of d930_ok d929_tl_ok
private def d931 : DesubTree := (DG 3 1)
private theorem d931_ok : checkDesubTree certSigmaS10Tbl st_2846 ((A0.setS 0 10).setP 2 0) d931 = true := rfl
private def d929_l0 : List DesubTree := d931 :: d929_l1
private theorem d929_l0_ok : checkDesubChildren certSigmaS10Tbl st_2846 (A0.setS 0 10) 2 F 0 d929_l0 = true := checkDesubChildren_cons_of d931_ok d929_l1_ok
private def d929 : DesubTree := BP 2 d929_l0
private theorem d929_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 10) d929 = true := checkDesubTree_branchP_of rfl d929_l0_ok
private def d928_l10 : List DesubTree := d929 :: d928_tl
private theorem d928_l10_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 10 d928_l10 = true := checkDesubChildren_cons_of d929_ok d928_tl_ok
private def d932 : DesubTree := (DL 0)
private theorem d932_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 9) d932 = true := rfl
private def d928_l9 : List DesubTree := d932 :: d928_l10
private theorem d928_l9_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 9 d928_l9 = true := checkDesubChildren_cons_of d932_ok d928_l10_ok
private def d933 : DesubTree := (DL 0)
private theorem d933_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 8) d933 = true := rfl
private def d928_l8 : List DesubTree := d933 :: d928_l9
private theorem d928_l8_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 8 d928_l8 = true := checkDesubChildren_cons_of d933_ok d928_l9_ok
private def d934 : DesubTree := (DL 0)
private theorem d934_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 7) d934 = true := rfl
private def d928_l7 : List DesubTree := d934 :: d928_l8
private theorem d928_l7_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 7 d928_l7 = true := checkDesubChildren_cons_of d934_ok d928_l8_ok
private def d935 : DesubTree := (DL 0)
private theorem d935_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 6) d935 = true := rfl
private def d928_l6 : List DesubTree := d935 :: d928_l7
private theorem d928_l6_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 6 d928_l6 = true := checkDesubChildren_cons_of d935_ok d928_l7_ok
private def d936 : DesubTree := (DL 0)
private theorem d936_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 5) d936 = true := rfl
private def d928_l5 : List DesubTree := d936 :: d928_l6
private theorem d928_l5_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 5 d928_l5 = true := checkDesubChildren_cons_of d936_ok d928_l6_ok
private def d937 : DesubTree := (DL 0)
private theorem d937_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 4) d937 = true := rfl
private def d928_l4 : List DesubTree := d937 :: d928_l5
private theorem d928_l4_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 4 d928_l4 = true := checkDesubChildren_cons_of d937_ok d928_l5_ok
private def d938 : DesubTree := (DL 0)
private theorem d938_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 3) d938 = true := rfl
private def d928_l3 : List DesubTree := d938 :: d928_l4
private theorem d928_l3_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 3 d928_l3 = true := checkDesubChildren_cons_of d938_ok d928_l4_ok
private def d939 : DesubTree := (DL 0)
private theorem d939_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 2) d939 = true := rfl
private def d928_l2 : List DesubTree := d939 :: d928_l3
private theorem d928_l2_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 2 d928_l2 = true := checkDesubChildren_cons_of d939_ok d928_l3_ok
private def d940 : DesubTree := (DL 0)
private theorem d940_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 1) d940 = true := rfl
private def d928_l1 : List DesubTree := d940 :: d928_l2
private theorem d928_l1_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 1 d928_l1 = true := checkDesubChildren_cons_of d940_ok d928_l2_ok
private def d941 : DesubTree := (DL 0)
private theorem d941_ok : checkDesubTree certSigmaS10Tbl st_2846 (A0.setS 0 0) d941 = true := rfl
private def d928_l0 : List DesubTree := d941 :: d928_l1
private theorem d928_l0_ok : checkDesubChildren certSigmaS10Tbl st_2846 A0 0 T 0 d928_l0 = true := checkDesubChildren_cons_of d941_ok d928_l1_ok
private def d928 : DesubTree := BS 0 d928_l0
private theorem d928_ok : checkDesubTree certSigmaS10Tbl st_2846 A0 d928 = true := checkDesubTree_branchS_of rfl d928_l0_ok
private theorem st_2846_ok : ∃ st mv, certSigmaS10Tbl.get 2846 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2846) (mv := MD d928) rfl (checkSigmaMove_desub_of rfl d928_ok)

private def st_2847 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d942_tl : List DesubTree := [(DL 0)]
private theorem d942_tl_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 10 d942_tl = true := rfl
private def d943_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d943_tl_ok : checkDesubChildren certSigmaS10Tbl st_2847 (A0.setS 0 9) 2 F 4 d943_tl = true := rfl
private def d944_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3622 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d944_tl_ok : checkDesubChildren certSigmaS10Tbl st_2847 ((A0.setS 0 9).setP 2 3) 1 T 0 d944_tl = true := rfl
private def d944 : DesubTree := BS 1 d944_tl
private theorem d944_ok : checkDesubTree certSigmaS10Tbl st_2847 ((A0.setS 0 9).setP 2 3) d944 = true := checkDesubTree_branchS_of rfl d944_tl_ok
private def d943_l3 : List DesubTree := d944 :: d943_tl
private theorem d943_l3_ok : checkDesubChildren certSigmaS10Tbl st_2847 (A0.setS 0 9) 2 F 3 d943_l3 = true := checkDesubChildren_cons_of d944_ok d943_tl_ok
private def d945 : DesubTree := (DG 3 1)
private theorem d945_ok : checkDesubTree certSigmaS10Tbl st_2847 ((A0.setS 0 9).setP 2 2) d945 = true := rfl
private def d943_l2 : List DesubTree := d945 :: d943_l3
private theorem d943_l2_ok : checkDesubChildren certSigmaS10Tbl st_2847 (A0.setS 0 9) 2 F 2 d943_l2 = true := checkDesubChildren_cons_of d945_ok d943_l3_ok
private def d946 : DesubTree := (DG 3 1)
private theorem d946_ok : checkDesubTree certSigmaS10Tbl st_2847 ((A0.setS 0 9).setP 2 1) d946 = true := rfl
private def d943_l1 : List DesubTree := d946 :: d943_l2
private theorem d943_l1_ok : checkDesubChildren certSigmaS10Tbl st_2847 (A0.setS 0 9) 2 F 1 d943_l1 = true := checkDesubChildren_cons_of d946_ok d943_l2_ok
private def d947 : DesubTree := (DG 3 1)
private theorem d947_ok : checkDesubTree certSigmaS10Tbl st_2847 ((A0.setS 0 9).setP 2 0) d947 = true := rfl
private def d943_l0 : List DesubTree := d947 :: d943_l1
private theorem d943_l0_ok : checkDesubChildren certSigmaS10Tbl st_2847 (A0.setS 0 9) 2 F 0 d943_l0 = true := checkDesubChildren_cons_of d947_ok d943_l1_ok
private def d943 : DesubTree := BP 2 d943_l0
private theorem d943_ok : checkDesubTree certSigmaS10Tbl st_2847 (A0.setS 0 9) d943 = true := checkDesubTree_branchP_of rfl d943_l0_ok
private def d942_l9 : List DesubTree := d943 :: d942_tl
private theorem d942_l9_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 9 d942_l9 = true := checkDesubChildren_cons_of d943_ok d942_tl_ok
private def d948 : DesubTree := (DL 0)
private theorem d948_ok : checkDesubTree certSigmaS10Tbl st_2847 (A0.setS 0 8) d948 = true := rfl
private def d942_l8 : List DesubTree := d948 :: d942_l9
private theorem d942_l8_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 8 d942_l8 = true := checkDesubChildren_cons_of d948_ok d942_l9_ok
private def d949 : DesubTree := (DL 0)
private theorem d949_ok : checkDesubTree certSigmaS10Tbl st_2847 (A0.setS 0 7) d949 = true := rfl
private def d942_l7 : List DesubTree := d949 :: d942_l8
private theorem d942_l7_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 7 d942_l7 = true := checkDesubChildren_cons_of d949_ok d942_l8_ok
private def d950 : DesubTree := (DL 0)
private theorem d950_ok : checkDesubTree certSigmaS10Tbl st_2847 (A0.setS 0 6) d950 = true := rfl
private def d942_l6 : List DesubTree := d950 :: d942_l7
private theorem d942_l6_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 6 d942_l6 = true := checkDesubChildren_cons_of d950_ok d942_l7_ok
private def d951 : DesubTree := (DL 0)
private theorem d951_ok : checkDesubTree certSigmaS10Tbl st_2847 (A0.setS 0 5) d951 = true := rfl
private def d942_l5 : List DesubTree := d951 :: d942_l6
private theorem d942_l5_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 5 d942_l5 = true := checkDesubChildren_cons_of d951_ok d942_l6_ok
private def d952 : DesubTree := (DL 0)
private theorem d952_ok : checkDesubTree certSigmaS10Tbl st_2847 (A0.setS 0 4) d952 = true := rfl
private def d942_l4 : List DesubTree := d952 :: d942_l5
private theorem d942_l4_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 4 d942_l4 = true := checkDesubChildren_cons_of d952_ok d942_l5_ok
private def d953 : DesubTree := (DL 0)
private theorem d953_ok : checkDesubTree certSigmaS10Tbl st_2847 (A0.setS 0 3) d953 = true := rfl
private def d942_l3 : List DesubTree := d953 :: d942_l4
private theorem d942_l3_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 3 d942_l3 = true := checkDesubChildren_cons_of d953_ok d942_l4_ok
private def d954 : DesubTree := (DL 0)
private theorem d954_ok : checkDesubTree certSigmaS10Tbl st_2847 (A0.setS 0 2) d954 = true := rfl
private def d942_l2 : List DesubTree := d954 :: d942_l3
private theorem d942_l2_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 2 d942_l2 = true := checkDesubChildren_cons_of d954_ok d942_l3_ok
private def d955 : DesubTree := (DL 0)
private theorem d955_ok : checkDesubTree certSigmaS10Tbl st_2847 (A0.setS 0 1) d955 = true := rfl
private def d942_l1 : List DesubTree := d955 :: d942_l2
private theorem d942_l1_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 1 d942_l1 = true := checkDesubChildren_cons_of d955_ok d942_l2_ok
private def d956 : DesubTree := (DL 0)
private theorem d956_ok : checkDesubTree certSigmaS10Tbl st_2847 (A0.setS 0 0) d956 = true := rfl
private def d942_l0 : List DesubTree := d956 :: d942_l1
private theorem d942_l0_ok : checkDesubChildren certSigmaS10Tbl st_2847 A0 0 T 0 d942_l0 = true := checkDesubChildren_cons_of d956_ok d942_l1_ok
private def d942 : DesubTree := BS 0 d942_l0
private theorem d942_ok : checkDesubTree certSigmaS10Tbl st_2847 A0 d942 = true := checkDesubTree_branchS_of rfl d942_l0_ok
private theorem st_2847_ok : ∃ st mv, certSigmaS10Tbl.get 2847 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2847) (mv := MD d942) rfl (checkSigmaMove_desub_of rfl d942_ok)

private def st_2848 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d957_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 3630 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4)]
private theorem d957_tl_ok : checkDesubChildren certSigmaS10Tbl st_2848 A0 1 T 0 d957_tl = true := rfl
private def d957 : DesubTree := BS 1 d957_tl
private theorem d957_ok : checkDesubTree certSigmaS10Tbl st_2848 A0 d957 = true := checkDesubTree_branchS_of rfl d957_tl_ok
private theorem st_2848_ok : ∃ st mv, certSigmaS10Tbl.get 2848 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2848) (mv := MD d957) rfl (checkSigmaMove_desub_of rfl d957_ok)

private def st_2849 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F]] [F] [])] 7)
private def d958_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d958_tl_ok : checkDesubChildren certSigmaS10Tbl st_2849 A0 0 F 4 d958_tl = true := rfl
private def d959_tl : List DesubTree := [(DG 3 0)]
private theorem d959_tl_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 10 d959_tl = true := rfl
private def d960_tl : List DesubTree := [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d960_tl_ok : checkDesubChildren certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 9) 1 F 0 d960_tl = true := rfl
private def d960 : DesubTree := BP 1 d960_tl
private theorem d960_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 9) d960 = true := checkDesubTree_branchP_of rfl d960_tl_ok
private def d959_l9 : List DesubTree := d960 :: d959_tl
private theorem d959_l9_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 9 d959_l9 = true := checkDesubChildren_cons_of d960_ok d959_tl_ok
private def d961 : DesubTree := (DG 3 0)
private theorem d961_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 8) d961 = true := rfl
private def d959_l8 : List DesubTree := d961 :: d959_l9
private theorem d959_l8_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 8 d959_l8 = true := checkDesubChildren_cons_of d961_ok d959_l9_ok
private def d962 : DesubTree := (DG 3 0)
private theorem d962_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 7) d962 = true := rfl
private def d959_l7 : List DesubTree := d962 :: d959_l8
private theorem d959_l7_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 7 d959_l7 = true := checkDesubChildren_cons_of d962_ok d959_l8_ok
private def d963 : DesubTree := (DG 3 0)
private theorem d963_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 6) d963 = true := rfl
private def d959_l6 : List DesubTree := d963 :: d959_l7
private theorem d959_l6_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 6 d959_l6 = true := checkDesubChildren_cons_of d963_ok d959_l7_ok
private def d964 : DesubTree := (DG 3 0)
private theorem d964_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 5) d964 = true := rfl
private def d959_l5 : List DesubTree := d964 :: d959_l6
private theorem d959_l5_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 5 d959_l5 = true := checkDesubChildren_cons_of d964_ok d959_l6_ok
private def d965 : DesubTree := (DG 3 0)
private theorem d965_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 4) d965 = true := rfl
private def d959_l4 : List DesubTree := d965 :: d959_l5
private theorem d959_l4_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 4 d959_l4 = true := checkDesubChildren_cons_of d965_ok d959_l5_ok
private def d966 : DesubTree := (DG 3 0)
private theorem d966_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 3) d966 = true := rfl
private def d959_l3 : List DesubTree := d966 :: d959_l4
private theorem d959_l3_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 3 d959_l3 = true := checkDesubChildren_cons_of d966_ok d959_l4_ok
private def d967 : DesubTree := (DG 3 0)
private theorem d967_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 2) d967 = true := rfl
private def d959_l2 : List DesubTree := d967 :: d959_l3
private theorem d959_l2_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 2 d959_l2 = true := checkDesubChildren_cons_of d967_ok d959_l3_ok
private def d968 : DesubTree := (DG 3 0)
private theorem d968_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 1) d968 = true := rfl
private def d959_l1 : List DesubTree := d968 :: d959_l2
private theorem d959_l1_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 1 d959_l1 = true := checkDesubChildren_cons_of d968_ok d959_l2_ok
private def d969 : DesubTree := (DG 3 0)
private theorem d969_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 3).setS 2 0) d969 = true := rfl
private def d959_l0 : List DesubTree := d969 :: d959_l1
private theorem d959_l0_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 3) 2 T 0 d959_l0 = true := checkDesubChildren_cons_of d969_ok d959_l1_ok
private def d959 : DesubTree := BS 2 d959_l0
private theorem d959_ok : checkDesubTree certSigmaS10Tbl st_2849 (A0.setP 0 3) d959 = true := checkDesubTree_branchS_of rfl d959_l0_ok
private def d958_l3 : List DesubTree := d959 :: d958_tl
private theorem d958_l3_ok : checkDesubChildren certSigmaS10Tbl st_2849 A0 0 F 3 d958_l3 = true := checkDesubChildren_cons_of d959_ok d958_tl_ok
private def d970 : DesubTree := (DR 0)
private theorem d970_ok : checkDesubTree certSigmaS10Tbl st_2849 (A0.setP 0 2) d970 = true := rfl
private def d958_l2 : List DesubTree := d970 :: d958_l3
private theorem d958_l2_ok : checkDesubChildren certSigmaS10Tbl st_2849 A0 0 F 2 d958_l2 = true := checkDesubChildren_cons_of d970_ok d958_l3_ok
private def d971_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d971_tl_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 1) 2 T 6 d971_tl = true := rfl
private def d972 : DesubTree := (DG 3 0)
private theorem d972_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 1).setS 2 5) d972 = true := rfl
private def d971_l5 : List DesubTree := d972 :: d971_tl
private theorem d971_l5_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 1) 2 T 5 d971_l5 = true := checkDesubChildren_cons_of d972_ok d971_tl_ok
private def d973 : DesubTree := (DG 3 0)
private theorem d973_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 1).setS 2 4) d973 = true := rfl
private def d971_l4 : List DesubTree := d973 :: d971_l5
private theorem d971_l4_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 1) 2 T 4 d971_l4 = true := checkDesubChildren_cons_of d973_ok d971_l5_ok
private def d974 : DesubTree := (DG 3 0)
private theorem d974_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 1).setS 2 3) d974 = true := rfl
private def d971_l3 : List DesubTree := d974 :: d971_l4
private theorem d971_l3_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 1) 2 T 3 d971_l3 = true := checkDesubChildren_cons_of d974_ok d971_l4_ok
private def d975 : DesubTree := (DG 3 0)
private theorem d975_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 1).setS 2 2) d975 = true := rfl
private def d971_l2 : List DesubTree := d975 :: d971_l3
private theorem d971_l2_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 1) 2 T 2 d971_l2 = true := checkDesubChildren_cons_of d975_ok d971_l3_ok
private def d976 : DesubTree := (DG 3 0)
private theorem d976_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 1).setS 2 1) d976 = true := rfl
private def d971_l1 : List DesubTree := d976 :: d971_l2
private theorem d971_l1_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 1) 2 T 1 d971_l1 = true := checkDesubChildren_cons_of d976_ok d971_l2_ok
private def d977 : DesubTree := (DG 3 0)
private theorem d977_ok : checkDesubTree certSigmaS10Tbl st_2849 ((A0.setP 0 1).setS 2 0) d977 = true := rfl
private def d971_l0 : List DesubTree := d977 :: d971_l1
private theorem d971_l0_ok : checkDesubChildren certSigmaS10Tbl st_2849 (A0.setP 0 1) 2 T 0 d971_l0 = true := checkDesubChildren_cons_of d977_ok d971_l1_ok
private def d971 : DesubTree := BS 2 d971_l0
private theorem d971_ok : checkDesubTree certSigmaS10Tbl st_2849 (A0.setP 0 1) d971 = true := checkDesubTree_branchS_of rfl d971_l0_ok
private def d958_l1 : List DesubTree := d971 :: d958_l2
private theorem d958_l1_ok : checkDesubChildren certSigmaS10Tbl st_2849 A0 0 F 1 d958_l1 = true := checkDesubChildren_cons_of d971_ok d958_l2_ok
private def d978 : DesubTree := (DR 0)
private theorem d978_ok : checkDesubTree certSigmaS10Tbl st_2849 (A0.setP 0 0) d978 = true := rfl
private def d958_l0 : List DesubTree := d978 :: d958_l1
private theorem d958_l0_ok : checkDesubChildren certSigmaS10Tbl st_2849 A0 0 F 0 d958_l0 = true := checkDesubChildren_cons_of d978_ok d958_l1_ok
private def d958 : DesubTree := BP 0 d958_l0
private theorem d958_ok : checkDesubTree certSigmaS10Tbl st_2849 A0 d958 = true := checkDesubTree_branchP_of rfl d958_l0_ok
private theorem st_2849_ok : ∃ st mv, certSigmaS10Tbl.get 2849 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2849) (mv := MD d958) rfl (checkSigmaMove_desub_of rfl d958_ok)

private def st_2850 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d979_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d979_tl_ok : checkDesubChildren certSigmaS10Tbl st_2850 A0 0 F 1 d979_tl = true := rfl
private def d980_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d980_tl_ok : checkDesubChildren certSigmaS10Tbl st_2850 (A0.setP 0 0) 2 T 6 d980_tl = true := rfl
private def d981_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d981_tl_ok : checkDesubChildren certSigmaS10Tbl st_2850 ((A0.setP 0 0).setS 2 5) 1 F 1 d981_tl = true := rfl
private def d982_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 705 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 707 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d982_tl_ok : checkDesubChildren certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 4 d982_tl = true := rfl
private def d983 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d983_ok : checkDesubTree certSigmaS10Tbl st_2850 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 3) d983 = true := rfl
private def d982_l3 : List DesubTree := d983 :: d982_tl
private theorem d982_l3_ok : checkDesubChildren certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 3 d982_l3 = true := checkDesubChildren_cons_of d983_ok d982_tl_ok
private def d984 : DesubTree := (DL 0)
private theorem d984_ok : checkDesubTree certSigmaS10Tbl st_2850 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 2) d984 = true := rfl
private def d982_l2 : List DesubTree := d984 :: d982_l3
private theorem d982_l2_ok : checkDesubChildren certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 2 d982_l2 = true := checkDesubChildren_cons_of d984_ok d982_l3_ok
private def d985 : DesubTree := (DL 0)
private theorem d985_ok : checkDesubTree certSigmaS10Tbl st_2850 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 1) d985 = true := rfl
private def d982_l1 : List DesubTree := d985 :: d982_l2
private theorem d982_l1_ok : checkDesubChildren certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 1 d982_l1 = true := checkDesubChildren_cons_of d985_ok d982_l2_ok
private def d986 : DesubTree := (DL 0)
private theorem d986_ok : checkDesubTree certSigmaS10Tbl st_2850 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 0) d986 = true := rfl
private def d982_l0 : List DesubTree := d986 :: d982_l1
private theorem d982_l0_ok : checkDesubChildren certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 0 d982_l0 = true := checkDesubChildren_cons_of d986_ok d982_l1_ok
private def d982 : DesubTree := BS 0 d982_l0
private theorem d982_ok : checkDesubTree certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 5).setP 1 0) d982 = true := checkDesubTree_branchS_of rfl d982_l0_ok
private def d981_l0 : List DesubTree := d982 :: d981_tl
private theorem d981_l0_ok : checkDesubChildren certSigmaS10Tbl st_2850 ((A0.setP 0 0).setS 2 5) 1 F 0 d981_l0 = true := checkDesubChildren_cons_of d982_ok d981_tl_ok
private def d981 : DesubTree := BP 1 d981_l0
private theorem d981_ok : checkDesubTree certSigmaS10Tbl st_2850 ((A0.setP 0 0).setS 2 5) d981 = true := checkDesubTree_branchP_of rfl d981_l0_ok
private def d980_l5 : List DesubTree := d981 :: d980_tl
private theorem d980_l5_ok : checkDesubChildren certSigmaS10Tbl st_2850 (A0.setP 0 0) 2 T 5 d980_l5 = true := checkDesubChildren_cons_of d981_ok d980_tl_ok
private def d987 : DesubTree := (DG 3 0)
private theorem d987_ok : checkDesubTree certSigmaS10Tbl st_2850 ((A0.setP 0 0).setS 2 4) d987 = true := rfl
private def d980_l4 : List DesubTree := d987 :: d980_l5
private theorem d980_l4_ok : checkDesubChildren certSigmaS10Tbl st_2850 (A0.setP 0 0) 2 T 4 d980_l4 = true := checkDesubChildren_cons_of d987_ok d980_l5_ok
private def d988_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d988_tl_ok : checkDesubChildren certSigmaS10Tbl st_2850 ((A0.setP 0 0).setS 2 3) 1 F 1 d988_tl = true := rfl
private def d989_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 704 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d989_tl_ok : checkDesubChildren certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 4 d989_tl = true := rfl
private def d990 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 702 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d990_ok : checkDesubTree certSigmaS10Tbl st_2850 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 3) d990 = true := rfl
private def d989_l3 : List DesubTree := d990 :: d989_tl
private theorem d989_l3_ok : checkDesubChildren certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 3 d989_l3 = true := checkDesubChildren_cons_of d990_ok d989_tl_ok
private def d991 : DesubTree := (DL 0)
private theorem d991_ok : checkDesubTree certSigmaS10Tbl st_2850 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 2) d991 = true := rfl
private def d989_l2 : List DesubTree := d991 :: d989_l3
private theorem d989_l2_ok : checkDesubChildren certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 2 d989_l2 = true := checkDesubChildren_cons_of d991_ok d989_l3_ok
private def d992 : DesubTree := (DL 0)
private theorem d992_ok : checkDesubTree certSigmaS10Tbl st_2850 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 1) d992 = true := rfl
private def d989_l1 : List DesubTree := d992 :: d989_l2
private theorem d989_l1_ok : checkDesubChildren certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 1 d989_l1 = true := checkDesubChildren_cons_of d992_ok d989_l2_ok
private def d993 : DesubTree := (DL 0)
private theorem d993_ok : checkDesubTree certSigmaS10Tbl st_2850 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 0) d993 = true := rfl
private def d989_l0 : List DesubTree := d993 :: d989_l1
private theorem d989_l0_ok : checkDesubChildren certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 0 d989_l0 = true := checkDesubChildren_cons_of d993_ok d989_l1_ok
private def d989 : DesubTree := BS 0 d989_l0
private theorem d989_ok : checkDesubTree certSigmaS10Tbl st_2850 (((A0.setP 0 0).setS 2 3).setP 1 0) d989 = true := checkDesubTree_branchS_of rfl d989_l0_ok
private def d988_l0 : List DesubTree := d989 :: d988_tl
private theorem d988_l0_ok : checkDesubChildren certSigmaS10Tbl st_2850 ((A0.setP 0 0).setS 2 3) 1 F 0 d988_l0 = true := checkDesubChildren_cons_of d989_ok d988_tl_ok
private def d988 : DesubTree := BP 1 d988_l0
private theorem d988_ok : checkDesubTree certSigmaS10Tbl st_2850 ((A0.setP 0 0).setS 2 3) d988 = true := checkDesubTree_branchP_of rfl d988_l0_ok
private def d980_l3 : List DesubTree := d988 :: d980_l4
private theorem d980_l3_ok : checkDesubChildren certSigmaS10Tbl st_2850 (A0.setP 0 0) 2 T 3 d980_l3 = true := checkDesubChildren_cons_of d988_ok d980_l4_ok
private def d994 : DesubTree := (DG 3 0)
private theorem d994_ok : checkDesubTree certSigmaS10Tbl st_2850 ((A0.setP 0 0).setS 2 2) d994 = true := rfl
private def d980_l2 : List DesubTree := d994 :: d980_l3
private theorem d980_l2_ok : checkDesubChildren certSigmaS10Tbl st_2850 (A0.setP 0 0) 2 T 2 d980_l2 = true := checkDesubChildren_cons_of d994_ok d980_l3_ok
private def d995 : DesubTree := (DG 3 0)
private theorem d995_ok : checkDesubTree certSigmaS10Tbl st_2850 ((A0.setP 0 0).setS 2 1) d995 = true := rfl
private def d980_l1 : List DesubTree := d995 :: d980_l2
private theorem d980_l1_ok : checkDesubChildren certSigmaS10Tbl st_2850 (A0.setP 0 0) 2 T 1 d980_l1 = true := checkDesubChildren_cons_of d995_ok d980_l2_ok
private def d996 : DesubTree := (DG 3 0)
private theorem d996_ok : checkDesubTree certSigmaS10Tbl st_2850 ((A0.setP 0 0).setS 2 0) d996 = true := rfl
private def d980_l0 : List DesubTree := d996 :: d980_l1
private theorem d980_l0_ok : checkDesubChildren certSigmaS10Tbl st_2850 (A0.setP 0 0) 2 T 0 d980_l0 = true := checkDesubChildren_cons_of d996_ok d980_l1_ok
private def d980 : DesubTree := BS 2 d980_l0
private theorem d980_ok : checkDesubTree certSigmaS10Tbl st_2850 (A0.setP 0 0) d980 = true := checkDesubTree_branchS_of rfl d980_l0_ok
private def d979_l0 : List DesubTree := d980 :: d979_tl
private theorem d979_l0_ok : checkDesubChildren certSigmaS10Tbl st_2850 A0 0 F 0 d979_l0 = true := checkDesubChildren_cons_of d980_ok d979_tl_ok
private def d979 : DesubTree := BP 0 d979_l0
private theorem d979_ok : checkDesubTree certSigmaS10Tbl st_2850 A0 d979 = true := checkDesubTree_branchP_of rfl d979_l0_ok
private theorem st_2850_ok : ∃ st mv, certSigmaS10Tbl.get 2850 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2850) (mv := MD d979) rfl (checkSigmaMove_desub_of rfl d979_ok)

private def st_2851 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d997_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d997_tl_ok : checkDesubChildren certSigmaS10Tbl st_2851 A0 0 F 1 d997_tl = true := rfl
private def d998_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d998_tl_ok : checkDesubChildren certSigmaS10Tbl st_2851 (A0.setP 0 0) 0 T 4 d998_tl = true := rfl
private def d999 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d999_ok : checkDesubTree certSigmaS10Tbl st_2851 ((A0.setP 0 0).setS 0 3) d999 = true := rfl
private def d998_l3 : List DesubTree := d999 :: d998_tl
private theorem d998_l3_ok : checkDesubChildren certSigmaS10Tbl st_2851 (A0.setP 0 0) 0 T 3 d998_l3 = true := checkDesubChildren_cons_of d999_ok d998_tl_ok
private def d1000 : DesubTree := (DL 0)
private theorem d1000_ok : checkDesubTree certSigmaS10Tbl st_2851 ((A0.setP 0 0).setS 0 2) d1000 = true := rfl
private def d998_l2 : List DesubTree := d1000 :: d998_l3
private theorem d998_l2_ok : checkDesubChildren certSigmaS10Tbl st_2851 (A0.setP 0 0) 0 T 2 d998_l2 = true := checkDesubChildren_cons_of d1000_ok d998_l3_ok
private def d1001 : DesubTree := (DL 0)
private theorem d1001_ok : checkDesubTree certSigmaS10Tbl st_2851 ((A0.setP 0 0).setS 0 1) d1001 = true := rfl
private def d998_l1 : List DesubTree := d1001 :: d998_l2
private theorem d998_l1_ok : checkDesubChildren certSigmaS10Tbl st_2851 (A0.setP 0 0) 0 T 1 d998_l1 = true := checkDesubChildren_cons_of d1001_ok d998_l2_ok
private def d1002 : DesubTree := (DL 0)
private theorem d1002_ok : checkDesubTree certSigmaS10Tbl st_2851 ((A0.setP 0 0).setS 0 0) d1002 = true := rfl
private def d998_l0 : List DesubTree := d1002 :: d998_l1
private theorem d998_l0_ok : checkDesubChildren certSigmaS10Tbl st_2851 (A0.setP 0 0) 0 T 0 d998_l0 = true := checkDesubChildren_cons_of d1002_ok d998_l1_ok
private def d998 : DesubTree := BS 0 d998_l0
private theorem d998_ok : checkDesubTree certSigmaS10Tbl st_2851 (A0.setP 0 0) d998 = true := checkDesubTree_branchS_of rfl d998_l0_ok
private def d997_l0 : List DesubTree := d998 :: d997_tl
private theorem d997_l0_ok : checkDesubChildren certSigmaS10Tbl st_2851 A0 0 F 0 d997_l0 = true := checkDesubChildren_cons_of d998_ok d997_tl_ok
private def d997 : DesubTree := BP 0 d997_l0
private theorem d997_ok : checkDesubTree certSigmaS10Tbl st_2851 A0 d997 = true := checkDesubTree_branchP_of rfl d997_l0_ok
private theorem st_2851_ok : ∃ st mv, certSigmaS10Tbl.get 2851 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2851) (mv := MD d997) rfl (checkSigmaMove_desub_of rfl d997_ok)

private def st_2852 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d1003_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DN (SW 3647 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1003_tl_ok : checkDesubChildren certSigmaS10Tbl st_2852 A0 0 T 0 d1003_tl = true := rfl
private def d1003 : DesubTree := BS 0 d1003_tl
private theorem d1003_ok : checkDesubTree certSigmaS10Tbl st_2852 A0 d1003 = true := checkDesubTree_branchS_of rfl d1003_tl_ok
private theorem st_2852_ok : ∃ st mv, certSigmaS10Tbl.get 2852 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2852) (mv := MD d1003) rfl (checkSigmaMove_desub_of rfl d1003_ok)

private def st_2853 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d1004_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1004_tl_ok : checkDesubChildren certSigmaS10Tbl st_2853 A0 0 F 1 d1004_tl = true := rfl
private def d1005_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1005_tl_ok : checkDesubChildren certSigmaS10Tbl st_2853 (A0.setP 0 0) 2 T 6 d1005_tl = true := rfl
private def d1006_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1006_tl_ok : checkDesubChildren certSigmaS10Tbl st_2853 ((A0.setP 0 0).setS 2 5) 1 F 1 d1006_tl = true := rfl
private def d1007_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3627 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3629 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1007_tl_ok : checkDesubChildren certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 4 d1007_tl = true := rfl
private def d1008 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3623 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3625 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1008_ok : checkDesubTree certSigmaS10Tbl st_2853 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 3) d1008 = true := rfl
private def d1007_l3 : List DesubTree := d1008 :: d1007_tl
private theorem d1007_l3_ok : checkDesubChildren certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 3 d1007_l3 = true := checkDesubChildren_cons_of d1008_ok d1007_tl_ok
private def d1009 : DesubTree := (DL 0)
private theorem d1009_ok : checkDesubTree certSigmaS10Tbl st_2853 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 2) d1009 = true := rfl
private def d1007_l2 : List DesubTree := d1009 :: d1007_l3
private theorem d1007_l2_ok : checkDesubChildren certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 2 d1007_l2 = true := checkDesubChildren_cons_of d1009_ok d1007_l3_ok
private def d1010 : DesubTree := (DL 0)
private theorem d1010_ok : checkDesubTree certSigmaS10Tbl st_2853 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 1) d1010 = true := rfl
private def d1007_l1 : List DesubTree := d1010 :: d1007_l2
private theorem d1007_l1_ok : checkDesubChildren certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 1 d1007_l1 = true := checkDesubChildren_cons_of d1010_ok d1007_l2_ok
private def d1011 : DesubTree := (DL 0)
private theorem d1011_ok : checkDesubTree certSigmaS10Tbl st_2853 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 0) d1011 = true := rfl
private def d1007_l0 : List DesubTree := d1011 :: d1007_l1
private theorem d1007_l0_ok : checkDesubChildren certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 0 d1007_l0 = true := checkDesubChildren_cons_of d1011_ok d1007_l1_ok
private def d1007 : DesubTree := BS 0 d1007_l0
private theorem d1007_ok : checkDesubTree certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 5).setP 1 0) d1007 = true := checkDesubTree_branchS_of rfl d1007_l0_ok
private def d1006_l0 : List DesubTree := d1007 :: d1006_tl
private theorem d1006_l0_ok : checkDesubChildren certSigmaS10Tbl st_2853 ((A0.setP 0 0).setS 2 5) 1 F 0 d1006_l0 = true := checkDesubChildren_cons_of d1007_ok d1006_tl_ok
private def d1006 : DesubTree := BP 1 d1006_l0
private theorem d1006_ok : checkDesubTree certSigmaS10Tbl st_2853 ((A0.setP 0 0).setS 2 5) d1006 = true := checkDesubTree_branchP_of rfl d1006_l0_ok
private def d1005_l5 : List DesubTree := d1006 :: d1005_tl
private theorem d1005_l5_ok : checkDesubChildren certSigmaS10Tbl st_2853 (A0.setP 0 0) 2 T 5 d1005_l5 = true := checkDesubChildren_cons_of d1006_ok d1005_tl_ok
private def d1012 : DesubTree := (DG 3 0)
private theorem d1012_ok : checkDesubTree certSigmaS10Tbl st_2853 ((A0.setP 0 0).setS 2 4) d1012 = true := rfl
private def d1005_l4 : List DesubTree := d1012 :: d1005_l5
private theorem d1005_l4_ok : checkDesubChildren certSigmaS10Tbl st_2853 (A0.setP 0 0) 2 T 4 d1005_l4 = true := checkDesubChildren_cons_of d1012_ok d1005_l5_ok
private def d1013_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1013_tl_ok : checkDesubChildren certSigmaS10Tbl st_2853 ((A0.setP 0 0).setS 2 3) 1 F 1 d1013_tl = true := rfl
private def d1014_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3626 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3628 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1014_tl_ok : checkDesubChildren certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 4 d1014_tl = true := rfl
private def d1015 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3622 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3624 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1015_ok : checkDesubTree certSigmaS10Tbl st_2853 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 3) d1015 = true := rfl
private def d1014_l3 : List DesubTree := d1015 :: d1014_tl
private theorem d1014_l3_ok : checkDesubChildren certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 3 d1014_l3 = true := checkDesubChildren_cons_of d1015_ok d1014_tl_ok
private def d1016 : DesubTree := (DL 0)
private theorem d1016_ok : checkDesubTree certSigmaS10Tbl st_2853 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 2) d1016 = true := rfl
private def d1014_l2 : List DesubTree := d1016 :: d1014_l3
private theorem d1014_l2_ok : checkDesubChildren certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 2 d1014_l2 = true := checkDesubChildren_cons_of d1016_ok d1014_l3_ok
private def d1017 : DesubTree := (DL 0)
private theorem d1017_ok : checkDesubTree certSigmaS10Tbl st_2853 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 1) d1017 = true := rfl
private def d1014_l1 : List DesubTree := d1017 :: d1014_l2
private theorem d1014_l1_ok : checkDesubChildren certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 1 d1014_l1 = true := checkDesubChildren_cons_of d1017_ok d1014_l2_ok
private def d1018 : DesubTree := (DL 0)
private theorem d1018_ok : checkDesubTree certSigmaS10Tbl st_2853 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 0) d1018 = true := rfl
private def d1014_l0 : List DesubTree := d1018 :: d1014_l1
private theorem d1014_l0_ok : checkDesubChildren certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 0 d1014_l0 = true := checkDesubChildren_cons_of d1018_ok d1014_l1_ok
private def d1014 : DesubTree := BS 0 d1014_l0
private theorem d1014_ok : checkDesubTree certSigmaS10Tbl st_2853 (((A0.setP 0 0).setS 2 3).setP 1 0) d1014 = true := checkDesubTree_branchS_of rfl d1014_l0_ok
private def d1013_l0 : List DesubTree := d1014 :: d1013_tl
private theorem d1013_l0_ok : checkDesubChildren certSigmaS10Tbl st_2853 ((A0.setP 0 0).setS 2 3) 1 F 0 d1013_l0 = true := checkDesubChildren_cons_of d1014_ok d1013_tl_ok
private def d1013 : DesubTree := BP 1 d1013_l0
private theorem d1013_ok : checkDesubTree certSigmaS10Tbl st_2853 ((A0.setP 0 0).setS 2 3) d1013 = true := checkDesubTree_branchP_of rfl d1013_l0_ok
private def d1005_l3 : List DesubTree := d1013 :: d1005_l4
private theorem d1005_l3_ok : checkDesubChildren certSigmaS10Tbl st_2853 (A0.setP 0 0) 2 T 3 d1005_l3 = true := checkDesubChildren_cons_of d1013_ok d1005_l4_ok
private def d1019 : DesubTree := (DG 3 0)
private theorem d1019_ok : checkDesubTree certSigmaS10Tbl st_2853 ((A0.setP 0 0).setS 2 2) d1019 = true := rfl
private def d1005_l2 : List DesubTree := d1019 :: d1005_l3
private theorem d1005_l2_ok : checkDesubChildren certSigmaS10Tbl st_2853 (A0.setP 0 0) 2 T 2 d1005_l2 = true := checkDesubChildren_cons_of d1019_ok d1005_l3_ok
private def d1020 : DesubTree := (DG 3 0)
private theorem d1020_ok : checkDesubTree certSigmaS10Tbl st_2853 ((A0.setP 0 0).setS 2 1) d1020 = true := rfl
private def d1005_l1 : List DesubTree := d1020 :: d1005_l2
private theorem d1005_l1_ok : checkDesubChildren certSigmaS10Tbl st_2853 (A0.setP 0 0) 2 T 1 d1005_l1 = true := checkDesubChildren_cons_of d1020_ok d1005_l2_ok
private def d1021 : DesubTree := (DG 3 0)
private theorem d1021_ok : checkDesubTree certSigmaS10Tbl st_2853 ((A0.setP 0 0).setS 2 0) d1021 = true := rfl
private def d1005_l0 : List DesubTree := d1021 :: d1005_l1
private theorem d1005_l0_ok : checkDesubChildren certSigmaS10Tbl st_2853 (A0.setP 0 0) 2 T 0 d1005_l0 = true := checkDesubChildren_cons_of d1021_ok d1005_l1_ok
private def d1005 : DesubTree := BS 2 d1005_l0
private theorem d1005_ok : checkDesubTree certSigmaS10Tbl st_2853 (A0.setP 0 0) d1005 = true := checkDesubTree_branchS_of rfl d1005_l0_ok
private def d1004_l0 : List DesubTree := d1005 :: d1004_tl
private theorem d1004_l0_ok : checkDesubChildren certSigmaS10Tbl st_2853 A0 0 F 0 d1004_l0 = true := checkDesubChildren_cons_of d1005_ok d1004_tl_ok
private def d1004 : DesubTree := BP 0 d1004_l0
private theorem d1004_ok : checkDesubTree certSigmaS10Tbl st_2853 A0 d1004 = true := checkDesubTree_branchP_of rfl d1004_l0_ok
private theorem st_2853_ok : ∃ st mv, certSigmaS10Tbl.get 2853 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2853) (mv := MD d1004) rfl (checkSigmaMove_desub_of rfl d1004_ok)

private def st_2854 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d1022_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1022_tl_ok : checkDesubChildren certSigmaS10Tbl st_2854 A0 0 F 1 d1022_tl = true := rfl
private def d1023_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1320 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1323 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1023_tl_ok : checkDesubChildren certSigmaS10Tbl st_2854 (A0.setP 0 0) 0 T 4 d1023_tl = true := rfl
private def d1024 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3630 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3631 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1024_ok : checkDesubTree certSigmaS10Tbl st_2854 ((A0.setP 0 0).setS 0 3) d1024 = true := rfl
private def d1023_l3 : List DesubTree := d1024 :: d1023_tl
private theorem d1023_l3_ok : checkDesubChildren certSigmaS10Tbl st_2854 (A0.setP 0 0) 0 T 3 d1023_l3 = true := checkDesubChildren_cons_of d1024_ok d1023_tl_ok
private def d1025 : DesubTree := (DL 0)
private theorem d1025_ok : checkDesubTree certSigmaS10Tbl st_2854 ((A0.setP 0 0).setS 0 2) d1025 = true := rfl
private def d1023_l2 : List DesubTree := d1025 :: d1023_l3
private theorem d1023_l2_ok : checkDesubChildren certSigmaS10Tbl st_2854 (A0.setP 0 0) 0 T 2 d1023_l2 = true := checkDesubChildren_cons_of d1025_ok d1023_l3_ok
private def d1026 : DesubTree := (DL 0)
private theorem d1026_ok : checkDesubTree certSigmaS10Tbl st_2854 ((A0.setP 0 0).setS 0 1) d1026 = true := rfl
private def d1023_l1 : List DesubTree := d1026 :: d1023_l2
private theorem d1023_l1_ok : checkDesubChildren certSigmaS10Tbl st_2854 (A0.setP 0 0) 0 T 1 d1023_l1 = true := checkDesubChildren_cons_of d1026_ok d1023_l2_ok
private def d1027 : DesubTree := (DL 0)
private theorem d1027_ok : checkDesubTree certSigmaS10Tbl st_2854 ((A0.setP 0 0).setS 0 0) d1027 = true := rfl
private def d1023_l0 : List DesubTree := d1027 :: d1023_l1
private theorem d1023_l0_ok : checkDesubChildren certSigmaS10Tbl st_2854 (A0.setP 0 0) 0 T 0 d1023_l0 = true := checkDesubChildren_cons_of d1027_ok d1023_l1_ok
private def d1023 : DesubTree := BS 0 d1023_l0
private theorem d1023_ok : checkDesubTree certSigmaS10Tbl st_2854 (A0.setP 0 0) d1023 = true := checkDesubTree_branchS_of rfl d1023_l0_ok
private def d1022_l0 : List DesubTree := d1023 :: d1022_tl
private theorem d1022_l0_ok : checkDesubChildren certSigmaS10Tbl st_2854 A0 0 F 0 d1022_l0 = true := checkDesubChildren_cons_of d1023_ok d1022_tl_ok
private def d1022 : DesubTree := BP 0 d1022_l0
private theorem d1022_ok : checkDesubTree certSigmaS10Tbl st_2854 A0 d1022 = true := checkDesubTree_branchP_of rfl d1022_l0_ok
private theorem st_2854_ok : ∃ st mv, certSigmaS10Tbl.get 2854 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2854) (mv := MD d1022) rfl (checkSigmaMove_desub_of rfl d1022_ok)

private def st_2855 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d1028_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1028_tl_ok : checkDesubChildren certSigmaS10Tbl st_2855 A0 0 F 1 d1028_tl = true := rfl
private def d1029_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3634 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3635 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1029_tl_ok : checkDesubChildren certSigmaS10Tbl st_2855 (A0.setP 0 0) 0 T 4 d1029_tl = true := rfl
private def d1030 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3632 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3633 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1030_ok : checkDesubTree certSigmaS10Tbl st_2855 ((A0.setP 0 0).setS 0 3) d1030 = true := rfl
private def d1029_l3 : List DesubTree := d1030 :: d1029_tl
private theorem d1029_l3_ok : checkDesubChildren certSigmaS10Tbl st_2855 (A0.setP 0 0) 0 T 3 d1029_l3 = true := checkDesubChildren_cons_of d1030_ok d1029_tl_ok
private def d1031 : DesubTree := (DL 0)
private theorem d1031_ok : checkDesubTree certSigmaS10Tbl st_2855 ((A0.setP 0 0).setS 0 2) d1031 = true := rfl
private def d1029_l2 : List DesubTree := d1031 :: d1029_l3
private theorem d1029_l2_ok : checkDesubChildren certSigmaS10Tbl st_2855 (A0.setP 0 0) 0 T 2 d1029_l2 = true := checkDesubChildren_cons_of d1031_ok d1029_l3_ok
private def d1032 : DesubTree := (DL 0)
private theorem d1032_ok : checkDesubTree certSigmaS10Tbl st_2855 ((A0.setP 0 0).setS 0 1) d1032 = true := rfl
private def d1029_l1 : List DesubTree := d1032 :: d1029_l2
private theorem d1029_l1_ok : checkDesubChildren certSigmaS10Tbl st_2855 (A0.setP 0 0) 0 T 1 d1029_l1 = true := checkDesubChildren_cons_of d1032_ok d1029_l2_ok
private def d1033 : DesubTree := (DL 0)
private theorem d1033_ok : checkDesubTree certSigmaS10Tbl st_2855 ((A0.setP 0 0).setS 0 0) d1033 = true := rfl
private def d1029_l0 : List DesubTree := d1033 :: d1029_l1
private theorem d1029_l0_ok : checkDesubChildren certSigmaS10Tbl st_2855 (A0.setP 0 0) 0 T 0 d1029_l0 = true := checkDesubChildren_cons_of d1033_ok d1029_l1_ok
private def d1029 : DesubTree := BS 0 d1029_l0
private theorem d1029_ok : checkDesubTree certSigmaS10Tbl st_2855 (A0.setP 0 0) d1029 = true := checkDesubTree_branchS_of rfl d1029_l0_ok
private def d1028_l0 : List DesubTree := d1029 :: d1028_tl
private theorem d1028_l0_ok : checkDesubChildren certSigmaS10Tbl st_2855 A0 0 F 0 d1028_l0 = true := checkDesubChildren_cons_of d1029_ok d1028_tl_ok
private def d1028 : DesubTree := BP 0 d1028_l0
private theorem d1028_ok : checkDesubTree certSigmaS10Tbl st_2855 A0 d1028 = true := checkDesubTree_branchP_of rfl d1028_l0_ok
private theorem st_2855_ok : ∃ st mv, certSigmaS10Tbl.get 2855 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2855) (mv := MD d1028) rfl (checkSigmaMove_desub_of rfl d1028_ok)

private def st_2856 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T]),(SF [1,1] [[F,F,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F]] [F] [])] 7)
private def d1034_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1034_tl_ok : checkDesubChildren certSigmaS10Tbl st_2856 A0 0 T 3 d1034_tl = true := rfl
private def d1035_tl : List DesubTree := [(DG 3 1),(DG 3 1)]
private theorem d1035_tl_ok : checkDesubChildren certSigmaS10Tbl st_2856 (A0.setS 0 2) 2 F 7 d1035_tl = true := rfl
private def d1036_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 680 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1036_tl_ok : checkDesubChildren certSigmaS10Tbl st_2856 ((A0.setS 0 2).setP 2 6) 1 T 0 d1036_tl = true := rfl
private def d1036 : DesubTree := BS 1 d1036_tl
private theorem d1036_ok : checkDesubTree certSigmaS10Tbl st_2856 ((A0.setS 0 2).setP 2 6) d1036 = true := checkDesubTree_branchS_of rfl d1036_tl_ok
private def d1035_l6 : List DesubTree := d1036 :: d1035_tl
private theorem d1035_l6_ok : checkDesubChildren certSigmaS10Tbl st_2856 (A0.setS 0 2) 2 F 6 d1035_l6 = true := checkDesubChildren_cons_of d1036_ok d1035_tl_ok
private def d1037 : DesubTree := (DG 3 1)
private theorem d1037_ok : checkDesubTree certSigmaS10Tbl st_2856 ((A0.setS 0 2).setP 2 5) d1037 = true := rfl
private def d1035_l5 : List DesubTree := d1037 :: d1035_l6
private theorem d1035_l5_ok : checkDesubChildren certSigmaS10Tbl st_2856 (A0.setS 0 2) 2 F 5 d1035_l5 = true := checkDesubChildren_cons_of d1037_ok d1035_l6_ok
private def d1038 : DesubTree := (DG 3 1)
private theorem d1038_ok : checkDesubTree certSigmaS10Tbl st_2856 ((A0.setS 0 2).setP 2 4) d1038 = true := rfl
private def d1035_l4 : List DesubTree := d1038 :: d1035_l5
private theorem d1035_l4_ok : checkDesubChildren certSigmaS10Tbl st_2856 (A0.setS 0 2) 2 F 4 d1035_l4 = true := checkDesubChildren_cons_of d1038_ok d1035_l5_ok
private def d1039 : DesubTree := (DG 3 1)
private theorem d1039_ok : checkDesubTree certSigmaS10Tbl st_2856 ((A0.setS 0 2).setP 2 3) d1039 = true := rfl
private def d1035_l3 : List DesubTree := d1039 :: d1035_l4
private theorem d1035_l3_ok : checkDesubChildren certSigmaS10Tbl st_2856 (A0.setS 0 2) 2 F 3 d1035_l3 = true := checkDesubChildren_cons_of d1039_ok d1035_l4_ok
private def d1040 : DesubTree := (DG 3 1)
private theorem d1040_ok : checkDesubTree certSigmaS10Tbl st_2856 ((A0.setS 0 2).setP 2 2) d1040 = true := rfl
private def d1035_l2 : List DesubTree := d1040 :: d1035_l3
private theorem d1035_l2_ok : checkDesubChildren certSigmaS10Tbl st_2856 (A0.setS 0 2) 2 F 2 d1035_l2 = true := checkDesubChildren_cons_of d1040_ok d1035_l3_ok
private def d1041 : DesubTree := (DG 3 1)
private theorem d1041_ok : checkDesubTree certSigmaS10Tbl st_2856 ((A0.setS 0 2).setP 2 1) d1041 = true := rfl
private def d1035_l1 : List DesubTree := d1041 :: d1035_l2
private theorem d1035_l1_ok : checkDesubChildren certSigmaS10Tbl st_2856 (A0.setS 0 2) 2 F 1 d1035_l1 = true := checkDesubChildren_cons_of d1041_ok d1035_l2_ok
private def d1042 : DesubTree := (DG 3 1)
private theorem d1042_ok : checkDesubTree certSigmaS10Tbl st_2856 ((A0.setS 0 2).setP 2 0) d1042 = true := rfl
private def d1035_l0 : List DesubTree := d1042 :: d1035_l1
private theorem d1035_l0_ok : checkDesubChildren certSigmaS10Tbl st_2856 (A0.setS 0 2) 2 F 0 d1035_l0 = true := checkDesubChildren_cons_of d1042_ok d1035_l1_ok
private def d1035 : DesubTree := BP 2 d1035_l0
private theorem d1035_ok : checkDesubTree certSigmaS10Tbl st_2856 (A0.setS 0 2) d1035 = true := checkDesubTree_branchP_of rfl d1035_l0_ok
private def d1034_l2 : List DesubTree := d1035 :: d1034_tl
private theorem d1034_l2_ok : checkDesubChildren certSigmaS10Tbl st_2856 A0 0 T 2 d1034_l2 = true := checkDesubChildren_cons_of d1035_ok d1034_tl_ok
private def d1043 : DesubTree := (DL 0)
private theorem d1043_ok : checkDesubTree certSigmaS10Tbl st_2856 (A0.setS 0 1) d1043 = true := rfl
private def d1034_l1 : List DesubTree := d1043 :: d1034_l2
private theorem d1034_l1_ok : checkDesubChildren certSigmaS10Tbl st_2856 A0 0 T 1 d1034_l1 = true := checkDesubChildren_cons_of d1043_ok d1034_l2_ok
private def d1044 : DesubTree := (DL 0)
private theorem d1044_ok : checkDesubTree certSigmaS10Tbl st_2856 (A0.setS 0 0) d1044 = true := rfl
private def d1034_l0 : List DesubTree := d1044 :: d1034_l1
private theorem d1034_l0_ok : checkDesubChildren certSigmaS10Tbl st_2856 A0 0 T 0 d1034_l0 = true := checkDesubChildren_cons_of d1044_ok d1034_l1_ok
private def d1034 : DesubTree := BS 0 d1034_l0
private theorem d1034_ok : checkDesubTree certSigmaS10Tbl st_2856 A0 d1034 = true := checkDesubTree_branchS_of rfl d1034_l0_ok
private theorem st_2856_ok : ∃ st mv, certSigmaS10Tbl.get 2856 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2856) (mv := MD d1034) rfl (checkSigmaMove_desub_of rfl d1034_ok)

private def st_2857 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d1045_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1045_tl_ok : checkDesubChildren certSigmaS10Tbl st_2857 A0 0 T 3 d1045_tl = true := rfl
private def d1046_tl : List DesubTree := [(DG 3 1),(DG 3 1)]
private theorem d1046_tl_ok : checkDesubChildren certSigmaS10Tbl st_2857 (A0.setS 0 2) 2 F 7 d1046_tl = true := rfl
private def d1047_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3636 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1047_tl_ok : checkDesubChildren certSigmaS10Tbl st_2857 ((A0.setS 0 2).setP 2 6) 1 T 0 d1047_tl = true := rfl
private def d1047 : DesubTree := BS 1 d1047_tl
private theorem d1047_ok : checkDesubTree certSigmaS10Tbl st_2857 ((A0.setS 0 2).setP 2 6) d1047 = true := checkDesubTree_branchS_of rfl d1047_tl_ok
private def d1046_l6 : List DesubTree := d1047 :: d1046_tl
private theorem d1046_l6_ok : checkDesubChildren certSigmaS10Tbl st_2857 (A0.setS 0 2) 2 F 6 d1046_l6 = true := checkDesubChildren_cons_of d1047_ok d1046_tl_ok
private def d1048 : DesubTree := (DG 3 1)
private theorem d1048_ok : checkDesubTree certSigmaS10Tbl st_2857 ((A0.setS 0 2).setP 2 5) d1048 = true := rfl
private def d1046_l5 : List DesubTree := d1048 :: d1046_l6
private theorem d1046_l5_ok : checkDesubChildren certSigmaS10Tbl st_2857 (A0.setS 0 2) 2 F 5 d1046_l5 = true := checkDesubChildren_cons_of d1048_ok d1046_l6_ok
private def d1049 : DesubTree := (DG 3 1)
private theorem d1049_ok : checkDesubTree certSigmaS10Tbl st_2857 ((A0.setS 0 2).setP 2 4) d1049 = true := rfl
private def d1046_l4 : List DesubTree := d1049 :: d1046_l5
private theorem d1046_l4_ok : checkDesubChildren certSigmaS10Tbl st_2857 (A0.setS 0 2) 2 F 4 d1046_l4 = true := checkDesubChildren_cons_of d1049_ok d1046_l5_ok
private def d1050 : DesubTree := (DG 3 1)
private theorem d1050_ok : checkDesubTree certSigmaS10Tbl st_2857 ((A0.setS 0 2).setP 2 3) d1050 = true := rfl
private def d1046_l3 : List DesubTree := d1050 :: d1046_l4
private theorem d1046_l3_ok : checkDesubChildren certSigmaS10Tbl st_2857 (A0.setS 0 2) 2 F 3 d1046_l3 = true := checkDesubChildren_cons_of d1050_ok d1046_l4_ok
private def d1051 : DesubTree := (DG 3 1)
private theorem d1051_ok : checkDesubTree certSigmaS10Tbl st_2857 ((A0.setS 0 2).setP 2 2) d1051 = true := rfl
private def d1046_l2 : List DesubTree := d1051 :: d1046_l3
private theorem d1046_l2_ok : checkDesubChildren certSigmaS10Tbl st_2857 (A0.setS 0 2) 2 F 2 d1046_l2 = true := checkDesubChildren_cons_of d1051_ok d1046_l3_ok
private def d1052 : DesubTree := (DG 3 1)
private theorem d1052_ok : checkDesubTree certSigmaS10Tbl st_2857 ((A0.setS 0 2).setP 2 1) d1052 = true := rfl
private def d1046_l1 : List DesubTree := d1052 :: d1046_l2
private theorem d1046_l1_ok : checkDesubChildren certSigmaS10Tbl st_2857 (A0.setS 0 2) 2 F 1 d1046_l1 = true := checkDesubChildren_cons_of d1052_ok d1046_l2_ok
private def d1053 : DesubTree := (DG 3 1)
private theorem d1053_ok : checkDesubTree certSigmaS10Tbl st_2857 ((A0.setS 0 2).setP 2 0) d1053 = true := rfl
private def d1046_l0 : List DesubTree := d1053 :: d1046_l1
private theorem d1046_l0_ok : checkDesubChildren certSigmaS10Tbl st_2857 (A0.setS 0 2) 2 F 0 d1046_l0 = true := checkDesubChildren_cons_of d1053_ok d1046_l1_ok
private def d1046 : DesubTree := BP 2 d1046_l0
private theorem d1046_ok : checkDesubTree certSigmaS10Tbl st_2857 (A0.setS 0 2) d1046 = true := checkDesubTree_branchP_of rfl d1046_l0_ok
private def d1045_l2 : List DesubTree := d1046 :: d1045_tl
private theorem d1045_l2_ok : checkDesubChildren certSigmaS10Tbl st_2857 A0 0 T 2 d1045_l2 = true := checkDesubChildren_cons_of d1046_ok d1045_tl_ok
private def d1054 : DesubTree := (DL 0)
private theorem d1054_ok : checkDesubTree certSigmaS10Tbl st_2857 (A0.setS 0 1) d1054 = true := rfl
private def d1045_l1 : List DesubTree := d1054 :: d1045_l2
private theorem d1045_l1_ok : checkDesubChildren certSigmaS10Tbl st_2857 A0 0 T 1 d1045_l1 = true := checkDesubChildren_cons_of d1054_ok d1045_l2_ok
private def d1055 : DesubTree := (DL 0)
private theorem d1055_ok : checkDesubTree certSigmaS10Tbl st_2857 (A0.setS 0 0) d1055 = true := rfl
private def d1045_l0 : List DesubTree := d1055 :: d1045_l1
private theorem d1045_l0_ok : checkDesubChildren certSigmaS10Tbl st_2857 A0 0 T 0 d1045_l0 = true := checkDesubChildren_cons_of d1055_ok d1045_l1_ok
private def d1045 : DesubTree := BS 0 d1045_l0
private theorem d1045_ok : checkDesubTree certSigmaS10Tbl st_2857 A0 d1045 = true := checkDesubTree_branchS_of rfl d1045_l0_ok
private theorem st_2857_ok : ∃ st mv, certSigmaS10Tbl.get 2857 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2857) (mv := MD d1045) rfl (checkSigmaMove_desub_of rfl d1045_ok)

private def st_2858 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F]] [F] [])] 7)
private def d1056_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1056_tl_ok : checkDesubChildren certSigmaS10Tbl st_2858 A0 0 F 1 d1056_tl = true := rfl
private def d1057_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1057_tl_ok : checkDesubChildren certSigmaS10Tbl st_2858 (A0.setP 0 0) 2 T 6 d1057_tl = true := rfl
private def d1058_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1058_tl_ok : checkDesubChildren certSigmaS10Tbl st_2858 ((A0.setP 0 0).setS 2 5) 1 F 1 d1058_tl = true := rfl
private def d1059_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 691 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1059_tl_ok : checkDesubChildren certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 4 d1059_tl = true := rfl
private def d1060 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1060_ok : checkDesubTree certSigmaS10Tbl st_2858 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 3) d1060 = true := rfl
private def d1059_l3 : List DesubTree := d1060 :: d1059_tl
private theorem d1059_l3_ok : checkDesubChildren certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 3 d1059_l3 = true := checkDesubChildren_cons_of d1060_ok d1059_tl_ok
private def d1061 : DesubTree := (DL 0)
private theorem d1061_ok : checkDesubTree certSigmaS10Tbl st_2858 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 2) d1061 = true := rfl
private def d1059_l2 : List DesubTree := d1061 :: d1059_l3
private theorem d1059_l2_ok : checkDesubChildren certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 2 d1059_l2 = true := checkDesubChildren_cons_of d1061_ok d1059_l3_ok
private def d1062 : DesubTree := (DL 0)
private theorem d1062_ok : checkDesubTree certSigmaS10Tbl st_2858 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 1) d1062 = true := rfl
private def d1059_l1 : List DesubTree := d1062 :: d1059_l2
private theorem d1059_l1_ok : checkDesubChildren certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 1 d1059_l1 = true := checkDesubChildren_cons_of d1062_ok d1059_l2_ok
private def d1063 : DesubTree := (DL 0)
private theorem d1063_ok : checkDesubTree certSigmaS10Tbl st_2858 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 0) d1063 = true := rfl
private def d1059_l0 : List DesubTree := d1063 :: d1059_l1
private theorem d1059_l0_ok : checkDesubChildren certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 0 d1059_l0 = true := checkDesubChildren_cons_of d1063_ok d1059_l1_ok
private def d1059 : DesubTree := BS 0 d1059_l0
private theorem d1059_ok : checkDesubTree certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 5).setP 1 0) d1059 = true := checkDesubTree_branchS_of rfl d1059_l0_ok
private def d1058_l0 : List DesubTree := d1059 :: d1058_tl
private theorem d1058_l0_ok : checkDesubChildren certSigmaS10Tbl st_2858 ((A0.setP 0 0).setS 2 5) 1 F 0 d1058_l0 = true := checkDesubChildren_cons_of d1059_ok d1058_tl_ok
private def d1058 : DesubTree := BP 1 d1058_l0
private theorem d1058_ok : checkDesubTree certSigmaS10Tbl st_2858 ((A0.setP 0 0).setS 2 5) d1058 = true := checkDesubTree_branchP_of rfl d1058_l0_ok
private def d1057_l5 : List DesubTree := d1058 :: d1057_tl
private theorem d1057_l5_ok : checkDesubChildren certSigmaS10Tbl st_2858 (A0.setP 0 0) 2 T 5 d1057_l5 = true := checkDesubChildren_cons_of d1058_ok d1057_tl_ok
private def d1064 : DesubTree := (DG 3 0)
private theorem d1064_ok : checkDesubTree certSigmaS10Tbl st_2858 ((A0.setP 0 0).setS 2 4) d1064 = true := rfl
private def d1057_l4 : List DesubTree := d1064 :: d1057_l5
private theorem d1057_l4_ok : checkDesubChildren certSigmaS10Tbl st_2858 (A0.setP 0 0) 2 T 4 d1057_l4 = true := checkDesubChildren_cons_of d1064_ok d1057_l5_ok
private def d1065_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1065_tl_ok : checkDesubChildren certSigmaS10Tbl st_2858 ((A0.setP 0 0).setS 2 3) 1 F 1 d1065_tl = true := rfl
private def d1066_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 690 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 692 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1066_tl_ok : checkDesubChildren certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 4 d1066_tl = true := rfl
private def d1067 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 688 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1067_ok : checkDesubTree certSigmaS10Tbl st_2858 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 3) d1067 = true := rfl
private def d1066_l3 : List DesubTree := d1067 :: d1066_tl
private theorem d1066_l3_ok : checkDesubChildren certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 3 d1066_l3 = true := checkDesubChildren_cons_of d1067_ok d1066_tl_ok
private def d1068 : DesubTree := (DL 0)
private theorem d1068_ok : checkDesubTree certSigmaS10Tbl st_2858 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 2) d1068 = true := rfl
private def d1066_l2 : List DesubTree := d1068 :: d1066_l3
private theorem d1066_l2_ok : checkDesubChildren certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 2 d1066_l2 = true := checkDesubChildren_cons_of d1068_ok d1066_l3_ok
private def d1069 : DesubTree := (DL 0)
private theorem d1069_ok : checkDesubTree certSigmaS10Tbl st_2858 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 1) d1069 = true := rfl
private def d1066_l1 : List DesubTree := d1069 :: d1066_l2
private theorem d1066_l1_ok : checkDesubChildren certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 1 d1066_l1 = true := checkDesubChildren_cons_of d1069_ok d1066_l2_ok
private def d1070 : DesubTree := (DL 0)
private theorem d1070_ok : checkDesubTree certSigmaS10Tbl st_2858 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 0) d1070 = true := rfl
private def d1066_l0 : List DesubTree := d1070 :: d1066_l1
private theorem d1066_l0_ok : checkDesubChildren certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 0 d1066_l0 = true := checkDesubChildren_cons_of d1070_ok d1066_l1_ok
private def d1066 : DesubTree := BS 0 d1066_l0
private theorem d1066_ok : checkDesubTree certSigmaS10Tbl st_2858 (((A0.setP 0 0).setS 2 3).setP 1 0) d1066 = true := checkDesubTree_branchS_of rfl d1066_l0_ok
private def d1065_l0 : List DesubTree := d1066 :: d1065_tl
private theorem d1065_l0_ok : checkDesubChildren certSigmaS10Tbl st_2858 ((A0.setP 0 0).setS 2 3) 1 F 0 d1065_l0 = true := checkDesubChildren_cons_of d1066_ok d1065_tl_ok
private def d1065 : DesubTree := BP 1 d1065_l0
private theorem d1065_ok : checkDesubTree certSigmaS10Tbl st_2858 ((A0.setP 0 0).setS 2 3) d1065 = true := checkDesubTree_branchP_of rfl d1065_l0_ok
private def d1057_l3 : List DesubTree := d1065 :: d1057_l4
private theorem d1057_l3_ok : checkDesubChildren certSigmaS10Tbl st_2858 (A0.setP 0 0) 2 T 3 d1057_l3 = true := checkDesubChildren_cons_of d1065_ok d1057_l4_ok
private def d1071 : DesubTree := (DG 3 0)
private theorem d1071_ok : checkDesubTree certSigmaS10Tbl st_2858 ((A0.setP 0 0).setS 2 2) d1071 = true := rfl
private def d1057_l2 : List DesubTree := d1071 :: d1057_l3
private theorem d1057_l2_ok : checkDesubChildren certSigmaS10Tbl st_2858 (A0.setP 0 0) 2 T 2 d1057_l2 = true := checkDesubChildren_cons_of d1071_ok d1057_l3_ok
private def d1072 : DesubTree := (DG 3 0)
private theorem d1072_ok : checkDesubTree certSigmaS10Tbl st_2858 ((A0.setP 0 0).setS 2 1) d1072 = true := rfl
private def d1057_l1 : List DesubTree := d1072 :: d1057_l2
private theorem d1057_l1_ok : checkDesubChildren certSigmaS10Tbl st_2858 (A0.setP 0 0) 2 T 1 d1057_l1 = true := checkDesubChildren_cons_of d1072_ok d1057_l2_ok
private def d1073 : DesubTree := (DG 3 0)
private theorem d1073_ok : checkDesubTree certSigmaS10Tbl st_2858 ((A0.setP 0 0).setS 2 0) d1073 = true := rfl
private def d1057_l0 : List DesubTree := d1073 :: d1057_l1
private theorem d1057_l0_ok : checkDesubChildren certSigmaS10Tbl st_2858 (A0.setP 0 0) 2 T 0 d1057_l0 = true := checkDesubChildren_cons_of d1073_ok d1057_l1_ok
private def d1057 : DesubTree := BS 2 d1057_l0
private theorem d1057_ok : checkDesubTree certSigmaS10Tbl st_2858 (A0.setP 0 0) d1057 = true := checkDesubTree_branchS_of rfl d1057_l0_ok
private def d1056_l0 : List DesubTree := d1057 :: d1056_tl
private theorem d1056_l0_ok : checkDesubChildren certSigmaS10Tbl st_2858 A0 0 F 0 d1056_l0 = true := checkDesubChildren_cons_of d1057_ok d1056_tl_ok
private def d1056 : DesubTree := BP 0 d1056_l0
private theorem d1056_ok : checkDesubTree certSigmaS10Tbl st_2858 A0 d1056 = true := checkDesubTree_branchP_of rfl d1056_l0_ok
private theorem st_2858_ok : ∃ st mv, certSigmaS10Tbl.get 2858 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2858) (mv := MD d1056) rfl (checkSigmaMove_desub_of rfl d1056_ok)

private def st_2859 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d1074_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1074_tl_ok : checkDesubChildren certSigmaS10Tbl st_2859 A0 0 F 1 d1074_tl = true := rfl
private def d1075_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3639 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3640 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1075_tl_ok : checkDesubChildren certSigmaS10Tbl st_2859 (A0.setP 0 0) 0 T 4 d1075_tl = true := rfl
private def d1076 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3637 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3638 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1076_ok : checkDesubTree certSigmaS10Tbl st_2859 ((A0.setP 0 0).setS 0 3) d1076 = true := rfl
private def d1075_l3 : List DesubTree := d1076 :: d1075_tl
private theorem d1075_l3_ok : checkDesubChildren certSigmaS10Tbl st_2859 (A0.setP 0 0) 0 T 3 d1075_l3 = true := checkDesubChildren_cons_of d1076_ok d1075_tl_ok
private def d1077 : DesubTree := (DL 0)
private theorem d1077_ok : checkDesubTree certSigmaS10Tbl st_2859 ((A0.setP 0 0).setS 0 2) d1077 = true := rfl
private def d1075_l2 : List DesubTree := d1077 :: d1075_l3
private theorem d1075_l2_ok : checkDesubChildren certSigmaS10Tbl st_2859 (A0.setP 0 0) 0 T 2 d1075_l2 = true := checkDesubChildren_cons_of d1077_ok d1075_l3_ok
private def d1078 : DesubTree := (DL 0)
private theorem d1078_ok : checkDesubTree certSigmaS10Tbl st_2859 ((A0.setP 0 0).setS 0 1) d1078 = true := rfl
private def d1075_l1 : List DesubTree := d1078 :: d1075_l2
private theorem d1075_l1_ok : checkDesubChildren certSigmaS10Tbl st_2859 (A0.setP 0 0) 0 T 1 d1075_l1 = true := checkDesubChildren_cons_of d1078_ok d1075_l2_ok
private def d1079 : DesubTree := (DL 0)
private theorem d1079_ok : checkDesubTree certSigmaS10Tbl st_2859 ((A0.setP 0 0).setS 0 0) d1079 = true := rfl
private def d1075_l0 : List DesubTree := d1079 :: d1075_l1
private theorem d1075_l0_ok : checkDesubChildren certSigmaS10Tbl st_2859 (A0.setP 0 0) 0 T 0 d1075_l0 = true := checkDesubChildren_cons_of d1079_ok d1075_l1_ok
private def d1075 : DesubTree := BS 0 d1075_l0
private theorem d1075_ok : checkDesubTree certSigmaS10Tbl st_2859 (A0.setP 0 0) d1075 = true := checkDesubTree_branchS_of rfl d1075_l0_ok
private def d1074_l0 : List DesubTree := d1075 :: d1074_tl
private theorem d1074_l0_ok : checkDesubChildren certSigmaS10Tbl st_2859 A0 0 F 0 d1074_l0 = true := checkDesubChildren_cons_of d1075_ok d1074_tl_ok
private def d1074 : DesubTree := BP 0 d1074_l0
private theorem d1074_ok : checkDesubTree certSigmaS10Tbl st_2859 A0 d1074 = true := checkDesubTree_branchP_of rfl d1074_l0_ok
private theorem st_2859_ok : ∃ st mv, certSigmaS10Tbl.get 2859 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2859) (mv := MD d1074) rfl (checkSigmaMove_desub_of rfl d1074_ok)

private def st_2860 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d1080_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1080_tl_ok : checkDesubChildren certSigmaS10Tbl st_2860 A0 0 F 1 d1080_tl = true := rfl
private def d1081_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1081_tl_ok : checkDesubChildren certSigmaS10Tbl st_2860 (A0.setP 0 0) 2 T 6 d1081_tl = true := rfl
private def d1082_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1082_tl_ok : checkDesubChildren certSigmaS10Tbl st_2860 ((A0.setP 0 0).setS 2 5) 1 F 1 d1082_tl = true := rfl
private def d1083_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3644 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3646 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1083_tl_ok : checkDesubChildren certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 4 d1083_tl = true := rfl
private def d1084 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3642 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3643 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1084_ok : checkDesubTree certSigmaS10Tbl st_2860 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 3) d1084 = true := rfl
private def d1083_l3 : List DesubTree := d1084 :: d1083_tl
private theorem d1083_l3_ok : checkDesubChildren certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 3 d1083_l3 = true := checkDesubChildren_cons_of d1084_ok d1083_tl_ok
private def d1085 : DesubTree := (DL 0)
private theorem d1085_ok : checkDesubTree certSigmaS10Tbl st_2860 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 2) d1085 = true := rfl
private def d1083_l2 : List DesubTree := d1085 :: d1083_l3
private theorem d1083_l2_ok : checkDesubChildren certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 2 d1083_l2 = true := checkDesubChildren_cons_of d1085_ok d1083_l3_ok
private def d1086 : DesubTree := (DL 0)
private theorem d1086_ok : checkDesubTree certSigmaS10Tbl st_2860 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 1) d1086 = true := rfl
private def d1083_l1 : List DesubTree := d1086 :: d1083_l2
private theorem d1083_l1_ok : checkDesubChildren certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 1 d1083_l1 = true := checkDesubChildren_cons_of d1086_ok d1083_l2_ok
private def d1087 : DesubTree := (DL 0)
private theorem d1087_ok : checkDesubTree certSigmaS10Tbl st_2860 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 0) d1087 = true := rfl
private def d1083_l0 : List DesubTree := d1087 :: d1083_l1
private theorem d1083_l0_ok : checkDesubChildren certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 0 d1083_l0 = true := checkDesubChildren_cons_of d1087_ok d1083_l1_ok
private def d1083 : DesubTree := BS 0 d1083_l0
private theorem d1083_ok : checkDesubTree certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 5).setP 1 0) d1083 = true := checkDesubTree_branchS_of rfl d1083_l0_ok
private def d1082_l0 : List DesubTree := d1083 :: d1082_tl
private theorem d1082_l0_ok : checkDesubChildren certSigmaS10Tbl st_2860 ((A0.setP 0 0).setS 2 5) 1 F 0 d1082_l0 = true := checkDesubChildren_cons_of d1083_ok d1082_tl_ok
private def d1082 : DesubTree := BP 1 d1082_l0
private theorem d1082_ok : checkDesubTree certSigmaS10Tbl st_2860 ((A0.setP 0 0).setS 2 5) d1082 = true := checkDesubTree_branchP_of rfl d1082_l0_ok
private def d1081_l5 : List DesubTree := d1082 :: d1081_tl
private theorem d1081_l5_ok : checkDesubChildren certSigmaS10Tbl st_2860 (A0.setP 0 0) 2 T 5 d1081_l5 = true := checkDesubChildren_cons_of d1082_ok d1081_tl_ok
private def d1088 : DesubTree := (DG 3 0)
private theorem d1088_ok : checkDesubTree certSigmaS10Tbl st_2860 ((A0.setP 0 0).setS 2 4) d1088 = true := rfl
private def d1081_l4 : List DesubTree := d1088 :: d1081_l5
private theorem d1081_l4_ok : checkDesubChildren certSigmaS10Tbl st_2860 (A0.setP 0 0) 2 T 4 d1081_l4 = true := checkDesubChildren_cons_of d1088_ok d1081_l5_ok
private def d1089_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d1089_tl_ok : checkDesubChildren certSigmaS10Tbl st_2860 ((A0.setP 0 0).setS 2 3) 1 F 1 d1089_tl = true := rfl
private def d1090_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 913 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3645 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1090_tl_ok : checkDesubChildren certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 4 d1090_tl = true := rfl
private def d1091 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3641 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 926 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d1091_ok : checkDesubTree certSigmaS10Tbl st_2860 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 3) d1091 = true := rfl
private def d1090_l3 : List DesubTree := d1091 :: d1090_tl
private theorem d1090_l3_ok : checkDesubChildren certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 3 d1090_l3 = true := checkDesubChildren_cons_of d1091_ok d1090_tl_ok
private def d1092 : DesubTree := (DL 0)
private theorem d1092_ok : checkDesubTree certSigmaS10Tbl st_2860 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 2) d1092 = true := rfl
private def d1090_l2 : List DesubTree := d1092 :: d1090_l3
private theorem d1090_l2_ok : checkDesubChildren certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 2 d1090_l2 = true := checkDesubChildren_cons_of d1092_ok d1090_l3_ok
private def d1093 : DesubTree := (DL 0)
private theorem d1093_ok : checkDesubTree certSigmaS10Tbl st_2860 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 1) d1093 = true := rfl
private def d1090_l1 : List DesubTree := d1093 :: d1090_l2
private theorem d1090_l1_ok : checkDesubChildren certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 1 d1090_l1 = true := checkDesubChildren_cons_of d1093_ok d1090_l2_ok
private def d1094 : DesubTree := (DL 0)
private theorem d1094_ok : checkDesubTree certSigmaS10Tbl st_2860 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 0) d1094 = true := rfl
private def d1090_l0 : List DesubTree := d1094 :: d1090_l1
private theorem d1090_l0_ok : checkDesubChildren certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 0 d1090_l0 = true := checkDesubChildren_cons_of d1094_ok d1090_l1_ok
private def d1090 : DesubTree := BS 0 d1090_l0
private theorem d1090_ok : checkDesubTree certSigmaS10Tbl st_2860 (((A0.setP 0 0).setS 2 3).setP 1 0) d1090 = true := checkDesubTree_branchS_of rfl d1090_l0_ok
private def d1089_l0 : List DesubTree := d1090 :: d1089_tl
private theorem d1089_l0_ok : checkDesubChildren certSigmaS10Tbl st_2860 ((A0.setP 0 0).setS 2 3) 1 F 0 d1089_l0 = true := checkDesubChildren_cons_of d1090_ok d1089_tl_ok
private def d1089 : DesubTree := BP 1 d1089_l0
private theorem d1089_ok : checkDesubTree certSigmaS10Tbl st_2860 ((A0.setP 0 0).setS 2 3) d1089 = true := checkDesubTree_branchP_of rfl d1089_l0_ok
private def d1081_l3 : List DesubTree := d1089 :: d1081_l4
private theorem d1081_l3_ok : checkDesubChildren certSigmaS10Tbl st_2860 (A0.setP 0 0) 2 T 3 d1081_l3 = true := checkDesubChildren_cons_of d1089_ok d1081_l4_ok
private def d1095 : DesubTree := (DG 3 0)
private theorem d1095_ok : checkDesubTree certSigmaS10Tbl st_2860 ((A0.setP 0 0).setS 2 2) d1095 = true := rfl
private def d1081_l2 : List DesubTree := d1095 :: d1081_l3
private theorem d1081_l2_ok : checkDesubChildren certSigmaS10Tbl st_2860 (A0.setP 0 0) 2 T 2 d1081_l2 = true := checkDesubChildren_cons_of d1095_ok d1081_l3_ok
private def d1096 : DesubTree := (DG 3 0)
private theorem d1096_ok : checkDesubTree certSigmaS10Tbl st_2860 ((A0.setP 0 0).setS 2 1) d1096 = true := rfl
private def d1081_l1 : List DesubTree := d1096 :: d1081_l2
private theorem d1081_l1_ok : checkDesubChildren certSigmaS10Tbl st_2860 (A0.setP 0 0) 2 T 1 d1081_l1 = true := checkDesubChildren_cons_of d1096_ok d1081_l2_ok
private def d1097 : DesubTree := (DG 3 0)
private theorem d1097_ok : checkDesubTree certSigmaS10Tbl st_2860 ((A0.setP 0 0).setS 2 0) d1097 = true := rfl
private def d1081_l0 : List DesubTree := d1097 :: d1081_l1
private theorem d1081_l0_ok : checkDesubChildren certSigmaS10Tbl st_2860 (A0.setP 0 0) 2 T 0 d1081_l0 = true := checkDesubChildren_cons_of d1097_ok d1081_l1_ok
private def d1081 : DesubTree := BS 2 d1081_l0
private theorem d1081_ok : checkDesubTree certSigmaS10Tbl st_2860 (A0.setP 0 0) d1081 = true := checkDesubTree_branchS_of rfl d1081_l0_ok
private def d1080_l0 : List DesubTree := d1081 :: d1080_tl
private theorem d1080_l0_ok : checkDesubChildren certSigmaS10Tbl st_2860 A0 0 F 0 d1080_l0 = true := checkDesubChildren_cons_of d1081_ok d1080_tl_ok
private def d1080 : DesubTree := BP 0 d1080_l0
private theorem d1080_ok : checkDesubTree certSigmaS10Tbl st_2860 A0 d1080 = true := checkDesubTree_branchP_of rfl d1080_l0_ok
private theorem st_2860_ok : ∃ st mv, certSigmaS10Tbl.get 2860 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2860) (mv := MD d1080) rfl (checkSigmaMove_desub_of rfl d1080_ok)

private def st_2861 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d1098_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1098_tl_ok : checkDesubChildren certSigmaS10Tbl st_2861 A0 0 T 6 d1098_tl = true := rfl
private def d1099_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d1099_tl_ok : checkDesubChildren certSigmaS10Tbl st_2861 (A0.setS 0 5) 2 F 1 d1099_tl = true := rfl
private def d1100_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 9 0),(DG 3 0),(BP 1 [(DN (SW 3648 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1100_tl_ok : checkDesubChildren certSigmaS10Tbl st_2861 ((A0.setS 0 5).setP 2 0) 1 T 0 d1100_tl = true := rfl
private def d1100 : DesubTree := BS 1 d1100_tl
private theorem d1100_ok : checkDesubTree certSigmaS10Tbl st_2861 ((A0.setS 0 5).setP 2 0) d1100 = true := checkDesubTree_branchS_of rfl d1100_tl_ok
private def d1099_l0 : List DesubTree := d1100 :: d1099_tl
private theorem d1099_l0_ok : checkDesubChildren certSigmaS10Tbl st_2861 (A0.setS 0 5) 2 F 0 d1099_l0 = true := checkDesubChildren_cons_of d1100_ok d1099_tl_ok
private def d1099 : DesubTree := BP 2 d1099_l0
private theorem d1099_ok : checkDesubTree certSigmaS10Tbl st_2861 (A0.setS 0 5) d1099 = true := checkDesubTree_branchP_of rfl d1099_l0_ok
private def d1098_l5 : List DesubTree := d1099 :: d1098_tl
private theorem d1098_l5_ok : checkDesubChildren certSigmaS10Tbl st_2861 A0 0 T 5 d1098_l5 = true := checkDesubChildren_cons_of d1099_ok d1098_tl_ok
private def d1101 : DesubTree := (DL 0)
private theorem d1101_ok : checkDesubTree certSigmaS10Tbl st_2861 (A0.setS 0 4) d1101 = true := rfl
private def d1098_l4 : List DesubTree := d1101 :: d1098_l5
private theorem d1098_l4_ok : checkDesubChildren certSigmaS10Tbl st_2861 A0 0 T 4 d1098_l4 = true := checkDesubChildren_cons_of d1101_ok d1098_l5_ok
private def d1102 : DesubTree := (DL 0)
private theorem d1102_ok : checkDesubTree certSigmaS10Tbl st_2861 (A0.setS 0 3) d1102 = true := rfl
private def d1098_l3 : List DesubTree := d1102 :: d1098_l4
private theorem d1098_l3_ok : checkDesubChildren certSigmaS10Tbl st_2861 A0 0 T 3 d1098_l3 = true := checkDesubChildren_cons_of d1102_ok d1098_l4_ok
private def d1103 : DesubTree := (DL 0)
private theorem d1103_ok : checkDesubTree certSigmaS10Tbl st_2861 (A0.setS 0 2) d1103 = true := rfl
private def d1098_l2 : List DesubTree := d1103 :: d1098_l3
private theorem d1098_l2_ok : checkDesubChildren certSigmaS10Tbl st_2861 A0 0 T 2 d1098_l2 = true := checkDesubChildren_cons_of d1103_ok d1098_l3_ok
private def d1104 : DesubTree := (DL 0)
private theorem d1104_ok : checkDesubTree certSigmaS10Tbl st_2861 (A0.setS 0 1) d1104 = true := rfl
private def d1098_l1 : List DesubTree := d1104 :: d1098_l2
private theorem d1098_l1_ok : checkDesubChildren certSigmaS10Tbl st_2861 A0 0 T 1 d1098_l1 = true := checkDesubChildren_cons_of d1104_ok d1098_l2_ok
private def d1105 : DesubTree := (DL 0)
private theorem d1105_ok : checkDesubTree certSigmaS10Tbl st_2861 (A0.setS 0 0) d1105 = true := rfl
private def d1098_l0 : List DesubTree := d1105 :: d1098_l1
private theorem d1098_l0_ok : checkDesubChildren certSigmaS10Tbl st_2861 A0 0 T 0 d1098_l0 = true := checkDesubChildren_cons_of d1105_ok d1098_l1_ok
private def d1098 : DesubTree := BS 0 d1098_l0
private theorem d1098_ok : checkDesubTree certSigmaS10Tbl st_2861 A0 d1098 = true := checkDesubTree_branchS_of rfl d1098_l0_ok
private theorem st_2861_ok : ∃ st mv, certSigmaS10Tbl.get 2861 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2861) (mv := MD d1098) rfl (checkSigmaMove_desub_of rfl d1098_ok)

private def st_2862 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d1106_tl : List DesubTree := []
private theorem d1106_tl_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 11 d1106_tl = true := rfl
private def d1107_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d1107_tl_ok : checkDesubChildren certSigmaS10Tbl st_2862 (A0.setS 0 10) 1 F 2 d1107_tl = true := rfl
private def d1108_tl : List DesubTree := []
private theorem d1108_tl_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 11 d1108_tl = true := rfl
private def d1109_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1109_tl_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 2 d1109_tl = true := rfl
private def d1110 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 767 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d1110_ok : checkDesubTree certSigmaS10Tbl st_2862 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 1) d1110 = true := rfl
private def d1109_l1 : List DesubTree := d1110 :: d1109_tl
private theorem d1109_l1_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 1 d1109_l1 = true := checkDesubChildren_cons_of d1110_ok d1109_tl_ok
private def d1111 : DesubTree := (DR 0)
private theorem d1111_ok : checkDesubTree certSigmaS10Tbl st_2862 ((((A0.setS 0 10).setP 1 1).setS 2 10).setP 0 0) d1111 = true := rfl
private def d1109_l0 : List DesubTree := d1111 :: d1109_l1
private theorem d1109_l0_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 10) 0 F 0 d1109_l0 = true := checkDesubChildren_cons_of d1111_ok d1109_l1_ok
private def d1109 : DesubTree := BP 0 d1109_l0
private theorem d1109_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 10) d1109 = true := checkDesubTree_branchP_of rfl d1109_l0_ok
private def d1108_l10 : List DesubTree := d1109 :: d1108_tl
private theorem d1108_l10_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 10 d1108_l10 = true := checkDesubChildren_cons_of d1109_ok d1108_tl_ok
private def d1112 : DesubTree := (DG 6 0)
private theorem d1112_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 9) d1112 = true := rfl
private def d1108_l9 : List DesubTree := d1112 :: d1108_l10
private theorem d1108_l9_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 9 d1108_l9 = true := checkDesubChildren_cons_of d1112_ok d1108_l10_ok
private def d1113_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1113_tl_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 2 d1113_tl = true := rfl
private def d1114 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 765 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 766 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d1114_ok : checkDesubTree certSigmaS10Tbl st_2862 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 1) d1114 = true := rfl
private def d1113_l1 : List DesubTree := d1114 :: d1113_tl
private theorem d1113_l1_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 1 d1113_l1 = true := checkDesubChildren_cons_of d1114_ok d1113_tl_ok
private def d1115 : DesubTree := (DR 0)
private theorem d1115_ok : checkDesubTree certSigmaS10Tbl st_2862 ((((A0.setS 0 10).setP 1 1).setS 2 8).setP 0 0) d1115 = true := rfl
private def d1113_l0 : List DesubTree := d1115 :: d1113_l1
private theorem d1113_l0_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 8) 0 F 0 d1113_l0 = true := checkDesubChildren_cons_of d1115_ok d1113_l1_ok
private def d1113 : DesubTree := BP 0 d1113_l0
private theorem d1113_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 8) d1113 = true := checkDesubTree_branchP_of rfl d1113_l0_ok
private def d1108_l8 : List DesubTree := d1113 :: d1108_l9
private theorem d1108_l8_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 8 d1108_l8 = true := checkDesubChildren_cons_of d1113_ok d1108_l9_ok
private def d1116 : DesubTree := (DG 6 0)
private theorem d1116_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 7) d1116 = true := rfl
private def d1108_l7 : List DesubTree := d1116 :: d1108_l8
private theorem d1108_l7_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 7 d1108_l7 = true := checkDesubChildren_cons_of d1116_ok d1108_l8_ok
private def d1117 : DesubTree := (DG 6 0)
private theorem d1117_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 6) d1117 = true := rfl
private def d1108_l6 : List DesubTree := d1117 :: d1108_l7
private theorem d1108_l6_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 6 d1108_l6 = true := checkDesubChildren_cons_of d1117_ok d1108_l7_ok
private def d1118 : DesubTree := (DG 6 0)
private theorem d1118_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 5) d1118 = true := rfl
private def d1108_l5 : List DesubTree := d1118 :: d1108_l6
private theorem d1108_l5_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 5 d1108_l5 = true := checkDesubChildren_cons_of d1118_ok d1108_l6_ok
private def d1119 : DesubTree := (DG 6 0)
private theorem d1119_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 4) d1119 = true := rfl
private def d1108_l4 : List DesubTree := d1119 :: d1108_l5
private theorem d1108_l4_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 4 d1108_l4 = true := checkDesubChildren_cons_of d1119_ok d1108_l5_ok
private def d1120 : DesubTree := (DG 6 0)
private theorem d1120_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 3) d1120 = true := rfl
private def d1108_l3 : List DesubTree := d1120 :: d1108_l4
private theorem d1108_l3_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 3 d1108_l3 = true := checkDesubChildren_cons_of d1120_ok d1108_l4_ok
private def d1121 : DesubTree := (DG 6 0)
private theorem d1121_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 2) d1121 = true := rfl
private def d1108_l2 : List DesubTree := d1121 :: d1108_l3
private theorem d1108_l2_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 2 d1108_l2 = true := checkDesubChildren_cons_of d1121_ok d1108_l3_ok
private def d1122 : DesubTree := (DG 6 0)
private theorem d1122_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 1) d1122 = true := rfl
private def d1108_l1 : List DesubTree := d1122 :: d1108_l2
private theorem d1108_l1_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 1 d1108_l1 = true := checkDesubChildren_cons_of d1122_ok d1108_l2_ok
private def d1123 : DesubTree := (DG 6 0)
private theorem d1123_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 10).setP 1 1).setS 2 0) d1123 = true := rfl
private def d1108_l0 : List DesubTree := d1123 :: d1108_l1
private theorem d1108_l0_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) 2 T 0 d1108_l0 = true := checkDesubChildren_cons_of d1123_ok d1108_l1_ok
private def d1108 : DesubTree := BS 2 d1108_l0
private theorem d1108_ok : checkDesubTree certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 1) d1108 = true := checkDesubTree_branchS_of rfl d1108_l0_ok
private def d1107_l1 : List DesubTree := d1108 :: d1107_tl
private theorem d1107_l1_ok : checkDesubChildren certSigmaS10Tbl st_2862 (A0.setS 0 10) 1 F 1 d1107_l1 = true := checkDesubChildren_cons_of d1108_ok d1107_tl_ok
private def d1124 : DesubTree := (DG 2 1)
private theorem d1124_ok : checkDesubTree certSigmaS10Tbl st_2862 ((A0.setS 0 10).setP 1 0) d1124 = true := rfl
private def d1107_l0 : List DesubTree := d1124 :: d1107_l1
private theorem d1107_l0_ok : checkDesubChildren certSigmaS10Tbl st_2862 (A0.setS 0 10) 1 F 0 d1107_l0 = true := checkDesubChildren_cons_of d1124_ok d1107_l1_ok
private def d1107 : DesubTree := BP 1 d1107_l0
private theorem d1107_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 10) d1107 = true := checkDesubTree_branchP_of rfl d1107_l0_ok
private def d1106_l10 : List DesubTree := d1107 :: d1106_tl
private theorem d1106_l10_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 10 d1106_l10 = true := checkDesubChildren_cons_of d1107_ok d1106_tl_ok
private def d1125 : DesubTree := (DL 0)
private theorem d1125_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 9) d1125 = true := rfl
private def d1106_l9 : List DesubTree := d1125 :: d1106_l10
private theorem d1106_l9_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 9 d1106_l9 = true := checkDesubChildren_cons_of d1125_ok d1106_l10_ok
private def d1126_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d1126_tl_ok : checkDesubChildren certSigmaS10Tbl st_2862 (A0.setS 0 8) 1 F 2 d1126_tl = true := rfl
private def d1127_tl : List DesubTree := []
private theorem d1127_tl_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 11 d1127_tl = true := rfl
private def d1128_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1128_tl_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 2 d1128_tl = true := rfl
private def d1129 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d1129_ok : checkDesubTree certSigmaS10Tbl st_2862 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 1) d1129 = true := rfl
private def d1128_l1 : List DesubTree := d1129 :: d1128_tl
private theorem d1128_l1_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 1 d1128_l1 = true := checkDesubChildren_cons_of d1129_ok d1128_tl_ok
private def d1130 : DesubTree := (DR 0)
private theorem d1130_ok : checkDesubTree certSigmaS10Tbl st_2862 ((((A0.setS 0 8).setP 1 1).setS 2 10).setP 0 0) d1130 = true := rfl
private def d1128_l0 : List DesubTree := d1130 :: d1128_l1
private theorem d1128_l0_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 10) 0 F 0 d1128_l0 = true := checkDesubChildren_cons_of d1130_ok d1128_l1_ok
private def d1128 : DesubTree := BP 0 d1128_l0
private theorem d1128_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 10) d1128 = true := checkDesubTree_branchP_of rfl d1128_l0_ok
private def d1127_l10 : List DesubTree := d1128 :: d1127_tl
private theorem d1127_l10_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 10 d1127_l10 = true := checkDesubChildren_cons_of d1128_ok d1127_tl_ok
private def d1131 : DesubTree := (DG 6 0)
private theorem d1131_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 9) d1131 = true := rfl
private def d1127_l9 : List DesubTree := d1131 :: d1127_l10
private theorem d1127_l9_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 9 d1127_l9 = true := checkDesubChildren_cons_of d1131_ok d1127_l10_ok
private def d1132_tl : List DesubTree := [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1132_tl_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 2 d1132_tl = true := rfl
private def d1133 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 762 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d1133_ok : checkDesubTree certSigmaS10Tbl st_2862 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 1) d1133 = true := rfl
private def d1132_l1 : List DesubTree := d1133 :: d1132_tl
private theorem d1132_l1_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 1 d1132_l1 = true := checkDesubChildren_cons_of d1133_ok d1132_tl_ok
private def d1134 : DesubTree := (DR 0)
private theorem d1134_ok : checkDesubTree certSigmaS10Tbl st_2862 ((((A0.setS 0 8).setP 1 1).setS 2 8).setP 0 0) d1134 = true := rfl
private def d1132_l0 : List DesubTree := d1134 :: d1132_l1
private theorem d1132_l0_ok : checkDesubChildren certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 8) 0 F 0 d1132_l0 = true := checkDesubChildren_cons_of d1134_ok d1132_l1_ok
private def d1132 : DesubTree := BP 0 d1132_l0
private theorem d1132_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 8) d1132 = true := checkDesubTree_branchP_of rfl d1132_l0_ok
private def d1127_l8 : List DesubTree := d1132 :: d1127_l9
private theorem d1127_l8_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 8 d1127_l8 = true := checkDesubChildren_cons_of d1132_ok d1127_l9_ok
private def d1135 : DesubTree := (DG 6 0)
private theorem d1135_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 7) d1135 = true := rfl
private def d1127_l7 : List DesubTree := d1135 :: d1127_l8
private theorem d1127_l7_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 7 d1127_l7 = true := checkDesubChildren_cons_of d1135_ok d1127_l8_ok
private def d1136 : DesubTree := (DG 6 0)
private theorem d1136_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 6) d1136 = true := rfl
private def d1127_l6 : List DesubTree := d1136 :: d1127_l7
private theorem d1127_l6_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 6 d1127_l6 = true := checkDesubChildren_cons_of d1136_ok d1127_l7_ok
private def d1137 : DesubTree := (DG 6 0)
private theorem d1137_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 5) d1137 = true := rfl
private def d1127_l5 : List DesubTree := d1137 :: d1127_l6
private theorem d1127_l5_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 5 d1127_l5 = true := checkDesubChildren_cons_of d1137_ok d1127_l6_ok
private def d1138 : DesubTree := (DG 6 0)
private theorem d1138_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 4) d1138 = true := rfl
private def d1127_l4 : List DesubTree := d1138 :: d1127_l5
private theorem d1127_l4_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 4 d1127_l4 = true := checkDesubChildren_cons_of d1138_ok d1127_l5_ok
private def d1139 : DesubTree := (DG 6 0)
private theorem d1139_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 3) d1139 = true := rfl
private def d1127_l3 : List DesubTree := d1139 :: d1127_l4
private theorem d1127_l3_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 3 d1127_l3 = true := checkDesubChildren_cons_of d1139_ok d1127_l4_ok
private def d1140 : DesubTree := (DG 6 0)
private theorem d1140_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 2) d1140 = true := rfl
private def d1127_l2 : List DesubTree := d1140 :: d1127_l3
private theorem d1127_l2_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 2 d1127_l2 = true := checkDesubChildren_cons_of d1140_ok d1127_l3_ok
private def d1141 : DesubTree := (DG 6 0)
private theorem d1141_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 1) d1141 = true := rfl
private def d1127_l1 : List DesubTree := d1141 :: d1127_l2
private theorem d1127_l1_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 1 d1127_l1 = true := checkDesubChildren_cons_of d1141_ok d1127_l2_ok
private def d1142 : DesubTree := (DG 6 0)
private theorem d1142_ok : checkDesubTree certSigmaS10Tbl st_2862 (((A0.setS 0 8).setP 1 1).setS 2 0) d1142 = true := rfl
private def d1127_l0 : List DesubTree := d1142 :: d1127_l1
private theorem d1127_l0_ok : checkDesubChildren certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) 2 T 0 d1127_l0 = true := checkDesubChildren_cons_of d1142_ok d1127_l1_ok
private def d1127 : DesubTree := BS 2 d1127_l0
private theorem d1127_ok : checkDesubTree certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 1) d1127 = true := checkDesubTree_branchS_of rfl d1127_l0_ok
private def d1126_l1 : List DesubTree := d1127 :: d1126_tl
private theorem d1126_l1_ok : checkDesubChildren certSigmaS10Tbl st_2862 (A0.setS 0 8) 1 F 1 d1126_l1 = true := checkDesubChildren_cons_of d1127_ok d1126_tl_ok
private def d1143 : DesubTree := (DG 2 1)
private theorem d1143_ok : checkDesubTree certSigmaS10Tbl st_2862 ((A0.setS 0 8).setP 1 0) d1143 = true := rfl
private def d1126_l0 : List DesubTree := d1143 :: d1126_l1
private theorem d1126_l0_ok : checkDesubChildren certSigmaS10Tbl st_2862 (A0.setS 0 8) 1 F 0 d1126_l0 = true := checkDesubChildren_cons_of d1143_ok d1126_l1_ok
private def d1126 : DesubTree := BP 1 d1126_l0
private theorem d1126_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 8) d1126 = true := checkDesubTree_branchP_of rfl d1126_l0_ok
private def d1106_l8 : List DesubTree := d1126 :: d1106_l9
private theorem d1106_l8_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 8 d1106_l8 = true := checkDesubChildren_cons_of d1126_ok d1106_l9_ok
private def d1144 : DesubTree := (DL 0)
private theorem d1144_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 7) d1144 = true := rfl
private def d1106_l7 : List DesubTree := d1144 :: d1106_l8
private theorem d1106_l7_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 7 d1106_l7 = true := checkDesubChildren_cons_of d1144_ok d1106_l8_ok
private def d1145 : DesubTree := (DL 0)
private theorem d1145_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 6) d1145 = true := rfl
private def d1106_l6 : List DesubTree := d1145 :: d1106_l7
private theorem d1106_l6_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 6 d1106_l6 = true := checkDesubChildren_cons_of d1145_ok d1106_l7_ok
private def d1146 : DesubTree := (DL 0)
private theorem d1146_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 5) d1146 = true := rfl
private def d1106_l5 : List DesubTree := d1146 :: d1106_l6
private theorem d1106_l5_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 5 d1106_l5 = true := checkDesubChildren_cons_of d1146_ok d1106_l6_ok
private def d1147 : DesubTree := (DL 0)
private theorem d1147_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 4) d1147 = true := rfl
private def d1106_l4 : List DesubTree := d1147 :: d1106_l5
private theorem d1106_l4_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 4 d1106_l4 = true := checkDesubChildren_cons_of d1147_ok d1106_l5_ok
private def d1148 : DesubTree := (DL 0)
private theorem d1148_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 3) d1148 = true := rfl
private def d1106_l3 : List DesubTree := d1148 :: d1106_l4
private theorem d1106_l3_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 3 d1106_l3 = true := checkDesubChildren_cons_of d1148_ok d1106_l4_ok
private def d1149 : DesubTree := (DL 0)
private theorem d1149_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 2) d1149 = true := rfl
private def d1106_l2 : List DesubTree := d1149 :: d1106_l3
private theorem d1106_l2_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 2 d1106_l2 = true := checkDesubChildren_cons_of d1149_ok d1106_l3_ok
private def d1150 : DesubTree := (DL 0)
private theorem d1150_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 1) d1150 = true := rfl
private def d1106_l1 : List DesubTree := d1150 :: d1106_l2
private theorem d1106_l1_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 1 d1106_l1 = true := checkDesubChildren_cons_of d1150_ok d1106_l2_ok
private def d1151 : DesubTree := (DL 0)
private theorem d1151_ok : checkDesubTree certSigmaS10Tbl st_2862 (A0.setS 0 0) d1151 = true := rfl
private def d1106_l0 : List DesubTree := d1151 :: d1106_l1
private theorem d1106_l0_ok : checkDesubChildren certSigmaS10Tbl st_2862 A0 0 T 0 d1106_l0 = true := checkDesubChildren_cons_of d1151_ok d1106_l1_ok
private def d1106 : DesubTree := BS 0 d1106_l0
private theorem d1106_ok : checkDesubTree certSigmaS10Tbl st_2862 A0 d1106 = true := checkDesubTree_branchS_of rfl d1106_l0_ok
private theorem st_2862_ok : ∃ st mv, certSigmaS10Tbl.get 2862 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2862) (mv := MD d1106) rfl (checkSigmaMove_desub_of rfl d1106_ok)

private def st_2863 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d1152_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1152_tl_ok : checkDesubChildren certSigmaS10Tbl st_2863 A0 0 F 2 d1152_tl = true := rfl
private def d1153_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3651 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3652 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1153_tl_ok : checkDesubChildren certSigmaS10Tbl st_2863 (A0.setP 0 1) 0 T 9 d1153_tl = true := rfl
private def d1154 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3649 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3650 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1154_ok : checkDesubTree certSigmaS10Tbl st_2863 ((A0.setP 0 1).setS 0 8) d1154 = true := rfl
private def d1153_l8 : List DesubTree := d1154 :: d1153_tl
private theorem d1153_l8_ok : checkDesubChildren certSigmaS10Tbl st_2863 (A0.setP 0 1) 0 T 8 d1153_l8 = true := checkDesubChildren_cons_of d1154_ok d1153_tl_ok
private def d1155 : DesubTree := (DL 0)
private theorem d1155_ok : checkDesubTree certSigmaS10Tbl st_2863 ((A0.setP 0 1).setS 0 7) d1155 = true := rfl
private def d1153_l7 : List DesubTree := d1155 :: d1153_l8
private theorem d1153_l7_ok : checkDesubChildren certSigmaS10Tbl st_2863 (A0.setP 0 1) 0 T 7 d1153_l7 = true := checkDesubChildren_cons_of d1155_ok d1153_l8_ok
private def d1156 : DesubTree := (DL 0)
private theorem d1156_ok : checkDesubTree certSigmaS10Tbl st_2863 ((A0.setP 0 1).setS 0 6) d1156 = true := rfl
private def d1153_l6 : List DesubTree := d1156 :: d1153_l7
private theorem d1153_l6_ok : checkDesubChildren certSigmaS10Tbl st_2863 (A0.setP 0 1) 0 T 6 d1153_l6 = true := checkDesubChildren_cons_of d1156_ok d1153_l7_ok
private def d1157 : DesubTree := (DL 0)
private theorem d1157_ok : checkDesubTree certSigmaS10Tbl st_2863 ((A0.setP 0 1).setS 0 5) d1157 = true := rfl
private def d1153_l5 : List DesubTree := d1157 :: d1153_l6
private theorem d1153_l5_ok : checkDesubChildren certSigmaS10Tbl st_2863 (A0.setP 0 1) 0 T 5 d1153_l5 = true := checkDesubChildren_cons_of d1157_ok d1153_l6_ok
private def d1158 : DesubTree := (DL 0)
private theorem d1158_ok : checkDesubTree certSigmaS10Tbl st_2863 ((A0.setP 0 1).setS 0 4) d1158 = true := rfl
private def d1153_l4 : List DesubTree := d1158 :: d1153_l5
private theorem d1153_l4_ok : checkDesubChildren certSigmaS10Tbl st_2863 (A0.setP 0 1) 0 T 4 d1153_l4 = true := checkDesubChildren_cons_of d1158_ok d1153_l5_ok
private def d1159 : DesubTree := (DL 0)
private theorem d1159_ok : checkDesubTree certSigmaS10Tbl st_2863 ((A0.setP 0 1).setS 0 3) d1159 = true := rfl
private def d1153_l3 : List DesubTree := d1159 :: d1153_l4
private theorem d1153_l3_ok : checkDesubChildren certSigmaS10Tbl st_2863 (A0.setP 0 1) 0 T 3 d1153_l3 = true := checkDesubChildren_cons_of d1159_ok d1153_l4_ok
private def d1160 : DesubTree := (DL 0)
private theorem d1160_ok : checkDesubTree certSigmaS10Tbl st_2863 ((A0.setP 0 1).setS 0 2) d1160 = true := rfl
private def d1153_l2 : List DesubTree := d1160 :: d1153_l3
private theorem d1153_l2_ok : checkDesubChildren certSigmaS10Tbl st_2863 (A0.setP 0 1) 0 T 2 d1153_l2 = true := checkDesubChildren_cons_of d1160_ok d1153_l3_ok
private def d1161 : DesubTree := (DL 0)
private theorem d1161_ok : checkDesubTree certSigmaS10Tbl st_2863 ((A0.setP 0 1).setS 0 1) d1161 = true := rfl
private def d1153_l1 : List DesubTree := d1161 :: d1153_l2
private theorem d1153_l1_ok : checkDesubChildren certSigmaS10Tbl st_2863 (A0.setP 0 1) 0 T 1 d1153_l1 = true := checkDesubChildren_cons_of d1161_ok d1153_l2_ok
private def d1162 : DesubTree := (DL 0)
private theorem d1162_ok : checkDesubTree certSigmaS10Tbl st_2863 ((A0.setP 0 1).setS 0 0) d1162 = true := rfl
private def d1153_l0 : List DesubTree := d1162 :: d1153_l1
private theorem d1153_l0_ok : checkDesubChildren certSigmaS10Tbl st_2863 (A0.setP 0 1) 0 T 0 d1153_l0 = true := checkDesubChildren_cons_of d1162_ok d1153_l1_ok
private def d1153 : DesubTree := BS 0 d1153_l0
private theorem d1153_ok : checkDesubTree certSigmaS10Tbl st_2863 (A0.setP 0 1) d1153 = true := checkDesubTree_branchS_of rfl d1153_l0_ok
private def d1152_l1 : List DesubTree := d1153 :: d1152_tl
private theorem d1152_l1_ok : checkDesubChildren certSigmaS10Tbl st_2863 A0 0 F 1 d1152_l1 = true := checkDesubChildren_cons_of d1153_ok d1152_tl_ok
private def d1163 : DesubTree := (DR 0)
private theorem d1163_ok : checkDesubTree certSigmaS10Tbl st_2863 (A0.setP 0 0) d1163 = true := rfl
private def d1152_l0 : List DesubTree := d1163 :: d1152_l1
private theorem d1152_l0_ok : checkDesubChildren certSigmaS10Tbl st_2863 A0 0 F 0 d1152_l0 = true := checkDesubChildren_cons_of d1163_ok d1152_l1_ok
private def d1152 : DesubTree := BP 0 d1152_l0
private theorem d1152_ok : checkDesubTree certSigmaS10Tbl st_2863 A0 d1152 = true := checkDesubTree_branchP_of rfl d1152_l0_ok
private theorem st_2863_ok : ∃ st mv, certSigmaS10Tbl.get 2863 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2863) (mv := MD d1152) rfl (checkSigmaMove_desub_of rfl d1152_ok)

private def st_2864 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d1164_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1164_tl_ok : checkDesubChildren certSigmaS10Tbl st_2864 A0 0 F 2 d1164_tl = true := rfl
private def d1165_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 770 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 772 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d1165_tl_ok : checkDesubChildren certSigmaS10Tbl st_2864 (A0.setP 0 1) 1 T 9 d1165_tl = true := rfl
private def d1166 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 769 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 771 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1166_ok : checkDesubTree certSigmaS10Tbl st_2864 ((A0.setP 0 1).setS 1 8) d1166 = true := rfl
private def d1165_l8 : List DesubTree := d1166 :: d1165_tl
private theorem d1165_l8_ok : checkDesubChildren certSigmaS10Tbl st_2864 (A0.setP 0 1) 1 T 8 d1165_l8 = true := checkDesubChildren_cons_of d1166_ok d1165_tl_ok
private def d1167 : DesubTree := (DG 3 0)
private theorem d1167_ok : checkDesubTree certSigmaS10Tbl st_2864 ((A0.setP 0 1).setS 1 7) d1167 = true := rfl
private def d1165_l7 : List DesubTree := d1167 :: d1165_l8
private theorem d1165_l7_ok : checkDesubChildren certSigmaS10Tbl st_2864 (A0.setP 0 1) 1 T 7 d1165_l7 = true := checkDesubChildren_cons_of d1167_ok d1165_l8_ok
private def d1168 : DesubTree := (DG 3 0)
private theorem d1168_ok : checkDesubTree certSigmaS10Tbl st_2864 ((A0.setP 0 1).setS 1 6) d1168 = true := rfl
private def d1165_l6 : List DesubTree := d1168 :: d1165_l7
private theorem d1165_l6_ok : checkDesubChildren certSigmaS10Tbl st_2864 (A0.setP 0 1) 1 T 6 d1165_l6 = true := checkDesubChildren_cons_of d1168_ok d1165_l7_ok
private def d1169 : DesubTree := (DG 3 0)
private theorem d1169_ok : checkDesubTree certSigmaS10Tbl st_2864 ((A0.setP 0 1).setS 1 5) d1169 = true := rfl
private def d1165_l5 : List DesubTree := d1169 :: d1165_l6
private theorem d1165_l5_ok : checkDesubChildren certSigmaS10Tbl st_2864 (A0.setP 0 1) 1 T 5 d1165_l5 = true := checkDesubChildren_cons_of d1169_ok d1165_l6_ok
private def d1170 : DesubTree := (DG 3 0)
private theorem d1170_ok : checkDesubTree certSigmaS10Tbl st_2864 ((A0.setP 0 1).setS 1 4) d1170 = true := rfl
private def d1165_l4 : List DesubTree := d1170 :: d1165_l5
private theorem d1165_l4_ok : checkDesubChildren certSigmaS10Tbl st_2864 (A0.setP 0 1) 1 T 4 d1165_l4 = true := checkDesubChildren_cons_of d1170_ok d1165_l5_ok
private def d1171 : DesubTree := (DG 3 0)
private theorem d1171_ok : checkDesubTree certSigmaS10Tbl st_2864 ((A0.setP 0 1).setS 1 3) d1171 = true := rfl
private def d1165_l3 : List DesubTree := d1171 :: d1165_l4
private theorem d1165_l3_ok : checkDesubChildren certSigmaS10Tbl st_2864 (A0.setP 0 1) 1 T 3 d1165_l3 = true := checkDesubChildren_cons_of d1171_ok d1165_l4_ok
private def d1172 : DesubTree := (DG 3 0)
private theorem d1172_ok : checkDesubTree certSigmaS10Tbl st_2864 ((A0.setP 0 1).setS 1 2) d1172 = true := rfl
private def d1165_l2 : List DesubTree := d1172 :: d1165_l3
private theorem d1165_l2_ok : checkDesubChildren certSigmaS10Tbl st_2864 (A0.setP 0 1) 1 T 2 d1165_l2 = true := checkDesubChildren_cons_of d1172_ok d1165_l3_ok
private def d1173 : DesubTree := (DG 3 0)
private theorem d1173_ok : checkDesubTree certSigmaS10Tbl st_2864 ((A0.setP 0 1).setS 1 1) d1173 = true := rfl
private def d1165_l1 : List DesubTree := d1173 :: d1165_l2
private theorem d1165_l1_ok : checkDesubChildren certSigmaS10Tbl st_2864 (A0.setP 0 1) 1 T 1 d1165_l1 = true := checkDesubChildren_cons_of d1173_ok d1165_l2_ok
private def d1174 : DesubTree := (DG 3 0)
private theorem d1174_ok : checkDesubTree certSigmaS10Tbl st_2864 ((A0.setP 0 1).setS 1 0) d1174 = true := rfl
private def d1165_l0 : List DesubTree := d1174 :: d1165_l1
private theorem d1165_l0_ok : checkDesubChildren certSigmaS10Tbl st_2864 (A0.setP 0 1) 1 T 0 d1165_l0 = true := checkDesubChildren_cons_of d1174_ok d1165_l1_ok
private def d1165 : DesubTree := BS 1 d1165_l0
private theorem d1165_ok : checkDesubTree certSigmaS10Tbl st_2864 (A0.setP 0 1) d1165 = true := checkDesubTree_branchS_of rfl d1165_l0_ok
private def d1164_l1 : List DesubTree := d1165 :: d1164_tl
private theorem d1164_l1_ok : checkDesubChildren certSigmaS10Tbl st_2864 A0 0 F 1 d1164_l1 = true := checkDesubChildren_cons_of d1165_ok d1164_tl_ok
private def d1175 : DesubTree := (DR 0)
private theorem d1175_ok : checkDesubTree certSigmaS10Tbl st_2864 (A0.setP 0 0) d1175 = true := rfl
private def d1164_l0 : List DesubTree := d1175 :: d1164_l1
private theorem d1164_l0_ok : checkDesubChildren certSigmaS10Tbl st_2864 A0 0 F 0 d1164_l0 = true := checkDesubChildren_cons_of d1175_ok d1164_l1_ok
private def d1164 : DesubTree := BP 0 d1164_l0
private theorem d1164_ok : checkDesubTree certSigmaS10Tbl st_2864 A0 d1164 = true := checkDesubTree_branchP_of rfl d1164_l0_ok
private theorem st_2864_ok : ∃ st mv, certSigmaS10Tbl.get 2864 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2864) (mv := MD d1164) rfl (checkSigmaMove_desub_of rfl d1164_ok)

private def sl10 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3653 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3654 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 2865 sl10 = true := rfl

private def st_2866 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d1176_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(BP 0 [(DR 0),(DN (SW 773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d1176_tl_ok : checkDesubChildren certSigmaS10Tbl st_2866 A0 0 T 0 d1176_tl = true := rfl
private def d1176 : DesubTree := BS 0 d1176_tl
private theorem d1176_ok : checkDesubTree certSigmaS10Tbl st_2866 A0 d1176 = true := checkDesubTree_branchS_of rfl d1176_tl_ok
private theorem st_2866_ok : ∃ st mv, certSigmaS10Tbl.get 2866 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2866) (mv := MD d1176) rfl (checkSigmaMove_desub_of rfl d1176_ok)

private def st_2867 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d1177_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1177_tl_ok : checkDesubChildren certSigmaS10Tbl st_2867 A0 0 F 2 d1177_tl = true := rfl
private def d1178_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 754 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 756 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d1178_tl_ok : checkDesubChildren certSigmaS10Tbl st_2867 (A0.setP 0 1) 1 T 9 d1178_tl = true := rfl
private def d1179 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 755 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1179_ok : checkDesubTree certSigmaS10Tbl st_2867 ((A0.setP 0 1).setS 1 8) d1179 = true := rfl
private def d1178_l8 : List DesubTree := d1179 :: d1178_tl
private theorem d1178_l8_ok : checkDesubChildren certSigmaS10Tbl st_2867 (A0.setP 0 1) 1 T 8 d1178_l8 = true := checkDesubChildren_cons_of d1179_ok d1178_tl_ok
private def d1180 : DesubTree := (DG 3 0)
private theorem d1180_ok : checkDesubTree certSigmaS10Tbl st_2867 ((A0.setP 0 1).setS 1 7) d1180 = true := rfl
private def d1178_l7 : List DesubTree := d1180 :: d1178_l8
private theorem d1178_l7_ok : checkDesubChildren certSigmaS10Tbl st_2867 (A0.setP 0 1) 1 T 7 d1178_l7 = true := checkDesubChildren_cons_of d1180_ok d1178_l8_ok
private def d1181 : DesubTree := (DG 3 0)
private theorem d1181_ok : checkDesubTree certSigmaS10Tbl st_2867 ((A0.setP 0 1).setS 1 6) d1181 = true := rfl
private def d1178_l6 : List DesubTree := d1181 :: d1178_l7
private theorem d1178_l6_ok : checkDesubChildren certSigmaS10Tbl st_2867 (A0.setP 0 1) 1 T 6 d1178_l6 = true := checkDesubChildren_cons_of d1181_ok d1178_l7_ok
private def d1182 : DesubTree := (DG 3 0)
private theorem d1182_ok : checkDesubTree certSigmaS10Tbl st_2867 ((A0.setP 0 1).setS 1 5) d1182 = true := rfl
private def d1178_l5 : List DesubTree := d1182 :: d1178_l6
private theorem d1178_l5_ok : checkDesubChildren certSigmaS10Tbl st_2867 (A0.setP 0 1) 1 T 5 d1178_l5 = true := checkDesubChildren_cons_of d1182_ok d1178_l6_ok
private def d1183 : DesubTree := (DG 3 0)
private theorem d1183_ok : checkDesubTree certSigmaS10Tbl st_2867 ((A0.setP 0 1).setS 1 4) d1183 = true := rfl
private def d1178_l4 : List DesubTree := d1183 :: d1178_l5
private theorem d1178_l4_ok : checkDesubChildren certSigmaS10Tbl st_2867 (A0.setP 0 1) 1 T 4 d1178_l4 = true := checkDesubChildren_cons_of d1183_ok d1178_l5_ok
private def d1184 : DesubTree := (DG 3 0)
private theorem d1184_ok : checkDesubTree certSigmaS10Tbl st_2867 ((A0.setP 0 1).setS 1 3) d1184 = true := rfl
private def d1178_l3 : List DesubTree := d1184 :: d1178_l4
private theorem d1178_l3_ok : checkDesubChildren certSigmaS10Tbl st_2867 (A0.setP 0 1) 1 T 3 d1178_l3 = true := checkDesubChildren_cons_of d1184_ok d1178_l4_ok
private def d1185 : DesubTree := (DG 3 0)
private theorem d1185_ok : checkDesubTree certSigmaS10Tbl st_2867 ((A0.setP 0 1).setS 1 2) d1185 = true := rfl
private def d1178_l2 : List DesubTree := d1185 :: d1178_l3
private theorem d1178_l2_ok : checkDesubChildren certSigmaS10Tbl st_2867 (A0.setP 0 1) 1 T 2 d1178_l2 = true := checkDesubChildren_cons_of d1185_ok d1178_l3_ok
private def d1186 : DesubTree := (DG 3 0)
private theorem d1186_ok : checkDesubTree certSigmaS10Tbl st_2867 ((A0.setP 0 1).setS 1 1) d1186 = true := rfl
private def d1178_l1 : List DesubTree := d1186 :: d1178_l2
private theorem d1178_l1_ok : checkDesubChildren certSigmaS10Tbl st_2867 (A0.setP 0 1) 1 T 1 d1178_l1 = true := checkDesubChildren_cons_of d1186_ok d1178_l2_ok
private def d1187 : DesubTree := (DG 3 0)
private theorem d1187_ok : checkDesubTree certSigmaS10Tbl st_2867 ((A0.setP 0 1).setS 1 0) d1187 = true := rfl
private def d1178_l0 : List DesubTree := d1187 :: d1178_l1
private theorem d1178_l0_ok : checkDesubChildren certSigmaS10Tbl st_2867 (A0.setP 0 1) 1 T 0 d1178_l0 = true := checkDesubChildren_cons_of d1187_ok d1178_l1_ok
private def d1178 : DesubTree := BS 1 d1178_l0
private theorem d1178_ok : checkDesubTree certSigmaS10Tbl st_2867 (A0.setP 0 1) d1178 = true := checkDesubTree_branchS_of rfl d1178_l0_ok
private def d1177_l1 : List DesubTree := d1178 :: d1177_tl
private theorem d1177_l1_ok : checkDesubChildren certSigmaS10Tbl st_2867 A0 0 F 1 d1177_l1 = true := checkDesubChildren_cons_of d1178_ok d1177_tl_ok
private def d1188 : DesubTree := (DR 0)
private theorem d1188_ok : checkDesubTree certSigmaS10Tbl st_2867 (A0.setP 0 0) d1188 = true := rfl
private def d1177_l0 : List DesubTree := d1188 :: d1177_l1
private theorem d1177_l0_ok : checkDesubChildren certSigmaS10Tbl st_2867 A0 0 F 0 d1177_l0 = true := checkDesubChildren_cons_of d1188_ok d1177_l1_ok
private def d1177 : DesubTree := BP 0 d1177_l0
private theorem d1177_ok : checkDesubTree certSigmaS10Tbl st_2867 A0 d1177 = true := checkDesubTree_branchP_of rfl d1177_l0_ok
private theorem st_2867_ok : ∃ st mv, certSigmaS10Tbl.get 2867 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2867) (mv := MD d1177) rfl (checkSigmaMove_desub_of rfl d1177_ok)

private def sl11 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3655 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3656 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 2868 sl11 = true := rfl

private def st_2869 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d1189_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DN (SW 760 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d1189_tl_ok : checkDesubChildren certSigmaS10Tbl st_2869 A0 0 T 0 d1189_tl = true := rfl
private def d1189 : DesubTree := BS 0 d1189_tl
private theorem d1189_ok : checkDesubTree certSigmaS10Tbl st_2869 A0 d1189 = true := checkDesubTree_branchS_of rfl d1189_tl_ok
private theorem st_2869_ok : ∃ st mv, certSigmaS10Tbl.get 2869 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2869) (mv := MD d1189) rfl (checkSigmaMove_desub_of rfl d1189_ok)

theorem sigmaS10P32_ok :
    ∀ i, 2770 ≤ i → i < 2870 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2819
  · 
    by_cases h1 : i < 2794
    · 
      by_cases h2 : i < 2782
      · 
        by_cases h3 : i < 2776
        · 
          by_cases h4 : i < 2773
          · 
            by_cases h5 : i < 2771
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2771; omega)
            · 
              by_cases h6 : i < 2772
              · exact (by omega : 2771 = i) ▸ st_2771_ok
              · exact (by omega : 2772 = i) ▸ st_2772_ok
          · 
            by_cases h7 : i < 2774
            · exact (by omega : 2773 = i) ▸ st_2773_ok
            · 
              by_cases h8 : i < 2775
              · exact (by omega : 2774 = i) ▸ st_2774_ok
              · exact (by omega : 2775 = i) ▸ st_2775_ok
        · 
          by_cases h9 : i < 2779
          · 
            by_cases h10 : i < 2777
            · exact (by omega : 2776 = i) ▸ st_2776_ok
            · 
              by_cases h11 : i < 2778
              · exact (by omega : 2777 = i) ▸ st_2777_ok
              · exact (by omega : 2778 = i) ▸ st_2778_ok
          · 
            by_cases h12 : i < 2780
            · exact (by omega : 2779 = i) ▸ st_2779_ok
            · 
              by_cases h13 : i < 2781
              · exact (by omega : 2780 = i) ▸ st_2780_ok
              · exact (by omega : 2781 = i) ▸ st_2781_ok
      · 
        by_cases h14 : i < 2788
        · 
          by_cases h15 : i < 2785
          · 
            by_cases h16 : i < 2783
            · exact (by omega : 2782 = i) ▸ st_2782_ok
            · 
              by_cases h17 : i < 2784
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2784; omega)
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2785; omega)
          · 
            by_cases h18 : i < 2786
            · exact (by omega : 2785 = i) ▸ st_2785_ok
            · 
              by_cases h19 : i < 2787
              · exact (by omega : 2786 = i) ▸ st_2786_ok
              · exact (by omega : 2787 = i) ▸ st_2787_ok
        · 
          by_cases h20 : i < 2791
          · 
            by_cases h21 : i < 2789
            · exact (by omega : 2788 = i) ▸ st_2788_ok
            · 
              by_cases h22 : i < 2790
              · exact (by omega : 2789 = i) ▸ st_2789_ok
              · exact (by omega : 2790 = i) ▸ st_2790_ok
          · 
            by_cases h23 : i < 2792
            · exact (by omega : 2791 = i) ▸ st_2791_ok
            · 
              by_cases h24 : i < 2793
              · exact (by omega : 2792 = i) ▸ st_2792_ok
              · exact (by omega : 2793 = i) ▸ st_2793_ok
    · 
      by_cases h25 : i < 2806
      · 
        by_cases h26 : i < 2800
        · 
          by_cases h27 : i < 2797
          · 
            by_cases h28 : i < 2795
            · exact (by omega : 2794 = i) ▸ st_2794_ok
            · 
              by_cases h29 : i < 2796
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2796; omega)
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2797; omega)
          · 
            by_cases h30 : i < 2798
            · exact (by omega : 2797 = i) ▸ st_2797_ok
            · 
              by_cases h31 : i < 2799
              · exact (by omega : 2798 = i) ▸ st_2798_ok
              · exact (by omega : 2799 = i) ▸ st_2799_ok
        · 
          by_cases h32 : i < 2803
          · 
            by_cases h33 : i < 2801
            · exact (by omega : 2800 = i) ▸ st_2800_ok
            · 
              by_cases h34 : i < 2802
              · exact (by omega : 2801 = i) ▸ st_2801_ok
              · exact (by omega : 2802 = i) ▸ st_2802_ok
          · 
            by_cases h35 : i < 2804
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2804; omega)
            · 
              by_cases h36 : i < 2805
              · exact (by omega : 2804 = i) ▸ st_2804_ok
              · exact (by omega : 2805 = i) ▸ st_2805_ok
      · 
        by_cases h37 : i < 2812
        · 
          by_cases h38 : i < 2809
          · 
            by_cases h39 : i < 2807
            · exact (by omega : 2806 = i) ▸ st_2806_ok
            · 
              by_cases h40 : i < 2808
              · exact (by omega : 2807 = i) ▸ st_2807_ok
              · exact (by omega : 2808 = i) ▸ st_2808_ok
          · 
            by_cases h41 : i < 2810
            · exact (by omega : 2809 = i) ▸ st_2809_ok
            · 
              by_cases h42 : i < 2811
              · exact (by omega : 2810 = i) ▸ st_2810_ok
              · exact (by omega : 2811 = i) ▸ st_2811_ok
        · 
          by_cases h43 : i < 2815
          · 
            by_cases h44 : i < 2813
            · exact (by omega : 2812 = i) ▸ st_2812_ok
            · 
              by_cases h45 : i < 2814
              · exact (by omega : 2813 = i) ▸ st_2813_ok
              · exact (by omega : 2814 = i) ▸ st_2814_ok
          · 
            by_cases h46 : i < 2817
            · 
              by_cases h47 : i < 2816
              · exact (by omega : 2815 = i) ▸ st_2815_ok
              · exact (by omega : 2816 = i) ▸ st_2816_ok
            · 
              by_cases h48 : i < 2818
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2818; omega)
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2819; omega)
  · 
    by_cases h49 : i < 2845
    · 
      by_cases h50 : i < 2832
      · 
        by_cases h51 : i < 2825
        · 
          by_cases h52 : i < 2822
          · 
            by_cases h53 : i < 2820
            · exact (by omega : 2819 = i) ▸ st_2819_ok
            · 
              by_cases h54 : i < 2821
              · exact (by omega : 2820 = i) ▸ st_2820_ok
              · exact (by omega : 2821 = i) ▸ st_2821_ok
          · 
            by_cases h55 : i < 2823
            · exact (by omega : 2822 = i) ▸ st_2822_ok
            · 
              by_cases h56 : i < 2824
              · exact (by omega : 2823 = i) ▸ st_2823_ok
              · exact (by omega : 2824 = i) ▸ st_2824_ok
        · 
          by_cases h57 : i < 2829
          · 
            by_cases h58 : i < 2827
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2827; omega)
            · 
              by_cases h59 : i < 2828
              · exact (by omega : 2827 = i) ▸ st_2827_ok
              · exact (by omega : 2828 = i) ▸ st_2828_ok
          · 
            by_cases h60 : i < 2830
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2830; omega)
            · 
              by_cases h61 : i < 2831
              · exact (by omega : 2830 = i) ▸ st_2830_ok
              · exact (by omega : 2831 = i) ▸ st_2831_ok
      · 
        by_cases h62 : i < 2838
        · 
          by_cases h63 : i < 2835
          · 
            by_cases h64 : i < 2833
            · exact (by omega : 2832 = i) ▸ st_2832_ok
            · 
              by_cases h65 : i < 2834
              · exact (by omega : 2833 = i) ▸ st_2833_ok
              · exact (by omega : 2834 = i) ▸ st_2834_ok
          · 
            by_cases h66 : i < 2836
            · exact (by omega : 2835 = i) ▸ st_2835_ok
            · 
              by_cases h67 : i < 2837
              · exact (by omega : 2836 = i) ▸ st_2836_ok
              · exact (by omega : 2837 = i) ▸ st_2837_ok
        · 
          by_cases h68 : i < 2841
          · 
            by_cases h69 : i < 2839
            · exact (by omega : 2838 = i) ▸ st_2838_ok
            · 
              by_cases h70 : i < 2840
              · exact (by omega : 2839 = i) ▸ st_2839_ok
              · exact (by omega : 2840 = i) ▸ st_2840_ok
          · 
            by_cases h71 : i < 2843
            · 
              by_cases h72 : i < 2842
              · exact (by omega : 2841 = i) ▸ st_2841_ok
              · exact (by omega : 2842 = i) ▸ st_2842_ok
            · 
              by_cases h73 : i < 2844
              · exact (by omega : 2843 = i) ▸ st_2843_ok
              · exact (by omega : 2844 = i) ▸ st_2844_ok
    · 
      by_cases h74 : i < 2857
      · 
        by_cases h75 : i < 2851
        · 
          by_cases h76 : i < 2848
          · 
            by_cases h77 : i < 2846
            · exact (by omega : 2845 = i) ▸ st_2845_ok
            · 
              by_cases h78 : i < 2847
              · exact (by omega : 2846 = i) ▸ st_2846_ok
              · exact (by omega : 2847 = i) ▸ st_2847_ok
          · 
            by_cases h79 : i < 2849
            · exact (by omega : 2848 = i) ▸ st_2848_ok
            · 
              by_cases h80 : i < 2850
              · exact (by omega : 2849 = i) ▸ st_2849_ok
              · exact (by omega : 2850 = i) ▸ st_2850_ok
        · 
          by_cases h81 : i < 2854
          · 
            by_cases h82 : i < 2852
            · exact (by omega : 2851 = i) ▸ st_2851_ok
            · 
              by_cases h83 : i < 2853
              · exact (by omega : 2852 = i) ▸ st_2852_ok
              · exact (by omega : 2853 = i) ▸ st_2853_ok
          · 
            by_cases h84 : i < 2855
            · exact (by omega : 2854 = i) ▸ st_2854_ok
            · 
              by_cases h85 : i < 2856
              · exact (by omega : 2855 = i) ▸ st_2855_ok
              · exact (by omega : 2856 = i) ▸ st_2856_ok
      · 
        by_cases h86 : i < 2863
        · 
          by_cases h87 : i < 2860
          · 
            by_cases h88 : i < 2858
            · exact (by omega : 2857 = i) ▸ st_2857_ok
            · 
              by_cases h89 : i < 2859
              · exact (by omega : 2858 = i) ▸ st_2858_ok
              · exact (by omega : 2859 = i) ▸ st_2859_ok
          · 
            by_cases h90 : i < 2861
            · exact (by omega : 2860 = i) ▸ st_2860_ok
            · 
              by_cases h91 : i < 2862
              · exact (by omega : 2861 = i) ▸ st_2861_ok
              · exact (by omega : 2862 = i) ▸ st_2862_ok
        · 
          by_cases h92 : i < 2866
          · 
            by_cases h93 : i < 2864
            · exact (by omega : 2863 = i) ▸ st_2863_ok
            · 
              by_cases h94 : i < 2865
              · exact (by omega : 2864 = i) ▸ st_2864_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2866; omega)
          · 
            by_cases h95 : i < 2868
            · 
              by_cases h96 : i < 2867
              · exact (by omega : 2866 = i) ▸ st_2866_ok
              · exact (by omega : 2867 = i) ▸ st_2867_ok
            · 
              by_cases h97 : i < 2869
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2869; omega)
              · exact (by omega : 2869 = i) ▸ st_2869_ok

end SigmaS10P32

end XYXAvoid
