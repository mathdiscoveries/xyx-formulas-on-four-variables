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
# Pure-Kernel `W_sigma` Verification Part 11 for `S10` (states 820..1007)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P11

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

private def st_820 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F] [F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F]] [F] [])] 0)
private def t1 : ShortTree := (PL 0 0)
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_820 0 T [F] t1 = true := rfl
private def h3 : HereWit := (HS (SW 1543 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h3_ok : checkHereWit certSigmaS10Tbl st_820 0 [T] h3 = true := rfl
private def h5 : HereWit := (HS (SW 1523 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h5_ok : checkHereWit certSigmaS10Tbl st_820 0 [T,F] h5 = true := rfl
private def h7 : HereWit := (DF 0)
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_820 0 [T,F,F] h7 = true := rfl
private def t8 : ShortTree := PF
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_820 0 T [T,F,F,F] t8 = true := rfl
private def h10 : HereWit := (DF 1)
private theorem h10_ok : checkHereWit certSigmaS10Tbl st_820 0 [T,F,F,T] h10 = true := rfl
private def t11 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_820 0 T [T,F,F,T,F] t11 = true := rfl
private def t12 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_820 0 T [T,F,F,T,T] t12 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_820 0 T [T,F,F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_820 0 T [T,F,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t13 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF) PF))) PF) PF))
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_820 0 T [T,F,T] t13 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t13
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_820 0 T [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t13_ok
private def t14 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 1544 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_820 0 T [T,T] t14 = true := rfl
private def t2 : ShortTree := SN (some h3) t4 t14
private theorem t2_ok : checkShortTree certSigmaS10Tbl st_820 0 T [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t14_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_820 0 T [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_820_ok : ∃ st mv, certSigmaS10Tbl.get 820 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_820) (mv := MF 0 T (LS (SW 1542 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_821 : SState := (SS [(SF [0] [] [F,F,T,T,F,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F] [F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F]] [F] [])] 0)
private def t16 : ShortTree := (PL 0 0)
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_821 0 T [F] t16 = true := rfl
private def h18 : HereWit := (HS (SW 1546 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h18_ok : checkHereWit certSigmaS10Tbl st_821 0 [T] h18 = true := rfl
private def h20 : HereWit := (DF 0)
private theorem h20_ok : checkHereWit certSigmaS10Tbl st_821 0 [T,F] h20 = true := rfl
private def h22 : HereWit := (DF 0)
private theorem h22_ok : checkHereWit certSigmaS10Tbl st_821 0 [T,F,F] h22 = true := rfl
private def t23 : ShortTree := PF
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_821 0 T [T,F,F,F] t23 = true := rfl
private def h25 : HereWit := (DF 0)
private theorem h25_ok : checkHereWit certSigmaS10Tbl st_821 0 [T,F,F,T] h25 = true := rfl
private def t26 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_821 0 T [T,F,F,T,F] t26 = true := rfl
private def t27 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_821 0 T [T,F,F,T,T] t27 = true := rfl
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_821 0 T [T,F,F,T] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def t21 : ShortTree := SN (some h22) t23 t24
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_821 0 T [T,F,F] t21 = true := checkShortTree_node_of h22_ok t23_ok t24_ok
private def t28 : ShortTree := (PL 0 0)
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_821 0 T [T,F,T] t28 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t28
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_821 0 T [T,F] t19 = true := checkShortTree_node_of h20_ok t21_ok t28_ok
private def t29 : ShortTree := (PL 0 0)
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_821 0 T [T,T] t29 = true := rfl
private def t17 : ShortTree := SN (some h18) t19 t29
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_821 0 T [T] t17 = true := checkShortTree_node_of h18_ok t19_ok t29_ok
private def t15 : ShortTree := SN none t16 t17
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_821 0 T [] t15 = true := checkShortTree_node_of rfl t16_ok t17_ok
private theorem st_821_ok : ∃ st mv, certSigmaS10Tbl.get 821 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_821) (mv := MF 0 T (LS (SW 1545 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t15) rfl (checkSigmaMove_freeze_of rfl rfl t15_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LS (SW 1547 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 822 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 T (LS (SW 1548 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 823 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 T (LS (SW 1549 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 824 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 T (LS (SW 1550 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 825 sl3 = true := rfl

private def st_826 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F]] [F] [])] 0)
private def t31 : ShortTree := (PR 0 0)
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_826 0 F [F] t31 = true := rfl
private def h33 : HereWit := (DF 0)
private theorem h33_ok : checkHereWit certSigmaS10Tbl st_826 0 [T] h33 = true := rfl
private def h35 : HereWit := (DF 0)
private theorem h35_ok : checkHereWit certSigmaS10Tbl st_826 0 [F,T] h35 = true := rfl
private def h37 : HereWit := (DF 0)
private theorem h37_ok : checkHereWit certSigmaS10Tbl st_826 0 [F,F,T] h37 = true := rfl
private def t38 : ShortTree := PF
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_826 0 F [F,F,F,T] t38 = true := rfl
private def h40 : HereWit := (HS (SW 1552 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h40_ok : checkHereWit certSigmaS10Tbl st_826 0 [T,F,F,T] h40 = true := rfl
private def t41 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_826 0 F [F,T,F,F,T] t41 = true := rfl
private def t42 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1553 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_826 0 F [T,T,F,F,T] t42 = true := rfl
private def t39 : ShortTree := SN (some h40) t41 t42
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_826 0 F [T,F,F,T] t39 = true := checkShortTree_node_of h40_ok t41_ok t42_ok
private def t36 : ShortTree := SN (some h37) t38 t39
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_826 0 F [F,F,T] t36 = true := checkShortTree_node_of h37_ok t38_ok t39_ok
private def t43 : ShortTree := (PR 0 0)
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_826 0 F [T,F,T] t43 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t43
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_826 0 F [F,T] t34 = true := checkShortTree_node_of h35_ok t36_ok t43_ok
private def t44 : ShortTree := (PR 0 0)
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_826 0 F [T,T] t44 = true := rfl
private def t32 : ShortTree := SN (some h33) t34 t44
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_826 0 F [T] t32 = true := checkShortTree_node_of h33_ok t34_ok t44_ok
private def t30 : ShortTree := SN none t31 t32
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_826 0 F [] t30 = true := checkShortTree_node_of rfl t31_ok t32_ok
private theorem st_826_ok : ∃ st mv, certSigmaS10Tbl.get 826 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_826) (mv := MF 0 F (LS (SW 1551 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t30) rfl (checkSigmaMove_freeze_of rfl rfl t30_ok)

private def st_827 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 0)
private def t46 : ShortTree := (PL 0 0)
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_827 0 T [F] t46 = true := rfl
private def h48 : HereWit := (DF 0)
private theorem h48_ok : checkHereWit certSigmaS10Tbl st_827 0 [T] h48 = true := rfl
private def h50 : HereWit := (HS (SW 1524 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h50_ok : checkHereWit certSigmaS10Tbl st_827 0 [T,F] h50 = true := rfl
private def h52 : HereWit := (DF 0)
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_827 0 [T,F,F] h52 = true := rfl
private def t53 : ShortTree := PF
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_827 0 T [T,F,F,F] t53 = true := rfl
private def h55 : HereWit := (DF 0)
private theorem h55_ok : checkHereWit certSigmaS10Tbl st_827 0 [T,F,F,T] h55 = true := rfl
private def t56 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1555 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_827 0 T [T,F,F,T,F] t56 = true := rfl
private def t57 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_827 0 T [T,F,F,T,T] t57 = true := rfl
private def t54 : ShortTree := SN (some h55) t56 t57
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_827 0 T [T,F,F,T] t54 = true := checkShortTree_node_of h55_ok t56_ok t57_ok
private def t51 : ShortTree := SN (some h52) t53 t54
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_827 0 T [T,F,F] t51 = true := checkShortTree_node_of h52_ok t53_ok t54_ok
private def t58 : ShortTree := (PL 0 0)
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_827 0 T [T,F,T] t58 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t58
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_827 0 T [T,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t58_ok
private def t59 : ShortTree := (PL 0 0)
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_827 0 T [T,T] t59 = true := rfl
private def t47 : ShortTree := SN (some h48) t49 t59
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_827 0 T [T] t47 = true := checkShortTree_node_of h48_ok t49_ok t59_ok
private def t45 : ShortTree := SN none t46 t47
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_827 0 T [] t45 = true := checkShortTree_node_of rfl t46_ok t47_ok
private theorem st_827_ok : ∃ st mv, certSigmaS10Tbl.get 827 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_827) (mv := MF 0 T (LS (SW 1554 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t45) rfl (checkSigmaMove_freeze_of rfl rfl t45_ok)

private def st_828 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 0)
private def t61 : ShortTree := (PL 0 0)
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_828 0 T [F] t61 = true := rfl
private def h63 : HereWit := (HS (SW 1557 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h63_ok : checkHereWit certSigmaS10Tbl st_828 0 [T] h63 = true := rfl
private def h65 : HereWit := (DF 0)
private theorem h65_ok : checkHereWit certSigmaS10Tbl st_828 0 [T,F] h65 = true := rfl
private def h67 : HereWit := (DF 0)
private theorem h67_ok : checkHereWit certSigmaS10Tbl st_828 0 [T,F,F] h67 = true := rfl
private def t68 : ShortTree := PF
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_828 0 T [T,F,F,F] t68 = true := rfl
private def h70 : HereWit := (DF 0)
private theorem h70_ok : checkHereWit certSigmaS10Tbl st_828 0 [T,F,F,T] h70 = true := rfl
private def t71 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1558 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_828 0 T [T,F,F,T,F] t71 = true := rfl
private def t72 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_828 0 T [T,F,F,T,T] t72 = true := rfl
private def t69 : ShortTree := SN (some h70) t71 t72
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_828 0 T [T,F,F,T] t69 = true := checkShortTree_node_of h70_ok t71_ok t72_ok
private def t66 : ShortTree := SN (some h67) t68 t69
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_828 0 T [T,F,F] t66 = true := checkShortTree_node_of h67_ok t68_ok t69_ok
private def t73 : ShortTree := (PL 0 0)
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_828 0 T [T,F,T] t73 = true := rfl
private def t64 : ShortTree := SN (some h65) t66 t73
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_828 0 T [T,F] t64 = true := checkShortTree_node_of h65_ok t66_ok t73_ok
private def t74 : ShortTree := (PL 0 0)
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_828 0 T [T,T] t74 = true := rfl
private def t62 : ShortTree := SN (some h63) t64 t74
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_828 0 T [T] t62 = true := checkShortTree_node_of h63_ok t64_ok t74_ok
private def t60 : ShortTree := SN none t61 t62
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_828 0 T [] t60 = true := checkShortTree_node_of rfl t61_ok t62_ok
private theorem st_828_ok : ∃ st mv, certSigmaS10Tbl.get 828 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_828) (mv := MF 0 T (LS (SW 1556 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t60) rfl (checkSigmaMove_freeze_of rfl rfl t60_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LS (SW 1559 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 829 sl4 = true := rfl

private def st_830 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F]] [F] [])] 0)
private def h77 : HereWit := (DF 0)
private theorem h77_ok : checkHereWit certSigmaS10Tbl st_830 0 [F] h77 = true := rfl
private def t78 : ShortTree := (PR 0 0)
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_830 0 F [F,F] t78 = true := rfl
private def h80 : HereWit := (DF 0)
private theorem h80_ok : checkHereWit certSigmaS10Tbl st_830 0 [T,F] h80 = true := rfl
private def t81 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1529 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1540 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF))) (PR 0 0)) PF))) PF)
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_830 0 F [F,T,F] t81 = true := rfl
private def t82 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1561 2 1 0 0 [5,1,7,6,2,0,4,3]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_830 0 F [T,T,F] t82 = true := rfl
private def t79 : ShortTree := SN (some h80) t81 t82
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_830 0 F [T,F] t79 = true := checkShortTree_node_of h80_ok t81_ok t82_ok
private def t76 : ShortTree := SN (some h77) t78 t79
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_830 0 F [F] t76 = true := checkShortTree_node_of h77_ok t78_ok t79_ok
private def t83 : ShortTree := (PR 0 0)
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_830 0 F [T] t83 = true := rfl
private def t75 : ShortTree := SN none t76 t83
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_830 0 F [] t75 = true := checkShortTree_node_of rfl t76_ok t83_ok
private theorem st_830_ok : ∃ st mv, certSigmaS10Tbl.get 830 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_830) (mv := MF 0 F (LS (SW 1560 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t75) rfl (checkSigmaMove_freeze_of rfl rfl t75_ok)

private def st_831 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F]] [F] [])] 0)
private def t85 : ShortTree := (PL 0 0)
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_831 0 T [F] t85 = true := rfl
private def h87 : HereWit := (DF 0)
private theorem h87_ok : checkHereWit certSigmaS10Tbl st_831 0 [T] h87 = true := rfl
private def t88 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1563 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SL (DF 0)) PF)) PF) PF))) PF) PF)))
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_831 0 T [T,F] t88 = true := rfl
private def h90 : HereWit := (DF 0)
private theorem h90_ok : checkHereWit certSigmaS10Tbl st_831 0 [T,T] h90 = true := rfl
private def t91 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1564 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1565 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) (PL 0 0)) (PL 0 0))) PF)
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_831 0 T [T,T,F] t91 = true := rfl
private def t92 : ShortTree := PF
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_831 0 T [T,T,T] t92 = true := rfl
private def t89 : ShortTree := SN (some h90) t91 t92
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_831 0 T [T,T] t89 = true := checkShortTree_node_of h90_ok t91_ok t92_ok
private def t86 : ShortTree := SN (some h87) t88 t89
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_831 0 T [T] t86 = true := checkShortTree_node_of h87_ok t88_ok t89_ok
private def t84 : ShortTree := SN none t85 t86
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_831 0 T [] t84 = true := checkShortTree_node_of rfl t85_ok t86_ok
private theorem st_831_ok : ∃ st mv, certSigmaS10Tbl.get 831 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_831) (mv := MF 0 T (LS (SW 1562 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t84) rfl (checkSigmaMove_freeze_of rfl rfl t84_ok)

private def st_832 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F]] [F] [])] 0)
private def h95 : HereWit := (DF 0)
private theorem h95_ok : checkHereWit certSigmaS10Tbl st_832 0 [F] h95 = true := rfl
private def t96 : ShortTree := (PR 0 0)
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_832 0 F [F,F] t96 = true := rfl
private def h98 : HereWit := (DF 0)
private theorem h98_ok : checkHereWit certSigmaS10Tbl st_832 0 [T,F] h98 = true := rfl
private def t99 : ShortTree := (PR 0 0)
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_832 0 F [F,T,F] t99 = true := rfl
private def h101 : HereWit := (DF 0)
private theorem h101_ok : checkHereWit certSigmaS10Tbl st_832 0 [T,T,F] h101 = true := rfl
private def t102 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1555 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_832 0 F [F,T,T,F] t102 = true := rfl
private def t103 : ShortTree := PF
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_832 0 F [T,T,T,F] t103 = true := rfl
private def t100 : ShortTree := SN (some h101) t102 t103
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_832 0 F [T,T,F] t100 = true := checkShortTree_node_of h101_ok t102_ok t103_ok
private def t97 : ShortTree := SN (some h98) t99 t100
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_832 0 F [T,F] t97 = true := checkShortTree_node_of h98_ok t99_ok t100_ok
private def t94 : ShortTree := SN (some h95) t96 t97
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_832 0 F [F] t94 = true := checkShortTree_node_of h95_ok t96_ok t97_ok
private def t104 : ShortTree := (PR 0 0)
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_832 0 F [T] t104 = true := rfl
private def t93 : ShortTree := SN none t94 t104
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_832 0 F [] t93 = true := checkShortTree_node_of rfl t94_ok t104_ok
private theorem st_832_ok : ∃ st mv, certSigmaS10Tbl.get 832 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_832) (mv := MF 0 F (LS (SW 1566 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t93) rfl (checkSigmaMove_freeze_of rfl rfl t93_ok)

private def st_833 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 0)
private def t106 : ShortTree := (PR 0 0)
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_833 0 F [F] t106 = true := rfl
private def h108 : HereWit := (DF 0)
private theorem h108_ok : checkHereWit certSigmaS10Tbl st_833 0 [T] h108 = true := rfl
private def t109 : ShortTree := (PR 0 0)
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_833 0 F [F,T] t109 = true := rfl
private def h111 : HereWit := (DF 0)
private theorem h111_ok : checkHereWit certSigmaS10Tbl st_833 0 [T,T] h111 = true := rfl
private def h113 : HereWit := (DF 0)
private theorem h113_ok : checkHereWit certSigmaS10Tbl st_833 0 [F,T,T] h113 = true := rfl
private def h115 : HereWit := (DF 0)
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_833 0 [F,F,T,T] h115 = true := rfl
private def t116 : ShortTree := PF
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_833 0 F [F,F,F,T,T] t116 = true := rfl
private def t117 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1568 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_833 0 F [T,F,F,T,T] t117 = true := rfl
private def t114 : ShortTree := SN (some h115) t116 t117
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_833 0 F [F,F,T,T] t114 = true := checkShortTree_node_of h115_ok t116_ok t117_ok
private def t118 : ShortTree := (PR 0 0)
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_833 0 F [T,F,T,T] t118 = true := rfl
private def t112 : ShortTree := SN (some h113) t114 t118
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_833 0 F [F,T,T] t112 = true := checkShortTree_node_of h113_ok t114_ok t118_ok
private def t119 : ShortTree := PF
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_833 0 F [T,T,T] t119 = true := rfl
private def t110 : ShortTree := SN (some h111) t112 t119
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_833 0 F [T,T] t110 = true := checkShortTree_node_of h111_ok t112_ok t119_ok
private def t107 : ShortTree := SN (some h108) t109 t110
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_833 0 F [T] t107 = true := checkShortTree_node_of h108_ok t109_ok t110_ok
private def t105 : ShortTree := SN none t106 t107
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_833 0 F [] t105 = true := checkShortTree_node_of rfl t106_ok t107_ok
private theorem st_833_ok : ∃ st mv, certSigmaS10Tbl.get 833 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_833) (mv := MF 0 F (LS (SW 1567 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t105) rfl (checkSigmaMove_freeze_of rfl rfl t105_ok)

private def st_834 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 0)
private def h122 : HereWit := (DF 0)
private theorem h122_ok : checkHereWit certSigmaS10Tbl st_834 0 [F] h122 = true := rfl
private def t123 : ShortTree := (PR 0 0)
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_834 0 F [F,F] t123 = true := rfl
private def h125 : HereWit := (DF 0)
private theorem h125_ok : checkHereWit certSigmaS10Tbl st_834 0 [T,F] h125 = true := rfl
private def t126 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1541 1 2 0 0 [0,2,3,4,1,5,6,7])))) PF))) (PR 0 0)) PF))) PF)
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_834 0 F [F,T,F] t126 = true := rfl
private def t127 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1561 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_834 0 F [T,T,F] t127 = true := rfl
private def t124 : ShortTree := SN (some h125) t126 t127
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_834 0 F [T,F] t124 = true := checkShortTree_node_of h125_ok t126_ok t127_ok
private def t121 : ShortTree := SN (some h122) t123 t124
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_834 0 F [F] t121 = true := checkShortTree_node_of h122_ok t123_ok t124_ok
private def t128 : ShortTree := (PR 0 0)
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_834 0 F [T] t128 = true := rfl
private def t120 : ShortTree := SN none t121 t128
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_834 0 F [] t120 = true := checkShortTree_node_of rfl t121_ok t128_ok
private theorem st_834_ok : ∃ st mv, certSigmaS10Tbl.get 834 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_834) (mv := MF 0 F (LS (SW 1569 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t120) rfl (checkSigmaMove_freeze_of rfl rfl t120_ok)

private def st_835 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 0)
private def t129 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1571 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_835 0 F [] t129 = true := rfl
private theorem st_835_ok : ∃ st mv, certSigmaS10Tbl.get 835 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_835) (mv := MF 0 F (LS (SW 1570 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t129) rfl (checkSigmaMove_freeze_of rfl rfl t129_ok)

private def st_836 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 0)
private def t131 : ShortTree := (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1530 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF) (PR 0 0)))
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_836 0 F [F] t131 = true := rfl
private def t132 : ShortTree := (PR 0 0)
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_836 0 F [T] t132 = true := rfl
private def t130 : ShortTree := SN none t131 t132
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_836 0 F [] t130 = true := checkShortTree_node_of rfl t131_ok t132_ok
private theorem st_836_ok : ∃ st mv, certSigmaS10Tbl.get 836 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_836) (mv := MF 0 F (LS (SW 1572 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t130) rfl (checkSigmaMove_freeze_of rfl rfl t130_ok)

private def st_837 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 0)
private def t134 : ShortTree := (PL 0 0)
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_837 0 T [F] t134 = true := rfl
private def h136 : HereWit := (DF 0)
private theorem h136_ok : checkHereWit certSigmaS10Tbl st_837 0 [T] h136 = true := rfl
private def t137 : ShortTree := (PL 0 0)
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_837 0 T [T,F] t137 = true := rfl
private def h139 : HereWit := (DF 0)
private theorem h139_ok : checkHereWit certSigmaS10Tbl st_837 0 [T,T] h139 = true := rfl
private def t140 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1574 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1575 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) PF))) (PL 0 0)) (PL 0 0))) PF)
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_837 0 T [T,T,F] t140 = true := rfl
private def t141 : ShortTree := PF
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_837 0 T [T,T,T] t141 = true := rfl
private def t138 : ShortTree := SN (some h139) t140 t141
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_837 0 T [T,T] t138 = true := checkShortTree_node_of h139_ok t140_ok t141_ok
private def t135 : ShortTree := SN (some h136) t137 t138
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_837 0 T [T] t135 = true := checkShortTree_node_of h136_ok t137_ok t138_ok
private def t133 : ShortTree := SN none t134 t135
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_837 0 T [] t133 = true := checkShortTree_node_of rfl t134_ok t135_ok
private theorem st_837_ok : ∃ st mv, certSigmaS10Tbl.get 837 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_837) (mv := MF 0 T (LS (SW 1573 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t133) rfl (checkSigmaMove_freeze_of rfl rfl t133_ok)

private def st_838 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F] [F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F]] [F] [])] 0)
private def h144 : HereWit := (DF 0)
private theorem h144_ok : checkHereWit certSigmaS10Tbl st_838 0 [F] h144 = true := rfl
private def t145 : ShortTree := (PR 0 0)
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_838 0 F [F,F] t145 = true := rfl
private def h147 : HereWit := (DF 0)
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_838 0 [T,F] h147 = true := rfl
private def t148 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 1537 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_838 0 F [F,T,F] t148 = true := rfl
private def h150 : HereWit := (HS (SW 1543 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_838 0 [T,T,F] h150 = true := rfl
private def h152 : HereWit := (HS (SW 1546 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h152_ok : checkHereWit certSigmaS10Tbl st_838 0 [F,T,T,F] h152 = true := rfl
private def t153 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1557 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_838 0 F [F,F,T,T,F] t153 = true := rfl
private def t154 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 1 1))) PF) PF)
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_838 0 F [T,F,T,T,F] t154 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t154
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_838 0 F [F,T,T,F] t151 = true := checkShortTree_node_of h152_ok t153_ok t154_ok
private def t155 : ShortTree := PF
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_838 0 F [T,T,T,F] t155 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t155
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_838 0 F [T,T,F] t149 = true := checkShortTree_node_of h150_ok t151_ok t155_ok
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_838 0 F [T,F] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t143 : ShortTree := SN (some h144) t145 t146
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_838 0 F [F] t143 = true := checkShortTree_node_of h144_ok t145_ok t146_ok
private def t156 : ShortTree := (PR 1 1)
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_838 0 F [T] t156 = true := rfl
private def t142 : ShortTree := SN none t143 t156
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_838 0 F [] t142 = true := checkShortTree_node_of rfl t143_ok t156_ok
private theorem st_838_ok : ∃ st mv, certSigmaS10Tbl.get 838 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_838) (mv := MF 0 F (LS (SW 1576 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t142) rfl (checkSigmaMove_freeze_of rfl rfl t142_ok)

private def st_839 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F] [F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F]] [F] [])] 0)
private def t158 : ShortTree := (PR 0 0)
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_839 0 F [F] t158 = true := rfl
private def h160 : HereWit := (DF 0)
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_839 0 [T] h160 = true := rfl
private def t161 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (HS (SW 1578 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_839 0 F [F,T] t161 = true := rfl
private def h163 : HereWit := (HS (SW 1579 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h163_ok : checkHereWit certSigmaS10Tbl st_839 0 [T,T] h163 = true := rfl
private def h165 : HereWit := (HS (SW 1580 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h165_ok : checkHereWit certSigmaS10Tbl st_839 0 [F,T,T] h165 = true := rfl
private def h167 : HereWit := (DF 0)
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_839 0 [F,F,T,T] h167 = true := rfl
private def t168 : ShortTree := PF
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_839 0 F [F,F,F,T,T] t168 = true := rfl
private def h170 : HereWit := (DF 0)
private theorem h170_ok : checkHereWit certSigmaS10Tbl st_839 0 [T,F,F,T,T] h170 = true := rfl
private def t171 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_839 0 F [F,T,F,F,T,T] t171 = true := rfl
private def t172 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1581 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 1)))) PF) PF)) PF)
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_839 0 F [T,T,F,F,T,T] t172 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t172
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_839 0 F [T,F,F,T,T] t169 = true := checkShortTree_node_of h170_ok t171_ok t172_ok
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_839 0 F [F,F,T,T] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def t173 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF))) PF) (PR 1 1))) PF) PF)
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_839 0 F [T,F,T,T] t173 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t173
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_839 0 F [F,T,T] t164 = true := checkShortTree_node_of h165_ok t166_ok t173_ok
private def t174 : ShortTree := PF
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_839 0 F [T,T,T] t174 = true := rfl
private def t162 : ShortTree := SN (some h163) t164 t174
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_839 0 F [T,T] t162 = true := checkShortTree_node_of h163_ok t164_ok t174_ok
private def t159 : ShortTree := SN (some h160) t161 t162
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_839 0 F [T] t159 = true := checkShortTree_node_of h160_ok t161_ok t162_ok
private def t157 : ShortTree := SN none t158 t159
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_839 0 F [] t157 = true := checkShortTree_node_of rfl t158_ok t159_ok
private theorem st_839_ok : ∃ st mv, certSigmaS10Tbl.get 839 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_839) (mv := MF 0 F (LS (SW 1577 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t157) rfl (checkSigmaMove_freeze_of rfl rfl t157_ok)

private def st_840 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F] [F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F] [F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F]] [F] [])] 0)
private def h177 : HereWit := (DF 0)
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_840 0 [F] h177 = true := rfl
private def t178 : ShortTree := (PR 0 0)
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_840 0 F [F,F] t178 = true := rfl
private def h180 : HereWit := (DF 0)
private theorem h180_ok : checkHereWit certSigmaS10Tbl st_840 0 [T,F] h180 = true := rfl
private def t181 : ShortTree := (PR 0 0)
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_840 0 F [F,T,F] t181 = true := rfl
private def h183 : HereWit := (DF 0)
private theorem h183_ok : checkHereWit certSigmaS10Tbl st_840 0 [T,T,F] h183 = true := rfl
private def t184 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (HS (SW 1552 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_840 0 F [F,T,T,F] t184 = true := rfl
private def t185 : ShortTree := PF
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_840 0 F [T,T,T,F] t185 = true := rfl
private def t182 : ShortTree := SN (some h183) t184 t185
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_840 0 F [T,T,F] t182 = true := checkShortTree_node_of h183_ok t184_ok t185_ok
private def t179 : ShortTree := SN (some h180) t181 t182
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_840 0 F [T,F] t179 = true := checkShortTree_node_of h180_ok t181_ok t182_ok
private def t176 : ShortTree := SN (some h177) t178 t179
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_840 0 F [F] t176 = true := checkShortTree_node_of h177_ok t178_ok t179_ok
private def t186 : ShortTree := (PR 0 0)
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_840 0 F [T] t186 = true := rfl
private def t175 : ShortTree := SN none t176 t186
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_840 0 F [] t175 = true := checkShortTree_node_of rfl t176_ok t186_ok
private theorem st_840_ok : ∃ st mv, certSigmaS10Tbl.get 840 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_840) (mv := MF 0 F (LS (SW 1582 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t175) rfl (checkSigmaMove_freeze_of rfl rfl t175_ok)

private def st_841 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F]] [F] [])] 0)
private def t188 : ShortTree := (PL 0 0)
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_841 0 T [F] t188 = true := rfl
private def h190 : HereWit := (DF 0)
private theorem h190_ok : checkHereWit certSigmaS10Tbl st_841 0 [T] h190 = true := rfl
private def t191 : ShortTree := (PL 0 0)
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T,F] t191 = true := rfl
private def h193 : HereWit := (DF 0)
private theorem h193_ok : checkHereWit certSigmaS10Tbl st_841 0 [T,T] h193 = true := rfl
private def h195 : HereWit := (DF 0)
private theorem h195_ok : checkHereWit certSigmaS10Tbl st_841 0 [T,T,F] h195 = true := rfl
private def h197 : HereWit := (DF 0)
private theorem h197_ok : checkHereWit certSigmaS10Tbl st_841 0 [T,T,F,F] h197 = true := rfl
private def t198 : ShortTree := PF
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T,T,F,F,F] t198 = true := rfl
private def h200 : HereWit := (DF 0)
private theorem h200_ok : checkHereWit certSigmaS10Tbl st_841 0 [T,T,F,F,T] h200 = true := rfl
private def t201 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1584 2 1 0 0 [5,1,7,6,2,0,4,3]))))) PF) PF)))
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T,T,F,F,T,F] t201 = true := rfl
private def t202 : ShortTree := (SN (some (HS (SW 1585 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T,T,F,F,T,T] t202 = true := rfl
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T,T,F,F,T] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t196 : ShortTree := SN (some h197) t198 t199
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T,T,F,F] t196 = true := checkShortTree_node_of h197_ok t198_ok t199_ok
private def t203 : ShortTree := PF
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T,T,F,T] t203 = true := rfl
private def t194 : ShortTree := SN (some h195) t196 t203
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T,T,F] t194 = true := checkShortTree_node_of h195_ok t196_ok t203_ok
private def t204 : ShortTree := PF
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T,T,T] t204 = true := rfl
private def t192 : ShortTree := SN (some h193) t194 t204
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T,T] t192 = true := checkShortTree_node_of h193_ok t194_ok t204_ok
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_841 0 T [T] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t187 : ShortTree := SN none t188 t189
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_841 0 T [] t187 = true := checkShortTree_node_of rfl t188_ok t189_ok
private theorem st_841_ok : ∃ st mv, certSigmaS10Tbl.get 841 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_841) (mv := MF 0 T (LS (SW 1583 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t187) rfl (checkSigmaMove_freeze_of rfl rfl t187_ok)

private def st_842 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F]] [F] [])] 0)
private def t206 : ShortTree := (PL 0 0)
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_842 0 T [F] t206 = true := rfl
private def h208 : HereWit := (DF 0)
private theorem h208_ok : checkHereWit certSigmaS10Tbl st_842 0 [T] h208 = true := rfl
private def t209 : ShortTree := (PL 0 0)
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_842 0 T [T,F] t209 = true := rfl
private def h211 : HereWit := (DF 0)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_842 0 [T,T] h211 = true := rfl
private def h213 : HereWit := (HS (SW 1544 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h213_ok : checkHereWit certSigmaS10Tbl st_842 0 [T,T,F] h213 = true := rfl
private def h215 : HereWit := (DF 0)
private theorem h215_ok : checkHereWit certSigmaS10Tbl st_842 0 [T,T,F,F] h215 = true := rfl
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_842 0 T [T,T,F,F,F] t216 = true := rfl
private def t217 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1571 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_842 0 T [T,T,F,F,T] t217 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t217
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_842 0 T [T,T,F,F] t214 = true := checkShortTree_node_of h215_ok t216_ok t217_ok
private def t218 : ShortTree := PF
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_842 0 T [T,T,F,T] t218 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t218
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_842 0 T [T,T,F] t212 = true := checkShortTree_node_of h213_ok t214_ok t218_ok
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_842 0 T [T,T,T] t219 = true := rfl
private def t210 : ShortTree := SN (some h211) t212 t219
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_842 0 T [T,T] t210 = true := checkShortTree_node_of h211_ok t212_ok t219_ok
private def t207 : ShortTree := SN (some h208) t209 t210
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_842 0 T [T] t207 = true := checkShortTree_node_of h208_ok t209_ok t210_ok
private def t205 : ShortTree := SN none t206 t207
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_842 0 T [] t205 = true := checkShortTree_node_of rfl t206_ok t207_ok
private theorem st_842_ok : ∃ st mv, certSigmaS10Tbl.get 842 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_842) (mv := MF 0 T (LS (SW 1586 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t205) rfl (checkSigmaMove_freeze_of rfl rfl t205_ok)

private def st_843 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 0)
private def t221 : ShortTree := (PL 0 0)
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_843 0 T [F] t221 = true := rfl
private def h223 : HereWit := (DF 0)
private theorem h223_ok : checkHereWit certSigmaS10Tbl st_843 0 [T] h223 = true := rfl
private def t224 : ShortTree := (PL 0 0)
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_843 0 T [T,F] t224 = true := rfl
private def h226 : HereWit := (HS (SW 1588 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h226_ok : checkHereWit certSigmaS10Tbl st_843 0 [T,T] h226 = true := rfl
private def h228 : HereWit := (DF 0)
private theorem h228_ok : checkHereWit certSigmaS10Tbl st_843 0 [T,T,F] h228 = true := rfl
private def h230 : HereWit := (DF 0)
private theorem h230_ok : checkHereWit certSigmaS10Tbl st_843 0 [T,T,F,F] h230 = true := rfl
private def t231 : ShortTree := PF
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_843 0 T [T,T,F,F,F] t231 = true := rfl
private def t232 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1589 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_843 0 T [T,T,F,F,T] t232 = true := rfl
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_843 0 T [T,T,F,F] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def t233 : ShortTree := PF
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_843 0 T [T,T,F,T] t233 = true := rfl
private def t227 : ShortTree := SN (some h228) t229 t233
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_843 0 T [T,T,F] t227 = true := checkShortTree_node_of h228_ok t229_ok t233_ok
private def t234 : ShortTree := PF
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_843 0 T [T,T,T] t234 = true := rfl
private def t225 : ShortTree := SN (some h226) t227 t234
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_843 0 T [T,T] t225 = true := checkShortTree_node_of h226_ok t227_ok t234_ok
private def t222 : ShortTree := SN (some h223) t224 t225
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_843 0 T [T] t222 = true := checkShortTree_node_of h223_ok t224_ok t225_ok
private def t220 : ShortTree := SN none t221 t222
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_843 0 T [] t220 = true := checkShortTree_node_of rfl t221_ok t222_ok
private theorem st_843_ok : ∃ st mv, certSigmaS10Tbl.get 843 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_843) (mv := MF 0 T (LS (SW 1587 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t220) rfl (checkSigmaMove_freeze_of rfl rfl t220_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LS (SW 1590 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (PL 0 0))) PF) PF))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 844 sl5 = true := rfl

private def st_845 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 0)
private def t235 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1592 2 1 0 0 [5,1,7,6,2,0,4,3]))))) PF) PF))) (PL 0 0))) PF) PF)))
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_845 0 T [] t235 = true := rfl
private theorem st_845_ok : ∃ st mv, certSigmaS10Tbl.get 845 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_845) (mv := MF 0 T (LS (SW 1591 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t235) rfl (checkSigmaMove_freeze_of rfl rfl t235_ok)

private def st_846 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 0)
private def t236 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (SN (some (HS (SW 1594 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF))) (PR 0 0)) (PR 0 0)))
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_846 0 F [] t236 = true := rfl
private theorem st_846_ok : ∃ st mv, certSigmaS10Tbl.get 846 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_846) (mv := MF 0 F (LS (SW 1593 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t236) rfl (checkSigmaMove_freeze_of rfl rfl t236_ok)

private def st_847 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F]] [F] [])] 0)
private def h239 : HereWit := (DF 0)
private theorem h239_ok : checkHereWit certSigmaS10Tbl st_847 0 [F] h239 = true := rfl
private def t240 : ShortTree := (PL 0 0)
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_847 0 T [F,F] t240 = true := rfl
private def h242 : HereWit := (DF 1)
private theorem h242_ok : checkHereWit certSigmaS10Tbl st_847 0 [F,T] h242 = true := rfl
private def t243 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1564 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1574 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_847 0 T [F,T,F] t243 = true := rfl
private def t244 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_847 0 T [F,T,T] t244 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t244
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_847 0 T [F,T] t241 = true := checkShortTree_node_of h242_ok t243_ok t244_ok
private def t238 : ShortTree := SN (some h239) t240 t241
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_847 0 T [F] t238 = true := checkShortTree_node_of h239_ok t240_ok t241_ok
private def t245 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (HS (SW 1594 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) PF)) PF) PF))) PF) PF))
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_847 0 T [T] t245 = true := rfl
private def t237 : ShortTree := SN none t238 t245
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_847 0 T [] t237 = true := checkShortTree_node_of rfl t238_ok t245_ok
private theorem st_847_ok : ∃ st mv, certSigmaS10Tbl.get 847 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_847) (mv := MF 0 T (LS (SW 1595 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t237) rfl (checkSigmaMove_freeze_of rfl rfl t237_ok)

private def st_848 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F]] [F] [])] 0)
private def h248 : HereWit := (DF 0)
private theorem h248_ok : checkHereWit certSigmaS10Tbl st_848 0 [F] h248 = true := rfl
private def t249 : ShortTree := (PL 0 0)
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_848 0 T [F,F] t249 = true := rfl
private def h251 : HereWit := (DF 0)
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_848 0 [F,T] h251 = true := rfl
private def t252 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1597 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1598 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) PF)))
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_848 0 T [F,T,F] t252 = true := rfl
private def t253 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_848 0 T [F,T,T] t253 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_848 0 T [F,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t247 : ShortTree := SN (some h248) t249 t250
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_848 0 T [F] t247 = true := checkShortTree_node_of h248_ok t249_ok t250_ok
private def t254 : ShortTree := (PL 0 0)
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_848 0 T [T] t254 = true := rfl
private def t246 : ShortTree := SN none t247 t254
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_848 0 T [] t246 = true := checkShortTree_node_of rfl t247_ok t254_ok
private theorem st_848_ok : ∃ st mv, certSigmaS10Tbl.get 848 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_848) (mv := MF 0 T (LS (SW 1596 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t246) rfl (checkSigmaMove_freeze_of rfl rfl t246_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LS (SW 1599 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 849 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 T (LS (SW 1600 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 850 sl7 = true := rfl

private def st_851 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] [])] 0)
private def t255 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1575 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0))
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_851 0 T [] t255 = true := rfl
private theorem st_851_ok : ∃ st mv, certSigmaS10Tbl.get 851 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_851) (mv := MF 0 T (LS (SW 1601 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t255) rfl (checkSigmaMove_freeze_of rfl rfl t255_ok)

private def st_852 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 0)
private def t257 : ShortTree := (PR 0 0)
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_852 0 F [F] t257 = true := rfl
private def h259 : HereWit := (DF 0)
private theorem h259_ok : checkHereWit certSigmaS10Tbl st_852 0 [T] h259 = true := rfl
private def h261 : HereWit := (HS (SW 1578 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h261_ok : checkHereWit certSigmaS10Tbl st_852 0 [F,T] h261 = true := rfl
private def h263 : HereWit := (DF 0)
private theorem h263_ok : checkHereWit certSigmaS10Tbl st_852 0 [F,F,T] h263 = true := rfl
private def t264 : ShortTree := PF
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_852 0 F [F,F,F,T] t264 = true := rfl
private def h266 : HereWit := (DF 0)
private theorem h266_ok : checkHereWit certSigmaS10Tbl st_852 0 [T,F,F,T] h266 = true := rfl
private def t267 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_852 0 F [F,T,F,F,T] t267 = true := rfl
private def t268 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1603 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_852 0 F [T,T,F,F,T] t268 = true := rfl
private def t265 : ShortTree := SN (some h266) t267 t268
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_852 0 F [T,F,F,T] t265 = true := checkShortTree_node_of h266_ok t267_ok t268_ok
private def t262 : ShortTree := SN (some h263) t264 t265
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_852 0 F [F,F,T] t262 = true := checkShortTree_node_of h263_ok t264_ok t265_ok
private def t269 : ShortTree := (PR 0 0)
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_852 0 F [T,F,T] t269 = true := rfl
private def t260 : ShortTree := SN (some h261) t262 t269
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_852 0 F [F,T] t260 = true := checkShortTree_node_of h261_ok t262_ok t269_ok
private def t270 : ShortTree := (PR 0 0)
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_852 0 F [T,T] t270 = true := rfl
private def t258 : ShortTree := SN (some h259) t260 t270
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_852 0 F [T] t258 = true := checkShortTree_node_of h259_ok t260_ok t270_ok
private def t256 : ShortTree := SN none t257 t258
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_852 0 F [] t256 = true := checkShortTree_node_of rfl t257_ok t258_ok
private theorem st_852_ok : ∃ st mv, certSigmaS10Tbl.get 852 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_852) (mv := MF 0 F (LS (SW 1602 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t256) rfl (checkSigmaMove_freeze_of rfl rfl t256_ok)

private def st_853 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 0)
private def h273 : HereWit := (DF 0)
private theorem h273_ok : checkHereWit certSigmaS10Tbl st_853 0 [F] h273 = true := rfl
private def t274 : ShortTree := (PR 0 0)
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_853 0 F [F,F] t274 = true := rfl
private def h276 : HereWit := (DF 0)
private theorem h276_ok : checkHereWit certSigmaS10Tbl st_853 0 [T,F] h276 = true := rfl
private def t277 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_853 0 F [F,T,F] t277 = true := rfl
private def t278 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1563 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_853 0 F [T,T,F] t278 = true := rfl
private def t275 : ShortTree := SN (some h276) t277 t278
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_853 0 F [T,F] t275 = true := checkShortTree_node_of h276_ok t277_ok t278_ok
private def t272 : ShortTree := SN (some h273) t274 t275
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_853 0 F [F] t272 = true := checkShortTree_node_of h273_ok t274_ok t275_ok
private def t279 : ShortTree := (PR 0 0)
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_853 0 F [T] t279 = true := rfl
private def t271 : ShortTree := SN none t272 t279
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_853 0 F [] t271 = true := checkShortTree_node_of rfl t272_ok t279_ok
private theorem st_853_ok : ∃ st mv, certSigmaS10Tbl.get 853 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_853) (mv := MF 0 F (LS (SW 1604 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t271) rfl (checkSigmaMove_freeze_of rfl rfl t271_ok)

private def st_854 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 0)
private def t281 : ShortTree := (PR 0 0)
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_854 0 F [F] t281 = true := rfl
private def h283 : HereWit := (DF 0)
private theorem h283_ok : checkHereWit certSigmaS10Tbl st_854 0 [T] h283 = true := rfl
private def t284 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_854 0 F [F,T] t284 = true := rfl
private def t285 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1606 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1607 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_854 0 F [T,T] t285 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_854 0 F [T] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t280 : ShortTree := SN none t281 t282
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_854 0 F [] t280 = true := checkShortTree_node_of rfl t281_ok t282_ok
private theorem st_854_ok : ∃ st mv, certSigmaS10Tbl.get 854 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_854) (mv := MF 0 F (LS (SW 1605 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t280) rfl (checkSigmaMove_freeze_of rfl rfl t280_ok)

private def st_855 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F]] [F] [])] 0)
private def t286 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1538 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_855 0 T [] t286 = true := rfl
private theorem st_855_ok : ∃ st mv, certSigmaS10Tbl.get 855 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_855) (mv := MF 0 T (LS (SW 1608 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t286) rfl (checkSigmaMove_freeze_of rfl rfl t286_ok)

private def st_856 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F]] [F] [])] 0)
private def t287 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1603 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_856 0 T [] t287 = true := rfl
private theorem st_856_ok : ∃ st mv, certSigmaS10Tbl.get 856 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_856) (mv := MF 0 T (LS (SW 1609 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t287) rfl (checkSigmaMove_freeze_of rfl rfl t287_ok)

private def st_857 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 0)
private def t288 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1553 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_857 0 T [] t288 = true := rfl
private theorem st_857_ok : ∃ st mv, certSigmaS10Tbl.get 857 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_857) (mv := MF 0 T (LS (SW 1610 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t288) rfl (checkSigmaMove_freeze_of rfl rfl t288_ok)

private def st_858 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 0)
private def t289 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 1612 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_858 0 T [] t289 = true := rfl
private theorem st_858_ok : ∃ st mv, certSigmaS10Tbl.get 858 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_858) (mv := MF 0 T (LS (SW 1611 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t289) rfl (checkSigmaMove_freeze_of rfl rfl t289_ok)

private def st_859 : SState := (SS [(SF [0] [] [F,T,T,F] [F,T,T]),(SF [0,0] [[F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F] [F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F] [F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F]] [F] [])] 0)
private def h292 : HereWit := (DF 0)
private theorem h292_ok : checkHereWit certSigmaS10Tbl st_859 0 [F] h292 = true := rfl
private def t293 : ShortTree := (PL 0 0)
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_859 0 T [F,F] t293 = true := rfl
private def h295 : HereWit := (HS (SW 1579 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h295_ok : checkHereWit certSigmaS10Tbl st_859 0 [F,T] h295 = true := rfl
private def h297 : HereWit := (HS (SW 1526 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h297_ok : checkHereWit certSigmaS10Tbl st_859 0 [F,T,F] h297 = true := rfl
private def h299 : HereWit := (DF 0)
private theorem h299_ok : checkHereWit certSigmaS10Tbl st_859 0 [F,T,F,F] h299 = true := rfl
private def t300 : ShortTree := PF
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_859 0 T [F,T,F,F,F] t300 = true := rfl
private def t301 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_859 0 T [F,T,F,F,T] t301 = true := rfl
private def t298 : ShortTree := SN (some h299) t300 t301
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_859 0 T [F,T,F,F] t298 = true := checkShortTree_node_of h299_ok t300_ok t301_ok
private def t302 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF))
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_859 0 T [F,T,F,T] t302 = true := rfl
private def t296 : ShortTree := SN (some h297) t298 t302
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_859 0 T [F,T,F] t296 = true := checkShortTree_node_of h297_ok t298_ok t302_ok
private def t303 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 1588 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_859 0 T [F,T,T] t303 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t303
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_859 0 T [F,T] t294 = true := checkShortTree_node_of h295_ok t296_ok t303_ok
private def t291 : ShortTree := SN (some h292) t293 t294
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_859 0 T [F] t291 = true := checkShortTree_node_of h292_ok t293_ok t294_ok
private def t304 : ShortTree := (PL 0 0)
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_859 0 T [T] t304 = true := rfl
private def t290 : ShortTree := SN none t291 t304
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_859 0 T [] t290 = true := checkShortTree_node_of rfl t291_ok t304_ok
private theorem st_859_ok : ∃ st mv, certSigmaS10Tbl.get 859 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_859) (mv := MF 0 T (LS (SW 1613 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t290) rfl (checkSigmaMove_freeze_of rfl rfl t290_ok)

private def st_860 : SState := (SS [(SF [0] [] [F,F,T,T,F] [F,F,T,T]),(SF [0,0] [[F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F] [F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F] [F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F]] [F] [])] 0)
private def h307 : HereWit := (DF 0)
private theorem h307_ok : checkHereWit certSigmaS10Tbl st_860 0 [F] h307 = true := rfl
private def t308 : ShortTree := (PL 0 0)
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_860 0 T [F,F] t308 = true := rfl
private def h310 : HereWit := (HS (SW 1580 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h310_ok : checkHereWit certSigmaS10Tbl st_860 0 [F,T] h310 = true := rfl
private def h312 : HereWit := (DF 0)
private theorem h312_ok : checkHereWit certSigmaS10Tbl st_860 0 [F,T,F] h312 = true := rfl
private def h314 : HereWit := (DF 0)
private theorem h314_ok : checkHereWit certSigmaS10Tbl st_860 0 [F,T,F,F] h314 = true := rfl
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_860 0 T [F,T,F,F,F] t315 = true := rfl
private def t316 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_860 0 T [F,T,F,F,T] t316 = true := rfl
private def t313 : ShortTree := SN (some h314) t315 t316
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_860 0 T [F,T,F,F] t313 = true := checkShortTree_node_of h314_ok t315_ok t316_ok
private def t317 : ShortTree := (PL 0 0)
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_860 0 T [F,T,F,T] t317 = true := rfl
private def t311 : ShortTree := SN (some h312) t313 t317
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_860 0 T [F,T,F] t311 = true := checkShortTree_node_of h312_ok t313_ok t317_ok
private def t318 : ShortTree := (PL 0 0)
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_860 0 T [F,T,T] t318 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t318
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_860 0 T [F,T] t309 = true := checkShortTree_node_of h310_ok t311_ok t318_ok
private def t306 : ShortTree := SN (some h307) t308 t309
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_860 0 T [F] t306 = true := checkShortTree_node_of h307_ok t308_ok t309_ok
private def t319 : ShortTree := (PL 0 0)
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_860 0 T [T] t319 = true := rfl
private def t305 : ShortTree := SN none t306 t319
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_860 0 T [] t305 = true := checkShortTree_node_of rfl t306_ok t319_ok
private theorem st_860_ok : ∃ st mv, certSigmaS10Tbl.get 860 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_860) (mv := MF 0 T (LS (SW 1614 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t305) rfl (checkSigmaMove_freeze_of rfl rfl t305_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LS (SW 1615 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 861 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 0 T (LS (SW 1616 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 862 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 0 T (LS (SW 1617 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 863 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 T (LS (SW 1618 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 864 sl11 = true := rfl

private def st_865 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F]] [F] [])] 0)
private def h322 : HereWit := (DF 0)
private theorem h322_ok : checkHereWit certSigmaS10Tbl st_865 0 [F] h322 = true := rfl
private def t323 : ShortTree := (PL 0 0)
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F,F] t323 = true := rfl
private def h325 : HereWit := (DF 0)
private theorem h325_ok : checkHereWit certSigmaS10Tbl st_865 0 [F,T] h325 = true := rfl
private def h327 : HereWit := (DF 0)
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_865 0 [F,T,F] h327 = true := rfl
private def h329 : HereWit := (DF 0)
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_865 0 [F,T,F,F] h329 = true := rfl
private def t330 : ShortTree := PF
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F,T,F,F,F] t330 = true := rfl
private def h332 : HereWit := (HS (SW 1585 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h332_ok : checkHereWit certSigmaS10Tbl st_865 0 [F,T,F,F,T] h332 = true := rfl
private def t333 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1612 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F,T,F,F,T,F] t333 = true := rfl
private def t334 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F,T,F,F,T,T] t334 = true := rfl
private def t331 : ShortTree := SN (some h332) t333 t334
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F,T,F,F,T] t331 = true := checkShortTree_node_of h332_ok t333_ok t334_ok
private def t328 : ShortTree := SN (some h329) t330 t331
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F,T,F,F] t328 = true := checkShortTree_node_of h329_ok t330_ok t331_ok
private def t335 : ShortTree := (PL 0 0)
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F,T,F,T] t335 = true := rfl
private def t326 : ShortTree := SN (some h327) t328 t335
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F,T,F] t326 = true := checkShortTree_node_of h327_ok t328_ok t335_ok
private def t336 : ShortTree := (PL 0 0)
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F,T,T] t336 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t336
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F,T] t324 = true := checkShortTree_node_of h325_ok t326_ok t336_ok
private def t321 : ShortTree := SN (some h322) t323 t324
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_865 0 T [F] t321 = true := checkShortTree_node_of h322_ok t323_ok t324_ok
private def t337 : ShortTree := (PL 0 0)
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_865 0 T [T] t337 = true := rfl
private def t320 : ShortTree := SN none t321 t337
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_865 0 T [] t320 = true := checkShortTree_node_of rfl t321_ok t337_ok
private theorem st_865_ok : ∃ st mv, certSigmaS10Tbl.get 865 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_865) (mv := MF 0 T (LS (SW 1619 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t320) rfl (checkSigmaMove_freeze_of rfl rfl t320_ok)

private def st_866 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F]] [F] [])] 0)
private def h340 : HereWit := (DF 0)
private theorem h340_ok : checkHereWit certSigmaS10Tbl st_866 0 [F] h340 = true := rfl
private def t341 : ShortTree := (PL 0 0)
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F,F] t341 = true := rfl
private def h343 : HereWit := (DF 0)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_866 0 [F,T] h343 = true := rfl
private def h345 : HereWit := (HS (SW 1527 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h345_ok : checkHereWit certSigmaS10Tbl st_866 0 [F,T,F] h345 = true := rfl
private def h347 : HereWit := (DF 0)
private theorem h347_ok : checkHereWit certSigmaS10Tbl st_866 0 [F,T,F,F] h347 = true := rfl
private def t348 : ShortTree := PF
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F,T,F,F,F] t348 = true := rfl
private def h350 : HereWit := (DF 0)
private theorem h350_ok : checkHereWit certSigmaS10Tbl st_866 0 [F,T,F,F,T] h350 = true := rfl
private def t351 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1568 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F,T,F,F,T,F] t351 = true := rfl
private def t352 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F,T,F,F,T,T] t352 = true := rfl
private def t349 : ShortTree := SN (some h350) t351 t352
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F,T,F,F,T] t349 = true := checkShortTree_node_of h350_ok t351_ok t352_ok
private def t346 : ShortTree := SN (some h347) t348 t349
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F,T,F,F] t346 = true := checkShortTree_node_of h347_ok t348_ok t349_ok
private def t353 : ShortTree := (PL 0 0)
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F,T,F,T] t353 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t353
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F,T,F] t344 = true := checkShortTree_node_of h345_ok t346_ok t353_ok
private def t354 : ShortTree := (PL 0 0)
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F,T,T] t354 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t354
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F,T] t342 = true := checkShortTree_node_of h343_ok t344_ok t354_ok
private def t339 : ShortTree := SN (some h340) t341 t342
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_866 0 T [F] t339 = true := checkShortTree_node_of h340_ok t341_ok t342_ok
private def t355 : ShortTree := (PL 0 0)
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_866 0 T [T] t355 = true := rfl
private def t338 : ShortTree := SN none t339 t355
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_866 0 T [] t338 = true := checkShortTree_node_of rfl t339_ok t355_ok
private theorem st_866_ok : ∃ st mv, certSigmaS10Tbl.get 866 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_866) (mv := MF 0 T (LS (SW 1620 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t338) rfl (checkSigmaMove_freeze_of rfl rfl t338_ok)

private def st_867 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 0)
private def h358 : HereWit := (DF 0)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_867 0 [F] h358 = true := rfl
private def t359 : ShortTree := (PL 0 0)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F,F] t359 = true := rfl
private def h361 : HereWit := (HS (SW 1581 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h361_ok : checkHereWit certSigmaS10Tbl st_867 0 [F,T] h361 = true := rfl
private def h363 : HereWit := (DF 0)
private theorem h363_ok : checkHereWit certSigmaS10Tbl st_867 0 [F,T,F] h363 = true := rfl
private def h365 : HereWit := (DF 0)
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_867 0 [F,T,F,F] h365 = true := rfl
private def t366 : ShortTree := PF
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F,T,F,F,F] t366 = true := rfl
private def h368 : HereWit := (DF 0)
private theorem h368_ok : checkHereWit certSigmaS10Tbl st_867 0 [F,T,F,F,T] h368 = true := rfl
private def t369 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1622 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F,T,F,F,T,F] t369 = true := rfl
private def t370 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F,T,F,F,T,T] t370 = true := rfl
private def t367 : ShortTree := SN (some h368) t369 t370
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F,T,F,F,T] t367 = true := checkShortTree_node_of h368_ok t369_ok t370_ok
private def t364 : ShortTree := SN (some h365) t366 t367
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F,T,F,F] t364 = true := checkShortTree_node_of h365_ok t366_ok t367_ok
private def t371 : ShortTree := (PL 0 0)
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F,T,F,T] t371 = true := rfl
private def t362 : ShortTree := SN (some h363) t364 t371
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F,T,F] t362 = true := checkShortTree_node_of h363_ok t364_ok t371_ok
private def t372 : ShortTree := (PL 0 0)
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F,T,T] t372 = true := rfl
private def t360 : ShortTree := SN (some h361) t362 t372
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F,T] t360 = true := checkShortTree_node_of h361_ok t362_ok t372_ok
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_867 0 T [F] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def t373 : ShortTree := (PL 0 0)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_867 0 T [T] t373 = true := rfl
private def t356 : ShortTree := SN none t357 t373
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_867 0 T [] t356 = true := checkShortTree_node_of rfl t357_ok t373_ok
private theorem st_867_ok : ∃ st mv, certSigmaS10Tbl.get 867 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_867) (mv := MF 0 T (LS (SW 1621 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t356) rfl (checkSigmaMove_freeze_of rfl rfl t356_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LS (SW 1623 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 868 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 T (LS (SW 1624 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 869 sl13 = true := rfl

private def st_870 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 0)
private def t374 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1584 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1592 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_870 0 F [] t374 = true := rfl
private theorem st_870_ok : ∃ st mv, certSigmaS10Tbl.get 870 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_870) (mv := MF 0 F (LS (SW 1625 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t374) rfl (checkSigmaMove_freeze_of rfl rfl t374_ok)

private def st_871 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F]] [F] [])] 0)
private def h377 : HereWit := (DF 0)
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_871 0 [F] h377 = true := rfl
private def t378 : ShortTree := (PL 0 0)
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_871 0 T [F,F] t378 = true := rfl
private def h380 : HereWit := (DF 0)
private theorem h380_ok : checkHereWit certSigmaS10Tbl st_871 0 [F,T] h380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_871 0 T [F,T,F] t381 = true := rfl
private def t382 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1532 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_871 0 T [F,T,T] t382 = true := rfl
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_871 0 T [F,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t376 : ShortTree := SN (some h377) t378 t379
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_871 0 T [F] t376 = true := checkShortTree_node_of h377_ok t378_ok t379_ok
private def t383 : ShortTree := (PL 0 0)
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_871 0 T [T] t383 = true := rfl
private def t375 : ShortTree := SN none t376 t383
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_871 0 T [] t375 = true := checkShortTree_node_of rfl t376_ok t383_ok
private theorem st_871_ok : ∃ st mv, certSigmaS10Tbl.get 871 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_871) (mv := MF 0 T (LS (SW 1626 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t375) rfl (checkSigmaMove_freeze_of rfl rfl t375_ok)

private def st_872 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F]] [F] [])] 0)
private def h386 : HereWit := (DF 0)
private theorem h386_ok : checkHereWit certSigmaS10Tbl st_872 0 [F] h386 = true := rfl
private def t387 : ShortTree := (PL 0 0)
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_872 0 T [F,F] t387 = true := rfl
private def h389 : HereWit := (DF 0)
private theorem h389_ok : checkHereWit certSigmaS10Tbl st_872 0 [F,T] h389 = true := rfl
private def t390 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1606 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) PF))) PF) PF)))
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_872 0 T [F,T,F] t390 = true := rfl
private def t391 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1597 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1628 2 1 0 0 [5,1,7,6,2,0,4,3]))))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_872 0 T [F,T,T] t391 = true := rfl
private def t388 : ShortTree := SN (some h389) t390 t391
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_872 0 T [F,T] t388 = true := checkShortTree_node_of h389_ok t390_ok t391_ok
private def t385 : ShortTree := SN (some h386) t387 t388
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_872 0 T [F] t385 = true := checkShortTree_node_of h386_ok t387_ok t388_ok
private def t392 : ShortTree := (PL 0 0)
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_872 0 T [T] t392 = true := rfl
private def t384 : ShortTree := SN none t385 t392
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_872 0 T [] t384 = true := checkShortTree_node_of rfl t385_ok t392_ok
private theorem st_872_ok : ∃ st mv, certSigmaS10Tbl.get 872 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_872) (mv := MF 0 T (LS (SW 1627 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t384) rfl (checkSigmaMove_freeze_of rfl rfl t384_ok)

private def st_873 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def h395 : HereWit := (DF 0)
private theorem h395_ok : checkHereWit certSigmaS10Tbl st_873 0 [F] h395 = true := rfl
private def t396 : ShortTree := (PR 0 0)
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_873 0 F [F,F] t396 = true := rfl
private def h398 : HereWit := (DF 0)
private theorem h398_ok : checkHereWit certSigmaS10Tbl st_873 0 [T,F] h398 = true := rfl
private def t399 : ShortTree := (PR 0 0)
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_873 0 F [F,T,F] t399 = true := rfl
private def h401 : HereWit := (DF 0)
private theorem h401_ok : checkHereWit certSigmaS10Tbl st_873 0 [T,T,F] h401 = true := rfl
private def t402 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1558 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_873 0 F [F,T,T,F] t402 = true := rfl
private def t403 : ShortTree := PF
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_873 0 F [T,T,T,F] t403 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t403
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_873 0 F [T,T,F] t400 = true := checkShortTree_node_of h401_ok t402_ok t403_ok
private def t397 : ShortTree := SN (some h398) t399 t400
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_873 0 F [T,F] t397 = true := checkShortTree_node_of h398_ok t399_ok t400_ok
private def t394 : ShortTree := SN (some h395) t396 t397
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_873 0 F [F] t394 = true := checkShortTree_node_of h395_ok t396_ok t397_ok
private def t404 : ShortTree := (PR 0 0)
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_873 0 F [T] t404 = true := rfl
private def t393 : ShortTree := SN none t394 t404
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_873 0 F [] t393 = true := checkShortTree_node_of rfl t394_ok t404_ok
private theorem st_873_ok : ∃ st mv, certSigmaS10Tbl.get 873 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_873) (mv := MF 0 F (LS (SW 1629 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t393) rfl (checkSigmaMove_freeze_of rfl rfl t393_ok)

private def st_874 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def t406 : ShortTree := (PR 0 0)
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_874 0 F [F] t406 = true := rfl
private def h408 : HereWit := (DF 0)
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_874 0 [T] h408 = true := rfl
private def t409 : ShortTree := (PR 0 0)
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_874 0 F [F,T] t409 = true := rfl
private def h411 : HereWit := (DF 0)
private theorem h411_ok : checkHereWit certSigmaS10Tbl st_874 0 [T,T] h411 = true := rfl
private def h413 : HereWit := (DF 0)
private theorem h413_ok : checkHereWit certSigmaS10Tbl st_874 0 [F,T,T] h413 = true := rfl
private def h415 : HereWit := (DF 0)
private theorem h415_ok : checkHereWit certSigmaS10Tbl st_874 0 [F,F,T,T] h415 = true := rfl
private def t416 : ShortTree := PF
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_874 0 F [F,F,F,T,T] t416 = true := rfl
private def t417 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1622 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_874 0 F [T,F,F,T,T] t417 = true := rfl
private def t414 : ShortTree := SN (some h415) t416 t417
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_874 0 F [F,F,T,T] t414 = true := checkShortTree_node_of h415_ok t416_ok t417_ok
private def t418 : ShortTree := (PR 0 0)
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_874 0 F [T,F,T,T] t418 = true := rfl
private def t412 : ShortTree := SN (some h413) t414 t418
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_874 0 F [F,T,T] t412 = true := checkShortTree_node_of h413_ok t414_ok t418_ok
private def t419 : ShortTree := PF
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_874 0 F [T,T,T] t419 = true := rfl
private def t410 : ShortTree := SN (some h411) t412 t419
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_874 0 F [T,T] t410 = true := checkShortTree_node_of h411_ok t412_ok t419_ok
private def t407 : ShortTree := SN (some h408) t409 t410
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_874 0 F [T] t407 = true := checkShortTree_node_of h408_ok t409_ok t410_ok
private def t405 : ShortTree := SN none t406 t407
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_874 0 F [] t405 = true := checkShortTree_node_of rfl t406_ok t407_ok
private theorem st_874_ok : ∃ st mv, certSigmaS10Tbl.get 874 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_874) (mv := MF 0 F (LS (SW 1630 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t405) rfl (checkSigmaMove_freeze_of rfl rfl t405_ok)

private def st_875 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def h422 : HereWit := (DF 0)
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_875 0 [F] h422 = true := rfl
private def t423 : ShortTree := (PL 0 0)
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_875 0 T [F,F] t423 = true := rfl
private def h425 : HereWit := (DF 0)
private theorem h425_ok : checkHereWit certSigmaS10Tbl st_875 0 [F,T] h425 = true := rfl
private def t426 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1565 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_875 0 T [F,T,F] t426 = true := rfl
private def t427 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_875 0 T [F,T,T] t427 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t427
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_875 0 T [F,T] t424 = true := checkShortTree_node_of h425_ok t426_ok t427_ok
private def t421 : ShortTree := SN (some h422) t423 t424
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_875 0 T [F] t421 = true := checkShortTree_node_of h422_ok t423_ok t424_ok
private def t428 : ShortTree := (PL 0 0)
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_875 0 T [T] t428 = true := rfl
private def t420 : ShortTree := SN none t421 t428
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_875 0 T [] t420 = true := checkShortTree_node_of rfl t421_ok t428_ok
private theorem st_875_ok : ∃ st mv, certSigmaS10Tbl.get 875 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_875) (mv := MF 0 T (LS (SW 1631 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t420) rfl (checkSigmaMove_freeze_of rfl rfl t420_ok)

private def st_876 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def h431 : HereWit := (DF 0)
private theorem h431_ok : checkHereWit certSigmaS10Tbl st_876 0 [F] h431 = true := rfl
private def t432 : ShortTree := (PL 0 0)
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_876 0 T [F,F] t432 = true := rfl
private def h434 : HereWit := (DF 0)
private theorem h434_ok : checkHereWit certSigmaS10Tbl st_876 0 [F,T] h434 = true := rfl
private def t435 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 1628 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1607 1 2 0 0 [0,2,3,4,1,5,6,7])))) PF) PF))) PF) PF)))
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_876 0 T [F,T,F] t435 = true := rfl
private def t436 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_876 0 T [F,T,T] t436 = true := rfl
private def t433 : ShortTree := SN (some h434) t435 t436
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_876 0 T [F,T] t433 = true := checkShortTree_node_of h434_ok t435_ok t436_ok
private def t430 : ShortTree := SN (some h431) t432 t433
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_876 0 T [F] t430 = true := checkShortTree_node_of h431_ok t432_ok t433_ok
private def t437 : ShortTree := (PL 0 0)
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_876 0 T [T] t437 = true := rfl
private def t429 : ShortTree := SN none t430 t437
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_876 0 T [] t429 = true := checkShortTree_node_of rfl t430_ok t437_ok
private theorem st_876_ok : ∃ st mv, certSigmaS10Tbl.get 876 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_876) (mv := MF 0 T (LS (SW 1632 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t429) rfl (checkSigmaMove_freeze_of rfl rfl t429_ok)

private def st_877 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def t438 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1589 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_877 0 F [] t438 = true := rfl
private theorem st_877_ok : ∃ st mv, certSigmaS10Tbl.get 877 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_877) (mv := MF 0 F (LS (SW 1633 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t438) rfl (checkSigmaMove_freeze_of rfl rfl t438_ok)

private def st_878 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def t440 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 1533 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_878 0 T [F] t440 = true := rfl
private def t441 : ShortTree := (PL 0 0)
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_878 0 T [T] t441 = true := rfl
private def t439 : ShortTree := SN none t440 t441
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_878 0 T [] t439 = true := checkShortTree_node_of rfl t440_ok t441_ok
private theorem st_878_ok : ∃ st mv, certSigmaS10Tbl.get 878 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_878) (mv := MF 0 T (LS (SW 1634 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t439) rfl (checkSigmaMove_freeze_of rfl rfl t439_ok)

private def st_879 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def t443 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1598 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_879 0 T [F] t443 = true := rfl
private def t444 : ShortTree := (PL 0 0)
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_879 0 T [T] t444 = true := rfl
private def t442 : ShortTree := SN none t443 t444
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_879 0 T [] t442 = true := checkShortTree_node_of rfl t443_ok t444_ok
private theorem st_879_ok : ∃ st mv, certSigmaS10Tbl.get 879 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_879) (mv := MF 0 T (LS (SW 1635 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t442) rfl (checkSigmaMove_freeze_of rfl rfl t442_ok)

private def st_880 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 1)
private def t446 : ShortTree := (SN (some (DF 0)) (PR 0 2) (SN (some (HS (SW 1637 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1638 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 2) (SN (some (HS (SW 1639 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 5)) (PR 5 1) (PR 0 2)) PF))) PF) (PR 5 1)))
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_880 1 F [F] t446 = true := rfl
private def h448 : HereWit := (HS (SW 1640 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_880 1 [T] h448 = true := rfl
private def h450 : HereWit := (HS (SW 1641 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h450_ok : checkHereWit certSigmaS10Tbl st_880 1 [F,T] h450 = true := rfl
private def h452 : HereWit := (DF 0)
private theorem h452_ok : checkHereWit certSigmaS10Tbl st_880 1 [F,F,T] h452 = true := rfl
private def t453 : ShortTree := PF
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_880 1 F [F,F,F,T] t453 = true := rfl
private def h455 : HereWit := (HS (SW 1642 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h455_ok : checkHereWit certSigmaS10Tbl st_880 1 [T,F,F,T] h455 = true := rfl
private def t456 : ShortTree := (SN (some (HS (SW 1643 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1644 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1645 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 5)) (PR 5 1) (SL (HS (SW 1646 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))))) PF) PF))) PF)
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_880 1 F [F,T,F,F,T] t456 = true := rfl
private def t457 : ShortTree := (SN (some (HS (SW 1647 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 5)) (PR 5 1) (SN (some (HS (SW 1648 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1649 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1650 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1651 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (DF 0)) PF) (PR 0 2))) PF) PF)) PF)
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_880 1 F [T,T,F,F,T] t457 = true := rfl
private def t454 : ShortTree := SN (some h455) t456 t457
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_880 1 F [T,F,F,T] t454 = true := checkShortTree_node_of h455_ok t456_ok t457_ok
private def t451 : ShortTree := SN (some h452) t453 t454
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_880 1 F [F,F,T] t451 = true := checkShortTree_node_of h452_ok t453_ok t454_ok
private def t458 : ShortTree := (PR 0 2)
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_880 1 F [T,F,T] t458 = true := rfl
private def t449 : ShortTree := SN (some h450) t451 t458
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_880 1 F [F,T] t449 = true := checkShortTree_node_of h450_ok t451_ok t458_ok
private def t459 : ShortTree := (PR 5 1)
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_880 1 F [T,T] t459 = true := rfl
private def t447 : ShortTree := SN (some h448) t449 t459
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_880 1 F [T] t447 = true := checkShortTree_node_of h448_ok t449_ok t459_ok
private def t445 : ShortTree := SN none t446 t447
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_880 1 F [] t445 = true := checkShortTree_node_of rfl t446_ok t447_ok
private theorem st_880_ok : ∃ st mv, certSigmaS10Tbl.get 880 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_880) (mv := MF 1 F (LS (SW 1636 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t445) rfl (checkSigmaMove_freeze_of rfl rfl t445_ok)

private def sl14 : List SigmaMove := [
  (MF 0 F (LS (SW 1652 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 1 1) (PR 3 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1653 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 1 1) (PR 3 1)))),
  (MF 0 F (LS (SW 1654 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 1 1)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 881 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 F (LS (SW 1655 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 1 1))),
  (MF 0 F (LS (SW 1656 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 3 1) (PR 0 0)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 884 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 F (LS (SW 1657 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1658 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1)))),
  (MF 0 F (LS (SW 1659 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 886 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 0 F (LS (SW 1660 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 889 sl17 = true := rfl

private def st_890 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 0)
private def t460 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (SN (some (HS (SW 1662 1 2 0 0 [0,2,3,4,1,5,7,6]))) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF))) (PR 0 0)) (PR 0 0)))
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_890 0 F [] t460 = true := rfl
private theorem st_890_ok : ∃ st mv, certSigmaS10Tbl.get 890 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_890) (mv := MF 0 F (LS (SW 1661 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t460) rfl (checkSigmaMove_freeze_of rfl rfl t460_ok)

private def st_891 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 0)
private def t462 : ShortTree := (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1)))
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_891 0 F [F] t462 = true := rfl
private def t463 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 3 1) (SL (HS (SW 1664 1 2 0 0 [2,0,3,4,5,1,7,6]))))) PF) PF))) PF) (PR 1 1))) (PR 0 0)) (PR 0 0))
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_891 0 F [T] t463 = true := rfl
private def t461 : ShortTree := SN none t462 t463
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_891 0 F [] t461 = true := checkShortTree_node_of rfl t462_ok t463_ok
private theorem st_891_ok : ∃ st mv, certSigmaS10Tbl.get 891 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_891) (mv := MF 0 F (LS (SW 1663 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t461) rfl (checkSigmaMove_freeze_of rfl rfl t461_ok)

private def sl18 : List SigmaMove := [
  (MF 0 F (LS (SW 1665 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 1 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1666 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 3 1) (PR 0 0)) PF))) (PR 0 0)) (PR 1 1))))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 892 sl18 = true := rfl

private def sl19 : List SigmaMove := [
  (MF 0 F (LS (SW 1667 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1668 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 3 1))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 894 sl19 = true := rfl

private def st_896 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 1)
private def t465 : ShortTree := (SN (some (DF 0)) (PR 0 2) (SN (some (HS (SW 1670 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (HS (SW 1671 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 2) (SN (some (HS (SW 1672 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 8)) (PR 8 2) (PR 0 2)) PF))) PF) (PR 8 2)))
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_896 1 F [F] t465 = true := rfl
private def h467 : HereWit := (HS (SW 1673 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))
private theorem h467_ok : checkHereWit certSigmaS10Tbl st_896 1 [T] h467 = true := rfl
private def h469 : HereWit := (HS (SW 1674 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))
private theorem h469_ok : checkHereWit certSigmaS10Tbl st_896 1 [F,T] h469 = true := rfl
private def h471 : HereWit := (DF 0)
private theorem h471_ok : checkHereWit certSigmaS10Tbl st_896 1 [F,F,T] h471 = true := rfl
private def t472 : ShortTree := PF
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_896 1 F [F,F,F,T] t472 = true := rfl
private def h474 : HereWit := (HS (SW 1675 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))
private theorem h474_ok : checkHereWit certSigmaS10Tbl st_896 1 [T,F,F,T] h474 = true := rfl
private def t475 : ShortTree := (SN (some (HS (SW 1676 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1677 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (HS (SW 1678 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 0)) PF (SN (some (DF 8)) (PR 8 2) (SL (HS (SW 1679 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))))) PF) PF))) PF)
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_896 1 F [F,T,F,F,T] t475 = true := rfl
private def t476 : ShortTree := (SN (some (HS (SW 1680 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 8)) (PR 8 2) (SN (some (HS (SW 1681 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (HS (SW 1682 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1683 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SN (some (HS (SW 1684 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (SL (DF 0)) PF) (PR 0 2))) PF) PF)) PF)
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_896 1 F [T,T,F,F,T] t476 = true := rfl
private def t473 : ShortTree := SN (some h474) t475 t476
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_896 1 F [T,F,F,T] t473 = true := checkShortTree_node_of h474_ok t475_ok t476_ok
private def t470 : ShortTree := SN (some h471) t472 t473
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_896 1 F [F,F,T] t470 = true := checkShortTree_node_of h471_ok t472_ok t473_ok
private def t477 : ShortTree := (PR 0 2)
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_896 1 F [T,F,T] t477 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t477
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_896 1 F [F,T] t468 = true := checkShortTree_node_of h469_ok t470_ok t477_ok
private def t478 : ShortTree := (PR 8 2)
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_896 1 F [T,T] t478 = true := rfl
private def t466 : ShortTree := SN (some h467) t468 t478
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_896 1 F [T] t466 = true := checkShortTree_node_of h467_ok t468_ok t478_ok
private def t464 : ShortTree := SN none t465 t466
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_896 1 F [] t464 = true := checkShortTree_node_of rfl t465_ok t466_ok
private theorem st_896_ok : ∃ st mv, certSigmaS10Tbl.get 896 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_896) (mv := MF 1 F (LS (SW 1669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t464) rfl (checkSigmaMove_freeze_of rfl rfl t464_ok)

private def sl20 : List SigmaMove := [
  (MF 0 F (LS (SW 1685 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 1 1) (PR 7 2))) (PR 0 0))),
  (MF 0 F (LS (SW 1686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 1 1) (PR 7 2)))),
  (MF 0 F (LS (SW 1687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 7 2) (PR 0 0)) PF))) PF) (PR 7 2))) (PR 1 1)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 897 sl20 = true := rfl

private def sl21 : List SigmaMove := [
  (MF 0 F (LS (SW 1688 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 7 2) (PR 0 0)) PF))) PF) (PR 7 2))) (PR 1 1))),
  (MF 0 F (LS (SW 1689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 7 2) (PR 0 0)) PF))) (PR 0 0)) (PR 7 2))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 900 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 0 F (LS (SW 1690 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 7 2))) (PR 0 0))),
  (MF 0 F (LS (SW 1691 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 7 2)))),
  (MF 0 F (LS (SW 1692 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 7 2) (PR 0 0)) PF))) PF) (PR 7 2))) (PR 0 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 902 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 0 F (LS (SW 1693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 7 2) (PR 0 0)) PF))) (PR 0 0)) (PR 7 2))))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 905 sl23 = true := rfl

private def st_906 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 0)
private def t479 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 1) (SN (some (HS (SW 1695 1 2 0 0 [0,1,2,3,4,6,5,7]))) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF))) (PR 0 0)) (PR 0 0)))
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_906 0 F [] t479 = true := rfl
private theorem st_906_ok : ∃ st mv, certSigmaS10Tbl.get 906 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_906) (mv := MF 0 F (LS (SW 1694 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t479) rfl (checkSigmaMove_freeze_of rfl rfl t479_ok)

private def st_907 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 0)
private def t481 : ShortTree := (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 7 2) (PR 0 0)) PF))) PF) (PR 7 2)))
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_907 0 F [F] t481 = true := rfl
private def t482 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 7 2) (SL (HS (SW 1697 1 2 0 0 [1,0,2,3,4,6,7,5]))))) PF) PF))) PF) (PR 1 1))) (PR 0 0)) (PR 0 0))
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_907 0 F [T] t482 = true := rfl
private def t480 : ShortTree := SN none t481 t482
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_907 0 F [] t480 = true := checkShortTree_node_of rfl t481_ok t482_ok
private theorem st_907_ok : ∃ st mv, certSigmaS10Tbl.get 907 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_907) (mv := MF 0 F (LS (SW 1696 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t480) rfl (checkSigmaMove_freeze_of rfl rfl t480_ok)

private def sl24 : List SigmaMove := [
  (MF 0 F (LS (SW 1698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 7 2) (PR 0 0)) PF))) PF) (PR 1 1))) (PR 0 0))),
  (MF 0 F (LS (SW 1699 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 7 2) (PR 0 0)) PF))) (PR 0 0)) (PR 1 1))))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 908 sl24 = true := rfl

private def sl25 : List SigmaMove := [
  (MF 0 F (LS (SW 1700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 7 2))) (PR 0 0))),
  (MF 0 F (LS (SW 1701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 7 2))))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 910 sl25 = true := rfl

private def st_912 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[F],[T]] [T] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[T],[F]] [F] [])] 1)
private def t484 : ShortTree := (SN (some (HS (SW 1703 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PR 5 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1704 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (HS (SW 1705 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PR 5 1) (SN (some (DF 1)) (SN (some (DF 5)) (PR 1 2) (PR 5 1)) PF))) PF) (PR 1 2)))
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_912 2 F [F] t484 = true := rfl
private def h486 : HereWit := (DF 1)
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_912 2 [T] h486 = true := rfl
private def h488 : HereWit := (DF 5)
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_912 2 [F,T] h488 = true := rfl
private def h490 : HereWit := (HS (SW 1706 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))
private theorem h490_ok : checkHereWit certSigmaS10Tbl st_912 2 [F,F,T] h490 = true := rfl
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_912 2 F [F,F,F,T] t491 = true := rfl
private def h493 : HereWit := (HS (SW 1707 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))
private theorem h493_ok : checkHereWit certSigmaS10Tbl st_912 2 [T,F,F,T] h493 = true := rfl
private def t494 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 1708 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (HS (SW 1709 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1710 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (HS (SW 1711 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PR 1 2) (SL (DF 1)))) PF) PF))) PF)
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_912 2 F [F,T,F,F,T] t494 = true := rfl
private def t495 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 1712 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1713 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 5)) (SN (some (DF 1)) (SL (HS (SW 1714 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF) (PR 5 1))) PF) PF)) PF)
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_912 2 F [T,T,F,F,T] t495 = true := rfl
private def t492 : ShortTree := SN (some h493) t494 t495
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_912 2 F [T,F,F,T] t492 = true := checkShortTree_node_of h493_ok t494_ok t495_ok
private def t489 : ShortTree := SN (some h490) t491 t492
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_912 2 F [F,F,T] t489 = true := checkShortTree_node_of h490_ok t491_ok t492_ok
private def t496 : ShortTree := (PR 5 1)
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_912 2 F [T,F,T] t496 = true := rfl
private def t487 : ShortTree := SN (some h488) t489 t496
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_912 2 F [F,T] t487 = true := checkShortTree_node_of h488_ok t489_ok t496_ok
private def t497 : ShortTree := (PR 1 2)
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_912 2 F [T,T] t497 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t497
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_912 2 F [T] t485 = true := checkShortTree_node_of h486_ok t487_ok t497_ok
private def t483 : ShortTree := SN none t484 t485
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_912 2 F [] t483 = true := checkShortTree_node_of rfl t484_ok t485_ok
private theorem st_912_ok : ∃ st mv, certSigmaS10Tbl.get 912 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_912) (mv := MF 2 F (LS (SW 1702 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) t483) rfl (checkSigmaMove_freeze_of rfl rfl t483_ok)

private def sl26 : List SigmaMove := [
  (MF 2 F (LS (SW 1715 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (SN (some (DF 6)) (PR 5 2) (PR 6 0)) (PR 9 1))),
  (MF 2 F (LS (SW 1716 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (SN (some (DF 6)) (PR 5 2) (PR 6 0)) (SN (some (DF 6)) (SN (some (DF 5)) (PR 9 1) (PR 5 2)) (PR 6 0)))),
  (MF 0 F (LS (SW 1717 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 1 1)) (PR 0 0))),
  (MF 2 F (LS (SW 1718 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (SN (some (DF 6)) (PR 5 2) (PR 6 0)) (SN (some (DF 6)) (SN (some (DF 5)) (PR 9 1) (PR 5 2)) (PR 6 0))))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 913 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 0 F (LS (SW 1719 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PR 2 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 1) (PR 1 1))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 917 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 2 T (LS (SW 1720 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 6))) PF) PF))) (PL 6 0))) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0))),
  (MF 0 F (LS (SW 1721 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 918 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 2 F (LS (SW 1722 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (PR 9 1) (SN (some (DF 6)) (SN (some (DF 5)) (PR 6 0) (PR 5 2)) (PR 6 0)))),
  (MF 2 F (LS (SW 1723 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (SN (some (DF 6)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 5 2) (SN (some (DF 5)) (SN (some (DF 5)) (PR 6 0) (PR 5 2)) PF))) PF) (PR 6 0))) (PR 6 0))),
  (MF 0 F (LS (SW 1724 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 920 sl29 = true := rfl

private def sl30 : List SigmaMove := [
  (MF 0 F (LS (SW 1725 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 1 1))),
  (MF 2 F (LS (SW 1726 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (SN none (PR 6 0) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 9 1) (SN (some (DF 5)) (SN (some (DF 6)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 2))) PF) PF)) PF))) (PR 5 2)) (PR 6 0))))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 923 sl30 = true := rfl

private def st_925 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[F],[T]] [T] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[T],[F]] [F] [])] 1)
private def t499 : ShortTree := (SN (some (HS (SW 926 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (PR 3 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 927 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF (SN (some (HS (SW 928 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (PR 3 2) (SN (some (DF 1)) (SN (some (DF 3)) (PR 1 2) (PR 3 2)) PF))) PF) (PR 1 2)))
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_925 2 F [F] t499 = true := rfl
private def h501 : HereWit := (DF 1)
private theorem h501_ok : checkHereWit certSigmaS10Tbl st_925 2 [T] h501 = true := rfl
private def h503 : HereWit := (DF 3)
private theorem h503_ok : checkHereWit certSigmaS10Tbl st_925 2 [F,T] h503 = true := rfl
private def h505 : HereWit := (HS (SW 929 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))
private theorem h505_ok : checkHereWit certSigmaS10Tbl st_925 2 [F,F,T] h505 = true := rfl
private def t506 : ShortTree := PF
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_925 2 F [F,F,F,T] t506 = true := rfl
private def h508 : HereWit := (HS (SW 930 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))
private theorem h508_ok : checkHereWit certSigmaS10Tbl st_925 2 [T,F,F,T] h508 = true := rfl
private def t509 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 931 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF (SN (some (HS (SW 932 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 933 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF (SN (some (HS (SW 934 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (PR 1 2) (SL (DF 1)))) PF) PF))) PF)
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_925 2 F [F,T,F,F,T] t509 = true := rfl
private def t510 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 935 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 936 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF (SN (some (DF 3)) (SN (some (DF 1)) (SL (HS (SW 937 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) PF) (PR 3 2))) PF) PF)) PF)
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_925 2 F [T,T,F,F,T] t510 = true := rfl
private def t507 : ShortTree := SN (some h508) t509 t510
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_925 2 F [T,F,F,T] t507 = true := checkShortTree_node_of h508_ok t509_ok t510_ok
private def t504 : ShortTree := SN (some h505) t506 t507
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_925 2 F [F,F,T] t504 = true := checkShortTree_node_of h505_ok t506_ok t507_ok
private def t511 : ShortTree := (PR 3 2)
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_925 2 F [T,F,T] t511 = true := rfl
private def t502 : ShortTree := SN (some h503) t504 t511
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_925 2 F [F,T] t502 = true := checkShortTree_node_of h503_ok t504_ok t511_ok
private def t512 : ShortTree := (PR 1 2)
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_925 2 F [T,T] t512 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t512
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_925 2 F [T] t500 = true := checkShortTree_node_of h501_ok t502_ok t512_ok
private def t498 : ShortTree := SN none t499 t500
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_925 2 F [] t498 = true := checkShortTree_node_of rfl t499_ok t500_ok
private theorem st_925_ok : ∃ st mv, certSigmaS10Tbl.get 925 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_925) (mv := MF 2 F (LS (SW 1727 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) t498) rfl (checkSigmaMove_freeze_of rfl rfl t498_ok)

private def sl31 : List SigmaMove := [
  (MF 2 F (LS (SW 1728 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (PR 7 0)) (PR 9 1))),
  (MF 2 F (LS (SW 1729 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (PR 7 0)) (SN (some (DF 7)) (SN (some (DF 3)) (PR 9 1) (PR 3 2)) (PR 7 0)))),
  (MF 0 F (LS (SW 1730 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 1 1)) (PR 0 0))),
  (MF 2 F (LS (SW 1731 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (PR 7 0)) (SN (some (DF 7)) (SN (some (DF 3)) (PR 9 1) (PR 3 2)) (PR 7 0))))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 926 sl31 = true := rfl

private def sl32 : List SigmaMove := [
  (MF 0 F (LS (SW 1732 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PR 2 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 1) (PR 1 1))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS10Tbl 930 sl32 = true := rfl

private def sl33 : List SigmaMove := [
  (MF 2 T (LS (SW 1733 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0))),
  (MF 0 F (LS (SW 1734 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS10Tbl 931 sl33 = true := rfl

private def sl34 : List SigmaMove := [
  (MF 2 F (LS (SW 1735 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (PR 9 1) (SN (some (DF 7)) (SN (some (DF 3)) (PR 7 0) (PR 3 2)) (PR 7 0)))),
  (MF 2 F (LS (SW 1736 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 7 0) (PR 3 2)) PF))) PF) (PR 7 0))) (PR 7 0))),
  (MF 0 F (LS (SW 1737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS10Tbl 933 sl34 = true := rfl

private def sl35 : List SigmaMove := [
  (MF 0 F (LS (SW 1738 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 1 1))),
  (MF 2 F (LS (SW 1739 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (SN none (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 9 1) (SN (some (DF 3)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (PR 7 0) (PR 3 2))) PF) PF)) PF))) (PR 3 2)) (PR 7 0))))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS10Tbl 936 sl35 = true := rfl

private def st_938 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 1)
private def t514 : ShortTree := (SN (some (HS (SW 1741 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) (PR 5 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1742 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF (SN (some (HS (SW 1743 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) (PR 5 2) (SN (some (DF 2)) (SN (some (DF 5)) (PR 2 2) (PR 5 2)) PF))) PF) (PR 2 2)))
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_938 3 F [F] t514 = true := rfl
private def h516 : HereWit := (DF 2)
private theorem h516_ok : checkHereWit certSigmaS10Tbl st_938 3 [T] h516 = true := rfl
private def h518 : HereWit := (DF 5)
private theorem h518_ok : checkHereWit certSigmaS10Tbl st_938 3 [F,T] h518 = true := rfl
private def h520 : HereWit := (HS (SW 1744 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))
private theorem h520_ok : checkHereWit certSigmaS10Tbl st_938 3 [F,F,T] h520 = true := rfl
private def t521 : ShortTree := PF
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_938 3 F [F,F,F,T] t521 = true := rfl
private def h523 : HereWit := (HS (SW 1745 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))
private theorem h523_ok : checkHereWit certSigmaS10Tbl st_938 3 [T,F,F,T] h523 = true := rfl
private def t524 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1746 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF (SN (some (HS (SW 1747 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1748 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF (SN (some (HS (SW 1749 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_938 3 F [F,T,F,F,T] t524 = true := rfl
private def t525 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1750 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1751 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF (SN (some (DF 5)) (SN (some (DF 2)) (SL (HS (SW 1752 0 1 2 0 [2,0,1,8,3,5,4,9,6,7]))) PF) (PR 5 2))) PF) PF)) PF)
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_938 3 F [T,T,F,F,T] t525 = true := rfl
private def t522 : ShortTree := SN (some h523) t524 t525
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_938 3 F [T,F,F,T] t522 = true := checkShortTree_node_of h523_ok t524_ok t525_ok
private def t519 : ShortTree := SN (some h520) t521 t522
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_938 3 F [F,F,T] t519 = true := checkShortTree_node_of h520_ok t521_ok t522_ok
private def t526 : ShortTree := (PR 5 2)
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_938 3 F [T,F,T] t526 = true := rfl
private def t517 : ShortTree := SN (some h518) t519 t526
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_938 3 F [F,T] t517 = true := checkShortTree_node_of h518_ok t519_ok t526_ok
private def t527 : ShortTree := (PR 2 2)
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_938 3 F [T,T] t527 = true := rfl
private def t515 : ShortTree := SN (some h516) t517 t527
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_938 3 F [T] t515 = true := checkShortTree_node_of h516_ok t517_ok t527_ok
private def t513 : ShortTree := SN none t514 t515
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_938 3 F [] t513 = true := checkShortTree_node_of rfl t514_ok t515_ok
private theorem st_938_ok : ∃ st mv, certSigmaS10Tbl.get 938 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_938) (mv := MF 3 F (LS (SW 1740 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) t513) rfl (checkSigmaMove_freeze_of rfl rfl t513_ok)

private def st_939 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,T] [T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 0)
private def t529 : ShortTree := (PL 7 0)
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_939 2 T [F] t529 = true := rfl
private def h531 : HereWit := (DF 7)
private theorem h531_ok : checkHereWit certSigmaS10Tbl st_939 2 [T] h531 = true := rfl
private def h533 : HereWit := (DF 7)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_939 2 [T,F] h533 = true := rfl
private def h535 : HereWit := (DF 3)
private theorem h535_ok : checkHereWit certSigmaS10Tbl st_939 2 [T,F,F] h535 = true := rfl
private def t536 : ShortTree := PF
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_939 2 T [T,F,F,F] t536 = true := rfl
private def h538 : HereWit := (HS (SW 1754 0 1 0 0 [0,7,1,3,2,4,8,5,6]))
private theorem h538_ok : checkHereWit certSigmaS10Tbl st_939 2 [T,F,F,T] h538 = true := rfl
private def t539 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)))
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_939 2 T [T,F,F,T,F] t539 = true := rfl
private def t540 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 1755 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) (SL (DF 3)) (SL (DF 7)))) PF) PF)) PF) PF)
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_939 2 T [T,F,F,T,T] t540 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t540
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_939 2 T [T,F,F,T] t537 = true := checkShortTree_node_of h538_ok t539_ok t540_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_939 2 T [T,F,F] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t541 : ShortTree := (PL 3 1)
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_939 2 T [T,F,T] t541 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t541
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_939 2 T [T,F] t532 = true := checkShortTree_node_of h533_ok t534_ok t541_ok
private def t542 : ShortTree := (PL 3 1)
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_939 2 T [T,T] t542 = true := rfl
private def t530 : ShortTree := SN (some h531) t532 t542
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_939 2 T [T] t530 = true := checkShortTree_node_of h531_ok t532_ok t542_ok
private def t528 : ShortTree := SN none t529 t530
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_939 2 T [] t528 = true := checkShortTree_node_of rfl t529_ok t530_ok
private theorem st_939_ok : ∃ st mv, certSigmaS10Tbl.get 939 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_939) (mv := MF 2 T (LS (SW 1753 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t528) rfl (checkSigmaMove_freeze_of rfl rfl t528_ok)

private def st_940 : SState := (SS [(SF [0] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 0)
private def t544 : ShortTree := (PR 1 1)
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_940 0 F [F] t544 = true := rfl
private def h546 : HereWit := (HS (SW 1757 1 2 0 0 [0,2,3,4,1,5,7,6]))
private theorem h546_ok : checkHereWit certSigmaS10Tbl st_940 0 [T] h546 = true := rfl
private def h548 : HereWit := (DF 0)
private theorem h548_ok : checkHereWit certSigmaS10Tbl st_940 0 [F,T] h548 = true := rfl
private def h550 : HereWit := (DF 0)
private theorem h550_ok : checkHereWit certSigmaS10Tbl st_940 0 [F,F,T] h550 = true := rfl
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_940 0 F [F,F,F,T] t551 = true := rfl
private def h553 : HereWit := (DF 0)
private theorem h553_ok : checkHereWit certSigmaS10Tbl st_940 0 [T,F,F,T] h553 = true := rfl
private def t554 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_940 0 F [F,T,F,F,T] t554 = true := rfl
private def t555 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1758 1 2 0 0 [0,2,3,4,1,5,7,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 2 1))) PF) PF)) PF)
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_940 0 F [T,T,F,F,T] t555 = true := rfl
private def t552 : ShortTree := SN (some h553) t554 t555
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_940 0 F [T,F,F,T] t552 = true := checkShortTree_node_of h553_ok t554_ok t555_ok
private def t549 : ShortTree := SN (some h550) t551 t552
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_940 0 F [F,F,T] t549 = true := checkShortTree_node_of h550_ok t551_ok t552_ok
private def t556 : ShortTree := (PR 1 1)
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_940 0 F [T,F,T] t556 = true := rfl
private def t547 : ShortTree := SN (some h548) t549 t556
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_940 0 F [F,T] t547 = true := checkShortTree_node_of h548_ok t549_ok t556_ok
private def t557 : ShortTree := (PR 0 0)
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_940 0 F [T,T] t557 = true := rfl
private def t545 : ShortTree := SN (some h546) t547 t557
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_940 0 F [T] t545 = true := checkShortTree_node_of h546_ok t547_ok t557_ok
private def t543 : ShortTree := SN none t544 t545
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_940 0 F [] t543 = true := checkShortTree_node_of rfl t544_ok t545_ok
private theorem st_940_ok : ∃ st mv, certSigmaS10Tbl.get 940 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_940) (mv := MF 0 F (LS (SW 1756 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t543) rfl (checkSigmaMove_freeze_of rfl rfl t543_ok)

private def sl36 : List SigmaMove := [
  (MF 0 F (LS (SW 1759 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 1 1)) (PR 0 0)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS10Tbl 941 sl36 = true := rfl

private def st_942 : SState := (SS [(SF [0] [] [T,F,F,T,F] [T,F,F,T]),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 0)
private def h560 : HereWit := (DF 7)
private theorem h560_ok : checkHereWit certSigmaS10Tbl st_942 2 [F] h560 = true := rfl
private def h562 : HereWit := (DF 3)
private theorem h562_ok : checkHereWit certSigmaS10Tbl st_942 2 [F,F] h562 = true := rfl
private def t563 : ShortTree := PF
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_942 2 T [F,F,F] t563 = true := rfl
private def h565 : HereWit := (DF 7)
private theorem h565_ok : checkHereWit certSigmaS10Tbl st_942 2 [F,F,T] h565 = true := rfl
private def h567 : HereWit := (DF 7)
private theorem h567_ok : checkHereWit certSigmaS10Tbl st_942 2 [F,F,T,F] h567 = true := rfl
private def t568 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 1761 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 1762 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF)) PF) PF)))
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_942 2 T [F,F,T,F,F] t568 = true := rfl
private def t569 : ShortTree := (PL 7 0)
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_942 2 T [F,F,T,F,T] t569 = true := rfl
private def t566 : ShortTree := SN (some h567) t568 t569
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_942 2 T [F,F,T,F] t566 = true := checkShortTree_node_of h567_ok t568_ok t569_ok
private def t570 : ShortTree := (PL 7 0)
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_942 2 T [F,F,T,T] t570 = true := rfl
private def t564 : ShortTree := SN (some h565) t566 t570
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_942 2 T [F,F,T] t564 = true := checkShortTree_node_of h565_ok t566_ok t570_ok
private def t561 : ShortTree := SN (some h562) t563 t564
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_942 2 T [F,F] t561 = true := checkShortTree_node_of h562_ok t563_ok t564_ok
private def t571 : ShortTree := (PL 7 0)
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_942 2 T [F,T] t571 = true := rfl
private def t559 : ShortTree := SN (some h560) t561 t571
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_942 2 T [F] t559 = true := checkShortTree_node_of h560_ok t561_ok t571_ok
private def t572 : ShortTree := (PL 7 0)
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_942 2 T [T] t572 = true := rfl
private def t558 : ShortTree := SN none t559 t572
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_942 2 T [] t558 = true := checkShortTree_node_of rfl t559_ok t572_ok
private theorem st_942_ok : ∃ st mv, certSigmaS10Tbl.get 942 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_942) (mv := MF 2 T (LS (SW 1760 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t558) rfl (checkSigmaMove_freeze_of rfl rfl t558_ok)

private def sl37 : List SigmaMove := [
  (MF 0 F (LS (SW 1763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PR 2 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 1) (PR 1 1))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS10Tbl 943 sl37 = true := rfl

private def sl38 : List SigmaMove := [
  (MF 2 T (LS (SW 1764 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (SN none (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0))),
  (MF 0 F (LS (SW 1765 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS10Tbl 944 sl38 = true := rfl

private def sl39 : List SigmaMove := [
  (MF 2 F (LS (SW 1766 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (SN none (SN (some (DF 7)) (PR 3 2) (PR 7 0)) (SN (some (DF 7)) (SN (some (DF 3)) (PR 7 0) (PR 3 2)) (PR 7 0)))),
  (MF 2 F (LS (SW 1767 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (SN none (SN (some (DF 7)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 7 0) (PR 3 2)) PF))) PF) (PR 7 0))) (PR 7 0))),
  (MF 0 F (LS (SW 1768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS10Tbl 946 sl39 = true := rfl

private def sl40 : List SigmaMove := [
  (MF 0 F (LS (SW 1769 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 1 1)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS10Tbl 949 sl40 = true := rfl

private def st_950 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 0)
private def t573 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 1771 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0))
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_950 2 T [] t573 = true := rfl
private theorem st_950_ok : ∃ st mv, certSigmaS10Tbl.get 950 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_950) (mv := MF 2 T (LS (SW 1770 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t573) rfl (checkSigmaMove_freeze_of rfl rfl t573_ok)

private def st_951 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 1)
private def t575 : ShortTree := (SN (some (HS (SW 1773 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PR 4 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1774 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (HS (SW 1775 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PR 4 2) (SN (some (DF 1)) (SN (some (DF 4)) (PR 1 2) (PR 4 2)) PF))) PF) (PR 1 2)))
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_951 2 F [F] t575 = true := rfl
private def h577 : HereWit := (DF 1)
private theorem h577_ok : checkHereWit certSigmaS10Tbl st_951 2 [T] h577 = true := rfl
private def h579 : HereWit := (DF 4)
private theorem h579_ok : checkHereWit certSigmaS10Tbl st_951 2 [F,T] h579 = true := rfl
private def h581 : HereWit := (HS (SW 1776 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_951 2 [F,F,T] h581 = true := rfl
private def t582 : ShortTree := PF
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_951 2 F [F,F,F,T] t582 = true := rfl
private def h584 : HereWit := (HS (SW 1777 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h584_ok : checkHereWit certSigmaS10Tbl st_951 2 [T,F,F,T] h584 = true := rfl
private def t585 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 1778 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (HS (SW 1779 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1780 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (HS (SW 1781 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PR 1 2) (SL (DF 1)))) PF) PF))) PF)
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_951 2 F [F,T,F,F,T] t585 = true := rfl
private def t586 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 1782 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1783 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 4)) (SN (some (DF 1)) (SL (HS (SW 1784 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF) (PR 4 2))) PF) PF)) PF)
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_951 2 F [T,T,F,F,T] t586 = true := rfl
private def t583 : ShortTree := SN (some h584) t585 t586
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_951 2 F [T,F,F,T] t583 = true := checkShortTree_node_of h584_ok t585_ok t586_ok
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_951 2 F [F,F,T] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t587 : ShortTree := (PR 4 2)
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_951 2 F [T,F,T] t587 = true := rfl
private def t578 : ShortTree := SN (some h579) t580 t587
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_951 2 F [F,T] t578 = true := checkShortTree_node_of h579_ok t580_ok t587_ok
private def t588 : ShortTree := (PR 1 2)
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_951 2 F [T,T] t588 = true := rfl
private def t576 : ShortTree := SN (some h577) t578 t588
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_951 2 F [T] t576 = true := checkShortTree_node_of h577_ok t578_ok t588_ok
private def t574 : ShortTree := SN none t575 t576
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_951 2 F [] t574 = true := checkShortTree_node_of rfl t575_ok t576_ok
private theorem st_951_ok : ∃ st mv, certSigmaS10Tbl.get 951 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_951) (mv := MF 2 F (LS (SW 1772 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) t574) rfl (checkSigmaMove_freeze_of rfl rfl t574_ok)

private def sl41 : List SigmaMove := [
  (MF 2 F (LS (SW 1785 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (PR 7 0)) (PR 9 1))),
  (MF 2 F (LS (SW 1786 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (PR 7 0)) (SN (some (DF 6)) (SN (some (DF 3)) (PR 9 1) (PR 3 2)) (PR 6 2)))),
  (MF 1 F (LS (SW 1787 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (PR 4 0))) PF) (PR 4 0))) (PR 4 0)))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS10Tbl 952 sl41 = true := rfl

private def sl42 : List SigmaMove := [
  (MF 2 F (LS (SW 1788 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (PR 7 0)) (SN (some (DF 6)) (SN (some (DF 3)) (PR 9 1) (PR 3 2)) (PR 6 2)))),
  (MF 1 F (LS (SW 1789 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 4 0) (PR 2 2)) PF))) PF) (PR 4 0))) (PR 4 0)))
]
private theorem sl42_ok : checkSigmaMoveSlice certSigmaS10Tbl 955 sl42 = true := rfl

private def sl43 : List SigmaMove := [
  (MF 1 T (LS (SW 1790 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))),
  (MF 1 F (LS (SW 1791 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 0)) (PR 4 0)))
]
private theorem sl43_ok : checkSigmaMoveSlice certSigmaS10Tbl 957 sl43 = true := rfl

private def sl44 : List SigmaMove := [
  (MF 2 F (LS (SW 1792 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (PR 9 1) (SN (some (DF 6)) (SN (some (DF 3)) (PR 7 0) (PR 3 2)) (PR 6 2)))),
  (MF 1 F (LS (SW 1793 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 4 0) (PR 2 2)) PF))) PF) (PR 4 0))) (PR 4 0))),
  (MF 1 F (LS (SW 1794 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 0)) (PR 4 0)))
]
private theorem sl44_ok : checkSigmaMoveSlice certSigmaS10Tbl 959 sl44 = true := rfl

private def sl45 : List SigmaMove := [
  (MF 1 F (LS (SW 1795 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 0)) (SN (some (DF 4)) (SN (some (DF 2)) (PR 4 0) (PR 2 2)) (PR 4 0)))),
  (MF 2 F (LS (SW 1796 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (PR 7 0) (SN (some (DF 6)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 9 1) (SN (some (DF 3)) (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (PR 7 0) (PR 3 2))) PF) PF)) PF))) (PR 3 2)) (PR 6 2))))
]
private theorem sl45_ok : checkSigmaMoveSlice certSigmaS10Tbl 962 sl45 = true := rfl

private def st_964 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,0,3] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 1)
private def t590 : ShortTree := (SN (some (HS (SW 965 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (PR 6 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 966 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF (SN (some (HS (SW 967 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (PR 6 2) (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (PR 6 2)) PF))) PF) (PR 2 2)))
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_964 3 F [F] t590 = true := rfl
private def h592 : HereWit := (DF 2)
private theorem h592_ok : checkHereWit certSigmaS10Tbl st_964 3 [T] h592 = true := rfl
private def h594 : HereWit := (DF 6)
private theorem h594_ok : checkHereWit certSigmaS10Tbl st_964 3 [F,T] h594 = true := rfl
private def h596 : HereWit := (HS (SW 968 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))
private theorem h596_ok : checkHereWit certSigmaS10Tbl st_964 3 [F,F,T] h596 = true := rfl
private def t597 : ShortTree := PF
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_964 3 F [F,F,F,T] t597 = true := rfl
private def h599 : HereWit := (HS (SW 969 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))
private theorem h599_ok : checkHereWit certSigmaS10Tbl st_964 3 [T,F,F,T] h599 = true := rfl
private def t600 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 970 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF (SN (some (HS (SW 971 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 972 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF (SN (some (HS (SW 973 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_964 3 F [F,T,F,F,T] t600 = true := rfl
private def t601 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 974 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 975 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF (SN (some (DF 6)) (SN (some (DF 2)) (SL (HS (SW 976 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) PF) (PR 6 2))) PF) PF)) PF)
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_964 3 F [T,T,F,F,T] t601 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t601
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_964 3 F [T,F,F,T] t598 = true := checkShortTree_node_of h599_ok t600_ok t601_ok
private def t595 : ShortTree := SN (some h596) t597 t598
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_964 3 F [F,F,T] t595 = true := checkShortTree_node_of h596_ok t597_ok t598_ok
private def t602 : ShortTree := (PR 6 2)
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_964 3 F [T,F,T] t602 = true := rfl
private def t593 : ShortTree := SN (some h594) t595 t602
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_964 3 F [F,T] t593 = true := checkShortTree_node_of h594_ok t595_ok t602_ok
private def t603 : ShortTree := (PR 2 2)
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_964 3 F [T,T] t603 = true := rfl
private def t591 : ShortTree := SN (some h592) t593 t603
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_964 3 F [T] t591 = true := checkShortTree_node_of h592_ok t593_ok t603_ok
private def t589 : ShortTree := SN none t590 t591
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_964 3 F [] t589 = true := checkShortTree_node_of rfl t590_ok t591_ok
private theorem st_964_ok : ∃ st mv, certSigmaS10Tbl.get 964 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_964) (mv := MF 3 F (LS (SW 1797 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) t589) rfl (checkSigmaMove_freeze_of rfl rfl t589_ok)

private def sl46 : List SigmaMove := [
  (MF 2 F (LS (SW 1798 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (SN (some (DF 6)) (PR 5 2) (PR 6 0)) (PR 9 1))),
  (MF 2 F (LS (SW 1799 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (SN (some (DF 6)) (PR 5 2) (PR 6 0)) (SN (some (DF 6)) (SN (some (DF 5)) (PR 9 1) (PR 5 2)) (PR 6 0)))),
  (MF 0 F (LS (SW 1800 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 1 1)) (PR 0 0))),
  (MF 2 F (LS (SW 1801 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (SN (some (DF 6)) (PR 5 2) (PR 6 0)) (SN (some (DF 6)) (SN (some (DF 5)) (PR 9 1) (PR 5 2)) (PR 6 0))))
]
private theorem sl46_ok : checkSigmaMoveSlice certSigmaS10Tbl 965 sl46 = true := rfl

private def sl47 : List SigmaMove := [
  (MF 0 F (LS (SW 1802 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PR 2 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 1) (PR 1 1))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl47_ok : checkSigmaMoveSlice certSigmaS10Tbl 969 sl47 = true := rfl

private def sl48 : List SigmaMove := [
  (MF 2 T (LS (SW 1803 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 6))) PF) PF))) (PL 6 0))) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0))),
  (MF 0 F (LS (SW 1804 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl48_ok : checkSigmaMoveSlice certSigmaS10Tbl 970 sl48 = true := rfl

private def sl49 : List SigmaMove := [
  (MF 2 F (LS (SW 1805 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (PR 9 1) (SN (some (DF 6)) (SN (some (DF 5)) (PR 6 0) (PR 5 2)) (PR 6 0)))),
  (MF 2 F (LS (SW 1806 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (SN (some (DF 6)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 5 2) (SN (some (DF 5)) (SN (some (DF 5)) (PR 6 0) (PR 5 2)) PF))) PF) (PR 6 0))) (PR 6 0))),
  (MF 0 F (LS (SW 1807 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 0 0)))
]
private theorem sl49_ok : checkSigmaMoveSlice certSigmaS10Tbl 972 sl49 = true := rfl

private def sl50 : List SigmaMove := [
  (MF 0 F (LS (SW 1808 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 1 1))),
  (MF 2 F (LS (SW 1809 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (SN none (PR 6 0) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 9 1) (SN (some (DF 5)) (SN (some (DF 6)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 2))) PF) PF)) PF))) (PR 5 2)) (PR 6 0))))
]
private theorem sl50_ok : checkSigmaMoveSlice certSigmaS10Tbl 975 sl50 = true := rfl

private def st_977 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 1)
private def t605 : ShortTree := (SN (some (HS (SW 1811 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) (PR 4 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1812 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF (SN (some (HS (SW 1813 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) (PR 4 2) (SN (some (DF 1)) (SN (some (DF 4)) (PR 1 2) (PR 4 2)) PF))) PF) (PR 1 2)))
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_977 2 F [F] t605 = true := rfl
private def h607 : HereWit := (DF 1)
private theorem h607_ok : checkHereWit certSigmaS10Tbl st_977 2 [T] h607 = true := rfl
private def h609 : HereWit := (DF 4)
private theorem h609_ok : checkHereWit certSigmaS10Tbl st_977 2 [F,T] h609 = true := rfl
private def h611 : HereWit := (HS (SW 1814 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))
private theorem h611_ok : checkHereWit certSigmaS10Tbl st_977 2 [F,F,T] h611 = true := rfl
private def t612 : ShortTree := PF
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_977 2 F [F,F,F,T] t612 = true := rfl
private def h614 : HereWit := (HS (SW 1815 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))
private theorem h614_ok : checkHereWit certSigmaS10Tbl st_977 2 [T,F,F,T] h614 = true := rfl
private def t615 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 1816 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF (SN (some (HS (SW 1817 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1818 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF (SN (some (HS (SW 1819 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) (PR 1 2) (SL (DF 1)))) PF) PF))) PF)
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_977 2 F [F,T,F,F,T] t615 = true := rfl
private def t616 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 1820 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1821 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF (SN (some (DF 4)) (SN (some (DF 1)) (SL (HS (SW 1822 0 1 3 0 [1,0,2,5,3,4,6,7,8,9]))) PF) (PR 4 2))) PF) PF)) PF)
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_977 2 F [T,T,F,F,T] t616 = true := rfl
private def t613 : ShortTree := SN (some h614) t615 t616
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_977 2 F [T,F,F,T] t613 = true := checkShortTree_node_of h614_ok t615_ok t616_ok
private def t610 : ShortTree := SN (some h611) t612 t613
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_977 2 F [F,F,T] t610 = true := checkShortTree_node_of h611_ok t612_ok t613_ok
private def t617 : ShortTree := (PR 4 2)
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_977 2 F [T,F,T] t617 = true := rfl
private def t608 : ShortTree := SN (some h609) t610 t617
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_977 2 F [F,T] t608 = true := checkShortTree_node_of h609_ok t610_ok t617_ok
private def t618 : ShortTree := (PR 1 2)
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_977 2 F [T,T] t618 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t618
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_977 2 F [T] t606 = true := checkShortTree_node_of h607_ok t608_ok t618_ok
private def t604 : ShortTree := SN none t605 t606
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_977 2 F [] t604 = true := checkShortTree_node_of rfl t605_ok t606_ok
private theorem st_977_ok : ∃ st mv, certSigmaS10Tbl.get 977 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_977) (mv := MF 2 F (LS (SW 1810 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) t604) rfl (checkSigmaMove_freeze_of rfl rfl t604_ok)

private def sl51 : List SigmaMove := [
  (MF 2 F (LS (SW 1823 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (SN (some (DF 6)) (PR 7 1) (PR 6 0)) (PR 9 1))),
  (MF 2 F (LS (SW 1824 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (SN (some (DF 6)) (PR 7 1) (PR 6 0)) (SN (some (DF 5)) (SN (some (DF 6)) (PR 9 1) (PR 7 1)) (PR 5 2)))),
  (MF 1 F (LS (SW 1825 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PR 2 2) (SN (some (DF 3)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 2 2) (PR 3 0))) PF) (PR 3 0))) (PR 3 0)))
]
private theorem sl51_ok : checkSigmaMoveSlice certSigmaS10Tbl 978 sl51 = true := rfl

private def sl52 : List SigmaMove := [
  (MF 2 F (LS (SW 1826 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (SN (some (DF 6)) (PR 7 1) (PR 6 0)) (SN (some (DF 5)) (SN (some (DF 6)) (PR 9 1) (PR 7 1)) (PR 5 2)))),
  (MF 1 F (LS (SW 1827 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PR 2 2) (SN (some (DF 3)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 3 0) (PR 2 2)) PF))) PF) (PR 3 0))) (PR 3 0)))
]
private theorem sl52_ok : checkSigmaMoveSlice certSigmaS10Tbl 981 sl52 = true := rfl

private def sl53 : List SigmaMove := [
  (MF 1 T (LS (SW 1828 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SL (DF 3))) PF) PF))) (PL 3 0))) (PL 3 0)) (PL 3 0))) (PL 3 0)) (PL 3 0))),
  (MF 1 F (LS (SW 1829 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PR 2 2) (PR 3 0)) (PR 3 0)))
]
private theorem sl53_ok : checkSigmaMoveSlice certSigmaS10Tbl 983 sl53 = true := rfl

private def sl54 : List SigmaMove := [
  (MF 2 F (LS (SW 1830 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (PR 9 1) (SN (some (DF 5)) (SN (some (DF 6)) (PR 6 0) (PR 7 1)) (PR 5 2)))),
  (MF 1 F (LS (SW 1831 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PR 2 2) (SN (some (DF 3)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 3 0) (PR 2 2)) PF))) PF) (PR 3 0))) (PR 3 0))),
  (MF 1 F (LS (SW 1832 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PR 2 2) (PR 3 0)) (PR 3 0)))
]
private theorem sl54_ok : checkSigmaMoveSlice certSigmaS10Tbl 985 sl54 = true := rfl

private def sl55 : List SigmaMove := [
  (MF 1 F (LS (SW 1833 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 3)) (PR 2 2) (PR 3 0)) (SN (some (DF 3)) (SN (some (DF 2)) (PR 3 0) (PR 2 2)) (PR 3 0)))),
  (MF 2 F (LS (SW 1834 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (PR 6 0) (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 9 1) (SN (some (DF 5)) (SN (some (DF 6)) (PR 5 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PR 6 0) (PR 7 1))) PF) PF)) PF))) (PR 6 0)) (PR 5 2))))
]
private theorem sl55_ok : checkSigmaMoveSlice certSigmaS10Tbl 988 sl55 = true := rfl

private def st_990 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 1)
private def h621 : HereWit := (HS (SW 991 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h621_ok : checkHereWit certSigmaS10Tbl st_990 1 [F] h621 = true := rfl
private def h623 : HereWit := (HS (SW 992 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,F] h623 = true := rfl
private def t624 : ShortTree := PF
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,F] t624 = true := rfl
private def h626 : HereWit := (HS (SW 993 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h626_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,F,T] h626 = true := rfl
private def h628 : HereWit := (HS (SW 994 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h628_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,F,T,F] h628 = true := rfl
private def h630 : HereWit := (HS (SW 995 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h630_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,F,T,F,F] h630 = true := rfl
private def t631 : ShortTree := PF
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T,F,F,F] t631 = true := rfl
private def h633 : HereWit := (HS (SW 996 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h633_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,F,T,F,F,T] h633 = true := rfl
private def t634 : ShortTree := (SN (some (HS (SW 997 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 998 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 999 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SL (HS (SW 1000 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])))) PF) PF)))
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T,F,F,T,F] t634 = true := rfl
private def t635 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1001 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1002 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF) PF)) PF) PF)
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T,F,F,T,T] t635 = true := rfl
private def t632 : ShortTree := SN (some h633) t634 t635
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T,F,F,T] t632 = true := checkShortTree_node_of h633_ok t634_ok t635_ok
private def t629 : ShortTree := SN (some h630) t631 t632
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T,F,F] t629 = true := checkShortTree_node_of h630_ok t631_ok t632_ok
private def h637 : HereWit := (HS (SW 1003 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,F,T,F,T] h637 = true := rfl
private def t638 : ShortTree := PF
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T,F,T,F] t638 = true := rfl
private def t639 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1004 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1005 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1006 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1007 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1008 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF) PF))) PF) PF)
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T,F,T,T] t639 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t639
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T,F,T] t636 = true := checkShortTree_node_of h637_ok t638_ok t639_ok
private def t627 : ShortTree := SN (some h628) t629 t636
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T,F] t627 = true := checkShortTree_node_of h628_ok t629_ok t636_ok
private def t640 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1009 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1010 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1011 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1012 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SL (HS (SW 1013 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T,T] t640 = true := rfl
private def t625 : ShortTree := SN (some h626) t627 t640
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F,T] t625 = true := checkShortTree_node_of h626_ok t627_ok t640_ok
private def t622 : ShortTree := SN (some h623) t624 t625
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,F] t622 = true := checkShortTree_node_of h623_ok t624_ok t625_ok
private def h642 : HereWit := (HS (SW 1014 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h642_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,T] h642 = true := rfl
private def t643 : ShortTree := (PL 0 1)
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T,F] t643 = true := rfl
private def h645 : HereWit := (DF 0)
private theorem h645_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,T,T] h645 = true := rfl
private def h647 : HereWit := (DF 0)
private theorem h647_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,T,T,F] h647 = true := rfl
private def h649 : HereWit := (HS (SW 1015 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h649_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,T,T,F,F] h649 = true := rfl
private def t650 : ShortTree := PF
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T,T,F,F,F] t650 = true := rfl
private def h652 : HereWit := (HS (SW 1016 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h652_ok : checkHereWit certSigmaS10Tbl st_990 1 [F,T,T,F,F,T] h652 = true := rfl
private def t653 : ShortTree := (SN (some (HS (SW 1017 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (PL 0 1) (SN (some (HS (SW 1018 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1019 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SL (HS (SW 1020 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])))) PF) PF)))
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T,T,F,F,T,F] t653 = true := rfl
private def t654 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1021 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1022 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF) PF)) PF) PF)
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T,T,F,F,T,T] t654 = true := rfl
private def t651 : ShortTree := SN (some h652) t653 t654
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T,T,F,F,T] t651 = true := checkShortTree_node_of h652_ok t653_ok t654_ok
private def t648 : ShortTree := SN (some h649) t650 t651
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T,T,F,F] t648 = true := checkShortTree_node_of h649_ok t650_ok t651_ok
private def t655 : ShortTree := PF
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T,T,F,T] t655 = true := rfl
private def t646 : ShortTree := SN (some h647) t648 t655
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T,T,F] t646 = true := checkShortTree_node_of h647_ok t648_ok t655_ok
private def t656 : ShortTree := PF
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T,T,T] t656 = true := rfl
private def t644 : ShortTree := SN (some h645) t646 t656
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T,T] t644 = true := checkShortTree_node_of h645_ok t646_ok t656_ok
private def t641 : ShortTree := SN (some h642) t643 t644
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F,T] t641 = true := checkShortTree_node_of h642_ok t643_ok t644_ok
private def t620 : ShortTree := SN (some h621) t622 t641
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_990 1 T [F] t620 = true := checkShortTree_node_of h621_ok t622_ok t641_ok
private def h658 : HereWit := (DF 0)
private theorem h658_ok : checkHereWit certSigmaS10Tbl st_990 1 [T] h658 = true := rfl
private def h660 : HereWit := (DF 0)
private theorem h660_ok : checkHereWit certSigmaS10Tbl st_990 1 [T,F] h660 = true := rfl
private def h662 : HereWit := (HS (SW 1023 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h662_ok : checkHereWit certSigmaS10Tbl st_990 1 [T,F,F] h662 = true := rfl
private def t663 : ShortTree := PF
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F,F,F] t663 = true := rfl
private def h665 : HereWit := (HS (SW 1024 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h665_ok : checkHereWit certSigmaS10Tbl st_990 1 [T,F,F,T] h665 = true := rfl
private def h667 : HereWit := (HS (SW 1025 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h667_ok : checkHereWit certSigmaS10Tbl st_990 1 [T,F,F,T,F] h667 = true := rfl
private def h669 : HereWit := (HS (SW 1026 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h669_ok : checkHereWit certSigmaS10Tbl st_990 1 [T,F,F,T,F,F] h669 = true := rfl
private def t670 : ShortTree := PF
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F,F,T,F,F,F] t670 = true := rfl
private def t671 : ShortTree := (SN (some (HS (SW 1027 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SN (some (HS (SW 1028 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1029 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1030 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1031 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F,F,T,F,F,T] t671 = true := rfl
private def t668 : ShortTree := SN (some h669) t670 t671
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F,F,T,F,F] t668 = true := checkShortTree_node_of h669_ok t670_ok t671_ok
private def t672 : ShortTree := (SN (some (HS (SW 1032 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1033 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1034 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (PL 0 1) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F,F,T,F,T] t672 = true := rfl
private def t666 : ShortTree := SN (some h667) t668 t672
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F,F,T,F] t666 = true := checkShortTree_node_of h667_ok t668_ok t672_ok
private def t673 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1035 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1036 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1037 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (HS (SW 1038 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F,F,T,T] t673 = true := rfl
private def t664 : ShortTree := SN (some h665) t666 t673
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F,F,T] t664 = true := checkShortTree_node_of h665_ok t666_ok t673_ok
private def t661 : ShortTree := SN (some h662) t663 t664
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F,F] t661 = true := checkShortTree_node_of h662_ok t663_ok t664_ok
private def t674 : ShortTree := (PL 0 1)
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F,T] t674 = true := rfl
private def t659 : ShortTree := SN (some h660) t661 t674
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,F] t659 = true := checkShortTree_node_of h660_ok t661_ok t674_ok
private def t675 : ShortTree := (PL 0 1)
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T,T] t675 = true := rfl
private def t657 : ShortTree := SN (some h658) t659 t675
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_990 1 T [T] t657 = true := checkShortTree_node_of h658_ok t659_ok t675_ok
private def t619 : ShortTree := SN none t620 t657
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_990 1 T [] t619 = true := checkShortTree_node_of rfl t620_ok t657_ok
private theorem st_990_ok : ∃ st mv, certSigmaS10Tbl.get 990 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_990) (mv := MF 1 T (LS (SW 1835 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t619) rfl (checkSigmaMove_freeze_of rfl rfl t619_ok)

private def st_991 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T] [T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T] [T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T]] [T] [])] 0)
private def t677 : ShortTree := (PL 0 0)
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_991 0 T [F] t677 = true := rfl
private def h679 : HereWit := (DF 0)
private theorem h679_ok : checkHereWit certSigmaS10Tbl st_991 0 [T] h679 = true := rfl
private def h681 : HereWit := (DF 0)
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_991 0 [T,F] h681 = true := rfl
private def h683 : HereWit := (HS (SW 1837 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h683_ok : checkHereWit certSigmaS10Tbl st_991 0 [T,F,F] h683 = true := rfl
private def t684 : ShortTree := PF
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_991 0 T [T,F,F,F] t684 = true := rfl
private def h686 : HereWit := (DF 1)
private theorem h686_ok : checkHereWit certSigmaS10Tbl st_991 0 [T,F,F,T] h686 = true := rfl
private def t687 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_991 0 T [T,F,F,T,F] t687 = true := rfl
private def t688 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1838 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_991 0 T [T,F,F,T,T] t688 = true := rfl
private def t685 : ShortTree := SN (some h686) t687 t688
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_991 0 T [T,F,F,T] t685 = true := checkShortTree_node_of h686_ok t687_ok t688_ok
private def t682 : ShortTree := SN (some h683) t684 t685
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_991 0 T [T,F,F] t682 = true := checkShortTree_node_of h683_ok t684_ok t685_ok
private def t689 : ShortTree := (PL 0 0)
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_991 0 T [T,F,T] t689 = true := rfl
private def t680 : ShortTree := SN (some h681) t682 t689
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_991 0 T [T,F] t680 = true := checkShortTree_node_of h681_ok t682_ok t689_ok
private def t690 : ShortTree := (PL 0 0)
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_991 0 T [T,T] t690 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t690
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_991 0 T [T] t678 = true := checkShortTree_node_of h679_ok t680_ok t690_ok
private def t676 : ShortTree := SN none t677 t678
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_991 0 T [] t676 = true := checkShortTree_node_of rfl t677_ok t678_ok
private theorem st_991_ok : ∃ st mv, certSigmaS10Tbl.get 991 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_991) (mv := MF 0 T (LS (SW 1836 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t676) rfl (checkSigmaMove_freeze_of rfl rfl t676_ok)

private def st_992 : SState := (SS [(SF [0] [] [T,F,F,T] [T,F,F]),(SF [0,0] [[T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T] [T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T] [T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T]] [T] [])] 0)
private def h693 : HereWit := (DF 0)
private theorem h693_ok : checkHereWit certSigmaS10Tbl st_992 0 [F] h693 = true := rfl
private def h695 : HereWit := (DF 0)
private theorem h695_ok : checkHereWit certSigmaS10Tbl st_992 0 [F,F] h695 = true := rfl
private def t696 : ShortTree := PF
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_992 0 F [F,F,F] t696 = true := rfl
private def h698 : HereWit := (HS (SW 1840 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h698_ok : checkHereWit certSigmaS10Tbl st_992 0 [T,F,F] h698 = true := rfl
private def t699 : ShortTree := (PR 0 0)
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_992 0 F [F,T,F,F] t699 = true := rfl
private def t700 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 1841 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) (PR 0 0)) PF)
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_992 0 F [T,T,F,F] t700 = true := rfl
private def t697 : ShortTree := SN (some h698) t699 t700
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_992 0 F [T,F,F] t697 = true := checkShortTree_node_of h698_ok t699_ok t700_ok
private def t694 : ShortTree := SN (some h695) t696 t697
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_992 0 F [F,F] t694 = true := checkShortTree_node_of h695_ok t696_ok t697_ok
private def t701 : ShortTree := (PR 0 0)
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_992 0 F [T,F] t701 = true := rfl
private def t692 : ShortTree := SN (some h693) t694 t701
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_992 0 F [F] t692 = true := checkShortTree_node_of h693_ok t694_ok t701_ok
private def h703 : HereWit := (DF 0)
private theorem h703_ok : checkHereWit certSigmaS10Tbl st_992 0 [T] h703 = true := rfl
private def h705 : HereWit := (HS (SW 1842 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h705_ok : checkHereWit certSigmaS10Tbl st_992 0 [F,T] h705 = true := rfl
private def h707 : HereWit := (HS (SW 1843 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h707_ok : checkHereWit certSigmaS10Tbl st_992 0 [F,F,T] h707 = true := rfl
private def t708 : ShortTree := PF
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_992 0 F [F,F,F,T] t708 = true := rfl
private def h710 : HereWit := (DF 0)
private theorem h710_ok : checkHereWit certSigmaS10Tbl st_992 0 [T,F,F,T] h710 = true := rfl
private def t711 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_992 0 F [F,T,F,F,T] t711 = true := rfl
private def t712 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1844 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF)) PF)
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_992 0 F [T,T,F,F,T] t712 = true := rfl
private def t709 : ShortTree := SN (some h710) t711 t712
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_992 0 F [T,F,F,T] t709 = true := checkShortTree_node_of h710_ok t711_ok t712_ok
private def t706 : ShortTree := SN (some h707) t708 t709
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_992 0 F [F,F,T] t706 = true := checkShortTree_node_of h707_ok t708_ok t709_ok
private def t713 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF)) PF))) PF) PF)
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_992 0 F [T,F,T] t713 = true := rfl
private def t704 : ShortTree := SN (some h705) t706 t713
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_992 0 F [F,T] t704 = true := checkShortTree_node_of h705_ok t706_ok t713_ok
private def t714 : ShortTree := (PR 0 0)
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_992 0 F [T,T] t714 = true := rfl
private def t702 : ShortTree := SN (some h703) t704 t714
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_992 0 F [T] t702 = true := checkShortTree_node_of h703_ok t704_ok t714_ok
private def t691 : ShortTree := SN none t692 t702
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_992 0 F [] t691 = true := checkShortTree_node_of rfl t692_ok t702_ok
private theorem st_992_ok : ∃ st mv, certSigmaS10Tbl.get 992 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_992) (mv := MF 0 F (LS (SW 1839 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t691) rfl (checkSigmaMove_freeze_of rfl rfl t691_ok)

private def st_993 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T] [T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T]] [T] [])] 0)
private def h717 : HereWit := (DF 0)
private theorem h717_ok : checkHereWit certSigmaS10Tbl st_993 0 [F] h717 = true := rfl
private def h719 : HereWit := (HS (SW 1843 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h719_ok : checkHereWit certSigmaS10Tbl st_993 0 [F,F] h719 = true := rfl
private def t720 : ShortTree := PF
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_993 0 T [F,F,F] t720 = true := rfl
private def t721 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_993 0 T [F,F,T] t721 = true := rfl
private def t718 : ShortTree := SN (some h719) t720 t721
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_993 0 T [F,F] t718 = true := checkShortTree_node_of h719_ok t720_ok t721_ok
private def t722 : ShortTree := (PL 0 0)
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_993 0 T [F,T] t722 = true := rfl
private def t716 : ShortTree := SN (some h717) t718 t722
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_993 0 T [F] t716 = true := checkShortTree_node_of h717_ok t718_ok t722_ok
private def t723 : ShortTree := (PL 0 0)
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_993 0 T [T] t723 = true := rfl
private def t715 : ShortTree := SN none t716 t723
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_993 0 T [] t715 = true := checkShortTree_node_of rfl t716_ok t723_ok
private theorem st_993_ok : ∃ st mv, certSigmaS10Tbl.get 993 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_993) (mv := MF 0 T (LS (SW 1845 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t715) rfl (checkSigmaMove_freeze_of rfl rfl t715_ok)

private def st_994 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T]] [T] [])] 0)
private def t725 : ShortTree := (PL 0 0)
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_994 0 T [F] t725 = true := rfl
private def h727 : HereWit := (DF 0)
private theorem h727_ok : checkHereWit certSigmaS10Tbl st_994 0 [T] h727 = true := rfl
private def h729 : HereWit := (DF 0)
private theorem h729_ok : checkHereWit certSigmaS10Tbl st_994 0 [T,F] h729 = true := rfl
private def h731 : HereWit := (DF 0)
private theorem h731_ok : checkHereWit certSigmaS10Tbl st_994 0 [T,F,F] h731 = true := rfl
private def t732 : ShortTree := PF
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_994 0 T [T,F,F,F] t732 = true := rfl
private def h734 : HereWit := (DF 1)
private theorem h734_ok : checkHereWit certSigmaS10Tbl st_994 0 [T,F,F,T] h734 = true := rfl
private def t735 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_994 0 T [T,F,F,T,F] t735 = true := rfl
private def t736 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1847 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_994 0 T [T,F,F,T,T] t736 = true := rfl
private def t733 : ShortTree := SN (some h734) t735 t736
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_994 0 T [T,F,F,T] t733 = true := checkShortTree_node_of h734_ok t735_ok t736_ok
private def t730 : ShortTree := SN (some h731) t732 t733
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_994 0 T [T,F,F] t730 = true := checkShortTree_node_of h731_ok t732_ok t733_ok
private def t737 : ShortTree := (PL 0 0)
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_994 0 T [T,F,T] t737 = true := rfl
private def t728 : ShortTree := SN (some h729) t730 t737
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_994 0 T [T,F] t728 = true := checkShortTree_node_of h729_ok t730_ok t737_ok
private def t738 : ShortTree := (PL 0 0)
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_994 0 T [T,T] t738 = true := rfl
private def t726 : ShortTree := SN (some h727) t728 t738
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_994 0 T [T] t726 = true := checkShortTree_node_of h727_ok t728_ok t738_ok
private def t724 : ShortTree := SN none t725 t726
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_994 0 T [] t724 = true := checkShortTree_node_of rfl t725_ok t726_ok
private theorem st_994_ok : ∃ st mv, certSigmaS10Tbl.get 994 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_994) (mv := MF 0 T (LS (SW 1846 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t724) rfl (checkSigmaMove_freeze_of rfl rfl t724_ok)

private def st_995 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T]] [T] [])] 0)
private def t740 : ShortTree := (PR 0 0)
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_995 0 F [F] t740 = true := rfl
private def h742 : HereWit := (DF 0)
private theorem h742_ok : checkHereWit certSigmaS10Tbl st_995 0 [T] h742 = true := rfl
private def h744 : HereWit := (DF 0)
private theorem h744_ok : checkHereWit certSigmaS10Tbl st_995 0 [F,T] h744 = true := rfl
private def h746 : HereWit := (DF 0)
private theorem h746_ok : checkHereWit certSigmaS10Tbl st_995 0 [F,F,T] h746 = true := rfl
private def t747 : ShortTree := PF
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_995 0 F [F,F,F,T] t747 = true := rfl
private def h749 : HereWit := (DF 0)
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_995 0 [T,F,F,T] h749 = true := rfl
private def t750 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_995 0 F [F,T,F,F,T] t750 = true := rfl
private def t751 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1849 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (SN (some (DF 0)) (SL (HS (SW 1850 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF))) PF) PF)) PF)
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_995 0 F [T,T,F,F,T] t751 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t751
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_995 0 F [T,F,F,T] t748 = true := checkShortTree_node_of h749_ok t750_ok t751_ok
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_995 0 F [F,F,T] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def t752 : ShortTree := (PR 0 0)
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_995 0 F [T,F,T] t752 = true := rfl
private def t743 : ShortTree := SN (some h744) t745 t752
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_995 0 F [F,T] t743 = true := checkShortTree_node_of h744_ok t745_ok t752_ok
private def t753 : ShortTree := (PR 0 0)
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_995 0 F [T,T] t753 = true := rfl
private def t741 : ShortTree := SN (some h742) t743 t753
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_995 0 F [T] t741 = true := checkShortTree_node_of h742_ok t743_ok t753_ok
private def t739 : ShortTree := SN none t740 t741
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_995 0 F [] t739 = true := checkShortTree_node_of rfl t740_ok t741_ok
private theorem st_995_ok : ∃ st mv, certSigmaS10Tbl.get 995 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_995) (mv := MF 0 F (LS (SW 1848 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t739) rfl (checkSigmaMove_freeze_of rfl rfl t739_ok)

private def sl56 : List SigmaMove := [
  (MF 0 T (LS (SW 1851 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl56_ok : checkSigmaMoveSlice certSigmaS10Tbl 996 sl56 = true := rfl

private def st_997 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T]] [T] [])] 0)
private def t755 : ShortTree := (PL 0 0)
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_997 0 T [F] t755 = true := rfl
private def h757 : HereWit := (DF 0)
private theorem h757_ok : checkHereWit certSigmaS10Tbl st_997 0 [T] h757 = true := rfl
private def h759 : HereWit := (DF 0)
private theorem h759_ok : checkHereWit certSigmaS10Tbl st_997 0 [T,F] h759 = true := rfl
private def h761 : HereWit := (DF 0)
private theorem h761_ok : checkHereWit certSigmaS10Tbl st_997 0 [T,F,F] h761 = true := rfl
private def t762 : ShortTree := PF
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_997 0 T [T,F,F,F] t762 = true := rfl
private def h764 : HereWit := (DF 0)
private theorem h764_ok : checkHereWit certSigmaS10Tbl st_997 0 [T,F,F,T] h764 = true := rfl
private def t765 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1853 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_997 0 T [T,F,F,T,F] t765 = true := rfl
private def t766 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_997 0 T [T,F,F,T,T] t766 = true := rfl
private def t763 : ShortTree := SN (some h764) t765 t766
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_997 0 T [T,F,F,T] t763 = true := checkShortTree_node_of h764_ok t765_ok t766_ok
private def t760 : ShortTree := SN (some h761) t762 t763
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_997 0 T [T,F,F] t760 = true := checkShortTree_node_of h761_ok t762_ok t763_ok
private def t767 : ShortTree := (PL 0 0)
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_997 0 T [T,F,T] t767 = true := rfl
private def t758 : ShortTree := SN (some h759) t760 t767
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_997 0 T [T,F] t758 = true := checkShortTree_node_of h759_ok t760_ok t767_ok
private def t768 : ShortTree := (PL 0 0)
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_997 0 T [T,T] t768 = true := rfl
private def t756 : ShortTree := SN (some h757) t758 t768
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_997 0 T [T] t756 = true := checkShortTree_node_of h757_ok t758_ok t768_ok
private def t754 : ShortTree := SN none t755 t756
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_997 0 T [] t754 = true := checkShortTree_node_of rfl t755_ok t756_ok
private theorem st_997_ok : ∃ st mv, certSigmaS10Tbl.get 997 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_997) (mv := MF 0 T (LS (SW 1852 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t754) rfl (checkSigmaMove_freeze_of rfl rfl t754_ok)

private def st_998 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T]] [T] [])] 0)
private def t770 : ShortTree := (PR 0 0)
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_998 0 F [F] t770 = true := rfl
private def h772 : HereWit := (DF 0)
private theorem h772_ok : checkHereWit certSigmaS10Tbl st_998 0 [T] h772 = true := rfl
private def h774 : HereWit := (DF 0)
private theorem h774_ok : checkHereWit certSigmaS10Tbl st_998 0 [F,T] h774 = true := rfl
private def h776 : HereWit := (DF 0)
private theorem h776_ok : checkHereWit certSigmaS10Tbl st_998 0 [F,F,T] h776 = true := rfl
private def t777 : ShortTree := PF
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_998 0 F [F,F,F,T] t777 = true := rfl
private def h779 : HereWit := (DF 0)
private theorem h779_ok : checkHereWit certSigmaS10Tbl st_998 0 [T,F,F,T] h779 = true := rfl
private def t780 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_998 0 F [F,T,F,F,T] t780 = true := rfl
private def t781 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1855 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_998 0 F [T,T,F,F,T] t781 = true := rfl
private def t778 : ShortTree := SN (some h779) t780 t781
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_998 0 F [T,F,F,T] t778 = true := checkShortTree_node_of h779_ok t780_ok t781_ok
private def t775 : ShortTree := SN (some h776) t777 t778
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_998 0 F [F,F,T] t775 = true := checkShortTree_node_of h776_ok t777_ok t778_ok
private def t782 : ShortTree := (PR 0 0)
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_998 0 F [T,F,T] t782 = true := rfl
private def t773 : ShortTree := SN (some h774) t775 t782
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_998 0 F [F,T] t773 = true := checkShortTree_node_of h774_ok t775_ok t782_ok
private def t783 : ShortTree := (PR 0 0)
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_998 0 F [T,T] t783 = true := rfl
private def t771 : ShortTree := SN (some h772) t773 t783
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_998 0 F [T] t771 = true := checkShortTree_node_of h772_ok t773_ok t783_ok
private def t769 : ShortTree := SN none t770 t771
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_998 0 F [] t769 = true := checkShortTree_node_of rfl t770_ok t771_ok
private theorem st_998_ok : ∃ st mv, certSigmaS10Tbl.get 998 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_998) (mv := MF 0 F (LS (SW 1854 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t769) rfl (checkSigmaMove_freeze_of rfl rfl t769_ok)

private def st_999 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 0)
private def t785 : ShortTree := (PR 0 0)
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_999 0 F [F] t785 = true := rfl
private def h787 : HereWit := (DF 0)
private theorem h787_ok : checkHereWit certSigmaS10Tbl st_999 0 [T] h787 = true := rfl
private def h789 : HereWit := (DF 0)
private theorem h789_ok : checkHereWit certSigmaS10Tbl st_999 0 [F,T] h789 = true := rfl
private def h791 : HereWit := (DF 0)
private theorem h791_ok : checkHereWit certSigmaS10Tbl st_999 0 [F,F,T] h791 = true := rfl
private def t792 : ShortTree := PF
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_999 0 F [F,F,F,T] t792 = true := rfl
private def h794 : HereWit := (DF 0)
private theorem h794_ok : checkHereWit certSigmaS10Tbl st_999 0 [T,F,F,T] h794 = true := rfl
private def t795 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_999 0 F [F,T,F,F,T] t795 = true := rfl
private def t796 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1857 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF)
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_999 0 F [T,T,F,F,T] t796 = true := rfl
private def t793 : ShortTree := SN (some h794) t795 t796
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_999 0 F [T,F,F,T] t793 = true := checkShortTree_node_of h794_ok t795_ok t796_ok
private def t790 : ShortTree := SN (some h791) t792 t793
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_999 0 F [F,F,T] t790 = true := checkShortTree_node_of h791_ok t792_ok t793_ok
private def t797 : ShortTree := (PR 0 0)
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_999 0 F [T,F,T] t797 = true := rfl
private def t788 : ShortTree := SN (some h789) t790 t797
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_999 0 F [F,T] t788 = true := checkShortTree_node_of h789_ok t790_ok t797_ok
private def t798 : ShortTree := (PR 0 0)
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_999 0 F [T,T] t798 = true := rfl
private def t786 : ShortTree := SN (some h787) t788 t798
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_999 0 F [T] t786 = true := checkShortTree_node_of h787_ok t788_ok t798_ok
private def t784 : ShortTree := SN none t785 t786
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_999 0 F [] t784 = true := checkShortTree_node_of rfl t785_ok t786_ok
private theorem st_999_ok : ∃ st mv, certSigmaS10Tbl.get 999 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_999) (mv := MF 0 F (LS (SW 1856 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t784) rfl (checkSigmaMove_freeze_of rfl rfl t784_ok)

private def sl57 : List SigmaMove := [
  (MF 0 T (LS (SW 1858 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl57_ok : checkSigmaMoveSlice certSigmaS10Tbl 1000 sl57 = true := rfl

private def sl58 : List SigmaMove := [
  (MF 0 T (LS (SW 1859 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl58_ok : checkSigmaMoveSlice certSigmaS10Tbl 1001 sl58 = true := rfl

private def st_1002 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 0)
private def t799 : ShortTree := (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1861 2 1 0 0 [5,1,7,6,2,0,4,3])))) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_1002 0 T [] t799 = true := rfl
private theorem st_1002_ok : ∃ st mv, certSigmaS10Tbl.get 1002 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1002) (mv := MF 0 T (LS (SW 1860 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t799) rfl (checkSigmaMove_freeze_of rfl rfl t799_ok)

private def st_1003 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T]] [T] [])] 0)
private def h802 : HereWit := (DF 0)
private theorem h802_ok : checkHereWit certSigmaS10Tbl st_1003 0 [F] h802 = true := rfl
private def h804 : HereWit := (DF 0)
private theorem h804_ok : checkHereWit certSigmaS10Tbl st_1003 0 [F,F] h804 = true := rfl
private def t805 : ShortTree := PF
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_1003 0 T [F,F,F] t805 = true := rfl
private def h807 : HereWit := (DF 0)
private theorem h807_ok : checkHereWit certSigmaS10Tbl st_1003 0 [F,F,T] h807 = true := rfl
private def t808 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1863 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF) PF))) PF) PF)))
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_1003 0 T [F,F,T,F] t808 = true := rfl
private def t809 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1864 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1865 2 1 0 0 [5,1,7,6,2,0,4,3])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_1003 0 T [F,F,T,T] t809 = true := rfl
private def t806 : ShortTree := SN (some h807) t808 t809
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_1003 0 T [F,F,T] t806 = true := checkShortTree_node_of h807_ok t808_ok t809_ok
private def t803 : ShortTree := SN (some h804) t805 t806
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_1003 0 T [F,F] t803 = true := checkShortTree_node_of h804_ok t805_ok t806_ok
private def t810 : ShortTree := (PL 0 0)
private theorem t810_ok : checkShortTree certSigmaS10Tbl st_1003 0 T [F,T] t810 = true := rfl
private def t801 : ShortTree := SN (some h802) t803 t810
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_1003 0 T [F] t801 = true := checkShortTree_node_of h802_ok t803_ok t810_ok
private def t811 : ShortTree := (PL 0 0)
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_1003 0 T [T] t811 = true := rfl
private def t800 : ShortTree := SN none t801 t811
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_1003 0 T [] t800 = true := checkShortTree_node_of rfl t801_ok t811_ok
private theorem st_1003_ok : ∃ st mv, certSigmaS10Tbl.get 1003 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1003) (mv := MF 0 T (LS (SW 1862 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t800) rfl (checkSigmaMove_freeze_of rfl rfl t800_ok)

private def st_1004 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [T] [])] 0)
private def t813 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1867 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) PF) PF)))
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_1004 0 T [F] t813 = true := rfl
private def h815 : HereWit := (DF 0)
private theorem h815_ok : checkHereWit certSigmaS10Tbl st_1004 0 [T] h815 = true := rfl
private def h817 : HereWit := (DF 0)
private theorem h817_ok : checkHereWit certSigmaS10Tbl st_1004 0 [T,F] h817 = true := rfl
private def h819 : HereWit := (HS (SW 1868 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h819_ok : checkHereWit certSigmaS10Tbl st_1004 0 [T,F,F] h819 = true := rfl
private def t820 : ShortTree := PF
private theorem t820_ok : checkShortTree certSigmaS10Tbl st_1004 0 T [T,F,F,F] t820 = true := rfl
private def t821 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1869 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_1004 0 T [T,F,F,T] t821 = true := rfl
private def t818 : ShortTree := SN (some h819) t820 t821
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_1004 0 T [T,F,F] t818 = true := checkShortTree_node_of h819_ok t820_ok t821_ok
private def t822 : ShortTree := (PL 0 0)
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_1004 0 T [T,F,T] t822 = true := rfl
private def t816 : ShortTree := SN (some h817) t818 t822
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_1004 0 T [T,F] t816 = true := checkShortTree_node_of h817_ok t818_ok t822_ok
private def t823 : ShortTree := (PL 0 0)
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_1004 0 T [T,T] t823 = true := rfl
private def t814 : ShortTree := SN (some h815) t816 t823
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_1004 0 T [T] t814 = true := checkShortTree_node_of h815_ok t816_ok t823_ok
private def t812 : ShortTree := SN none t813 t814
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_1004 0 T [] t812 = true := checkShortTree_node_of rfl t813_ok t814_ok
private theorem st_1004_ok : ∃ st mv, certSigmaS10Tbl.get 1004 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1004) (mv := MF 0 T (LS (SW 1866 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t812) rfl (checkSigmaMove_freeze_of rfl rfl t812_ok)

private def st_1005 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 0)
private def h826 : HereWit := (DF 0)
private theorem h826_ok : checkHereWit certSigmaS10Tbl st_1005 0 [F] h826 = true := rfl
private def h828 : HereWit := (HS (SW 1844 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h828_ok : checkHereWit certSigmaS10Tbl st_1005 0 [F,F] h828 = true := rfl
private def t829 : ShortTree := PF
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_1005 0 T [F,F,F] t829 = true := rfl
private def h831 : HereWit := (DF 0)
private theorem h831_ok : checkHereWit certSigmaS10Tbl st_1005 0 [F,F,T] h831 = true := rfl
private def t832 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1855 1 2 0 0 [0,2,3,4,1,5,6,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0))
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_1005 0 T [F,F,T,F] t832 = true := rfl
private def t833 : ShortTree := (PL 0 0)
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_1005 0 T [F,F,T,T] t833 = true := rfl
private def t830 : ShortTree := SN (some h831) t832 t833
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_1005 0 T [F,F,T] t830 = true := checkShortTree_node_of h831_ok t832_ok t833_ok
private def t827 : ShortTree := SN (some h828) t829 t830
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_1005 0 T [F,F] t827 = true := checkShortTree_node_of h828_ok t829_ok t830_ok
private def t834 : ShortTree := (PL 0 0)
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_1005 0 T [F,T] t834 = true := rfl
private def t825 : ShortTree := SN (some h826) t827 t834
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_1005 0 T [F] t825 = true := checkShortTree_node_of h826_ok t827_ok t834_ok
private def t835 : ShortTree := (PL 0 0)
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_1005 0 T [T] t835 = true := rfl
private def t824 : ShortTree := SN none t825 t835
private theorem t824_ok : checkShortTree certSigmaS10Tbl st_1005 0 T [] t824 = true := checkShortTree_node_of rfl t825_ok t835_ok
private theorem st_1005_ok : ∃ st mv, certSigmaS10Tbl.get 1005 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1005) (mv := MF 0 T (LS (SW 1870 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t824) rfl (checkSigmaMove_freeze_of rfl rfl t824_ok)

private def st_1006 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] [])] 0)
private def t836 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1872 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_1006 0 T [] t836 = true := rfl
private theorem st_1006_ok : ∃ st mv, certSigmaS10Tbl.get 1006 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1006) (mv := MF 0 T (LS (SW 1871 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t836) rfl (checkSigmaMove_freeze_of rfl rfl t836_ok)

private def st_1007 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] [])] 0)
private def t837 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1874 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_1007 0 T [] t837 = true := rfl
private theorem st_1007_ok : ∃ st mv, certSigmaS10Tbl.get 1007 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1007) (mv := MF 0 T (LS (SW 1873 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t837) rfl (checkSigmaMove_freeze_of rfl rfl t837_ok)

theorem sigmaS10P11_ok :
    ∀ i, 820 ≤ i → i < 1008 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 894
  · 
    by_cases h1 : i < 854
    · 
      by_cases h2 : i < 837
      · 
        by_cases h3 : i < 828
        · 
          by_cases h4 : i < 824
          · 
            by_cases h5 : i < 822
            · 
              by_cases h6 : i < 821
              · exact (by omega : 820 = i) ▸ st_820_ok
              · exact (by omega : 821 = i) ▸ st_821_ok
            · 
              by_cases h7 : i < 823
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 823; omega)
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 824; omega)
          · 
            by_cases h8 : i < 826
            · 
              by_cases h9 : i < 825
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 825; omega)
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 826; omega)
            · 
              by_cases h10 : i < 827
              · exact (by omega : 826 = i) ▸ st_826_ok
              · exact (by omega : 827 = i) ▸ st_827_ok
        · 
          by_cases h11 : i < 832
          · 
            by_cases h12 : i < 830
            · 
              by_cases h13 : i < 829
              · exact (by omega : 828 = i) ▸ st_828_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 830; omega)
            · 
              by_cases h14 : i < 831
              · exact (by omega : 830 = i) ▸ st_830_ok
              · exact (by omega : 831 = i) ▸ st_831_ok
          · 
            by_cases h15 : i < 834
            · 
              by_cases h16 : i < 833
              · exact (by omega : 832 = i) ▸ st_832_ok
              · exact (by omega : 833 = i) ▸ st_833_ok
            · 
              by_cases h17 : i < 835
              · exact (by omega : 834 = i) ▸ st_834_ok
              · 
                by_cases h18 : i < 836
                · exact (by omega : 835 = i) ▸ st_835_ok
                · exact (by omega : 836 = i) ▸ st_836_ok
      · 
        by_cases h19 : i < 845
        · 
          by_cases h20 : i < 841
          · 
            by_cases h21 : i < 839
            · 
              by_cases h22 : i < 838
              · exact (by omega : 837 = i) ▸ st_837_ok
              · exact (by omega : 838 = i) ▸ st_838_ok
            · 
              by_cases h23 : i < 840
              · exact (by omega : 839 = i) ▸ st_839_ok
              · exact (by omega : 840 = i) ▸ st_840_ok
          · 
            by_cases h24 : i < 843
            · 
              by_cases h25 : i < 842
              · exact (by omega : 841 = i) ▸ st_841_ok
              · exact (by omega : 842 = i) ▸ st_842_ok
            · 
              by_cases h26 : i < 844
              · exact (by omega : 843 = i) ▸ st_843_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 845; omega)
        · 
          by_cases h27 : i < 849
          · 
            by_cases h28 : i < 847
            · 
              by_cases h29 : i < 846
              · exact (by omega : 845 = i) ▸ st_845_ok
              · exact (by omega : 846 = i) ▸ st_846_ok
            · 
              by_cases h30 : i < 848
              · exact (by omega : 847 = i) ▸ st_847_ok
              · exact (by omega : 848 = i) ▸ st_848_ok
          · 
            by_cases h31 : i < 851
            · 
              by_cases h32 : i < 850
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 850; omega)
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 851; omega)
            · 
              by_cases h33 : i < 852
              · exact (by omega : 851 = i) ▸ st_851_ok
              · 
                by_cases h34 : i < 853
                · exact (by omega : 852 = i) ▸ st_852_ok
                · exact (by omega : 853 = i) ▸ st_853_ok
    · 
      by_cases h35 : i < 871
      · 
        by_cases h36 : i < 862
        · 
          by_cases h37 : i < 858
          · 
            by_cases h38 : i < 856
            · 
              by_cases h39 : i < 855
              · exact (by omega : 854 = i) ▸ st_854_ok
              · exact (by omega : 855 = i) ▸ st_855_ok
            · 
              by_cases h40 : i < 857
              · exact (by omega : 856 = i) ▸ st_856_ok
              · exact (by omega : 857 = i) ▸ st_857_ok
          · 
            by_cases h41 : i < 860
            · 
              by_cases h42 : i < 859
              · exact (by omega : 858 = i) ▸ st_858_ok
              · exact (by omega : 859 = i) ▸ st_859_ok
            · 
              by_cases h43 : i < 861
              · exact (by omega : 860 = i) ▸ st_860_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 862; omega)
        · 
          by_cases h44 : i < 866
          · 
            by_cases h45 : i < 864
            · 
              by_cases h46 : i < 863
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 863; omega)
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 864; omega)
            · 
              by_cases h47 : i < 865
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 865; omega)
              · exact (by omega : 865 = i) ▸ st_865_ok
          · 
            by_cases h48 : i < 868
            · 
              by_cases h49 : i < 867
              · exact (by omega : 866 = i) ▸ st_866_ok
              · exact (by omega : 867 = i) ▸ st_867_ok
            · 
              by_cases h50 : i < 869
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 869; omega)
              · 
                by_cases h51 : i < 870
                · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 870; omega)
                · exact (by omega : 870 = i) ▸ st_870_ok
      · 
        by_cases h52 : i < 879
        · 
          by_cases h53 : i < 875
          · 
            by_cases h54 : i < 873
            · 
              by_cases h55 : i < 872
              · exact (by omega : 871 = i) ▸ st_871_ok
              · exact (by omega : 872 = i) ▸ st_872_ok
            · 
              by_cases h56 : i < 874
              · exact (by omega : 873 = i) ▸ st_873_ok
              · exact (by omega : 874 = i) ▸ st_874_ok
          · 
            by_cases h57 : i < 877
            · 
              by_cases h58 : i < 876
              · exact (by omega : 875 = i) ▸ st_875_ok
              · exact (by omega : 876 = i) ▸ st_876_ok
            · 
              by_cases h59 : i < 878
              · exact (by omega : 877 = i) ▸ st_877_ok
              · exact (by omega : 878 = i) ▸ st_878_ok
        · 
          by_cases h60 : i < 886
          · 
            by_cases h61 : i < 881
            · 
              by_cases h62 : i < 880
              · exact (by omega : 879 = i) ▸ st_879_ok
              · exact (by omega : 880 = i) ▸ st_880_ok
            · 
              by_cases h63 : i < 884
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 884; omega)
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 886; omega)
          · 
            by_cases h64 : i < 890
            · 
              by_cases h65 : i < 889
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 889; omega)
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 890; omega)
            · 
              by_cases h66 : i < 891
              · exact (by omega : 890 = i) ▸ st_890_ok
              · 
                by_cases h67 : i < 892
                · exact (by omega : 891 = i) ▸ st_891_ok
                · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 894; omega)
  · 
    by_cases h68 : i < 955
    · 
      by_cases h69 : i < 926
      · 
        by_cases h70 : i < 908
        · 
          by_cases h71 : i < 902
          · 
            by_cases h72 : i < 897
            · 
              by_cases h73 : i < 896
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 896; omega)
              · exact (by omega : 896 = i) ▸ st_896_ok
            · 
              by_cases h74 : i < 900
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 900; omega)
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 902; omega)
          · 
            by_cases h75 : i < 906
            · 
              by_cases h76 : i < 905
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 905; omega)
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 906; omega)
            · 
              by_cases h77 : i < 907
              · exact (by omega : 906 = i) ▸ st_906_ok
              · exact (by omega : 907 = i) ▸ st_907_ok
        · 
          by_cases h78 : i < 917
          · 
            by_cases h79 : i < 912
            · 
              by_cases h80 : i < 910
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 910; omega)
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 912; omega)
            · 
              by_cases h81 : i < 913
              · exact (by omega : 912 = i) ▸ st_912_ok
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 917; omega)
          · 
            by_cases h82 : i < 920
            · 
              by_cases h83 : i < 918
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 918; omega)
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 920; omega)
            · 
              by_cases h84 : i < 923
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 923; omega)
              · 
                by_cases h85 : i < 925
                · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 925; omega)
                · exact (by omega : 925 = i) ▸ st_925_ok
      · 
        by_cases h86 : i < 941
        · 
          by_cases h87 : i < 936
          · 
            by_cases h88 : i < 931
            · 
              by_cases h89 : i < 930
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 930; omega)
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 931; omega)
            · 
              by_cases h90 : i < 933
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 933; omega)
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 936; omega)
          · 
            by_cases h91 : i < 939
            · 
              by_cases h92 : i < 938
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 938; omega)
              · exact (by omega : 938 = i) ▸ st_938_ok
            · 
              by_cases h93 : i < 940
              · exact (by omega : 939 = i) ▸ st_939_ok
              · exact (by omega : 940 = i) ▸ st_940_ok
        · 
          by_cases h94 : i < 946
          · 
            by_cases h95 : i < 943
            · 
              by_cases h96 : i < 942
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 942; omega)
              · exact (by omega : 942 = i) ▸ st_942_ok
            · 
              by_cases h97 : i < 944
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 944; omega)
              · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 946; omega)
          · 
            by_cases h98 : i < 950
            · 
              by_cases h99 : i < 949
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 949; omega)
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 950; omega)
            · 
              by_cases h100 : i < 951
              · exact (by omega : 950 = i) ▸ st_950_ok
              · 
                by_cases h101 : i < 952
                · exact (by omega : 951 = i) ▸ st_951_ok
                · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 955; omega)
    · 
      by_cases h102 : i < 991
      · 
        by_cases h103 : i < 972
        · 
          by_cases h104 : i < 964
          · 
            by_cases h105 : i < 959
            · 
              by_cases h106 : i < 957
              · exact sigma_step_of_checkMoveSlice sl42_ok i (by omega) (by change i < 957; omega)
              · exact sigma_step_of_checkMoveSlice sl43_ok i (by omega) (by change i < 959; omega)
            · 
              by_cases h107 : i < 962
              · exact sigma_step_of_checkMoveSlice sl44_ok i (by omega) (by change i < 962; omega)
              · exact sigma_step_of_checkMoveSlice sl45_ok i (by omega) (by change i < 964; omega)
          · 
            by_cases h108 : i < 969
            · 
              by_cases h109 : i < 965
              · exact (by omega : 964 = i) ▸ st_964_ok
              · exact sigma_step_of_checkMoveSlice sl46_ok i (by omega) (by change i < 969; omega)
            · 
              by_cases h110 : i < 970
              · exact sigma_step_of_checkMoveSlice sl47_ok i (by omega) (by change i < 970; omega)
              · exact sigma_step_of_checkMoveSlice sl48_ok i (by omega) (by change i < 972; omega)
        · 
          by_cases h111 : i < 981
          · 
            by_cases h112 : i < 977
            · 
              by_cases h113 : i < 975
              · exact sigma_step_of_checkMoveSlice sl49_ok i (by omega) (by change i < 975; omega)
              · exact sigma_step_of_checkMoveSlice sl50_ok i (by omega) (by change i < 977; omega)
            · 
              by_cases h114 : i < 978
              · exact (by omega : 977 = i) ▸ st_977_ok
              · exact sigma_step_of_checkMoveSlice sl51_ok i (by omega) (by change i < 981; omega)
          · 
            by_cases h115 : i < 985
            · 
              by_cases h116 : i < 983
              · exact sigma_step_of_checkMoveSlice sl52_ok i (by omega) (by change i < 983; omega)
              · exact sigma_step_of_checkMoveSlice sl53_ok i (by omega) (by change i < 985; omega)
            · 
              by_cases h117 : i < 988
              · exact sigma_step_of_checkMoveSlice sl54_ok i (by omega) (by change i < 988; omega)
              · 
                by_cases h118 : i < 990
                · exact sigma_step_of_checkMoveSlice sl55_ok i (by omega) (by change i < 990; omega)
                · exact (by omega : 990 = i) ▸ st_990_ok
      · 
        by_cases h119 : i < 999
        · 
          by_cases h120 : i < 995
          · 
            by_cases h121 : i < 993
            · 
              by_cases h122 : i < 992
              · exact (by omega : 991 = i) ▸ st_991_ok
              · exact (by omega : 992 = i) ▸ st_992_ok
            · 
              by_cases h123 : i < 994
              · exact (by omega : 993 = i) ▸ st_993_ok
              · exact (by omega : 994 = i) ▸ st_994_ok
          · 
            by_cases h124 : i < 997
            · 
              by_cases h125 : i < 996
              · exact (by omega : 995 = i) ▸ st_995_ok
              · exact sigma_step_of_checkMoveSlice sl56_ok i (by omega) (by change i < 997; omega)
            · 
              by_cases h126 : i < 998
              · exact (by omega : 997 = i) ▸ st_997_ok
              · exact (by omega : 998 = i) ▸ st_998_ok
        · 
          by_cases h127 : i < 1003
          · 
            by_cases h128 : i < 1001
            · 
              by_cases h129 : i < 1000
              · exact (by omega : 999 = i) ▸ st_999_ok
              · exact sigma_step_of_checkMoveSlice sl57_ok i (by omega) (by change i < 1001; omega)
            · 
              by_cases h130 : i < 1002
              · exact sigma_step_of_checkMoveSlice sl58_ok i (by omega) (by change i < 1002; omega)
              · exact (by omega : 1002 = i) ▸ st_1002_ok
          · 
            by_cases h131 : i < 1005
            · 
              by_cases h132 : i < 1004
              · exact (by omega : 1003 = i) ▸ st_1003_ok
              · exact (by omega : 1004 = i) ▸ st_1004_ok
            · 
              by_cases h133 : i < 1006
              · exact (by omega : 1005 = i) ▸ st_1005_ok
              · 
                by_cases h134 : i < 1007
                · exact (by omega : 1006 = i) ▸ st_1006_ok
                · exact (by omega : 1007 = i) ▸ st_1007_ok

end SigmaS10P11

end XYXAvoid
