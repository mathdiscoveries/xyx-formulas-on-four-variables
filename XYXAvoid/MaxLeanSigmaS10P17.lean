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
# Pure-Kernel `W_sigma` Verification Part 17 for `S10` (states 1549..1662)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P17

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

private def st_1549 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F]] [F] [])] 1)
private def t0 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_1549 1 T [] t0 = true := rfl
private theorem st_1549_ok : ∃ st mv, certSigmaS10Tbl.get 1549 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1549) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1550 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [F] [])] 1)
private def t1 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_1550 1 T [] t1 = true := rfl
private theorem st_1550_ok : ∃ st mv, certSigmaS10Tbl.get 1550 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1550) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t1) rfl (checkSigmaMove_freeze_of rfl rfl t1_ok)

private def st_1551 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F]] [F] [])] 1)
private def t3 : ShortTree := (PR 4 0)
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [F] t3 = true := rfl
private def h5 : HereWit := (DF 4)
private theorem h5_ok : checkHereWit certSigmaS10Tbl st_1551 1 [T] h5 = true := rfl
private def h7 : HereWit := (DF 4)
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_1551 1 [F,T] h7 = true := rfl
private def h9 : HereWit := (DF 2)
private theorem h9_ok : checkHereWit certSigmaS10Tbl st_1551 1 [F,F,T] h9 = true := rfl
private def t10 : ShortTree := PF
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [F,F,F,T] t10 = true := rfl
private def h12 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h12_ok : checkHereWit certSigmaS10Tbl st_1551 1 [T,F,F,T] h12 = true := rfl
private def t13 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [F,T,F,F,T] t13 = true := rfl
private def t14 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [T,T,F,F,T] t14 = true := rfl
private def t11 : ShortTree := SN (some h12) t13 t14
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [T,F,F,T] t11 = true := checkShortTree_node_of h12_ok t13_ok t14_ok
private def t8 : ShortTree := SN (some h9) t10 t11
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [F,F,T] t8 = true := checkShortTree_node_of h9_ok t10_ok t11_ok
private def t15 : ShortTree := (PR 2 2)
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [T,F,T] t15 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t15
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t15_ok
private def t16 : ShortTree := (PR 4 0)
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [T,T] t16 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t16
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [T] t4 = true := checkShortTree_node_of h5_ok t6_ok t16_ok
private def t2 : ShortTree := SN none t3 t4
private theorem t2_ok : checkShortTree certSigmaS10Tbl st_1551 1 F [] t2 = true := checkShortTree_node_of rfl t3_ok t4_ok
private theorem st_1551_ok : ∃ st mv, certSigmaS10Tbl.get 1551 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1551) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t2) rfl (checkSigmaMove_freeze_of rfl rfl t2_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 1552 sl0 = true := rfl

private def st_1554 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 1)
private def t18 : ShortTree := (PL 4 0)
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [F] t18 = true := rfl
private def h20 : HereWit := (DF 4)
private theorem h20_ok : checkHereWit certSigmaS10Tbl st_1554 1 [T] h20 = true := rfl
private def h22 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h22_ok : checkHereWit certSigmaS10Tbl st_1554 1 [T,F] h22 = true := rfl
private def h24 : HereWit := (DF 2)
private theorem h24_ok : checkHereWit certSigmaS10Tbl st_1554 1 [T,F,F] h24 = true := rfl
private def t25 : ShortTree := PF
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [T,F,F,F] t25 = true := rfl
private def h27 : HereWit := (DF 4)
private theorem h27_ok : checkHereWit certSigmaS10Tbl st_1554 1 [T,F,F,T] h27 = true := rfl
private def t28 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [T,F,F,T,F] t28 = true := rfl
private def t29 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [T,F,F,T,T] t29 = true := rfl
private def t26 : ShortTree := SN (some h27) t28 t29
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [T,F,F,T] t26 = true := checkShortTree_node_of h27_ok t28_ok t29_ok
private def t23 : ShortTree := SN (some h24) t25 t26
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [T,F,F] t23 = true := checkShortTree_node_of h24_ok t25_ok t26_ok
private def t30 : ShortTree := (PL 4 0)
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [T,F,T] t30 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t30
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [T,F] t21 = true := checkShortTree_node_of h22_ok t23_ok t30_ok
private def t31 : ShortTree := (PL 4 0)
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [T,T] t31 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t31
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [T] t19 = true := checkShortTree_node_of h20_ok t21_ok t31_ok
private def t17 : ShortTree := SN none t18 t19
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_1554 1 T [] t17 = true := checkShortTree_node_of rfl t18_ok t19_ok
private theorem st_1554_ok : ∃ st mv, certSigmaS10Tbl.get 1554 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1554) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t17) rfl (checkSigmaMove_freeze_of rfl rfl t17_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 1555 sl1 = true := rfl

private def st_1556 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 1)
private def t33 : ShortTree := (PL 4 0)
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [F] t33 = true := rfl
private def h35 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h35_ok : checkHereWit certSigmaS10Tbl st_1556 1 [T] h35 = true := rfl
private def h37 : HereWit := (DF 4)
private theorem h37_ok : checkHereWit certSigmaS10Tbl st_1556 1 [T,F] h37 = true := rfl
private def h39 : HereWit := (DF 2)
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_1556 1 [T,F,F] h39 = true := rfl
private def t40 : ShortTree := PF
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [T,F,F,F] t40 = true := rfl
private def h42 : HereWit := (DF 4)
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_1556 1 [T,F,F,T] h42 = true := rfl
private def t43 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [T,F,F,T,F] t43 = true := rfl
private def t44 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [T,F,F,T,T] t44 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [T,F,F,T] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [T,F,F] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t45 : ShortTree := (PL 4 0)
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [T,F,T] t45 = true := rfl
private def t36 : ShortTree := SN (some h37) t38 t45
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [T,F] t36 = true := checkShortTree_node_of h37_ok t38_ok t45_ok
private def t46 : ShortTree := (PL 4 0)
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [T,T] t46 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t46
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [T] t34 = true := checkShortTree_node_of h35_ok t36_ok t46_ok
private def t32 : ShortTree := SN none t33 t34
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_1556 1 T [] t32 = true := checkShortTree_node_of rfl t33_ok t34_ok
private theorem st_1556_ok : ∃ st mv, certSigmaS10Tbl.get 1556 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1556) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t32) rfl (checkSigmaMove_freeze_of rfl rfl t32_ok)

private def sl2 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PR 4 0) (PR 7 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 1557 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 1 T (LS (SW 2389 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 1559 sl3 = true := rfl

private def st_1560 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F]] [F] [])] 1)
private def h49 : HereWit := (DF 2)
private theorem h49_ok : checkHereWit certSigmaS10Tbl st_1560 1 [F] h49 = true := rfl
private def t50 : ShortTree := (PR 2 2)
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_1560 1 F [F,F] t50 = true := rfl
private def h52 : HereWit := (DF 4)
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_1560 1 [T,F] h52 = true := rfl
private def t53 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HS (SW 2391 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 2382 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) PF))) (PR 2 2)) PF))) PF)
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_1560 1 F [F,T,F] t53 = true := rfl
private def t54 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 2392 0 2 0 0 [0,4,1,2,3,6,5,8,7]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_1560 1 F [T,T,F] t54 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t54
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_1560 1 F [T,F] t51 = true := checkShortTree_node_of h52_ok t53_ok t54_ok
private def t48 : ShortTree := SN (some h49) t50 t51
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_1560 1 F [F] t48 = true := checkShortTree_node_of h49_ok t50_ok t51_ok
private def t55 : ShortTree := (PR 4 0)
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_1560 1 F [T] t55 = true := rfl
private def t47 : ShortTree := SN none t48 t55
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_1560 1 F [] t47 = true := checkShortTree_node_of rfl t48_ok t55_ok
private theorem st_1560_ok : ∃ st mv, certSigmaS10Tbl.get 1560 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1560) (mv := MF 1 F (LS (SW 2390 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t47) rfl (checkSigmaMove_freeze_of rfl rfl t47_ok)

private def st_1561 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 0)
private def h58 : HereWit := (DF 3)
private theorem h58_ok : checkHereWit certSigmaS10Tbl st_1561 1 [F] h58 = true := rfl
private def t59 : ShortTree := (PR 3 2)
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_1561 1 F [F,F] t59 = true := rfl
private def h61 : HereWit := (DF 4)
private theorem h61_ok : checkHereWit certSigmaS10Tbl st_1561 1 [T,F] h61 = true := rfl
private def t62 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2394 0 0 0 0 [0,4,1,2,3])))) PF))) (PR 3 2)) PF))) PF)
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_1561 1 F [F,T,F] t62 = true := rfl
private def t63 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_1561 1 F [T,T,F] t63 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t63
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_1561 1 F [T,F] t60 = true := checkShortTree_node_of h61_ok t62_ok t63_ok
private def t57 : ShortTree := SN (some h58) t59 t60
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_1561 1 F [F] t57 = true := checkShortTree_node_of h58_ok t59_ok t60_ok
private def t64 : ShortTree := (PR 4 0)
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_1561 1 F [T] t64 = true := rfl
private def t56 : ShortTree := SN none t57 t64
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_1561 1 F [] t56 = true := checkShortTree_node_of rfl t57_ok t64_ok
private theorem st_1561_ok : ∃ st mv, certSigmaS10Tbl.get 1561 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1561) (mv := MF 1 F (LS (SW 2393 1 0 0 0 [4,5,7,6,0,1,3,2])) t56) rfl (checkSigmaMove_freeze_of rfl rfl t56_ok)

private def st_1562 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F]] [F] [])] 1)
private def t66 : ShortTree := (PL 7 0)
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [F] t66 = true := rfl
private def h68 : HereWit := (DF 7)
private theorem h68_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T] h68 = true := rfl
private def h70 : HereWit := (DF 7)
private theorem h70_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,F] h70 = true := rfl
private def t71 : ShortTree := (PL 7 0)
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,F,F] t71 = true := rfl
private def h73 : HereWit := (DF 3)
private theorem h73_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,F,T] h73 = true := rfl
private def t74 : ShortTree := PF
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,F,T,F] t74 = true := rfl
private def h76 : HereWit := (DF 7)
private theorem h76_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,F,T,T] h76 = true := rfl
private def h78 : HereWit := (DF 7)
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,F,T,T,F] h78 = true := rfl
private def t79 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SL (DF 7)) PF)) PF) PF)))
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,F,T,T,F,F] t79 = true := rfl
private def t80 : ShortTree := PF
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,F,T,T,F,T] t80 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,F,T,T,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t81 : ShortTree := PF
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,F,T,T,T] t81 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t81
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,F,T,T] t75 = true := checkShortTree_node_of h76_ok t77_ok t81_ok
private def t72 : ShortTree := SN (some h73) t74 t75
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,F,T] t72 = true := checkShortTree_node_of h73_ok t74_ok t75_ok
private def t69 : ShortTree := SN (some h70) t71 t72
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,F] t69 = true := checkShortTree_node_of h70_ok t71_ok t72_ok
private def h83 : HereWit := (DF 7)
private theorem h83_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,T] h83 = true := rfl
private def h85 : HereWit := (DF 7)
private theorem h85_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,T,F] h85 = true := rfl
private def h87 : HereWit := (DF 3)
private theorem h87_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,T,F,F] h87 = true := rfl
private def t88 : ShortTree := PF
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F,F] t88 = true := rfl
private def h90 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h90_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,T,F,F,T] h90 = true := rfl
private def h92 : HereWit := (DF 7)
private theorem h92_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,T,F,F,T,F] h92 = true := rfl
private def h94 : HereWit := (DF 3)
private theorem h94_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,T,F,F,T,F,F] h94 = true := rfl
private def t95 : ShortTree := PF
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F,T,F,F,F] t95 = true := rfl
private def h97 : HereWit := (DF 7)
private theorem h97_ok : checkHereWit certSigmaS10Tbl st_1562 2 [T,T,F,F,T,F,F,T] h97 = true := rfl
private def t98 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SL (DF 7)) PF)))
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F,T,F,F,T,F] t98 = true := rfl
private def t99 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF)
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F,T,F,F,T,T] t99 = true := rfl
private def t96 : ShortTree := SN (some h97) t98 t99
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F,T,F,F,T] t96 = true := checkShortTree_node_of h97_ok t98_ok t99_ok
private def t93 : ShortTree := SN (some h94) t95 t96
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F,T,F,F] t93 = true := checkShortTree_node_of h94_ok t95_ok t96_ok
private def t100 : ShortTree := (PL 7 0)
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F,T,F,T] t100 = true := rfl
private def t91 : ShortTree := SN (some h92) t93 t100
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F,T,F] t91 = true := checkShortTree_node_of h92_ok t93_ok t100_ok
private def t101 : ShortTree := (PL 7 0)
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F,T,T] t101 = true := rfl
private def t89 : ShortTree := SN (some h90) t91 t101
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F,T] t89 = true := checkShortTree_node_of h90_ok t91_ok t101_ok
private def t86 : ShortTree := SN (some h87) t88 t89
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,F] t86 = true := checkShortTree_node_of h87_ok t88_ok t89_ok
private def t102 : ShortTree := PF
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F,T] t102 = true := rfl
private def t84 : ShortTree := SN (some h85) t86 t102
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,F] t84 = true := checkShortTree_node_of h85_ok t86_ok t102_ok
private def t103 : ShortTree := PF
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T,T] t103 = true := rfl
private def t82 : ShortTree := SN (some h83) t84 t103
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T,T] t82 = true := checkShortTree_node_of h83_ok t84_ok t103_ok
private def t67 : ShortTree := SN (some h68) t69 t82
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [T] t67 = true := checkShortTree_node_of h68_ok t69_ok t82_ok
private def t65 : ShortTree := SN none t66 t67
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_1562 2 T [] t65 = true := checkShortTree_node_of rfl t66_ok t67_ok
private theorem st_1562_ok : ∃ st mv, certSigmaS10Tbl.get 1562 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1562) (mv := MF 2 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t65) rfl (checkSigmaMove_freeze_of rfl rfl t65_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5)])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (PR 7 1))) (PR 3 2)) (PR 5 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 1563 sl4 = true := rfl

private def st_1566 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F]] [F] [])] 1)
private def h106 : HereWit := (DF 3)
private theorem h106_ok : checkHereWit certSigmaS10Tbl st_1566 2 [F] h106 = true := rfl
private def t107 : ShortTree := (PR 3 2)
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [F,F] t107 = true := rfl
private def h109 : HereWit := (DF 7)
private theorem h109_ok : checkHereWit certSigmaS10Tbl st_1566 2 [T,F] h109 = true := rfl
private def t110 : ShortTree := (PR 7 0)
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [F,T,F] t110 = true := rfl
private def h112 : HereWit := (DF 7)
private theorem h112_ok : checkHereWit certSigmaS10Tbl st_1566 2 [T,T,F] h112 = true := rfl
private def h114 : HereWit := (DF 7)
private theorem h114_ok : checkHereWit certSigmaS10Tbl st_1566 2 [F,T,T,F] h114 = true := rfl
private def h116 : HereWit := (DF 3)
private theorem h116_ok : checkHereWit certSigmaS10Tbl st_1566 2 [F,F,T,T,F] h116 = true := rfl
private def t117 : ShortTree := PF
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [F,F,F,T,T,F] t117 = true := rfl
private def h119 : HereWit := (DF 7)
private theorem h119_ok : checkHereWit certSigmaS10Tbl st_1566 2 [T,F,F,T,T,F] h119 = true := rfl
private def t120 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) PF)
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [F,T,F,F,T,T,F] t120 = true := rfl
private def t121 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF)
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [T,T,F,F,T,T,F] t121 = true := rfl
private def t118 : ShortTree := SN (some h119) t120 t121
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [T,F,F,T,T,F] t118 = true := checkShortTree_node_of h119_ok t120_ok t121_ok
private def t115 : ShortTree := SN (some h116) t117 t118
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [F,F,T,T,F] t115 = true := checkShortTree_node_of h116_ok t117_ok t118_ok
private def t122 : ShortTree := (PR 7 0)
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [T,F,T,T,F] t122 = true := rfl
private def t113 : ShortTree := SN (some h114) t115 t122
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [F,T,T,F] t113 = true := checkShortTree_node_of h114_ok t115_ok t122_ok
private def t123 : ShortTree := PF
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [T,T,T,F] t123 = true := rfl
private def t111 : ShortTree := SN (some h112) t113 t123
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [T,T,F] t111 = true := checkShortTree_node_of h112_ok t113_ok t123_ok
private def t108 : ShortTree := SN (some h109) t110 t111
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [T,F] t108 = true := checkShortTree_node_of h109_ok t110_ok t111_ok
private def t105 : ShortTree := SN (some h106) t107 t108
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [F] t105 = true := checkShortTree_node_of h106_ok t107_ok t108_ok
private def t124 : ShortTree := (PR 7 0)
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [T] t124 = true := rfl
private def t104 : ShortTree := SN none t105 t124
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_1566 2 F [] t104 = true := checkShortTree_node_of rfl t105_ok t124_ok
private theorem st_1566_ok : ∃ st mv, certSigmaS10Tbl.get 1566 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1566) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0)])) t104) rfl (checkSigmaMove_freeze_of rfl rfl t104_ok)

private def st_1567 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 1)
private def t126 : ShortTree := (PR 7 0)
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [F] t126 = true := rfl
private def h128 : HereWit := (DF 7)
private theorem h128_ok : checkHereWit certSigmaS10Tbl st_1567 2 [T] h128 = true := rfl
private def t129 : ShortTree := (PR 7 0)
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [F,T] t129 = true := rfl
private def h131 : HereWit := (DF 7)
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_1567 2 [T,T] h131 = true := rfl
private def h133 : HereWit := (DF 7)
private theorem h133_ok : checkHereWit certSigmaS10Tbl st_1567 2 [F,T,T] h133 = true := rfl
private def h135 : HereWit := (DF 3)
private theorem h135_ok : checkHereWit certSigmaS10Tbl st_1567 2 [F,F,T,T] h135 = true := rfl
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [F,F,F,T,T] t136 = true := rfl
private def h138 : HereWit := (DF 7)
private theorem h138_ok : checkHereWit certSigmaS10Tbl st_1567 2 [T,F,F,T,T] h138 = true := rfl
private def t139 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) PF))) PF)
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [F,T,F,F,T,T] t139 = true := rfl
private def t140 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF)) PF)
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [T,T,F,F,T,T] t140 = true := rfl
private def t137 : ShortTree := SN (some h138) t139 t140
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [T,F,F,T,T] t137 = true := checkShortTree_node_of h138_ok t139_ok t140_ok
private def t134 : ShortTree := SN (some h135) t136 t137
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [F,F,T,T] t134 = true := checkShortTree_node_of h135_ok t136_ok t137_ok
private def t141 : ShortTree := (PR 7 0)
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [T,F,T,T] t141 = true := rfl
private def t132 : ShortTree := SN (some h133) t134 t141
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [F,T,T] t132 = true := checkShortTree_node_of h133_ok t134_ok t141_ok
private def t142 : ShortTree := PF
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [T,T,T] t142 = true := rfl
private def t130 : ShortTree := SN (some h131) t132 t142
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [T,T] t130 = true := checkShortTree_node_of h131_ok t132_ok t142_ok
private def t127 : ShortTree := SN (some h128) t129 t130
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [T] t127 = true := checkShortTree_node_of h128_ok t129_ok t130_ok
private def t125 : ShortTree := SN none t126 t127
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_1567 2 F [] t125 = true := checkShortTree_node_of rfl t126_ok t127_ok
private theorem st_1567_ok : ∃ st mv, certSigmaS10Tbl.get 1567 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1567) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0)])) t125) rfl (checkSigmaMove_freeze_of rfl rfl t125_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 1568 sl5 = true := rfl

private def st_1569 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 1)
private def h145 : HereWit := (DF 3)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_1569 2 [F] h145 = true := rfl
private def t146 : ShortTree := (PR 3 2)
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_1569 2 F [F,F] t146 = true := rfl
private def h148 : HereWit := (DF 7)
private theorem h148_ok : checkHereWit certSigmaS10Tbl st_1569 2 [T,F] h148 = true := rfl
private def t149 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2396 0 1 0 0 [0,3,1,2,7,4,5,6])))) PF))) (PR 3 2)) PF))) PF)
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_1569 2 F [F,T,F] t149 = true := rfl
private def t150 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2397 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_1569 2 F [T,T,F] t150 = true := rfl
private def t147 : ShortTree := SN (some h148) t149 t150
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_1569 2 F [T,F] t147 = true := checkShortTree_node_of h148_ok t149_ok t150_ok
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_1569 2 F [F] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t151 : ShortTree := (PR 7 0)
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_1569 2 F [T] t151 = true := rfl
private def t143 : ShortTree := SN none t144 t151
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_1569 2 F [] t143 = true := checkShortTree_node_of rfl t144_ok t151_ok
private theorem st_1569_ok : ∃ st mv, certSigmaS10Tbl.get 1569 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1569) (mv := MF 2 F (LS (SW 2395 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t143) rfl (checkSigmaMove_freeze_of rfl rfl t143_ok)

private def st_1570 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 1)
private def t153 : ShortTree := (PR 4 0)
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_1570 1 F [F] t153 = true := rfl
private def h155 : HereWit := (DF 4)
private theorem h155_ok : checkHereWit certSigmaS10Tbl st_1570 1 [T] h155 = true := rfl
private def h157 : HereWit := (DF 4)
private theorem h157_ok : checkHereWit certSigmaS10Tbl st_1570 1 [F,T] h157 = true := rfl
private def t158 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0)))
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_1570 1 F [F,F,T] t158 = true := rfl
private def t159 : ShortTree := (PR 2 2)
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_1570 1 F [T,F,T] t159 = true := rfl
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_1570 1 F [F,T] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def t160 : ShortTree := (PR 4 0)
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_1570 1 F [T,T] t160 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t160
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_1570 1 F [T] t154 = true := checkShortTree_node_of h155_ok t156_ok t160_ok
private def t152 : ShortTree := SN none t153 t154
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_1570 1 F [] t152 = true := checkShortTree_node_of rfl t153_ok t154_ok
private theorem st_1570_ok : ∃ st mv, certSigmaS10Tbl.get 1570 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1570) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t152) rfl (checkSigmaMove_freeze_of rfl rfl t152_ok)

private def sl6 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 1571 sl6 = true := rfl

private def st_1572 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 1)
private def t162 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HS (SW 2399 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF) (PR 4 0)))
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_1572 1 F [F] t162 = true := rfl
private def t163 : ShortTree := (PR 4 0)
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_1572 1 F [T] t163 = true := rfl
private def t161 : ShortTree := SN none t162 t163
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_1572 1 F [] t161 = true := checkShortTree_node_of rfl t162_ok t163_ok
private theorem st_1572_ok : ∃ st mv, certSigmaS10Tbl.get 1572 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1572) (mv := MF 1 F (LS (SW 2398 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t161) rfl (checkSigmaMove_freeze_of rfl rfl t161_ok)

private def st_1573 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 1)
private def t165 : ShortTree := (PL 4 0)
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [F] t165 = true := rfl
private def h167 : HereWit := (DF 4)
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_1573 1 [T] h167 = true := rfl
private def t168 : ShortTree := (PL 4 0)
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T,F] t168 = true := rfl
private def h170 : HereWit := (DF 4)
private theorem h170_ok : checkHereWit certSigmaS10Tbl st_1573 1 [T,T] h170 = true := rfl
private def h172 : HereWit := (DF 4)
private theorem h172_ok : checkHereWit certSigmaS10Tbl st_1573 1 [T,T,F] h172 = true := rfl
private def h174 : HereWit := (DF 2)
private theorem h174_ok : checkHereWit certSigmaS10Tbl st_1573 1 [T,T,F,F] h174 = true := rfl
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T,T,F,F,F] t175 = true := rfl
private def h177 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4)]))
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_1573 1 [T,T,F,F,T] h177 = true := rfl
private def t178 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4)])))) PF) PF))) (PL 4 0))
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T,T,F,F,T,F] t178 = true := rfl
private def t179 : ShortTree := (PL 4 0)
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T,T,F,F,T,T] t179 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t179
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T,T,F,F,T] t176 = true := checkShortTree_node_of h177_ok t178_ok t179_ok
private def t173 : ShortTree := SN (some h174) t175 t176
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T,T,F,F] t173 = true := checkShortTree_node_of h174_ok t175_ok t176_ok
private def t180 : ShortTree := PF
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T,T,F,T] t180 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t180
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T,T,F] t171 = true := checkShortTree_node_of h172_ok t173_ok t180_ok
private def t181 : ShortTree := PF
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T,T,T] t181 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t181
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T,T] t169 = true := checkShortTree_node_of h170_ok t171_ok t181_ok
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [T] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def t164 : ShortTree := SN none t165 t166
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_1573 1 T [] t164 = true := checkShortTree_node_of rfl t165_ok t166_ok
private theorem st_1573_ok : ∃ st mv, certSigmaS10Tbl.get 1573 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1573) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t164) rfl (checkSigmaMove_freeze_of rfl rfl t164_ok)

private def sl7 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5)])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (PR 7 1))) (PR 3 2)) (PR 4 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 1574 sl7 = true := rfl

private def st_1576 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F] [F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F]] [F] [])] 1)
private def lst_1576 : SState := ⟨st_1576.frags, setBit4 st_1576.lmask 2⟩
private def d182_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]
private theorem d182_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1576 A0 0 T 6 d182_tl = true := rfl
private def d183 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)])
private theorem d183_ok : checkDesubTree certSigmaS10Tbl lst_1576 (A0.setS 0 5) d183 = true := rfl
private def d182_l5 : List DesubTree := d183 :: d182_tl
private theorem d182_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1576 A0 0 T 5 d182_l5 = true := checkDesubChildren_cons_of d183_ok d182_tl_ok
private def d184 : DesubTree := (DL 0)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl lst_1576 (A0.setS 0 4) d184 = true := rfl
private def d182_l4 : List DesubTree := d184 :: d182_l5
private theorem d182_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1576 A0 0 T 4 d182_l4 = true := checkDesubChildren_cons_of d184_ok d182_l5_ok
private def d185 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)])
private theorem d185_ok : checkDesubTree certSigmaS10Tbl lst_1576 (A0.setS 0 3) d185 = true := rfl
private def d182_l3 : List DesubTree := d185 :: d182_l4
private theorem d182_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1576 A0 0 T 3 d182_l3 = true := checkDesubChildren_cons_of d185_ok d182_l4_ok
private def d186 : DesubTree := (DL 0)
private theorem d186_ok : checkDesubTree certSigmaS10Tbl lst_1576 (A0.setS 0 2) d186 = true := rfl
private def d182_l2 : List DesubTree := d186 :: d182_l3
private theorem d182_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1576 A0 0 T 2 d182_l2 = true := checkDesubChildren_cons_of d186_ok d182_l3_ok
private def d187 : DesubTree := (DL 0)
private theorem d187_ok : checkDesubTree certSigmaS10Tbl lst_1576 (A0.setS 0 1) d187 = true := rfl
private def d182_l1 : List DesubTree := d187 :: d182_l2
private theorem d182_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1576 A0 0 T 1 d182_l1 = true := checkDesubChildren_cons_of d187_ok d182_l2_ok
private def d188 : DesubTree := (DL 0)
private theorem d188_ok : checkDesubTree certSigmaS10Tbl lst_1576 (A0.setS 0 0) d188 = true := rfl
private def d182_l0 : List DesubTree := d188 :: d182_l1
private theorem d182_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1576 A0 0 T 0 d182_l0 = true := checkDesubChildren_cons_of d188_ok d182_l1_ok
private def d182 : DesubTree := BS 0 d182_l0
private theorem d182_ok : checkDesubTree certSigmaS10Tbl lst_1576 A0 d182 = true := checkDesubTree_branchS_of rfl d182_l0_ok
private def h191 : HereWit := (DF 3)
private theorem h191_ok : checkHereWit certSigmaS10Tbl st_1576 2 [F] h191 = true := rfl
private def t192 : ShortTree := (PR 3 2)
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,F] t192 = true := rfl
private def h194 : HereWit := (DF 7)
private theorem h194_ok : checkHereWit certSigmaS10Tbl st_1576 2 [T,F] h194 = true := rfl
private def h196 : HereWit := (DF 7)
private theorem h196_ok : checkHereWit certSigmaS10Tbl st_1576 2 [F,T,F] h196 = true := rfl
private def h198 : HereWit := (DF 3)
private theorem h198_ok : checkHereWit certSigmaS10Tbl st_1576 2 [F,F,T,F] h198 = true := rfl
private def t199 : ShortTree := PF
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,F,F,T,F] t199 = true := rfl
private def h201 : HereWit := (DF 3)
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_1576 2 [T,F,F,T,F] h201 = true := rfl
private def t202 : ShortTree := (PR 3 2)
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,T,F,F,T,F] t202 = true := rfl
private def h204 : HereWit := (DF 7)
private theorem h204_ok : checkHereWit certSigmaS10Tbl st_1576 2 [T,T,F,F,T,F] h204 = true := rfl
private def h206 : HereWit := (DF 9)
private theorem h206_ok : checkHereWit certSigmaS10Tbl st_1576 2 [F,T,T,F,F,T,F] h206 = true := rfl
private def h208 : HereWit := (DF 3)
private theorem h208_ok : checkHereWit certSigmaS10Tbl st_1576 2 [F,F,T,T,F,F,T,F] h208 = true := rfl
private def t209 : ShortTree := PF
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,F,F,T,T,F,F,T,F] t209 = true := rfl
private def h211 : HereWit := (DF 7)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_1576 2 [T,F,F,T,T,F,F,T,F] h211 = true := rfl
private def t212 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF)
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,T,F,F,T,T,F,F,T,F] t212 = true := rfl
private def h214 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_1576 2 [T,T,F,F,T,T,F,F,T,F] h214 = true := rfl
private def t215 : ShortTree := (SN (some (DF 3)) PF (SL (DF 7)))
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,T,T,F,F,T,T,F,F,T,F] t215 = true := rfl
private def t216 : ShortTree := PF
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,T,T,F,F,T,T,F,F,T,F] t216 = true := rfl
private def t213 : ShortTree := SN (some h214) t215 t216
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,T,F,F,T,T,F,F,T,F] t213 = true := checkShortTree_node_of h214_ok t215_ok t216_ok
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,F,F,T,T,F,F,T,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t207 : ShortTree := SN (some h208) t209 t210
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,F,T,T,F,F,T,F] t207 = true := checkShortTree_node_of h208_ok t209_ok t210_ok
private def t217 : ShortTree := (PR 3 2)
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,F,T,T,F,F,T,F] t217 = true := rfl
private def t205 : ShortTree := SN (some h206) t207 t217
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,T,T,F,F,T,F] t205 = true := checkShortTree_node_of h206_ok t207_ok t217_ok
private def t218 : ShortTree := PF
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,T,T,F,F,T,F] t218 = true := rfl
private def t203 : ShortTree := SN (some h204) t205 t218
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,T,F,F,T,F] t203 = true := checkShortTree_node_of h204_ok t205_ok t218_ok
private def t200 : ShortTree := SN (some h201) t202 t203
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,F,F,T,F] t200 = true := checkShortTree_node_of h201_ok t202_ok t203_ok
private def t197 : ShortTree := SN (some h198) t199 t200
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,F,T,F] t197 = true := checkShortTree_node_of h198_ok t199_ok t200_ok
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,F,T,F] t219 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t219
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,T,F] t195 = true := checkShortTree_node_of h196_ok t197_ok t219_ok
private def h221 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h221_ok : checkHereWit certSigmaS10Tbl st_1576 2 [T,T,F] h221 = true := rfl
private def h223 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h223_ok : checkHereWit certSigmaS10Tbl st_1576 2 [F,T,T,F] h223 = true := rfl
private def h225 : HereWit := (DF 3)
private theorem h225_ok : checkHereWit certSigmaS10Tbl st_1576 2 [F,F,T,T,F] h225 = true := rfl
private def t226 : ShortTree := PF
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,F,F,T,T,F] t226 = true := rfl
private def h228 : HereWit := (DF 7)
private theorem h228_ok : checkHereWit certSigmaS10Tbl st_1576 2 [T,F,F,T,T,F] h228 = true := rfl
private def t229 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) PF)
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,T,F,F,T,T,F] t229 = true := rfl
private def h231 : HereWit := (DF 9)
private theorem h231_ok : checkHereWit certSigmaS10Tbl st_1576 2 [T,T,F,F,T,T,F] h231 = true := rfl
private def h233 : HereWit := (DF 3)
private theorem h233_ok : checkHereWit certSigmaS10Tbl st_1576 2 [F,T,T,F,F,T,T,F] h233 = true := rfl
private def t234 : ShortTree := PF
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,F,T,T,F,F,T,T,F] t234 = true := rfl
private def h236 : HereWit := (DF 7)
private theorem h236_ok : checkHereWit certSigmaS10Tbl st_1576 2 [T,F,T,T,F,F,T,T,F] h236 = true := rfl
private def h238 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_1576 2 [F,T,F,T,T,F,F,T,T,F] h238 = true := rfl
private def t239 : ShortTree := (SN (some (DF 3)) PF (SL (DF 7)))
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,F,T,F,T,T,F,F,T,T,F] t239 = true := rfl
private def t240 : ShortTree := PF
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,F,T,F,T,T,F,F,T,T,F] t240 = true := rfl
private def t237 : ShortTree := SN (some h238) t239 t240
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,T,F,T,T,F,F,T,T,F] t237 = true := checkShortTree_node_of h238_ok t239_ok t240_ok
private def t241 : ShortTree := PF
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,T,F,T,T,F,F,T,T,F] t241 = true := rfl
private def t235 : ShortTree := SN (some h236) t237 t241
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,F,T,T,F,F,T,T,F] t235 = true := checkShortTree_node_of h236_ok t237_ok t241_ok
private def t232 : ShortTree := SN (some h233) t234 t235
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,T,T,F,F,T,T,F] t232 = true := checkShortTree_node_of h233_ok t234_ok t235_ok
private def t242 : ShortTree := PF
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,T,T,F,F,T,T,F] t242 = true := rfl
private def t230 : ShortTree := SN (some h231) t232 t242
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,T,F,F,T,T,F] t230 = true := checkShortTree_node_of h231_ok t232_ok t242_ok
private def t227 : ShortTree := SN (some h228) t229 t230
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,F,F,T,T,F] t227 = true := checkShortTree_node_of h228_ok t229_ok t230_ok
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,F,T,T,F] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t243 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) (PR 9 1))) PF) PF)
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,F,T,T,F] t243 = true := rfl
private def t222 : ShortTree := SN (some h223) t224 t243
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F,T,T,F] t222 = true := checkShortTree_node_of h223_ok t224_ok t243_ok
private def t244 : ShortTree := PF
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,T,T,F] t244 = true := rfl
private def t220 : ShortTree := SN (some h221) t222 t244
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,T,F] t220 = true := checkShortTree_node_of h221_ok t222_ok t244_ok
private def t193 : ShortTree := SN (some h194) t195 t220
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T,F] t193 = true := checkShortTree_node_of h194_ok t195_ok t220_ok
private def t190 : ShortTree := SN (some h191) t192 t193
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [F] t190 = true := checkShortTree_node_of h191_ok t192_ok t193_ok
private def t245 : ShortTree := (PR 9 1)
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [T] t245 = true := rfl
private def t189 : ShortTree := SN none t190 t245
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_1576 2 F [] t189 = true := checkShortTree_node_of rfl t190_ok t245_ok
private theorem st_1576_ok : ∃ st mv, certSigmaS10Tbl.get 1576 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1576) (mv := MF 2 F (LD d182) t189) rfl (checkSigmaMove_freeze_of rfl d182_ok t189_ok)

private def st_1577 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F] [F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F]] [F] [])] 1)
private def lst_1577 : SState := ⟨st_1577.frags, setBit4 st_1577.lmask 2⟩
private def d246_tl : List DesubTree := [(DR 0),(DR 0)]
private theorem d246_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1577 A0 0 F 7 d246_tl = true := rfl
private def d247_tl : List DesubTree := [(DL 0),(BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d247_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1577 (A0.setP 0 6) 0 T 4 d247_tl = true := rfl
private def d248 : DesubTree := (BP 2 [(BS 2 [(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d248_ok : checkDesubTree certSigmaS10Tbl lst_1577 ((A0.setP 0 6).setS 0 3) d248 = true := rfl
private def d247_l3 : List DesubTree := d248 :: d247_tl
private theorem d247_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1577 (A0.setP 0 6) 0 T 3 d247_l3 = true := checkDesubChildren_cons_of d248_ok d247_tl_ok
private def d249 : DesubTree := (DL 0)
private theorem d249_ok : checkDesubTree certSigmaS10Tbl lst_1577 ((A0.setP 0 6).setS 0 2) d249 = true := rfl
private def d247_l2 : List DesubTree := d249 :: d247_l3
private theorem d247_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1577 (A0.setP 0 6) 0 T 2 d247_l2 = true := checkDesubChildren_cons_of d249_ok d247_l3_ok
private def d250 : DesubTree := (DL 0)
private theorem d250_ok : checkDesubTree certSigmaS10Tbl lst_1577 ((A0.setP 0 6).setS 0 1) d250 = true := rfl
private def d247_l1 : List DesubTree := d250 :: d247_l2
private theorem d247_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1577 (A0.setP 0 6) 0 T 1 d247_l1 = true := checkDesubChildren_cons_of d250_ok d247_l2_ok
private def d251 : DesubTree := (DL 0)
private theorem d251_ok : checkDesubTree certSigmaS10Tbl lst_1577 ((A0.setP 0 6).setS 0 0) d251 = true := rfl
private def d247_l0 : List DesubTree := d251 :: d247_l1
private theorem d247_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1577 (A0.setP 0 6) 0 T 0 d247_l0 = true := checkDesubChildren_cons_of d251_ok d247_l1_ok
private def d247 : DesubTree := BS 0 d247_l0
private theorem d247_ok : checkDesubTree certSigmaS10Tbl lst_1577 (A0.setP 0 6) d247 = true := checkDesubTree_branchS_of rfl d247_l0_ok
private def d246_l6 : List DesubTree := d247 :: d246_tl
private theorem d246_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1577 A0 0 F 6 d246_l6 = true := checkDesubChildren_cons_of d247_ok d246_tl_ok
private def d252 : DesubTree := (DR 0)
private theorem d252_ok : checkDesubTree certSigmaS10Tbl lst_1577 (A0.setP 0 5) d252 = true := rfl
private def d246_l5 : List DesubTree := d252 :: d246_l6
private theorem d246_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1577 A0 0 F 5 d246_l5 = true := checkDesubChildren_cons_of d252_ok d246_l6_ok
private def d253 : DesubTree := (DR 0)
private theorem d253_ok : checkDesubTree certSigmaS10Tbl lst_1577 (A0.setP 0 4) d253 = true := rfl
private def d246_l4 : List DesubTree := d253 :: d246_l5
private theorem d246_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1577 A0 0 F 4 d246_l4 = true := checkDesubChildren_cons_of d253_ok d246_l5_ok
private def d254 : DesubTree := (DR 0)
private theorem d254_ok : checkDesubTree certSigmaS10Tbl lst_1577 (A0.setP 0 3) d254 = true := rfl
private def d246_l3 : List DesubTree := d254 :: d246_l4
private theorem d246_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1577 A0 0 F 3 d246_l3 = true := checkDesubChildren_cons_of d254_ok d246_l4_ok
private def d255 : DesubTree := (DR 0)
private theorem d255_ok : checkDesubTree certSigmaS10Tbl lst_1577 (A0.setP 0 2) d255 = true := rfl
private def d246_l2 : List DesubTree := d255 :: d246_l3
private theorem d246_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1577 A0 0 F 2 d246_l2 = true := checkDesubChildren_cons_of d255_ok d246_l3_ok
private def d256 : DesubTree := (DR 0)
private theorem d256_ok : checkDesubTree certSigmaS10Tbl lst_1577 (A0.setP 0 1) d256 = true := rfl
private def d246_l1 : List DesubTree := d256 :: d246_l2
private theorem d246_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1577 A0 0 F 1 d246_l1 = true := checkDesubChildren_cons_of d256_ok d246_l2_ok
private def d257 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)])
private theorem d257_ok : checkDesubTree certSigmaS10Tbl lst_1577 (A0.setP 0 0) d257 = true := rfl
private def d246_l0 : List DesubTree := d257 :: d246_l1
private theorem d246_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1577 A0 0 F 0 d246_l0 = true := checkDesubChildren_cons_of d257_ok d246_l1_ok
private def d246 : DesubTree := BP 0 d246_l0
private theorem d246_ok : checkDesubTree certSigmaS10Tbl lst_1577 A0 d246 = true := checkDesubTree_branchP_of rfl d246_l0_ok
private def t259 : ShortTree := (PR 7 0)
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F] t259 = true := rfl
private def h261 : HereWit := (DF 7)
private theorem h261_ok : checkHereWit certSigmaS10Tbl st_1577 2 [T] h261 = true := rfl
private def h263 : HereWit := (DF 7)
private theorem h263_ok : checkHereWit certSigmaS10Tbl st_1577 2 [F,T] h263 = true := rfl
private def h265 : HereWit := (DF 3)
private theorem h265_ok : checkHereWit certSigmaS10Tbl st_1577 2 [F,F,T] h265 = true := rfl
private def t266 : ShortTree := PF
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,F,F,T] t266 = true := rfl
private def h268 : HereWit := (DF 7)
private theorem h268_ok : checkHereWit certSigmaS10Tbl st_1577 2 [T,F,F,T] h268 = true := rfl
private def t269 : ShortTree := (PR 7 0)
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,T,F,F,T] t269 = true := rfl
private def h271 : HereWit := (DF 7)
private theorem h271_ok : checkHereWit certSigmaS10Tbl st_1577 2 [T,T,F,F,T] h271 = true := rfl
private def h273 : HereWit := (DF 9)
private theorem h273_ok : checkHereWit certSigmaS10Tbl st_1577 2 [F,T,T,F,F,T] h273 = true := rfl
private def h275 : HereWit := (DF 3)
private theorem h275_ok : checkHereWit certSigmaS10Tbl st_1577 2 [F,F,T,T,F,F,T] h275 = true := rfl
private def t276 : ShortTree := PF
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,F,F,T,T,F,F,T] t276 = true := rfl
private def h278 : HereWit := (DF 7)
private theorem h278_ok : checkHereWit certSigmaS10Tbl st_1577 2 [T,F,F,T,T,F,F,T] h278 = true := rfl
private def t279 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF)
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,T,F,F,T,T,F,F,T] t279 = true := rfl
private def t280 : ShortTree := (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 9)) PF)) PF)
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,T,F,F,T,T,F,F,T] t280 = true := rfl
private def t277 : ShortTree := SN (some h278) t279 t280
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,F,F,T,T,F,F,T] t277 = true := checkShortTree_node_of h278_ok t279_ok t280_ok
private def t274 : ShortTree := SN (some h275) t276 t277
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,F,T,T,F,F,T] t274 = true := checkShortTree_node_of h275_ok t276_ok t277_ok
private def t281 : ShortTree := (PR 7 0)
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,F,T,T,F,F,T] t281 = true := rfl
private def t272 : ShortTree := SN (some h273) t274 t281
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,T,T,F,F,T] t272 = true := checkShortTree_node_of h273_ok t274_ok t281_ok
private def t282 : ShortTree := PF
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,T,T,F,F,T] t282 = true := rfl
private def t270 : ShortTree := SN (some h271) t272 t282
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,T,F,F,T] t270 = true := checkShortTree_node_of h271_ok t272_ok t282_ok
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,F,F,T] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def t264 : ShortTree := SN (some h265) t266 t267
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,F,T] t264 = true := checkShortTree_node_of h265_ok t266_ok t267_ok
private def t283 : ShortTree := (PR 3 2)
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,F,T] t283 = true := rfl
private def t262 : ShortTree := SN (some h263) t264 t283
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,T] t262 = true := checkShortTree_node_of h263_ok t264_ok t283_ok
private def h285 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_1577 2 [T,T] h285 = true := rfl
private def h287 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h287_ok : checkHereWit certSigmaS10Tbl st_1577 2 [F,T,T] h287 = true := rfl
private def h289 : HereWit := (DF 3)
private theorem h289_ok : checkHereWit certSigmaS10Tbl st_1577 2 [F,F,T,T] h289 = true := rfl
private def t290 : ShortTree := PF
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,F,F,T,T] t290 = true := rfl
private def h292 : HereWit := (DF 7)
private theorem h292_ok : checkHereWit certSigmaS10Tbl st_1577 2 [T,F,F,T,T] h292 = true := rfl
private def t293 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) PF))) PF)
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,T,F,F,T,T] t293 = true := rfl
private def h295 : HereWit := (DF 9)
private theorem h295_ok : checkHereWit certSigmaS10Tbl st_1577 2 [T,T,F,F,T,T] h295 = true := rfl
private def h297 : HereWit := (DF 3)
private theorem h297_ok : checkHereWit certSigmaS10Tbl st_1577 2 [F,T,T,F,F,T,T] h297 = true := rfl
private def t298 : ShortTree := PF
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,F,T,T,F,F,T,T] t298 = true := rfl
private def h300 : HereWit := (DF 7)
private theorem h300_ok : checkHereWit certSigmaS10Tbl st_1577 2 [T,F,T,T,F,F,T,T] h300 = true := rfl
private def h302 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_1577 2 [F,T,F,T,T,F,F,T,T] h302 = true := rfl
private def t303 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 9))))
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,F,T,F,T,T,F,F,T,T] t303 = true := rfl
private def t304 : ShortTree := PF
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,F,T,F,T,T,F,F,T,T] t304 = true := rfl
private def t301 : ShortTree := SN (some h302) t303 t304
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,T,F,T,T,F,F,T,T] t301 = true := checkShortTree_node_of h302_ok t303_ok t304_ok
private def t305 : ShortTree := PF
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,T,F,T,T,F,F,T,T] t305 = true := rfl
private def t299 : ShortTree := SN (some h300) t301 t305
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,F,T,T,F,F,T,T] t299 = true := checkShortTree_node_of h300_ok t301_ok t305_ok
private def t296 : ShortTree := SN (some h297) t298 t299
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,T,T,F,F,T,T] t296 = true := checkShortTree_node_of h297_ok t298_ok t299_ok
private def t306 : ShortTree := PF
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,T,T,F,F,T,T] t306 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t306
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,T,F,F,T,T] t294 = true := checkShortTree_node_of h295_ok t296_ok t306_ok
private def t291 : ShortTree := SN (some h292) t293 t294
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,F,F,T,T] t291 = true := checkShortTree_node_of h292_ok t293_ok t294_ok
private def t288 : ShortTree := SN (some h289) t290 t291
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,F,T,T] t288 = true := checkShortTree_node_of h289_ok t290_ok t291_ok
private def t307 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 9)) PF))) PF) (PR 9 1))) PF) PF)
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,F,T,T] t307 = true := rfl
private def t286 : ShortTree := SN (some h287) t288 t307
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [F,T,T] t286 = true := checkShortTree_node_of h287_ok t288_ok t307_ok
private def t308 : ShortTree := PF
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,T,T] t308 = true := rfl
private def t284 : ShortTree := SN (some h285) t286 t308
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T,T] t284 = true := checkShortTree_node_of h285_ok t286_ok t308_ok
private def t260 : ShortTree := SN (some h261) t262 t284
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [T] t260 = true := checkShortTree_node_of h261_ok t262_ok t284_ok
private def t258 : ShortTree := SN none t259 t260
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_1577 2 F [] t258 = true := checkShortTree_node_of rfl t259_ok t260_ok
private theorem st_1577_ok : ∃ st mv, certSigmaS10Tbl.get 1577 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1577) (mv := MF 2 F (LD d246) t258) rfl (checkSigmaMove_freeze_of rfl d246_ok t258_ok)

private def sl8 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 1578 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 1579 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 1581 sl10 = true := rfl

private def st_1582 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F] [F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F] [F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F]] [F] [])] 1)
private def h311 : HereWit := (DF 2)
private theorem h311_ok : checkHereWit certSigmaS10Tbl st_1582 1 [F] h311 = true := rfl
private def t312 : ShortTree := (PR 2 2)
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [F,F] t312 = true := rfl
private def h314 : HereWit := (DF 4)
private theorem h314_ok : checkHereWit certSigmaS10Tbl st_1582 1 [T,F] h314 = true := rfl
private def t315 : ShortTree := (PR 4 0)
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [F,T,F] t315 = true := rfl
private def h317 : HereWit := (DF 4)
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_1582 1 [T,T,F] h317 = true := rfl
private def h319 : HereWit := (DF 4)
private theorem h319_ok : checkHereWit certSigmaS10Tbl st_1582 1 [F,T,T,F] h319 = true := rfl
private def h321 : HereWit := (DF 2)
private theorem h321_ok : checkHereWit certSigmaS10Tbl st_1582 1 [F,F,T,T,F] h321 = true := rfl
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [F,F,F,T,T,F] t322 = true := rfl
private def h324 : HereWit := (DF 4)
private theorem h324_ok : checkHereWit certSigmaS10Tbl st_1582 1 [T,F,F,T,T,F] h324 = true := rfl
private def t325 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [F,T,F,F,T,T,F] t325 = true := rfl
private def t326 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF)
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [T,T,F,F,T,T,F] t326 = true := rfl
private def t323 : ShortTree := SN (some h324) t325 t326
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [T,F,F,T,T,F] t323 = true := checkShortTree_node_of h324_ok t325_ok t326_ok
private def t320 : ShortTree := SN (some h321) t322 t323
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [F,F,T,T,F] t320 = true := checkShortTree_node_of h321_ok t322_ok t323_ok
private def t327 : ShortTree := (PR 4 0)
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [T,F,T,T,F] t327 = true := rfl
private def t318 : ShortTree := SN (some h319) t320 t327
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [F,T,T,F] t318 = true := checkShortTree_node_of h319_ok t320_ok t327_ok
private def t328 : ShortTree := PF
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [T,T,T,F] t328 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t328
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [T,T,F] t316 = true := checkShortTree_node_of h317_ok t318_ok t328_ok
private def t313 : ShortTree := SN (some h314) t315 t316
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [T,F] t313 = true := checkShortTree_node_of h314_ok t315_ok t316_ok
private def t310 : ShortTree := SN (some h311) t312 t313
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [F] t310 = true := checkShortTree_node_of h311_ok t312_ok t313_ok
private def t329 : ShortTree := (PR 4 0)
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [T] t329 = true := rfl
private def t309 : ShortTree := SN none t310 t329
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_1582 1 F [] t309 = true := checkShortTree_node_of rfl t310_ok t329_ok
private theorem st_1582_ok : ∃ st mv, certSigmaS10Tbl.get 1582 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1582) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t309) rfl (checkSigmaMove_freeze_of rfl rfl t309_ok)

private def st_1583 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F]] [F] [])] 1)
private def t331 : ShortTree := (PL 4 0)
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [F] t331 = true := rfl
private def h333 : HereWit := (DF 4)
private theorem h333_ok : checkHereWit certSigmaS10Tbl st_1583 1 [T] h333 = true := rfl
private def t334 : ShortTree := (PL 4 0)
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T,F] t334 = true := rfl
private def h336 : HereWit := (DF 4)
private theorem h336_ok : checkHereWit certSigmaS10Tbl st_1583 1 [T,T] h336 = true := rfl
private def h338 : HereWit := (DF 4)
private theorem h338_ok : checkHereWit certSigmaS10Tbl st_1583 1 [T,T,F] h338 = true := rfl
private def h340 : HereWit := (DF 2)
private theorem h340_ok : checkHereWit certSigmaS10Tbl st_1583 1 [T,T,F,F] h340 = true := rfl
private def t341 : ShortTree := PF
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T,T,F,F,F] t341 = true := rfl
private def h343 : HereWit := (DF 4)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_1583 1 [T,T,F,F,T] h343 = true := rfl
private def t344 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))))) PF) PF)))
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T,T,F,F,T,F] t344 = true := rfl
private def t345 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T,T,F,F,T,T] t345 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T,T,F,F,T] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t339 : ShortTree := SN (some h340) t341 t342
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T,T,F,F] t339 = true := checkShortTree_node_of h340_ok t341_ok t342_ok
private def t346 : ShortTree := PF
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T,T,F,T] t346 = true := rfl
private def t337 : ShortTree := SN (some h338) t339 t346
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T,T,F] t337 = true := checkShortTree_node_of h338_ok t339_ok t346_ok
private def t347 : ShortTree := PF
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T,T,T] t347 = true := rfl
private def t335 : ShortTree := SN (some h336) t337 t347
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T,T] t335 = true := checkShortTree_node_of h336_ok t337_ok t347_ok
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [T] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def t330 : ShortTree := SN none t331 t332
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_1583 1 T [] t330 = true := checkShortTree_node_of rfl t331_ok t332_ok
private theorem st_1583_ok : ∃ st mv, certSigmaS10Tbl.get 1583 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1583) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t330) rfl (checkSigmaMove_freeze_of rfl rfl t330_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 1584 sl11 = true := rfl

private def st_1586 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t349 : ShortTree := (PL 7 0)
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [F] t349 = true := rfl
private def h351 : HereWit := (DF 7)
private theorem h351_ok : checkHereWit certSigmaS10Tbl st_1586 2 [T] h351 = true := rfl
private def t352 : ShortTree := (PL 7 0)
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T,F] t352 = true := rfl
private def h354 : HereWit := (DF 7)
private theorem h354_ok : checkHereWit certSigmaS10Tbl st_1586 2 [T,T] h354 = true := rfl
private def h356 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
private theorem h356_ok : checkHereWit certSigmaS10Tbl st_1586 2 [T,T,F] h356 = true := rfl
private def h358 : HereWit := (DF 3)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_1586 2 [T,T,F,F] h358 = true := rfl
private def t359 : ShortTree := PF
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T,T,F,F,F] t359 = true := rfl
private def h361 : HereWit := (DF 7)
private theorem h361_ok : checkHereWit certSigmaS10Tbl st_1586 2 [T,T,F,F,T] h361 = true := rfl
private def t362 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) PF)))
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T,T,F,F,T,F] t362 = true := rfl
private def t363 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T,T,F,F,T,T] t363 = true := rfl
private def t360 : ShortTree := SN (some h361) t362 t363
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T,T,F,F,T] t360 = true := checkShortTree_node_of h361_ok t362_ok t363_ok
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T,T,F,F] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def t364 : ShortTree := PF
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T,T,F,T] t364 = true := rfl
private def t355 : ShortTree := SN (some h356) t357 t364
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T,T,F] t355 = true := checkShortTree_node_of h356_ok t357_ok t364_ok
private def t365 : ShortTree := PF
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T,T,T] t365 = true := rfl
private def t353 : ShortTree := SN (some h354) t355 t365
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T,T] t353 = true := checkShortTree_node_of h354_ok t355_ok t365_ok
private def t350 : ShortTree := SN (some h351) t352 t353
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [T] t350 = true := checkShortTree_node_of h351_ok t352_ok t353_ok
private def t348 : ShortTree := SN none t349 t350
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_1586 2 T [] t348 = true := checkShortTree_node_of rfl t349_ok t350_ok
private theorem st_1586_ok : ∃ st mv, certSigmaS10Tbl.get 1586 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1586) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t348) rfl (checkSigmaMove_freeze_of rfl rfl t348_ok)

private def st_1587 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t367 : ShortTree := (PL 7 0)
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [F] t367 = true := rfl
private def h369 : HereWit := (DF 7)
private theorem h369_ok : checkHereWit certSigmaS10Tbl st_1587 2 [T] h369 = true := rfl
private def t370 : ShortTree := (PL 7 0)
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T,F] t370 = true := rfl
private def h372 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
private theorem h372_ok : checkHereWit certSigmaS10Tbl st_1587 2 [T,T] h372 = true := rfl
private def h374 : HereWit := (DF 7)
private theorem h374_ok : checkHereWit certSigmaS10Tbl st_1587 2 [T,T,F] h374 = true := rfl
private def h376 : HereWit := (DF 3)
private theorem h376_ok : checkHereWit certSigmaS10Tbl st_1587 2 [T,T,F,F] h376 = true := rfl
private def t377 : ShortTree := PF
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T,T,F,F,F] t377 = true := rfl
private def h379 : HereWit := (DF 7)
private theorem h379_ok : checkHereWit certSigmaS10Tbl st_1587 2 [T,T,F,F,T] h379 = true := rfl
private def t380 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) PF)))
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T,T,F,F,T,F] t380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF)
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T,T,F,F,T,T] t381 = true := rfl
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T,T,F,F,T] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def t375 : ShortTree := SN (some h376) t377 t378
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T,T,F,F] t375 = true := checkShortTree_node_of h376_ok t377_ok t378_ok
private def t382 : ShortTree := PF
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T,T,F,T] t382 = true := rfl
private def t373 : ShortTree := SN (some h374) t375 t382
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T,T,F] t373 = true := checkShortTree_node_of h374_ok t375_ok t382_ok
private def t383 : ShortTree := PF
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T,T,T] t383 = true := rfl
private def t371 : ShortTree := SN (some h372) t373 t383
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T,T] t371 = true := checkShortTree_node_of h372_ok t373_ok t383_ok
private def t368 : ShortTree := SN (some h369) t370 t371
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [T] t368 = true := checkShortTree_node_of h369_ok t370_ok t371_ok
private def t366 : ShortTree := SN none t367 t368
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_1587 2 T [] t366 = true := checkShortTree_node_of rfl t367_ok t368_ok
private theorem st_1587_ok : ∃ st mv, certSigmaS10Tbl.get 1587 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1587) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t366) rfl (checkSigmaMove_freeze_of rfl rfl t366_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 1588 sl12 = true := rfl

private def st_1590 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t384 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) PF))) (PL 4 0))) PF) PF)))
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_1590 1 T [] t384 = true := rfl
private theorem st_1590_ok : ∃ st mv, certSigmaS10Tbl.get 1590 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1590) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t384) rfl (checkSigmaMove_freeze_of rfl rfl t384_ok)

private def st_1591 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t386 : ShortTree := (PL 4 0)
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_1591 1 T [F] t386 = true := rfl
private def h388 : HereWit := (DF 4)
private theorem h388_ok : checkHereWit certSigmaS10Tbl st_1591 1 [T] h388 = true := rfl
private def t389 : ShortTree := (PL 4 0)
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_1591 1 T [T,F] t389 = true := rfl
private def h391 : HereWit := (DF 4)
private theorem h391_ok : checkHereWit certSigmaS10Tbl st_1591 1 [T,T] h391 = true := rfl
private def t392 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))))) PF) PF))) (PL 4 0))) PF)
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_1591 1 T [T,T,F] t392 = true := rfl
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_1591 1 T [T,T,T] t393 = true := rfl
private def t390 : ShortTree := SN (some h391) t392 t393
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_1591 1 T [T,T] t390 = true := checkShortTree_node_of h391_ok t392_ok t393_ok
private def t387 : ShortTree := SN (some h388) t389 t390
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_1591 1 T [T] t387 = true := checkShortTree_node_of h388_ok t389_ok t390_ok
private def t385 : ShortTree := SN none t386 t387
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_1591 1 T [] t385 = true := checkShortTree_node_of rfl t386_ok t387_ok
private theorem st_1591_ok : ∃ st mv, certSigmaS10Tbl.get 1591 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1591) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t385) rfl (checkSigmaMove_freeze_of rfl rfl t385_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 1592 sl13 = true := rfl

private def st_1593 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 1)
private def t394 : ShortTree := (SN none (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 9 1) (SN (some (HS (SW 2401 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 3 2))) PF) PF)) PF))) (PR 3 2)) (PR 7 0)))
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_1593 2 F [] t394 = true := rfl
private theorem st_1593_ok : ∃ st mv, certSigmaS10Tbl.get 1593 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1593) (mv := MF 2 F (LS (SW 2400 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t394) rfl (checkSigmaMove_freeze_of rfl rfl t394_ok)

private def sl14 : List SigmaMove := [
  (MF 0 T (LS (SW 2402 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 1594 sl14 = true := rfl

private def st_1595 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F]] [F] [])] 1)
private def h397 : HereWit := (DF 3)
private theorem h397_ok : checkHereWit certSigmaS10Tbl st_1595 2 [F] h397 = true := rfl
private def t398 : ShortTree := (PL 3 1)
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,F] t398 = true := rfl
private def h400 : HereWit := (DF 9)
private theorem h400_ok : checkHereWit certSigmaS10Tbl st_1595 2 [F,T] h400 = true := rfl
private def h402 : HereWit := (DF 7)
private theorem h402_ok : checkHereWit certSigmaS10Tbl st_1595 2 [F,T,F] h402 = true := rfl
private def t403 : ShortTree := (PL 7 0)
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,F] t403 = true := rfl
private def h405 : HereWit := (DF 3)
private theorem h405_ok : checkHereWit certSigmaS10Tbl st_1595 2 [F,T,F,T] h405 = true := rfl
private def t406 : ShortTree := PF
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T,F] t406 = true := rfl
private def h408 : HereWit := (DF 7)
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_1595 2 [F,T,F,T,T] h408 = true := rfl
private def h410 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_1595 2 [F,T,F,T,T,F] h410 = true := rfl
private def h412 : HereWit := (DF 3)
private theorem h412_ok : checkHereWit certSigmaS10Tbl st_1595 2 [F,T,F,T,T,F,F] h412 = true := rfl
private def t413 : ShortTree := PF
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T,T,F,F,F] t413 = true := rfl
private def h415 : HereWit := (DF 9)
private theorem h415_ok : checkHereWit certSigmaS10Tbl st_1595 2 [F,T,F,T,T,F,F,T] h415 = true := rfl
private def t416 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF)))
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T,T,F,F,T,F] t416 = true := rfl
private def t417 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T,T,F,F,T,T] t417 = true := rfl
private def t414 : ShortTree := SN (some h415) t416 t417
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T,T,F,F,T] t414 = true := checkShortTree_node_of h415_ok t416_ok t417_ok
private def t411 : ShortTree := SN (some h412) t413 t414
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T,T,F,F] t411 = true := checkShortTree_node_of h412_ok t413_ok t414_ok
private def t418 : ShortTree := PF
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T,T,F,T] t418 = true := rfl
private def t409 : ShortTree := SN (some h410) t411 t418
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T,T,F] t409 = true := checkShortTree_node_of h410_ok t411_ok t418_ok
private def t419 : ShortTree := PF
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T,T,T] t419 = true := rfl
private def t407 : ShortTree := SN (some h408) t409 t419
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T,T] t407 = true := checkShortTree_node_of h408_ok t409_ok t419_ok
private def t404 : ShortTree := SN (some h405) t406 t407
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F,T] t404 = true := checkShortTree_node_of h405_ok t406_ok t407_ok
private def t401 : ShortTree := SN (some h402) t403 t404
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,F] t401 = true := checkShortTree_node_of h402_ok t403_ok t404_ok
private def t420 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T,T] t420 = true := rfl
private def t399 : ShortTree := SN (some h400) t401 t420
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F,T] t399 = true := checkShortTree_node_of h400_ok t401_ok t420_ok
private def t396 : ShortTree := SN (some h397) t398 t399
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [F] t396 = true := checkShortTree_node_of h397_ok t398_ok t399_ok
private def t421 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HS (SW 2404 0 1 0 0 [0,1,3,2,4,7,5,6])))) PF) PF)) PF) PF))) PF) PF))
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [T] t421 = true := rfl
private def t395 : ShortTree := SN none t396 t421
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_1595 2 T [] t395 = true := checkShortTree_node_of rfl t396_ok t421_ok
private theorem st_1595_ok : ∃ st mv, certSigmaS10Tbl.get 1595 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1595) (mv := MF 2 T (LS (SW 2403 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t395) rfl (checkSigmaMove_freeze_of rfl rfl t395_ok)

private def st_1596 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F]] [F] [])] 1)
private def h424 : HereWit := (DF 3)
private theorem h424_ok : checkHereWit certSigmaS10Tbl st_1596 2 [F] h424 = true := rfl
private def t425 : ShortTree := (PL 3 1)
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_1596 2 T [F,F] t425 = true := rfl
private def h427 : HereWit := (DF 7)
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_1596 2 [F,T] h427 = true := rfl
private def t428 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HS (SW 2406 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HS (SW 2407 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SL (DF 7)) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF))) PF) PF)))
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_1596 2 T [F,T,F] t428 = true := rfl
private def t429 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_1596 2 T [F,T,T] t429 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t429
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_1596 2 T [F,T] t426 = true := checkShortTree_node_of h427_ok t428_ok t429_ok
private def t423 : ShortTree := SN (some h424) t425 t426
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_1596 2 T [F] t423 = true := checkShortTree_node_of h424_ok t425_ok t426_ok
private def t430 : ShortTree := (PL 7 0)
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_1596 2 T [T] t430 = true := rfl
private def t422 : ShortTree := SN none t423 t430
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_1596 2 T [] t422 = true := checkShortTree_node_of rfl t423_ok t430_ok
private theorem st_1596_ok : ∃ st mv, certSigmaS10Tbl.get 1596 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1596) (mv := MF 2 T (LS (SW 2405 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t422) rfl (checkSigmaMove_freeze_of rfl rfl t422_ok)

private def st_1597 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 0)
private def h433 : HereWit := (DF 3)
private theorem h433_ok : checkHereWit certSigmaS10Tbl st_1597 1 [F] h433 = true := rfl
private def t434 : ShortTree := (PL 3 1)
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_1597 1 T [F,F] t434 = true := rfl
private def h436 : HereWit := (DF 4)
private theorem h436_ok : checkHereWit certSigmaS10Tbl st_1597 1 [F,T] h436 = true := rfl
private def t437 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) PF) PF)))
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_1597 1 T [F,T,F] t437 = true := rfl
private def t438 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_1597 1 T [F,T,T] t438 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t438
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_1597 1 T [F,T] t435 = true := checkShortTree_node_of h436_ok t437_ok t438_ok
private def t432 : ShortTree := SN (some h433) t434 t435
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_1597 1 T [F] t432 = true := checkShortTree_node_of h433_ok t434_ok t435_ok
private def t439 : ShortTree := (PL 4 0)
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_1597 1 T [T] t439 = true := rfl
private def t431 : ShortTree := SN none t432 t439
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_1597 1 T [] t431 = true := checkShortTree_node_of rfl t432_ok t439_ok
private theorem st_1597_ok : ∃ st mv, certSigmaS10Tbl.get 1597 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1597) (mv := MF 1 T (LS (SW 2408 1 0 0 0 [4,5,7,6,0,1,3,2])) t431) rfl (checkSigmaMove_freeze_of rfl rfl t431_ok)

private def sl15 : List SigmaMove := [
  (MF 0 T (LS (SW 2409 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 1598 sl15 = true := rfl

private def st_1599 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F]] [F] [])] 1)
private def t440 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_1599 1 T [] t440 = true := rfl
private theorem st_1599_ok : ∃ st mv, certSigmaS10Tbl.get 1599 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1599) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t440) rfl (checkSigmaMove_freeze_of rfl rfl t440_ok)

private def st_1600 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F]] [F] [])] 1)
private def t441 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_1600 1 T [] t441 = true := rfl
private theorem st_1600_ok : ∃ st mv, certSigmaS10Tbl.get 1600 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1600) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t441) rfl (checkSigmaMove_freeze_of rfl rfl t441_ok)

private def st_1601 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] [])] 1)
private def h444 : HereWit := (DF 2)
private theorem h444_ok : checkHereWit certSigmaS10Tbl st_1601 1 [F] h444 = true := rfl
private def t445 : ShortTree := (PL 2 1)
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_1601 1 T [F,F] t445 = true := rfl
private def h447 : HereWit := (DF 4)
private theorem h447_ok : checkHereWit certSigmaS10Tbl st_1601 1 [F,T] h447 = true := rfl
private def t448 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF))) (PL 4 0))) PF) PF)))
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_1601 1 T [F,T,F] t448 = true := rfl
private def t449 : ShortTree := (PL 4 0)
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_1601 1 T [F,T,T] t449 = true := rfl
private def t446 : ShortTree := SN (some h447) t448 t449
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_1601 1 T [F,T] t446 = true := checkShortTree_node_of h447_ok t448_ok t449_ok
private def t443 : ShortTree := SN (some h444) t445 t446
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_1601 1 T [F] t443 = true := checkShortTree_node_of h444_ok t445_ok t446_ok
private def t450 : ShortTree := (PL 4 0)
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_1601 1 T [T] t450 = true := rfl
private def t442 : ShortTree := SN none t443 t450
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_1601 1 T [] t442 = true := checkShortTree_node_of rfl t443_ok t450_ok
private theorem st_1601_ok : ∃ st mv, certSigmaS10Tbl.get 1601 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1601) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t442) rfl (checkSigmaMove_freeze_of rfl rfl t442_ok)

private def st_1602 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 1)
private def t452 : ShortTree := (PR 4 0)
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [F] t452 = true := rfl
private def h454 : HereWit := (DF 4)
private theorem h454_ok : checkHereWit certSigmaS10Tbl st_1602 1 [T] h454 = true := rfl
private def h456 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h456_ok : checkHereWit certSigmaS10Tbl st_1602 1 [F,T] h456 = true := rfl
private def h458 : HereWit := (DF 2)
private theorem h458_ok : checkHereWit certSigmaS10Tbl st_1602 1 [F,F,T] h458 = true := rfl
private def t459 : ShortTree := PF
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [F,F,F,T] t459 = true := rfl
private def h461 : HereWit := (DF 4)
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_1602 1 [T,F,F,T] h461 = true := rfl
private def t462 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [F,T,F,F,T] t462 = true := rfl
private def t463 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [T,T,F,F,T] t463 = true := rfl
private def t460 : ShortTree := SN (some h461) t462 t463
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [T,F,F,T] t460 = true := checkShortTree_node_of h461_ok t462_ok t463_ok
private def t457 : ShortTree := SN (some h458) t459 t460
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [F,F,T] t457 = true := checkShortTree_node_of h458_ok t459_ok t460_ok
private def t464 : ShortTree := (PR 2 2)
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [T,F,T] t464 = true := rfl
private def t455 : ShortTree := SN (some h456) t457 t464
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [F,T] t455 = true := checkShortTree_node_of h456_ok t457_ok t464_ok
private def t465 : ShortTree := (PR 4 0)
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [T,T] t465 = true := rfl
private def t453 : ShortTree := SN (some h454) t455 t465
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [T] t453 = true := checkShortTree_node_of h454_ok t455_ok t465_ok
private def t451 : ShortTree := SN none t452 t453
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_1602 1 F [] t451 = true := checkShortTree_node_of rfl t452_ok t453_ok
private theorem st_1602_ok : ∃ st mv, certSigmaS10Tbl.get 1602 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1602) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t451) rfl (checkSigmaMove_freeze_of rfl rfl t451_ok)

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 1603 sl16 = true := rfl

private def st_1604 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 1)
private def h468 : HereWit := (DF 2)
private theorem h468_ok : checkHereWit certSigmaS10Tbl st_1604 1 [F] h468 = true := rfl
private def t469 : ShortTree := (PR 2 2)
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_1604 1 F [F,F] t469 = true := rfl
private def h471 : HereWit := (DF 4)
private theorem h471_ok : checkHereWit certSigmaS10Tbl st_1604 1 [T,F] h471 = true := rfl
private def t472 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF)
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_1604 1 F [F,T,F] t472 = true := rfl
private def t473 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_1604 1 F [T,T,F] t473 = true := rfl
private def t470 : ShortTree := SN (some h471) t472 t473
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_1604 1 F [T,F] t470 = true := checkShortTree_node_of h471_ok t472_ok t473_ok
private def t467 : ShortTree := SN (some h468) t469 t470
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_1604 1 F [F] t467 = true := checkShortTree_node_of h468_ok t469_ok t470_ok
private def t474 : ShortTree := (PR 4 0)
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_1604 1 F [T] t474 = true := rfl
private def t466 : ShortTree := SN none t467 t474
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_1604 1 F [] t466 = true := checkShortTree_node_of rfl t467_ok t474_ok
private theorem st_1604_ok : ∃ st mv, certSigmaS10Tbl.get 1604 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1604) (mv := MF 1 F (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t466) rfl (checkSigmaMove_freeze_of rfl rfl t466_ok)

private def st_1605 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 1)
private def t476 : ShortTree := (PR 4 0)
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_1605 1 F [F] t476 = true := rfl
private def h478 : HereWit := (DF 4)
private theorem h478_ok : checkHereWit certSigmaS10Tbl st_1605 1 [T] h478 = true := rfl
private def t479 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 2 2))
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_1605 1 F [F,T] t479 = true := rfl
private def t480 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 2411 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HS (SW 2412 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_1605 1 F [T,T] t480 = true := rfl
private def t477 : ShortTree := SN (some h478) t479 t480
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_1605 1 F [T] t477 = true := checkShortTree_node_of h478_ok t479_ok t480_ok
private def t475 : ShortTree := SN none t476 t477
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_1605 1 F [] t475 = true := checkShortTree_node_of rfl t476_ok t477_ok
private theorem st_1605_ok : ∃ st mv, certSigmaS10Tbl.get 1605 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1605) (mv := MF 1 F (LS (SW 2410 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t475) rfl (checkSigmaMove_freeze_of rfl rfl t475_ok)

private def st_1606 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 0)
private def h483 : HereWit := (DF 0)
private theorem h483_ok : checkHereWit certSigmaS10Tbl st_1606 0 [F] h483 = true := rfl
private def t484 : ShortTree := (PL 0 0)
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_1606 0 T [F,F] t484 = true := rfl
private def h486 : HereWit := (DF 0)
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_1606 0 [F,T] h486 = true := rfl
private def t487 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) PF)))
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_1606 0 T [F,T,F] t487 = true := rfl
private def t488 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 2414 1 0 0 0 [1,2,0,4,3]))))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_1606 0 T [F,T,T] t488 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t488
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_1606 0 T [F,T] t485 = true := checkShortTree_node_of h486_ok t487_ok t488_ok
private def t482 : ShortTree := SN (some h483) t484 t485
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_1606 0 T [F] t482 = true := checkShortTree_node_of h483_ok t484_ok t485_ok
private def t489 : ShortTree := (PL 0 0)
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_1606 0 T [T] t489 = true := rfl
private def t481 : ShortTree := SN none t482 t489
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_1606 0 T [] t481 = true := checkShortTree_node_of rfl t482_ok t489_ok
private theorem st_1606_ok : ∃ st mv, certSigmaS10Tbl.get 1606 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1606) (mv := MF 0 T (LS (SW 2413 0 1 0 0 [0,1,2,3,4,5,6,7])) t481) rfl (checkSigmaMove_freeze_of rfl rfl t481_ok)

private def st_1607 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def t491 : ShortTree := (PR 0 0)
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_1607 0 F [F] t491 = true := rfl
private def h493 : HereWit := (DF 0)
private theorem h493_ok : checkHereWit certSigmaS10Tbl st_1607 0 [T] h493 = true := rfl
private def t494 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_1607 0 F [F,T] t494 = true := rfl
private def t495 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 2416 1 0 0 0 [0,1,2,3,4]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_1607 0 F [T,T] t495 = true := rfl
private def t492 : ShortTree := SN (some h493) t494 t495
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_1607 0 F [T] t492 = true := checkShortTree_node_of h493_ok t494_ok t495_ok
private def t490 : ShortTree := SN none t491 t492
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_1607 0 F [] t490 = true := checkShortTree_node_of rfl t491_ok t492_ok
private theorem st_1607_ok : ∃ st mv, certSigmaS10Tbl.get 1607 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1607) (mv := MF 0 F (LS (SW 2415 0 1 0 0 [0,1,2,3,4,5,6,7])) t490) rfl (checkSigmaMove_freeze_of rfl rfl t490_ok)

private def st_1608 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t497 : ShortTree := (PL 4 0)
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_1608 1 T [F] t497 = true := rfl
private def h499 : HereWit := (DF 4)
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_1608 1 [T] h499 = true := rfl
private def t500 : ShortTree := (PL 4 0)
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_1608 1 T [T,F] t500 = true := rfl
private def h502 : HereWit := (DF 4)
private theorem h502_ok : checkHereWit certSigmaS10Tbl st_1608 1 [T,T] h502 = true := rfl
private def t503 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_1608 1 T [T,T,F] t503 = true := rfl
private def t504 : ShortTree := PF
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_1608 1 T [T,T,T] t504 = true := rfl
private def t501 : ShortTree := SN (some h502) t503 t504
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_1608 1 T [T,T] t501 = true := checkShortTree_node_of h502_ok t503_ok t504_ok
private def t498 : ShortTree := SN (some h499) t500 t501
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_1608 1 T [T] t498 = true := checkShortTree_node_of h499_ok t500_ok t501_ok
private def t496 : ShortTree := SN none t497 t498
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_1608 1 T [] t496 = true := checkShortTree_node_of rfl t497_ok t498_ok
private theorem st_1608_ok : ∃ st mv, certSigmaS10Tbl.get 1608 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1608) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t496) rfl (checkSigmaMove_freeze_of rfl rfl t496_ok)

private def st_1609 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t506 : ShortTree := (PL 4 0)
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_1609 1 T [F] t506 = true := rfl
private def h508 : HereWit := (DF 4)
private theorem h508_ok : checkHereWit certSigmaS10Tbl st_1609 1 [T] h508 = true := rfl
private def t509 : ShortTree := (PL 4 0)
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_1609 1 T [T,F] t509 = true := rfl
private def h511 : HereWit := (DF 4)
private theorem h511_ok : checkHereWit certSigmaS10Tbl st_1609 1 [T,T] h511 = true := rfl
private def t512 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_1609 1 T [T,T,F] t512 = true := rfl
private def t513 : ShortTree := PF
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_1609 1 T [T,T,T] t513 = true := rfl
private def t510 : ShortTree := SN (some h511) t512 t513
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_1609 1 T [T,T] t510 = true := checkShortTree_node_of h511_ok t512_ok t513_ok
private def t507 : ShortTree := SN (some h508) t509 t510
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_1609 1 T [T] t507 = true := checkShortTree_node_of h508_ok t509_ok t510_ok
private def t505 : ShortTree := SN none t506 t507
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_1609 1 T [] t505 = true := checkShortTree_node_of rfl t506_ok t507_ok
private theorem st_1609_ok : ∃ st mv, certSigmaS10Tbl.get 1609 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1609) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t505) rfl (checkSigmaMove_freeze_of rfl rfl t505_ok)

private def st_1610 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t515 : ShortTree := (PL 4 0)
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_1610 1 T [F] t515 = true := rfl
private def h517 : HereWit := (DF 4)
private theorem h517_ok : checkHereWit certSigmaS10Tbl st_1610 1 [T] h517 = true := rfl
private def t518 : ShortTree := (PL 4 0)
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_1610 1 T [T,F] t518 = true := rfl
private def h520 : HereWit := (DF 4)
private theorem h520_ok : checkHereWit certSigmaS10Tbl st_1610 1 [T,T] h520 = true := rfl
private def t521 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_1610 1 T [T,T,F] t521 = true := rfl
private def t522 : ShortTree := PF
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_1610 1 T [T,T,T] t522 = true := rfl
private def t519 : ShortTree := SN (some h520) t521 t522
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_1610 1 T [T,T] t519 = true := checkShortTree_node_of h520_ok t521_ok t522_ok
private def t516 : ShortTree := SN (some h517) t518 t519
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_1610 1 T [T] t516 = true := checkShortTree_node_of h517_ok t518_ok t519_ok
private def t514 : ShortTree := SN none t515 t516
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_1610 1 T [] t514 = true := checkShortTree_node_of rfl t515_ok t516_ok
private theorem st_1610_ok : ∃ st mv, certSigmaS10Tbl.get 1610 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1610) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t514) rfl (checkSigmaMove_freeze_of rfl rfl t514_ok)

private def st_1611 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t524 : ShortTree := (PL 4 0)
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_1611 1 T [F] t524 = true := rfl
private def h526 : HereWit := (DF 4)
private theorem h526_ok : checkHereWit certSigmaS10Tbl st_1611 1 [T] h526 = true := rfl
private def t527 : ShortTree := (PL 4 0)
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_1611 1 T [T,F] t527 = true := rfl
private def h529 : HereWit := (DF 4)
private theorem h529_ok : checkHereWit certSigmaS10Tbl st_1611 1 [T,T] h529 = true := rfl
private def t530 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF)
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_1611 1 T [T,T,F] t530 = true := rfl
private def t531 : ShortTree := PF
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_1611 1 T [T,T,T] t531 = true := rfl
private def t528 : ShortTree := SN (some h529) t530 t531
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_1611 1 T [T,T] t528 = true := checkShortTree_node_of h529_ok t530_ok t531_ok
private def t525 : ShortTree := SN (some h526) t527 t528
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_1611 1 T [T] t525 = true := checkShortTree_node_of h526_ok t527_ok t528_ok
private def t523 : ShortTree := SN none t524 t525
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_1611 1 T [] t523 = true := checkShortTree_node_of rfl t524_ok t525_ok
private theorem st_1611_ok : ∃ st mv, certSigmaS10Tbl.get 1611 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1611) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t523) rfl (checkSigmaMove_freeze_of rfl rfl t523_ok)

private def sl17 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 1612 sl17 = true := rfl

private def st_1613 : SState := (SS [(SF [0] [] [F,T,T,F] [F,T,T]),(SF [0,0] [[F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F] [F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F] [F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F]] [F] [])] 1)
private def lst_1613 : SState := ⟨st_1613.frags, setBit4 st_1613.lmask 2⟩
private def d532_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d532_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1613 A0 0 F 2 d532_tl = true := rfl
private def d533 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])
private theorem d533_ok : checkDesubTree certSigmaS10Tbl lst_1613 (A0.setP 0 1) d533 = true := rfl
private def d532_l1 : List DesubTree := d533 :: d532_tl
private theorem d532_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1613 A0 0 F 1 d532_l1 = true := checkDesubChildren_cons_of d533_ok d532_tl_ok
private def d534 : DesubTree := (DR 0)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl lst_1613 (A0.setP 0 0) d534 = true := rfl
private def d532_l0 : List DesubTree := d534 :: d532_l1
private theorem d532_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1613 A0 0 F 0 d532_l0 = true := checkDesubChildren_cons_of d534_ok d532_l1_ok
private def d532 : DesubTree := BP 0 d532_l0
private theorem d532_ok : checkDesubTree certSigmaS10Tbl lst_1613 A0 d532 = true := checkDesubTree_branchP_of rfl d532_l0_ok
private def h537 : HereWit := (DF 3)
private theorem h537_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F] h537 = true := rfl
private def t538 : ShortTree := (PL 3 1)
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,F] t538 = true := rfl
private def h540 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h540_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F,T] h540 = true := rfl
private def h542 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h542_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F,T,F] h542 = true := rfl
private def h544 : HereWit := (DF 3)
private theorem h544_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F,T,F,F] h544 = true := rfl
private def t545 : ShortTree := PF
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,F,F,F] t545 = true := rfl
private def t546 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 3)) (SL (DF 7)))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF)) PF) PF))
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,F,F,T] t546 = true := rfl
private def t543 : ShortTree := SN (some h544) t545 t546
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,F,F] t543 = true := checkShortTree_node_of h544_ok t545_ok t546_ok
private def t547 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) PF) PF))
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,F,T] t547 = true := rfl
private def t541 : ShortTree := SN (some h542) t543 t547
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,F] t541 = true := checkShortTree_node_of h542_ok t543_ok t547_ok
private def h549 : HereWit := (DF 7)
private theorem h549_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F,T,T] h549 = true := rfl
private def h551 : HereWit := (DF 7)
private theorem h551_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F,T,T,F] h551 = true := rfl
private def h553 : HereWit := (DF 3)
private theorem h553_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F,T,T,F,F] h553 = true := rfl
private def t554 : ShortTree := PF
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F,F] t554 = true := rfl
private def h556 : HereWit := (DF 7)
private theorem h556_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F,T,T,F,F,T] h556 = true := rfl
private def h558 : HereWit := (DF 9)
private theorem h558_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F,T,T,F,F,T,F] h558 = true := rfl
private def h560 : HereWit := (DF 3)
private theorem h560_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F,T,T,F,F,T,F,F] h560 = true := rfl
private def t561 : ShortTree := PF
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F,T,F,F,F] t561 = true := rfl
private def h563 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h563_ok : checkHereWit certSigmaS10Tbl st_1613 2 [F,T,T,F,F,T,F,F,T] h563 = true := rfl
private def t564 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7))))
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F,T,F,F,T,F] t564 = true := rfl
private def t565 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF)
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F,T,F,F,T,T] t565 = true := rfl
private def t562 : ShortTree := SN (some h563) t564 t565
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F,T,F,F,T] t562 = true := checkShortTree_node_of h563_ok t564_ok t565_ok
private def t559 : ShortTree := SN (some h560) t561 t562
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F,T,F,F] t559 = true := checkShortTree_node_of h560_ok t561_ok t562_ok
private def t566 : ShortTree := (PL 3 1)
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F,T,F,T] t566 = true := rfl
private def t557 : ShortTree := SN (some h558) t559 t566
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F,T,F] t557 = true := checkShortTree_node_of h558_ok t559_ok t566_ok
private def t567 : ShortTree := (PL 3 1)
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F,T,T] t567 = true := rfl
private def t555 : ShortTree := SN (some h556) t557 t567
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F,T] t555 = true := checkShortTree_node_of h556_ok t557_ok t567_ok
private def t552 : ShortTree := SN (some h553) t554 t555
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,F] t552 = true := checkShortTree_node_of h553_ok t554_ok t555_ok
private def t568 : ShortTree := PF
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F,T] t568 = true := rfl
private def t550 : ShortTree := SN (some h551) t552 t568
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,F] t550 = true := checkShortTree_node_of h551_ok t552_ok t568_ok
private def t569 : ShortTree := PF
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T,T] t569 = true := rfl
private def t548 : ShortTree := SN (some h549) t550 t569
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T,T] t548 = true := checkShortTree_node_of h549_ok t550_ok t569_ok
private def t539 : ShortTree := SN (some h540) t541 t548
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F,T] t539 = true := checkShortTree_node_of h540_ok t541_ok t548_ok
private def t536 : ShortTree := SN (some h537) t538 t539
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [F] t536 = true := checkShortTree_node_of h537_ok t538_ok t539_ok
private def t570 : ShortTree := (PL 7 0)
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [T] t570 = true := rfl
private def t535 : ShortTree := SN none t536 t570
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_1613 2 T [] t535 = true := checkShortTree_node_of rfl t536_ok t570_ok
private theorem st_1613_ok : ∃ st mv, certSigmaS10Tbl.get 1613 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1613) (mv := MF 2 T (LD d532) t535) rfl (checkSigmaMove_freeze_of rfl d532_ok t535_ok)

private def st_1614 : SState := (SS [(SF [0] [] [F,F,T,T,F] [F,F,T,T]),(SF [0,0] [[F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F] [F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F] [F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F]] [F] [])] 1)
private def h573 : HereWit := (DF 3)
private theorem h573_ok : checkHereWit certSigmaS10Tbl st_1614 2 [F] h573 = true := rfl
private def t574 : ShortTree := (PL 3 1)
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [F,F] t574 = true := rfl
private def h576 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 0 [(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_1614 2 [F,T] h576 = true := rfl
private def h578 : HereWit := (DF 7)
private theorem h578_ok : checkHereWit certSigmaS10Tbl st_1614 2 [F,T,F] h578 = true := rfl
private def h580 : HereWit := (DF 3)
private theorem h580_ok : checkHereWit certSigmaS10Tbl st_1614 2 [F,T,F,F] h580 = true := rfl
private def t581 : ShortTree := PF
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [F,T,F,F,F] t581 = true := rfl
private def t582 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (SL (DF 7)))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF))
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [F,T,F,F,T] t582 = true := rfl
private def t579 : ShortTree := SN (some h580) t581 t582
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [F,T,F,F] t579 = true := checkShortTree_node_of h580_ok t581_ok t582_ok
private def t583 : ShortTree := (PL 7 0)
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [F,T,F,T] t583 = true := rfl
private def t577 : ShortTree := SN (some h578) t579 t583
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [F,T,F] t577 = true := checkShortTree_node_of h578_ok t579_ok t583_ok
private def t584 : ShortTree := (PL 7 0)
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [F,T,T] t584 = true := rfl
private def t575 : ShortTree := SN (some h576) t577 t584
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [F,T] t575 = true := checkShortTree_node_of h576_ok t577_ok t584_ok
private def t572 : ShortTree := SN (some h573) t574 t575
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [F] t572 = true := checkShortTree_node_of h573_ok t574_ok t575_ok
private def t585 : ShortTree := (PL 7 0)
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [T] t585 = true := rfl
private def t571 : ShortTree := SN none t572 t585
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_1614 2 T [] t571 = true := checkShortTree_node_of rfl t572_ok t585_ok
private theorem st_1614_ok : ∃ st mv, certSigmaS10Tbl.get 1614 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1614) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t571) rfl (checkSigmaMove_freeze_of rfl rfl t571_ok)

private def st_1615 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T]),(SF [0,0] [[F,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F]] [F] [])] 1)
private def t586 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_1615 1 T [] t586 = true := rfl
private theorem st_1615_ok : ∃ st mv, certSigmaS10Tbl.get 1615 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1615) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t586) rfl (checkSigmaMove_freeze_of rfl rfl t586_ok)

private def sl18 : List SigmaMove := [
  (MF 1 T (LS (SW 2417 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 1616 sl18 = true := rfl

private def st_1617 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F]] [F] [])] 1)
private def t587 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_1617 1 T [] t587 = true := rfl
private theorem st_1617_ok : ∃ st mv, certSigmaS10Tbl.get 1617 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1617) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t587) rfl (checkSigmaMove_freeze_of rfl rfl t587_ok)

private def st_1618 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F]] [F] [])] 1)
private def t588 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_1618 1 T [] t588 = true := rfl
private theorem st_1618_ok : ∃ st mv, certSigmaS10Tbl.get 1618 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1618) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t588) rfl (checkSigmaMove_freeze_of rfl rfl t588_ok)

private def st_1619 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F]] [F] [])] 1)
private def h591 : HereWit := (DF 2)
private theorem h591_ok : checkHereWit certSigmaS10Tbl st_1619 1 [F] h591 = true := rfl
private def t592 : ShortTree := (PL 2 1)
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F,F] t592 = true := rfl
private def h594 : HereWit := (DF 4)
private theorem h594_ok : checkHereWit certSigmaS10Tbl st_1619 1 [F,T] h594 = true := rfl
private def h596 : HereWit := (DF 4)
private theorem h596_ok : checkHereWit certSigmaS10Tbl st_1619 1 [F,T,F] h596 = true := rfl
private def h598 : HereWit := (DF 2)
private theorem h598_ok : checkHereWit certSigmaS10Tbl st_1619 1 [F,T,F,F] h598 = true := rfl
private def t599 : ShortTree := PF
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F,T,F,F,F] t599 = true := rfl
private def h601 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h601_ok : checkHereWit certSigmaS10Tbl st_1619 1 [F,T,F,F,T] h601 = true := rfl
private def t602 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F,T,F,F,T,F] t602 = true := rfl
private def t603 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F,T,F,F,T,T] t603 = true := rfl
private def t600 : ShortTree := SN (some h601) t602 t603
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F,T,F,F,T] t600 = true := checkShortTree_node_of h601_ok t602_ok t603_ok
private def t597 : ShortTree := SN (some h598) t599 t600
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F,T,F,F] t597 = true := checkShortTree_node_of h598_ok t599_ok t600_ok
private def t604 : ShortTree := (PL 4 0)
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F,T,F,T] t604 = true := rfl
private def t595 : ShortTree := SN (some h596) t597 t604
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F,T,F] t595 = true := checkShortTree_node_of h596_ok t597_ok t604_ok
private def t605 : ShortTree := (PL 4 0)
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F,T,T] t605 = true := rfl
private def t593 : ShortTree := SN (some h594) t595 t605
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F,T] t593 = true := checkShortTree_node_of h594_ok t595_ok t605_ok
private def t590 : ShortTree := SN (some h591) t592 t593
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [F] t590 = true := checkShortTree_node_of h591_ok t592_ok t593_ok
private def t606 : ShortTree := (PL 4 0)
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [T] t606 = true := rfl
private def t589 : ShortTree := SN none t590 t606
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_1619 1 T [] t589 = true := checkShortTree_node_of rfl t590_ok t606_ok
private theorem st_1619_ok : ∃ st mv, certSigmaS10Tbl.get 1619 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1619) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t589) rfl (checkSigmaMove_freeze_of rfl rfl t589_ok)

private def st_1620 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F]] [F] [])] 1)
private def h609 : HereWit := (DF 2)
private theorem h609_ok : checkHereWit certSigmaS10Tbl st_1620 1 [F] h609 = true := rfl
private def t610 : ShortTree := (PL 2 1)
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F,F] t610 = true := rfl
private def h612 : HereWit := (DF 4)
private theorem h612_ok : checkHereWit certSigmaS10Tbl st_1620 1 [F,T] h612 = true := rfl
private def h614 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h614_ok : checkHereWit certSigmaS10Tbl st_1620 1 [F,T,F] h614 = true := rfl
private def h616 : HereWit := (DF 2)
private theorem h616_ok : checkHereWit certSigmaS10Tbl st_1620 1 [F,T,F,F] h616 = true := rfl
private def t617 : ShortTree := PF
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F,T,F,F,F] t617 = true := rfl
private def h619 : HereWit := (DF 4)
private theorem h619_ok : checkHereWit certSigmaS10Tbl st_1620 1 [F,T,F,F,T] h619 = true := rfl
private def t620 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F,T,F,F,T,F] t620 = true := rfl
private def t621 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F,T,F,F,T,T] t621 = true := rfl
private def t618 : ShortTree := SN (some h619) t620 t621
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F,T,F,F,T] t618 = true := checkShortTree_node_of h619_ok t620_ok t621_ok
private def t615 : ShortTree := SN (some h616) t617 t618
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F,T,F,F] t615 = true := checkShortTree_node_of h616_ok t617_ok t618_ok
private def t622 : ShortTree := (PL 4 0)
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F,T,F,T] t622 = true := rfl
private def t613 : ShortTree := SN (some h614) t615 t622
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F,T,F] t613 = true := checkShortTree_node_of h614_ok t615_ok t622_ok
private def t623 : ShortTree := (PL 4 0)
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F,T,T] t623 = true := rfl
private def t611 : ShortTree := SN (some h612) t613 t623
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F,T] t611 = true := checkShortTree_node_of h612_ok t613_ok t623_ok
private def t608 : ShortTree := SN (some h609) t610 t611
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [F] t608 = true := checkShortTree_node_of h609_ok t610_ok t611_ok
private def t624 : ShortTree := (PL 4 0)
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [T] t624 = true := rfl
private def t607 : ShortTree := SN none t608 t624
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_1620 1 T [] t607 = true := checkShortTree_node_of rfl t608_ok t624_ok
private theorem st_1620_ok : ∃ st mv, certSigmaS10Tbl.get 1620 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1620) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t607) rfl (checkSigmaMove_freeze_of rfl rfl t607_ok)

private def st_1621 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 1)
private def h627 : HereWit := (DF 2)
private theorem h627_ok : checkHereWit certSigmaS10Tbl st_1621 1 [F] h627 = true := rfl
private def t628 : ShortTree := (PL 2 1)
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F,F] t628 = true := rfl
private def h630 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h630_ok : checkHereWit certSigmaS10Tbl st_1621 1 [F,T] h630 = true := rfl
private def h632 : HereWit := (DF 4)
private theorem h632_ok : checkHereWit certSigmaS10Tbl st_1621 1 [F,T,F] h632 = true := rfl
private def h634 : HereWit := (DF 2)
private theorem h634_ok : checkHereWit certSigmaS10Tbl st_1621 1 [F,T,F,F] h634 = true := rfl
private def t635 : ShortTree := PF
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F,T,F,F,F] t635 = true := rfl
private def h637 : HereWit := (DF 4)
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_1621 1 [F,T,F,F,T] h637 = true := rfl
private def t638 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F,T,F,F,T,F] t638 = true := rfl
private def t639 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F,T,F,F,T,T] t639 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t639
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F,T,F,F,T] t636 = true := checkShortTree_node_of h637_ok t638_ok t639_ok
private def t633 : ShortTree := SN (some h634) t635 t636
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F,T,F,F] t633 = true := checkShortTree_node_of h634_ok t635_ok t636_ok
private def t640 : ShortTree := (PL 4 0)
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F,T,F,T] t640 = true := rfl
private def t631 : ShortTree := SN (some h632) t633 t640
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F,T,F] t631 = true := checkShortTree_node_of h632_ok t633_ok t640_ok
private def t641 : ShortTree := (PL 4 0)
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F,T,T] t641 = true := rfl
private def t629 : ShortTree := SN (some h630) t631 t641
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F,T] t629 = true := checkShortTree_node_of h630_ok t631_ok t641_ok
private def t626 : ShortTree := SN (some h627) t628 t629
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [F] t626 = true := checkShortTree_node_of h627_ok t628_ok t629_ok
private def t642 : ShortTree := (PL 4 0)
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [T] t642 = true := rfl
private def t625 : ShortTree := SN none t626 t642
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_1621 1 T [] t625 = true := checkShortTree_node_of rfl t626_ok t642_ok
private theorem st_1621_ok : ∃ st mv, certSigmaS10Tbl.get 1621 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1621) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t625) rfl (checkSigmaMove_freeze_of rfl rfl t625_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 1622 sl19 = true := rfl

private def st_1623 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 1)
private def t643 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_1623 1 T [] t643 = true := rfl
private theorem st_1623_ok : ∃ st mv, certSigmaS10Tbl.get 1623 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1623) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t643) rfl (checkSigmaMove_freeze_of rfl rfl t643_ok)

private def sl20 : List SigmaMove := [
  (MF 1 T (LS (SW 2418 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 1624 sl20 = true := rfl

private def st_1625 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 1)
private def t645 : ShortTree := (PR 4 0)
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [F] t645 = true := rfl
private def h647 : HereWit := (DF 4)
private theorem h647_ok : checkHereWit certSigmaS10Tbl st_1625 1 [T] h647 = true := rfl
private def h649 : HereWit := (DF 4)
private theorem h649_ok : checkHereWit certSigmaS10Tbl st_1625 1 [F,T] h649 = true := rfl
private def h651 : HereWit := (DF 2)
private theorem h651_ok : checkHereWit certSigmaS10Tbl st_1625 1 [F,F,T] h651 = true := rfl
private def t652 : ShortTree := PF
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [F,F,F,T] t652 = true := rfl
private def h654 : HereWit := (DF 4)
private theorem h654_ok : checkHereWit certSigmaS10Tbl st_1625 1 [T,F,F,T] h654 = true := rfl
private def h656 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h656_ok : checkHereWit certSigmaS10Tbl st_1625 1 [F,T,F,F,T] h656 = true := rfl
private def t657 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SL (DF 4)))) PF) PF)))
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [F,F,T,F,F,T] t657 = true := rfl
private def t658 : ShortTree := PF
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [T,F,T,F,F,T] t658 = true := rfl
private def t655 : ShortTree := SN (some h656) t657 t658
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [F,T,F,F,T] t655 = true := checkShortTree_node_of h656_ok t657_ok t658_ok
private def t659 : ShortTree := (PR 4 0)
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [T,T,F,F,T] t659 = true := rfl
private def t653 : ShortTree := SN (some h654) t655 t659
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [T,F,F,T] t653 = true := checkShortTree_node_of h654_ok t655_ok t659_ok
private def t650 : ShortTree := SN (some h651) t652 t653
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [F,F,T] t650 = true := checkShortTree_node_of h651_ok t652_ok t653_ok
private def t660 : ShortTree := (PR 2 2)
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [T,F,T] t660 = true := rfl
private def t648 : ShortTree := SN (some h649) t650 t660
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [F,T] t648 = true := checkShortTree_node_of h649_ok t650_ok t660_ok
private def t661 : ShortTree := (PR 4 0)
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [T,T] t661 = true := rfl
private def t646 : ShortTree := SN (some h647) t648 t661
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [T] t646 = true := checkShortTree_node_of h647_ok t648_ok t661_ok
private def t644 : ShortTree := SN none t645 t646
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_1625 1 F [] t644 = true := checkShortTree_node_of rfl t645_ok t646_ok
private theorem st_1625_ok : ∃ st mv, certSigmaS10Tbl.get 1625 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1625) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t644) rfl (checkSigmaMove_freeze_of rfl rfl t644_ok)

private def st_1626 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F]] [F] [])] 1)
private def h664 : HereWit := (DF 2)
private theorem h664_ok : checkHereWit certSigmaS10Tbl st_1626 1 [F] h664 = true := rfl
private def t665 : ShortTree := (PL 2 1)
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [F,F] t665 = true := rfl
private def h667 : HereWit := (DF 4)
private theorem h667_ok : checkHereWit certSigmaS10Tbl st_1626 1 [F,T] h667 = true := rfl
private def t668 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [F,T,F] t668 = true := rfl
private def h670 : HereWit := (DF 4)
private theorem h670_ok : checkHereWit certSigmaS10Tbl st_1626 1 [F,T,T] h670 = true := rfl
private def h672 : HereWit := (DF 4)
private theorem h672_ok : checkHereWit certSigmaS10Tbl st_1626 1 [F,T,T,F] h672 = true := rfl
private def t673 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [F,T,T,F,F] t673 = true := rfl
private def t674 : ShortTree := PF
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [F,T,T,F,T] t674 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t674
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [F,T,T,F] t671 = true := checkShortTree_node_of h672_ok t673_ok t674_ok
private def t675 : ShortTree := PF
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [F,T,T,T] t675 = true := rfl
private def t669 : ShortTree := SN (some h670) t671 t675
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [F,T,T] t669 = true := checkShortTree_node_of h670_ok t671_ok t675_ok
private def t666 : ShortTree := SN (some h667) t668 t669
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [F,T] t666 = true := checkShortTree_node_of h667_ok t668_ok t669_ok
private def t663 : ShortTree := SN (some h664) t665 t666
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [F] t663 = true := checkShortTree_node_of h664_ok t665_ok t666_ok
private def t676 : ShortTree := (PL 4 0)
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [T] t676 = true := rfl
private def t662 : ShortTree := SN none t663 t676
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_1626 1 T [] t662 = true := checkShortTree_node_of rfl t663_ok t676_ok
private theorem st_1626_ok : ∃ st mv, certSigmaS10Tbl.get 1626 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1626) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t662) rfl (checkSigmaMove_freeze_of rfl rfl t662_ok)

private def st_1627 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F]] [F] [])] 1)
private def h679 : HereWit := (DF 2)
private theorem h679_ok : checkHereWit certSigmaS10Tbl st_1627 1 [F] h679 = true := rfl
private def t680 : ShortTree := (PL 2 1)
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_1627 1 T [F,F] t680 = true := rfl
private def h682 : HereWit := (DF 4)
private theorem h682_ok : checkHereWit certSigmaS10Tbl st_1627 1 [F,T] h682 = true := rfl
private def t683 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 2411 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) PF) PF))) PF) PF)))
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_1627 1 T [F,T,F] t683 = true := rfl
private def t684 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 2420 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 2421 0 2 0 0 [0,4,1,2,3,6,5,8,7]))))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_1627 1 T [F,T,T] t684 = true := rfl
private def t681 : ShortTree := SN (some h682) t683 t684
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_1627 1 T [F,T] t681 = true := checkShortTree_node_of h682_ok t683_ok t684_ok
private def t678 : ShortTree := SN (some h679) t680 t681
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_1627 1 T [F] t678 = true := checkShortTree_node_of h679_ok t680_ok t681_ok
private def t685 : ShortTree := (PL 4 0)
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_1627 1 T [T] t685 = true := rfl
private def t677 : ShortTree := SN none t678 t685
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_1627 1 T [] t677 = true := checkShortTree_node_of rfl t678_ok t685_ok
private theorem st_1627_ok : ∃ st mv, certSigmaS10Tbl.get 1627 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1627) (mv := MF 1 T (LS (SW 2419 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t677) rfl (checkSigmaMove_freeze_of rfl rfl t677_ok)

private def st_1628 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def t687 : ShortTree := (PR 4 0)
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_1628 1 F [F] t687 = true := rfl
private def h689 : HereWit := (DF 4)
private theorem h689_ok : checkHereWit certSigmaS10Tbl st_1628 1 [T] h689 = true := rfl
private def t690 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (HS (SW 2423 0 0 0 0 [0,4,1,2,3]))) PF)) PF))) (PR 4 0)) PF))) (PR 3 2))
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_1628 1 F [F,T] t690 = true := rfl
private def t691 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_1628 1 F [T,T] t691 = true := rfl
private def t688 : ShortTree := SN (some h689) t690 t691
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_1628 1 F [T] t688 = true := checkShortTree_node_of h689_ok t690_ok t691_ok
private def t686 : ShortTree := SN none t687 t688
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_1628 1 F [] t686 = true := checkShortTree_node_of rfl t687_ok t688_ok
private theorem st_1628_ok : ∃ st mv, certSigmaS10Tbl.get 1628 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1628) (mv := MF 1 F (LS (SW 2422 1 0 0 0 [4,5,7,6,0,1,3,2])) t686) rfl (checkSigmaMove_freeze_of rfl rfl t686_ok)

private def st_1629 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F]] [F] [])] 1)
private def h694 : HereWit := (DF 3)
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_1629 2 [F] h694 = true := rfl
private def t695 : ShortTree := (PR 3 2)
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [F,F] t695 = true := rfl
private def h697 : HereWit := (DF 7)
private theorem h697_ok : checkHereWit certSigmaS10Tbl st_1629 2 [T,F] h697 = true := rfl
private def t698 : ShortTree := (PR 7 0)
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [F,T,F] t698 = true := rfl
private def h700 : HereWit := (DF 7)
private theorem h700_ok : checkHereWit certSigmaS10Tbl st_1629 2 [T,T,F] h700 = true := rfl
private def h702 : HereWit := (DF 7)
private theorem h702_ok : checkHereWit certSigmaS10Tbl st_1629 2 [F,T,T,F] h702 = true := rfl
private def h704 : HereWit := (DF 3)
private theorem h704_ok : checkHereWit certSigmaS10Tbl st_1629 2 [F,F,T,T,F] h704 = true := rfl
private def t705 : ShortTree := PF
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [F,F,F,T,T,F] t705 = true := rfl
private def h707 : HereWit := (DF 7)
private theorem h707_ok : checkHereWit certSigmaS10Tbl st_1629 2 [T,F,F,T,T,F] h707 = true := rfl
private def t708 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SL (DF 3)) PF) PF))) PF)
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [F,T,F,F,T,T,F] t708 = true := rfl
private def t709 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]))) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF)
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [T,T,F,F,T,T,F] t709 = true := rfl
private def t706 : ShortTree := SN (some h707) t708 t709
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [T,F,F,T,T,F] t706 = true := checkShortTree_node_of h707_ok t708_ok t709_ok
private def t703 : ShortTree := SN (some h704) t705 t706
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [F,F,T,T,F] t703 = true := checkShortTree_node_of h704_ok t705_ok t706_ok
private def t710 : ShortTree := (PR 7 0)
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [T,F,T,T,F] t710 = true := rfl
private def t701 : ShortTree := SN (some h702) t703 t710
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [F,T,T,F] t701 = true := checkShortTree_node_of h702_ok t703_ok t710_ok
private def t711 : ShortTree := PF
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [T,T,T,F] t711 = true := rfl
private def t699 : ShortTree := SN (some h700) t701 t711
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [T,T,F] t699 = true := checkShortTree_node_of h700_ok t701_ok t711_ok
private def t696 : ShortTree := SN (some h697) t698 t699
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [T,F] t696 = true := checkShortTree_node_of h697_ok t698_ok t699_ok
private def t693 : ShortTree := SN (some h694) t695 t696
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [F] t693 = true := checkShortTree_node_of h694_ok t695_ok t696_ok
private def t712 : ShortTree := (PR 7 0)
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [T] t712 = true := rfl
private def t692 : ShortTree := SN none t693 t712
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_1629 2 F [] t692 = true := checkShortTree_node_of rfl t693_ok t712_ok
private theorem st_1629_ok : ∃ st mv, certSigmaS10Tbl.get 1629 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1629) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t692) rfl (checkSigmaMove_freeze_of rfl rfl t692_ok)

private def st_1630 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F]] [F] [])] 1)
private def t714 : ShortTree := (PR 7 0)
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [F] t714 = true := rfl
private def h716 : HereWit := (DF 7)
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_1630 2 [T] h716 = true := rfl
private def t717 : ShortTree := (PR 7 0)
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [F,T] t717 = true := rfl
private def h719 : HereWit := (DF 7)
private theorem h719_ok : checkHereWit certSigmaS10Tbl st_1630 2 [T,T] h719 = true := rfl
private def h721 : HereWit := (DF 7)
private theorem h721_ok : checkHereWit certSigmaS10Tbl st_1630 2 [F,T,T] h721 = true := rfl
private def h723 : HereWit := (DF 3)
private theorem h723_ok : checkHereWit certSigmaS10Tbl st_1630 2 [F,F,T,T] h723 = true := rfl
private def t724 : ShortTree := PF
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [F,F,F,T,T] t724 = true := rfl
private def h726 : HereWit := (DF 7)
private theorem h726_ok : checkHereWit certSigmaS10Tbl st_1630 2 [T,F,F,T,T] h726 = true := rfl
private def t727 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 3))) PF) PF))) PF)
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [F,T,F,F,T,T] t727 = true := rfl
private def t728 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF)) PF)
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [T,T,F,F,T,T] t728 = true := rfl
private def t725 : ShortTree := SN (some h726) t727 t728
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [T,F,F,T,T] t725 = true := checkShortTree_node_of h726_ok t727_ok t728_ok
private def t722 : ShortTree := SN (some h723) t724 t725
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [F,F,T,T] t722 = true := checkShortTree_node_of h723_ok t724_ok t725_ok
private def t729 : ShortTree := (PR 7 0)
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [T,F,T,T] t729 = true := rfl
private def t720 : ShortTree := SN (some h721) t722 t729
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [F,T,T] t720 = true := checkShortTree_node_of h721_ok t722_ok t729_ok
private def t730 : ShortTree := PF
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [T,T,T] t730 = true := rfl
private def t718 : ShortTree := SN (some h719) t720 t730
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [T,T] t718 = true := checkShortTree_node_of h719_ok t720_ok t730_ok
private def t715 : ShortTree := SN (some h716) t717 t718
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [T] t715 = true := checkShortTree_node_of h716_ok t717_ok t718_ok
private def t713 : ShortTree := SN none t714 t715
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_1630 2 F [] t713 = true := checkShortTree_node_of rfl t714_ok t715_ok
private theorem st_1630_ok : ∃ st mv, certSigmaS10Tbl.get 1630 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1630) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) t713) rfl (checkSigmaMove_freeze_of rfl rfl t713_ok)

private def st_1631 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 1)
private def h733 : HereWit := (DF 3)
private theorem h733_ok : checkHereWit certSigmaS10Tbl st_1631 2 [F] h733 = true := rfl
private def t734 : ShortTree := (PL 3 1)
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F,F] t734 = true := rfl
private def h736 : HereWit := (DF 7)
private theorem h736_ok : checkHereWit certSigmaS10Tbl st_1631 2 [F,T] h736 = true := rfl
private def h738 : HereWit := (DF 7)
private theorem h738_ok : checkHereWit certSigmaS10Tbl st_1631 2 [F,T,F] h738 = true := rfl
private def t739 : ShortTree := (PL 7 0)
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F,T,F,F] t739 = true := rfl
private def h741 : HereWit := (DF 3)
private theorem h741_ok : checkHereWit certSigmaS10Tbl st_1631 2 [F,T,F,T] h741 = true := rfl
private def t742 : ShortTree := PF
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F,T,F,T,F] t742 = true := rfl
private def h744 : HereWit := (DF 7)
private theorem h744_ok : checkHereWit certSigmaS10Tbl st_1631 2 [F,T,F,T,T] h744 = true := rfl
private def t745 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) PF)
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F,T,F,T,T,F] t745 = true := rfl
private def t746 : ShortTree := PF
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F,T,F,T,T,T] t746 = true := rfl
private def t743 : ShortTree := SN (some h744) t745 t746
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F,T,F,T,T] t743 = true := checkShortTree_node_of h744_ok t745_ok t746_ok
private def t740 : ShortTree := SN (some h741) t742 t743
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F,T,F,T] t740 = true := checkShortTree_node_of h741_ok t742_ok t743_ok
private def t737 : ShortTree := SN (some h738) t739 t740
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F,T,F] t737 = true := checkShortTree_node_of h738_ok t739_ok t740_ok
private def t747 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F,T,T] t747 = true := rfl
private def t735 : ShortTree := SN (some h736) t737 t747
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F,T] t735 = true := checkShortTree_node_of h736_ok t737_ok t747_ok
private def t732 : ShortTree := SN (some h733) t734 t735
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [F] t732 = true := checkShortTree_node_of h733_ok t734_ok t735_ok
private def t748 : ShortTree := (PL 7 0)
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [T] t748 = true := rfl
private def t731 : ShortTree := SN none t732 t748
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_1631 2 T [] t731 = true := checkShortTree_node_of rfl t732_ok t748_ok
private theorem st_1631_ok : ∃ st mv, certSigmaS10Tbl.get 1631 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1631) (mv := MF 2 T (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t731) rfl (checkSigmaMove_freeze_of rfl rfl t731_ok)

private def st_1632 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 1)
private def h751 : HereWit := (DF 3)
private theorem h751_ok : checkHereWit certSigmaS10Tbl st_1632 2 [F] h751 = true := rfl
private def t752 : ShortTree := (PL 3 1)
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_1632 2 T [F,F] t752 = true := rfl
private def h754 : HereWit := (DF 7)
private theorem h754_ok : checkHereWit certSigmaS10Tbl st_1632 2 [F,T] h754 = true := rfl
private def t755 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HS (SW 2425 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2426 0 1 0 0 [0,3,1,2,7,4,5,6])))) PF) PF))) PF) PF)))
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_1632 2 T [F,T,F] t755 = true := rfl
private def t756 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_1632 2 T [F,T,T] t756 = true := rfl
private def t753 : ShortTree := SN (some h754) t755 t756
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_1632 2 T [F,T] t753 = true := checkShortTree_node_of h754_ok t755_ok t756_ok
private def t750 : ShortTree := SN (some h751) t752 t753
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_1632 2 T [F] t750 = true := checkShortTree_node_of h751_ok t752_ok t753_ok
private def t757 : ShortTree := (PL 7 0)
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_1632 2 T [T] t757 = true := rfl
private def t749 : ShortTree := SN none t750 t757
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_1632 2 T [] t749 = true := checkShortTree_node_of rfl t750_ok t757_ok
private theorem st_1632_ok : ∃ st mv, certSigmaS10Tbl.get 1632 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1632) (mv := MF 2 T (LS (SW 2424 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t749) rfl (checkSigmaMove_freeze_of rfl rfl t749_ok)

private def st_1633 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F]] [F] [])] 1)
private def t759 : ShortTree := (PR 4 0)
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_1633 1 F [F] t759 = true := rfl
private def h761 : HereWit := (DF 4)
private theorem h761_ok : checkHereWit certSigmaS10Tbl st_1633 1 [T] h761 = true := rfl
private def h763 : HereWit := (DF 4)
private theorem h763_ok : checkHereWit certSigmaS10Tbl st_1633 1 [F,T] h763 = true := rfl
private def t764 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0)))
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_1633 1 F [F,F,T] t764 = true := rfl
private def t765 : ShortTree := (PR 2 2)
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_1633 1 F [T,F,T] t765 = true := rfl
private def t762 : ShortTree := SN (some h763) t764 t765
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_1633 1 F [F,T] t762 = true := checkShortTree_node_of h763_ok t764_ok t765_ok
private def t766 : ShortTree := (PR 4 0)
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_1633 1 F [T,T] t766 = true := rfl
private def t760 : ShortTree := SN (some h761) t762 t766
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_1633 1 F [T] t760 = true := checkShortTree_node_of h761_ok t762_ok t766_ok
private def t758 : ShortTree := SN none t759 t760
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_1633 1 F [] t758 = true := checkShortTree_node_of rfl t759_ok t760_ok
private theorem st_1633_ok : ∃ st mv, certSigmaS10Tbl.get 1633 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1633) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t758) rfl (checkSigmaMove_freeze_of rfl rfl t758_ok)

private def st_1634 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 1)
private def h769 : HereWit := (DF 2)
private theorem h769_ok : checkHereWit certSigmaS10Tbl st_1634 1 [F] h769 = true := rfl
private def t770 : ShortTree := (PL 2 1)
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [F,F] t770 = true := rfl
private def h772 : HereWit := (DF 4)
private theorem h772_ok : checkHereWit certSigmaS10Tbl st_1634 1 [F,T] h772 = true := rfl
private def t773 : ShortTree := (PL 4 0)
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [F,T,F] t773 = true := rfl
private def h775 : HereWit := (DF 4)
private theorem h775_ok : checkHereWit certSigmaS10Tbl st_1634 1 [F,T,T] h775 = true := rfl
private def h777 : HereWit := (DF 4)
private theorem h777_ok : checkHereWit certSigmaS10Tbl st_1634 1 [F,T,T,F] h777 = true := rfl
private def t778 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [F,T,T,F,F] t778 = true := rfl
private def t779 : ShortTree := PF
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [F,T,T,F,T] t779 = true := rfl
private def t776 : ShortTree := SN (some h777) t778 t779
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [F,T,T,F] t776 = true := checkShortTree_node_of h777_ok t778_ok t779_ok
private def t780 : ShortTree := PF
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [F,T,T,T] t780 = true := rfl
private def t774 : ShortTree := SN (some h775) t776 t780
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [F,T,T] t774 = true := checkShortTree_node_of h775_ok t776_ok t780_ok
private def t771 : ShortTree := SN (some h772) t773 t774
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [F,T] t771 = true := checkShortTree_node_of h772_ok t773_ok t774_ok
private def t768 : ShortTree := SN (some h769) t770 t771
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [F] t768 = true := checkShortTree_node_of h769_ok t770_ok t771_ok
private def t781 : ShortTree := (PL 4 0)
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [T] t781 = true := rfl
private def t767 : ShortTree := SN none t768 t781
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_1634 1 T [] t767 = true := checkShortTree_node_of rfl t768_ok t781_ok
private theorem st_1634_ok : ∃ st mv, certSigmaS10Tbl.get 1634 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1634) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t767) rfl (checkSigmaMove_freeze_of rfl rfl t767_ok)

private def st_1635 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 1)
private def t783 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 2428 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_1635 1 T [F] t783 = true := rfl
private def t784 : ShortTree := (PL 4 0)
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_1635 1 T [T] t784 = true := rfl
private def t782 : ShortTree := SN none t783 t784
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_1635 1 T [] t782 = true := checkShortTree_node_of rfl t783_ok t784_ok
private theorem st_1635_ok : ∃ st mv, certSigmaS10Tbl.get 1635 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1635) (mv := MF 1 T (LS (SW 2427 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t782) rfl (checkSigmaMove_freeze_of rfl rfl t782_ok)

private def st_1636 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 3)
private def h787 : HereWit := (DF 1)
private theorem h787_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F] h787 = true := rfl
private def t788 : ShortTree := (PR 1 2)
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F] t788 = true := rfl
private def h790_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [0] [] [F,T,F,F] [F,T,F]),(SF [3] [] [F,T,F,T] [F,T,F]),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,T,F,T]] [T] [])] 3)
private def d791_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d791_tl_ok : checkDesubChildren certSigmaS10Tbl h790_st A0 0 T 9 d791_tl = true := rfl
private def d792 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d792_ok : checkDesubTree certSigmaS10Tbl h790_st (A0.setS 0 8) d792 = true := rfl
private def d791_l8 : List DesubTree := d792 :: d791_tl
private theorem d791_l8_ok : checkDesubChildren certSigmaS10Tbl h790_st A0 0 T 8 d791_l8 = true := checkDesubChildren_cons_of d792_ok d791_tl_ok
private def d793 : DesubTree := (DL 0)
private theorem d793_ok : checkDesubTree certSigmaS10Tbl h790_st (A0.setS 0 7) d793 = true := rfl
private def d791_l7 : List DesubTree := d793 :: d791_l8
private theorem d791_l7_ok : checkDesubChildren certSigmaS10Tbl h790_st A0 0 T 7 d791_l7 = true := checkDesubChildren_cons_of d793_ok d791_l8_ok
private def d794 : DesubTree := (DL 6)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl h790_st (A0.setS 0 6) d794 = true := rfl
private def d791_l6 : List DesubTree := d794 :: d791_l7
private theorem d791_l6_ok : checkDesubChildren certSigmaS10Tbl h790_st A0 0 T 6 d791_l6 = true := checkDesubChildren_cons_of d794_ok d791_l7_ok
private def d795 : DesubTree := (DL 6)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl h790_st (A0.setS 0 5) d795 = true := rfl
private def d791_l5 : List DesubTree := d795 :: d791_l6
private theorem d791_l5_ok : checkDesubChildren certSigmaS10Tbl h790_st A0 0 T 5 d791_l5 = true := checkDesubChildren_cons_of d795_ok d791_l6_ok
private def d796 : DesubTree := (DL 0)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl h790_st (A0.setS 0 4) d796 = true := rfl
private def d791_l4 : List DesubTree := d796 :: d791_l5
private theorem d791_l4_ok : checkDesubChildren certSigmaS10Tbl h790_st A0 0 T 4 d791_l4 = true := checkDesubChildren_cons_of d796_ok d791_l5_ok
private def d797 : DesubTree := (DL 6)
private theorem d797_ok : checkDesubTree certSigmaS10Tbl h790_st (A0.setS 0 3) d797 = true := rfl
private def d791_l3 : List DesubTree := d797 :: d791_l4
private theorem d791_l3_ok : checkDesubChildren certSigmaS10Tbl h790_st A0 0 T 3 d791_l3 = true := checkDesubChildren_cons_of d797_ok d791_l4_ok
private def d798 : DesubTree := (DL 6)
private theorem d798_ok : checkDesubTree certSigmaS10Tbl h790_st (A0.setS 0 2) d798 = true := rfl
private def d791_l2 : List DesubTree := d798 :: d791_l3
private theorem d791_l2_ok : checkDesubChildren certSigmaS10Tbl h790_st A0 0 T 2 d791_l2 = true := checkDesubChildren_cons_of d798_ok d791_l3_ok
private def d799 : DesubTree := (DL 0)
private theorem d799_ok : checkDesubTree certSigmaS10Tbl h790_st (A0.setS 0 1) d799 = true := rfl
private def d791_l1 : List DesubTree := d799 :: d791_l2
private theorem d791_l1_ok : checkDesubChildren certSigmaS10Tbl h790_st A0 0 T 1 d791_l1 = true := checkDesubChildren_cons_of d799_ok d791_l2_ok
private def d800 : DesubTree := (DL 0)
private theorem d800_ok : checkDesubTree certSigmaS10Tbl h790_st (A0.setS 0 0) d800 = true := rfl
private def d791_l0 : List DesubTree := d800 :: d791_l1
private theorem d791_l0_ok : checkDesubChildren certSigmaS10Tbl h790_st A0 0 T 0 d791_l0 = true := checkDesubChildren_cons_of d800_ok d791_l1_ok
private def d791 : DesubTree := BS 0 d791_l0
private theorem d791_ok : checkDesubTree certSigmaS10Tbl h790_st A0 d791 = true := checkDesubTree_branchS_of rfl d791_l0_ok
private def h790 : HereWit := HD d791
private theorem h790_ok : checkHereWit certSigmaS10Tbl st_1636 2 [T,F] h790 = true := checkHereWit_deadDesub_of (st' := h790_st) rfl d791_ok
private def h802_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [3] [] [F,F,T,F,T] [F,F,T,F]),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,F,T,F,T]] [T] [])] 3)
private def d803_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d803_tl_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 T 9 d803_tl = true := rfl
private def d804 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d804_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setS 0 8) d804 = true := rfl
private def d803_l8 : List DesubTree := d804 :: d803_tl
private theorem d803_l8_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 T 8 d803_l8 = true := checkDesubChildren_cons_of d804_ok d803_tl_ok
private def d805 : DesubTree := (DL 0)
private theorem d805_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setS 0 7) d805 = true := rfl
private def d803_l7 : List DesubTree := d805 :: d803_l8
private theorem d803_l7_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 T 7 d803_l7 = true := checkDesubChildren_cons_of d805_ok d803_l8_ok
private def d806 : DesubTree := (DL 6)
private theorem d806_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setS 0 6) d806 = true := rfl
private def d803_l6 : List DesubTree := d806 :: d803_l7
private theorem d803_l6_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 T 6 d803_l6 = true := checkDesubChildren_cons_of d806_ok d803_l7_ok
private def d807 : DesubTree := (DL 6)
private theorem d807_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setS 0 5) d807 = true := rfl
private def d803_l5 : List DesubTree := d807 :: d803_l6
private theorem d803_l5_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 T 5 d803_l5 = true := checkDesubChildren_cons_of d807_ok d803_l6_ok
private def d808 : DesubTree := (DL 0)
private theorem d808_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setS 0 4) d808 = true := rfl
private def d803_l4 : List DesubTree := d808 :: d803_l5
private theorem d803_l4_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 T 4 d803_l4 = true := checkDesubChildren_cons_of d808_ok d803_l5_ok
private def d809 : DesubTree := (DL 6)
private theorem d809_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setS 0 3) d809 = true := rfl
private def d803_l3 : List DesubTree := d809 :: d803_l4
private theorem d803_l3_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 T 3 d803_l3 = true := checkDesubChildren_cons_of d809_ok d803_l4_ok
private def d810 : DesubTree := (DL 6)
private theorem d810_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setS 0 2) d810 = true := rfl
private def d803_l2 : List DesubTree := d810 :: d803_l3
private theorem d803_l2_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 T 2 d803_l2 = true := checkDesubChildren_cons_of d810_ok d803_l3_ok
private def d811 : DesubTree := (DL 0)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setS 0 1) d811 = true := rfl
private def d803_l1 : List DesubTree := d811 :: d803_l2
private theorem d803_l1_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 T 1 d803_l1 = true := checkDesubChildren_cons_of d811_ok d803_l2_ok
private def d812 : DesubTree := (DL 0)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setS 0 0) d812 = true := rfl
private def d803_l0 : List DesubTree := d812 :: d803_l1
private theorem d803_l0_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 T 0 d803_l0 = true := checkDesubChildren_cons_of d812_ok d803_l1_ok
private def d803 : DesubTree := BS 0 d803_l0
private theorem d803_ok : checkDesubTree certSigmaS10Tbl h802_st A0 d803 = true := checkDesubTree_branchS_of rfl d803_l0_ok
private def h802 : HereWit := HD d803
private theorem h802_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F,T,F] h802 = true := checkHereWit_deadDesub_of (st' := h802_st) rfl d803_ok
private def t813 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 2) (SN (some (HS (SW 2430 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SN (some (DF 7)) (PR 7 1) (PR 1 2)) PF)))
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F,T,F] t813 = true := rfl
private def t814 : ShortTree := PF
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F,T,F] t814 = true := rfl
private def t801 : ShortTree := SN (some h802) t813 t814
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,T,F] t801 = true := checkShortTree_node_of h802_ok t813_ok t814_ok
private def t815 : ShortTree := (PR 7 1)
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,T,F] t815 = true := rfl
private def t789 : ShortTree := SN (some h790) t801 t815
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F] t789 = true := checkShortTree_node_of h790_ok t801_ok t815_ok
private def t786 : ShortTree := SN (some h787) t788 t789
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F] t786 = true := checkShortTree_node_of h787_ok t788_ok t789_ok
private def h817 : HereWit := (HS (SW 3624 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h817_ok : checkHereWit certSigmaS10Tbl st_1636 2 [T] h817 = true := rfl
private def h819_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [0] [] [F,F,T,F] [F,F,T]),(SF [3] [] [F,F,T,T] [F,F,T]),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,3] [[F,F,T,T]] [T] [])] 3)
private def d820_tl : List DesubTree := [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d820_tl_ok : checkDesubChildren certSigmaS10Tbl h819_st A0 0 F 4 d820_tl = true := rfl
private def d821 : DesubTree := (DR 6)
private theorem d821_ok : checkDesubTree certSigmaS10Tbl h819_st (A0.setP 0 3) d821 = true := rfl
private def d820_l3 : List DesubTree := d821 :: d820_tl
private theorem d820_l3_ok : checkDesubChildren certSigmaS10Tbl h819_st A0 0 F 3 d820_l3 = true := checkDesubChildren_cons_of d821_ok d820_tl_ok
private def d822 : DesubTree := (DR 6)
private theorem d822_ok : checkDesubTree certSigmaS10Tbl h819_st (A0.setP 0 2) d822 = true := rfl
private def d820_l2 : List DesubTree := d822 :: d820_l3
private theorem d820_l2_ok : checkDesubChildren certSigmaS10Tbl h819_st A0 0 F 2 d820_l2 = true := checkDesubChildren_cons_of d822_ok d820_l3_ok
private def d823 : DesubTree := (DR 6)
private theorem d823_ok : checkDesubTree certSigmaS10Tbl h819_st (A0.setP 0 1) d823 = true := rfl
private def d820_l1 : List DesubTree := d823 :: d820_l2
private theorem d820_l1_ok : checkDesubChildren certSigmaS10Tbl h819_st A0 0 F 1 d820_l1 = true := checkDesubChildren_cons_of d823_ok d820_l2_ok
private def d824_tl : List DesubTree := [(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d824_tl_ok : checkDesubChildren certSigmaS10Tbl h819_st (A0.setP 0 0) 1 T 4 d824_tl = true := rfl
private def d825 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)])
private theorem d825_ok : checkDesubTree certSigmaS10Tbl h819_st ((A0.setP 0 0).setS 1 3) d825 = true := rfl
private def d824_l3 : List DesubTree := d825 :: d824_tl
private theorem d824_l3_ok : checkDesubChildren certSigmaS10Tbl h819_st (A0.setP 0 0) 1 T 3 d824_l3 = true := checkDesubChildren_cons_of d825_ok d824_tl_ok
private def d826 : DesubTree := (DG 0 0)
private theorem d826_ok : checkDesubTree certSigmaS10Tbl h819_st ((A0.setP 0 0).setS 1 2) d826 = true := rfl
private def d824_l2 : List DesubTree := d826 :: d824_l3
private theorem d824_l2_ok : checkDesubChildren certSigmaS10Tbl h819_st (A0.setP 0 0) 1 T 2 d824_l2 = true := checkDesubChildren_cons_of d826_ok d824_l3_ok
private def d827 : DesubTree := (DG 0 0)
private theorem d827_ok : checkDesubTree certSigmaS10Tbl h819_st ((A0.setP 0 0).setS 1 1) d827 = true := rfl
private def d824_l1 : List DesubTree := d827 :: d824_l2
private theorem d824_l1_ok : checkDesubChildren certSigmaS10Tbl h819_st (A0.setP 0 0) 1 T 1 d824_l1 = true := checkDesubChildren_cons_of d827_ok d824_l2_ok
private def d828 : DesubTree := (DG 0 0)
private theorem d828_ok : checkDesubTree certSigmaS10Tbl h819_st ((A0.setP 0 0).setS 1 0) d828 = true := rfl
private def d824_l0 : List DesubTree := d828 :: d824_l1
private theorem d824_l0_ok : checkDesubChildren certSigmaS10Tbl h819_st (A0.setP 0 0) 1 T 0 d824_l0 = true := checkDesubChildren_cons_of d828_ok d824_l1_ok
private def d824 : DesubTree := BS 1 d824_l0
private theorem d824_ok : checkDesubTree certSigmaS10Tbl h819_st (A0.setP 0 0) d824 = true := checkDesubTree_branchS_of rfl d824_l0_ok
private def d820_l0 : List DesubTree := d824 :: d820_l1
private theorem d820_l0_ok : checkDesubChildren certSigmaS10Tbl h819_st A0 0 F 0 d820_l0 = true := checkDesubChildren_cons_of d824_ok d820_l1_ok
private def d820 : DesubTree := BP 0 d820_l0
private theorem d820_ok : checkDesubTree certSigmaS10Tbl h819_st A0 d820 = true := checkDesubTree_branchP_of rfl d820_l0_ok
private def h819 : HereWit := HD d820
private theorem h819_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F,T] h819 = true := checkHereWit_deadDesub_of (st' := h819_st) rfl d820_ok
private def h830 : HereWit := (DF 1)
private theorem h830_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F,F,T] h830 = true := rfl
private def t831 : ShortTree := PF
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F,F,T] t831 = true := rfl
private def h833 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h833_ok : checkHereWit certSigmaS10Tbl st_1636 2 [T,F,F,T] h833 = true := rfl
private def h835 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h835_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F,T,F,F,T] h835 = true := rfl
private def h837 : HereWit := (DF 1)
private theorem h837_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F,F,T,F,F,T] h837 = true := rfl
private def t838 : ShortTree := PF
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F,F,T,F,F,T] t838 = true := rfl
private def h840 : HereWit := (DF 1)
private theorem h840_ok : checkHereWit certSigmaS10Tbl st_1636 2 [T,F,F,T,F,F,T] h840 = true := rfl
private def t841 : ShortTree := PF
private theorem t841_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,T,F,F,T,F,F,T] t841 = true := rfl
private def h843 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h843_ok : checkHereWit certSigmaS10Tbl st_1636 2 [T,T,F,F,T,F,F,T] h843 = true := rfl
private def h845 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h845_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F,T,T,F,F,T,F,F,T] h845 = true := rfl
private def t846 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 7)) (PR 7 1) (SL (HS (SW 2431 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))))
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F,T,T,F,F,T,F,F,T] t846 = true := rfl
private def t847 : ShortTree := PF
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F,T,T,F,F,T,F,F,T] t847 = true := rfl
private def t844 : ShortTree := SN (some h845) t846 t847
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,T,T,F,F,T,F,F,T] t844 = true := checkShortTree_node_of h845_ok t846_ok t847_ok
private def t848 : ShortTree := PF
private theorem t848_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,T,T,F,F,T,F,F,T] t848 = true := rfl
private def t842 : ShortTree := SN (some h843) t844 t848
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,T,F,F,T,F,F,T] t842 = true := checkShortTree_node_of h843_ok t844_ok t848_ok
private def t839 : ShortTree := SN (some h840) t841 t842
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F,F,T,F,F,T] t839 = true := checkShortTree_node_of h840_ok t841_ok t842_ok
private def t836 : ShortTree := SN (some h837) t838 t839
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F,T,F,F,T] t836 = true := checkShortTree_node_of h837_ok t838_ok t839_ok
private def t849 : ShortTree := PF
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F,T,F,F,T] t849 = true := rfl
private def t834 : ShortTree := SN (some h835) t836 t849
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,T,F,F,T] t834 = true := checkShortTree_node_of h835_ok t836_ok t849_ok
private def h851 : HereWit := (HS (SW 2432 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h851_ok : checkHereWit certSigmaS10Tbl st_1636 2 [T,T,F,F,T] h851 = true := rfl
private def h853 : HereWit := (DF 7)
private theorem h853_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F,T,T,F,F,T] h853 = true := rfl
private def t854 : ShortTree := (PR 7 1)
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F,T,T,F,F,T] t854 = true := rfl
private def h856 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h856_ok : checkHereWit certSigmaS10Tbl st_1636 2 [T,F,T,T,F,F,T] h856 = true := rfl
private def h858 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h858_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F,T,F,T,T,F,F,T] h858 = true := rfl
private def h860 : HereWit := (DF 1)
private theorem h860_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F,F,T,F,T,T,F,F,T] h860 = true := rfl
private def t861 : ShortTree := PF
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F,F,T,F,T,T,F,F,T] t861 = true := rfl
private def h863 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h863_ok : checkHereWit certSigmaS10Tbl st_1636 2 [T,F,F,T,F,T,T,F,F,T] h863 = true := rfl
private def h865 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h865_ok : checkHereWit certSigmaS10Tbl st_1636 2 [F,T,F,F,T,F,T,T,F,F,T] h865 = true := rfl
private def t866 : ShortTree := (SL (DF 1))
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F,T,F,F,T,F,T,T,F,F,T] t866 = true := rfl
private def t867 : ShortTree := PF
private theorem t867_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F,T,F,F,T,F,T,T,F,F,T] t867 = true := rfl
private def t864 : ShortTree := SN (some h865) t866 t867
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,T,F,F,T,F,T,T,F,F,T] t864 = true := checkShortTree_node_of h865_ok t866_ok t867_ok
private def t868 : ShortTree := (PR 1 2)
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,T,F,F,T,F,T,T,F,F,T] t868 = true := rfl
private def t862 : ShortTree := SN (some h863) t864 t868
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F,F,T,F,T,T,F,F,T] t862 = true := checkShortTree_node_of h863_ok t864_ok t868_ok
private def t859 : ShortTree := SN (some h860) t861 t862
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F,T,F,T,T,F,F,T] t859 = true := checkShortTree_node_of h860_ok t861_ok t862_ok
private def t869 : ShortTree := PF
private theorem t869_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F,T,F,T,T,F,F,T] t869 = true := rfl
private def t857 : ShortTree := SN (some h858) t859 t869
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,T,F,T,T,F,F,T] t857 = true := checkShortTree_node_of h858_ok t859_ok t869_ok
private def t870 : ShortTree := PF
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,T,F,T,T,F,F,T] t870 = true := rfl
private def t855 : ShortTree := SN (some h856) t857 t870
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F,T,T,F,F,T] t855 = true := checkShortTree_node_of h856_ok t857_ok t870_ok
private def t852 : ShortTree := SN (some h853) t854 t855
private theorem t852_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,T,T,F,F,T] t852 = true := checkShortTree_node_of h853_ok t854_ok t855_ok
private def t871 : ShortTree := PF
private theorem t871_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,T,T,F,F,T] t871 = true := rfl
private def t850 : ShortTree := SN (some h851) t852 t871
private theorem t850_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,T,F,F,T] t850 = true := checkShortTree_node_of h851_ok t852_ok t871_ok
private def t832 : ShortTree := SN (some h833) t834 t850
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F,F,T] t832 = true := checkShortTree_node_of h833_ok t834_ok t850_ok
private def t829 : ShortTree := SN (some h830) t831 t832
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,F,T] t829 = true := checkShortTree_node_of h830_ok t831_ok t832_ok
private def t872 : ShortTree := (PR 1 2)
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,F,T] t872 = true := rfl
private def t818 : ShortTree := SN (some h819) t829 t872
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [F,T] t818 = true := checkShortTree_node_of h819_ok t829_ok t872_ok
private def t873 : ShortTree := (PR 7 1)
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T,T] t873 = true := rfl
private def t816 : ShortTree := SN (some h817) t818 t873
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [T] t816 = true := checkShortTree_node_of h817_ok t818_ok t873_ok
private def t785 : ShortTree := SN none t786 t816
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_1636 2 F [] t785 = true := checkShortTree_node_of rfl t786_ok t816_ok
private theorem st_1636_ok : ∃ st mv, certSigmaS10Tbl.get 1636 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1636) (mv := MF 2 F (LS (SW 2429 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t785) rfl (checkSigmaMove_freeze_of rfl rfl t785_ok)

private def st_1637 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F]),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,F,T] [F,T,F]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,T]] [T] [])] 1)
private def lst_1637 : SState := ⟨st_1637.frags, setBit4 st_1637.lmask 1⟩
private def d874_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d874_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1637 A0 0 T 9 d874_tl = true := rfl
private def d875 : DesubTree := (BP 1 [(DG 2 1),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d875_ok : checkDesubTree certSigmaS10Tbl lst_1637 (A0.setS 0 8) d875 = true := rfl
private def d874_l8 : List DesubTree := d875 :: d874_tl
private theorem d874_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1637 A0 0 T 8 d874_l8 = true := checkDesubChildren_cons_of d875_ok d874_tl_ok
private def d876 : DesubTree := (DL 0)
private theorem d876_ok : checkDesubTree certSigmaS10Tbl lst_1637 (A0.setS 0 7) d876 = true := rfl
private def d874_l7 : List DesubTree := d876 :: d874_l8
private theorem d874_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1637 A0 0 T 7 d874_l7 = true := checkDesubChildren_cons_of d876_ok d874_l8_ok
private def d877 : DesubTree := (DL 0)
private theorem d877_ok : checkDesubTree certSigmaS10Tbl lst_1637 (A0.setS 0 6) d877 = true := rfl
private def d874_l6 : List DesubTree := d877 :: d874_l7
private theorem d874_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1637 A0 0 T 6 d874_l6 = true := checkDesubChildren_cons_of d877_ok d874_l7_ok
private def d878 : DesubTree := (DL 0)
private theorem d878_ok : checkDesubTree certSigmaS10Tbl lst_1637 (A0.setS 0 5) d878 = true := rfl
private def d874_l5 : List DesubTree := d878 :: d874_l6
private theorem d874_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1637 A0 0 T 5 d874_l5 = true := checkDesubChildren_cons_of d878_ok d874_l6_ok
private def d879 : DesubTree := (DL 0)
private theorem d879_ok : checkDesubTree certSigmaS10Tbl lst_1637 (A0.setS 0 4) d879 = true := rfl
private def d874_l4 : List DesubTree := d879 :: d874_l5
private theorem d874_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1637 A0 0 T 4 d874_l4 = true := checkDesubChildren_cons_of d879_ok d874_l5_ok
private def d880 : DesubTree := (DL 0)
private theorem d880_ok : checkDesubTree certSigmaS10Tbl lst_1637 (A0.setS 0 3) d880 = true := rfl
private def d874_l3 : List DesubTree := d880 :: d874_l4
private theorem d874_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1637 A0 0 T 3 d874_l3 = true := checkDesubChildren_cons_of d880_ok d874_l4_ok
private def d881 : DesubTree := (DL 0)
private theorem d881_ok : checkDesubTree certSigmaS10Tbl lst_1637 (A0.setS 0 2) d881 = true := rfl
private def d874_l2 : List DesubTree := d881 :: d874_l3
private theorem d874_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1637 A0 0 T 2 d874_l2 = true := checkDesubChildren_cons_of d881_ok d874_l3_ok
private def d882 : DesubTree := (DL 0)
private theorem d882_ok : checkDesubTree certSigmaS10Tbl lst_1637 (A0.setS 0 1) d882 = true := rfl
private def d874_l1 : List DesubTree := d882 :: d874_l2
private theorem d874_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1637 A0 0 T 1 d874_l1 = true := checkDesubChildren_cons_of d882_ok d874_l2_ok
private def d883 : DesubTree := (DL 0)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl lst_1637 (A0.setS 0 0) d883 = true := rfl
private def d874_l0 : List DesubTree := d883 :: d874_l1
private theorem d874_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1637 A0 0 T 0 d874_l0 = true := checkDesubChildren_cons_of d883_ok d874_l1_ok
private def d874 : DesubTree := BS 0 d874_l0
private theorem d874_ok : checkDesubTree certSigmaS10Tbl lst_1637 A0 d874 = true := checkDesubTree_branchS_of rfl d874_l0_ok
private def t885 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0)]))) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1)))
private theorem t885_ok : checkShortTree certSigmaS10Tbl st_1637 1 F [F] t885 = true := rfl
private def t886 : ShortTree := (PR 4 0)
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_1637 1 F [T] t886 = true := rfl
private def t884 : ShortTree := SN none t885 t886
private theorem t884_ok : checkShortTree certSigmaS10Tbl st_1637 1 F [] t884 = true := checkShortTree_node_of rfl t885_ok t886_ok
private theorem st_1637_ok : ∃ st mv, certSigmaS10Tbl.get 1637 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1637) (mv := MF 1 F (LD d874) t884) rfl (checkSigmaMove_freeze_of rfl d874_ok t884_ok)

private def st_1638 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,F,T,F,T] [F,F,T,F]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,T]] [T] [])] 1)
private def t887 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (PR 6 1) (PR 4 0)) PF))) (PR 2 2)) (PR 6 1)))
private theorem t887_ok : checkShortTree certSigmaS10Tbl st_1638 1 F [] t887 = true := rfl
private theorem st_1638_ok : ∃ st mv, certSigmaS10Tbl.get 1638 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1638) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t887) rfl (checkSigmaMove_freeze_of rfl rfl t887_ok)

private def st_1639 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [T] [])] 1)
private def t889 : ShortTree := (PL 7 0)
private theorem t889_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [F] t889 = true := rfl
private def h891 : HereWit := (DF 7)
private theorem h891_ok : checkHereWit certSigmaS10Tbl st_1639 2 [T] h891 = true := rfl
private def h893 : HereWit := (DF 9)
private theorem h893_ok : checkHereWit certSigmaS10Tbl st_1639 2 [T,F] h893 = true := rfl
private def h895 : HereWit := (DF 3)
private theorem h895_ok : checkHereWit certSigmaS10Tbl st_1639 2 [T,F,F] h895 = true := rfl
private def t896 : ShortTree := PF
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,F] t896 = true := rfl
private def h898 : HereWit := (DF 7)
private theorem h898_ok : checkHereWit certSigmaS10Tbl st_1639 2 [T,F,F,T] h898 = true := rfl
private def t899 : ShortTree := (PL 7 0)
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T,F] t899 = true := rfl
private def h901 : HereWit := (DF 7)
private theorem h901_ok : checkHereWit certSigmaS10Tbl st_1639 2 [T,F,F,T,T] h901 = true := rfl
private def h903 : HereWit := (DF 7)
private theorem h903_ok : checkHereWit certSigmaS10Tbl st_1639 2 [T,F,F,T,T,F] h903 = true := rfl
private def h905 : HereWit := (DF 3)
private theorem h905_ok : checkHereWit certSigmaS10Tbl st_1639 2 [T,F,F,T,T,F,F] h905 = true := rfl
private def t906 : ShortTree := PF
private theorem t906_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T,T,F,F,F] t906 = true := rfl
private def h908 : HereWit := (DF 7)
private theorem h908_ok : checkHereWit certSigmaS10Tbl st_1639 2 [T,F,F,T,T,F,F,T] h908 = true := rfl
private def t909 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]))) (SL (DF 3)) (SL (DF 7)))) PF)
private theorem t909_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T,T,F,F,T,F] t909 = true := rfl
private def t910 : ShortTree := PF
private theorem t910_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T,T,F,F,T,T] t910 = true := rfl
private def t907 : ShortTree := SN (some h908) t909 t910
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T,T,F,F,T] t907 = true := checkShortTree_node_of h908_ok t909_ok t910_ok
private def t904 : ShortTree := SN (some h905) t906 t907
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T,T,F,F] t904 = true := checkShortTree_node_of h905_ok t906_ok t907_ok
private def t911 : ShortTree := PF
private theorem t911_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T,T,F,T] t911 = true := rfl
private def t902 : ShortTree := SN (some h903) t904 t911
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T,T,F] t902 = true := checkShortTree_node_of h903_ok t904_ok t911_ok
private def t912 : ShortTree := PF
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T,T,T] t912 = true := rfl
private def t900 : ShortTree := SN (some h901) t902 t912
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T,T] t900 = true := checkShortTree_node_of h901_ok t902_ok t912_ok
private def t897 : ShortTree := SN (some h898) t899 t900
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F,T] t897 = true := checkShortTree_node_of h898_ok t899_ok t900_ok
private def t894 : ShortTree := SN (some h895) t896 t897
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,F] t894 = true := checkShortTree_node_of h895_ok t896_ok t897_ok
private def t913 : ShortTree := (PL 3 1)
private theorem t913_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F,T] t913 = true := rfl
private def t892 : ShortTree := SN (some h893) t894 t913
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,F] t892 = true := checkShortTree_node_of h893_ok t894_ok t913_ok
private def t914 : ShortTree := (PL 3 1)
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T,T] t914 = true := rfl
private def t890 : ShortTree := SN (some h891) t892 t914
private theorem t890_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [T] t890 = true := checkShortTree_node_of h891_ok t892_ok t914_ok
private def t888 : ShortTree := SN none t889 t890
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_1639 2 T [] t888 = true := checkShortTree_node_of rfl t889_ok t890_ok
private theorem st_1639_ok : ∃ st mv, certSigmaS10Tbl.get 1639 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1639) (mv := MF 2 T (LD (BS 2 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 7),(DL 7),(DL 7),(DL 7)])) t888) rfl (checkSigmaMove_freeze_of rfl rfl t888_ok)

private def st_1640 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def h917 : HereWit := (HS (SW 3662 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h917_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F] h917 = true := rfl
private def h919 : HereWit := (DF 3)
private theorem h919_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F,F] h919 = true := rfl
private def t920 : ShortTree := PF
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,F] t920 = true := rfl
private def h922 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h922_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F,F,T] h922 = true := rfl
private def h924 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h924_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F,F,T,F] h924 = true := rfl
private def t925 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SL (DF 3)) PF) PF)) PF) PF)))
private theorem t925_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,F,F] t925 = true := rfl
private def t926 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 9)) (SL (DF 3)) PF) PF))) PF) PF))
private theorem t926_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,F,T] t926 = true := rfl
private def t923 : ShortTree := SN (some h924) t925 t926
private theorem t923_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,F] t923 = true := checkShortTree_node_of h924_ok t925_ok t926_ok
private def h928 : HereWit := (DF 7)
private theorem h928_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F,F,T,T] h928 = true := rfl
private def h930 : HereWit := (DF 9)
private theorem h930_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F,F,T,T,F] h930 = true := rfl
private def h932 : HereWit := (DF 3)
private theorem h932_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F,F,T,T,F,F] h932 = true := rfl
private def t933 : ShortTree := PF
private theorem t933_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F,F] t933 = true := rfl
private def h935 : HereWit := (DF 7)
private theorem h935_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F,F,T,T,F,F,T] h935 = true := rfl
private def h937 : HereWit := (DF 9)
private theorem h937_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F,F,T,T,F,F,T,F] h937 = true := rfl
private def h939 : HereWit := (DF 3)
private theorem h939_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F,F,T,T,F,F,T,F,F] h939 = true := rfl
private def t940 : ShortTree := PF
private theorem t940_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F,T,F,F,F] t940 = true := rfl
private def h942 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h942_ok : checkHereWit certSigmaS10Tbl st_1640 2 [F,F,T,T,F,F,T,F,F,T] h942 = true := rfl
private def t943 : ShortTree := (SN (some (DF 3)) PF (SL (DF 3)))
private theorem t943_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F,T,F,F,T,F] t943 = true := rfl
private def t944 : ShortTree := (SN (some (DF 7)) (SL (DF 9)) PF)
private theorem t944_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F,T,F,F,T,T] t944 = true := rfl
private def t941 : ShortTree := SN (some h942) t943 t944
private theorem t941_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F,T,F,F,T] t941 = true := checkShortTree_node_of h942_ok t943_ok t944_ok
private def t938 : ShortTree := SN (some h939) t940 t941
private theorem t938_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F,T,F,F] t938 = true := checkShortTree_node_of h939_ok t940_ok t941_ok
private def t945 : ShortTree := PF
private theorem t945_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F,T,F,T] t945 = true := rfl
private def t936 : ShortTree := SN (some h937) t938 t945
private theorem t936_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F,T,F] t936 = true := checkShortTree_node_of h937_ok t938_ok t945_ok
private def t946 : ShortTree := PF
private theorem t946_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F,T,T] t946 = true := rfl
private def t934 : ShortTree := SN (some h935) t936 t946
private theorem t934_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F,T] t934 = true := checkShortTree_node_of h935_ok t936_ok t946_ok
private def t931 : ShortTree := SN (some h932) t933 t934
private theorem t931_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,F] t931 = true := checkShortTree_node_of h932_ok t933_ok t934_ok
private def t947 : ShortTree := PF
private theorem t947_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F,T] t947 = true := rfl
private def t929 : ShortTree := SN (some h930) t931 t947
private theorem t929_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,F] t929 = true := checkShortTree_node_of h930_ok t931_ok t947_ok
private def t948 : ShortTree := PF
private theorem t948_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T,T] t948 = true := rfl
private def t927 : ShortTree := SN (some h928) t929 t948
private theorem t927_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T,T] t927 = true := checkShortTree_node_of h928_ok t929_ok t948_ok
private def t921 : ShortTree := SN (some h922) t923 t927
private theorem t921_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F,T] t921 = true := checkShortTree_node_of h922_ok t923_ok t927_ok
private def t918 : ShortTree := SN (some h919) t920 t921
private theorem t918_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,F] t918 = true := checkShortTree_node_of h919_ok t920_ok t921_ok
private def t949 : ShortTree := (PL 7 0)
private theorem t949_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F,T] t949 = true := rfl
private def t916 : ShortTree := SN (some h917) t918 t949
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [F] t916 = true := checkShortTree_node_of h917_ok t918_ok t949_ok
private def t950 : ShortTree := (PL 7 0)
private theorem t950_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [T] t950 = true := rfl
private def t915 : ShortTree := SN none t916 t950
private theorem t915_ok : checkShortTree certSigmaS10Tbl st_1640 2 T [] t915 = true := checkShortTree_node_of rfl t916_ok t950_ok
private theorem st_1640_ok : ∃ st mv, certSigmaS10Tbl.get 1640 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1640) (mv := MF 2 T (LD (BS 2 [(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)])) t915) rfl (checkSigmaMove_freeze_of rfl rfl t915_ok)

private def st_1641 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,F,T,T] [F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,T]] [T] [])] 1)
private def lst_1641 : SState := ⟨st_1641.frags, setBit4 st_1641.lmask 1⟩
private def d951_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d951_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1641 A0 0 F 1 d951_tl = true := rfl
private def d952_tl : List DesubTree := [(DG 2 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d952_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1641 (A0.setP 0 0) 1 T 4 d952_tl = true := rfl
private def d953 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])
private theorem d953_ok : checkDesubTree certSigmaS10Tbl lst_1641 ((A0.setP 0 0).setS 1 3) d953 = true := rfl
private def d952_l3 : List DesubTree := d953 :: d952_tl
private theorem d952_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1641 (A0.setP 0 0) 1 T 3 d952_l3 = true := checkDesubChildren_cons_of d953_ok d952_tl_ok
private def d954 : DesubTree := (DG 2 0)
private theorem d954_ok : checkDesubTree certSigmaS10Tbl lst_1641 ((A0.setP 0 0).setS 1 2) d954 = true := rfl
private def d952_l2 : List DesubTree := d954 :: d952_l3
private theorem d952_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1641 (A0.setP 0 0) 1 T 2 d952_l2 = true := checkDesubChildren_cons_of d954_ok d952_l3_ok
private def d955 : DesubTree := (DG 2 0)
private theorem d955_ok : checkDesubTree certSigmaS10Tbl lst_1641 ((A0.setP 0 0).setS 1 1) d955 = true := rfl
private def d952_l1 : List DesubTree := d955 :: d952_l2
private theorem d952_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1641 (A0.setP 0 0) 1 T 1 d952_l1 = true := checkDesubChildren_cons_of d955_ok d952_l2_ok
private def d956 : DesubTree := (DG 2 0)
private theorem d956_ok : checkDesubTree certSigmaS10Tbl lst_1641 ((A0.setP 0 0).setS 1 0) d956 = true := rfl
private def d952_l0 : List DesubTree := d956 :: d952_l1
private theorem d952_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1641 (A0.setP 0 0) 1 T 0 d952_l0 = true := checkDesubChildren_cons_of d956_ok d952_l1_ok
private def d952 : DesubTree := BS 1 d952_l0
private theorem d952_ok : checkDesubTree certSigmaS10Tbl lst_1641 (A0.setP 0 0) d952 = true := checkDesubTree_branchS_of rfl d952_l0_ok
private def d951_l0 : List DesubTree := d952 :: d951_tl
private theorem d951_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1641 A0 0 F 0 d951_l0 = true := checkDesubChildren_cons_of d952_ok d951_tl_ok
private def d951 : DesubTree := BP 0 d951_l0
private theorem d951_ok : checkDesubTree certSigmaS10Tbl lst_1641 A0 d951 = true := checkDesubTree_branchP_of rfl d951_l0_ok
private def t957 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (PR 6 1) (PR 4 0)) PF))) (PR 2 2)) (PR 6 1)))
private theorem t957_ok : checkShortTree certSigmaS10Tbl st_1641 1 F [] t957 = true := rfl
private theorem st_1641_ok : ∃ st mv, certSigmaS10Tbl.get 1641 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1641) (mv := MF 1 F (LD d951) t957) rfl (checkSigmaMove_freeze_of rfl d951_ok t957_ok)

private def sl21 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (PR 6 1))) (PR 4 0))),
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 4 0) (PR 6 1))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 1642 sl21 = true := rfl

private def st_1644 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t958 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1))) (PR 4 0))
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_1644 1 F [] t958 = true := rfl
private theorem st_1644_ok : ∃ st mv, certSigmaS10Tbl.get 1644 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1644) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t958) rfl (checkSigmaMove_freeze_of rfl rfl t958_ok)

private def sl22 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 4 0)) PF))) (PR 2 2)) (PR 6 1))))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 1645 sl22 = true := rfl

private def st_1646 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t959 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2434 0 1 0 0 [0,1,3,2,4,7,5,6])))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0))
private theorem t959_ok : checkShortTree certSigmaS10Tbl st_1646 2 T [] t959 = true := rfl
private theorem st_1646_ok : ∃ st mv, certSigmaS10Tbl.get 1646 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1646) (mv := MF 2 T (LS (SW 2433 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t959) rfl (checkSigmaMove_freeze_of rfl rfl t959_ok)

private def st_1647 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 1)
private def h962 : HereWit := (DF 7)
private theorem h962_ok : checkHereWit certSigmaS10Tbl st_1647 2 [F] h962 = true := rfl
private def h964 : HereWit := (DF 3)
private theorem h964_ok : checkHereWit certSigmaS10Tbl st_1647 2 [F,F] h964 = true := rfl
private def t965 : ShortTree := PF
private theorem t965_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [F,F,F] t965 = true := rfl
private def h967 : HereWit := (DF 7)
private theorem h967_ok : checkHereWit certSigmaS10Tbl st_1647 2 [F,F,T] h967 = true := rfl
private def h969 : HereWit := (DF 9)
private theorem h969_ok : checkHereWit certSigmaS10Tbl st_1647 2 [F,F,T,F] h969 = true := rfl
private def t970 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2436 0 1 0 0 [0,1,3,2,4,7,5,6]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HS (SW 2437 0 1 0 0 [0,1,3,2,4,7,5,6])))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF)) PF) PF)))
private theorem t970_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [F,F,T,F,F] t970 = true := rfl
private def t971 : ShortTree := (PL 7 0)
private theorem t971_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [F,F,T,F,T] t971 = true := rfl
private def t968 : ShortTree := SN (some h969) t970 t971
private theorem t968_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [F,F,T,F] t968 = true := checkShortTree_node_of h969_ok t970_ok t971_ok
private def t972 : ShortTree := (PL 7 0)
private theorem t972_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [F,F,T,T] t972 = true := rfl
private def t966 : ShortTree := SN (some h967) t968 t972
private theorem t966_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [F,F,T] t966 = true := checkShortTree_node_of h967_ok t968_ok t972_ok
private def t963 : ShortTree := SN (some h964) t965 t966
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [F,F] t963 = true := checkShortTree_node_of h964_ok t965_ok t966_ok
private def t973 : ShortTree := (PL 7 0)
private theorem t973_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [F,T] t973 = true := rfl
private def t961 : ShortTree := SN (some h962) t963 t973
private theorem t961_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [F] t961 = true := checkShortTree_node_of h962_ok t963_ok t973_ok
private def t974 : ShortTree := (PL 7 0)
private theorem t974_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [T] t974 = true := rfl
private def t960 : ShortTree := SN none t961 t974
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_1647 2 T [] t960 = true := checkShortTree_node_of rfl t961_ok t974_ok
private theorem st_1647_ok : ∃ st mv, certSigmaS10Tbl.get 1647 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1647) (mv := MF 2 T (LS (SW 2435 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t960) rfl (checkSigmaMove_freeze_of rfl rfl t960_ok)

private def st_1648 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def t975 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1))) (PR 4 0))
private theorem t975_ok : checkShortTree certSigmaS10Tbl st_1648 1 F [] t975 = true := rfl
private theorem st_1648_ok : ∃ st mv, certSigmaS10Tbl.get 1648 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1648) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t975) rfl (checkSigmaMove_freeze_of rfl rfl t975_ok)

private def sl23 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 4 0)) PF))) (PR 2 2)) (PR 6 1))))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 1649 sl23 = true := rfl

private def sl24 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (PR 6 1))) (PR 4 0))),
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 4 0) (PR 6 1))))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 1650 sl24 = true := rfl

private def st_1652 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F]),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [1,1] [[F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,F,T] [F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1652 : SState := ⟨st_1652.frags, setBit4 st_1652.lmask 1⟩
private def d976_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])]
private theorem d976_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1652 A0 0 T 6 d976_tl = true := rfl
private def d977 : DesubTree := (DL 0)
private theorem d977_ok : checkDesubTree certSigmaS10Tbl lst_1652 (A0.setS 0 5) d977 = true := rfl
private def d976_l5 : List DesubTree := d977 :: d976_tl
private theorem d976_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1652 A0 0 T 5 d976_l5 = true := checkDesubChildren_cons_of d977_ok d976_tl_ok
private def d978 : DesubTree := (DL 0)
private theorem d978_ok : checkDesubTree certSigmaS10Tbl lst_1652 (A0.setS 0 4) d978 = true := rfl
private def d976_l4 : List DesubTree := d978 :: d976_l5
private theorem d976_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1652 A0 0 T 4 d976_l4 = true := checkDesubChildren_cons_of d978_ok d976_l5_ok
private def d979 : DesubTree := (DL 0)
private theorem d979_ok : checkDesubTree certSigmaS10Tbl lst_1652 (A0.setS 0 3) d979 = true := rfl
private def d976_l3 : List DesubTree := d979 :: d976_l4
private theorem d976_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1652 A0 0 T 3 d976_l3 = true := checkDesubChildren_cons_of d979_ok d976_l4_ok
private def d980 : DesubTree := (DL 0)
private theorem d980_ok : checkDesubTree certSigmaS10Tbl lst_1652 (A0.setS 0 2) d980 = true := rfl
private def d976_l2 : List DesubTree := d980 :: d976_l3
private theorem d976_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1652 A0 0 T 2 d976_l2 = true := checkDesubChildren_cons_of d980_ok d976_l3_ok
private def d981 : DesubTree := (DL 0)
private theorem d981_ok : checkDesubTree certSigmaS10Tbl lst_1652 (A0.setS 0 1) d981 = true := rfl
private def d976_l1 : List DesubTree := d981 :: d976_l2
private theorem d976_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1652 A0 0 T 1 d976_l1 = true := checkDesubChildren_cons_of d981_ok d976_l2_ok
private def d982 : DesubTree := (DL 0)
private theorem d982_ok : checkDesubTree certSigmaS10Tbl lst_1652 (A0.setS 0 0) d982 = true := rfl
private def d976_l0 : List DesubTree := d982 :: d976_l1
private theorem d976_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1652 A0 0 T 0 d976_l0 = true := checkDesubChildren_cons_of d982_ok d976_l1_ok
private def d976 : DesubTree := BS 0 d976_l0
private theorem d976_ok : checkDesubTree certSigmaS10Tbl lst_1652 A0 d976 = true := checkDesubTree_branchS_of rfl d976_l0_ok
private def t983 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 5 1) (PR 6 1))) (PR 4 0))
private theorem t983_ok : checkShortTree certSigmaS10Tbl st_1652 1 F [] t983 = true := rfl
private theorem st_1652_ok : ∃ st mv, certSigmaS10Tbl.get 1652 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1652) (mv := MF 1 F (LD d976) t983) rfl (checkSigmaMove_freeze_of rfl d976_ok t983_ok)

private def st_1653 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,F,T,F,T] [F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1653 : SState := ⟨st_1653.frags, setBit4 st_1653.lmask 1⟩
private def d984_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])]
private theorem d984_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1653 A0 0 T 6 d984_tl = true := rfl
private def d985 : DesubTree := (DL 0)
private theorem d985_ok : checkDesubTree certSigmaS10Tbl lst_1653 (A0.setS 0 5) d985 = true := rfl
private def d984_l5 : List DesubTree := d985 :: d984_tl
private theorem d984_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1653 A0 0 T 5 d984_l5 = true := checkDesubChildren_cons_of d985_ok d984_tl_ok
private def d986 : DesubTree := (DL 0)
private theorem d986_ok : checkDesubTree certSigmaS10Tbl lst_1653 (A0.setS 0 4) d986 = true := rfl
private def d984_l4 : List DesubTree := d986 :: d984_l5
private theorem d984_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1653 A0 0 T 4 d984_l4 = true := checkDesubChildren_cons_of d986_ok d984_l5_ok
private def d987 : DesubTree := (DL 0)
private theorem d987_ok : checkDesubTree certSigmaS10Tbl lst_1653 (A0.setS 0 3) d987 = true := rfl
private def d984_l3 : List DesubTree := d987 :: d984_l4
private theorem d984_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1653 A0 0 T 3 d984_l3 = true := checkDesubChildren_cons_of d987_ok d984_l4_ok
private def d988 : DesubTree := (DL 0)
private theorem d988_ok : checkDesubTree certSigmaS10Tbl lst_1653 (A0.setS 0 2) d988 = true := rfl
private def d984_l2 : List DesubTree := d988 :: d984_l3
private theorem d984_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1653 A0 0 T 2 d984_l2 = true := checkDesubChildren_cons_of d988_ok d984_l3_ok
private def d989 : DesubTree := (DL 0)
private theorem d989_ok : checkDesubTree certSigmaS10Tbl lst_1653 (A0.setS 0 1) d989 = true := rfl
private def d984_l1 : List DesubTree := d989 :: d984_l2
private theorem d984_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1653 A0 0 T 1 d984_l1 = true := checkDesubChildren_cons_of d989_ok d984_l2_ok
private def d990 : DesubTree := (DL 0)
private theorem d990_ok : checkDesubTree certSigmaS10Tbl lst_1653 (A0.setS 0 0) d990 = true := rfl
private def d984_l0 : List DesubTree := d990 :: d984_l1
private theorem d984_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1653 A0 0 T 0 d984_l0 = true := checkDesubChildren_cons_of d990_ok d984_l1_ok
private def d984 : DesubTree := BS 0 d984_l0
private theorem d984_ok : checkDesubTree certSigmaS10Tbl lst_1653 A0 d984 = true := checkDesubTree_branchS_of rfl d984_l0_ok
private def t991 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (PR 5 1) (PR 6 1)))
private theorem t991_ok : checkShortTree certSigmaS10Tbl st_1653 1 F [] t991 = true := rfl
private theorem st_1653_ok : ∃ st mv, certSigmaS10Tbl.get 1653 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1653) (mv := MF 1 F (LD d984) t991) rfl (checkSigmaMove_freeze_of rfl d984_ok t991_ok)

private def sl25 : List SigmaMove := [
  (MF 1 F (LS (SW 2438 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1))) (PR 5 1)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 1654 sl25 = true := rfl

private def st_1655 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1655 : SState := ⟨st_1655.frags, setBit4 st_1655.lmask 1⟩
private def d992_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]
private theorem d992_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1655 A0 0 T 6 d992_tl = true := rfl
private def d993 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])
private theorem d993_ok : checkDesubTree certSigmaS10Tbl lst_1655 (A0.setS 0 5) d993 = true := rfl
private def d992_l5 : List DesubTree := d993 :: d992_tl
private theorem d992_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1655 A0 0 T 5 d992_l5 = true := checkDesubChildren_cons_of d993_ok d992_tl_ok
private def d994 : DesubTree := (DL 0)
private theorem d994_ok : checkDesubTree certSigmaS10Tbl lst_1655 (A0.setS 0 4) d994 = true := rfl
private def d992_l4 : List DesubTree := d994 :: d992_l5
private theorem d992_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1655 A0 0 T 4 d992_l4 = true := checkDesubChildren_cons_of d994_ok d992_l5_ok
private def d995 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])
private theorem d995_ok : checkDesubTree certSigmaS10Tbl lst_1655 (A0.setS 0 3) d995 = true := rfl
private def d992_l3 : List DesubTree := d995 :: d992_l4
private theorem d992_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1655 A0 0 T 3 d992_l3 = true := checkDesubChildren_cons_of d995_ok d992_l4_ok
private def d996 : DesubTree := (DL 0)
private theorem d996_ok : checkDesubTree certSigmaS10Tbl lst_1655 (A0.setS 0 2) d996 = true := rfl
private def d992_l2 : List DesubTree := d996 :: d992_l3
private theorem d992_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1655 A0 0 T 2 d992_l2 = true := checkDesubChildren_cons_of d996_ok d992_l3_ok
private def d997 : DesubTree := (DL 0)
private theorem d997_ok : checkDesubTree certSigmaS10Tbl lst_1655 (A0.setS 0 1) d997 = true := rfl
private def d992_l1 : List DesubTree := d997 :: d992_l2
private theorem d992_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1655 A0 0 T 1 d992_l1 = true := checkDesubChildren_cons_of d997_ok d992_l2_ok
private def d998 : DesubTree := (DL 0)
private theorem d998_ok : checkDesubTree certSigmaS10Tbl lst_1655 (A0.setS 0 0) d998 = true := rfl
private def d992_l0 : List DesubTree := d998 :: d992_l1
private theorem d992_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1655 A0 0 T 0 d992_l0 = true := checkDesubChildren_cons_of d998_ok d992_l1_ok
private def d992 : DesubTree := BS 0 d992_l0
private theorem d992_ok : checkDesubTree certSigmaS10Tbl lst_1655 A0 d992 = true := checkDesubTree_branchS_of rfl d992_l0_ok
private def t999 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 5)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1))) (PR 5 1))
private theorem t999_ok : checkShortTree certSigmaS10Tbl st_1655 1 F [] t999 = true := rfl
private theorem st_1655_ok : ∃ st mv, certSigmaS10Tbl.get 1655 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1655) (mv := MF 1 F (LD d992) t999) rfl (checkSigmaMove_freeze_of rfl d992_ok t999_ok)

private def st_1656 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,F,T,T] [F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1656 : SState := ⟨st_1656.frags, setBit4 st_1656.lmask 1⟩
private def d1000_tl : List DesubTree := [(DR 0),(DR 0)]
private theorem d1000_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1656 A0 0 F 7 d1000_tl = true := rfl
private def d1001_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d1001_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1656 (A0.setP 0 6) 0 T 4 d1001_tl = true := rfl
private def d1002 : DesubTree := (BP 1 [(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d1002_ok : checkDesubTree certSigmaS10Tbl lst_1656 ((A0.setP 0 6).setS 0 3) d1002 = true := rfl
private def d1001_l3 : List DesubTree := d1002 :: d1001_tl
private theorem d1001_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1656 (A0.setP 0 6) 0 T 3 d1001_l3 = true := checkDesubChildren_cons_of d1002_ok d1001_tl_ok
private def d1003 : DesubTree := (DL 0)
private theorem d1003_ok : checkDesubTree certSigmaS10Tbl lst_1656 ((A0.setP 0 6).setS 0 2) d1003 = true := rfl
private def d1001_l2 : List DesubTree := d1003 :: d1001_l3
private theorem d1001_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1656 (A0.setP 0 6) 0 T 2 d1001_l2 = true := checkDesubChildren_cons_of d1003_ok d1001_l3_ok
private def d1004 : DesubTree := (DL 0)
private theorem d1004_ok : checkDesubTree certSigmaS10Tbl lst_1656 ((A0.setP 0 6).setS 0 1) d1004 = true := rfl
private def d1001_l1 : List DesubTree := d1004 :: d1001_l2
private theorem d1001_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1656 (A0.setP 0 6) 0 T 1 d1001_l1 = true := checkDesubChildren_cons_of d1004_ok d1001_l2_ok
private def d1005 : DesubTree := (DL 0)
private theorem d1005_ok : checkDesubTree certSigmaS10Tbl lst_1656 ((A0.setP 0 6).setS 0 0) d1005 = true := rfl
private def d1001_l0 : List DesubTree := d1005 :: d1001_l1
private theorem d1001_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1656 (A0.setP 0 6) 0 T 0 d1001_l0 = true := checkDesubChildren_cons_of d1005_ok d1001_l1_ok
private def d1001 : DesubTree := BS 0 d1001_l0
private theorem d1001_ok : checkDesubTree certSigmaS10Tbl lst_1656 (A0.setP 0 6) d1001 = true := checkDesubTree_branchS_of rfl d1001_l0_ok
private def d1000_l6 : List DesubTree := d1001 :: d1000_tl
private theorem d1000_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1656 A0 0 F 6 d1000_l6 = true := checkDesubChildren_cons_of d1001_ok d1000_tl_ok
private def d1006 : DesubTree := (DR 0)
private theorem d1006_ok : checkDesubTree certSigmaS10Tbl lst_1656 (A0.setP 0 5) d1006 = true := rfl
private def d1000_l5 : List DesubTree := d1006 :: d1000_l6
private theorem d1000_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1656 A0 0 F 5 d1000_l5 = true := checkDesubChildren_cons_of d1006_ok d1000_l6_ok
private def d1007 : DesubTree := (DR 0)
private theorem d1007_ok : checkDesubTree certSigmaS10Tbl lst_1656 (A0.setP 0 4) d1007 = true := rfl
private def d1000_l4 : List DesubTree := d1007 :: d1000_l5
private theorem d1000_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1656 A0 0 F 4 d1000_l4 = true := checkDesubChildren_cons_of d1007_ok d1000_l5_ok
private def d1008 : DesubTree := (DR 0)
private theorem d1008_ok : checkDesubTree certSigmaS10Tbl lst_1656 (A0.setP 0 3) d1008 = true := rfl
private def d1000_l3 : List DesubTree := d1008 :: d1000_l4
private theorem d1000_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1656 A0 0 F 3 d1000_l3 = true := checkDesubChildren_cons_of d1008_ok d1000_l4_ok
private def d1009 : DesubTree := (DR 0)
private theorem d1009_ok : checkDesubTree certSigmaS10Tbl lst_1656 (A0.setP 0 2) d1009 = true := rfl
private def d1000_l2 : List DesubTree := d1009 :: d1000_l3
private theorem d1000_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1656 A0 0 F 2 d1000_l2 = true := checkDesubChildren_cons_of d1009_ok d1000_l3_ok
private def d1010 : DesubTree := (DR 0)
private theorem d1010_ok : checkDesubTree certSigmaS10Tbl lst_1656 (A0.setP 0 1) d1010 = true := rfl
private def d1000_l1 : List DesubTree := d1010 :: d1000_l2
private theorem d1000_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1656 A0 0 F 1 d1000_l1 = true := checkDesubChildren_cons_of d1010_ok d1000_l2_ok
private def d1011 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])
private theorem d1011_ok : checkDesubTree certSigmaS10Tbl lst_1656 (A0.setP 0 0) d1011 = true := rfl
private def d1000_l0 : List DesubTree := d1011 :: d1000_l1
private theorem d1000_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1656 A0 0 F 0 d1000_l0 = true := checkDesubChildren_cons_of d1011_ok d1000_l1_ok
private def d1000 : DesubTree := BP 0 d1000_l0
private theorem d1000_ok : checkDesubTree certSigmaS10Tbl lst_1656 A0 d1000 = true := checkDesubTree_branchP_of rfl d1000_l0_ok
private def t1012 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (PR 6 1) (PR 4 0)) PF))) (PR 2 2)) (PR 6 1)))
private theorem t1012_ok : checkShortTree certSigmaS10Tbl st_1656 1 F [] t1012 = true := rfl
private theorem st_1656_ok : ∃ st mv, certSigmaS10Tbl.get 1656 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1656) (mv := MF 1 F (LD d1000) t1012) rfl (checkSigmaMove_freeze_of rfl d1000_ok t1012_ok)

private def sl26 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0)])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (PR 6 1))) (PR 4 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 1657 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DL 0)])) (SN none (PR 4 0) (SN (some (DF 4)) (PR 4 0) (PR 6 1))))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 1658 sl27 = true := rfl

private def st_1659 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def t1013 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1))) (PR 4 0))
private theorem t1013_ok : checkShortTree certSigmaS10Tbl st_1659 1 F [] t1013 = true := rfl
private theorem st_1659_ok : ∃ st mv, certSigmaS10Tbl.get 1659 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1659) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t1013) rfl (checkSigmaMove_freeze_of rfl rfl t1013_ok)

private def st_1660 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T] [F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def t1014 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PR 6 1) (PR 4 0)) PF))) (PR 2 2)) (PR 6 1)))
private theorem t1014_ok : checkShortTree certSigmaS10Tbl st_1660 1 F [] t1014 = true := rfl
private theorem st_1660_ok : ∃ st mv, certSigmaS10Tbl.get 1660 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1660) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])) t1014) rfl (checkSigmaMove_freeze_of rfl rfl t1014_ok)

private def st_1661 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def t1015 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 5 1) (SN (some (HS (SW 2440 0 2 0 0 [0,2,1,3,4,5,6,7]))) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF))) (PR 2 2)) (PR 4 0)))
private theorem t1015_ok : checkShortTree certSigmaS10Tbl st_1661 1 F [] t1015 = true := rfl
private theorem st_1661_ok : ∃ st mv, certSigmaS10Tbl.get 1661 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1661) (mv := MF 1 F (LS (SW 2439 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t1015) rfl (checkSigmaMove_freeze_of rfl rfl t1015_ok)

private def sl28 : List SigmaMove := [
  (MF 0 T (LS (SW 2441 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 1662 sl28 = true := rfl

theorem sigmaS10P17_ok :
    ∀ i, 1549 ≤ i → i < 1663 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1609
  · 
    by_cases h1 : i < 1581
    · 
      by_cases h2 : i < 1566
      · 
        by_cases h3 : i < 1556
        · 
          by_cases h4 : i < 1552
          · 
            by_cases h5 : i < 1550
            · exact (by omega : 1549 = i) ▸ st_1549_ok
            · 
              by_cases h6 : i < 1551
              · exact (by omega : 1550 = i) ▸ st_1550_ok
              · exact (by omega : 1551 = i) ▸ st_1551_ok
          · 
            by_cases h7 : i < 1554
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1554; omega)
            · 
              by_cases h8 : i < 1555
              · exact (by omega : 1554 = i) ▸ st_1554_ok
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1556; omega)
        · 
          by_cases h9 : i < 1560
          · 
            by_cases h10 : i < 1557
            · exact (by omega : 1556 = i) ▸ st_1556_ok
            · 
              by_cases h11 : i < 1559
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1559; omega)
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1560; omega)
          · 
            by_cases h12 : i < 1562
            · 
              by_cases h13 : i < 1561
              · exact (by omega : 1560 = i) ▸ st_1560_ok
              · exact (by omega : 1561 = i) ▸ st_1561_ok
            · 
              by_cases h14 : i < 1563
              · exact (by omega : 1562 = i) ▸ st_1562_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1566; omega)
      · 
        by_cases h15 : i < 1572
        · 
          by_cases h16 : i < 1569
          · 
            by_cases h17 : i < 1567
            · exact (by omega : 1566 = i) ▸ st_1566_ok
            · 
              by_cases h18 : i < 1568
              · exact (by omega : 1567 = i) ▸ st_1567_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1569; omega)
          · 
            by_cases h19 : i < 1570
            · exact (by omega : 1569 = i) ▸ st_1569_ok
            · 
              by_cases h20 : i < 1571
              · exact (by omega : 1570 = i) ▸ st_1570_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1572; omega)
        · 
          by_cases h21 : i < 1576
          · 
            by_cases h22 : i < 1573
            · exact (by omega : 1572 = i) ▸ st_1572_ok
            · 
              by_cases h23 : i < 1574
              · exact (by omega : 1573 = i) ▸ st_1573_ok
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1576; omega)
          · 
            by_cases h24 : i < 1578
            · 
              by_cases h25 : i < 1577
              · exact (by omega : 1576 = i) ▸ st_1576_ok
              · exact (by omega : 1577 = i) ▸ st_1577_ok
            · 
              by_cases h26 : i < 1579
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1579; omega)
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1581; omega)
    · 
      by_cases h27 : i < 1596
      · 
        by_cases h28 : i < 1588
        · 
          by_cases h29 : i < 1584
          · 
            by_cases h30 : i < 1582
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1582; omega)
            · 
              by_cases h31 : i < 1583
              · exact (by omega : 1582 = i) ▸ st_1582_ok
              · exact (by omega : 1583 = i) ▸ st_1583_ok
          · 
            by_cases h32 : i < 1586
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1586; omega)
            · 
              by_cases h33 : i < 1587
              · exact (by omega : 1586 = i) ▸ st_1586_ok
              · exact (by omega : 1587 = i) ▸ st_1587_ok
        · 
          by_cases h34 : i < 1592
          · 
            by_cases h35 : i < 1590
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1590; omega)
            · 
              by_cases h36 : i < 1591
              · exact (by omega : 1590 = i) ▸ st_1590_ok
              · exact (by omega : 1591 = i) ▸ st_1591_ok
          · 
            by_cases h37 : i < 1594
            · 
              by_cases h38 : i < 1593
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1593; omega)
              · exact (by omega : 1593 = i) ▸ st_1593_ok
            · 
              by_cases h39 : i < 1595
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1595; omega)
              · exact (by omega : 1595 = i) ▸ st_1595_ok
      · 
        by_cases h40 : i < 1602
        · 
          by_cases h41 : i < 1599
          · 
            by_cases h42 : i < 1597
            · exact (by omega : 1596 = i) ▸ st_1596_ok
            · 
              by_cases h43 : i < 1598
              · exact (by omega : 1597 = i) ▸ st_1597_ok
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1599; omega)
          · 
            by_cases h44 : i < 1600
            · exact (by omega : 1599 = i) ▸ st_1599_ok
            · 
              by_cases h45 : i < 1601
              · exact (by omega : 1600 = i) ▸ st_1600_ok
              · exact (by omega : 1601 = i) ▸ st_1601_ok
        · 
          by_cases h46 : i < 1605
          · 
            by_cases h47 : i < 1603
            · exact (by omega : 1602 = i) ▸ st_1602_ok
            · 
              by_cases h48 : i < 1604
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1604; omega)
              · exact (by omega : 1604 = i) ▸ st_1604_ok
          · 
            by_cases h49 : i < 1607
            · 
              by_cases h50 : i < 1606
              · exact (by omega : 1605 = i) ▸ st_1605_ok
              · exact (by omega : 1606 = i) ▸ st_1606_ok
            · 
              by_cases h51 : i < 1608
              · exact (by omega : 1607 = i) ▸ st_1607_ok
              · exact (by omega : 1608 = i) ▸ st_1608_ok
  · 
    by_cases h52 : i < 1635
    · 
      by_cases h53 : i < 1622
      · 
        by_cases h54 : i < 1615
        · 
          by_cases h55 : i < 1612
          · 
            by_cases h56 : i < 1610
            · exact (by omega : 1609 = i) ▸ st_1609_ok
            · 
              by_cases h57 : i < 1611
              · exact (by omega : 1610 = i) ▸ st_1610_ok
              · exact (by omega : 1611 = i) ▸ st_1611_ok
          · 
            by_cases h58 : i < 1613
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1613; omega)
            · 
              by_cases h59 : i < 1614
              · exact (by omega : 1613 = i) ▸ st_1613_ok
              · exact (by omega : 1614 = i) ▸ st_1614_ok
        · 
          by_cases h60 : i < 1618
          · 
            by_cases h61 : i < 1616
            · exact (by omega : 1615 = i) ▸ st_1615_ok
            · 
              by_cases h62 : i < 1617
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1617; omega)
              · exact (by omega : 1617 = i) ▸ st_1617_ok
          · 
            by_cases h63 : i < 1620
            · 
              by_cases h64 : i < 1619
              · exact (by omega : 1618 = i) ▸ st_1618_ok
              · exact (by omega : 1619 = i) ▸ st_1619_ok
            · 
              by_cases h65 : i < 1621
              · exact (by omega : 1620 = i) ▸ st_1620_ok
              · exact (by omega : 1621 = i) ▸ st_1621_ok
      · 
        by_cases h66 : i < 1628
        · 
          by_cases h67 : i < 1625
          · 
            by_cases h68 : i < 1623
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1623; omega)
            · 
              by_cases h69 : i < 1624
              · exact (by omega : 1623 = i) ▸ st_1623_ok
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1625; omega)
          · 
            by_cases h70 : i < 1626
            · exact (by omega : 1625 = i) ▸ st_1625_ok
            · 
              by_cases h71 : i < 1627
              · exact (by omega : 1626 = i) ▸ st_1626_ok
              · exact (by omega : 1627 = i) ▸ st_1627_ok
        · 
          by_cases h72 : i < 1631
          · 
            by_cases h73 : i < 1629
            · exact (by omega : 1628 = i) ▸ st_1628_ok
            · 
              by_cases h74 : i < 1630
              · exact (by omega : 1629 = i) ▸ st_1629_ok
              · exact (by omega : 1630 = i) ▸ st_1630_ok
          · 
            by_cases h75 : i < 1633
            · 
              by_cases h76 : i < 1632
              · exact (by omega : 1631 = i) ▸ st_1631_ok
              · exact (by omega : 1632 = i) ▸ st_1632_ok
            · 
              by_cases h77 : i < 1634
              · exact (by omega : 1633 = i) ▸ st_1633_ok
              · exact (by omega : 1634 = i) ▸ st_1634_ok
    · 
      by_cases h78 : i < 1649
      · 
        by_cases h79 : i < 1641
        · 
          by_cases h80 : i < 1638
          · 
            by_cases h81 : i < 1636
            · exact (by omega : 1635 = i) ▸ st_1635_ok
            · 
              by_cases h82 : i < 1637
              · exact (by omega : 1636 = i) ▸ st_1636_ok
              · exact (by omega : 1637 = i) ▸ st_1637_ok
          · 
            by_cases h83 : i < 1639
            · exact (by omega : 1638 = i) ▸ st_1638_ok
            · 
              by_cases h84 : i < 1640
              · exact (by omega : 1639 = i) ▸ st_1639_ok
              · exact (by omega : 1640 = i) ▸ st_1640_ok
        · 
          by_cases h85 : i < 1645
          · 
            by_cases h86 : i < 1642
            · exact (by omega : 1641 = i) ▸ st_1641_ok
            · 
              by_cases h87 : i < 1644
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1644; omega)
              · exact (by omega : 1644 = i) ▸ st_1644_ok
          · 
            by_cases h88 : i < 1647
            · 
              by_cases h89 : i < 1646
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1646; omega)
              · exact (by omega : 1646 = i) ▸ st_1646_ok
            · 
              by_cases h90 : i < 1648
              · exact (by omega : 1647 = i) ▸ st_1647_ok
              · exact (by omega : 1648 = i) ▸ st_1648_ok
      · 
        by_cases h91 : i < 1656
        · 
          by_cases h92 : i < 1653
          · 
            by_cases h93 : i < 1650
            · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1650; omega)
            · 
              by_cases h94 : i < 1652
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1652; omega)
              · exact (by omega : 1652 = i) ▸ st_1652_ok
          · 
            by_cases h95 : i < 1654
            · exact (by omega : 1653 = i) ▸ st_1653_ok
            · 
              by_cases h96 : i < 1655
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1655; omega)
              · exact (by omega : 1655 = i) ▸ st_1655_ok
        · 
          by_cases h97 : i < 1659
          · 
            by_cases h98 : i < 1657
            · exact (by omega : 1656 = i) ▸ st_1656_ok
            · 
              by_cases h99 : i < 1658
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1658; omega)
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1659; omega)
          · 
            by_cases h100 : i < 1661
            · 
              by_cases h101 : i < 1660
              · exact (by omega : 1659 = i) ▸ st_1659_ok
              · exact (by omega : 1660 = i) ▸ st_1660_ok
            · 
              by_cases h102 : i < 1662
              · exact (by omega : 1661 = i) ▸ st_1661_ok
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1663; omega)

end SigmaS10P17

end XYXAvoid
