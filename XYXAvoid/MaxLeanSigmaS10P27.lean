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
# Pure-Kernel `W_sigma` Verification Part 27 for `S10` (states 2488..2526)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P27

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

private def st_2488 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t0 : ShortTree := (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3047 0 0 0 0 [0,4,1,3,2])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_2488 1 T [] t0 = true := rfl
private theorem st_2488_ok : ∃ st mv, certSigmaS10Tbl.get 2488 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2488) (mv := MF 1 T (LS (SW 3046 1 0 0 0 [4,5,7,6,0,3,1,2])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2489 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t1 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HS (SW 3047 0 0 0 0 [4,0,3,1,2]))) (PL 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_2489 1 T [] t1 = true := rfl
private theorem st_2489_ok : ∃ st mv, certSigmaS10Tbl.get 2489 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2489) (mv := MF 1 T (LS (SW 3048 1 0 0 0 [4,5,7,6,0,3,1,2])) t1) rfl (checkSigmaMove_freeze_of rfl rfl t1_ok)

private def st_2490 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t3 : ShortTree := (PL 7 0)
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [F] t3 = true := rfl
private def h5 : HereWit := (DF 7)
private theorem h5_ok : checkHereWit certSigmaS10Tbl st_2490 2 [T] h5 = true := rfl
private def t6 : ShortTree := (PL 7 0)
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [T,F] t6 = true := rfl
private def h8 : HereWit := (DF 6)
private theorem h8_ok : checkHereWit certSigmaS10Tbl st_2490 2 [T,T] h8 = true := rfl
private def h10 : HereWit := (DF 6)
private theorem h10_ok : checkHereWit certSigmaS10Tbl st_2490 2 [T,T,F] h10 = true := rfl
private def h12 : HereWit := (DF 3)
private theorem h12_ok : checkHereWit certSigmaS10Tbl st_2490 2 [T,T,F,F] h12 = true := rfl
private def t13 : ShortTree := PF
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [T,T,F,F,F] t13 = true := rfl
private def t14 : ShortTree := (SN (some (HS (SW 3050 1 0 0 0 [7,4,6,5,0,2,3,1]))) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 6)))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF)) PF) PF))
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [T,T,F,F,T] t14 = true := rfl
private def t11 : ShortTree := SN (some h12) t13 t14
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [T,T,F,F] t11 = true := checkShortTree_node_of h12_ok t13_ok t14_ok
private def t15 : ShortTree := PF
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [T,T,F,T] t15 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t15
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [T,T,F] t9 = true := checkShortTree_node_of h10_ok t11_ok t15_ok
private def t16 : ShortTree := PF
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [T,T,T] t16 = true := rfl
private def t7 : ShortTree := SN (some h8) t9 t16
private theorem t7_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [T,T] t7 = true := checkShortTree_node_of h8_ok t9_ok t16_ok
private def t4 : ShortTree := SN (some h5) t6 t7
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [T] t4 = true := checkShortTree_node_of h5_ok t6_ok t7_ok
private def t2 : ShortTree := SN none t3 t4
private theorem t2_ok : checkShortTree certSigmaS10Tbl st_2490 2 T [] t2 = true := checkShortTree_node_of rfl t3_ok t4_ok
private theorem st_2490_ok : ∃ st mv, certSigmaS10Tbl.get 2490 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2490) (mv := MF 2 T (LS (SW 3049 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t2) rfl (checkSigmaMove_freeze_of rfl rfl t2_ok)

private def sl0 : List SigmaMove := [
  (MF 1 T (LS (SW 3051 1 0 0 0 [4,5,7,6,0,1,3,2])) (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 7))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2491 sl0 = true := rfl

private def st_2492 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t17 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (HS (SW 3053 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PL 7 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (HS (SW 3054 1 0 0 0 [7,4,6,5,0,2,3,1])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_2492 2 T [] t17 = true := rfl
private theorem st_2492_ok : ∃ st mv, certSigmaS10Tbl.get 2492 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2492) (mv := MF 2 T (LS (SW 3052 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t17) rfl (checkSigmaMove_freeze_of rfl rfl t17_ok)

private def st_2493 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t18 : ShortTree := (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3056 0 0 0 0 [0,4,1,2,3])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_2493 1 T [] t18 = true := rfl
private theorem st_2493_ok : ∃ st mv, certSigmaS10Tbl.get 2493 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2493) (mv := MF 1 T (LS (SW 3055 1 0 0 0 [4,5,7,6,0,1,3,2])) t18) rfl (checkSigmaMove_freeze_of rfl rfl t18_ok)

private def st_2494 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t19 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (HS (SW 3056 0 0 0 0 [4,0,1,3,2]))) (PL 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_2494 1 T [] t19 = true := rfl
private theorem st_2494_ok : ∃ st mv, certSigmaS10Tbl.get 2494 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2494) (mv := MF 1 T (LS (SW 3057 1 0 0 0 [4,5,7,6,0,1,3,2])) t19) rfl (checkSigmaMove_freeze_of rfl rfl t19_ok)

private def st_2495 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t20 : ShortTree := (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (HS (SW 3059 0 0 0 0 [0,1,4,2,3]))) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 7))) PF) PF)) PF) PF))) PF) PF)))
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_2495 1 T [] t20 = true := rfl
private theorem st_2495_ok : ∃ st mv, certSigmaS10Tbl.get 2495 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2495) (mv := MF 1 T (LS (SW 3058 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t20) rfl (checkSigmaMove_freeze_of rfl rfl t20_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LS (SW 3060 0 0 0 0 [0,1,2,3,4])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 3))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2496 sl1 = true := rfl

private def st_2497 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,3,2] [[F],[T]] [T] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[T],[F]] [F] []),(SF [3,2,3] [[T],[F]] [F] [])] 7)
private def h23 : HereWit := (HS (SW 3717 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h23_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F] h23 = true := rfl
private def h25 : HereWit := (DF 2)
private theorem h25_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F] h25 = true := rfl
private def t26 : ShortTree := PF
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F] t26 = true := rfl
private def h28 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7)]))
private theorem h28_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F] h28 = true := rfl
private def h30 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7)]))
private theorem h30_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F,F] h30 = true := rfl
private def h32 : HereWit := (DF 2)
private theorem h32_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,F,F] h32 = true := rfl
private def t33 : ShortTree := PF
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,F,F] t33 = true := rfl
private def h35 : HereWit := (DF 2)
private theorem h35_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,F,F] h35 = true := rfl
private def t36 : ShortTree := PF
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,F,F] t36 = true := rfl
private def h38 : HereWit := (HD (BP 0 [(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h38_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F,T,F,F] h38 = true := rfl
private def h40 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h40_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,T,F,F,T,F,F] h40 = true := rfl
private def h42 : HereWit := (DF 2)
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,T,F,F,T,F,F] h42 = true := rfl
private def t43 : ShortTree := PF
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,T,F,F,T,F,F] t43 = true := rfl
private def h45 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h45_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,T,F,F,T,F,F] h45 = true := rfl
private def t46 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) PF)
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,T,F,F,T,F,F] t46 = true := rfl
private def t47 : ShortTree := (SN (some (HD (BP 0 [(DR 7),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))) (SL (DF 2)) PF)
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,T,F,F,T,F,F] t47 = true := rfl
private def t44 : ShortTree := SN (some h45) t46 t47
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,T,F,F,T,F,F] t44 = true := checkShortTree_node_of h45_ok t46_ok t47_ok
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,T,F,F,T,F,F] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def t48 : ShortTree := PF
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,T,F,F,T,F,F] t48 = true := rfl
private def t39 : ShortTree := SN (some h40) t41 t48
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F,T,F,F] t39 = true := checkShortTree_node_of h40_ok t41_ok t48_ok
private def t49 : ShortTree := PF
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F,T,F,F] t49 = true := rfl
private def t37 : ShortTree := SN (some h38) t39 t49
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,F,F] t37 = true := checkShortTree_node_of h38_ok t39_ok t49_ok
private def t34 : ShortTree := SN (some h35) t36 t37
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,F,F] t34 = true := checkShortTree_node_of h35_ok t36_ok t37_ok
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F,F] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t50 : ShortTree := PF
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F,F] t50 = true := rfl
private def t29 : ShortTree := SN (some h30) t31 t50
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F] t29 = true := checkShortTree_node_of h30_ok t31_ok t50_ok
private def h52 : HereWit := (HD (BP 0 [(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(BS 1 [(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F] h52 = true := rfl
private def h54 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h54_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,T,F,F] h54 = true := rfl
private def h56 : HereWit := (DF 2)
private theorem h56_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,T,F,F] h56 = true := rfl
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,T,F,F] t57 = true := rfl
private def h59 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h59_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,T,F,F] h59 = true := rfl
private def h61 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h61_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F,F,T,T,F,F] h61 = true := rfl
private def h63 : HereWit := (DF 2)
private theorem h63_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,F,F,T,T,F,F] h63 = true := rfl
private def t64 : ShortTree := PF
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,F,F,T,T,F,F] t64 = true := rfl
private def h66 : HereWit := (DF 2)
private theorem h66_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,F,F,T,T,F,F] h66 = true := rfl
private def t67 : ShortTree := PF
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,F,F,T,T,F,F] t67 = true := rfl
private def h69 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h69_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F,T,F,F,T,T,F,F] h69 = true := rfl
private def t70 : ShortTree := (SL (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)])))
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F,T,F,F,T,T,F,F] t70 = true := rfl
private def t71 : ShortTree := PF
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F,T,F,F,T,T,F,F] t71 = true := rfl
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,F,F,T,T,F,F] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t65 : ShortTree := SN (some h66) t67 t68
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,F,F,T,T,F,F] t65 = true := checkShortTree_node_of h66_ok t67_ok t68_ok
private def t62 : ShortTree := SN (some h63) t64 t65
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F,F,T,T,F,F] t62 = true := checkShortTree_node_of h63_ok t64_ok t65_ok
private def t72 : ShortTree := PF
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F,F,T,T,F,F] t72 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t72
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,T,F,F] t60 = true := checkShortTree_node_of h61_ok t62_ok t72_ok
private def h74 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h74_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F,T,T,F,F] h74 = true := rfl
private def h76 : HereWit := (DF 2)
private theorem h76_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,T,F,F,T,T,F,F] h76 = true := rfl
private def t77 : ShortTree := PF
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,T,F,F,T,T,F,F] t77 = true := rfl
private def h79 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h79_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,T,T,F,F,T,T,F,F] h79 = true := rfl
private def t80 : ShortTree := (SN (some (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) PF)
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,T,T,F,F,T,T,F,F] t80 = true := rfl
private def t81 : ShortTree := PF
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,T,T,F,F,T,T,F,F] t81 = true := rfl
private def t78 : ShortTree := SN (some h79) t80 t81
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,T,F,F,T,T,F,F] t78 = true := checkShortTree_node_of h79_ok t80_ok t81_ok
private def t75 : ShortTree := SN (some h76) t77 t78
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F,T,T,F,F] t75 = true := checkShortTree_node_of h76_ok t77_ok t78_ok
private def t82 : ShortTree := PF
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F,T,T,F,F] t82 = true := rfl
private def t73 : ShortTree := SN (some h74) t75 t82
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,T,F,F] t73 = true := checkShortTree_node_of h74_ok t75_ok t82_ok
private def t58 : ShortTree := SN (some h59) t60 t73
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,T,F,F] t58 = true := checkShortTree_node_of h59_ok t60_ok t73_ok
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,T,F,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def h84 : HereWit := (HD (BP 0 [(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h84_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,T,T,F,F] h84 = true := rfl
private def h86 : HereWit := (HD (BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F,T,T,F,F] h86 = true := rfl
private def h88 : HereWit := (DF 2)
private theorem h88_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,F,T,T,F,F] h88 = true := rfl
private def t89 : ShortTree := PF
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,F,T,T,F,F] t89 = true := rfl
private def h91 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7)]))
private theorem h91_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,F,T,T,F,F] h91 = true := rfl
private def t92 : ShortTree := (SN (some (HD (BP 0 [(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7)]))) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,F,T,T,F,F] t92 = true := rfl
private def h94 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]))
private theorem h94_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F,T,F,T,T,F,F] h94 = true := rfl
private def t95 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]))))
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F,T,F,T,T,F,F] t95 = true := rfl
private def t96 : ShortTree := PF
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F,T,F,T,T,F,F] t96 = true := rfl
private def t93 : ShortTree := SN (some h94) t95 t96
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,F,T,T,F,F] t93 = true := checkShortTree_node_of h94_ok t95_ok t96_ok
private def t90 : ShortTree := SN (some h91) t92 t93
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,F,T,T,F,F] t90 = true := checkShortTree_node_of h91_ok t92_ok t93_ok
private def t87 : ShortTree := SN (some h88) t89 t90
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F,T,T,F,F] t87 = true := checkShortTree_node_of h88_ok t89_ok t90_ok
private def t97 : ShortTree := PF
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F,T,T,F,F] t97 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t97
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,T,T,F,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t97_ok
private def t98 : ShortTree := PF
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,T,T,F,F] t98 = true := rfl
private def t83 : ShortTree := SN (some h84) t85 t98
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,T,F,F] t83 = true := checkShortTree_node_of h84_ok t85_ok t98_ok
private def t53 : ShortTree := SN (some h54) t55 t83
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F] t53 = true := checkShortTree_node_of h54_ok t55_ok t83_ok
private def t99 : ShortTree := PF
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F] t99 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t99
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F] t51 = true := checkShortTree_node_of h52_ok t53_ok t99_ok
private def t27 : ShortTree := SN (some h28) t29 t51
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F] t27 = true := checkShortTree_node_of h28_ok t29_ok t51_ok
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def h101 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h101_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F] h101 = true := rfl
private def h103 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F] h103 = true := rfl
private def h105 : HereWit := (DF 2)
private theorem h105_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,F] h105 = true := rfl
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,F] t106 = true := rfl
private def h108 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h108_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,F] h108 = true := rfl
private def h110 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h110_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F,F,T,F] h110 = true := rfl
private def h112 : HereWit := (DF 2)
private theorem h112_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,F,F,T,F] h112 = true := rfl
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,F,F,T,F] t113 = true := rfl
private def h115 : HereWit := (DF 2)
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,F,F,T,F] h115 = true := rfl
private def t116 : ShortTree := PF
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,F,F,T,F] t116 = true := rfl
private def h118 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h118_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F,T,F,F,T,F] h118 = true := rfl
private def h120 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h120_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,T,F,F,T,F,F,T,F] h120 = true := rfl
private def t121 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))))
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,T,F,F,T,F,F,T,F] t121 = true := rfl
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,T,F,F,T,F,F,T,F] t122 = true := rfl
private def t119 : ShortTree := SN (some h120) t121 t122
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F,T,F,F,T,F] t119 = true := checkShortTree_node_of h120_ok t121_ok t122_ok
private def t123 : ShortTree := PF
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F,T,F,F,T,F] t123 = true := rfl
private def t117 : ShortTree := SN (some h118) t119 t123
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,F,F,T,F] t117 = true := checkShortTree_node_of h118_ok t119_ok t123_ok
private def t114 : ShortTree := SN (some h115) t116 t117
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,F,F,T,F] t114 = true := checkShortTree_node_of h115_ok t116_ok t117_ok
private def t111 : ShortTree := SN (some h112) t113 t114
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F,F,T,F] t111 = true := checkShortTree_node_of h112_ok t113_ok t114_ok
private def t124 : ShortTree := PF
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F,F,T,F] t124 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t124
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,F] t109 = true := checkShortTree_node_of h110_ok t111_ok t124_ok
private def h126 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h126_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F,T,F] h126 = true := rfl
private def h128 : HereWit := (DF 2)
private theorem h128_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,T,F,F,T,F] h128 = true := rfl
private def t129 : ShortTree := (PR 2 2)
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,T,F,F,T,F] t129 = true := rfl
private def h131 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,T,T,F,F,T,F] h131 = true := rfl
private def h133 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h133_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F,T,T,F,F,T,F] h133 = true := rfl
private def h135 : HereWit := (DF 2)
private theorem h135_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,F,T,T,F,F,T,F] h135 = true := rfl
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,F,T,T,F,F,T,F] t136 = true := rfl
private def h138 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h138_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,F,T,T,F,F,T,F] h138 = true := rfl
private def t139 : ShortTree := (SL (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)])))
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,F,T,T,F,F,T,F] t139 = true := rfl
private def t140 : ShortTree := PF
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,F,T,T,F,F,T,F] t140 = true := rfl
private def t137 : ShortTree := SN (some h138) t139 t140
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,F,T,T,F,F,T,F] t137 = true := checkShortTree_node_of h138_ok t139_ok t140_ok
private def t134 : ShortTree := SN (some h135) t136 t137
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F,T,T,F,F,T,F] t134 = true := checkShortTree_node_of h135_ok t136_ok t137_ok
private def t141 : ShortTree := PF
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F,T,T,F,F,T,F] t141 = true := rfl
private def t132 : ShortTree := SN (some h133) t134 t141
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,T,T,F,F,T,F] t132 = true := checkShortTree_node_of h133_ok t134_ok t141_ok
private def t142 : ShortTree := PF
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,T,T,F,F,T,F] t142 = true := rfl
private def t130 : ShortTree := SN (some h131) t132 t142
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,T,F,F,T,F] t130 = true := checkShortTree_node_of h131_ok t132_ok t142_ok
private def t127 : ShortTree := SN (some h128) t129 t130
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F,T,F] t127 = true := checkShortTree_node_of h128_ok t129_ok t130_ok
private def t143 : ShortTree := PF
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F,T,F] t143 = true := rfl
private def t125 : ShortTree := SN (some h126) t127 t143
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,F] t125 = true := checkShortTree_node_of h126_ok t127_ok t143_ok
private def t107 : ShortTree := SN (some h108) t109 t125
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,F] t107 = true := checkShortTree_node_of h108_ok t109_ok t125_ok
private def t104 : ShortTree := SN (some h105) t106 t107
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F] t104 = true := checkShortTree_node_of h105_ok t106_ok t107_ok
private def t144 : ShortTree := PF
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F] t144 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t144
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F] t102 = true := checkShortTree_node_of h103_ok t104_ok t144_ok
private def t145 : ShortTree := (PR 2 2)
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F] t145 = true := rfl
private def t100 : ShortTree := SN (some h101) t102 t145
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F] t100 = true := checkShortTree_node_of h101_ok t102_ok t145_ok
private def t22 : ShortTree := SN (some h23) t24 t100
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F] t22 = true := checkShortTree_node_of h23_ok t24_ok t100_ok
private def h147 : HereWit := (HS (SW 3661 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T] h147 = true := rfl
private def h149 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h149_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T] h149 = true := rfl
private def h151 : HereWit := (DF 2)
private theorem h151_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T] h151 = true := rfl
private def t152 : ShortTree := PF
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T] t152 = true := rfl
private def h154 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h154_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T] h154 = true := rfl
private def h156 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F,F,T] h156 = true := rfl
private def h158 : HereWit := (DF 2)
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,F,F,T] h158 = true := rfl
private def t159 : ShortTree := PF
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,F,F,T] t159 = true := rfl
private def h161 : HereWit := (DF 2)
private theorem h161_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,F,F,T] h161 = true := rfl
private def t162 : ShortTree := PF
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,F,F,T] t162 = true := rfl
private def h164 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h164_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F,T,F,F,T] h164 = true := rfl
private def t165 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HS (SW 3062 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))))) PF)
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F,T,F,F,T] t165 = true := rfl
private def t166 : ShortTree := PF
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F,T,F,F,T] t166 = true := rfl
private def t163 : ShortTree := SN (some h164) t165 t166
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,F,F,T] t163 = true := checkShortTree_node_of h164_ok t165_ok t166_ok
private def t160 : ShortTree := SN (some h161) t162 t163
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,F,F,T] t160 = true := checkShortTree_node_of h161_ok t162_ok t163_ok
private def t157 : ShortTree := SN (some h158) t159 t160
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F,F,T] t157 = true := checkShortTree_node_of h158_ok t159_ok t160_ok
private def t167 : ShortTree := PF
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F,F,T] t167 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t167
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T] t155 = true := checkShortTree_node_of h156_ok t157_ok t167_ok
private def h169 : HereWit := (HS (SW 3063 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h169_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F,T] h169 = true := rfl
private def h171 : HereWit := (DF 2)
private theorem h171_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,T,F,F,T] h171 = true := rfl
private def t172 : ShortTree := (PR 2 2)
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,T,F,F,T] t172 = true := rfl
private def h174 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h174_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,T,T,F,F,T] h174 = true := rfl
private def h176 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h176_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F,T,T,F,F,T] h176 = true := rfl
private def h178 : HereWit := (DF 2)
private theorem h178_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,F,T,T,F,F,T] h178 = true := rfl
private def t179 : ShortTree := PF
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,F,T,T,F,F,T] t179 = true := rfl
private def h181 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h181_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,F,T,T,F,F,T] h181 = true := rfl
private def t182 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) PF)
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,F,T,T,F,F,T] t182 = true := rfl
private def t183 : ShortTree := (SN (some (HS (SW 3064 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))) (SL (DF 2)) PF)
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,F,T,T,F,F,T] t183 = true := rfl
private def t180 : ShortTree := SN (some h181) t182 t183
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,F,T,T,F,F,T] t180 = true := checkShortTree_node_of h181_ok t182_ok t183_ok
private def t177 : ShortTree := SN (some h178) t179 t180
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F,T,T,F,F,T] t177 = true := checkShortTree_node_of h178_ok t179_ok t180_ok
private def t184 : ShortTree := PF
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F,T,T,F,F,T] t184 = true := rfl
private def t175 : ShortTree := SN (some h176) t177 t184
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,T,T,F,F,T] t175 = true := checkShortTree_node_of h176_ok t177_ok t184_ok
private def t185 : ShortTree := PF
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,T,T,F,F,T] t185 = true := rfl
private def t173 : ShortTree := SN (some h174) t175 t185
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,T,F,F,T] t173 = true := checkShortTree_node_of h174_ok t175_ok t185_ok
private def t170 : ShortTree := SN (some h171) t172 t173
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F,T] t170 = true := checkShortTree_node_of h171_ok t172_ok t173_ok
private def t186 : ShortTree := PF
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F,T] t186 = true := rfl
private def t168 : ShortTree := SN (some h169) t170 t186
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T] t168 = true := checkShortTree_node_of h169_ok t170_ok t186_ok
private def t153 : ShortTree := SN (some h154) t155 t168
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T] t153 = true := checkShortTree_node_of h154_ok t155_ok t168_ok
private def t150 : ShortTree := SN (some h151) t152 t153
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T] t150 = true := checkShortTree_node_of h151_ok t152_ok t153_ok
private def h188 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h188_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,T] h188 = true := rfl
private def h190 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h190_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F,T] h190 = true := rfl
private def h192 : HereWit := (DF 2)
private theorem h192_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,F,T] h192 = true := rfl
private def t193 : ShortTree := PF
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,F,T] t193 = true := rfl
private def h195 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h195_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,F,T] h195 = true := rfl
private def h197 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h197_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F,F,T,F,T] h197 = true := rfl
private def h199 : HereWit := (DF 2)
private theorem h199_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,F,T,F,F,T,F,T] h199 = true := rfl
private def t200 : ShortTree := PF
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,F,T,F,F,T,F,T] t200 = true := rfl
private def h202 : HereWit := (DF 2)
private theorem h202_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,F,T,F,F,T,F,T] h202 = true := rfl
private def t203 : ShortTree := PF
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,F,F,T,F,T] t203 = true := rfl
private def h205 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h205_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F,T,F,F,T,F,T] h205 = true := rfl
private def t206 : ShortTree := (SN (some (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) PF)
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F,T,F,F,T,F,T] t206 = true := rfl
private def t207 : ShortTree := PF
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F,T,F,F,T,F,T] t207 = true := rfl
private def t204 : ShortTree := SN (some h205) t206 t207
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,F,F,T,F,T] t204 = true := checkShortTree_node_of h205_ok t206_ok t207_ok
private def t201 : ShortTree := SN (some h202) t203 t204
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,F,F,T,F,T] t201 = true := checkShortTree_node_of h202_ok t203_ok t204_ok
private def t198 : ShortTree := SN (some h199) t200 t201
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F,F,T,F,T] t198 = true := checkShortTree_node_of h199_ok t200_ok t201_ok
private def t208 : ShortTree := PF
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F,F,T,F,T] t208 = true := rfl
private def t196 : ShortTree := SN (some h197) t198 t208
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,F,T,F,T] t196 = true := checkShortTree_node_of h197_ok t198_ok t208_ok
private def h210 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h210_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,T,F,F,T,F,T] h210 = true := rfl
private def h212 : HereWit := (DF 2)
private theorem h212_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,T,F,F,T,F,T] h212 = true := rfl
private def t213 : ShortTree := PF
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,T,F,F,T,F,T] t213 = true := rfl
private def h215 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h215_ok : checkHereWit certSigmaS10Tbl st_2497 3 [T,F,T,T,F,F,T,F,T] h215 = true := rfl
private def h217 : HereWit := (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_2497 3 [F,T,F,T,T,F,F,T,F,T] h217 = true := rfl
private def t218 : ShortTree := (SN (some (DF 2)) PF (SL (HD (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))))
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F,T,T,F,F,T,F,T] t218 = true := rfl
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F,T,T,F,F,T,F,T] t219 = true := rfl
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,T,T,F,F,T,F,T] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t220 : ShortTree := PF
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,T,T,F,F,T,F,T] t220 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t220
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,T,F,F,T,F,T] t214 = true := checkShortTree_node_of h215_ok t216_ok t220_ok
private def t211 : ShortTree := SN (some h212) t213 t214
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,T,F,F,T,F,T] t211 = true := checkShortTree_node_of h212_ok t213_ok t214_ok
private def t221 : ShortTree := PF
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,T,F,F,T,F,T] t221 = true := rfl
private def t209 : ShortTree := SN (some h210) t211 t221
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,F,T,F,T] t209 = true := checkShortTree_node_of h210_ok t211_ok t221_ok
private def t194 : ShortTree := SN (some h195) t196 t209
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,F,T,F,T] t194 = true := checkShortTree_node_of h195_ok t196_ok t209_ok
private def t191 : ShortTree := SN (some h192) t193 t194
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,F,T,F,T] t191 = true := checkShortTree_node_of h192_ok t193_ok t194_ok
private def t222 : ShortTree := PF
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T,F,T] t222 = true := rfl
private def t189 : ShortTree := SN (some h190) t191 t222
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T,F,T] t189 = true := checkShortTree_node_of h190_ok t191_ok t222_ok
private def t223 : ShortTree := PF
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T,F,T] t223 = true := rfl
private def t187 : ShortTree := SN (some h188) t189 t223
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,F,T] t187 = true := checkShortTree_node_of h188_ok t189_ok t223_ok
private def t148 : ShortTree := SN (some h149) t150 t187
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [F,T] t148 = true := checkShortTree_node_of h149_ok t150_ok t187_ok
private def t224 : ShortTree := (PR 2 2)
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T,T] t224 = true := rfl
private def t146 : ShortTree := SN (some h147) t148 t224
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [T] t146 = true := checkShortTree_node_of h147_ok t148_ok t224_ok
private def t21 : ShortTree := SN none t22 t146
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_2497 3 F [] t21 = true := checkShortTree_node_of rfl t22_ok t146_ok
private theorem st_2497_ok : ∃ st mv, certSigmaS10Tbl.get 2497 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2497) (mv := MF 3 F (LS (SW 3061 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) t21) rfl (checkSigmaMove_freeze_of rfl rfl t21_ok)

private def st_2498 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] [])] 3)
private def h227 : HereWit := (DF 6)
private theorem h227_ok : checkHereWit certSigmaS10Tbl st_2498 2 [F] h227 = true := rfl
private def h229 : HereWit := (DF 5)
private theorem h229_ok : checkHereWit certSigmaS10Tbl st_2498 2 [F,F] h229 = true := rfl
private def t230 : ShortTree := PF
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [F,F,F] t230 = true := rfl
private def h232 : HereWit := (DF 6)
private theorem h232_ok : checkHereWit certSigmaS10Tbl st_2498 2 [T,F,F] h232 = true := rfl
private def t233 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [F,T,F,F] t233 = true := rfl
private def h235 : HereWit := (DF 6)
private theorem h235_ok : checkHereWit certSigmaS10Tbl st_2498 2 [T,T,F,F] h235 = true := rfl
private def h237 : HereWit := (DF 6)
private theorem h237_ok : checkHereWit certSigmaS10Tbl st_2498 2 [F,T,T,F,F] h237 = true := rfl
private def t238 : ShortTree := (PR 6 0)
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [F,F,T,T,F,F] t238 = true := rfl
private def h240 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h240_ok : checkHereWit certSigmaS10Tbl st_2498 2 [T,F,T,T,F,F] h240 = true := rfl
private def t241 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 5))) PF) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF))) PF)
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [F,T,F,T,T,F,F] t241 = true := rfl
private def t242 : ShortTree := PF
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [T,T,F,T,T,F,F] t242 = true := rfl
private def t239 : ShortTree := SN (some h240) t241 t242
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [T,F,T,T,F,F] t239 = true := checkShortTree_node_of h240_ok t241_ok t242_ok
private def t236 : ShortTree := SN (some h237) t238 t239
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [F,T,T,F,F] t236 = true := checkShortTree_node_of h237_ok t238_ok t239_ok
private def t243 : ShortTree := PF
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [T,T,T,F,F] t243 = true := rfl
private def t234 : ShortTree := SN (some h235) t236 t243
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [T,T,F,F] t234 = true := checkShortTree_node_of h235_ok t236_ok t243_ok
private def t231 : ShortTree := SN (some h232) t233 t234
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [T,F,F] t231 = true := checkShortTree_node_of h232_ok t233_ok t234_ok
private def t228 : ShortTree := SN (some h229) t230 t231
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [F,F] t228 = true := checkShortTree_node_of h229_ok t230_ok t231_ok
private def t244 : ShortTree := (PR 9 1)
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [T,F] t244 = true := rfl
private def t226 : ShortTree := SN (some h227) t228 t244
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [F] t226 = true := checkShortTree_node_of h227_ok t228_ok t244_ok
private def t245 : ShortTree := (PR 6 0)
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [T] t245 = true := rfl
private def t225 : ShortTree := SN none t226 t245
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_2498 2 F [] t225 = true := checkShortTree_node_of rfl t226_ok t245_ok
private theorem st_2498_ok : ∃ st mv, certSigmaS10Tbl.get 2498 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2498) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t225) rfl (checkSigmaMove_freeze_of rfl rfl t225_ok)

private def st_2499 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t247 : ShortTree := (PL 6 0)
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [F] t247 = true := rfl
private def h249 : HereWit := (DF 6)
private theorem h249_ok : checkHereWit certSigmaS10Tbl st_2499 2 [T] h249 = true := rfl
private def t250 : ShortTree := (PL 6 0)
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T,F] t250 = true := rfl
private def h252 : HereWit := (DF 5)
private theorem h252_ok : checkHereWit certSigmaS10Tbl st_2499 2 [T,T] h252 = true := rfl
private def h254 : HereWit := (DF 5)
private theorem h254_ok : checkHereWit certSigmaS10Tbl st_2499 2 [T,T,F] h254 = true := rfl
private def h256 : HereWit := (DF 6)
private theorem h256_ok : checkHereWit certSigmaS10Tbl st_2499 2 [T,T,F,F] h256 = true := rfl
private def t257 : ShortTree := PF
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T,T,F,F,F] t257 = true := rfl
private def h259 : HereWit := (HS (SW 3066 0 1 0 0 [6,0,1,2,7,3,5,4]))
private theorem h259_ok : checkHereWit certSigmaS10Tbl st_2499 2 [T,T,F,F,T] h259 = true := rfl
private def t260 : ShortTree := (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (HS (SW 3067 0 1 0 0 [6,0,1,2,7,3,5,4]))) PF (SL (DF 5)))) PF) PF)))
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T,T,F,F,T,F] t260 = true := rfl
private def t261 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SL (DF 9))) PF) PF)) PF) PF)
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T,T,F,F,T,T] t261 = true := rfl
private def t258 : ShortTree := SN (some h259) t260 t261
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T,T,F,F,T] t258 = true := checkShortTree_node_of h259_ok t260_ok t261_ok
private def t255 : ShortTree := SN (some h256) t257 t258
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T,T,F,F] t255 = true := checkShortTree_node_of h256_ok t257_ok t258_ok
private def t262 : ShortTree := PF
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T,T,F,T] t262 = true := rfl
private def t253 : ShortTree := SN (some h254) t255 t262
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T,T,F] t253 = true := checkShortTree_node_of h254_ok t255_ok t262_ok
private def t263 : ShortTree := PF
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T,T,T] t263 = true := rfl
private def t251 : ShortTree := SN (some h252) t253 t263
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T,T] t251 = true := checkShortTree_node_of h252_ok t253_ok t263_ok
private def t248 : ShortTree := SN (some h249) t250 t251
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [T] t248 = true := checkShortTree_node_of h249_ok t250_ok t251_ok
private def t246 : ShortTree := SN none t247 t248
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_2499 2 T [] t246 = true := checkShortTree_node_of rfl t247_ok t248_ok
private theorem st_2499_ok : ∃ st mv, certSigmaS10Tbl.get 2499 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2499) (mv := MF 2 T (LS (SW 3065 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t246) rfl (checkSigmaMove_freeze_of rfl rfl t246_ok)

private def st_2500 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t264 : ShortTree := (SN none (PL 6 0) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (HS (SW 3069 0 1 0 0 [6,0,1,2,7,3,5,4]))) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SL (HS (SW 3070 0 1 0 0 [6,0,1,2,7,3,5,4])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_2500 2 T [] t264 = true := rfl
private theorem st_2500_ok : ∃ st mv, certSigmaS10Tbl.get 2500 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2500) (mv := MF 2 T (LS (SW 3068 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t264) rfl (checkSigmaMove_freeze_of rfl rfl t264_ok)

private def st_2501 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] [])] 3)
private def lst_2501 : SState := ⟨st_2501.frags, setBit4 st_2501.lmask 2⟩
private def d265_tl : List DesubTree := [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d265_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2501 A0 0 T 6 d265_tl = true := rfl
private def d266 : DesubTree := (DL 0)
private theorem d266_ok : checkDesubTree certSigmaS10Tbl lst_2501 (A0.setS 0 5) d266 = true := rfl
private def d265_l5 : List DesubTree := d266 :: d265_tl
private theorem d265_l5_ok : checkDesubChildren certSigmaS10Tbl lst_2501 A0 0 T 5 d265_l5 = true := checkDesubChildren_cons_of d266_ok d265_tl_ok
private def d267 : DesubTree := (DL 0)
private theorem d267_ok : checkDesubTree certSigmaS10Tbl lst_2501 (A0.setS 0 4) d267 = true := rfl
private def d265_l4 : List DesubTree := d267 :: d265_l5
private theorem d265_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2501 A0 0 T 4 d265_l4 = true := checkDesubChildren_cons_of d267_ok d265_l5_ok
private def d268 : DesubTree := (DL 0)
private theorem d268_ok : checkDesubTree certSigmaS10Tbl lst_2501 (A0.setS 0 3) d268 = true := rfl
private def d265_l3 : List DesubTree := d268 :: d265_l4
private theorem d265_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2501 A0 0 T 3 d265_l3 = true := checkDesubChildren_cons_of d268_ok d265_l4_ok
private def d269 : DesubTree := (DL 0)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl lst_2501 (A0.setS 0 2) d269 = true := rfl
private def d265_l2 : List DesubTree := d269 :: d265_l3
private theorem d265_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2501 A0 0 T 2 d265_l2 = true := checkDesubChildren_cons_of d269_ok d265_l3_ok
private def d270 : DesubTree := (DL 0)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl lst_2501 (A0.setS 0 1) d270 = true := rfl
private def d265_l1 : List DesubTree := d270 :: d265_l2
private theorem d265_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2501 A0 0 T 1 d265_l1 = true := checkDesubChildren_cons_of d270_ok d265_l2_ok
private def d271 : DesubTree := (DL 0)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl lst_2501 (A0.setS 0 0) d271 = true := rfl
private def d265_l0 : List DesubTree := d271 :: d265_l1
private theorem d265_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2501 A0 0 T 0 d265_l0 = true := checkDesubChildren_cons_of d271_ok d265_l1_ok
private def d265 : DesubTree := BS 0 d265_l0
private theorem d265_ok : checkDesubTree certSigmaS10Tbl lst_2501 A0 d265 = true := checkDesubTree_branchS_of rfl d265_l0_ok
private def h274 : HereWit := (DF 9)
private theorem h274_ok : checkHereWit certSigmaS10Tbl st_2501 2 [F] h274 = true := rfl
private def h276 : HereWit := (DF 3)
private theorem h276_ok : checkHereWit certSigmaS10Tbl st_2501 2 [F,F] h276 = true := rfl
private def t277 : ShortTree := PF
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [F,F,F] t277 = true := rfl
private def h279 : HereWit := (DF 9)
private theorem h279_ok : checkHereWit certSigmaS10Tbl st_2501 2 [T,F,F] h279 = true := rfl
private def t280 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (PR 9 1) (SN (some (DF 9)) (SL (DF 3)) PF))) PF) PF))) PF)
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [F,T,F,F] t280 = true := rfl
private def h282 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h282_ok : checkHereWit certSigmaS10Tbl st_2501 2 [T,T,F,F] h282 = true := rfl
private def h284 : HereWit := (DF 9)
private theorem h284_ok : checkHereWit certSigmaS10Tbl st_2501 2 [F,T,T,F,F] h284 = true := rfl
private def t285 : ShortTree := (PR 9 1)
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [F,F,T,T,F,F] t285 = true := rfl
private def h287 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h287_ok : checkHereWit certSigmaS10Tbl st_2501 2 [T,F,T,T,F,F] h287 = true := rfl
private def t288 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF))) PF)
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [F,T,F,T,T,F,F] t288 = true := rfl
private def t289 : ShortTree := PF
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [T,T,F,T,T,F,F] t289 = true := rfl
private def t286 : ShortTree := SN (some h287) t288 t289
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [T,F,T,T,F,F] t286 = true := checkShortTree_node_of h287_ok t288_ok t289_ok
private def t283 : ShortTree := SN (some h284) t285 t286
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [F,T,T,F,F] t283 = true := checkShortTree_node_of h284_ok t285_ok t286_ok
private def t290 : ShortTree := PF
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [T,T,T,F,F] t290 = true := rfl
private def t281 : ShortTree := SN (some h282) t283 t290
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [T,T,F,F] t281 = true := checkShortTree_node_of h282_ok t283_ok t290_ok
private def t278 : ShortTree := SN (some h279) t280 t281
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [T,F,F] t278 = true := checkShortTree_node_of h279_ok t280_ok t281_ok
private def t275 : ShortTree := SN (some h276) t277 t278
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [F,F] t275 = true := checkShortTree_node_of h276_ok t277_ok t278_ok
private def t291 : ShortTree := (PR 9 1)
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [T,F] t291 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t291
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [F] t273 = true := checkShortTree_node_of h274_ok t275_ok t291_ok
private def t292 : ShortTree := (PR 9 1)
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [T] t292 = true := rfl
private def t272 : ShortTree := SN none t273 t292
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_2501 2 F [] t272 = true := checkShortTree_node_of rfl t273_ok t292_ok
private theorem st_2501_ok : ∃ st mv, certSigmaS10Tbl.get 2501 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2501) (mv := MF 2 F (LD d265) t272) rfl (checkSigmaMove_freeze_of rfl d265_ok t272_ok)

private def st_2502 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t294 : ShortTree := (PL 9 1)
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [F] t294 = true := rfl
private def h296 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h296_ok : checkHereWit certSigmaS10Tbl st_2502 2 [T] h296 = true := rfl
private def t297 : ShortTree := (PL 9 1)
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T,F] t297 = true := rfl
private def h299 : HereWit := (DF 3)
private theorem h299_ok : checkHereWit certSigmaS10Tbl st_2502 2 [T,T] h299 = true := rfl
private def h301 : HereWit := (DF 3)
private theorem h301_ok : checkHereWit certSigmaS10Tbl st_2502 2 [T,T,F] h301 = true := rfl
private def h303 : HereWit := (DF 9)
private theorem h303_ok : checkHereWit certSigmaS10Tbl st_2502 2 [T,T,F,F] h303 = true := rfl
private def t304 : ShortTree := PF
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T,T,F,F,F] t304 = true := rfl
private def h306 : HereWit := (HS (SW 3072 0 1 0 0 [7,0,3,1,2,8,4,6,5]))
private theorem h306_ok : checkHereWit certSigmaS10Tbl st_2502 2 [T,T,F,F,T] h306 = true := rfl
private def t307 : ShortTree := (SN (some (DF 9)) (PL 9 1) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (HS (SW 3073 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SL (DF 3)))) PF) PF)))
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T,T,F,F,T,F] t307 = true := rfl
private def t308 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (DF 9))) PF) PF)) PF) PF)
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T,T,F,F,T,T] t308 = true := rfl
private def t305 : ShortTree := SN (some h306) t307 t308
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T,T,F,F,T] t305 = true := checkShortTree_node_of h306_ok t307_ok t308_ok
private def t302 : ShortTree := SN (some h303) t304 t305
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T,T,F,F] t302 = true := checkShortTree_node_of h303_ok t304_ok t305_ok
private def t309 : ShortTree := PF
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T,T,F,T] t309 = true := rfl
private def t300 : ShortTree := SN (some h301) t302 t309
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T,T,F] t300 = true := checkShortTree_node_of h301_ok t302_ok t309_ok
private def t310 : ShortTree := PF
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T,T,T] t310 = true := rfl
private def t298 : ShortTree := SN (some h299) t300 t310
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T,T] t298 = true := checkShortTree_node_of h299_ok t300_ok t310_ok
private def t295 : ShortTree := SN (some h296) t297 t298
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [T] t295 = true := checkShortTree_node_of h296_ok t297_ok t298_ok
private def t293 : ShortTree := SN none t294 t295
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_2502 2 T [] t293 = true := checkShortTree_node_of rfl t294_ok t295_ok
private theorem st_2502_ok : ∃ st mv, certSigmaS10Tbl.get 2502 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2502) (mv := MF 2 T (LS (SW 3071 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t293) rfl (checkSigmaMove_freeze_of rfl rfl t293_ok)

private def st_2503 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t312 : ShortTree := (PL 9 1)
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_2503 2 T [F] t312 = true := rfl
private def h314 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h314_ok : checkHereWit certSigmaS10Tbl st_2503 2 [T] h314 = true := rfl
private def t315 : ShortTree := (PL 9 1)
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_2503 2 T [T,F] t315 = true := rfl
private def t316 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (HS (SW 3075 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (PL 9 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (HS (SW 3076 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF)) PF) PF))) PF) PF)
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_2503 2 T [T,T] t316 = true := rfl
private def t313 : ShortTree := SN (some h314) t315 t316
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_2503 2 T [T] t313 = true := checkShortTree_node_of h314_ok t315_ok t316_ok
private def t311 : ShortTree := SN none t312 t313
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_2503 2 T [] t311 = true := checkShortTree_node_of rfl t312_ok t313_ok
private theorem st_2503_ok : ∃ st mv, certSigmaS10Tbl.get 2503 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2503) (mv := MF 2 T (LS (SW 3074 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t311) rfl (checkSigmaMove_freeze_of rfl rfl t311_ok)

private def st_2504 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] [])] 3)
private def h319 : HereWit := (DF 6)
private theorem h319_ok : checkHereWit certSigmaS10Tbl st_2504 2 [F] h319 = true := rfl
private def h321 : HereWit := (DF 5)
private theorem h321_ok : checkHereWit certSigmaS10Tbl st_2504 2 [F,F] h321 = true := rfl
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [F,F,F] t322 = true := rfl
private def h324 : HereWit := (DF 6)
private theorem h324_ok : checkHereWit certSigmaS10Tbl st_2504 2 [T,F,F] h324 = true := rfl
private def t325 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [F,T,F,F] t325 = true := rfl
private def h327 : HereWit := (DF 6)
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_2504 2 [T,T,F,F] h327 = true := rfl
private def h329 : HereWit := (DF 6)
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_2504 2 [F,T,T,F,F] h329 = true := rfl
private def t330 : ShortTree := (PR 6 0)
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [F,F,T,T,F,F] t330 = true := rfl
private def h332 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h332_ok : checkHereWit certSigmaS10Tbl st_2504 2 [T,F,T,T,F,F] h332 = true := rfl
private def t333 : ShortTree := (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (DF 5))) PF) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF))) PF)
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [F,T,F,T,T,F,F] t333 = true := rfl
private def t334 : ShortTree := PF
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [T,T,F,T,T,F,F] t334 = true := rfl
private def t331 : ShortTree := SN (some h332) t333 t334
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [T,F,T,T,F,F] t331 = true := checkShortTree_node_of h332_ok t333_ok t334_ok
private def t328 : ShortTree := SN (some h329) t330 t331
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [F,T,T,F,F] t328 = true := checkShortTree_node_of h329_ok t330_ok t331_ok
private def t335 : ShortTree := PF
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [T,T,T,F,F] t335 = true := rfl
private def t326 : ShortTree := SN (some h327) t328 t335
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [T,T,F,F] t326 = true := checkShortTree_node_of h327_ok t328_ok t335_ok
private def t323 : ShortTree := SN (some h324) t325 t326
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [T,F,F] t323 = true := checkShortTree_node_of h324_ok t325_ok t326_ok
private def t320 : ShortTree := SN (some h321) t322 t323
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [F,F] t320 = true := checkShortTree_node_of h321_ok t322_ok t323_ok
private def t336 : ShortTree := (PR 9 1)
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [T,F] t336 = true := rfl
private def t318 : ShortTree := SN (some h319) t320 t336
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [F] t318 = true := checkShortTree_node_of h319_ok t320_ok t336_ok
private def t337 : ShortTree := (PR 6 0)
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [T] t337 = true := rfl
private def t317 : ShortTree := SN none t318 t337
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_2504 2 F [] t317 = true := checkShortTree_node_of rfl t318_ok t337_ok
private theorem st_2504_ok : ∃ st mv, certSigmaS10Tbl.get 2504 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2504) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t317) rfl (checkSigmaMove_freeze_of rfl rfl t317_ok)

private def st_2505 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t339 : ShortTree := (PL 6 0)
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [F] t339 = true := rfl
private def h341 : HereWit := (DF 6)
private theorem h341_ok : checkHereWit certSigmaS10Tbl st_2505 2 [T] h341 = true := rfl
private def t342 : ShortTree := (PL 6 0)
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T,F] t342 = true := rfl
private def h344 : HereWit := (DF 5)
private theorem h344_ok : checkHereWit certSigmaS10Tbl st_2505 2 [T,T] h344 = true := rfl
private def h346 : HereWit := (DF 5)
private theorem h346_ok : checkHereWit certSigmaS10Tbl st_2505 2 [T,T,F] h346 = true := rfl
private def h348 : HereWit := (DF 6)
private theorem h348_ok : checkHereWit certSigmaS10Tbl st_2505 2 [T,T,F,F] h348 = true := rfl
private def t349 : ShortTree := PF
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T,T,F,F,F] t349 = true := rfl
private def h351 : HereWit := (HS (SW 3078 1 0 0 0 [7,3,5,4,6,0,2,1]))
private theorem h351_ok : checkHereWit certSigmaS10Tbl st_2505 2 [T,T,F,F,T] h351 = true := rfl
private def t352 : ShortTree := (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (HS (SW 3079 1 0 0 0 [7,3,5,4,6,0,2,1]))) PF (SL (DF 5)))) PF) PF)))
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T,T,F,F,T,F] t352 = true := rfl
private def t353 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SL (DF 9))) PF) PF)) PF) PF)
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T,T,F,F,T,T] t353 = true := rfl
private def t350 : ShortTree := SN (some h351) t352 t353
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T,T,F,F,T] t350 = true := checkShortTree_node_of h351_ok t352_ok t353_ok
private def t347 : ShortTree := SN (some h348) t349 t350
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T,T,F,F] t347 = true := checkShortTree_node_of h348_ok t349_ok t350_ok
private def t354 : ShortTree := PF
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T,T,F,T] t354 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t354
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T,T,F] t345 = true := checkShortTree_node_of h346_ok t347_ok t354_ok
private def t355 : ShortTree := PF
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T,T,T] t355 = true := rfl
private def t343 : ShortTree := SN (some h344) t345 t355
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T,T] t343 = true := checkShortTree_node_of h344_ok t345_ok t355_ok
private def t340 : ShortTree := SN (some h341) t342 t343
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [T] t340 = true := checkShortTree_node_of h341_ok t342_ok t343_ok
private def t338 : ShortTree := SN none t339 t340
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_2505 2 T [] t338 = true := checkShortTree_node_of rfl t339_ok t340_ok
private theorem st_2505_ok : ∃ st mv, certSigmaS10Tbl.get 2505 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2505) (mv := MF 2 T (LS (SW 3077 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) t338) rfl (checkSigmaMove_freeze_of rfl rfl t338_ok)

private def st_2506 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t356 : ShortTree := (SN none (PL 6 0) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (HS (SW 3081 1 0 0 0 [7,3,5,4,6,0,2,1]))) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SL (HS (SW 3082 1 0 0 0 [7,3,5,4,6,0,2,1])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_2506 2 T [] t356 = true := rfl
private theorem st_2506_ok : ∃ st mv, certSigmaS10Tbl.get 2506 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2506) (mv := MF 2 T (LS (SW 3080 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) t356) rfl (checkSigmaMove_freeze_of rfl rfl t356_ok)

private def st_2507 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t357 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 3084 0 0 0 0 [4,0,1,2,3]))) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 7))) PF) PF)) PF) PF))) PF) PF)))
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_2507 1 T [] t357 = true := rfl
private theorem st_2507_ok : ∃ st mv, certSigmaS10Tbl.get 2507 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2507) (mv := MF 1 T (LS (SW 3083 1 0 0 0 [4,5,7,8,6,0,1,2,3])) t357) rfl (checkSigmaMove_freeze_of rfl rfl t357_ok)

private def st_2508 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[F],[T]] [T] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[T],[F]] [F] [])] 7)
private def h360 : HereWit := (DF 4)
private theorem h360_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F] h360 = true := rfl
private def t361 : ShortTree := (PR 4 2)
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F] t361 = true := rfl
private def h363 : HereWit := (HD (BS 2 [(DL 9),(DL 9),(DL 5),(DL 5),(DL 9),(DL 5),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 9),(DL 5),(DL 5),(DL 5)]))
private theorem h363_ok : checkHereWit certSigmaS10Tbl st_2508 3 [T,F] h363 = true := rfl
private def h365 : HereWit := (HD (BS 2 [(DL 9),(DL 9),(DL 5),(DL 5),(DL 9),(DL 5),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 9),(DL 5),(DL 5),(DL 5)]))
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,T,F] h365 = true := rfl
private def h367 : HereWit := (DF 2)
private theorem h367_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,F,T,F] h367 = true := rfl
private def t368 : ShortTree := PF
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,F,T,F] t368 = true := rfl
private def t369 : ShortTree := (SN (some (DF 4)) (PR 4 2) (SN (some (HD (BS 2 [(DL 9),(DL 9),(DL 5),(DL 5),(DL 9),(DL 5),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 9),(DL 5),(DL 5),(DL 5)]))) (SN (some (DF 2)) (PR 2 2) (PR 4 2)) PF))
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,F,T,F] t369 = true := rfl
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,T,F] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t370 : ShortTree := PF
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,T,F] t370 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t370
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,T,F] t364 = true := checkShortTree_node_of h365_ok t366_ok t370_ok
private def t371 : ShortTree := (PR 2 2)
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,T,F] t371 = true := rfl
private def t362 : ShortTree := SN (some h363) t364 t371
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F] t362 = true := checkShortTree_node_of h363_ok t364_ok t371_ok
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def h373 : HereWit := (HS (SW 3627 1 0 2 0 [8,4,3,0,2,1,9,6,5,7]))
private theorem h373_ok : checkHereWit certSigmaS10Tbl st_2508 3 [T] h373 = true := rfl
private def h375 : HereWit := (HD (BS 2 [(DL 9),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 6 1),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 5),(DL 5),(DL 9),(DL 5),(DL 9),(DL 9),(DL 5),(DL 5),(DL 5)]))
private theorem h375_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,T] h375 = true := rfl
private def h377 : HereWit := (DF 2)
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,F,T] h377 = true := rfl
private def t378 : ShortTree := PF
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,F,T] t378 = true := rfl
private def h380 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 6 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h380_ok : checkHereWit certSigmaS10Tbl st_2508 3 [T,F,F,T] h380 = true := rfl
private def h382 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 6 1),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h382_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,T,F,F,T] h382 = true := rfl
private def h384 : HereWit := (DF 2)
private theorem h384_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,F,T,F,F,T] h384 = true := rfl
private def t385 : ShortTree := PF
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,F,T,F,F,T] t385 = true := rfl
private def h387 : HereWit := (DF 2)
private theorem h387_ok : checkHereWit certSigmaS10Tbl st_2508 3 [T,F,F,T,F,F,T] h387 = true := rfl
private def t388 : ShortTree := PF
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,T,F,F,T,F,F,T] t388 = true := rfl
private def h390 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 6 1),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h390_ok : checkHereWit certSigmaS10Tbl st_2508 3 [T,T,F,F,T,F,F,T] h390 = true := rfl
private def h392 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 6 1),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h392_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,T,T,F,F,T,F,F,T] h392 = true := rfl
private def t393 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HS (SW 2509 2 0 1 0 [9,7,5,6,1,2,0,8,3,4])))))
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,T,T,F,F,T,F,F,T] t393 = true := rfl
private def t394 : ShortTree := PF
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,T,T,F,F,T,F,F,T] t394 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t394
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,T,T,F,F,T,F,F,T] t391 = true := checkShortTree_node_of h392_ok t393_ok t394_ok
private def t395 : ShortTree := PF
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,T,T,F,F,T,F,F,T] t395 = true := rfl
private def t389 : ShortTree := SN (some h390) t391 t395
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,T,F,F,T,F,F,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t395_ok
private def t386 : ShortTree := SN (some h387) t388 t389
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,F,T,F,F,T] t386 = true := checkShortTree_node_of h387_ok t388_ok t389_ok
private def t383 : ShortTree := SN (some h384) t385 t386
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,T,F,F,T] t383 = true := checkShortTree_node_of h384_ok t385_ok t386_ok
private def t396 : ShortTree := PF
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,T,F,F,T] t396 = true := rfl
private def t381 : ShortTree := SN (some h382) t383 t396
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,T,F,F,T] t381 = true := checkShortTree_node_of h382_ok t383_ok t396_ok
private def h398 : HereWit := (HS (SW 2510 2 0 1 0 [9,7,5,6,1,2,0,8,3,4]))
private theorem h398_ok : checkHereWit certSigmaS10Tbl st_2508 3 [T,T,F,F,T] h398 = true := rfl
private def h400 : HereWit := (DF 2)
private theorem h400_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,T,T,F,F,T] h400 = true := rfl
private def t401 : ShortTree := (PR 2 2)
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,T,T,F,F,T] t401 = true := rfl
private def h403 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 6 1),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_2508 3 [T,F,T,T,F,F,T] h403 = true := rfl
private def h405 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 6 1),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h405_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,T,F,T,T,F,F,T] h405 = true := rfl
private def h407 : HereWit := (DF 2)
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,F,T,F,T,T,F,F,T] h407 = true := rfl
private def t408 : ShortTree := PF
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,F,T,F,T,T,F,F,T] t408 = true := rfl
private def h410 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 6 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_2508 3 [T,F,F,T,F,T,T,F,F,T] h410 = true := rfl
private def h412 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 6 1),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h412_ok : checkHereWit certSigmaS10Tbl st_2508 3 [F,T,F,F,T,F,T,T,F,F,T] h412 = true := rfl
private def t413 : ShortTree := (SL (DF 2))
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,T,F,F,T,F,T,T,F,F,T] t413 = true := rfl
private def t414 : ShortTree := PF
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,T,F,F,T,F,T,T,F,F,T] t414 = true := rfl
private def t411 : ShortTree := SN (some h412) t413 t414
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,T,F,F,T,F,T,T,F,F,T] t411 = true := checkShortTree_node_of h412_ok t413_ok t414_ok
private def t415 : ShortTree := (PR 4 2)
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,T,F,F,T,F,T,T,F,F,T] t415 = true := rfl
private def t409 : ShortTree := SN (some h410) t411 t415
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,F,T,F,T,T,F,F,T] t409 = true := checkShortTree_node_of h410_ok t411_ok t415_ok
private def t406 : ShortTree := SN (some h407) t408 t409
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,T,F,T,T,F,F,T] t406 = true := checkShortTree_node_of h407_ok t408_ok t409_ok
private def t416 : ShortTree := PF
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,T,F,T,T,F,F,T] t416 = true := rfl
private def t404 : ShortTree := SN (some h405) t406 t416
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,T,F,T,T,F,F,T] t404 = true := checkShortTree_node_of h405_ok t406_ok t416_ok
private def t417 : ShortTree := PF
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,T,F,T,T,F,F,T] t417 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t417
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,T,T,F,F,T] t402 = true := checkShortTree_node_of h403_ok t404_ok t417_ok
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,T,T,F,F,T] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t418 : ShortTree := PF
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,T,T,F,F,T] t418 = true := rfl
private def t397 : ShortTree := SN (some h398) t399 t418
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,T,F,F,T] t397 = true := checkShortTree_node_of h398_ok t399_ok t418_ok
private def t379 : ShortTree := SN (some h380) t381 t397
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,F,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t397_ok
private def t376 : ShortTree := SN (some h377) t378 t379
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,F,T] t376 = true := checkShortTree_node_of h377_ok t378_ok t379_ok
private def t419 : ShortTree := (PR 4 2)
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,F,T] t419 = true := rfl
private def t374 : ShortTree := SN (some h375) t376 t419
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [F,T] t374 = true := checkShortTree_node_of h375_ok t376_ok t419_ok
private def t420 : ShortTree := (PR 2 2)
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T,T] t420 = true := rfl
private def t372 : ShortTree := SN (some h373) t374 t420
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [T] t372 = true := checkShortTree_node_of h373_ok t374_ok t420_ok
private def t358 : ShortTree := SN none t359 t372
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_2508 3 F [] t358 = true := checkShortTree_node_of rfl t359_ok t372_ok
private theorem st_2508_ok : ∃ st mv, certSigmaS10Tbl.get 2508 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2508) (mv := MF 3 F (LS (SW 3085 1 3 0 2 [4,3,8,9,0,2,1,6,7,5])) t358) rfl (checkSigmaMove_freeze_of rfl rfl t358_ok)

private def st_2509 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t421 : ShortTree := (SN none (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 9 1) (SN (some (HS (SW 3087 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 7 0))) PF) PF)) PF))) (PR 7 0)) (PR 3 2)))
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_2509 2 F [] t421 = true := rfl
private theorem st_2509_ok : ∃ st mv, certSigmaS10Tbl.get 2509 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2509) (mv := MF 2 F (LS (SW 3086 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) t421) rfl (checkSigmaMove_freeze_of rfl rfl t421_ok)

private def st_2510 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F]] [F] [])] 3)
private def t423 : ShortTree := (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) (PR 3 2) (PR 7 0)) PF))) PF) (PR 3 2)))
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_2510 2 F [F] t423 = true := rfl
private def t424 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SL (HS (SW 3087 0 1 0 0 [0,1,3,2,7,4,5,6]))))) PF) PF))) PF) (PR 9 1))) (PR 7 0)) (PR 3 2))
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_2510 2 F [T] t424 = true := rfl
private def t422 : ShortTree := SN none t423 t424
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_2510 2 F [] t422 = true := checkShortTree_node_of rfl t423_ok t424_ok
private theorem st_2510_ok : ∃ st mv, certSigmaS10Tbl.get 2510 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2510) (mv := MF 2 F (LS (SW 3088 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) t422) rfl (checkSigmaMove_freeze_of rfl rfl t422_ok)

private def st_2511 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def t426 : ShortTree := (PL 7 0)
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [F] t426 = true := rfl
private def h428 : HereWit := (DF 7)
private theorem h428_ok : checkHereWit certSigmaS10Tbl st_2511 2 [T] h428 = true := rfl
private def t429 : ShortTree := (PL 7 0)
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T,F] t429 = true := rfl
private def h431 : HereWit := (DF 6)
private theorem h431_ok : checkHereWit certSigmaS10Tbl st_2511 2 [T,T] h431 = true := rfl
private def h433 : HereWit := (DF 6)
private theorem h433_ok : checkHereWit certSigmaS10Tbl st_2511 2 [T,T,F] h433 = true := rfl
private def h435 : HereWit := (DF 2)
private theorem h435_ok : checkHereWit certSigmaS10Tbl st_2511 2 [T,T,F,F] h435 = true := rfl
private def t436 : ShortTree := PF
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T,T,F,F,F] t436 = true := rfl
private def h438 : HereWit := (HS (SW 3018 0 1 0 0 [7,0,2,1,8,3,4,6,5]))
private theorem h438_ok : checkHereWit certSigmaS10Tbl st_2511 2 [T,T,F,F,T] h438 = true := rfl
private def t439 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 6)))) PF) PF)))
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T,T,F,F,T,F] t439 = true := rfl
private def t440 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (HS (SW 3090 0 1 0 0 [7,0,2,1,8,3,4,6,5])))) PF) PF)) PF) PF)
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T,T,F,F,T,T] t440 = true := rfl
private def t437 : ShortTree := SN (some h438) t439 t440
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T,T,F,F,T] t437 = true := checkShortTree_node_of h438_ok t439_ok t440_ok
private def t434 : ShortTree := SN (some h435) t436 t437
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T,T,F,F] t434 = true := checkShortTree_node_of h435_ok t436_ok t437_ok
private def t441 : ShortTree := PF
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T,T,F,T] t441 = true := rfl
private def t432 : ShortTree := SN (some h433) t434 t441
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T,T,F] t432 = true := checkShortTree_node_of h433_ok t434_ok t441_ok
private def t442 : ShortTree := PF
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T,T,T] t442 = true := rfl
private def t430 : ShortTree := SN (some h431) t432 t442
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T,T] t430 = true := checkShortTree_node_of h431_ok t432_ok t442_ok
private def t427 : ShortTree := SN (some h428) t429 t430
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [T] t427 = true := checkShortTree_node_of h428_ok t429_ok t430_ok
private def t425 : ShortTree := SN none t426 t427
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_2511 2 T [] t425 = true := checkShortTree_node_of rfl t426_ok t427_ok
private theorem st_2511_ok : ∃ st mv, certSigmaS10Tbl.get 2511 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2511) (mv := MF 2 T (LS (SW 3089 0 2 1 0 [0,1,2,7,8,9,3,4,6,5])) t425) rfl (checkSigmaMove_freeze_of rfl rfl t425_ok)

private def st_2512 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] [])] 1)
private def t443 : ShortTree := (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3092 0 0 0 0 [4,0,1,3,2])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_2512 1 T [] t443 = true := rfl
private theorem st_2512_ok : ∃ st mv, certSigmaS10Tbl.get 2512 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2512) (mv := MF 1 T (LS (SW 3091 1 0 0 0 [4,5,7,6,0,3,1,2])) t443) rfl (checkSigmaMove_freeze_of rfl rfl t443_ok)

private def st_2513 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t444 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (HS (SW 3094 0 1 0 0 [7,0,2,1,3,4,6,5]))) (PL 7 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (HS (SW 3095 0 1 0 0 [7,0,2,1,3,4,6,5])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_2513 2 T [] t444 = true := rfl
private theorem st_2513_ok : ∃ st mv, certSigmaS10Tbl.get 2513 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2513) (mv := MF 2 T (LS (SW 3093 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])) t444) rfl (checkSigmaMove_freeze_of rfl rfl t444_ok)

private def st_2514 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t445 : ShortTree := (SN none (PL 6 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (HS (SW 3024 0 0 0 0 [0,1,2,4,3])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_2514 1 T [] t445 = true := rfl
private theorem st_2514_ok : ∃ st mv, certSigmaS10Tbl.get 2514 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2514) (mv := MF 1 T (LS (SW 3096 1 0 0 0 [5,6,7,8,0,1,4,2,3])) t445) rfl (checkSigmaMove_freeze_of rfl rfl t445_ok)

private def sl2 : List SigmaMove := [
  (MF 1 F (LS (SW 3097 1 0 0 0 [5,6,7,8,0,1,4,2,3])) (SN none (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 7 1) (SN (some (HS (SW 3022 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 4)) (PR 4 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF))) (PR 5 0)) (PR 4 2))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2515 sl2 = true := rfl

private def st_2516 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[F],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[F],[T]] [T] []),(SF [3,1,3] [[T],[F]] [F] []),(SF [3,2,3] [[T],[F]] [F] [])] 7)
private def h448 : HereWit := (HS (SW 3648 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F] h448 = true := rfl
private def h450 : HereWit := (DF 2)
private theorem h450_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F] h450 = true := rfl
private def t451 : ShortTree := PF
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F] t451 = true := rfl
private def h453 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8)]))
private theorem h453_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F] h453 = true := rfl
private def h455 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8)]))
private theorem h455_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,F] h455 = true := rfl
private def h457 : HereWit := (DF 2)
private theorem h457_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F,F] h457 = true := rfl
private def t458 : ShortTree := PF
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F,F] t458 = true := rfl
private def h460 : HereWit := (DF 2)
private theorem h460_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F,F] h460 = true := rfl
private def t461 : ShortTree := PF
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,F,F] t461 = true := rfl
private def h463 : HereWit := (HD (BP 1 [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h463_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T,F,F] h463 = true := rfl
private def h465 : HereWit := (HD (BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h465_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F,T,F,F] h465 = true := rfl
private def h467 : HereWit := (DF 2)
private theorem h467_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,T,F,F,T,F,F] h467 = true := rfl
private def t468 : ShortTree := PF
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,T,F,F,T,F,F] t468 = true := rfl
private def h470 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h470_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,T,F,F,T,F,F] h470 = true := rfl
private def h472 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h472_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,F,T,T,F,F,T,F,F] h472 = true := rfl
private def t473 : ShortTree := (SL (DF 2))
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,F,T,T,F,F,T,F,F] t473 = true := rfl
private def t474 : ShortTree := PF
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,F,T,T,F,F,T,F,F] t474 = true := rfl
private def t471 : ShortTree := SN (some h472) t473 t474
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,T,F,F,T,F,F] t471 = true := checkShortTree_node_of h472_ok t473_ok t474_ok
private def h476 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h476_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T,T,F,F,T,F,F] h476 = true := rfl
private def t477 : ShortTree := (SL (DF 2))
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T,T,F,F,T,F,F] t477 = true := rfl
private def t478 : ShortTree := PF
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T,T,F,F,T,F,F] t478 = true := rfl
private def t475 : ShortTree := SN (some h476) t477 t478
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,T,F,F,T,F,F] t475 = true := checkShortTree_node_of h476_ok t477_ok t478_ok
private def t469 : ShortTree := SN (some h470) t471 t475
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,T,F,F,T,F,F] t469 = true := checkShortTree_node_of h470_ok t471_ok t475_ok
private def t466 : ShortTree := SN (some h467) t468 t469
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,T,F,F,T,F,F] t466 = true := checkShortTree_node_of h467_ok t468_ok t469_ok
private def t479 : ShortTree := PF
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,T,F,F,T,F,F] t479 = true := rfl
private def t464 : ShortTree := SN (some h465) t466 t479
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T,F,F] t464 = true := checkShortTree_node_of h465_ok t466_ok t479_ok
private def t480 : ShortTree := PF
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T,F,F] t480 = true := rfl
private def t462 : ShortTree := SN (some h463) t464 t480
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,F,F] t462 = true := checkShortTree_node_of h463_ok t464_ok t480_ok
private def t459 : ShortTree := SN (some h460) t461 t462
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F,F] t459 = true := checkShortTree_node_of h460_ok t461_ok t462_ok
private def t456 : ShortTree := SN (some h457) t458 t459
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,F] t456 = true := checkShortTree_node_of h457_ok t458_ok t459_ok
private def t481 : ShortTree := PF
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,F] t481 = true := rfl
private def t454 : ShortTree := SN (some h455) t456 t481
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F] t454 = true := checkShortTree_node_of h455_ok t456_ok t481_ok
private def h483_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T]] [T] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F]),(SF [2] [] [F,T,T,F,F,T] [F,T,T,F,F])] 7)
private def d484_tl : List DesubTree := [(DR 8),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 4 1),(DG 5 0),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d484_tl_ok : checkDesubChildren certSigmaS10Tbl h483_st A0 1 F 2 d484_tl = true := rfl
private def d485 : DesubTree := (BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)])
private theorem d485_ok : checkDesubTree certSigmaS10Tbl h483_st (A0.setP 1 1) d485 = true := rfl
private def d484_l1 : List DesubTree := d485 :: d484_tl
private theorem d484_l1_ok : checkDesubChildren certSigmaS10Tbl h483_st A0 1 F 1 d484_l1 = true := checkDesubChildren_cons_of d485_ok d484_tl_ok
private def d486 : DesubTree := (DR 8)
private theorem d486_ok : checkDesubTree certSigmaS10Tbl h483_st (A0.setP 1 0) d486 = true := rfl
private def d484_l0 : List DesubTree := d486 :: d484_l1
private theorem d484_l0_ok : checkDesubChildren certSigmaS10Tbl h483_st A0 1 F 0 d484_l0 = true := checkDesubChildren_cons_of d486_ok d484_l1_ok
private def d484 : DesubTree := BP 1 d484_l0
private theorem d484_ok : checkDesubTree certSigmaS10Tbl h483_st A0 d484 = true := checkDesubTree_branchP_of rfl d484_l0_ok
private def h483 : HereWit := HD d484
private theorem h483_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F] h483 = true := checkHereWit_deadDesub_of (st' := h483_st) rfl d484_ok
private def h488_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T]] [T] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F]),(SF [2] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F])] 7)
private def d489_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d489_tl_ok : checkDesubChildren certSigmaS10Tbl h488_st A0 1 T 1 d489_tl = true := rfl
private def d490_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d490_tl_ok : checkDesubChildren certSigmaS10Tbl h488_st (A0.setS 1 0) 0 F 4 d490_tl = true := rfl
private def d491 : DesubTree := (DG 0 0)
private theorem d491_ok : checkDesubTree certSigmaS10Tbl h488_st ((A0.setS 1 0).setP 0 3) d491 = true := rfl
private def d490_l3 : List DesubTree := d491 :: d490_tl
private theorem d490_l3_ok : checkDesubChildren certSigmaS10Tbl h488_st (A0.setS 1 0) 0 F 3 d490_l3 = true := checkDesubChildren_cons_of d491_ok d490_tl_ok
private def d492 : DesubTree := (DG 0 0)
private theorem d492_ok : checkDesubTree certSigmaS10Tbl h488_st ((A0.setS 1 0).setP 0 2) d492 = true := rfl
private def d490_l2 : List DesubTree := d492 :: d490_l3
private theorem d490_l2_ok : checkDesubChildren certSigmaS10Tbl h488_st (A0.setS 1 0) 0 F 2 d490_l2 = true := checkDesubChildren_cons_of d492_ok d490_l3_ok
private def d493 : DesubTree := (DG 0 0)
private theorem d493_ok : checkDesubTree certSigmaS10Tbl h488_st ((A0.setS 1 0).setP 0 1) d493 = true := rfl
private def d490_l1 : List DesubTree := d493 :: d490_l2
private theorem d490_l1_ok : checkDesubChildren certSigmaS10Tbl h488_st (A0.setS 1 0) 0 F 1 d490_l1 = true := checkDesubChildren_cons_of d493_ok d490_l2_ok
private def d494 : DesubTree := (DG 0 0)
private theorem d494_ok : checkDesubTree certSigmaS10Tbl h488_st ((A0.setS 1 0).setP 0 0) d494 = true := rfl
private def d490_l0 : List DesubTree := d494 :: d490_l1
private theorem d490_l0_ok : checkDesubChildren certSigmaS10Tbl h488_st (A0.setS 1 0) 0 F 0 d490_l0 = true := checkDesubChildren_cons_of d494_ok d490_l1_ok
private def d490 : DesubTree := BP 0 d490_l0
private theorem d490_ok : checkDesubTree certSigmaS10Tbl h488_st (A0.setS 1 0) d490 = true := checkDesubTree_branchP_of rfl d490_l0_ok
private def d489_l0 : List DesubTree := d490 :: d489_tl
private theorem d489_l0_ok : checkDesubChildren certSigmaS10Tbl h488_st A0 1 T 0 d489_l0 = true := checkDesubChildren_cons_of d490_ok d489_tl_ok
private def d489 : DesubTree := BS 1 d489_l0
private theorem d489_ok : checkDesubTree certSigmaS10Tbl h488_st A0 d489 = true := checkDesubTree_branchS_of rfl d489_l0_ok
private def h488 : HereWit := HD d489
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F] h488 = true := checkHereWit_deadDesub_of (st' := h488_st) rfl d489_ok
private def h496 : HereWit := (DF 2)
private theorem h496_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,T,F,F] h496 = true := rfl
private def t497 : ShortTree := PF
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,T,F,F] t497 = true := rfl
private def h499_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [F,T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F]),(SF [2] [] [F,T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F])] 7)
private def d500_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d500_tl_ok : checkDesubChildren certSigmaS10Tbl h499_st A0 1 T 1 d500_tl = true := rfl
private def d501_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d501_tl_ok : checkDesubChildren certSigmaS10Tbl h499_st (A0.setS 1 0) 0 F 4 d501_tl = true := rfl
private def d502 : DesubTree := (DG 0 0)
private theorem d502_ok : checkDesubTree certSigmaS10Tbl h499_st ((A0.setS 1 0).setP 0 3) d502 = true := rfl
private def d501_l3 : List DesubTree := d502 :: d501_tl
private theorem d501_l3_ok : checkDesubChildren certSigmaS10Tbl h499_st (A0.setS 1 0) 0 F 3 d501_l3 = true := checkDesubChildren_cons_of d502_ok d501_tl_ok
private def d503 : DesubTree := (DG 0 0)
private theorem d503_ok : checkDesubTree certSigmaS10Tbl h499_st ((A0.setS 1 0).setP 0 2) d503 = true := rfl
private def d501_l2 : List DesubTree := d503 :: d501_l3
private theorem d501_l2_ok : checkDesubChildren certSigmaS10Tbl h499_st (A0.setS 1 0) 0 F 2 d501_l2 = true := checkDesubChildren_cons_of d503_ok d501_l3_ok
private def d504 : DesubTree := (DG 0 0)
private theorem d504_ok : checkDesubTree certSigmaS10Tbl h499_st ((A0.setS 1 0).setP 0 1) d504 = true := rfl
private def d501_l1 : List DesubTree := d504 :: d501_l2
private theorem d501_l1_ok : checkDesubChildren certSigmaS10Tbl h499_st (A0.setS 1 0) 0 F 1 d501_l1 = true := checkDesubChildren_cons_of d504_ok d501_l2_ok
private def d505 : DesubTree := (DG 0 0)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl h499_st ((A0.setS 1 0).setP 0 0) d505 = true := rfl
private def d501_l0 : List DesubTree := d505 :: d501_l1
private theorem d501_l0_ok : checkDesubChildren certSigmaS10Tbl h499_st (A0.setS 1 0) 0 F 0 d501_l0 = true := checkDesubChildren_cons_of d505_ok d501_l1_ok
private def d501 : DesubTree := BP 0 d501_l0
private theorem d501_ok : checkDesubTree certSigmaS10Tbl h499_st (A0.setS 1 0) d501 = true := checkDesubTree_branchP_of rfl d501_l0_ok
private def d500_l0 : List DesubTree := d501 :: d500_tl
private theorem d500_l0_ok : checkDesubChildren certSigmaS10Tbl h499_st A0 1 T 0 d500_l0 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d500 : DesubTree := BS 1 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS10Tbl h499_st A0 d500 = true := checkDesubTree_branchS_of rfl d500_l0_ok
private def h499 : HereWit := HD d500
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,T,F,F] h499 = true := checkHereWit_deadDesub_of (st' := h499_st) rfl d500_ok
private def h507_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T] [F,F,T,F,F,T,T,F,F]),(SF [2] [] [F,F,T,F,F,T,T,F,F,T] [F,F,T,F,F,T,T,F,F])] 7)
private def d508_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d508_tl_ok : checkDesubChildren certSigmaS10Tbl h507_st A0 1 T 1 d508_tl = true := rfl
private def d509_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d509_tl_ok : checkDesubChildren certSigmaS10Tbl h507_st (A0.setS 1 0) 0 F 4 d509_tl = true := rfl
private def d510 : DesubTree := (DG 0 0)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl h507_st ((A0.setS 1 0).setP 0 3) d510 = true := rfl
private def d509_l3 : List DesubTree := d510 :: d509_tl
private theorem d509_l3_ok : checkDesubChildren certSigmaS10Tbl h507_st (A0.setS 1 0) 0 F 3 d509_l3 = true := checkDesubChildren_cons_of d510_ok d509_tl_ok
private def d511 : DesubTree := (DG 0 0)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl h507_st ((A0.setS 1 0).setP 0 2) d511 = true := rfl
private def d509_l2 : List DesubTree := d511 :: d509_l3
private theorem d509_l2_ok : checkDesubChildren certSigmaS10Tbl h507_st (A0.setS 1 0) 0 F 2 d509_l2 = true := checkDesubChildren_cons_of d511_ok d509_l3_ok
private def d512 : DesubTree := (DG 0 0)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl h507_st ((A0.setS 1 0).setP 0 1) d512 = true := rfl
private def d509_l1 : List DesubTree := d512 :: d509_l2
private theorem d509_l1_ok : checkDesubChildren certSigmaS10Tbl h507_st (A0.setS 1 0) 0 F 1 d509_l1 = true := checkDesubChildren_cons_of d512_ok d509_l2_ok
private def d513 : DesubTree := (DG 0 0)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl h507_st ((A0.setS 1 0).setP 0 0) d513 = true := rfl
private def d509_l0 : List DesubTree := d513 :: d509_l1
private theorem d509_l0_ok : checkDesubChildren certSigmaS10Tbl h507_st (A0.setS 1 0) 0 F 0 d509_l0 = true := checkDesubChildren_cons_of d513_ok d509_l1_ok
private def d509 : DesubTree := BP 0 d509_l0
private theorem d509_ok : checkDesubTree certSigmaS10Tbl h507_st (A0.setS 1 0) d509 = true := checkDesubTree_branchP_of rfl d509_l0_ok
private def d508_l0 : List DesubTree := d509 :: d508_tl
private theorem d508_l0_ok : checkDesubChildren certSigmaS10Tbl h507_st A0 1 T 0 d508_l0 = true := checkDesubChildren_cons_of d509_ok d508_tl_ok
private def d508 : DesubTree := BS 1 d508_l0
private theorem d508_ok : checkDesubTree certSigmaS10Tbl h507_st A0 d508 = true := checkDesubTree_branchS_of rfl d508_l0_ok
private def h507 : HereWit := HD d508
private theorem h507_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,F,T,T,F,F] h507 = true := checkHereWit_deadDesub_of (st' := h507_st) rfl d508_ok
private def h515 : HereWit := (DF 2)
private theorem h515_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F,F,T,T,F,F] h515 = true := rfl
private def t516 : ShortTree := PF
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F,F,T,T,F,F] t516 = true := rfl
private def h518 : HereWit := (DF 2)
private theorem h518_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F,F,T,T,F,F] h518 = true := rfl
private def t519 : ShortTree := PF
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,F,F,T,T,F,F] t519 = true := rfl
private def h521_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,F,F,T,T,F,F])] 7)
private def d522_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d522_tl_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 1 T 1 d522_tl = true := rfl
private def d523_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d523_tl_ok : checkDesubChildren certSigmaS10Tbl h521_st (A0.setS 1 0) 0 F 4 d523_tl = true := rfl
private def d524 : DesubTree := (DG 0 0)
private theorem d524_ok : checkDesubTree certSigmaS10Tbl h521_st ((A0.setS 1 0).setP 0 3) d524 = true := rfl
private def d523_l3 : List DesubTree := d524 :: d523_tl
private theorem d523_l3_ok : checkDesubChildren certSigmaS10Tbl h521_st (A0.setS 1 0) 0 F 3 d523_l3 = true := checkDesubChildren_cons_of d524_ok d523_tl_ok
private def d525 : DesubTree := (DG 0 0)
private theorem d525_ok : checkDesubTree certSigmaS10Tbl h521_st ((A0.setS 1 0).setP 0 2) d525 = true := rfl
private def d523_l2 : List DesubTree := d525 :: d523_l3
private theorem d523_l2_ok : checkDesubChildren certSigmaS10Tbl h521_st (A0.setS 1 0) 0 F 2 d523_l2 = true := checkDesubChildren_cons_of d525_ok d523_l3_ok
private def d526 : DesubTree := (DG 0 0)
private theorem d526_ok : checkDesubTree certSigmaS10Tbl h521_st ((A0.setS 1 0).setP 0 1) d526 = true := rfl
private def d523_l1 : List DesubTree := d526 :: d523_l2
private theorem d523_l1_ok : checkDesubChildren certSigmaS10Tbl h521_st (A0.setS 1 0) 0 F 1 d523_l1 = true := checkDesubChildren_cons_of d526_ok d523_l2_ok
private def d527 : DesubTree := (DG 0 0)
private theorem d527_ok : checkDesubTree certSigmaS10Tbl h521_st ((A0.setS 1 0).setP 0 0) d527 = true := rfl
private def d523_l0 : List DesubTree := d527 :: d523_l1
private theorem d523_l0_ok : checkDesubChildren certSigmaS10Tbl h521_st (A0.setS 1 0) 0 F 0 d523_l0 = true := checkDesubChildren_cons_of d527_ok d523_l1_ok
private def d523 : DesubTree := BP 0 d523_l0
private theorem d523_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setS 1 0) d523 = true := checkDesubTree_branchP_of rfl d523_l0_ok
private def d522_l0 : List DesubTree := d523 :: d522_tl
private theorem d522_l0_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 1 T 0 d522_l0 = true := checkDesubChildren_cons_of d523_ok d522_tl_ok
private def d522 : DesubTree := BS 1 d522_l0
private theorem d522_ok : checkDesubTree certSigmaS10Tbl h521_st A0 d522 = true := checkDesubTree_branchS_of rfl d522_l0_ok
private def h521 : HereWit := HD d522
private theorem h521_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T,F,F,T,T,F,F] h521 = true := checkHereWit_deadDesub_of (st' := h521_st) rfl d522_ok
private def h529_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T,F,F,T] [F,F,T,T,F,F,T,F,F,T,T,F,F]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T,F,F,T] [F,F,T,T,F,F,T,F,F,T,T,F,F])] 7)
private def d530_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d530_tl_ok : checkDesubChildren certSigmaS10Tbl h529_st A0 1 T 1 d530_tl = true := rfl
private def d531_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d531_tl_ok : checkDesubChildren certSigmaS10Tbl h529_st (A0.setS 1 0) 0 F 4 d531_tl = true := rfl
private def d532 : DesubTree := (DG 0 0)
private theorem d532_ok : checkDesubTree certSigmaS10Tbl h529_st ((A0.setS 1 0).setP 0 3) d532 = true := rfl
private def d531_l3 : List DesubTree := d532 :: d531_tl
private theorem d531_l3_ok : checkDesubChildren certSigmaS10Tbl h529_st (A0.setS 1 0) 0 F 3 d531_l3 = true := checkDesubChildren_cons_of d532_ok d531_tl_ok
private def d533 : DesubTree := (DG 0 0)
private theorem d533_ok : checkDesubTree certSigmaS10Tbl h529_st ((A0.setS 1 0).setP 0 2) d533 = true := rfl
private def d531_l2 : List DesubTree := d533 :: d531_l3
private theorem d531_l2_ok : checkDesubChildren certSigmaS10Tbl h529_st (A0.setS 1 0) 0 F 2 d531_l2 = true := checkDesubChildren_cons_of d533_ok d531_l3_ok
private def d534 : DesubTree := (DG 0 0)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl h529_st ((A0.setS 1 0).setP 0 1) d534 = true := rfl
private def d531_l1 : List DesubTree := d534 :: d531_l2
private theorem d531_l1_ok : checkDesubChildren certSigmaS10Tbl h529_st (A0.setS 1 0) 0 F 1 d531_l1 = true := checkDesubChildren_cons_of d534_ok d531_l2_ok
private def d535 : DesubTree := (DG 0 0)
private theorem d535_ok : checkDesubTree certSigmaS10Tbl h529_st ((A0.setS 1 0).setP 0 0) d535 = true := rfl
private def d531_l0 : List DesubTree := d535 :: d531_l1
private theorem d531_l0_ok : checkDesubChildren certSigmaS10Tbl h529_st (A0.setS 1 0) 0 F 0 d531_l0 = true := checkDesubChildren_cons_of d535_ok d531_l1_ok
private def d531 : DesubTree := BP 0 d531_l0
private theorem d531_ok : checkDesubTree certSigmaS10Tbl h529_st (A0.setS 1 0) d531 = true := checkDesubTree_branchP_of rfl d531_l0_ok
private def d530_l0 : List DesubTree := d531 :: d530_tl
private theorem d530_l0_ok : checkDesubChildren certSigmaS10Tbl h529_st A0 1 T 0 d530_l0 = true := checkDesubChildren_cons_of d531_ok d530_tl_ok
private def d530 : DesubTree := BS 1 d530_l0
private theorem d530_ok : checkDesubTree certSigmaS10Tbl h529_st A0 d530 = true := checkDesubTree_branchS_of rfl d530_l0_ok
private def h529 : HereWit := HD d530
private theorem h529_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F,T,F,F,T,T,F,F] h529 = true := checkHereWit_deadDesub_of (st' := h529_st) rfl d530_ok
private def t528 : ShortTree := SL h529
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T,F,F,T,T,F,F] t528 = true := checkShortTree_leaf_of rfl h529_ok
private def t536 : ShortTree := PF
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T,F,F,T,T,F,F] t536 = true := rfl
private def t520 : ShortTree := SN (some h521) t528 t536
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,F,F,T,T,F,F] t520 = true := checkShortTree_node_of h521_ok t528_ok t536_ok
private def t517 : ShortTree := SN (some h518) t519 t520
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F,F,T,T,F,F] t517 = true := checkShortTree_node_of h518_ok t519_ok t520_ok
private def t514 : ShortTree := SN (some h515) t516 t517
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,F,T,T,F,F] t514 = true := checkShortTree_node_of h515_ok t516_ok t517_ok
private def t537 : ShortTree := PF
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,F,T,T,F,F] t537 = true := rfl
private def t506 : ShortTree := SN (some h507) t514 t537
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,T,F,F] t506 = true := checkShortTree_node_of h507_ok t514_ok t537_ok
private def h539_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F])] 7)
private def d540_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d540_tl_ok : checkDesubChildren certSigmaS10Tbl h539_st A0 1 T 1 d540_tl = true := rfl
private def d541_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d541_tl_ok : checkDesubChildren certSigmaS10Tbl h539_st (A0.setS 1 0) 0 F 4 d541_tl = true := rfl
private def d542 : DesubTree := (DG 0 0)
private theorem d542_ok : checkDesubTree certSigmaS10Tbl h539_st ((A0.setS 1 0).setP 0 3) d542 = true := rfl
private def d541_l3 : List DesubTree := d542 :: d541_tl
private theorem d541_l3_ok : checkDesubChildren certSigmaS10Tbl h539_st (A0.setS 1 0) 0 F 3 d541_l3 = true := checkDesubChildren_cons_of d542_ok d541_tl_ok
private def d543 : DesubTree := (DG 0 0)
private theorem d543_ok : checkDesubTree certSigmaS10Tbl h539_st ((A0.setS 1 0).setP 0 2) d543 = true := rfl
private def d541_l2 : List DesubTree := d543 :: d541_l3
private theorem d541_l2_ok : checkDesubChildren certSigmaS10Tbl h539_st (A0.setS 1 0) 0 F 2 d541_l2 = true := checkDesubChildren_cons_of d543_ok d541_l3_ok
private def d544 : DesubTree := (DG 0 0)
private theorem d544_ok : checkDesubTree certSigmaS10Tbl h539_st ((A0.setS 1 0).setP 0 1) d544 = true := rfl
private def d541_l1 : List DesubTree := d544 :: d541_l2
private theorem d541_l1_ok : checkDesubChildren certSigmaS10Tbl h539_st (A0.setS 1 0) 0 F 1 d541_l1 = true := checkDesubChildren_cons_of d544_ok d541_l2_ok
private def d545 : DesubTree := (DG 0 0)
private theorem d545_ok : checkDesubTree certSigmaS10Tbl h539_st ((A0.setS 1 0).setP 0 0) d545 = true := rfl
private def d541_l0 : List DesubTree := d545 :: d541_l1
private theorem d541_l0_ok : checkDesubChildren certSigmaS10Tbl h539_st (A0.setS 1 0) 0 F 0 d541_l0 = true := checkDesubChildren_cons_of d545_ok d541_l1_ok
private def d541 : DesubTree := BP 0 d541_l0
private theorem d541_ok : checkDesubTree certSigmaS10Tbl h539_st (A0.setS 1 0) d541 = true := checkDesubTree_branchP_of rfl d541_l0_ok
private def d540_l0 : List DesubTree := d541 :: d540_tl
private theorem d540_l0_ok : checkDesubChildren certSigmaS10Tbl h539_st A0 1 T 0 d540_l0 = true := checkDesubChildren_cons_of d541_ok d540_tl_ok
private def d540 : DesubTree := BS 1 d540_l0
private theorem d540_ok : checkDesubTree certSigmaS10Tbl h539_st A0 d540 = true := checkDesubTree_branchS_of rfl d540_l0_ok
private def h539 : HereWit := HD d540
private theorem h539_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T,T,F,F] h539 = true := checkHereWit_deadDesub_of (st' := h539_st) rfl d540_ok
private def h547 : HereWit := (DF 2)
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F,T,T,F,F] h547 = true := rfl
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,T,F,F,T,T,F,F] t548 = true := rfl
private def h550_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F])] 7)
private def d551_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d551_tl_ok : checkDesubChildren certSigmaS10Tbl h550_st A0 1 T 1 d551_tl = true := rfl
private def d552_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d552_tl_ok : checkDesubChildren certSigmaS10Tbl h550_st (A0.setS 1 0) 0 F 4 d552_tl = true := rfl
private def d553 : DesubTree := (DG 0 0)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl h550_st ((A0.setS 1 0).setP 0 3) d553 = true := rfl
private def d552_l3 : List DesubTree := d553 :: d552_tl
private theorem d552_l3_ok : checkDesubChildren certSigmaS10Tbl h550_st (A0.setS 1 0) 0 F 3 d552_l3 = true := checkDesubChildren_cons_of d553_ok d552_tl_ok
private def d554 : DesubTree := (DG 0 0)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl h550_st ((A0.setS 1 0).setP 0 2) d554 = true := rfl
private def d552_l2 : List DesubTree := d554 :: d552_l3
private theorem d552_l2_ok : checkDesubChildren certSigmaS10Tbl h550_st (A0.setS 1 0) 0 F 2 d552_l2 = true := checkDesubChildren_cons_of d554_ok d552_l3_ok
private def d555 : DesubTree := (DG 0 0)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl h550_st ((A0.setS 1 0).setP 0 1) d555 = true := rfl
private def d552_l1 : List DesubTree := d555 :: d552_l2
private theorem d552_l1_ok : checkDesubChildren certSigmaS10Tbl h550_st (A0.setS 1 0) 0 F 1 d552_l1 = true := checkDesubChildren_cons_of d555_ok d552_l2_ok
private def d556 : DesubTree := (DG 0 0)
private theorem d556_ok : checkDesubTree certSigmaS10Tbl h550_st ((A0.setS 1 0).setP 0 0) d556 = true := rfl
private def d552_l0 : List DesubTree := d556 :: d552_l1
private theorem d552_l0_ok : checkDesubChildren certSigmaS10Tbl h550_st (A0.setS 1 0) 0 F 0 d552_l0 = true := checkDesubChildren_cons_of d556_ok d552_l1_ok
private def d552 : DesubTree := BP 0 d552_l0
private theorem d552_ok : checkDesubTree certSigmaS10Tbl h550_st (A0.setS 1 0) d552 = true := checkDesubTree_branchP_of rfl d552_l0_ok
private def d551_l0 : List DesubTree := d552 :: d551_tl
private theorem d551_l0_ok : checkDesubChildren certSigmaS10Tbl h550_st A0 1 T 0 d551_l0 = true := checkDesubChildren_cons_of d552_ok d551_tl_ok
private def d551 : DesubTree := BS 1 d551_l0
private theorem d551_ok : checkDesubTree certSigmaS10Tbl h550_st A0 d551 = true := checkDesubTree_branchS_of rfl d551_l0_ok
private def h550 : HereWit := HD d551
private theorem h550_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,T,T,F,F,T,T,F,F] h550 = true := checkHereWit_deadDesub_of (st' := h550_st) rfl d551_ok
private def h558_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T,T,F,F])] 7)
private def d559_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d559_tl_ok : checkDesubChildren certSigmaS10Tbl h558_st A0 1 T 1 d559_tl = true := rfl
private def d560_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d560_tl_ok : checkDesubChildren certSigmaS10Tbl h558_st (A0.setS 1 0) 0 F 4 d560_tl = true := rfl
private def d561 : DesubTree := (DG 0 0)
private theorem d561_ok : checkDesubTree certSigmaS10Tbl h558_st ((A0.setS 1 0).setP 0 3) d561 = true := rfl
private def d560_l3 : List DesubTree := d561 :: d560_tl
private theorem d560_l3_ok : checkDesubChildren certSigmaS10Tbl h558_st (A0.setS 1 0) 0 F 3 d560_l3 = true := checkDesubChildren_cons_of d561_ok d560_tl_ok
private def d562 : DesubTree := (DG 0 0)
private theorem d562_ok : checkDesubTree certSigmaS10Tbl h558_st ((A0.setS 1 0).setP 0 2) d562 = true := rfl
private def d560_l2 : List DesubTree := d562 :: d560_l3
private theorem d560_l2_ok : checkDesubChildren certSigmaS10Tbl h558_st (A0.setS 1 0) 0 F 2 d560_l2 = true := checkDesubChildren_cons_of d562_ok d560_l3_ok
private def d563 : DesubTree := (DG 0 0)
private theorem d563_ok : checkDesubTree certSigmaS10Tbl h558_st ((A0.setS 1 0).setP 0 1) d563 = true := rfl
private def d560_l1 : List DesubTree := d563 :: d560_l2
private theorem d560_l1_ok : checkDesubChildren certSigmaS10Tbl h558_st (A0.setS 1 0) 0 F 1 d560_l1 = true := checkDesubChildren_cons_of d563_ok d560_l2_ok
private def d564 : DesubTree := (DG 0 0)
private theorem d564_ok : checkDesubTree certSigmaS10Tbl h558_st ((A0.setS 1 0).setP 0 0) d564 = true := rfl
private def d560_l0 : List DesubTree := d564 :: d560_l1
private theorem d560_l0_ok : checkDesubChildren certSigmaS10Tbl h558_st (A0.setS 1 0) 0 F 0 d560_l0 = true := checkDesubChildren_cons_of d564_ok d560_l1_ok
private def d560 : DesubTree := BP 0 d560_l0
private theorem d560_ok : checkDesubTree certSigmaS10Tbl h558_st (A0.setS 1 0) d560 = true := checkDesubTree_branchP_of rfl d560_l0_ok
private def d559_l0 : List DesubTree := d560 :: d559_tl
private theorem d559_l0_ok : checkDesubChildren certSigmaS10Tbl h558_st A0 1 T 0 d559_l0 = true := checkDesubChildren_cons_of d560_ok d559_tl_ok
private def d559 : DesubTree := BS 1 d559_l0
private theorem d559_ok : checkDesubTree certSigmaS10Tbl h558_st A0 d559 = true := checkDesubTree_branchS_of rfl d559_l0_ok
private def h558 : HereWit := HD d559
private theorem h558_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,T,T,F,F,T,T,F,F] h558 = true := checkHereWit_deadDesub_of (st' := h558_st) rfl d559_ok
private def t565 : ShortTree := (SL (DF 2))
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,T,T,F,F,T,T,F,F] t565 = true := rfl
private def t566 : ShortTree := PF
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,T,T,F,F,T,T,F,F] t566 = true := rfl
private def t557 : ShortTree := SN (some h558) t565 t566
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,T,T,F,F,T,T,F,F] t557 = true := checkShortTree_node_of h558_ok t565_ok t566_ok
private def t567 : ShortTree := PF
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,T,T,F,F,T,T,F,F] t567 = true := rfl
private def t549 : ShortTree := SN (some h550) t557 t567
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,T,F,F,T,T,F,F] t549 = true := checkShortTree_node_of h550_ok t557_ok t567_ok
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T,T,F,F] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t568 : ShortTree := PF
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T,T,F,F] t568 = true := rfl
private def t538 : ShortTree := SN (some h539) t546 t568
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,T,F,F] t538 = true := checkShortTree_node_of h539_ok t546_ok t568_ok
private def t498 : ShortTree := SN (some h499) t506 t538
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,T,F,F] t498 = true := checkShortTree_node_of h499_ok t506_ok t538_ok
private def t495 : ShortTree := SN (some h496) t497 t498
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,T,F,F] t495 = true := checkShortTree_node_of h496_ok t497_ok t498_ok
private def h570 : HereWit := (HD (BP 1 [(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h570_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,T,T,F,F] h570 = true := rfl
private def h572 : HereWit := (HD (BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h572_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,T,T,F,F] h572 = true := rfl
private def h574 : HereWit := (DF 2)
private theorem h574_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F,T,T,F,F] h574 = true := rfl
private def t575 : ShortTree := PF
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F,T,T,F,F] t575 = true := rfl
private def h577 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8)]))
private theorem h577_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F,T,T,F,F] h577 = true := rfl
private def t578 : ShortTree := (SN (some (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DL 0),(DL 0)]),(DR 8),(DR 8)]))) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,F,T,T,F,F] t578 = true := rfl
private def h580 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)]))
private theorem h580_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T,F,T,T,F,F] h580 = true := rfl
private def h582 : HereWit := (DF 2)
private theorem h582_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F,T,F,T,T,F,F] h582 = true := rfl
private def t583 : ShortTree := PF
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,T,F,F,T,F,T,T,F,F] t583 = true := rfl
private def t584 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)])))
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,T,F,F,T,F,T,T,F,F] t584 = true := rfl
private def t581 : ShortTree := SN (some h582) t583 t584
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T,F,T,T,F,F] t581 = true := checkShortTree_node_of h582_ok t583_ok t584_ok
private def t585 : ShortTree := PF
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T,F,T,T,F,F] t585 = true := rfl
private def t579 : ShortTree := SN (some h580) t581 t585
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,F,T,T,F,F] t579 = true := checkShortTree_node_of h580_ok t581_ok t585_ok
private def t576 : ShortTree := SN (some h577) t578 t579
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F,T,T,F,F] t576 = true := checkShortTree_node_of h577_ok t578_ok t579_ok
private def t573 : ShortTree := SN (some h574) t575 t576
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,T,T,F,F] t573 = true := checkShortTree_node_of h574_ok t575_ok t576_ok
private def t586 : ShortTree := PF
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,T,T,F,F] t586 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t586
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,T,T,F,F] t571 = true := checkShortTree_node_of h572_ok t573_ok t586_ok
private def t587 : ShortTree := PF
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,T,T,F,F] t587 = true := rfl
private def t569 : ShortTree := SN (some h570) t571 t587
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,T,F,F] t569 = true := checkShortTree_node_of h570_ok t571_ok t587_ok
private def t487 : ShortTree := SN (some h488) t495 t569
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F] t487 = true := checkShortTree_node_of h488_ok t495_ok t569_ok
private def t588 : ShortTree := PF
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F] t588 = true := rfl
private def t482 : ShortTree := SN (some h483) t487 t588
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F] t482 = true := checkShortTree_node_of h483_ok t487_ok t588_ok
private def t452 : ShortTree := SN (some h453) t454 t482
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F] t452 = true := checkShortTree_node_of h453_ok t454_ok t482_ok
private def t449 : ShortTree := SN (some h450) t451 t452
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F] t449 = true := checkShortTree_node_of h450_ok t451_ok t452_ok
private def h590 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h590_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F] h590 = true := rfl
private def h592 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h592_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F] h592 = true := rfl
private def h594 : HereWit := (DF 2)
private theorem h594_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F] h594 = true := rfl
private def t595 : ShortTree := PF
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F] t595 = true := rfl
private def h597 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h597_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F] h597 = true := rfl
private def h599 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h599_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,F,T,F] h599 = true := rfl
private def h601 : HereWit := (DF 2)
private theorem h601_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F,F,T,F] h601 = true := rfl
private def t602 : ShortTree := PF
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F,F,T,F] t602 = true := rfl
private def h604 : HereWit := (DF 2)
private theorem h604_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F,F,T,F] h604 = true := rfl
private def t605 : ShortTree := PF
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,F,F,T,F] t605 = true := rfl
private def h607 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h607_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T,F,F,T,F] h607 = true := rfl
private def h609 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h609_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F,T,F,F,T,F] h609 = true := rfl
private def h611 : HereWit := (DF 2)
private theorem h611_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,T,F,F,T,F,F,T,F] h611 = true := rfl
private def t612 : ShortTree := PF
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,T,F,F,T,F,F,T,F] t612 = true := rfl
private def t613 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)])))
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,T,F,F,T,F,F,T,F] t613 = true := rfl
private def t610 : ShortTree := SN (some h611) t612 t613
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,T,F,F,T,F,F,T,F] t610 = true := checkShortTree_node_of h611_ok t612_ok t613_ok
private def t614 : ShortTree := PF
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,T,F,F,T,F,F,T,F] t614 = true := rfl
private def t608 : ShortTree := SN (some h609) t610 t614
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T,F,F,T,F] t608 = true := checkShortTree_node_of h609_ok t610_ok t614_ok
private def t615 : ShortTree := PF
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T,F,F,T,F] t615 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t615
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,F,F,T,F] t606 = true := checkShortTree_node_of h607_ok t608_ok t615_ok
private def t603 : ShortTree := SN (some h604) t605 t606
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F,F,T,F] t603 = true := checkShortTree_node_of h604_ok t605_ok t606_ok
private def t600 : ShortTree := SN (some h601) t602 t603
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,F,T,F] t600 = true := checkShortTree_node_of h601_ok t602_ok t603_ok
private def t616 : ShortTree := PF
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,F,T,F] t616 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t616
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t616_ok
private def h618 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h618_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T,F] h618 = true := rfl
private def h620 : HereWit := (DF 2)
private theorem h620_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F,T,F] h620 = true := rfl
private def t621 : ShortTree := (PR 2 2)
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,T,F,F,T,F] t621 = true := rfl
private def h623 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,T,T,F,F,T,F] h623 = true := rfl
private def h625 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h625_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,T,T,F,F,T,F] h625 = true := rfl
private def h627 : HereWit := (DF 2)
private theorem h627_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F,T,T,F,F,T,F] h627 = true := rfl
private def t628 : ShortTree := PF
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F,T,T,F,F,T,F] t628 = true := rfl
private def h630 : HereWit := (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h630_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F,T,T,F,F,T,F] h630 = true := rfl
private def t631 : ShortTree := (SL (HD (BS 1 [(DL 8),(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 3),(DL 3)])))
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,F,T,T,F,F,T,F] t631 = true := rfl
private def t632 : ShortTree := PF
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,F,T,T,F,F,T,F] t632 = true := rfl
private def t629 : ShortTree := SN (some h630) t631 t632
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F,T,T,F,F,T,F] t629 = true := checkShortTree_node_of h630_ok t631_ok t632_ok
private def t626 : ShortTree := SN (some h627) t628 t629
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,T,T,F,F,T,F] t626 = true := checkShortTree_node_of h627_ok t628_ok t629_ok
private def t633 : ShortTree := PF
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,T,T,F,F,T,F] t633 = true := rfl
private def t624 : ShortTree := SN (some h625) t626 t633
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,T,T,F,F,T,F] t624 = true := checkShortTree_node_of h625_ok t626_ok t633_ok
private def t634 : ShortTree := PF
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,T,T,F,F,T,F] t634 = true := rfl
private def t622 : ShortTree := SN (some h623) t624 t634
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,T,F,F,T,F] t622 = true := checkShortTree_node_of h623_ok t624_ok t634_ok
private def t619 : ShortTree := SN (some h620) t621 t622
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T,F] t619 = true := checkShortTree_node_of h620_ok t621_ok t622_ok
private def t635 : ShortTree := PF
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T,F] t635 = true := rfl
private def t617 : ShortTree := SN (some h618) t619 t635
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,F] t617 = true := checkShortTree_node_of h618_ok t619_ok t635_ok
private def t596 : ShortTree := SN (some h597) t598 t617
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F] t596 = true := checkShortTree_node_of h597_ok t598_ok t617_ok
private def t593 : ShortTree := SN (some h594) t595 t596
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F] t593 = true := checkShortTree_node_of h594_ok t595_ok t596_ok
private def t636 : ShortTree := PF
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F] t636 = true := rfl
private def t591 : ShortTree := SN (some h592) t593 t636
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F] t591 = true := checkShortTree_node_of h592_ok t593_ok t636_ok
private def t637 : ShortTree := (PR 2 2)
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F] t637 = true := rfl
private def t589 : ShortTree := SN (some h590) t591 t637
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F] t589 = true := checkShortTree_node_of h590_ok t591_ok t637_ok
private def t447 : ShortTree := SN (some h448) t449 t589
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F] t447 = true := checkShortTree_node_of h448_ok t449_ok t589_ok
private def h639 : HereWit := (HS (SW 3629 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h639_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T] h639 = true := rfl
private def h641 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h641_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T] h641 = true := rfl
private def h643 : HereWit := (DF 2)
private theorem h643_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T] h643 = true := rfl
private def t644 : ShortTree := PF
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T] t644 = true := rfl
private def h646 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h646_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T] h646 = true := rfl
private def h648 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h648_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,F,T] h648 = true := rfl
private def h650 : HereWit := (DF 2)
private theorem h650_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F,F,T] h650 = true := rfl
private def t651 : ShortTree := PF
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F,F,T] t651 = true := rfl
private def h653 : HereWit := (DF 2)
private theorem h653_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F,F,T] h653 = true := rfl
private def t654 : ShortTree := PF
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,F,F,T] t654 = true := rfl
private def h656 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h656_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T,F,F,T] h656 = true := rfl
private def h658 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h658_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F,T,F,F,T] h658 = true := rfl
private def t659 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HS (SW 3099 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])))))
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,T,F,F,T,F,F,T] t659 = true := rfl
private def t660 : ShortTree := PF
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,T,F,F,T,F,F,T] t660 = true := rfl
private def t657 : ShortTree := SN (some h658) t659 t660
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T,F,F,T] t657 = true := checkShortTree_node_of h658_ok t659_ok t660_ok
private def t661 : ShortTree := PF
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T,F,F,T] t661 = true := rfl
private def t655 : ShortTree := SN (some h656) t657 t661
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,F,F,T] t655 = true := checkShortTree_node_of h656_ok t657_ok t661_ok
private def t652 : ShortTree := SN (some h653) t654 t655
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F,F,T] t652 = true := checkShortTree_node_of h653_ok t654_ok t655_ok
private def t649 : ShortTree := SN (some h650) t651 t652
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,F,T] t649 = true := checkShortTree_node_of h650_ok t651_ok t652_ok
private def t662 : ShortTree := PF
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,F,T] t662 = true := rfl
private def t647 : ShortTree := SN (some h648) t649 t662
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T] t647 = true := checkShortTree_node_of h648_ok t649_ok t662_ok
private def h664 : HereWit := (HS (SW 3100 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h664_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T] h664 = true := rfl
private def h666 : HereWit := (DF 2)
private theorem h666_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F,T] h666 = true := rfl
private def t667 : ShortTree := (PR 2 2)
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,T,F,F,T] t667 = true := rfl
private def h669 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h669_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,T,T,F,F,T] h669 = true := rfl
private def h671 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h671_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,T,T,F,F,T] h671 = true := rfl
private def h673 : HereWit := (DF 2)
private theorem h673_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F,T,T,F,F,T] h673 = true := rfl
private def t674 : ShortTree := PF
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F,T,T,F,F,T] t674 = true := rfl
private def h676 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h676_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F,T,T,F,F,T] h676 = true := rfl
private def h678 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]))
private theorem h678_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,F,T,F,T,T,F,F,T] h678 = true := rfl
private def t679 : ShortTree := (SL (DF 2))
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,F,T,F,T,T,F,F,T] t679 = true := rfl
private def t680 : ShortTree := PF
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,F,T,F,T,T,F,F,T] t680 = true := rfl
private def t677 : ShortTree := SN (some h678) t679 t680
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,F,T,T,F,F,T] t677 = true := checkShortTree_node_of h678_ok t679_ok t680_ok
private def t681 : ShortTree := (SN (some (HS (SW 3101 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (SL (DF 2)) PF)
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,F,T,T,F,F,T] t681 = true := rfl
private def t675 : ShortTree := SN (some h676) t677 t681
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F,T,T,F,F,T] t675 = true := checkShortTree_node_of h676_ok t677_ok t681_ok
private def t672 : ShortTree := SN (some h673) t674 t675
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,T,T,F,F,T] t672 = true := checkShortTree_node_of h673_ok t674_ok t675_ok
private def t682 : ShortTree := PF
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,T,T,F,F,T] t682 = true := rfl
private def t670 : ShortTree := SN (some h671) t672 t682
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,T,T,F,F,T] t670 = true := checkShortTree_node_of h671_ok t672_ok t682_ok
private def t683 : ShortTree := PF
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,T,T,F,F,T] t683 = true := rfl
private def t668 : ShortTree := SN (some h669) t670 t683
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,T,F,F,T] t668 = true := checkShortTree_node_of h669_ok t670_ok t683_ok
private def t665 : ShortTree := SN (some h666) t667 t668
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T] t665 = true := checkShortTree_node_of h666_ok t667_ok t668_ok
private def t684 : ShortTree := PF
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T] t684 = true := rfl
private def t663 : ShortTree := SN (some h664) t665 t684
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T] t663 = true := checkShortTree_node_of h664_ok t665_ok t684_ok
private def t645 : ShortTree := SN (some h646) t647 t663
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T] t645 = true := checkShortTree_node_of h646_ok t647_ok t663_ok
private def t642 : ShortTree := SN (some h643) t644 t645
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T] t642 = true := checkShortTree_node_of h643_ok t644_ok t645_ok
private def h686_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T,T]] [T] []),(SF [1] [] [F,T,F,T,T] [F,T,F,T]),(SF [2] [] [F,T,F,T,T] [F,T,F,T])] 7)
private def d687_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d687_tl_ok : checkDesubChildren certSigmaS10Tbl h686_st A0 1 T 1 d687_tl = true := rfl
private def d688_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d688_tl_ok : checkDesubChildren certSigmaS10Tbl h686_st (A0.setS 1 0) 0 F 4 d688_tl = true := rfl
private def d689 : DesubTree := (DG 0 0)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl h686_st ((A0.setS 1 0).setP 0 3) d689 = true := rfl
private def d688_l3 : List DesubTree := d689 :: d688_tl
private theorem d688_l3_ok : checkDesubChildren certSigmaS10Tbl h686_st (A0.setS 1 0) 0 F 3 d688_l3 = true := checkDesubChildren_cons_of d689_ok d688_tl_ok
private def d690 : DesubTree := (DG 0 0)
private theorem d690_ok : checkDesubTree certSigmaS10Tbl h686_st ((A0.setS 1 0).setP 0 2) d690 = true := rfl
private def d688_l2 : List DesubTree := d690 :: d688_l3
private theorem d688_l2_ok : checkDesubChildren certSigmaS10Tbl h686_st (A0.setS 1 0) 0 F 2 d688_l2 = true := checkDesubChildren_cons_of d690_ok d688_l3_ok
private def d691 : DesubTree := (DG 0 0)
private theorem d691_ok : checkDesubTree certSigmaS10Tbl h686_st ((A0.setS 1 0).setP 0 1) d691 = true := rfl
private def d688_l1 : List DesubTree := d691 :: d688_l2
private theorem d688_l1_ok : checkDesubChildren certSigmaS10Tbl h686_st (A0.setS 1 0) 0 F 1 d688_l1 = true := checkDesubChildren_cons_of d691_ok d688_l2_ok
private def d692 : DesubTree := (DG 0 0)
private theorem d692_ok : checkDesubTree certSigmaS10Tbl h686_st ((A0.setS 1 0).setP 0 0) d692 = true := rfl
private def d688_l0 : List DesubTree := d692 :: d688_l1
private theorem d688_l0_ok : checkDesubChildren certSigmaS10Tbl h686_st (A0.setS 1 0) 0 F 0 d688_l0 = true := checkDesubChildren_cons_of d692_ok d688_l1_ok
private def d688 : DesubTree := BP 0 d688_l0
private theorem d688_ok : checkDesubTree certSigmaS10Tbl h686_st (A0.setS 1 0) d688 = true := checkDesubTree_branchP_of rfl d688_l0_ok
private def d687_l0 : List DesubTree := d688 :: d687_tl
private theorem d687_l0_ok : checkDesubChildren certSigmaS10Tbl h686_st A0 1 T 0 d687_l0 = true := checkDesubChildren_cons_of d688_ok d687_tl_ok
private def d687 : DesubTree := BS 1 d687_l0
private theorem d687_ok : checkDesubTree certSigmaS10Tbl h686_st A0 d687 = true := checkDesubTree_branchS_of rfl d687_l0_ok
private def h686 : HereWit := HD d687
private theorem h686_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,T] h686 = true := checkHereWit_deadDesub_of (st' := h686_st) rfl d687_ok
private def h694_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T]] [T] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T]),(SF [2] [] [F,F,T,F,T,T] [F,F,T,F,T])] 7)
private def d695_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d695_tl_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 1 T 1 d695_tl = true := rfl
private def d696_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d696_tl_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setS 1 0) 0 F 4 d696_tl = true := rfl
private def d697 : DesubTree := (DG 0 0)
private theorem d697_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setS 1 0).setP 0 3) d697 = true := rfl
private def d696_l3 : List DesubTree := d697 :: d696_tl
private theorem d696_l3_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setS 1 0) 0 F 3 d696_l3 = true := checkDesubChildren_cons_of d697_ok d696_tl_ok
private def d698 : DesubTree := (DG 0 0)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setS 1 0).setP 0 2) d698 = true := rfl
private def d696_l2 : List DesubTree := d698 :: d696_l3
private theorem d696_l2_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setS 1 0) 0 F 2 d696_l2 = true := checkDesubChildren_cons_of d698_ok d696_l3_ok
private def d699 : DesubTree := (DG 0 0)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setS 1 0).setP 0 1) d699 = true := rfl
private def d696_l1 : List DesubTree := d699 :: d696_l2
private theorem d696_l1_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setS 1 0) 0 F 1 d696_l1 = true := checkDesubChildren_cons_of d699_ok d696_l2_ok
private def d700 : DesubTree := (DG 0 0)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setS 1 0).setP 0 0) d700 = true := rfl
private def d696_l0 : List DesubTree := d700 :: d696_l1
private theorem d696_l0_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setS 1 0) 0 F 0 d696_l0 = true := checkDesubChildren_cons_of d700_ok d696_l1_ok
private def d696 : DesubTree := BP 0 d696_l0
private theorem d696_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setS 1 0) d696 = true := checkDesubTree_branchP_of rfl d696_l0_ok
private def d695_l0 : List DesubTree := d696 :: d695_tl
private theorem d695_l0_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 1 T 0 d695_l0 = true := checkDesubChildren_cons_of d696_ok d695_tl_ok
private def d695 : DesubTree := BS 1 d695_l0
private theorem d695_ok : checkDesubTree certSigmaS10Tbl h694_st A0 d695 = true := checkDesubTree_branchS_of rfl d695_l0_ok
private def h694 : HereWit := HD d695
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,T] h694 = true := checkHereWit_deadDesub_of (st' := h694_st) rfl d695_ok
private def h702 : HereWit := (DF 2)
private theorem h702_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F,T] h702 = true := rfl
private def t703 : ShortTree := PF
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F,T] t703 = true := rfl
private def h705_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T]),(SF [2] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T])] 7)
private def d706_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d706_tl_ok : checkDesubChildren certSigmaS10Tbl h705_st A0 1 T 1 d706_tl = true := rfl
private def d707_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d707_tl_ok : checkDesubChildren certSigmaS10Tbl h705_st (A0.setS 1 0) 0 F 4 d707_tl = true := rfl
private def d708 : DesubTree := (DG 0 0)
private theorem d708_ok : checkDesubTree certSigmaS10Tbl h705_st ((A0.setS 1 0).setP 0 3) d708 = true := rfl
private def d707_l3 : List DesubTree := d708 :: d707_tl
private theorem d707_l3_ok : checkDesubChildren certSigmaS10Tbl h705_st (A0.setS 1 0) 0 F 3 d707_l3 = true := checkDesubChildren_cons_of d708_ok d707_tl_ok
private def d709 : DesubTree := (DG 0 0)
private theorem d709_ok : checkDesubTree certSigmaS10Tbl h705_st ((A0.setS 1 0).setP 0 2) d709 = true := rfl
private def d707_l2 : List DesubTree := d709 :: d707_l3
private theorem d707_l2_ok : checkDesubChildren certSigmaS10Tbl h705_st (A0.setS 1 0) 0 F 2 d707_l2 = true := checkDesubChildren_cons_of d709_ok d707_l3_ok
private def d710 : DesubTree := (DG 0 0)
private theorem d710_ok : checkDesubTree certSigmaS10Tbl h705_st ((A0.setS 1 0).setP 0 1) d710 = true := rfl
private def d707_l1 : List DesubTree := d710 :: d707_l2
private theorem d707_l1_ok : checkDesubChildren certSigmaS10Tbl h705_st (A0.setS 1 0) 0 F 1 d707_l1 = true := checkDesubChildren_cons_of d710_ok d707_l2_ok
private def d711 : DesubTree := (DG 0 0)
private theorem d711_ok : checkDesubTree certSigmaS10Tbl h705_st ((A0.setS 1 0).setP 0 0) d711 = true := rfl
private def d707_l0 : List DesubTree := d711 :: d707_l1
private theorem d707_l0_ok : checkDesubChildren certSigmaS10Tbl h705_st (A0.setS 1 0) 0 F 0 d707_l0 = true := checkDesubChildren_cons_of d711_ok d707_l1_ok
private def d707 : DesubTree := BP 0 d707_l0
private theorem d707_ok : checkDesubTree certSigmaS10Tbl h705_st (A0.setS 1 0) d707 = true := checkDesubTree_branchP_of rfl d707_l0_ok
private def d706_l0 : List DesubTree := d707 :: d706_tl
private theorem d706_l0_ok : checkDesubChildren certSigmaS10Tbl h705_st A0 1 T 0 d706_l0 = true := checkDesubChildren_cons_of d707_ok d706_tl_ok
private def d706 : DesubTree := BS 1 d706_l0
private theorem d706_ok : checkDesubTree certSigmaS10Tbl h705_st A0 d706 = true := checkDesubTree_branchS_of rfl d706_l0_ok
private def h705 : HereWit := HD d706
private theorem h705_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F,T] h705 = true := checkHereWit_deadDesub_of (st' := h705_st) rfl d706_ok
private def h713_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T]),(SF [2] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T])] 7)
private def d714_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d714_tl_ok : checkDesubChildren certSigmaS10Tbl h713_st A0 1 T 1 d714_tl = true := rfl
private def d715_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d715_tl_ok : checkDesubChildren certSigmaS10Tbl h713_st (A0.setS 1 0) 0 F 4 d715_tl = true := rfl
private def d716 : DesubTree := (DG 0 0)
private theorem d716_ok : checkDesubTree certSigmaS10Tbl h713_st ((A0.setS 1 0).setP 0 3) d716 = true := rfl
private def d715_l3 : List DesubTree := d716 :: d715_tl
private theorem d715_l3_ok : checkDesubChildren certSigmaS10Tbl h713_st (A0.setS 1 0) 0 F 3 d715_l3 = true := checkDesubChildren_cons_of d716_ok d715_tl_ok
private def d717 : DesubTree := (DG 0 0)
private theorem d717_ok : checkDesubTree certSigmaS10Tbl h713_st ((A0.setS 1 0).setP 0 2) d717 = true := rfl
private def d715_l2 : List DesubTree := d717 :: d715_l3
private theorem d715_l2_ok : checkDesubChildren certSigmaS10Tbl h713_st (A0.setS 1 0) 0 F 2 d715_l2 = true := checkDesubChildren_cons_of d717_ok d715_l3_ok
private def d718 : DesubTree := (DG 0 0)
private theorem d718_ok : checkDesubTree certSigmaS10Tbl h713_st ((A0.setS 1 0).setP 0 1) d718 = true := rfl
private def d715_l1 : List DesubTree := d718 :: d715_l2
private theorem d715_l1_ok : checkDesubChildren certSigmaS10Tbl h713_st (A0.setS 1 0) 0 F 1 d715_l1 = true := checkDesubChildren_cons_of d718_ok d715_l2_ok
private def d719 : DesubTree := (DG 0 0)
private theorem d719_ok : checkDesubTree certSigmaS10Tbl h713_st ((A0.setS 1 0).setP 0 0) d719 = true := rfl
private def d715_l0 : List DesubTree := d719 :: d715_l1
private theorem d715_l0_ok : checkDesubChildren certSigmaS10Tbl h713_st (A0.setS 1 0) 0 F 0 d715_l0 = true := checkDesubChildren_cons_of d719_ok d715_l1_ok
private def d715 : DesubTree := BP 0 d715_l0
private theorem d715_ok : checkDesubTree certSigmaS10Tbl h713_st (A0.setS 1 0) d715 = true := checkDesubTree_branchP_of rfl d715_l0_ok
private def d714_l0 : List DesubTree := d715 :: d714_tl
private theorem d714_l0_ok : checkDesubChildren certSigmaS10Tbl h713_st A0 1 T 0 d714_l0 = true := checkDesubChildren_cons_of d715_ok d714_tl_ok
private def d714 : DesubTree := BS 1 d714_l0
private theorem d714_ok : checkDesubTree certSigmaS10Tbl h713_st A0 d714 = true := checkDesubTree_branchS_of rfl d714_l0_ok
private def h713 : HereWit := HD d714
private theorem h713_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,F,T,F,T] h713 = true := checkHereWit_deadDesub_of (st' := h713_st) rfl d714_ok
private def h721 : HereWit := (DF 2)
private theorem h721_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F,F,T,F,T] h721 = true := rfl
private def t722 : ShortTree := PF
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F,F,T,F,T] t722 = true := rfl
private def h724 : HereWit := (DF 2)
private theorem h724_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F,F,T,F,T] h724 = true := rfl
private def t725 : ShortTree := PF
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,F,F,T,F,T] t725 = true := rfl
private def h727_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T])] 7)
private def d728_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d728_tl_ok : checkDesubChildren certSigmaS10Tbl h727_st A0 1 T 1 d728_tl = true := rfl
private def d729_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d729_tl_ok : checkDesubChildren certSigmaS10Tbl h727_st (A0.setS 1 0) 0 F 4 d729_tl = true := rfl
private def d730 : DesubTree := (DG 0 0)
private theorem d730_ok : checkDesubTree certSigmaS10Tbl h727_st ((A0.setS 1 0).setP 0 3) d730 = true := rfl
private def d729_l3 : List DesubTree := d730 :: d729_tl
private theorem d729_l3_ok : checkDesubChildren certSigmaS10Tbl h727_st (A0.setS 1 0) 0 F 3 d729_l3 = true := checkDesubChildren_cons_of d730_ok d729_tl_ok
private def d731 : DesubTree := (DG 0 0)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl h727_st ((A0.setS 1 0).setP 0 2) d731 = true := rfl
private def d729_l2 : List DesubTree := d731 :: d729_l3
private theorem d729_l2_ok : checkDesubChildren certSigmaS10Tbl h727_st (A0.setS 1 0) 0 F 2 d729_l2 = true := checkDesubChildren_cons_of d731_ok d729_l3_ok
private def d732 : DesubTree := (DG 0 0)
private theorem d732_ok : checkDesubTree certSigmaS10Tbl h727_st ((A0.setS 1 0).setP 0 1) d732 = true := rfl
private def d729_l1 : List DesubTree := d732 :: d729_l2
private theorem d729_l1_ok : checkDesubChildren certSigmaS10Tbl h727_st (A0.setS 1 0) 0 F 1 d729_l1 = true := checkDesubChildren_cons_of d732_ok d729_l2_ok
private def d733 : DesubTree := (DG 0 0)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl h727_st ((A0.setS 1 0).setP 0 0) d733 = true := rfl
private def d729_l0 : List DesubTree := d733 :: d729_l1
private theorem d729_l0_ok : checkDesubChildren certSigmaS10Tbl h727_st (A0.setS 1 0) 0 F 0 d729_l0 = true := checkDesubChildren_cons_of d733_ok d729_l1_ok
private def d729 : DesubTree := BP 0 d729_l0
private theorem d729_ok : checkDesubTree certSigmaS10Tbl h727_st (A0.setS 1 0) d729 = true := checkDesubTree_branchP_of rfl d729_l0_ok
private def d728_l0 : List DesubTree := d729 :: d728_tl
private theorem d728_l0_ok : checkDesubChildren certSigmaS10Tbl h727_st A0 1 T 0 d728_l0 = true := checkDesubChildren_cons_of d729_ok d728_tl_ok
private def d728 : DesubTree := BS 1 d728_l0
private theorem d728_ok : checkDesubTree certSigmaS10Tbl h727_st A0 d728 = true := checkDesubTree_branchS_of rfl d728_l0_ok
private def h727 : HereWit := HD d728
private theorem h727_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T,F,F,T,F,T] h727 = true := checkHereWit_deadDesub_of (st' := h727_st) rfl d728_ok
private def h735_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [F,F,T,T,F,F,T,F,F,T,F,T])] 7)
private def d736_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d736_tl_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 1 d736_tl = true := rfl
private def d737_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d737_tl_ok : checkDesubChildren certSigmaS10Tbl h735_st (A0.setS 1 0) 0 F 4 d737_tl = true := rfl
private def d738 : DesubTree := (DG 0 0)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl h735_st ((A0.setS 1 0).setP 0 3) d738 = true := rfl
private def d737_l3 : List DesubTree := d738 :: d737_tl
private theorem d737_l3_ok : checkDesubChildren certSigmaS10Tbl h735_st (A0.setS 1 0) 0 F 3 d737_l3 = true := checkDesubChildren_cons_of d738_ok d737_tl_ok
private def d739 : DesubTree := (DG 0 0)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl h735_st ((A0.setS 1 0).setP 0 2) d739 = true := rfl
private def d737_l2 : List DesubTree := d739 :: d737_l3
private theorem d737_l2_ok : checkDesubChildren certSigmaS10Tbl h735_st (A0.setS 1 0) 0 F 2 d737_l2 = true := checkDesubChildren_cons_of d739_ok d737_l3_ok
private def d740 : DesubTree := (DG 0 0)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl h735_st ((A0.setS 1 0).setP 0 1) d740 = true := rfl
private def d737_l1 : List DesubTree := d740 :: d737_l2
private theorem d737_l1_ok : checkDesubChildren certSigmaS10Tbl h735_st (A0.setS 1 0) 0 F 1 d737_l1 = true := checkDesubChildren_cons_of d740_ok d737_l2_ok
private def d741 : DesubTree := (DG 0 0)
private theorem d741_ok : checkDesubTree certSigmaS10Tbl h735_st ((A0.setS 1 0).setP 0 0) d741 = true := rfl
private def d737_l0 : List DesubTree := d741 :: d737_l1
private theorem d737_l0_ok : checkDesubChildren certSigmaS10Tbl h735_st (A0.setS 1 0) 0 F 0 d737_l0 = true := checkDesubChildren_cons_of d741_ok d737_l1_ok
private def d737 : DesubTree := BP 0 d737_l0
private theorem d737_ok : checkDesubTree certSigmaS10Tbl h735_st (A0.setS 1 0) d737 = true := checkDesubTree_branchP_of rfl d737_l0_ok
private def d736_l0 : List DesubTree := d737 :: d736_tl
private theorem d736_l0_ok : checkDesubChildren certSigmaS10Tbl h735_st A0 1 T 0 d736_l0 = true := checkDesubChildren_cons_of d737_ok d736_tl_ok
private def d736 : DesubTree := BS 1 d736_l0
private theorem d736_ok : checkDesubTree certSigmaS10Tbl h735_st A0 d736 = true := checkDesubTree_branchS_of rfl d736_l0_ok
private def h735 : HereWit := HD d736
private theorem h735_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F,T,F,F,T,F,T] h735 = true := checkHereWit_deadDesub_of (st' := h735_st) rfl d736_ok
private def t742 : ShortTree := (SL (DF 2))
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,T,F,F,T,F,F,T,F,T] t742 = true := rfl
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,T,F,F,T,F,F,T,F,T] t743 = true := rfl
private def t734 : ShortTree := SN (some h735) t742 t743
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T,F,F,T,F,T] t734 = true := checkShortTree_node_of h735_ok t742_ok t743_ok
private def t744 : ShortTree := PF
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T,F,F,T,F,T] t744 = true := rfl
private def t726 : ShortTree := SN (some h727) t734 t744
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,F,F,T,F,T] t726 = true := checkShortTree_node_of h727_ok t734_ok t744_ok
private def t723 : ShortTree := SN (some h724) t725 t726
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F,F,T,F,T] t723 = true := checkShortTree_node_of h724_ok t725_ok t726_ok
private def t720 : ShortTree := SN (some h721) t722 t723
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,F,T,F,T] t720 = true := checkShortTree_node_of h721_ok t722_ok t723_ok
private def t745 : ShortTree := PF
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,F,T,F,T] t745 = true := rfl
private def t712 : ShortTree := SN (some h713) t720 t745
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,F,T,F,T] t712 = true := checkShortTree_node_of h713_ok t720_ok t745_ok
private def h747_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T]),(SF [2] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T])] 7)
private def d748_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d748_tl_ok : checkDesubChildren certSigmaS10Tbl h747_st A0 1 T 1 d748_tl = true := rfl
private def d749_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d749_tl_ok : checkDesubChildren certSigmaS10Tbl h747_st (A0.setS 1 0) 0 F 4 d749_tl = true := rfl
private def d750 : DesubTree := (DG 0 0)
private theorem d750_ok : checkDesubTree certSigmaS10Tbl h747_st ((A0.setS 1 0).setP 0 3) d750 = true := rfl
private def d749_l3 : List DesubTree := d750 :: d749_tl
private theorem d749_l3_ok : checkDesubChildren certSigmaS10Tbl h747_st (A0.setS 1 0) 0 F 3 d749_l3 = true := checkDesubChildren_cons_of d750_ok d749_tl_ok
private def d751 : DesubTree := (DG 0 0)
private theorem d751_ok : checkDesubTree certSigmaS10Tbl h747_st ((A0.setS 1 0).setP 0 2) d751 = true := rfl
private def d749_l2 : List DesubTree := d751 :: d749_l3
private theorem d749_l2_ok : checkDesubChildren certSigmaS10Tbl h747_st (A0.setS 1 0) 0 F 2 d749_l2 = true := checkDesubChildren_cons_of d751_ok d749_l3_ok
private def d752 : DesubTree := (DG 0 0)
private theorem d752_ok : checkDesubTree certSigmaS10Tbl h747_st ((A0.setS 1 0).setP 0 1) d752 = true := rfl
private def d749_l1 : List DesubTree := d752 :: d749_l2
private theorem d749_l1_ok : checkDesubChildren certSigmaS10Tbl h747_st (A0.setS 1 0) 0 F 1 d749_l1 = true := checkDesubChildren_cons_of d752_ok d749_l2_ok
private def d753 : DesubTree := (DG 0 0)
private theorem d753_ok : checkDesubTree certSigmaS10Tbl h747_st ((A0.setS 1 0).setP 0 0) d753 = true := rfl
private def d749_l0 : List DesubTree := d753 :: d749_l1
private theorem d749_l0_ok : checkDesubChildren certSigmaS10Tbl h747_st (A0.setS 1 0) 0 F 0 d749_l0 = true := checkDesubChildren_cons_of d753_ok d749_l1_ok
private def d749 : DesubTree := BP 0 d749_l0
private theorem d749_ok : checkDesubTree certSigmaS10Tbl h747_st (A0.setS 1 0) d749 = true := checkDesubTree_branchP_of rfl d749_l0_ok
private def d748_l0 : List DesubTree := d749 :: d748_tl
private theorem d748_l0_ok : checkDesubChildren certSigmaS10Tbl h747_st A0 1 T 0 d748_l0 = true := checkDesubChildren_cons_of d749_ok d748_tl_ok
private def d748 : DesubTree := BS 1 d748_l0
private theorem d748_ok : checkDesubTree certSigmaS10Tbl h747_st A0 d748 = true := checkDesubTree_branchS_of rfl d748_l0_ok
private def h747 : HereWit := HD d748
private theorem h747_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,T,F,F,T,F,T] h747 = true := checkHereWit_deadDesub_of (st' := h747_st) rfl d748_ok
private def h755 : HereWit := (DF 2)
private theorem h755_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,T,F,F,T,F,T] h755 = true := rfl
private def t756 : ShortTree := PF
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,T,F,F,T,F,T] t756 = true := rfl
private def h758_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T])] 7)
private def d759_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d759_tl_ok : checkDesubChildren certSigmaS10Tbl h758_st A0 1 T 1 d759_tl = true := rfl
private def d760_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d760_tl_ok : checkDesubChildren certSigmaS10Tbl h758_st (A0.setS 1 0) 0 F 4 d760_tl = true := rfl
private def d761 : DesubTree := (DG 0 0)
private theorem d761_ok : checkDesubTree certSigmaS10Tbl h758_st ((A0.setS 1 0).setP 0 3) d761 = true := rfl
private def d760_l3 : List DesubTree := d761 :: d760_tl
private theorem d760_l3_ok : checkDesubChildren certSigmaS10Tbl h758_st (A0.setS 1 0) 0 F 3 d760_l3 = true := checkDesubChildren_cons_of d761_ok d760_tl_ok
private def d762 : DesubTree := (DG 0 0)
private theorem d762_ok : checkDesubTree certSigmaS10Tbl h758_st ((A0.setS 1 0).setP 0 2) d762 = true := rfl
private def d760_l2 : List DesubTree := d762 :: d760_l3
private theorem d760_l2_ok : checkDesubChildren certSigmaS10Tbl h758_st (A0.setS 1 0) 0 F 2 d760_l2 = true := checkDesubChildren_cons_of d762_ok d760_l3_ok
private def d763 : DesubTree := (DG 0 0)
private theorem d763_ok : checkDesubTree certSigmaS10Tbl h758_st ((A0.setS 1 0).setP 0 1) d763 = true := rfl
private def d760_l1 : List DesubTree := d763 :: d760_l2
private theorem d760_l1_ok : checkDesubChildren certSigmaS10Tbl h758_st (A0.setS 1 0) 0 F 1 d760_l1 = true := checkDesubChildren_cons_of d763_ok d760_l2_ok
private def d764 : DesubTree := (DG 0 0)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl h758_st ((A0.setS 1 0).setP 0 0) d764 = true := rfl
private def d760_l0 : List DesubTree := d764 :: d760_l1
private theorem d760_l0_ok : checkDesubChildren certSigmaS10Tbl h758_st (A0.setS 1 0) 0 F 0 d760_l0 = true := checkDesubChildren_cons_of d764_ok d760_l1_ok
private def d760 : DesubTree := BP 0 d760_l0
private theorem d760_ok : checkDesubTree certSigmaS10Tbl h758_st (A0.setS 1 0) d760 = true := checkDesubTree_branchP_of rfl d760_l0_ok
private def d759_l0 : List DesubTree := d760 :: d759_tl
private theorem d759_l0_ok : checkDesubChildren certSigmaS10Tbl h758_st A0 1 T 0 d759_l0 = true := checkDesubChildren_cons_of d760_ok d759_tl_ok
private def d759 : DesubTree := BS 1 d759_l0
private theorem d759_ok : checkDesubTree certSigmaS10Tbl h758_st A0 d759 = true := checkDesubTree_branchS_of rfl d759_l0_ok
private def h758 : HereWit := HD d759
private theorem h758_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,T,T,F,F,T,F,T] h758 = true := checkHereWit_deadDesub_of (st' := h758_st) rfl d759_ok
private def h766_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T])] 7)
private def d767_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d767_tl_ok : checkDesubChildren certSigmaS10Tbl h766_st A0 1 T 1 d767_tl = true := rfl
private def d768_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d768_tl_ok : checkDesubChildren certSigmaS10Tbl h766_st (A0.setS 1 0) 0 F 4 d768_tl = true := rfl
private def d769 : DesubTree := (DG 0 0)
private theorem d769_ok : checkDesubTree certSigmaS10Tbl h766_st ((A0.setS 1 0).setP 0 3) d769 = true := rfl
private def d768_l3 : List DesubTree := d769 :: d768_tl
private theorem d768_l3_ok : checkDesubChildren certSigmaS10Tbl h766_st (A0.setS 1 0) 0 F 3 d768_l3 = true := checkDesubChildren_cons_of d769_ok d768_tl_ok
private def d770 : DesubTree := (DG 0 0)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl h766_st ((A0.setS 1 0).setP 0 2) d770 = true := rfl
private def d768_l2 : List DesubTree := d770 :: d768_l3
private theorem d768_l2_ok : checkDesubChildren certSigmaS10Tbl h766_st (A0.setS 1 0) 0 F 2 d768_l2 = true := checkDesubChildren_cons_of d770_ok d768_l3_ok
private def d771 : DesubTree := (DG 0 0)
private theorem d771_ok : checkDesubTree certSigmaS10Tbl h766_st ((A0.setS 1 0).setP 0 1) d771 = true := rfl
private def d768_l1 : List DesubTree := d771 :: d768_l2
private theorem d768_l1_ok : checkDesubChildren certSigmaS10Tbl h766_st (A0.setS 1 0) 0 F 1 d768_l1 = true := checkDesubChildren_cons_of d771_ok d768_l2_ok
private def d772 : DesubTree := (DG 0 0)
private theorem d772_ok : checkDesubTree certSigmaS10Tbl h766_st ((A0.setS 1 0).setP 0 0) d772 = true := rfl
private def d768_l0 : List DesubTree := d772 :: d768_l1
private theorem d768_l0_ok : checkDesubChildren certSigmaS10Tbl h766_st (A0.setS 1 0) 0 F 0 d768_l0 = true := checkDesubChildren_cons_of d772_ok d768_l1_ok
private def d768 : DesubTree := BP 0 d768_l0
private theorem d768_ok : checkDesubTree certSigmaS10Tbl h766_st (A0.setS 1 0) d768 = true := checkDesubTree_branchP_of rfl d768_l0_ok
private def d767_l0 : List DesubTree := d768 :: d767_tl
private theorem d767_l0_ok : checkDesubChildren certSigmaS10Tbl h766_st A0 1 T 0 d767_l0 = true := checkDesubChildren_cons_of d768_ok d767_tl_ok
private def d767 : DesubTree := BS 1 d767_l0
private theorem d767_ok : checkDesubTree certSigmaS10Tbl h766_st A0 d767 = true := checkDesubTree_branchS_of rfl d767_l0_ok
private def h766 : HereWit := HD d767
private theorem h766_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,T,F,T,T,F,F,T,F,T] h766 = true := checkHereWit_deadDesub_of (st' := h766_st) rfl d767_ok
private def h774 : HereWit := (DF 2)
private theorem h774_ok : checkHereWit certSigmaS10Tbl st_2516 3 [F,F,T,F,T,T,F,F,T,F,T] h774 = true := rfl
private def t775 : ShortTree := PF
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,F,T,F,T,T,F,F,T,F,T] t775 = true := rfl
private def h777_st : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,F,T])] 7)
private def d778_tl : List DesubTree := [(DL 8),(DL 3),(DL 3),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 3),(DL 3)]
private theorem d778_tl_ok : checkDesubChildren certSigmaS10Tbl h777_st A0 1 T 1 d778_tl = true := rfl
private def d779_tl : List DesubTree := [(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(BS 2 [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 5 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d779_tl_ok : checkDesubChildren certSigmaS10Tbl h777_st (A0.setS 1 0) 0 F 4 d779_tl = true := rfl
private def d780 : DesubTree := (DG 0 0)
private theorem d780_ok : checkDesubTree certSigmaS10Tbl h777_st ((A0.setS 1 0).setP 0 3) d780 = true := rfl
private def d779_l3 : List DesubTree := d780 :: d779_tl
private theorem d779_l3_ok : checkDesubChildren certSigmaS10Tbl h777_st (A0.setS 1 0) 0 F 3 d779_l3 = true := checkDesubChildren_cons_of d780_ok d779_tl_ok
private def d781 : DesubTree := (DG 0 0)
private theorem d781_ok : checkDesubTree certSigmaS10Tbl h777_st ((A0.setS 1 0).setP 0 2) d781 = true := rfl
private def d779_l2 : List DesubTree := d781 :: d779_l3
private theorem d779_l2_ok : checkDesubChildren certSigmaS10Tbl h777_st (A0.setS 1 0) 0 F 2 d779_l2 = true := checkDesubChildren_cons_of d781_ok d779_l3_ok
private def d782 : DesubTree := (DG 0 0)
private theorem d782_ok : checkDesubTree certSigmaS10Tbl h777_st ((A0.setS 1 0).setP 0 1) d782 = true := rfl
private def d779_l1 : List DesubTree := d782 :: d779_l2
private theorem d779_l1_ok : checkDesubChildren certSigmaS10Tbl h777_st (A0.setS 1 0) 0 F 1 d779_l1 = true := checkDesubChildren_cons_of d782_ok d779_l2_ok
private def d783 : DesubTree := (DG 0 0)
private theorem d783_ok : checkDesubTree certSigmaS10Tbl h777_st ((A0.setS 1 0).setP 0 0) d783 = true := rfl
private def d779_l0 : List DesubTree := d783 :: d779_l1
private theorem d779_l0_ok : checkDesubChildren certSigmaS10Tbl h777_st (A0.setS 1 0) 0 F 0 d779_l0 = true := checkDesubChildren_cons_of d783_ok d779_l1_ok
private def d779 : DesubTree := BP 0 d779_l0
private theorem d779_ok : checkDesubTree certSigmaS10Tbl h777_st (A0.setS 1 0) d779 = true := checkDesubTree_branchP_of rfl d779_l0_ok
private def d778_l0 : List DesubTree := d779 :: d778_tl
private theorem d778_l0_ok : checkDesubChildren certSigmaS10Tbl h777_st A0 1 T 0 d778_l0 = true := checkDesubChildren_cons_of d779_ok d778_tl_ok
private def d778 : DesubTree := BS 1 d778_l0
private theorem d778_ok : checkDesubTree certSigmaS10Tbl h777_st A0 d778 = true := checkDesubTree_branchS_of rfl d778_l0_ok
private def h777 : HereWit := HD d778
private theorem h777_ok : checkHereWit certSigmaS10Tbl st_2516 3 [T,F,F,T,F,T,T,F,F,T,F,T] h777 = true := checkHereWit_deadDesub_of (st' := h777_st) rfl d778_ok
private def t776 : ShortTree := SL h777
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F,T,T,F,F,T,F,T] t776 = true := checkShortTree_leaf_of rfl h777_ok
private def t773 : ShortTree := SN (some h774) t775 t776
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,T,T,F,F,T,F,T] t773 = true := checkShortTree_node_of h774_ok t775_ok t776_ok
private def t784 : ShortTree := PF
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,T,T,F,F,T,F,T] t784 = true := rfl
private def t765 : ShortTree := SN (some h766) t773 t784
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,T,T,F,F,T,F,T] t765 = true := checkShortTree_node_of h766_ok t773_ok t784_ok
private def t785 : ShortTree := PF
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,T,T,F,F,T,F,T] t785 = true := rfl
private def t757 : ShortTree := SN (some h758) t765 t785
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,T,F,F,T,F,T] t757 = true := checkShortTree_node_of h758_ok t765_ok t785_ok
private def t754 : ShortTree := SN (some h755) t756 t757
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,T,F,F,T,F,T] t754 = true := checkShortTree_node_of h755_ok t756_ok t757_ok
private def t786 : ShortTree := PF
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,T,F,F,T,F,T] t786 = true := rfl
private def t746 : ShortTree := SN (some h747) t754 t786
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,F,T,F,T] t746 = true := checkShortTree_node_of h747_ok t754_ok t786_ok
private def t704 : ShortTree := SN (some h705) t712 t746
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,F,T,F,T] t704 = true := checkShortTree_node_of h705_ok t712_ok t746_ok
private def t701 : ShortTree := SN (some h702) t703 t704
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,F,T,F,T] t701 = true := checkShortTree_node_of h702_ok t703_ok t704_ok
private def t787 : ShortTree := PF
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T,F,T] t787 = true := rfl
private def t693 : ShortTree := SN (some h694) t701 t787
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T,F,T] t693 = true := checkShortTree_node_of h694_ok t701_ok t787_ok
private def t788 : ShortTree := PF
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T,F,T] t788 = true := rfl
private def t685 : ShortTree := SN (some h686) t693 t788
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,F,T] t685 = true := checkShortTree_node_of h686_ok t693_ok t788_ok
private def t640 : ShortTree := SN (some h641) t642 t685
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [F,T] t640 = true := checkShortTree_node_of h641_ok t642_ok t685_ok
private def t789 : ShortTree := (PR 2 2)
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T,T] t789 = true := rfl
private def t638 : ShortTree := SN (some h639) t640 t789
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [T] t638 = true := checkShortTree_node_of h639_ok t640_ok t789_ok
private def t446 : ShortTree := SN none t447 t638
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_2516 3 F [] t446 = true := checkShortTree_node_of rfl t447_ok t638_ok
private theorem st_2516_ok : ∃ st mv, certSigmaS10Tbl.get 2516 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2516) (mv := MF 3 F (LS (SW 3098 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) t446) rfl (checkSigmaMove_freeze_of rfl rfl t446_ok)

private def st_2517 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def lst_2517 : SState := ⟨st_2517.frags, setBit4 st_2517.lmask 2⟩
private def d790_tl : List DesubTree := [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d790_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2517 A0 0 T 6 d790_tl = true := rfl
private def d791 : DesubTree := (DL 0)
private theorem d791_ok : checkDesubTree certSigmaS10Tbl lst_2517 (A0.setS 0 5) d791 = true := rfl
private def d790_l5 : List DesubTree := d791 :: d790_tl
private theorem d790_l5_ok : checkDesubChildren certSigmaS10Tbl lst_2517 A0 0 T 5 d790_l5 = true := checkDesubChildren_cons_of d791_ok d790_tl_ok
private def d792 : DesubTree := (DL 0)
private theorem d792_ok : checkDesubTree certSigmaS10Tbl lst_2517 (A0.setS 0 4) d792 = true := rfl
private def d790_l4 : List DesubTree := d792 :: d790_l5
private theorem d790_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2517 A0 0 T 4 d790_l4 = true := checkDesubChildren_cons_of d792_ok d790_l5_ok
private def d793 : DesubTree := (DL 0)
private theorem d793_ok : checkDesubTree certSigmaS10Tbl lst_2517 (A0.setS 0 3) d793 = true := rfl
private def d790_l3 : List DesubTree := d793 :: d790_l4
private theorem d790_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2517 A0 0 T 3 d790_l3 = true := checkDesubChildren_cons_of d793_ok d790_l4_ok
private def d794 : DesubTree := (DL 0)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl lst_2517 (A0.setS 0 2) d794 = true := rfl
private def d790_l2 : List DesubTree := d794 :: d790_l3
private theorem d790_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2517 A0 0 T 2 d790_l2 = true := checkDesubChildren_cons_of d794_ok d790_l3_ok
private def d795 : DesubTree := (DL 0)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl lst_2517 (A0.setS 0 1) d795 = true := rfl
private def d790_l1 : List DesubTree := d795 :: d790_l2
private theorem d790_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2517 A0 0 T 1 d790_l1 = true := checkDesubChildren_cons_of d795_ok d790_l2_ok
private def d796 : DesubTree := (DL 0)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl lst_2517 (A0.setS 0 0) d796 = true := rfl
private def d790_l0 : List DesubTree := d796 :: d790_l1
private theorem d790_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2517 A0 0 T 0 d790_l0 = true := checkDesubChildren_cons_of d796_ok d790_l1_ok
private def d790 : DesubTree := BS 0 d790_l0
private theorem d790_ok : checkDesubTree certSigmaS10Tbl lst_2517 A0 d790 = true := checkDesubTree_branchS_of rfl d790_l0_ok
private def t798 : ShortTree := (PL 7 0)
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [F] t798 = true := rfl
private def h800 : HereWit := (DF 7)
private theorem h800_ok : checkHereWit certSigmaS10Tbl st_2517 2 [T] h800 = true := rfl
private def h802 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h802_ok : checkHereWit certSigmaS10Tbl st_2517 2 [T,F] h802 = true := rfl
private def t803 : ShortTree := (PL 7 0)
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F,F] t803 = true := rfl
private def h805 : HereWit := (DF 7)
private theorem h805_ok : checkHereWit certSigmaS10Tbl st_2517 2 [T,F,T] h805 = true := rfl
private def t806 : ShortTree := PF
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F,T,F] t806 = true := rfl
private def h808 : HereWit := (DF 3)
private theorem h808_ok : checkHereWit certSigmaS10Tbl st_2517 2 [T,F,T,T] h808 = true := rfl
private def h810 : HereWit := (DF 3)
private theorem h810_ok : checkHereWit certSigmaS10Tbl st_2517 2 [T,F,T,T,F] h810 = true := rfl
private def h812 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h812_ok : checkHereWit certSigmaS10Tbl st_2517 2 [T,F,T,T,F,F] h812 = true := rfl
private def t813 : ShortTree := PF
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F,T,T,F,F,F] t813 = true := rfl
private def t814 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF))
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F,T,T,F,F,T] t814 = true := rfl
private def t811 : ShortTree := SN (some h812) t813 t814
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F,T,T,F,F] t811 = true := checkShortTree_node_of h812_ok t813_ok t814_ok
private def t815 : ShortTree := PF
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F,T,T,F,T] t815 = true := rfl
private def t809 : ShortTree := SN (some h810) t811 t815
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F,T,T,F] t809 = true := checkShortTree_node_of h810_ok t811_ok t815_ok
private def t816 : ShortTree := PF
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F,T,T,T] t816 = true := rfl
private def t807 : ShortTree := SN (some h808) t809 t816
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F,T,T] t807 = true := checkShortTree_node_of h808_ok t809_ok t816_ok
private def t804 : ShortTree := SN (some h805) t806 t807
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F,T] t804 = true := checkShortTree_node_of h805_ok t806_ok t807_ok
private def t801 : ShortTree := SN (some h802) t803 t804
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,F] t801 = true := checkShortTree_node_of h802_ok t803_ok t804_ok
private def t817 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SL (DF 3)) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t817_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T,T] t817 = true := rfl
private def t799 : ShortTree := SN (some h800) t801 t817
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [T] t799 = true := checkShortTree_node_of h800_ok t801_ok t817_ok
private def t797 : ShortTree := SN none t798 t799
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_2517 2 T [] t797 = true := checkShortTree_node_of rfl t798_ok t799_ok
private theorem st_2517_ok : ∃ st mv, certSigmaS10Tbl.get 2517 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2517) (mv := MF 2 T (LD d790) t797) rfl (checkSigmaMove_freeze_of rfl d790_ok t797_ok)

private def st_2518 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def t819 : ShortTree := (PL 7 0)
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [F] t819 = true := rfl
private def h821 : HereWit := (DF 7)
private theorem h821_ok : checkHereWit certSigmaS10Tbl st_2518 2 [T] h821 = true := rfl
private def t822 : ShortTree := (PL 7 0)
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T,F] t822 = true := rfl
private def h824 : HereWit := (DF 3)
private theorem h824_ok : checkHereWit certSigmaS10Tbl st_2518 2 [T,T] h824 = true := rfl
private def h826 : HereWit := (DF 3)
private theorem h826_ok : checkHereWit certSigmaS10Tbl st_2518 2 [T,T,F] h826 = true := rfl
private def h828 : HereWit := (DF 7)
private theorem h828_ok : checkHereWit certSigmaS10Tbl st_2518 2 [T,T,F,F] h828 = true := rfl
private def t829 : ShortTree := PF
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T,T,F,F,F] t829 = true := rfl
private def h831 : HereWit := (HS (SW 3072 0 1 0 0 [7,0,3,1,2,8,4,6,5]))
private theorem h831_ok : checkHereWit certSigmaS10Tbl st_2518 2 [T,T,F,F,T] h831 = true := rfl
private def t832 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3073 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF (SL (DF 3)))) PF) PF)))
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T,T,F,F,T,F] t832 = true := rfl
private def t833 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3103 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF)) PF) PF)
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T,T,F,F,T,T] t833 = true := rfl
private def t830 : ShortTree := SN (some h831) t832 t833
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T,T,F,F,T] t830 = true := checkShortTree_node_of h831_ok t832_ok t833_ok
private def t827 : ShortTree := SN (some h828) t829 t830
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T,T,F,F] t827 = true := checkShortTree_node_of h828_ok t829_ok t830_ok
private def t834 : ShortTree := PF
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T,T,F,T] t834 = true := rfl
private def t825 : ShortTree := SN (some h826) t827 t834
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T,T,F] t825 = true := checkShortTree_node_of h826_ok t827_ok t834_ok
private def t835 : ShortTree := PF
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T,T,T] t835 = true := rfl
private def t823 : ShortTree := SN (some h824) t825 t835
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T,T] t823 = true := checkShortTree_node_of h824_ok t825_ok t835_ok
private def t820 : ShortTree := SN (some h821) t822 t823
private theorem t820_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [T] t820 = true := checkShortTree_node_of h821_ok t822_ok t823_ok
private def t818 : ShortTree := SN none t819 t820
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_2518 2 T [] t818 = true := checkShortTree_node_of rfl t819_ok t820_ok
private theorem st_2518_ok : ∃ st mv, certSigmaS10Tbl.get 2518 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2518) (mv := MF 2 T (LS (SW 3102 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t818) rfl (checkSigmaMove_freeze_of rfl rfl t818_ok)

private def st_2519 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def t836 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3075 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3076 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_2519 2 T [] t836 = true := rfl
private theorem st_2519_ok : ∃ st mv, certSigmaS10Tbl.get 2519 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2519) (mv := MF 2 T (LS (SW 3104 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t836) rfl (checkSigmaMove_freeze_of rfl rfl t836_ok)

private def st_2520 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] [])] 3)
private def h839 : HereWit := (DF 7)
private theorem h839_ok : checkHereWit certSigmaS10Tbl st_2520 2 [F] h839 = true := rfl
private def h841 : HereWit := (DF 3)
private theorem h841_ok : checkHereWit certSigmaS10Tbl st_2520 2 [F,F] h841 = true := rfl
private def t842 : ShortTree := PF
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [F,F,F] t842 = true := rfl
private def h844 : HereWit := (DF 7)
private theorem h844_ok : checkHereWit certSigmaS10Tbl st_2520 2 [T,F,F] h844 = true := rfl
private def t845 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 3)) PF))) PF) PF))) PF)
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [F,T,F,F] t845 = true := rfl
private def h847 : HereWit := (DF 7)
private theorem h847_ok : checkHereWit certSigmaS10Tbl st_2520 2 [T,T,F,F] h847 = true := rfl
private def h849 : HereWit := (DF 7)
private theorem h849_ok : checkHereWit certSigmaS10Tbl st_2520 2 [F,T,T,F,F] h849 = true := rfl
private def t850 : ShortTree := (PR 7 0)
private theorem t850_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [F,F,T,T,F,F] t850 = true := rfl
private def h852 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h852_ok : checkHereWit certSigmaS10Tbl st_2520 2 [T,F,T,T,F,F] h852 = true := rfl
private def h854 : HereWit := (DF 7)
private theorem h854_ok : checkHereWit certSigmaS10Tbl st_2520 2 [F,T,F,T,T,F,F] h854 = true := rfl
private def t855 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF)))
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [F,F,T,F,T,T,F,F] t855 = true := rfl
private def t856 : ShortTree := PF
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [T,F,T,F,T,T,F,F] t856 = true := rfl
private def t853 : ShortTree := SN (some h854) t855 t856
private theorem t853_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [F,T,F,T,T,F,F] t853 = true := checkShortTree_node_of h854_ok t855_ok t856_ok
private def t857 : ShortTree := PF
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [T,T,F,T,T,F,F] t857 = true := rfl
private def t851 : ShortTree := SN (some h852) t853 t857
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [T,F,T,T,F,F] t851 = true := checkShortTree_node_of h852_ok t853_ok t857_ok
private def t848 : ShortTree := SN (some h849) t850 t851
private theorem t848_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [F,T,T,F,F] t848 = true := checkShortTree_node_of h849_ok t850_ok t851_ok
private def t858 : ShortTree := PF
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [T,T,T,F,F] t858 = true := rfl
private def t846 : ShortTree := SN (some h847) t848 t858
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [T,T,F,F] t846 = true := checkShortTree_node_of h847_ok t848_ok t858_ok
private def t843 : ShortTree := SN (some h844) t845 t846
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [T,F,F] t843 = true := checkShortTree_node_of h844_ok t845_ok t846_ok
private def t840 : ShortTree := SN (some h841) t842 t843
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [F,F] t840 = true := checkShortTree_node_of h841_ok t842_ok t843_ok
private def t859 : ShortTree := (PR 9 1)
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [T,F] t859 = true := rfl
private def t838 : ShortTree := SN (some h839) t840 t859
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [F] t838 = true := checkShortTree_node_of h839_ok t840_ok t859_ok
private def t860 : ShortTree := (PR 7 0)
private theorem t860_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [T] t860 = true := rfl
private def t837 : ShortTree := SN none t838 t860
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_2520 2 F [] t837 = true := checkShortTree_node_of rfl t838_ok t860_ok
private theorem st_2520_ok : ∃ st mv, certSigmaS10Tbl.get 2520 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2520) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t837) rfl (checkSigmaMove_freeze_of rfl rfl t837_ok)

private def st_2521 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t862 : ShortTree := (PL 7 0)
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [F] t862 = true := rfl
private def h864 : HereWit := (DF 7)
private theorem h864_ok : checkHereWit certSigmaS10Tbl st_2521 2 [T] h864 = true := rfl
private def t865 : ShortTree := (PL 7 0)
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T,F] t865 = true := rfl
private def h867 : HereWit := (DF 3)
private theorem h867_ok : checkHereWit certSigmaS10Tbl st_2521 2 [T,T] h867 = true := rfl
private def h869 : HereWit := (DF 3)
private theorem h869_ok : checkHereWit certSigmaS10Tbl st_2521 2 [T,T,F] h869 = true := rfl
private def h871 : HereWit := (DF 7)
private theorem h871_ok : checkHereWit certSigmaS10Tbl st_2521 2 [T,T,F,F] h871 = true := rfl
private def t872 : ShortTree := PF
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T,T,F,F,F] t872 = true := rfl
private def h874 : HereWit := (HS (SW 3106 1 0 0 0 [7,6,5,4,0,2,3,1]))
private theorem h874_ok : checkHereWit certSigmaS10Tbl st_2521 2 [T,T,F,F,T] h874 = true := rfl
private def t875 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3107 1 0 0 0 [7,6,5,4,0,2,3,1]))) PF (SL (DF 3)))) PF) PF)))
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T,T,F,F,T,F] t875 = true := rfl
private def t876 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF)) PF) PF)
private theorem t876_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T,T,F,F,T,T] t876 = true := rfl
private def t873 : ShortTree := SN (some h874) t875 t876
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T,T,F,F,T] t873 = true := checkShortTree_node_of h874_ok t875_ok t876_ok
private def t870 : ShortTree := SN (some h871) t872 t873
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T,T,F,F] t870 = true := checkShortTree_node_of h871_ok t872_ok t873_ok
private def t877 : ShortTree := PF
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T,T,F,T] t877 = true := rfl
private def t868 : ShortTree := SN (some h869) t870 t877
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T,T,F] t868 = true := checkShortTree_node_of h869_ok t870_ok t877_ok
private def t878 : ShortTree := PF
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T,T,T] t878 = true := rfl
private def t866 : ShortTree := SN (some h867) t868 t878
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T,T] t866 = true := checkShortTree_node_of h867_ok t868_ok t878_ok
private def t863 : ShortTree := SN (some h864) t865 t866
private theorem t863_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [T] t863 = true := checkShortTree_node_of h864_ok t865_ok t866_ok
private def t861 : ShortTree := SN none t862 t863
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_2521 2 T [] t861 = true := checkShortTree_node_of rfl t862_ok t863_ok
private theorem st_2521_ok : ∃ st mv, certSigmaS10Tbl.get 2521 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2521) (mv := MF 2 T (LS (SW 3105 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) t861) rfl (checkSigmaMove_freeze_of rfl rfl t861_ok)

private def st_2522 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t879 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3109 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3110 1 0 0 0 [7,6,5,4,0,2,3,1])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_2522 2 T [] t879 = true := rfl
private theorem st_2522_ok : ∃ st mv, certSigmaS10Tbl.get 2522 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2522) (mv := MF 2 T (LS (SW 3108 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) t879) rfl (checkSigmaMove_freeze_of rfl rfl t879_ok)

private def st_2523 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] [])] 3)
private def h882 : HereWit := (DF 7)
private theorem h882_ok : checkHereWit certSigmaS10Tbl st_2523 2 [F] h882 = true := rfl
private def h884 : HereWit := (DF 3)
private theorem h884_ok : checkHereWit certSigmaS10Tbl st_2523 2 [F,F] h884 = true := rfl
private def t885 : ShortTree := PF
private theorem t885_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [F,F,F] t885 = true := rfl
private def h887 : HereWit := (DF 7)
private theorem h887_ok : checkHereWit certSigmaS10Tbl st_2523 2 [T,F,F] h887 = true := rfl
private def t888 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SL (DF 3)) PF))) PF) PF))) PF)
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [F,T,F,F] t888 = true := rfl
private def h890 : HereWit := (DF 7)
private theorem h890_ok : checkHereWit certSigmaS10Tbl st_2523 2 [T,T,F,F] h890 = true := rfl
private def h892 : HereWit := (DF 7)
private theorem h892_ok : checkHereWit certSigmaS10Tbl st_2523 2 [F,T,T,F,F] h892 = true := rfl
private def t893 : ShortTree := (PR 7 0)
private theorem t893_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [F,F,T,T,F,F] t893 = true := rfl
private def h895 : HereWit := (HD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 7),(DL 4),(DL 4),(DL 4),(DL 4)]))
private theorem h895_ok : checkHereWit certSigmaS10Tbl st_2523 2 [T,F,T,T,F,F] h895 = true := rfl
private def t896 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 7),(DL 4),(DL 4),(DL 4),(DL 4)])))) PF))) PF)
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [F,T,F,T,T,F,F] t896 = true := rfl
private def t897 : ShortTree := PF
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [T,T,F,T,T,F,F] t897 = true := rfl
private def t894 : ShortTree := SN (some h895) t896 t897
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [T,F,T,T,F,F] t894 = true := checkShortTree_node_of h895_ok t896_ok t897_ok
private def t891 : ShortTree := SN (some h892) t893 t894
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [F,T,T,F,F] t891 = true := checkShortTree_node_of h892_ok t893_ok t894_ok
private def t898 : ShortTree := PF
private theorem t898_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [T,T,T,F,F] t898 = true := rfl
private def t889 : ShortTree := SN (some h890) t891 t898
private theorem t889_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [T,T,F,F] t889 = true := checkShortTree_node_of h890_ok t891_ok t898_ok
private def t886 : ShortTree := SN (some h887) t888 t889
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [T,F,F] t886 = true := checkShortTree_node_of h887_ok t888_ok t889_ok
private def t883 : ShortTree := SN (some h884) t885 t886
private theorem t883_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [F,F] t883 = true := checkShortTree_node_of h884_ok t885_ok t886_ok
private def t899 : ShortTree := (PR 9 1)
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [T,F] t899 = true := rfl
private def t881 : ShortTree := SN (some h882) t883 t899
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [F] t881 = true := checkShortTree_node_of h882_ok t883_ok t899_ok
private def t900 : ShortTree := (PR 7 0)
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [T] t900 = true := rfl
private def t880 : ShortTree := SN none t881 t900
private theorem t880_ok : checkShortTree certSigmaS10Tbl st_2523 2 F [] t880 = true := checkShortTree_node_of rfl t881_ok t900_ok
private theorem st_2523_ok : ∃ st mv, certSigmaS10Tbl.get 2523 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2523) (mv := MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t880) rfl (checkSigmaMove_freeze_of rfl rfl t880_ok)

private def st_2524 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t902 : ShortTree := (PL 7 0)
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [F] t902 = true := rfl
private def h904 : HereWit := (DF 7)
private theorem h904_ok : checkHereWit certSigmaS10Tbl st_2524 2 [T] h904 = true := rfl
private def t905 : ShortTree := (PL 7 0)
private theorem t905_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T,F] t905 = true := rfl
private def h907 : HereWit := (DF 3)
private theorem h907_ok : checkHereWit certSigmaS10Tbl st_2524 2 [T,T] h907 = true := rfl
private def h909 : HereWit := (DF 3)
private theorem h909_ok : checkHereWit certSigmaS10Tbl st_2524 2 [T,T,F] h909 = true := rfl
private def h911 : HereWit := (DF 7)
private theorem h911_ok : checkHereWit certSigmaS10Tbl st_2524 2 [T,T,F,F] h911 = true := rfl
private def t912 : ShortTree := PF
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T,T,F,F,F] t912 = true := rfl
private def h914 : HereWit := (HS (SW 3112 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h914_ok : checkHereWit certSigmaS10Tbl st_2524 2 [T,T,F,F,T] h914 = true := rfl
private def t915 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3113 1 0 0 0 [7,4,6,5,0,2,3,1]))) PF (SL (DF 3)))) PF) PF)))
private theorem t915_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T,T,F,F,T,F] t915 = true := rfl
private def t916 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 9))) PF) PF)) PF) PF)
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T,T,F,F,T,T] t916 = true := rfl
private def t913 : ShortTree := SN (some h914) t915 t916
private theorem t913_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T,T,F,F,T] t913 = true := checkShortTree_node_of h914_ok t915_ok t916_ok
private def t910 : ShortTree := SN (some h911) t912 t913
private theorem t910_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T,T,F,F] t910 = true := checkShortTree_node_of h911_ok t912_ok t913_ok
private def t917 : ShortTree := PF
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T,T,F,T] t917 = true := rfl
private def t908 : ShortTree := SN (some h909) t910 t917
private theorem t908_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T,T,F] t908 = true := checkShortTree_node_of h909_ok t910_ok t917_ok
private def t918 : ShortTree := PF
private theorem t918_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T,T,T] t918 = true := rfl
private def t906 : ShortTree := SN (some h907) t908 t918
private theorem t906_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T,T] t906 = true := checkShortTree_node_of h907_ok t908_ok t918_ok
private def t903 : ShortTree := SN (some h904) t905 t906
private theorem t903_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [T] t903 = true := checkShortTree_node_of h904_ok t905_ok t906_ok
private def t901 : ShortTree := SN none t902 t903
private theorem t901_ok : checkShortTree certSigmaS10Tbl st_2524 2 T [] t901 = true := checkShortTree_node_of rfl t902_ok t903_ok
private theorem st_2524_ok : ∃ st mv, certSigmaS10Tbl.get 2524 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2524) (mv := MF 2 T (LS (SW 3111 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) t901) rfl (checkSigmaMove_freeze_of rfl rfl t901_ok)

private def st_2525 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t919 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HS (SW 3115 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 3116 1 0 0 0 [7,4,6,5,0,2,3,1])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t919_ok : checkShortTree certSigmaS10Tbl st_2525 2 T [] t919 = true := rfl
private theorem st_2525_ok : ∃ st mv, certSigmaS10Tbl.get 2525 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2525) (mv := MF 2 T (LS (SW 3114 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) t919) rfl (checkSigmaMove_freeze_of rfl rfl t919_ok)

private def st_2526 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t920 : ShortTree := (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (HS (SW 3118 0 0 0 0 [0,1,4,2,3]))) (PL 6 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (DF 7))) PF) PF)) PF) PF))) PF) PF)))
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_2526 1 T [] t920 = true := rfl
private theorem st_2526_ok : ∃ st mv, certSigmaS10Tbl.get 2526 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2526) (mv := MF 1 T (LS (SW 3117 1 0 0 0 [5,6,7,8,0,1,4,2,3])) t920) rfl (checkSigmaMove_freeze_of rfl rfl t920_ok)

theorem sigmaS10P27_ok :
    ∀ i, 2488 ≤ i → i < 2527 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2507
  · 
    by_cases h1 : i < 2497
    · 
      by_cases h2 : i < 2492
      · 
        by_cases h3 : i < 2490
        · 
          by_cases h4 : i < 2489
          · exact (by omega : 2488 = i) ▸ st_2488_ok
          · exact (by omega : 2489 = i) ▸ st_2489_ok
        · 
          by_cases h5 : i < 2491
          · exact (by omega : 2490 = i) ▸ st_2490_ok
          · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2492; omega)
      · 
        by_cases h6 : i < 2494
        · 
          by_cases h7 : i < 2493
          · exact (by omega : 2492 = i) ▸ st_2492_ok
          · exact (by omega : 2493 = i) ▸ st_2493_ok
        · 
          by_cases h8 : i < 2495
          · exact (by omega : 2494 = i) ▸ st_2494_ok
          · 
            by_cases h9 : i < 2496
            · exact (by omega : 2495 = i) ▸ st_2495_ok
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2497; omega)
    · 
      by_cases h10 : i < 2502
      · 
        by_cases h11 : i < 2499
        · 
          by_cases h12 : i < 2498
          · exact (by omega : 2497 = i) ▸ st_2497_ok
          · exact (by omega : 2498 = i) ▸ st_2498_ok
        · 
          by_cases h13 : i < 2500
          · exact (by omega : 2499 = i) ▸ st_2499_ok
          · 
            by_cases h14 : i < 2501
            · exact (by omega : 2500 = i) ▸ st_2500_ok
            · exact (by omega : 2501 = i) ▸ st_2501_ok
      · 
        by_cases h15 : i < 2504
        · 
          by_cases h16 : i < 2503
          · exact (by omega : 2502 = i) ▸ st_2502_ok
          · exact (by omega : 2503 = i) ▸ st_2503_ok
        · 
          by_cases h17 : i < 2505
          · exact (by omega : 2504 = i) ▸ st_2504_ok
          · 
            by_cases h18 : i < 2506
            · exact (by omega : 2505 = i) ▸ st_2505_ok
            · exact (by omega : 2506 = i) ▸ st_2506_ok
  · 
    by_cases h19 : i < 2517
    · 
      by_cases h20 : i < 2512
      · 
        by_cases h21 : i < 2509
        · 
          by_cases h22 : i < 2508
          · exact (by omega : 2507 = i) ▸ st_2507_ok
          · exact (by omega : 2508 = i) ▸ st_2508_ok
        · 
          by_cases h23 : i < 2510
          · exact (by omega : 2509 = i) ▸ st_2509_ok
          · 
            by_cases h24 : i < 2511
            · exact (by omega : 2510 = i) ▸ st_2510_ok
            · exact (by omega : 2511 = i) ▸ st_2511_ok
      · 
        by_cases h25 : i < 2514
        · 
          by_cases h26 : i < 2513
          · exact (by omega : 2512 = i) ▸ st_2512_ok
          · exact (by omega : 2513 = i) ▸ st_2513_ok
        · 
          by_cases h27 : i < 2515
          · exact (by omega : 2514 = i) ▸ st_2514_ok
          · 
            by_cases h28 : i < 2516
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2516; omega)
            · exact (by omega : 2516 = i) ▸ st_2516_ok
    · 
      by_cases h29 : i < 2522
      · 
        by_cases h30 : i < 2519
        · 
          by_cases h31 : i < 2518
          · exact (by omega : 2517 = i) ▸ st_2517_ok
          · exact (by omega : 2518 = i) ▸ st_2518_ok
        · 
          by_cases h32 : i < 2520
          · exact (by omega : 2519 = i) ▸ st_2519_ok
          · 
            by_cases h33 : i < 2521
            · exact (by omega : 2520 = i) ▸ st_2520_ok
            · exact (by omega : 2521 = i) ▸ st_2521_ok
      · 
        by_cases h34 : i < 2524
        · 
          by_cases h35 : i < 2523
          · exact (by omega : 2522 = i) ▸ st_2522_ok
          · exact (by omega : 2523 = i) ▸ st_2523_ok
        · 
          by_cases h36 : i < 2525
          · exact (by omega : 2524 = i) ▸ st_2524_ok
          · 
            by_cases h37 : i < 2526
            · exact (by omega : 2525 = i) ▸ st_2525_ok
            · exact (by omega : 2526 = i) ▸ st_2526_ok

end SigmaS10P27

end XYXAvoid
