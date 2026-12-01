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
# Pure-Kernel `W_sigma` Verification Part 20 for `S10` (states 1847..1931)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P20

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
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 1847 sl0 = true := rfl

private def st_1848 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T]] [T] [])] 1)
private def t1 : ShortTree := (PR 4 0)
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [F] t1 = true := rfl
private def h3 : HereWit := (DF 2)
private theorem h3_ok : checkHereWit certSigmaS10Tbl st_1848 1 [T] h3 = true := rfl
private def h5 : HereWit := (DF 4)
private theorem h5_ok : checkHereWit certSigmaS10Tbl st_1848 1 [F,T] h5 = true := rfl
private def h7 : HereWit := (DF 4)
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_1848 1 [F,F,T] h7 = true := rfl
private def t8 : ShortTree := PF
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [F,F,F,T] t8 = true := rfl
private def h10 : HereWit := (DF 4)
private theorem h10_ok : checkHereWit certSigmaS10Tbl st_1848 1 [T,F,F,T] h10 = true := rfl
private def t11 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [F,T,F,F,T] t11 = true := rfl
private def h13 : HereWit := (DF 2)
private theorem h13_ok : checkHereWit certSigmaS10Tbl st_1848 1 [T,T,F,F,T] h13 = true := rfl
private def h15 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h15_ok : checkHereWit certSigmaS10Tbl st_1848 1 [F,T,T,F,F,T] h15 = true := rfl
private def t16 : ShortTree := (PR 2 2)
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [F,F,T,T,F,F,T] t16 = true := rfl
private def t17 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) PF))) PF) PF)
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [T,F,T,T,F,F,T] t17 = true := rfl
private def t14 : ShortTree := SN (some h15) t16 t17
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [F,T,T,F,F,T] t14 = true := checkShortTree_node_of h15_ok t16_ok t17_ok
private def t18 : ShortTree := PF
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [T,T,T,F,F,T] t18 = true := rfl
private def t12 : ShortTree := SN (some h13) t14 t18
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [T,T,F,F,T] t12 = true := checkShortTree_node_of h13_ok t14_ok t18_ok
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [T,F,F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t19 : ShortTree := (PR 4 0)
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [T,F,T] t19 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t19
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [F,T] t4 = true := checkShortTree_node_of h5_ok t6_ok t19_ok
private def t20 : ShortTree := (PR 2 2)
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [T,T] t20 = true := rfl
private def t2 : ShortTree := SN (some h3) t4 t20
private theorem t2_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t20_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_1848 1 F [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_1848_ok : ∃ st mv, certSigmaS10Tbl.get 1848 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1848) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def sl1 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 1849 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 1 T (LS (SW 2542 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 1851 sl2 = true := rfl

private def st_1852 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T]] [T] [])] 1)
private def t22 : ShortTree := (PL 7 0)
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [F] t22 = true := rfl
private def h24 : HereWit := (DF 3)
private theorem h24_ok : checkHereWit certSigmaS10Tbl st_1852 2 [T] h24 = true := rfl
private def h26 : HereWit := (DF 3)
private theorem h26_ok : checkHereWit certSigmaS10Tbl st_1852 2 [T,F] h26 = true := rfl
private def h28 : HereWit := (DF 7)
private theorem h28_ok : checkHereWit certSigmaS10Tbl st_1852 2 [T,F,F] h28 = true := rfl
private def t29 : ShortTree := PF
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T,F,F,F] t29 = true := rfl
private def h31 : HereWit := (DF 7)
private theorem h31_ok : checkHereWit certSigmaS10Tbl st_1852 2 [T,F,F,T] h31 = true := rfl
private def h33 : HereWit := (DF 7)
private theorem h33_ok : checkHereWit certSigmaS10Tbl st_1852 2 [T,F,F,T,F] h33 = true := rfl
private def t34 : ShortTree := (PL 7 0)
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T,F,F,T,F,F] t34 = true := rfl
private def t35 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF))
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T,F,F,T,F,T] t35 = true := rfl
private def t32 : ShortTree := SN (some h33) t34 t35
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T,F,F,T,F] t32 = true := checkShortTree_node_of h33_ok t34_ok t35_ok
private def t36 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) (PL 7 0) (SL (DF 3)))) PF) PF)) PF) PF)
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T,F,F,T,T] t36 = true := rfl
private def t30 : ShortTree := SN (some h31) t32 t36
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T,F,F,T] t30 = true := checkShortTree_node_of h31_ok t32_ok t36_ok
private def t27 : ShortTree := SN (some h28) t29 t30
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T,F,F] t27 = true := checkShortTree_node_of h28_ok t29_ok t30_ok
private def t37 : ShortTree := (PL 3 1)
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T,F,T] t37 = true := rfl
private def t25 : ShortTree := SN (some h26) t27 t37
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T,F] t25 = true := checkShortTree_node_of h26_ok t27_ok t37_ok
private def t38 : ShortTree := (PL 3 1)
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T,T] t38 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t38
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [T] t23 = true := checkShortTree_node_of h24_ok t25_ok t38_ok
private def t21 : ShortTree := SN none t22 t23
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_1852 2 T [] t21 = true := checkShortTree_node_of rfl t22_ok t23_ok
private theorem st_1852_ok : ∃ st mv, certSigmaS10Tbl.get 1852 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1852) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t21) rfl (checkSigmaMove_freeze_of rfl rfl t21_ok)

private def sl3 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 1853 sl3 = true := rfl

private def st_1854 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T]] [T] [])] 1)
private def t40 : ShortTree := (PR 7 0)
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [F] t40 = true := rfl
private def h42 : HereWit := (DF 3)
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_1854 2 [T] h42 = true := rfl
private def h44 : HereWit := (DF 7)
private theorem h44_ok : checkHereWit certSigmaS10Tbl st_1854 2 [F,T] h44 = true := rfl
private def h46 : HereWit := (DF 7)
private theorem h46_ok : checkHereWit certSigmaS10Tbl st_1854 2 [F,F,T] h46 = true := rfl
private def t47 : ShortTree := PF
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [F,F,F,T] t47 = true := rfl
private def h49 : HereWit := (DF 7)
private theorem h49_ok : checkHereWit certSigmaS10Tbl st_1854 2 [T,F,F,T] h49 = true := rfl
private def t50 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PR 3 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [F,T,F,F,T] t50 = true := rfl
private def h52 : HereWit := (DF 3)
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_1854 2 [T,T,F,F,T] h52 = true := rfl
private def t53 : ShortTree := (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [F,T,T,F,F,T] t53 = true := rfl
private def t54 : ShortTree := PF
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [T,T,T,F,F,T] t54 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t54
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [T,T,F,F,T] t51 = true := checkShortTree_node_of h52_ok t53_ok t54_ok
private def t48 : ShortTree := SN (some h49) t50 t51
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [T,F,F,T] t48 = true := checkShortTree_node_of h49_ok t50_ok t51_ok
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [F,F,T] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t55 : ShortTree := (PR 7 0)
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [T,F,T] t55 = true := rfl
private def t43 : ShortTree := SN (some h44) t45 t55
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [F,T] t43 = true := checkShortTree_node_of h44_ok t45_ok t55_ok
private def t56 : ShortTree := (PR 3 2)
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [T,T] t56 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t56
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [T] t41 = true := checkShortTree_node_of h42_ok t43_ok t56_ok
private def t39 : ShortTree := SN none t40 t41
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_1854 2 F [] t39 = true := checkShortTree_node_of rfl t40_ok t41_ok
private theorem st_1854_ok : ∃ st mv, certSigmaS10Tbl.get 1854 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1854) (mv := MF 2 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t39) rfl (checkSigmaMove_freeze_of rfl rfl t39_ok)

private def sl4 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 1855 sl4 = true := rfl

private def st_1856 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 1)
private def t58 : ShortTree := (PR 7 0)
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [F] t58 = true := rfl
private def h60 : HereWit := (DF 3)
private theorem h60_ok : checkHereWit certSigmaS10Tbl st_1856 2 [T] h60 = true := rfl
private def h62 : HereWit := (DF 7)
private theorem h62_ok : checkHereWit certSigmaS10Tbl st_1856 2 [F,T] h62 = true := rfl
private def h64 : HereWit := (DF 7)
private theorem h64_ok : checkHereWit certSigmaS10Tbl st_1856 2 [F,F,T] h64 = true := rfl
private def t65 : ShortTree := PF
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [F,F,F,T] t65 = true := rfl
private def h67 : HereWit := (DF 7)
private theorem h67_ok : checkHereWit certSigmaS10Tbl st_1856 2 [T,F,F,T] h67 = true := rfl
private def t68 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 3 2) (SL (DF 3)))) PF) PF))) PF)
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [F,T,F,F,T] t68 = true := rfl
private def h70 : HereWit := (DF 3)
private theorem h70_ok : checkHereWit certSigmaS10Tbl st_1856 2 [T,T,F,F,T] h70 = true := rfl
private def t71 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [F,T,T,F,F,T] t71 = true := rfl
private def t72 : ShortTree := PF
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [T,T,T,F,F,T] t72 = true := rfl
private def t69 : ShortTree := SN (some h70) t71 t72
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [T,T,F,F,T] t69 = true := checkShortTree_node_of h70_ok t71_ok t72_ok
private def t66 : ShortTree := SN (some h67) t68 t69
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [T,F,F,T] t66 = true := checkShortTree_node_of h67_ok t68_ok t69_ok
private def t63 : ShortTree := SN (some h64) t65 t66
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [F,F,T] t63 = true := checkShortTree_node_of h64_ok t65_ok t66_ok
private def t73 : ShortTree := (PR 7 0)
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [T,F,T] t73 = true := rfl
private def t61 : ShortTree := SN (some h62) t63 t73
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [F,T] t61 = true := checkShortTree_node_of h62_ok t63_ok t73_ok
private def t74 : ShortTree := (PR 3 2)
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [T,T] t74 = true := rfl
private def t59 : ShortTree := SN (some h60) t61 t74
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [T] t59 = true := checkShortTree_node_of h60_ok t61_ok t74_ok
private def t57 : ShortTree := SN none t58 t59
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_1856 2 F [] t57 = true := checkShortTree_node_of rfl t58_ok t59_ok
private theorem st_1856_ok : ∃ st mv, certSigmaS10Tbl.get 1856 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1856) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t57) rfl (checkSigmaMove_freeze_of rfl rfl t57_ok)

private def sl5 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 2 T (LS (SW 2543 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (SN none (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 9)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 1857 sl5 = true := rfl

private def st_1859 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T]] [T] [])] 1)
private def t75 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_1859 1 T [] t75 = true := rfl
private theorem st_1859_ok : ∃ st mv, certSigmaS10Tbl.get 1859 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1859) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t75) rfl (checkSigmaMove_freeze_of rfl rfl t75_ok)

private def st_1860 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 1)
private def h78 : HereWit := (DF 4)
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_1860 1 [F] h78 = true := rfl
private def t79 : ShortTree := (PL 4 0)
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_1860 1 T [F,F] t79 = true := rfl
private def h81 : HereWit := (DF 4)
private theorem h81_ok : checkHereWit certSigmaS10Tbl st_1860 1 [F,T] h81 = true := rfl
private def t82 : ShortTree := (PL 2 1)
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_1860 1 T [F,T,F] t82 = true := rfl
private def t83 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])))) PF) PF))) (PL 4 0))) PF) PF)
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_1860 1 T [F,T,T] t83 = true := rfl
private def t80 : ShortTree := SN (some h81) t82 t83
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_1860 1 T [F,T] t80 = true := checkShortTree_node_of h81_ok t82_ok t83_ok
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_1860 1 T [F] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t84 : ShortTree := (PL 4 0)
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_1860 1 T [T] t84 = true := rfl
private def t76 : ShortTree := SN none t77 t84
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_1860 1 T [] t76 = true := checkShortTree_node_of rfl t77_ok t84_ok
private theorem st_1860_ok : ∃ st mv, certSigmaS10Tbl.get 1860 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1860) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t76) rfl (checkSigmaMove_freeze_of rfl rfl t76_ok)

private def sl6 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 1861 sl6 = true := rfl

private def st_1862 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T]] [T] [])] 1)
private def h87 : HereWit := (DF 4)
private theorem h87_ok : checkHereWit certSigmaS10Tbl st_1862 1 [F] h87 = true := rfl
private def h89 : HereWit := (DF 4)
private theorem h89_ok : checkHereWit certSigmaS10Tbl st_1862 1 [F,F] h89 = true := rfl
private def t90 : ShortTree := PF
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_1862 1 T [F,F,F] t90 = true := rfl
private def h92 : HereWit := (DF 4)
private theorem h92_ok : checkHereWit certSigmaS10Tbl st_1862 1 [F,F,T] h92 = true := rfl
private def t93 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 2545 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF) PF))) PF) PF)))
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_1862 1 T [F,F,T,F] t93 = true := rfl
private def t94 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2546 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 2547 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_1862 1 T [F,F,T,T] t94 = true := rfl
private def t91 : ShortTree := SN (some h92) t93 t94
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_1862 1 T [F,F,T] t91 = true := checkShortTree_node_of h92_ok t93_ok t94_ok
private def t88 : ShortTree := SN (some h89) t90 t91
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_1862 1 T [F,F] t88 = true := checkShortTree_node_of h89_ok t90_ok t91_ok
private def t95 : ShortTree := (PL 4 0)
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_1862 1 T [F,T] t95 = true := rfl
private def t86 : ShortTree := SN (some h87) t88 t95
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_1862 1 T [F] t86 = true := checkShortTree_node_of h87_ok t88_ok t95_ok
private def t96 : ShortTree := (PL 4 0)
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_1862 1 T [T] t96 = true := rfl
private def t85 : ShortTree := SN none t86 t96
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_1862 1 T [] t85 = true := checkShortTree_node_of rfl t86_ok t96_ok
private theorem st_1862_ok : ∃ st mv, certSigmaS10Tbl.get 1862 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1862) (mv := MF 1 T (LS (SW 2544 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t85) rfl (checkSigmaMove_freeze_of rfl rfl t85_ok)

private def st_1863 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 0)
private def h99 : HereWit := (DF 0)
private theorem h99_ok : checkHereWit certSigmaS10Tbl st_1863 0 [F] h99 = true := rfl
private def h101 : HereWit := (DF 0)
private theorem h101_ok : checkHereWit certSigmaS10Tbl st_1863 0 [F,F] h101 = true := rfl
private def t102 : ShortTree := PF
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_1863 0 T [F,F,F] t102 = true := rfl
private def h104 : HereWit := (DF 0)
private theorem h104_ok : checkHereWit certSigmaS10Tbl st_1863 0 [F,F,T] h104 = true := rfl
private def t105 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF)))
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_1863 0 T [F,F,T,F] t105 = true := rfl
private def t106 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2549 1 0 0 0 [1,2,0,4,3])))) (PL 1 0))) PF) PF)) PF) PF)
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_1863 0 T [F,F,T,T] t106 = true := rfl
private def t103 : ShortTree := SN (some h104) t105 t106
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_1863 0 T [F,F,T] t103 = true := checkShortTree_node_of h104_ok t105_ok t106_ok
private def t100 : ShortTree := SN (some h101) t102 t103
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_1863 0 T [F,F] t100 = true := checkShortTree_node_of h101_ok t102_ok t103_ok
private def t107 : ShortTree := (PL 0 0)
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_1863 0 T [F,T] t107 = true := rfl
private def t98 : ShortTree := SN (some h99) t100 t107
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_1863 0 T [F] t98 = true := checkShortTree_node_of h99_ok t100_ok t107_ok
private def t108 : ShortTree := (PL 0 0)
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_1863 0 T [T] t108 = true := rfl
private def t97 : ShortTree := SN none t98 t108
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_1863 0 T [] t97 = true := checkShortTree_node_of rfl t98_ok t108_ok
private theorem st_1863_ok : ∃ st mv, certSigmaS10Tbl.get 1863 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1863) (mv := MF 0 T (LS (SW 2548 0 1 0 0 [0,1,2,3,4,5,6,7])) t97) rfl (checkSigmaMove_freeze_of rfl rfl t97_ok)

private def st_1864 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 0)
private def h111 : HereWit := (DF 4)
private theorem h111_ok : checkHereWit certSigmaS10Tbl st_1864 1 [F] h111 = true := rfl
private def h113 : HereWit := (DF 4)
private theorem h113_ok : checkHereWit certSigmaS10Tbl st_1864 1 [F,F] h113 = true := rfl
private def t114 : ShortTree := PF
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_1864 1 T [F,F,F] t114 = true := rfl
private def h116 : HereWit := (DF 4)
private theorem h116_ok : checkHereWit certSigmaS10Tbl st_1864 1 [F,F,T] h116 = true := rfl
private def t117 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF)))
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_1864 1 T [F,F,T,F] t117 = true := rfl
private def t118 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 5))) (PL 5 0))) PF) PF)) PF) PF)
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_1864 1 T [F,F,T,T] t118 = true := rfl
private def t115 : ShortTree := SN (some h116) t117 t118
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_1864 1 T [F,F,T] t115 = true := checkShortTree_node_of h116_ok t117_ok t118_ok
private def t112 : ShortTree := SN (some h113) t114 t115
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_1864 1 T [F,F] t112 = true := checkShortTree_node_of h113_ok t114_ok t115_ok
private def t119 : ShortTree := (PL 4 0)
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_1864 1 T [F,T] t119 = true := rfl
private def t110 : ShortTree := SN (some h111) t112 t119
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_1864 1 T [F] t110 = true := checkShortTree_node_of h111_ok t112_ok t119_ok
private def t120 : ShortTree := (PL 4 0)
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_1864 1 T [T] t120 = true := rfl
private def t109 : ShortTree := SN none t110 t120
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_1864 1 T [] t109 = true := checkShortTree_node_of rfl t110_ok t120_ok
private theorem st_1864_ok : ∃ st mv, certSigmaS10Tbl.get 1864 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1864) (mv := MF 1 T (LS (SW 2550 1 0 0 0 [4,5,7,6,0,1,3,2])) t109) rfl (checkSigmaMove_freeze_of rfl rfl t109_ok)

private def st_1865 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 0)
private def t122 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (SN (some (DF 7)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2552 0 0 0 0 [0,4,1,2,3]))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_1865 1 F [F] t122 = true := rfl
private def t123 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) (PR 3 2))
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_1865 1 F [T] t123 = true := rfl
private def t121 : ShortTree := SN none t122 t123
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_1865 1 F [] t121 = true := checkShortTree_node_of rfl t122_ok t123_ok
private theorem st_1865_ok : ∃ st mv, certSigmaS10Tbl.get 1865 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1865) (mv := MF 1 F (LS (SW 2551 1 0 0 0 [4,5,7,6,0,1,3,2])) t121) rfl (checkSigmaMove_freeze_of rfl rfl t121_ok)

private def st_1866 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [T] [])] 1)
private def lst_1866 : SState := ⟨st_1866.frags, setBit4 st_1866.lmask 2⟩
private def d124_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0)]
private theorem d124_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1866 A0 0 T 5 d124_tl = true := rfl
private def d125 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d125_ok : checkDesubTree certSigmaS10Tbl lst_1866 (A0.setS 0 4) d125 = true := rfl
private def d124_l4 : List DesubTree := d125 :: d124_tl
private theorem d124_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1866 A0 0 T 4 d124_l4 = true := checkDesubChildren_cons_of d125_ok d124_tl_ok
private def d126 : DesubTree := (DL 0)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl lst_1866 (A0.setS 0 3) d126 = true := rfl
private def d124_l3 : List DesubTree := d126 :: d124_l4
private theorem d124_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1866 A0 0 T 3 d124_l3 = true := checkDesubChildren_cons_of d126_ok d124_l4_ok
private def d127 : DesubTree := (DL 0)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl lst_1866 (A0.setS 0 2) d127 = true := rfl
private def d124_l2 : List DesubTree := d127 :: d124_l3
private theorem d124_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1866 A0 0 T 2 d124_l2 = true := checkDesubChildren_cons_of d127_ok d124_l3_ok
private def d128 : DesubTree := (DL 0)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl lst_1866 (A0.setS 0 1) d128 = true := rfl
private def d124_l1 : List DesubTree := d128 :: d124_l2
private theorem d124_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1866 A0 0 T 1 d124_l1 = true := checkDesubChildren_cons_of d128_ok d124_l2_ok
private def d129 : DesubTree := (DL 0)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl lst_1866 (A0.setS 0 0) d129 = true := rfl
private def d124_l0 : List DesubTree := d129 :: d124_l1
private theorem d124_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1866 A0 0 T 0 d124_l0 = true := checkDesubChildren_cons_of d129_ok d124_l1_ok
private def d124 : DesubTree := BS 0 d124_l0
private theorem d124_ok : checkDesubTree certSigmaS10Tbl lst_1866 A0 d124 = true := checkDesubTree_branchS_of rfl d124_l0_ok
private def h132 : HereWit := (DF 7)
private theorem h132_ok : checkHereWit certSigmaS10Tbl st_1866 2 [F] h132 = true := rfl
private def t133 : ShortTree := (PL 7 0)
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,F] t133 = true := rfl
private def h135 : HereWit := (DF 7)
private theorem h135_ok : checkHereWit certSigmaS10Tbl st_1866 2 [F,T] h135 = true := rfl
private def t136 : ShortTree := (PL 3 1)
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,F] t136 = true := rfl
private def h138 : HereWit := (DF 3)
private theorem h138_ok : checkHereWit certSigmaS10Tbl st_1866 2 [F,T,T] h138 = true := rfl
private def h140 : HereWit := (DF 3)
private theorem h140_ok : checkHereWit certSigmaS10Tbl st_1866 2 [F,T,T,F] h140 = true := rfl
private def h142 : HereWit := (DF 7)
private theorem h142_ok : checkHereWit certSigmaS10Tbl st_1866 2 [F,T,T,F,F] h142 = true := rfl
private def t143 : ShortTree := PF
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F,F,F] t143 = true := rfl
private def h145 : HereWit := (DF 7)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_1866 2 [F,T,T,F,F,T] h145 = true := rfl
private def t146 : ShortTree := (PL 7 0)
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F,F,T,F] t146 = true := rfl
private def h148 : HereWit := (DF 3)
private theorem h148_ok : checkHereWit certSigmaS10Tbl st_1866 2 [F,T,T,F,F,T,T] h148 = true := rfl
private def h150 : HereWit := (DF 3)
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_1866 2 [F,T,T,F,F,T,T,F] h150 = true := rfl
private def t151 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F,F,T,T,F,F] t151 = true := rfl
private def t152 : ShortTree := PF
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F,F,T,T,F,T] t152 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t152
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F,F,T,T,F] t149 = true := checkShortTree_node_of h150_ok t151_ok t152_ok
private def t153 : ShortTree := PF
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F,F,T,T,T] t153 = true := rfl
private def t147 : ShortTree := SN (some h148) t149 t153
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F,F,T,T] t147 = true := checkShortTree_node_of h148_ok t149_ok t153_ok
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F,F,T] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t141 : ShortTree := SN (some h142) t143 t144
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F,F] t141 = true := checkShortTree_node_of h142_ok t143_ok t144_ok
private def t154 : ShortTree := PF
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F,T] t154 = true := rfl
private def t139 : ShortTree := SN (some h140) t141 t154
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,F] t139 = true := checkShortTree_node_of h140_ok t141_ok t154_ok
private def t155 : ShortTree := PF
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T,T] t155 = true := rfl
private def t137 : ShortTree := SN (some h138) t139 t155
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T,T] t137 = true := checkShortTree_node_of h138_ok t139_ok t155_ok
private def t134 : ShortTree := SN (some h135) t136 t137
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F,T] t134 = true := checkShortTree_node_of h135_ok t136_ok t137_ok
private def t131 : ShortTree := SN (some h132) t133 t134
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [F] t131 = true := checkShortTree_node_of h132_ok t133_ok t134_ok
private def h157 : HereWit := (DF 3)
private theorem h157_ok : checkHereWit certSigmaS10Tbl st_1866 2 [T] h157 = true := rfl
private def h159 : HereWit := (DF 3)
private theorem h159_ok : checkHereWit certSigmaS10Tbl st_1866 2 [T,F] h159 = true := rfl
private def h161 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h161_ok : checkHereWit certSigmaS10Tbl st_1866 2 [T,F,F] h161 = true := rfl
private def t162 : ShortTree := PF
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,F] t162 = true := rfl
private def h164 : HereWit := (DF 7)
private theorem h164_ok : checkHereWit certSigmaS10Tbl st_1866 2 [T,F,F,T] h164 = true := rfl
private def h166 : HereWit := (DF 7)
private theorem h166_ok : checkHereWit certSigmaS10Tbl st_1866 2 [T,F,F,T,F] h166 = true := rfl
private def h168 : HereWit := (DF 7)
private theorem h168_ok : checkHereWit certSigmaS10Tbl st_1866 2 [T,F,F,T,F,F] h168 = true := rfl
private def t169 : ShortTree := PF
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T,F,F,F] t169 = true := rfl
private def h171 : HereWit := (DF 7)
private theorem h171_ok : checkHereWit certSigmaS10Tbl st_1866 2 [T,F,F,T,F,F,T] h171 = true := rfl
private def h173 : HereWit := (DF 7)
private theorem h173_ok : checkHereWit certSigmaS10Tbl st_1866 2 [T,F,F,T,F,F,T,F] h173 = true := rfl
private def t174 : ShortTree := PF
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T,F,F,T,F,F] t174 = true := rfl
private def t175 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T,F,F,T,F,T] t175 = true := rfl
private def t172 : ShortTree := SN (some h173) t174 t175
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T,F,F,T,F] t172 = true := checkShortTree_node_of h173_ok t174_ok t175_ok
private def t176 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T,F,F,T,T] t176 = true := rfl
private def t170 : ShortTree := SN (some h171) t172 t176
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T,F,F,T] t170 = true := checkShortTree_node_of h171_ok t172_ok t176_ok
private def t167 : ShortTree := SN (some h168) t169 t170
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T,F,F] t167 = true := checkShortTree_node_of h168_ok t169_ok t170_ok
private def t177 : ShortTree := (PL 7 0)
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T,F,T] t177 = true := rfl
private def t165 : ShortTree := SN (some h166) t167 t177
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T,F] t165 = true := checkShortTree_node_of h166_ok t167_ok t177_ok
private def t178 : ShortTree := (PL 7 0)
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T,T] t178 = true := rfl
private def t163 : ShortTree := SN (some h164) t165 t178
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F,T] t163 = true := checkShortTree_node_of h164_ok t165_ok t178_ok
private def t160 : ShortTree := SN (some h161) t162 t163
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,F] t160 = true := checkShortTree_node_of h161_ok t162_ok t163_ok
private def t179 : ShortTree := (PL 3 1)
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F,T] t179 = true := rfl
private def t158 : ShortTree := SN (some h159) t160 t179
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,F] t158 = true := checkShortTree_node_of h159_ok t160_ok t179_ok
private def t180 : ShortTree := (PL 3 1)
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T,T] t180 = true := rfl
private def t156 : ShortTree := SN (some h157) t158 t180
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [T] t156 = true := checkShortTree_node_of h157_ok t158_ok t180_ok
private def t130 : ShortTree := SN none t131 t156
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_1866 2 T [] t130 = true := checkShortTree_node_of rfl t131_ok t156_ok
private theorem st_1866_ok : ∃ st mv, certSigmaS10Tbl.get 1866 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1866) (mv := MF 2 T (LD d124) t130) rfl (checkSigmaMove_freeze_of rfl d124_ok t130_ok)

private def sl7 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 1867 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 1869 sl8 = true := rfl

private def st_1870 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def h183 : HereWit := (DF 7)
private theorem h183_ok : checkHereWit certSigmaS10Tbl st_1870 2 [F] h183 = true := rfl
private def h185 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h185_ok : checkHereWit certSigmaS10Tbl st_1870 2 [F,F] h185 = true := rfl
private def t186 : ShortTree := PF
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F,F] t186 = true := rfl
private def h188 : HereWit := (DF 7)
private theorem h188_ok : checkHereWit certSigmaS10Tbl st_1870 2 [F,F,T] h188 = true := rfl
private def h190 : HereWit := (DF 7)
private theorem h190_ok : checkHereWit certSigmaS10Tbl st_1870 2 [F,F,T,F] h190 = true := rfl
private def h192 : HereWit := (DF 7)
private theorem h192_ok : checkHereWit certSigmaS10Tbl st_1870 2 [F,F,T,F,F] h192 = true := rfl
private def t193 : ShortTree := PF
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F,T,F,F,F] t193 = true := rfl
private def h195 : HereWit := (DF 7)
private theorem h195_ok : checkHereWit certSigmaS10Tbl st_1870 2 [F,F,T,F,F,T] h195 = true := rfl
private def t196 : ShortTree := (SN (some (DF 7)) PF (SN (some (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)))
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F,T,F,F,T,F] t196 = true := rfl
private def t197 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF)
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F,T,F,F,T,T] t197 = true := rfl
private def t194 : ShortTree := SN (some h195) t196 t197
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F,T,F,F,T] t194 = true := checkShortTree_node_of h195_ok t196_ok t197_ok
private def t191 : ShortTree := SN (some h192) t193 t194
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F,T,F,F] t191 = true := checkShortTree_node_of h192_ok t193_ok t194_ok
private def t198 : ShortTree := (PL 7 0)
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F,T,F,T] t198 = true := rfl
private def t189 : ShortTree := SN (some h190) t191 t198
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F,T,F] t189 = true := checkShortTree_node_of h190_ok t191_ok t198_ok
private def t199 : ShortTree := (PL 7 0)
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F,T,T] t199 = true := rfl
private def t187 : ShortTree := SN (some h188) t189 t199
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F,T] t187 = true := checkShortTree_node_of h188_ok t189_ok t199_ok
private def t184 : ShortTree := SN (some h185) t186 t187
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,F] t184 = true := checkShortTree_node_of h185_ok t186_ok t187_ok
private def t200 : ShortTree := (PL 7 0)
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F,T] t200 = true := rfl
private def t182 : ShortTree := SN (some h183) t184 t200
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [F] t182 = true := checkShortTree_node_of h183_ok t184_ok t200_ok
private def t201 : ShortTree := (PL 7 0)
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [T] t201 = true := rfl
private def t181 : ShortTree := SN none t182 t201
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_1870 2 T [] t181 = true := checkShortTree_node_of rfl t182_ok t201_ok
private theorem st_1870_ok : ∃ st mv, certSigmaS10Tbl.get 1870 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1870) (mv := MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t181) rfl (checkSigmaMove_freeze_of rfl rfl t181_ok)

private def st_1871 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [T] [])] 1)
private def t203 : ShortTree := (PL 4 0)
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_1871 1 T [F] t203 = true := rfl
private def h205 : HereWit := (DF 2)
private theorem h205_ok : checkHereWit certSigmaS10Tbl st_1871 1 [T] h205 = true := rfl
private def h207 : HereWit := (DF 2)
private theorem h207_ok : checkHereWit certSigmaS10Tbl st_1871 1 [T,F] h207 = true := rfl
private def t208 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF)))
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_1871 1 T [T,F,F] t208 = true := rfl
private def t209 : ShortTree := (PL 2 1)
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_1871 1 T [T,F,T] t209 = true := rfl
private def t206 : ShortTree := SN (some h207) t208 t209
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_1871 1 T [T,F] t206 = true := checkShortTree_node_of h207_ok t208_ok t209_ok
private def t210 : ShortTree := (PL 2 1)
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_1871 1 T [T,T] t210 = true := rfl
private def t204 : ShortTree := SN (some h205) t206 t210
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_1871 1 T [T] t204 = true := checkShortTree_node_of h205_ok t206_ok t210_ok
private def t202 : ShortTree := SN none t203 t204
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_1871 1 T [] t202 = true := checkShortTree_node_of rfl t203_ok t204_ok
private theorem st_1871_ok : ∃ st mv, certSigmaS10Tbl.get 1871 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1871) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t202) rfl (checkSigmaMove_freeze_of rfl rfl t202_ok)

private def sl9 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 1872 sl9 = true := rfl

private def st_1873 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] [])] 1)
private def t211 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2554 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_1873 1 T [] t211 = true := rfl
private theorem st_1873_ok : ∃ st mv, certSigmaS10Tbl.get 1873 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1873) (mv := MF 1 T (LS (SW 2553 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t211) rfl (checkSigmaMove_freeze_of rfl rfl t211_ok)

private def sl10 : List SigmaMove := [
  (MF 0 T (LS (SW 2555 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 1874 sl10 = true := rfl

private def st_1875 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 1)
private def h214 : HereWit := (DF 4)
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_1875 1 [F] h214 = true := rfl
private def h216 : HereWit := (DF 4)
private theorem h216_ok : checkHereWit certSigmaS10Tbl st_1875 1 [F,F] h216 = true := rfl
private def t217 : ShortTree := PF
private theorem t217_ok : checkShortTree certSigmaS10Tbl st_1875 1 T [F,F,F] t217 = true := rfl
private def h219 : HereWit := (DF 4)
private theorem h219_ok : checkHereWit certSigmaS10Tbl st_1875 1 [F,F,T] h219 = true := rfl
private def t220 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 2545 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_1875 1 T [F,F,T,F] t220 = true := rfl
private def t221 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 2557 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_1875 1 T [F,F,T,T] t221 = true := rfl
private def t218 : ShortTree := SN (some h219) t220 t221
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_1875 1 T [F,F,T] t218 = true := checkShortTree_node_of h219_ok t220_ok t221_ok
private def t215 : ShortTree := SN (some h216) t217 t218
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_1875 1 T [F,F] t215 = true := checkShortTree_node_of h216_ok t217_ok t218_ok
private def t222 : ShortTree := (PL 4 0)
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_1875 1 T [F,T] t222 = true := rfl
private def t213 : ShortTree := SN (some h214) t215 t222
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_1875 1 T [F] t213 = true := checkShortTree_node_of h214_ok t215_ok t222_ok
private def t223 : ShortTree := (PL 4 0)
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_1875 1 T [T] t223 = true := rfl
private def t212 : ShortTree := SN none t213 t223
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_1875 1 T [] t212 = true := checkShortTree_node_of rfl t213_ok t223_ok
private theorem st_1875_ok : ∃ st mv, certSigmaS10Tbl.get 1875 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1875) (mv := MF 1 T (LS (SW 2556 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t212) rfl (checkSigmaMove_freeze_of rfl rfl t212_ok)

private def st_1876 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 0)
private def t225 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_1876 0 F [F] t225 = true := rfl
private def t226 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2559 1 0 0 0 [0,1,2,3,4]))) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_1876 0 F [T] t226 = true := rfl
private def t224 : ShortTree := SN none t225 t226
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_1876 0 F [] t224 = true := checkShortTree_node_of rfl t225_ok t226_ok
private theorem st_1876_ok : ∃ st mv, certSigmaS10Tbl.get 1876 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1876) (mv := MF 0 F (LS (SW 2558 0 1 0 0 [0,1,2,3,4,5,6,7])) t224) rfl (checkSigmaMove_freeze_of rfl rfl t224_ok)

private def st_1877 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T]] [T] [])] 1)
private def h229 : HereWit := (DF 7)
private theorem h229_ok : checkHereWit certSigmaS10Tbl st_1877 2 [F] h229 = true := rfl
private def h231 : HereWit := (DF 7)
private theorem h231_ok : checkHereWit certSigmaS10Tbl st_1877 2 [F,F] h231 = true := rfl
private def t232 : ShortTree := PF
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_1877 2 T [F,F,F] t232 = true := rfl
private def h234 : HereWit := (DF 7)
private theorem h234_ok : checkHereWit certSigmaS10Tbl st_1877 2 [F,F,T] h234 = true := rfl
private def t235 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 2561 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (HS (SW 2562 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF (SL (DF 3)))) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF))) PF) PF)))
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_1877 2 T [F,F,T,F] t235 = true := rfl
private def t236 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SL (DF 7))) (PL 7 0))) PF) PF)) PF) PF)
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_1877 2 T [F,F,T,T] t236 = true := rfl
private def t233 : ShortTree := SN (some h234) t235 t236
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_1877 2 T [F,F,T] t233 = true := checkShortTree_node_of h234_ok t235_ok t236_ok
private def t230 : ShortTree := SN (some h231) t232 t233
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_1877 2 T [F,F] t230 = true := checkShortTree_node_of h231_ok t232_ok t233_ok
private def t237 : ShortTree := (PL 7 0)
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_1877 2 T [F,T] t237 = true := rfl
private def t228 : ShortTree := SN (some h229) t230 t237
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_1877 2 T [F] t228 = true := checkShortTree_node_of h229_ok t230_ok t237_ok
private def t238 : ShortTree := (PL 7 0)
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_1877 2 T [T] t238 = true := rfl
private def t227 : ShortTree := SN none t228 t238
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_1877 2 T [] t227 = true := checkShortTree_node_of rfl t228_ok t238_ok
private theorem st_1877_ok : ∃ st mv, certSigmaS10Tbl.get 1877 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1877) (mv := MF 2 T (LS (SW 2560 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t227) rfl (checkSigmaMove_freeze_of rfl rfl t227_ok)

private def st_1878 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 1)
private def lst_1878 : SState := ⟨st_1878.frags, setBit4 st_1878.lmask 2⟩
private def d239_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d239_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1878 A0 0 T 5 d239_tl = true := rfl
private def d240 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d240_ok : checkDesubTree certSigmaS10Tbl lst_1878 (A0.setS 0 4) d240 = true := rfl
private def d239_l4 : List DesubTree := d240 :: d239_tl
private theorem d239_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1878 A0 0 T 4 d239_l4 = true := checkDesubChildren_cons_of d240_ok d239_tl_ok
private def d241 : DesubTree := (DL 0)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl lst_1878 (A0.setS 0 3) d241 = true := rfl
private def d239_l3 : List DesubTree := d241 :: d239_l4
private theorem d239_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1878 A0 0 T 3 d239_l3 = true := checkDesubChildren_cons_of d241_ok d239_l4_ok
private def d242 : DesubTree := (DL 0)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl lst_1878 (A0.setS 0 2) d242 = true := rfl
private def d239_l2 : List DesubTree := d242 :: d239_l3
private theorem d239_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1878 A0 0 T 2 d239_l2 = true := checkDesubChildren_cons_of d242_ok d239_l3_ok
private def d243 : DesubTree := (DL 0)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl lst_1878 (A0.setS 0 1) d243 = true := rfl
private def d239_l1 : List DesubTree := d243 :: d239_l2
private theorem d239_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1878 A0 0 T 1 d239_l1 = true := checkDesubChildren_cons_of d243_ok d239_l2_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl lst_1878 (A0.setS 0 0) d244 = true := rfl
private def d239_l0 : List DesubTree := d244 :: d239_l1
private theorem d239_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1878 A0 0 T 0 d239_l0 = true := checkDesubChildren_cons_of d244_ok d239_l1_ok
private def d239 : DesubTree := BS 0 d239_l0
private theorem d239_ok : checkDesubTree certSigmaS10Tbl lst_1878 A0 d239 = true := checkDesubTree_branchS_of rfl d239_l0_ok
private def h247 : HereWit := (DF 7)
private theorem h247_ok : checkHereWit certSigmaS10Tbl st_1878 2 [F] h247 = true := rfl
private def t248 : ShortTree := (PL 7 0)
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,F] t248 = true := rfl
private def h250 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h250_ok : checkHereWit certSigmaS10Tbl st_1878 2 [F,T] h250 = true := rfl
private def t251 : ShortTree := (PL 3 1)
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,F] t251 = true := rfl
private def h253 : HereWit := (DF 3)
private theorem h253_ok : checkHereWit certSigmaS10Tbl st_1878 2 [F,T,T] h253 = true := rfl
private def h255 : HereWit := (DF 3)
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_1878 2 [F,T,T,F] h255 = true := rfl
private def h257 : HereWit := (DF 7)
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_1878 2 [F,T,T,F,F] h257 = true := rfl
private def t258 : ShortTree := PF
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F,F,F] t258 = true := rfl
private def h260 : HereWit := (DF 7)
private theorem h260_ok : checkHereWit certSigmaS10Tbl st_1878 2 [F,T,T,F,F,T] h260 = true := rfl
private def h262 : HereWit := (DF 7)
private theorem h262_ok : checkHereWit certSigmaS10Tbl st_1878 2 [F,T,T,F,F,T,F] h262 = true := rfl
private def t263 : ShortTree := (PL 3 1)
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F,F,T,F,F] t263 = true := rfl
private def h265 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]))
private theorem h265_ok : checkHereWit certSigmaS10Tbl st_1878 2 [F,T,T,F,F,T,F,T] h265 = true := rfl
private def t266 : ShortTree := PF
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F,F,T,F,T,F] t266 = true := rfl
private def t267 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F,F,T,F,T,T] t267 = true := rfl
private def t264 : ShortTree := SN (some h265) t266 t267
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F,F,T,F,T] t264 = true := checkShortTree_node_of h265_ok t266_ok t267_ok
private def t261 : ShortTree := SN (some h262) t263 t264
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F,F,T,F] t261 = true := checkShortTree_node_of h262_ok t263_ok t264_ok
private def t268 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF)
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F,F,T,T] t268 = true := rfl
private def t259 : ShortTree := SN (some h260) t261 t268
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F,F,T] t259 = true := checkShortTree_node_of h260_ok t261_ok t268_ok
private def t256 : ShortTree := SN (some h257) t258 t259
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F,F] t256 = true := checkShortTree_node_of h257_ok t258_ok t259_ok
private def t269 : ShortTree := PF
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F,T] t269 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t269
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,F] t254 = true := checkShortTree_node_of h255_ok t256_ok t269_ok
private def t270 : ShortTree := PF
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T,T] t270 = true := rfl
private def t252 : ShortTree := SN (some h253) t254 t270
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T,T] t252 = true := checkShortTree_node_of h253_ok t254_ok t270_ok
private def t249 : ShortTree := SN (some h250) t251 t252
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F,T] t249 = true := checkShortTree_node_of h250_ok t251_ok t252_ok
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [F] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def t271 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 3 1)) (PL 3 1))
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [T] t271 = true := rfl
private def t245 : ShortTree := SN none t246 t271
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_1878 2 T [] t245 = true := checkShortTree_node_of rfl t246_ok t271_ok
private theorem st_1878_ok : ∃ st mv, certSigmaS10Tbl.get 1878 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1878) (mv := MF 2 T (LD d239) t245) rfl (checkSigmaMove_freeze_of rfl d239_ok t245_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 1879 sl11 = true := rfl

private def st_1881 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t272 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_1881 1 T [] t272 = true := rfl
private theorem st_1881_ok : ∃ st mv, certSigmaS10Tbl.get 1881 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1881) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t272) rfl (checkSigmaMove_freeze_of rfl rfl t272_ok)

private def st_1882 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 1)
private def t274 : ShortTree := (PL 7 0)
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [F] t274 = true := rfl
private def h276 : HereWit := (DF 3)
private theorem h276_ok : checkHereWit certSigmaS10Tbl st_1882 2 [T] h276 = true := rfl
private def h278 : HereWit := (DF 3)
private theorem h278_ok : checkHereWit certSigmaS10Tbl st_1882 2 [T,F] h278 = true := rfl
private def h280 : HereWit := (DF 7)
private theorem h280_ok : checkHereWit certSigmaS10Tbl st_1882 2 [T,F,F] h280 = true := rfl
private def t281 : ShortTree := PF
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T,F,F,F] t281 = true := rfl
private def h283 : HereWit := (DF 7)
private theorem h283_ok : checkHereWit certSigmaS10Tbl st_1882 2 [T,F,F,T] h283 = true := rfl
private def h285 : HereWit := (DF 7)
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_1882 2 [T,F,F,T,F] h285 = true := rfl
private def t286 : ShortTree := (PL 7 0)
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T,F,F,T,F,F] t286 = true := rfl
private def t287 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF))
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T,F,F,T,F,T] t287 = true := rfl
private def t284 : ShortTree := SN (some h285) t286 t287
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T,F,F,T,F] t284 = true := checkShortTree_node_of h285_ok t286_ok t287_ok
private def t288 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SL (DF 3)))) PF) PF)) PF) PF)
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T,F,F,T,T] t288 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t288
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T,F,F,T] t282 = true := checkShortTree_node_of h283_ok t284_ok t288_ok
private def t279 : ShortTree := SN (some h280) t281 t282
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T,F,F] t279 = true := checkShortTree_node_of h280_ok t281_ok t282_ok
private def t289 : ShortTree := (PL 3 1)
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T,F,T] t289 = true := rfl
private def t277 : ShortTree := SN (some h278) t279 t289
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T,F] t277 = true := checkShortTree_node_of h278_ok t279_ok t289_ok
private def t290 : ShortTree := (PL 3 1)
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T,T] t290 = true := rfl
private def t275 : ShortTree := SN (some h276) t277 t290
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [T] t275 = true := checkShortTree_node_of h276_ok t277_ok t290_ok
private def t273 : ShortTree := SN none t274 t275
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_1882 2 T [] t273 = true := checkShortTree_node_of rfl t274_ok t275_ok
private theorem st_1882_ok : ∃ st mv, certSigmaS10Tbl.get 1882 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1882) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)])) t273) rfl (checkSigmaMove_freeze_of rfl rfl t273_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 1883 sl12 = true := rfl

private def st_1884 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 1)
private def h293 : HereWit := (DF 7)
private theorem h293_ok : checkHereWit certSigmaS10Tbl st_1884 2 [F] h293 = true := rfl
private def h295 : HereWit := (DF 7)
private theorem h295_ok : checkHereWit certSigmaS10Tbl st_1884 2 [F,F] h295 = true := rfl
private def t296 : ShortTree := PF
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_1884 2 T [F,F,F] t296 = true := rfl
private def h298 : HereWit := (DF 7)
private theorem h298_ok : checkHereWit certSigmaS10Tbl st_1884 2 [F,F,T] h298 = true := rfl
private def t299 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (HS (SW 2564 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (HS (SW 2565 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF) PF))) PF) PF)))
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_1884 2 T [F,F,T,F] t299 = true := rfl
private def t300 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_1884 2 T [F,F,T,T] t300 = true := rfl
private def t297 : ShortTree := SN (some h298) t299 t300
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_1884 2 T [F,F,T] t297 = true := checkShortTree_node_of h298_ok t299_ok t300_ok
private def t294 : ShortTree := SN (some h295) t296 t297
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_1884 2 T [F,F] t294 = true := checkShortTree_node_of h295_ok t296_ok t297_ok
private def t301 : ShortTree := (PL 7 0)
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_1884 2 T [F,T] t301 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t301
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_1884 2 T [F] t292 = true := checkShortTree_node_of h293_ok t294_ok t301_ok
private def t302 : ShortTree := (PL 7 0)
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_1884 2 T [T] t302 = true := rfl
private def t291 : ShortTree := SN none t292 t302
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_1884 2 T [] t291 = true := checkShortTree_node_of rfl t292_ok t302_ok
private theorem st_1884_ok : ∃ st mv, certSigmaS10Tbl.get 1884 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1884) (mv := MF 2 T (LS (SW 2563 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t291) rfl (checkSigmaMove_freeze_of rfl rfl t291_ok)

private def st_1885 : SState := (SS [(SF [0] [] [T,F,T,T] [T,F,T]),(SF [0,0] [[T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T] [T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T]] [T] [])] 1)
private def h305 : HereWit := (DF 4)
private theorem h305_ok : checkHereWit certSigmaS10Tbl st_1885 1 [F] h305 = true := rfl
private def h307 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h307_ok : checkHereWit certSigmaS10Tbl st_1885 1 [F,F] h307 = true := rfl
private def t308 : ShortTree := PF
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_1885 1 T [F,F,F] t308 = true := rfl
private def h310 : HereWit := (DF 4)
private theorem h310_ok : checkHereWit certSigmaS10Tbl st_1885 1 [F,F,T] h310 = true := rfl
private def t311 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_1885 1 T [F,F,T,F] t311 = true := rfl
private def t312 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_1885 1 T [F,F,T,T] t312 = true := rfl
private def t309 : ShortTree := SN (some h310) t311 t312
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_1885 1 T [F,F,T] t309 = true := checkShortTree_node_of h310_ok t311_ok t312_ok
private def t306 : ShortTree := SN (some h307) t308 t309
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_1885 1 T [F,F] t306 = true := checkShortTree_node_of h307_ok t308_ok t309_ok
private def t313 : ShortTree := (PL 4 0)
private theorem t313_ok : checkShortTree certSigmaS10Tbl st_1885 1 T [F,T] t313 = true := rfl
private def t304 : ShortTree := SN (some h305) t306 t313
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_1885 1 T [F] t304 = true := checkShortTree_node_of h305_ok t306_ok t313_ok
private def t314 : ShortTree := (PL 4 0)
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_1885 1 T [T] t314 = true := rfl
private def t303 : ShortTree := SN none t304 t314
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_1885 1 T [] t303 = true := checkShortTree_node_of rfl t304_ok t314_ok
private theorem st_1885_ok : ∃ st mv, certSigmaS10Tbl.get 1885 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1885) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t303) rfl (checkSigmaMove_freeze_of rfl rfl t303_ok)

private def st_1886 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T]] [T] [])] 1)
private def h317 : HereWit := (DF 4)
private theorem h317_ok : checkHereWit certSigmaS10Tbl st_1886 1 [F] h317 = true := rfl
private def h319 : HereWit := (DF 4)
private theorem h319_ok : checkHereWit certSigmaS10Tbl st_1886 1 [F,F] h319 = true := rfl
private def t320 : ShortTree := PF
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_1886 1 F [F,F,F] t320 = true := rfl
private def h322 : HereWit := (DF 4)
private theorem h322_ok : checkHereWit certSigmaS10Tbl st_1886 1 [T,F,F] h322 = true := rfl
private def t323 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 2567 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (HS (SW 2568 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF))) PF) PF))) PF)
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_1886 1 F [F,T,F,F] t323 = true := rfl
private def t324 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 2569 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_1886 1 F [T,T,F,F] t324 = true := rfl
private def t321 : ShortTree := SN (some h322) t323 t324
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_1886 1 F [T,F,F] t321 = true := checkShortTree_node_of h322_ok t323_ok t324_ok
private def t318 : ShortTree := SN (some h319) t320 t321
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_1886 1 F [F,F] t318 = true := checkShortTree_node_of h319_ok t320_ok t321_ok
private def t325 : ShortTree := (PR 4 0)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_1886 1 F [T,F] t325 = true := rfl
private def t316 : ShortTree := SN (some h317) t318 t325
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_1886 1 F [F] t316 = true := checkShortTree_node_of h317_ok t318_ok t325_ok
private def t326 : ShortTree := (PR 4 0)
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_1886 1 F [T] t326 = true := rfl
private def t315 : ShortTree := SN none t316 t326
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_1886 1 F [] t315 = true := checkShortTree_node_of rfl t316_ok t326_ok
private theorem st_1886_ok : ∃ st mv, certSigmaS10Tbl.get 1886 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1886) (mv := MF 1 F (LS (SW 2566 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t315) rfl (checkSigmaMove_freeze_of rfl rfl t315_ok)

private def st_1887 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 0)
private def h329 : HereWit := (DF 4)
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_1887 1 [F] h329 = true := rfl
private def h331 : HereWit := (DF 4)
private theorem h331_ok : checkHereWit certSigmaS10Tbl st_1887 1 [F,F] h331 = true := rfl
private def t332 : ShortTree := PF
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_1887 1 F [F,F,F] t332 = true := rfl
private def h334 : HereWit := (DF 4)
private theorem h334_ok : checkHereWit certSigmaS10Tbl st_1887 1 [T,F,F] h334 = true := rfl
private def t335 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF))) PF)
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_1887 1 F [F,T,F,F] t335 = true := rfl
private def t336 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 5))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_1887 1 F [T,T,F,F] t336 = true := rfl
private def t333 : ShortTree := SN (some h334) t335 t336
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_1887 1 F [T,F,F] t333 = true := checkShortTree_node_of h334_ok t335_ok t336_ok
private def t330 : ShortTree := SN (some h331) t332 t333
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_1887 1 F [F,F] t330 = true := checkShortTree_node_of h331_ok t332_ok t333_ok
private def t337 : ShortTree := (PR 4 0)
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_1887 1 F [T,F] t337 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t337
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_1887 1 F [F] t328 = true := checkShortTree_node_of h329_ok t330_ok t337_ok
private def t338 : ShortTree := (PR 4 0)
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_1887 1 F [T] t338 = true := rfl
private def t327 : ShortTree := SN none t328 t338
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_1887 1 F [] t327 = true := checkShortTree_node_of rfl t328_ok t338_ok
private theorem st_1887_ok : ∃ st mv, certSigmaS10Tbl.get 1887 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1887) (mv := MF 1 F (LS (SW 2570 1 0 0 0 [4,5,7,6,0,1,3,2])) t327) rfl (checkSigmaMove_freeze_of rfl rfl t327_ok)

private def st_1888 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 0)
private def h341 : HereWit := (DF 0)
private theorem h341_ok : checkHereWit certSigmaS10Tbl st_1888 0 [F] h341 = true := rfl
private def h343 : HereWit := (DF 0)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_1888 0 [F,F] h343 = true := rfl
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_1888 0 F [F,F,F] t344 = true := rfl
private def h346 : HereWit := (DF 0)
private theorem h346_ok : checkHereWit certSigmaS10Tbl st_1888 0 [T,F,F] h346 = true := rfl
private def t347 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_1888 0 F [F,T,F,F] t347 = true := rfl
private def t348 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2572 1 0 0 0 [1,2,0,4,3])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_1888 0 F [T,T,F,F] t348 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t348
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_1888 0 F [T,F,F] t345 = true := checkShortTree_node_of h346_ok t347_ok t348_ok
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_1888 0 F [F,F] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t349 : ShortTree := (PR 0 0)
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_1888 0 F [T,F] t349 = true := rfl
private def t340 : ShortTree := SN (some h341) t342 t349
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_1888 0 F [F] t340 = true := checkShortTree_node_of h341_ok t342_ok t349_ok
private def t350 : ShortTree := (PR 0 0)
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_1888 0 F [T] t350 = true := rfl
private def t339 : ShortTree := SN none t340 t350
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_1888 0 F [] t339 = true := checkShortTree_node_of rfl t340_ok t350_ok
private theorem st_1888_ok : ∃ st mv, certSigmaS10Tbl.get 1888 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1888) (mv := MF 0 F (LS (SW 2571 0 1 0 0 [0,1,2,3,4,5,6,7])) t339) rfl (checkSigmaMove_freeze_of rfl rfl t339_ok)

private def st_1889 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 0)
private def h353 : HereWit := (DF 4)
private theorem h353_ok : checkHereWit certSigmaS10Tbl st_1889 1 [F] h353 = true := rfl
private def h355 : HereWit := (DF 4)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_1889 1 [F,F] h355 = true := rfl
private def t356 : ShortTree := PF
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_1889 1 F [F,F,F] t356 = true := rfl
private def h358 : HereWit := (DF 4)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_1889 1 [T,F,F] h358 = true := rfl
private def t359 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 3)) (SL (HS (SW 2574 0 0 0 0 [0,4,1,2,3]))) PF))) PF) PF))) PF)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_1889 1 F [F,T,F,F] t359 = true := rfl
private def t360 : ShortTree := (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_1889 1 F [T,T,F,F] t360 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_1889 1 F [T,F,F] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_1889 1 F [F,F] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t361 : ShortTree := (PR 4 0)
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_1889 1 F [T,F] t361 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t361
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_1889 1 F [F] t352 = true := checkShortTree_node_of h353_ok t354_ok t361_ok
private def t362 : ShortTree := (PR 4 0)
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_1889 1 F [T] t362 = true := rfl
private def t351 : ShortTree := SN none t352 t362
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_1889 1 F [] t351 = true := checkShortTree_node_of rfl t352_ok t362_ok
private theorem st_1889_ok : ∃ st mv, certSigmaS10Tbl.get 1889 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1889) (mv := MF 1 F (LS (SW 2573 1 0 0 0 [4,5,7,6,0,1,3,2])) t351) rfl (checkSigmaMove_freeze_of rfl rfl t351_ok)

private def st_1890 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T]] [T] [])] 1)
private def h365 : HereWit := (DF 7)
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_1890 2 [F] h365 = true := rfl
private def h367 : HereWit := (DF 7)
private theorem h367_ok : checkHereWit certSigmaS10Tbl st_1890 2 [F,F] h367 = true := rfl
private def t368 : ShortTree := PF
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F,F] t368 = true := rfl
private def h370 : HereWit := (DF 7)
private theorem h370_ok : checkHereWit certSigmaS10Tbl st_1890 2 [F,F,T] h370 = true := rfl
private def h372 : HereWit := (DF 7)
private theorem h372_ok : checkHereWit certSigmaS10Tbl st_1890 2 [F,F,T,F] h372 = true := rfl
private def h374 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h374_ok : checkHereWit certSigmaS10Tbl st_1890 2 [F,F,T,F,F] h374 = true := rfl
private def t375 : ShortTree := PF
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F,T,F,F,F] t375 = true := rfl
private def h377 : HereWit := (DF 7)
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_1890 2 [F,F,T,F,F,T] h377 = true := rfl
private def t378 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 7))) PF) PF)))
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F,T,F,F,T,F] t378 = true := rfl
private def t379 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF)) PF) PF)
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F,T,F,F,T,T] t379 = true := rfl
private def t376 : ShortTree := SN (some h377) t378 t379
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F,T,F,F,T] t376 = true := checkShortTree_node_of h377_ok t378_ok t379_ok
private def t373 : ShortTree := SN (some h374) t375 t376
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F,T,F,F] t373 = true := checkShortTree_node_of h374_ok t375_ok t376_ok
private def t380 : ShortTree := (PL 7 0)
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F,T,F,T] t380 = true := rfl
private def t371 : ShortTree := SN (some h372) t373 t380
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F,T,F] t371 = true := checkShortTree_node_of h372_ok t373_ok t380_ok
private def t381 : ShortTree := (PL 7 0)
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F,T,T] t381 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t381
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t381_ok
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,F] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t382 : ShortTree := (PL 7 0)
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F,T] t382 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t382
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [F] t364 = true := checkShortTree_node_of h365_ok t366_ok t382_ok
private def t383 : ShortTree := (PL 7 0)
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [T] t383 = true := rfl
private def t363 : ShortTree := SN none t364 t383
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_1890 2 T [] t363 = true := checkShortTree_node_of rfl t364_ok t383_ok
private theorem st_1890_ok : ∃ st mv, certSigmaS10Tbl.get 1890 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1890) (mv := MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t363) rfl (checkSigmaMove_freeze_of rfl rfl t363_ok)

private def st_1891 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T]] [T] [])] 1)
private def t385 : ShortTree := (PL 4 0)
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_1891 1 T [F] t385 = true := rfl
private def h387 : HereWit := (DF 2)
private theorem h387_ok : checkHereWit certSigmaS10Tbl st_1891 1 [T] h387 = true := rfl
private def h389 : HereWit := (DF 2)
private theorem h389_ok : checkHereWit certSigmaS10Tbl st_1891 1 [T,F] h389 = true := rfl
private def t390 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF)))
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_1891 1 T [T,F,F] t390 = true := rfl
private def t391 : ShortTree := (PL 2 1)
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_1891 1 T [T,F,T] t391 = true := rfl
private def t388 : ShortTree := SN (some h389) t390 t391
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_1891 1 T [T,F] t388 = true := checkShortTree_node_of h389_ok t390_ok t391_ok
private def t392 : ShortTree := (PL 2 1)
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_1891 1 T [T,T] t392 = true := rfl
private def t386 : ShortTree := SN (some h387) t388 t392
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_1891 1 T [T] t386 = true := checkShortTree_node_of h387_ok t388_ok t392_ok
private def t384 : ShortTree := SN none t385 t386
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_1891 1 T [] t384 = true := checkShortTree_node_of rfl t385_ok t386_ok
private theorem st_1891_ok : ∃ st mv, certSigmaS10Tbl.get 1891 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1891) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t384) rfl (checkSigmaMove_freeze_of rfl rfl t384_ok)

private def sl13 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 1892 sl13 = true := rfl

private def st_1893 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T]] [T] [])] 1)
private def h395 : HereWit := (DF 4)
private theorem h395_ok : checkHereWit certSigmaS10Tbl st_1893 1 [F] h395 = true := rfl
private def h397 : HereWit := (DF 4)
private theorem h397_ok : checkHereWit certSigmaS10Tbl st_1893 1 [F,F] h397 = true := rfl
private def t398 : ShortTree := PF
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_1893 1 T [F,F,F] t398 = true := rfl
private def h400 : HereWit := (DF 4)
private theorem h400_ok : checkHereWit certSigmaS10Tbl st_1893 1 [F,F,T] h400 = true := rfl
private def t401 : ShortTree := (PL 4 0)
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_1893 1 T [F,F,T,F] t401 = true := rfl
private def t402 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_1893 1 T [F,F,T,T] t402 = true := rfl
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_1893 1 T [F,F,T] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t396 : ShortTree := SN (some h397) t398 t399
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_1893 1 T [F,F] t396 = true := checkShortTree_node_of h397_ok t398_ok t399_ok
private def t403 : ShortTree := (PL 4 0)
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_1893 1 T [F,T] t403 = true := rfl
private def t394 : ShortTree := SN (some h395) t396 t403
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_1893 1 T [F] t394 = true := checkShortTree_node_of h395_ok t396_ok t403_ok
private def t404 : ShortTree := (PL 4 0)
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_1893 1 T [T] t404 = true := rfl
private def t393 : ShortTree := SN none t394 t404
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_1893 1 T [] t393 = true := checkShortTree_node_of rfl t394_ok t404_ok
private theorem st_1893_ok : ∃ st mv, certSigmaS10Tbl.get 1893 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1893) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t393) rfl (checkSigmaMove_freeze_of rfl rfl t393_ok)

private def st_1894 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 1)
private def t405 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 2576 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0))
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_1894 1 F [] t405 = true := rfl
private theorem st_1894_ok : ∃ st mv, certSigmaS10Tbl.get 1894 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1894) (mv := MF 1 F (LS (SW 2575 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t405) rfl (checkSigmaMove_freeze_of rfl rfl t405_ok)

private def sl14 : List SigmaMove := [
  (MF 0 T (LS (SW 2577 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 1895 sl14 = true := rfl

private def st_1896 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def h408 : HereWit := (DF 4)
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_1896 1 [F] h408 = true := rfl
private def h410 : HereWit := (DF 4)
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_1896 1 [F,F] h410 = true := rfl
private def t411 : ShortTree := PF
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [F,F,F] t411 = true := rfl
private def h413 : HereWit := (DF 4)
private theorem h413_ok : checkHereWit certSigmaS10Tbl st_1896 1 [T,F,F] h413 = true := rfl
private def h415 : HereWit := (DF 2)
private theorem h415_ok : checkHereWit certSigmaS10Tbl st_1896 1 [F,T,F,F] h415 = true := rfl
private def h417 : HereWit := (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h417_ok : checkHereWit certSigmaS10Tbl st_1896 1 [F,F,T,F,F] h417 = true := rfl
private def t418 : ShortTree := PF
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [F,F,F,T,F,F] t418 = true := rfl
private def t419 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [T,F,F,T,F,F] t419 = true := rfl
private def t416 : ShortTree := SN (some h417) t418 t419
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [F,F,T,F,F] t416 = true := checkShortTree_node_of h417_ok t418_ok t419_ok
private def t420 : ShortTree := PF
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [T,F,T,F,F] t420 = true := rfl
private def t414 : ShortTree := SN (some h415) t416 t420
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [F,T,F,F] t414 = true := checkShortTree_node_of h415_ok t416_ok t420_ok
private def t421 : ShortTree := (PR 4 0)
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [T,T,F,F] t421 = true := rfl
private def t412 : ShortTree := SN (some h413) t414 t421
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [T,F,F] t412 = true := checkShortTree_node_of h413_ok t414_ok t421_ok
private def t409 : ShortTree := SN (some h410) t411 t412
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [F,F] t409 = true := checkShortTree_node_of h410_ok t411_ok t412_ok
private def t422 : ShortTree := (PR 4 0)
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [T,F] t422 = true := rfl
private def t407 : ShortTree := SN (some h408) t409 t422
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [F] t407 = true := checkShortTree_node_of h408_ok t409_ok t422_ok
private def t423 : ShortTree := (PR 4 0)
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [T] t423 = true := rfl
private def t406 : ShortTree := SN none t407 t423
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_1896 1 F [] t406 = true := checkShortTree_node_of rfl t407_ok t423_ok
private theorem st_1896_ok : ∃ st mv, certSigmaS10Tbl.get 1896 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1896) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t406) rfl (checkSigmaMove_freeze_of rfl rfl t406_ok)

private def st_1897 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 1)
private def h426 : HereWit := (DF 4)
private theorem h426_ok : checkHereWit certSigmaS10Tbl st_1897 1 [F] h426 = true := rfl
private def h428 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h428_ok : checkHereWit certSigmaS10Tbl st_1897 1 [F,F] h428 = true := rfl
private def t429 : ShortTree := PF
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_1897 1 F [F,F,F] t429 = true := rfl
private def h431 : HereWit := (DF 4)
private theorem h431_ok : checkHereWit certSigmaS10Tbl st_1897 1 [T,F,F] h431 = true := rfl
private def t432 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_1897 1 F [F,T,F,F] t432 = true := rfl
private def t433 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_1897 1 F [T,T,F,F] t433 = true := rfl
private def t430 : ShortTree := SN (some h431) t432 t433
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_1897 1 F [T,F,F] t430 = true := checkShortTree_node_of h431_ok t432_ok t433_ok
private def t427 : ShortTree := SN (some h428) t429 t430
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_1897 1 F [F,F] t427 = true := checkShortTree_node_of h428_ok t429_ok t430_ok
private def t434 : ShortTree := (PR 4 0)
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_1897 1 F [T,F] t434 = true := rfl
private def t425 : ShortTree := SN (some h426) t427 t434
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_1897 1 F [F] t425 = true := checkShortTree_node_of h426_ok t427_ok t434_ok
private def t435 : ShortTree := (PR 4 0)
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_1897 1 F [T] t435 = true := rfl
private def t424 : ShortTree := SN none t425 t435
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_1897 1 F [] t424 = true := checkShortTree_node_of rfl t425_ok t435_ok
private theorem st_1897_ok : ∃ st mv, certSigmaS10Tbl.get 1897 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1897) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t424) rfl (checkSigmaMove_freeze_of rfl rfl t424_ok)

private def st_1898 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 1)
private def h438 : HereWit := (DF 4)
private theorem h438_ok : checkHereWit certSigmaS10Tbl st_1898 1 [F] h438 = true := rfl
private def h440 : HereWit := (DF 4)
private theorem h440_ok : checkHereWit certSigmaS10Tbl st_1898 1 [F,F] h440 = true := rfl
private def t441 : ShortTree := PF
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_1898 1 F [F,F,F] t441 = true := rfl
private def h443 : HereWit := (DF 4)
private theorem h443_ok : checkHereWit certSigmaS10Tbl st_1898 1 [T,F,F] h443 = true := rfl
private def t444 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_1898 1 F [F,T,F,F] t444 = true := rfl
private def t445 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 2568 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 2579 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_1898 1 F [T,T,F,F] t445 = true := rfl
private def t442 : ShortTree := SN (some h443) t444 t445
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_1898 1 F [T,F,F] t442 = true := checkShortTree_node_of h443_ok t444_ok t445_ok
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_1898 1 F [F,F] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t446 : ShortTree := (PR 4 0)
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_1898 1 F [T,F] t446 = true := rfl
private def t437 : ShortTree := SN (some h438) t439 t446
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_1898 1 F [F] t437 = true := checkShortTree_node_of h438_ok t439_ok t446_ok
private def t447 : ShortTree := (PR 4 0)
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_1898 1 F [T] t447 = true := rfl
private def t436 : ShortTree := SN none t437 t447
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_1898 1 F [] t436 = true := checkShortTree_node_of rfl t437_ok t447_ok
private theorem st_1898_ok : ∃ st mv, certSigmaS10Tbl.get 1898 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1898) (mv := MF 1 F (LS (SW 2578 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t436) rfl (checkSigmaMove_freeze_of rfl rfl t436_ok)

private def st_1899 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 0)
private def h450 : HereWit := (DF 0)
private theorem h450_ok : checkHereWit certSigmaS10Tbl st_1899 0 [F] h450 = true := rfl
private def h452 : HereWit := (DF 0)
private theorem h452_ok : checkHereWit certSigmaS10Tbl st_1899 0 [F,F] h452 = true := rfl
private def t453 : ShortTree := PF
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_1899 0 F [F,F,F] t453 = true := rfl
private def h455 : HereWit := (DF 0)
private theorem h455_ok : checkHereWit certSigmaS10Tbl st_1899 0 [T,F,F] h455 = true := rfl
private def t456 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_1899 0 F [F,T,F,F] t456 = true := rfl
private def t457 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 2581 1 0 0 0 [0,1,2,3,4]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_1899 0 F [T,T,F,F] t457 = true := rfl
private def t454 : ShortTree := SN (some h455) t456 t457
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_1899 0 F [T,F,F] t454 = true := checkShortTree_node_of h455_ok t456_ok t457_ok
private def t451 : ShortTree := SN (some h452) t453 t454
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_1899 0 F [F,F] t451 = true := checkShortTree_node_of h452_ok t453_ok t454_ok
private def t458 : ShortTree := (PR 0 0)
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_1899 0 F [T,F] t458 = true := rfl
private def t449 : ShortTree := SN (some h450) t451 t458
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_1899 0 F [F] t449 = true := checkShortTree_node_of h450_ok t451_ok t458_ok
private def t459 : ShortTree := (PR 0 0)
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_1899 0 F [T] t459 = true := rfl
private def t448 : ShortTree := SN none t449 t459
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_1899 0 F [] t448 = true := checkShortTree_node_of rfl t449_ok t459_ok
private theorem st_1899_ok : ∃ st mv, certSigmaS10Tbl.get 1899 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1899) (mv := MF 0 F (LS (SW 2580 0 1 0 0 [0,1,2,3,4,5,6,7])) t448) rfl (checkSigmaMove_freeze_of rfl rfl t448_ok)

private def st_1900 : SState := (SS [(SF [0] [] [T,T,F,F,T] [T,T,F,F]),(SF [0,0] [[T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T] [T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T] [T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T]] [T] [])] 1)
private def lst_1900 : SState := ⟨st_1900.frags, setBit4 st_1900.lmask 2⟩
private def d460_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d460_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1900 A0 0 F 5 d460_tl = true := rfl
private def d461_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d461_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1900 (A0.setP 0 4) 0 T 5 d461_tl = true := rfl
private def d462 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d462_ok : checkDesubTree certSigmaS10Tbl lst_1900 ((A0.setP 0 4).setS 0 4) d462 = true := rfl
private def d461_l4 : List DesubTree := d462 :: d461_tl
private theorem d461_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1900 (A0.setP 0 4) 0 T 4 d461_l4 = true := checkDesubChildren_cons_of d462_ok d461_tl_ok
private def d463 : DesubTree := (DL 0)
private theorem d463_ok : checkDesubTree certSigmaS10Tbl lst_1900 ((A0.setP 0 4).setS 0 3) d463 = true := rfl
private def d461_l3 : List DesubTree := d463 :: d461_l4
private theorem d461_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1900 (A0.setP 0 4) 0 T 3 d461_l3 = true := checkDesubChildren_cons_of d463_ok d461_l4_ok
private def d464 : DesubTree := (DL 0)
private theorem d464_ok : checkDesubTree certSigmaS10Tbl lst_1900 ((A0.setP 0 4).setS 0 2) d464 = true := rfl
private def d461_l2 : List DesubTree := d464 :: d461_l3
private theorem d461_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1900 (A0.setP 0 4) 0 T 2 d461_l2 = true := checkDesubChildren_cons_of d464_ok d461_l3_ok
private def d465 : DesubTree := (DL 0)
private theorem d465_ok : checkDesubTree certSigmaS10Tbl lst_1900 ((A0.setP 0 4).setS 0 1) d465 = true := rfl
private def d461_l1 : List DesubTree := d465 :: d461_l2
private theorem d461_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1900 (A0.setP 0 4) 0 T 1 d461_l1 = true := checkDesubChildren_cons_of d465_ok d461_l2_ok
private def d466 : DesubTree := (DG 1 0)
private theorem d466_ok : checkDesubTree certSigmaS10Tbl lst_1900 ((A0.setP 0 4).setS 0 0) d466 = true := rfl
private def d461_l0 : List DesubTree := d466 :: d461_l1
private theorem d461_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1900 (A0.setP 0 4) 0 T 0 d461_l0 = true := checkDesubChildren_cons_of d466_ok d461_l1_ok
private def d461 : DesubTree := BS 0 d461_l0
private theorem d461_ok : checkDesubTree certSigmaS10Tbl lst_1900 (A0.setP 0 4) d461 = true := checkDesubTree_branchS_of rfl d461_l0_ok
private def d460_l4 : List DesubTree := d461 :: d460_tl
private theorem d460_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1900 A0 0 F 4 d460_l4 = true := checkDesubChildren_cons_of d461_ok d460_tl_ok
private def d467 : DesubTree := (DR 0)
private theorem d467_ok : checkDesubTree certSigmaS10Tbl lst_1900 (A0.setP 0 3) d467 = true := rfl
private def d460_l3 : List DesubTree := d467 :: d460_l4
private theorem d460_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1900 A0 0 F 3 d460_l3 = true := checkDesubChildren_cons_of d467_ok d460_l4_ok
private def d468 : DesubTree := (BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d468_ok : checkDesubTree certSigmaS10Tbl lst_1900 (A0.setP 0 2) d468 = true := rfl
private def d460_l2 : List DesubTree := d468 :: d460_l3
private theorem d460_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1900 A0 0 F 2 d460_l2 = true := checkDesubChildren_cons_of d468_ok d460_l3_ok
private def d469 : DesubTree := (DR 0)
private theorem d469_ok : checkDesubTree certSigmaS10Tbl lst_1900 (A0.setP 0 1) d469 = true := rfl
private def d460_l1 : List DesubTree := d469 :: d460_l2
private theorem d460_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1900 A0 0 F 1 d460_l1 = true := checkDesubChildren_cons_of d469_ok d460_l2_ok
private def d470 : DesubTree := (DR 0)
private theorem d470_ok : checkDesubTree certSigmaS10Tbl lst_1900 (A0.setP 0 0) d470 = true := rfl
private def d460_l0 : List DesubTree := d470 :: d460_l1
private theorem d460_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1900 A0 0 F 0 d460_l0 = true := checkDesubChildren_cons_of d470_ok d460_l1_ok
private def d460 : DesubTree := BP 0 d460_l0
private theorem d460_ok : checkDesubTree certSigmaS10Tbl lst_1900 A0 d460 = true := checkDesubTree_branchP_of rfl d460_l0_ok
private def h473 : HereWit := (HS (SW 3840 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h473_ok : checkHereWit certSigmaS10Tbl st_1900 2 [F] h473 = true := rfl
private def h475 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h475_ok : checkHereWit certSigmaS10Tbl st_1900 2 [F,F] h475 = true := rfl
private def t476 : ShortTree := PF
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F,F,F] t476 = true := rfl
private def h478 : HereWit := (DF 7)
private theorem h478_ok : checkHereWit certSigmaS10Tbl st_1900 2 [T,F,F] h478 = true := rfl
private def t479 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 9)) PF))) PF) PF))) PF)
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F,T,F,F] t479 = true := rfl
private def h481 : HereWit := (DF 3)
private theorem h481_ok : checkHereWit certSigmaS10Tbl st_1900 2 [T,T,F,F] h481 = true := rfl
private def h483 : HereWit := (DF 9)
private theorem h483_ok : checkHereWit certSigmaS10Tbl st_1900 2 [F,T,T,F,F] h483 = true := rfl
private def t484 : ShortTree := (PR 7 0)
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F,F,T,T,F,F] t484 = true := rfl
private def h486 : HereWit := (DF 3)
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_1900 2 [T,F,T,T,F,F] h486 = true := rfl
private def h488 : HereWit := (DF 3)
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_1900 2 [F,T,F,T,T,F,F] h488 = true := rfl
private def h490 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h490_ok : checkHereWit certSigmaS10Tbl st_1900 2 [F,F,T,F,T,T,F,F] h490 = true := rfl
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F,F,F,T,F,T,T,F,F] t491 = true := rfl
private def t492 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 9))) PF) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 3))) PF))
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T,F,F,T,F,T,T,F,F] t492 = true := rfl
private def t489 : ShortTree := SN (some h490) t491 t492
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F,F,T,F,T,T,F,F] t489 = true := checkShortTree_node_of h490_ok t491_ok t492_ok
private def t493 : ShortTree := PF
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T,F,T,F,T,T,F,F] t493 = true := rfl
private def t487 : ShortTree := SN (some h488) t489 t493
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F,T,F,T,T,F,F] t487 = true := checkShortTree_node_of h488_ok t489_ok t493_ok
private def t494 : ShortTree := PF
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T,T,F,T,T,F,F] t494 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t494
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T,F,T,T,F,F] t485 = true := checkShortTree_node_of h486_ok t487_ok t494_ok
private def t482 : ShortTree := SN (some h483) t484 t485
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F,T,T,F,F] t482 = true := checkShortTree_node_of h483_ok t484_ok t485_ok
private def t495 : ShortTree := PF
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T,T,T,F,F] t495 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t495
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T,T,F,F] t480 = true := checkShortTree_node_of h481_ok t482_ok t495_ok
private def t477 : ShortTree := SN (some h478) t479 t480
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T,F,F] t477 = true := checkShortTree_node_of h478_ok t479_ok t480_ok
private def t474 : ShortTree := SN (some h475) t476 t477
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F,F] t474 = true := checkShortTree_node_of h475_ok t476_ok t477_ok
private def h497 : HereWit := (DF 3)
private theorem h497_ok : checkHereWit certSigmaS10Tbl st_1900 2 [T,F] h497 = true := rfl
private def h499 : HereWit := (DF 3)
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_1900 2 [F,T,F] h499 = true := rfl
private def t500 : ShortTree := (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF))) PF) (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF)))
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F,F,T,F] t500 = true := rfl
private def t501 : ShortTree := PF
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T,F,T,F] t501 = true := rfl
private def t498 : ShortTree := SN (some h499) t500 t501
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F,T,F] t498 = true := checkShortTree_node_of h499_ok t500_ok t501_ok
private def t502 : ShortTree := (PR 3 2)
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T,T,F] t502 = true := rfl
private def t496 : ShortTree := SN (some h497) t498 t502
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T,F] t496 = true := checkShortTree_node_of h497_ok t498_ok t502_ok
private def t472 : ShortTree := SN (some h473) t474 t496
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [F] t472 = true := checkShortTree_node_of h473_ok t474_ok t496_ok
private def t503 : ShortTree := (PR 7 0)
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [T] t503 = true := rfl
private def t471 : ShortTree := SN none t472 t503
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_1900 2 F [] t471 = true := checkShortTree_node_of rfl t472_ok t503_ok
private theorem st_1900_ok : ∃ st mv, certSigmaS10Tbl.get 1900 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1900) (mv := MF 2 F (LD d460) t471) rfl (checkSigmaMove_freeze_of rfl d460_ok t471_ok)

private def st_1901 : SState := (SS [(SF [0] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T] [T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T]] [T] [])] 1)
private def h506 : HereWit := (DF 7)
private theorem h506_ok : checkHereWit certSigmaS10Tbl st_1901 2 [F] h506 = true := rfl
private def h508 : HereWit := (DF 7)
private theorem h508_ok : checkHereWit certSigmaS10Tbl st_1901 2 [F,F] h508 = true := rfl
private def t509 : ShortTree := PF
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_1901 2 T [F,F,F] t509 = true := rfl
private def t510 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_1901 2 T [F,F,T] t510 = true := rfl
private def t507 : ShortTree := SN (some h508) t509 t510
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_1901 2 T [F,F] t507 = true := checkShortTree_node_of h508_ok t509_ok t510_ok
private def t511 : ShortTree := (PL 7 0)
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_1901 2 T [F,T] t511 = true := rfl
private def t505 : ShortTree := SN (some h506) t507 t511
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_1901 2 T [F] t505 = true := checkShortTree_node_of h506_ok t507_ok t511_ok
private def t512 : ShortTree := (PL 7 0)
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_1901 2 T [T] t512 = true := rfl
private def t504 : ShortTree := SN none t505 t512
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_1901 2 T [] t504 = true := checkShortTree_node_of rfl t505_ok t512_ok
private theorem st_1901_ok : ∃ st mv, certSigmaS10Tbl.get 1901 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1901) (mv := MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t504) rfl (checkSigmaMove_freeze_of rfl rfl t504_ok)

private def st_1902 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] [])] 1)
private def t513 : ShortTree := (SN none (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SL (HS (SW 2583 0 1 0 0 [0,1,3,2,4,7,5,6]))) (SL (DF 3)))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1)))
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_1902 2 T [] t513 = true := rfl
private theorem st_1902_ok : ∃ st mv, certSigmaS10Tbl.get 1902 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1902) (mv := MF 2 T (LS (SW 2582 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t513) rfl (checkSigmaMove_freeze_of rfl rfl t513_ok)

private def sl15 : List SigmaMove := [
  (MF 0 F (LS (SW 2584 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 1903 sl15 = true := rfl

private def st_1904 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T]] [T] [])] 1)
private def h516 : HereWit := (DF 7)
private theorem h516_ok : checkHereWit certSigmaS10Tbl st_1904 2 [F] h516 = true := rfl
private def h518 : HereWit := (DF 7)
private theorem h518_ok : checkHereWit certSigmaS10Tbl st_1904 2 [F,F] h518 = true := rfl
private def t519 : ShortTree := PF
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_1904 2 F [F,F,F] t519 = true := rfl
private def h521 : HereWit := (DF 7)
private theorem h521_ok : checkHereWit certSigmaS10Tbl st_1904 2 [T,F,F] h521 = true := rfl
private def t522 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (DF 9)) PF))) PF) PF))) PF)
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_1904 2 F [F,T,F,F] t522 = true := rfl
private def t523 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2586 0 1 0 0 [0,3,1,2,7,4,5,6]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (SN (some (DF 3)) (SN (some (HS (SW 2587 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_1904 2 F [T,T,F,F] t523 = true := rfl
private def t520 : ShortTree := SN (some h521) t522 t523
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_1904 2 F [T,F,F] t520 = true := checkShortTree_node_of h521_ok t522_ok t523_ok
private def t517 : ShortTree := SN (some h518) t519 t520
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_1904 2 F [F,F] t517 = true := checkShortTree_node_of h518_ok t519_ok t520_ok
private def t524 : ShortTree := (PR 7 0)
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_1904 2 F [T,F] t524 = true := rfl
private def t515 : ShortTree := SN (some h516) t517 t524
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_1904 2 F [F] t515 = true := checkShortTree_node_of h516_ok t517_ok t524_ok
private def t525 : ShortTree := (PR 7 0)
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_1904 2 F [T] t525 = true := rfl
private def t514 : ShortTree := SN none t515 t525
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_1904 2 F [] t514 = true := checkShortTree_node_of rfl t515_ok t525_ok
private theorem st_1904_ok : ∃ st mv, certSigmaS10Tbl.get 1904 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1904) (mv := MF 2 F (LS (SW 2585 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t514) rfl (checkSigmaMove_freeze_of rfl rfl t514_ok)

private def st_1905 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t526 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_1905 1 T [] t526 = true := rfl
private theorem st_1905_ok : ∃ st mv, certSigmaS10Tbl.get 1905 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1905) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t526) rfl (checkSigmaMove_freeze_of rfl rfl t526_ok)

private def st_1906 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T]] [T] [])] 1)
private def t528 : ShortTree := (PL 7 0)
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [F] t528 = true := rfl
private def h530 : HereWit := (DF 3)
private theorem h530_ok : checkHereWit certSigmaS10Tbl st_1906 2 [T] h530 = true := rfl
private def h532 : HereWit := (DF 3)
private theorem h532_ok : checkHereWit certSigmaS10Tbl st_1906 2 [T,F] h532 = true := rfl
private def h534 : HereWit := (DF 7)
private theorem h534_ok : checkHereWit certSigmaS10Tbl st_1906 2 [T,F,F] h534 = true := rfl
private def t535 : ShortTree := PF
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T,F,F,F] t535 = true := rfl
private def h537 : HereWit := (DF 7)
private theorem h537_ok : checkHereWit certSigmaS10Tbl st_1906 2 [T,F,F,T] h537 = true := rfl
private def h539 : HereWit := (DF 7)
private theorem h539_ok : checkHereWit certSigmaS10Tbl st_1906 2 [T,F,F,T,F] h539 = true := rfl
private def t540 : ShortTree := (PL 7 0)
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T,F,F,T,F,F] t540 = true := rfl
private def t541 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF))
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T,F,F,T,F,T] t541 = true := rfl
private def t538 : ShortTree := SN (some h539) t540 t541
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T,F,F,T,F] t538 = true := checkShortTree_node_of h539_ok t540_ok t541_ok
private def t542 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SL (DF 3)))) PF) PF)) PF) PF)
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T,F,F,T,T] t542 = true := rfl
private def t536 : ShortTree := SN (some h537) t538 t542
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T,F,F,T] t536 = true := checkShortTree_node_of h537_ok t538_ok t542_ok
private def t533 : ShortTree := SN (some h534) t535 t536
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T,F,F] t533 = true := checkShortTree_node_of h534_ok t535_ok t536_ok
private def t543 : ShortTree := (PL 3 1)
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T,F,T] t543 = true := rfl
private def t531 : ShortTree := SN (some h532) t533 t543
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T,F] t531 = true := checkShortTree_node_of h532_ok t533_ok t543_ok
private def t544 : ShortTree := (PL 3 1)
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T,T] t544 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t544
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [T] t529 = true := checkShortTree_node_of h530_ok t531_ok t544_ok
private def t527 : ShortTree := SN none t528 t529
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_1906 2 T [] t527 = true := checkShortTree_node_of rfl t528_ok t529_ok
private theorem st_1906_ok : ∃ st mv, certSigmaS10Tbl.get 1906 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1906) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t527) rfl (checkSigmaMove_freeze_of rfl rfl t527_ok)

private def sl16 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 1907 sl16 = true := rfl

private def st_1908 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 1)
private def h547 : HereWit := (DF 7)
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_1908 2 [F] h547 = true := rfl
private def h549 : HereWit := (DF 7)
private theorem h549_ok : checkHereWit certSigmaS10Tbl st_1908 2 [F,F] h549 = true := rfl
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F,F,F] t550 = true := rfl
private def h552 : HereWit := (DF 7)
private theorem h552_ok : checkHereWit certSigmaS10Tbl st_1908 2 [F,F,T] h552 = true := rfl
private def h554 : HereWit := (DF 7)
private theorem h554_ok : checkHereWit certSigmaS10Tbl st_1908 2 [F,F,T,F] h554 = true := rfl
private def t555 : ShortTree := (PL 7 0)
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F,F,T,F,F] t555 = true := rfl
private def h557 : HereWit := (DF 7)
private theorem h557_ok : checkHereWit certSigmaS10Tbl st_1908 2 [F,F,T,F,T] h557 = true := rfl
private def t558 : ShortTree := PF
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F,F,T,F,T,F] t558 = true := rfl
private def t559 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF)
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F,F,T,F,T,T] t559 = true := rfl
private def t556 : ShortTree := SN (some h557) t558 t559
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F,F,T,F,T] t556 = true := checkShortTree_node_of h557_ok t558_ok t559_ok
private def t553 : ShortTree := SN (some h554) t555 t556
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F,F,T,F] t553 = true := checkShortTree_node_of h554_ok t555_ok t556_ok
private def t560 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F,F,T,T] t560 = true := rfl
private def t551 : ShortTree := SN (some h552) t553 t560
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F,F,T] t551 = true := checkShortTree_node_of h552_ok t553_ok t560_ok
private def t548 : ShortTree := SN (some h549) t550 t551
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F,F] t548 = true := checkShortTree_node_of h549_ok t550_ok t551_ok
private def t561 : ShortTree := (PL 7 0)
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F,T] t561 = true := rfl
private def t546 : ShortTree := SN (some h547) t548 t561
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [F] t546 = true := checkShortTree_node_of h547_ok t548_ok t561_ok
private def t562 : ShortTree := (PL 7 0)
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [T] t562 = true := rfl
private def t545 : ShortTree := SN none t546 t562
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_1908 2 T [] t545 = true := checkShortTree_node_of rfl t546_ok t562_ok
private theorem st_1908_ok : ∃ st mv, certSigmaS10Tbl.get 1908 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1908) (mv := MF 2 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t545) rfl (checkSigmaMove_freeze_of rfl rfl t545_ok)

private def st_1909 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 1)
private def h565 : HereWit := (DF 7)
private theorem h565_ok : checkHereWit certSigmaS10Tbl st_1909 2 [F] h565 = true := rfl
private def h567 : HereWit := (DF 7)
private theorem h567_ok : checkHereWit certSigmaS10Tbl st_1909 2 [F,F] h567 = true := rfl
private def t568 : ShortTree := PF
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_1909 2 F [F,F,F] t568 = true := rfl
private def h570 : HereWit := (DF 7)
private theorem h570_ok : checkHereWit certSigmaS10Tbl st_1909 2 [T,F,F] h570 = true := rfl
private def t571 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SL (HS (SW 2589 0 1 0 0 [0,3,1,2,7,4,5,6]))) PF))) PF) PF))) PF)
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_1909 2 F [F,T,F,F] t571 = true := rfl
private def t572 : ShortTree := (SN (some (DF 3)) (SN (some (HS (SW 2590 0 1 0 0 [0,3,1,2,7,4,5,6]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 3))) PF))) PF) PF)) PF)
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_1909 2 F [T,T,F,F] t572 = true := rfl
private def t569 : ShortTree := SN (some h570) t571 t572
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_1909 2 F [T,F,F] t569 = true := checkShortTree_node_of h570_ok t571_ok t572_ok
private def t566 : ShortTree := SN (some h567) t568 t569
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_1909 2 F [F,F] t566 = true := checkShortTree_node_of h567_ok t568_ok t569_ok
private def t573 : ShortTree := (PR 7 0)
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_1909 2 F [T,F] t573 = true := rfl
private def t564 : ShortTree := SN (some h565) t566 t573
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_1909 2 F [F] t564 = true := checkShortTree_node_of h565_ok t566_ok t573_ok
private def t574 : ShortTree := (PR 7 0)
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_1909 2 F [T] t574 = true := rfl
private def t563 : ShortTree := SN none t564 t574
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_1909 2 F [] t563 = true := checkShortTree_node_of rfl t564_ok t574_ok
private theorem st_1909_ok : ∃ st mv, certSigmaS10Tbl.get 1909 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1909) (mv := MF 2 F (LS (SW 2588 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t563) rfl (checkSigmaMove_freeze_of rfl rfl t563_ok)

private def st_1910 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T]] [T] [])] 1)
private def t575 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_1910 1 T [] t575 = true := rfl
private theorem st_1910_ok : ∃ st mv, certSigmaS10Tbl.get 1910 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1910) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t575) rfl (checkSigmaMove_freeze_of rfl rfl t575_ok)

private def st_1911 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T,T]] [T] [])] 1)
private def h578 : HereWit := (DF 4)
private theorem h578_ok : checkHereWit certSigmaS10Tbl st_1911 1 [F] h578 = true := rfl
private def t579 : ShortTree := (PR 4 0)
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_1911 1 F [F,F] t579 = true := rfl
private def h581 : HereWit := (DF 2)
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_1911 1 [T,F] h581 = true := rfl
private def t582 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_1911 1 F [F,T,F] t582 = true := rfl
private def t583 : ShortTree := (PR 2 2)
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_1911 1 F [T,T,F] t583 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_1911 1 F [T,F] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_1911 1 F [F] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def t584 : ShortTree := (PR 4 0)
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_1911 1 F [T] t584 = true := rfl
private def t576 : ShortTree := SN none t577 t584
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_1911 1 F [] t576 = true := checkShortTree_node_of rfl t577_ok t584_ok
private theorem st_1911_ok : ∃ st mv, certSigmaS10Tbl.get 1911 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1911) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t576) rfl (checkSigmaMove_freeze_of rfl rfl t576_ok)

private def st_1912 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 1)
private def h587 : HereWit := (DF 4)
private theorem h587_ok : checkHereWit certSigmaS10Tbl st_1912 1 [F] h587 = true := rfl
private def t588 : ShortTree := (PR 4 0)
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_1912 1 F [F,F] t588 = true := rfl
private def h590 : HereWit := (DF 2)
private theorem h590_ok : checkHereWit certSigmaS10Tbl st_1912 1 [T,F] h590 = true := rfl
private def t591 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_1912 1 F [F,T,F] t591 = true := rfl
private def t592 : ShortTree := (PR 2 2)
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_1912 1 F [T,T,F] t592 = true := rfl
private def t589 : ShortTree := SN (some h590) t591 t592
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_1912 1 F [T,F] t589 = true := checkShortTree_node_of h590_ok t591_ok t592_ok
private def t586 : ShortTree := SN (some h587) t588 t589
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_1912 1 F [F] t586 = true := checkShortTree_node_of h587_ok t588_ok t589_ok
private def t593 : ShortTree := (PR 4 0)
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_1912 1 F [T] t593 = true := rfl
private def t585 : ShortTree := SN none t586 t593
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_1912 1 F [] t585 = true := checkShortTree_node_of rfl t586_ok t593_ok
private theorem st_1912_ok : ∃ st mv, certSigmaS10Tbl.get 1912 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1912) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])) t585) rfl (checkSigmaMove_freeze_of rfl rfl t585_ok)

private def st_1913 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 1)
private def h596 : HereWit := (DF 4)
private theorem h596_ok : checkHereWit certSigmaS10Tbl st_1913 1 [F] h596 = true := rfl
private def t597 : ShortTree := (PR 4 0)
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_1913 1 F [F,F] t597 = true := rfl
private def h599 : HereWit := (DF 2)
private theorem h599_ok : checkHereWit certSigmaS10Tbl st_1913 1 [T,F] h599 = true := rfl
private def t600 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF)
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_1913 1 F [F,T,F] t600 = true := rfl
private def t601 : ShortTree := (PR 2 2)
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_1913 1 F [T,T,F] t601 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t601
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_1913 1 F [T,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t601_ok
private def t595 : ShortTree := SN (some h596) t597 t598
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_1913 1 F [F] t595 = true := checkShortTree_node_of h596_ok t597_ok t598_ok
private def t602 : ShortTree := (PR 4 0)
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_1913 1 F [T] t602 = true := rfl
private def t594 : ShortTree := SN none t595 t602
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_1913 1 F [] t594 = true := checkShortTree_node_of rfl t595_ok t602_ok
private theorem st_1913_ok : ∃ st mv, certSigmaS10Tbl.get 1913 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1913) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t594) rfl (checkSigmaMove_freeze_of rfl rfl t594_ok)

private def st_1914 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [T] [])] 1)
private def h605 : HereWit := (DF 4)
private theorem h605_ok : checkHereWit certSigmaS10Tbl st_1914 1 [F] h605 = true := rfl
private def t606 : ShortTree := (PR 4 0)
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [F,F] t606 = true := rfl
private def h608 : HereWit := (DF 2)
private theorem h608_ok : checkHereWit certSigmaS10Tbl st_1914 1 [T,F] h608 = true := rfl
private def h610 : HereWit := (DF 2)
private theorem h610_ok : checkHereWit certSigmaS10Tbl st_1914 1 [F,T,F] h610 = true := rfl
private def h612 : HereWit := (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h612_ok : checkHereWit certSigmaS10Tbl st_1914 1 [F,F,T,F] h612 = true := rfl
private def t613 : ShortTree := PF
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [F,F,F,T,F] t613 = true := rfl
private def h615 : HereWit := (DF 4)
private theorem h615_ok : checkHereWit certSigmaS10Tbl st_1914 1 [T,F,F,T,F] h615 = true := rfl
private def t616 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [F,T,F,F,T,F] t616 = true := rfl
private def t617 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF)
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [T,T,F,F,T,F] t617 = true := rfl
private def t614 : ShortTree := SN (some h615) t616 t617
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [T,F,F,T,F] t614 = true := checkShortTree_node_of h615_ok t616_ok t617_ok
private def t611 : ShortTree := SN (some h612) t613 t614
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [F,F,T,F] t611 = true := checkShortTree_node_of h612_ok t613_ok t614_ok
private def t618 : ShortTree := PF
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [T,F,T,F] t618 = true := rfl
private def t609 : ShortTree := SN (some h610) t611 t618
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [F,T,F] t609 = true := checkShortTree_node_of h610_ok t611_ok t618_ok
private def t619 : ShortTree := (PR 2 2)
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [T,T,F] t619 = true := rfl
private def t607 : ShortTree := SN (some h608) t609 t619
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [T,F] t607 = true := checkShortTree_node_of h608_ok t609_ok t619_ok
private def t604 : ShortTree := SN (some h605) t606 t607
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [F] t604 = true := checkShortTree_node_of h605_ok t606_ok t607_ok
private def t620 : ShortTree := (PR 4 0)
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [T] t620 = true := rfl
private def t603 : ShortTree := SN none t604 t620
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_1914 1 F [] t603 = true := checkShortTree_node_of rfl t604_ok t620_ok
private theorem st_1914_ok : ∃ st mv, certSigmaS10Tbl.get 1914 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1914) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t603) rfl (checkSigmaMove_freeze_of rfl rfl t603_ok)

private def st_1915 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 1)
private def h623 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_1915 1 [F] h623 = true := rfl
private def t624 : ShortTree := (PR 4 0)
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [F,F] t624 = true := rfl
private def h626 : HereWit := (DF 2)
private theorem h626_ok : checkHereWit certSigmaS10Tbl st_1915 1 [T,F] h626 = true := rfl
private def h628 : HereWit := (DF 2)
private theorem h628_ok : checkHereWit certSigmaS10Tbl st_1915 1 [F,T,F] h628 = true := rfl
private def h630 : HereWit := (DF 4)
private theorem h630_ok : checkHereWit certSigmaS10Tbl st_1915 1 [F,F,T,F] h630 = true := rfl
private def t631 : ShortTree := PF
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [F,F,F,T,F] t631 = true := rfl
private def h633 : HereWit := (DF 4)
private theorem h633_ok : checkHereWit certSigmaS10Tbl st_1915 1 [T,F,F,T,F] h633 = true := rfl
private def t634 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF)
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [F,T,F,F,T,F] t634 = true := rfl
private def t635 : ShortTree := (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF)
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [T,T,F,F,T,F] t635 = true := rfl
private def t632 : ShortTree := SN (some h633) t634 t635
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [T,F,F,T,F] t632 = true := checkShortTree_node_of h633_ok t634_ok t635_ok
private def t629 : ShortTree := SN (some h630) t631 t632
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [F,F,T,F] t629 = true := checkShortTree_node_of h630_ok t631_ok t632_ok
private def t636 : ShortTree := PF
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [T,F,T,F] t636 = true := rfl
private def t627 : ShortTree := SN (some h628) t629 t636
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [F,T,F] t627 = true := checkShortTree_node_of h628_ok t629_ok t636_ok
private def t637 : ShortTree := (PR 2 2)
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [T,T,F] t637 = true := rfl
private def t625 : ShortTree := SN (some h626) t627 t637
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [T,F] t625 = true := checkShortTree_node_of h626_ok t627_ok t637_ok
private def t622 : ShortTree := SN (some h623) t624 t625
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [F] t622 = true := checkShortTree_node_of h623_ok t624_ok t625_ok
private def t638 : ShortTree := (PR 4 0)
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [T] t638 = true := rfl
private def t621 : ShortTree := SN none t622 t638
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_1915 1 F [] t621 = true := checkShortTree_node_of rfl t622_ok t638_ok
private theorem st_1915_ok : ∃ st mv, certSigmaS10Tbl.get 1915 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1915) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t621) rfl (checkSigmaMove_freeze_of rfl rfl t621_ok)

private def st_1916 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t639 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_1916 1 T [] t639 = true := rfl
private theorem st_1916_ok : ∃ st mv, certSigmaS10Tbl.get 1916 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1916) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t639) rfl (checkSigmaMove_freeze_of rfl rfl t639_ok)

private def st_1917 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 1)
private def t640 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 2592 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF))) PF) (PR 2 2))) (PR 4 0))
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_1917 1 F [] t640 = true := rfl
private theorem st_1917_ok : ∃ st mv, certSigmaS10Tbl.get 1917 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1917) (mv := MF 1 F (LS (SW 2591 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t640) rfl (checkSigmaMove_freeze_of rfl rfl t640_ok)

private def st_1918 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,2,3] [[F],[F]] [] [F])] 3)
private def h643 : HereWit := (DF 1)
private theorem h643_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F] h643 = true := rfl
private def t644 : ShortTree := (PR 1 2)
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F] t644 = true := rfl
private def h646_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [T,F,F] [F,T,F,F]),(SF [3] [] [T,F,F] [F,T,F,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,T,F,F]] [] [F])] 3)
private def d647_tl : List DesubTree := [(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d647_tl_ok : checkDesubChildren certSigmaS10Tbl h646_st A0 0 F 4 d647_tl = true := rfl
private def d648 : DesubTree := (DR 6)
private theorem d648_ok : checkDesubTree certSigmaS10Tbl h646_st (A0.setP 0 3) d648 = true := rfl
private def d647_l3 : List DesubTree := d648 :: d647_tl
private theorem d647_l3_ok : checkDesubChildren certSigmaS10Tbl h646_st A0 0 F 3 d647_l3 = true := checkDesubChildren_cons_of d648_ok d647_tl_ok
private def d649 : DesubTree := (DR 0)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl h646_st (A0.setP 0 2) d649 = true := rfl
private def d647_l2 : List DesubTree := d649 :: d647_l3
private theorem d647_l2_ok : checkDesubChildren certSigmaS10Tbl h646_st A0 0 F 2 d647_l2 = true := checkDesubChildren_cons_of d649_ok d647_l3_ok
private def d650 : DesubTree := (DR 6)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl h646_st (A0.setP 0 1) d650 = true := rfl
private def d647_l1 : List DesubTree := d650 :: d647_l2
private theorem d647_l1_ok : checkDesubChildren certSigmaS10Tbl h646_st A0 0 F 1 d647_l1 = true := checkDesubChildren_cons_of d650_ok d647_l2_ok
private def d651 : DesubTree := (DR 6)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl h646_st (A0.setP 0 0) d651 = true := rfl
private def d647_l0 : List DesubTree := d651 :: d647_l1
private theorem d647_l0_ok : checkDesubChildren certSigmaS10Tbl h646_st A0 0 F 0 d647_l0 = true := checkDesubChildren_cons_of d651_ok d647_l1_ok
private def d647 : DesubTree := BP 0 d647_l0
private theorem d647_ok : checkDesubTree certSigmaS10Tbl h646_st A0 d647 = true := checkDesubTree_branchP_of rfl d647_l0_ok
private def h646 : HereWit := HD d647
private theorem h646_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F] h646 = true := checkHereWit_deadDesub_of (st' := h646_st) rfl d647_ok
private def h653_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [F,T,F,F] [F,F,T,F,F]),(SF [3] [] [F,T,F,F] [F,F,T,F,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,F,T,F,F]] [] [F])] 3)
private def d654_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0)]
private theorem d654_tl_ok : checkDesubChildren certSigmaS10Tbl h653_st A0 0 F 4 d654_tl = true := rfl
private def d655 : DesubTree := (DR 6)
private theorem d655_ok : checkDesubTree certSigmaS10Tbl h653_st (A0.setP 0 3) d655 = true := rfl
private def d654_l3 : List DesubTree := d655 :: d654_tl
private theorem d654_l3_ok : checkDesubChildren certSigmaS10Tbl h653_st A0 0 F 3 d654_l3 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d656 : DesubTree := (DR 0)
private theorem d656_ok : checkDesubTree certSigmaS10Tbl h653_st (A0.setP 0 2) d656 = true := rfl
private def d654_l2 : List DesubTree := d656 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS10Tbl h653_st A0 0 F 2 d654_l2 = true := checkDesubChildren_cons_of d656_ok d654_l3_ok
private def d657 : DesubTree := (DR 6)
private theorem d657_ok : checkDesubTree certSigmaS10Tbl h653_st (A0.setP 0 1) d657 = true := rfl
private def d654_l1 : List DesubTree := d657 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS10Tbl h653_st A0 0 F 1 d654_l1 = true := checkDesubChildren_cons_of d657_ok d654_l2_ok
private def d658 : DesubTree := (DR 6)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl h653_st (A0.setP 0 0) d658 = true := rfl
private def d654_l0 : List DesubTree := d658 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS10Tbl h653_st A0 0 F 0 d654_l0 = true := checkDesubChildren_cons_of d658_ok d654_l1_ok
private def d654 : DesubTree := BP 0 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS10Tbl h653_st A0 d654 = true := checkDesubTree_branchP_of rfl d654_l0_ok
private def h653 : HereWit := HD d654
private theorem h653_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F] h653 = true := checkHereWit_deadDesub_of (st' := h653_st) rfl d654_ok
private def h660 : HereWit := (DF 1)
private theorem h660_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,F] h660 = true := rfl
private def t661 : ShortTree := PF
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,F] t661 = true := rfl
private def h663 : HereWit := (DF 1)
private theorem h663_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,F] h663 = true := rfl
private def t664 : ShortTree := (PR 1 2)
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,F] t664 = true := rfl
private def h666 : HereWit := (HS (SW 2594 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h666_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,F] h666 = true := rfl
private def h668_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [3] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d669_tl : List DesubTree := [(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d669_tl_ok : checkDesubChildren certSigmaS10Tbl h668_st A0 0 F 1 d669_tl = true := rfl
private def d670_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d670_tl_ok : checkDesubChildren certSigmaS10Tbl h668_st (A0.setP 0 0) 1 T 4 d670_tl = true := rfl
private def d671 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d671_ok : checkDesubTree certSigmaS10Tbl h668_st ((A0.setP 0 0).setS 1 3) d671 = true := rfl
private def d670_l3 : List DesubTree := d671 :: d670_tl
private theorem d670_l3_ok : checkDesubChildren certSigmaS10Tbl h668_st (A0.setP 0 0) 1 T 3 d670_l3 = true := checkDesubChildren_cons_of d671_ok d670_tl_ok
private def d672 : DesubTree := (DG 0 0)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl h668_st ((A0.setP 0 0).setS 1 2) d672 = true := rfl
private def d670_l2 : List DesubTree := d672 :: d670_l3
private theorem d670_l2_ok : checkDesubChildren certSigmaS10Tbl h668_st (A0.setP 0 0) 1 T 2 d670_l2 = true := checkDesubChildren_cons_of d672_ok d670_l3_ok
private def d673 : DesubTree := (DG 0 0)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl h668_st ((A0.setP 0 0).setS 1 1) d673 = true := rfl
private def d670_l1 : List DesubTree := d673 :: d670_l2
private theorem d670_l1_ok : checkDesubChildren certSigmaS10Tbl h668_st (A0.setP 0 0) 1 T 1 d670_l1 = true := checkDesubChildren_cons_of d673_ok d670_l2_ok
private def d674 : DesubTree := (DG 0 0)
private theorem d674_ok : checkDesubTree certSigmaS10Tbl h668_st ((A0.setP 0 0).setS 1 0) d674 = true := rfl
private def d670_l0 : List DesubTree := d674 :: d670_l1
private theorem d670_l0_ok : checkDesubChildren certSigmaS10Tbl h668_st (A0.setP 0 0) 1 T 0 d670_l0 = true := checkDesubChildren_cons_of d674_ok d670_l1_ok
private def d670 : DesubTree := BS 1 d670_l0
private theorem d670_ok : checkDesubTree certSigmaS10Tbl h668_st (A0.setP 0 0) d670 = true := checkDesubTree_branchS_of rfl d670_l0_ok
private def d669_l0 : List DesubTree := d670 :: d669_tl
private theorem d669_l0_ok : checkDesubChildren certSigmaS10Tbl h668_st A0 0 F 0 d669_l0 = true := checkDesubChildren_cons_of d670_ok d669_tl_ok
private def d669 : DesubTree := BP 0 d669_l0
private theorem d669_ok : checkDesubTree certSigmaS10Tbl h668_st A0 d669 = true := checkDesubTree_branchP_of rfl d669_l0_ok
private def h668 : HereWit := HD d669
private theorem h668_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F,F,T,F] h668 = true := checkHereWit_deadDesub_of (st' := h668_st) rfl d669_ok
private def h676 : HereWit := (DF 1)
private theorem h676_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,T,F,F,T,F] h676 = true := rfl
private def t677 : ShortTree := PF
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,T,F,F,T,F] t677 = true := rfl
private def h679 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h679_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,T,F,F,T,F] h679 = true := rfl
private def h681 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6)]))
private theorem h681_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,F,T,T,F,F,T,F] h681 = true := rfl
private def t682 : ShortTree := (SN (some (DF 1)) PF (SL (DF 1)))
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,F,T,T,F,F,T,F] t682 = true := rfl
private def t683 : ShortTree := PF
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,F,T,T,F,F,T,F] t683 = true := rfl
private def t680 : ShortTree := SN (some h681) t682 t683
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,T,F,F,T,F] t680 = true := checkShortTree_node_of h681_ok t682_ok t683_ok
private def h685_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [3] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d686_tl : List DesubTree := [(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d686_tl_ok : checkDesubChildren certSigmaS10Tbl h685_st A0 0 F 4 d686_tl = true := rfl
private def d687 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0)])
private theorem d687_ok : checkDesubTree certSigmaS10Tbl h685_st (A0.setP 0 3) d687 = true := rfl
private def d686_l3 : List DesubTree := d687 :: d686_tl
private theorem d686_l3_ok : checkDesubChildren certSigmaS10Tbl h685_st A0 0 F 3 d686_l3 = true := checkDesubChildren_cons_of d687_ok d686_tl_ok
private def d688 : DesubTree := (DR 0)
private theorem d688_ok : checkDesubTree certSigmaS10Tbl h685_st (A0.setP 0 2) d688 = true := rfl
private def d686_l2 : List DesubTree := d688 :: d686_l3
private theorem d686_l2_ok : checkDesubChildren certSigmaS10Tbl h685_st A0 0 F 2 d686_l2 = true := checkDesubChildren_cons_of d688_ok d686_l3_ok
private def d689 : DesubTree := (DR 6)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl h685_st (A0.setP 0 1) d689 = true := rfl
private def d686_l1 : List DesubTree := d689 :: d686_l2
private theorem d686_l1_ok : checkDesubChildren certSigmaS10Tbl h685_st A0 0 F 1 d686_l1 = true := checkDesubChildren_cons_of d689_ok d686_l2_ok
private def d690 : DesubTree := (DR 6)
private theorem d690_ok : checkDesubTree certSigmaS10Tbl h685_st (A0.setP 0 0) d690 = true := rfl
private def d686_l0 : List DesubTree := d690 :: d686_l1
private theorem d686_l0_ok : checkDesubChildren certSigmaS10Tbl h685_st A0 0 F 0 d686_l0 = true := checkDesubChildren_cons_of d690_ok d686_l1_ok
private def d686 : DesubTree := BP 0 d686_l0
private theorem d686_ok : checkDesubTree certSigmaS10Tbl h685_st A0 d686 = true := checkDesubTree_branchP_of rfl d686_l0_ok
private def h685 : HereWit := HD d686
private theorem h685_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,T,F,F,T,F] h685 = true := checkHereWit_deadDesub_of (st' := h685_st) rfl d686_ok
private def t691 : ShortTree := (SN (some (DF 1)) PF (SL (HS (SW 2595 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))))
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,T,F,F,T,F] t691 = true := rfl
private def t692 : ShortTree := PF
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,T,F,F,T,F] t692 = true := rfl
private def t684 : ShortTree := SN (some h685) t691 t692
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,T,F,F,T,F] t684 = true := checkShortTree_node_of h685_ok t691_ok t692_ok
private def t678 : ShortTree := SN (some h679) t680 t684
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,T,F,F,T,F] t678 = true := checkShortTree_node_of h679_ok t680_ok t684_ok
private def t675 : ShortTree := SN (some h676) t677 t678
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F,F,T,F] t675 = true := checkShortTree_node_of h676_ok t677_ok t678_ok
private def t693 : ShortTree := (PR 1 2)
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F,F,T,F] t693 = true := rfl
private def t667 : ShortTree := SN (some h668) t675 t693
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,F] t667 = true := checkShortTree_node_of h668_ok t675_ok t693_ok
private def t694 : ShortTree := PF
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,F] t694 = true := rfl
private def t665 : ShortTree := SN (some h666) t667 t694
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,F] t665 = true := checkShortTree_node_of h666_ok t667_ok t694_ok
private def t662 : ShortTree := SN (some h663) t664 t665
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,F] t662 = true := checkShortTree_node_of h663_ok t664_ok t665_ok
private def t659 : ShortTree := SN (some h660) t661 t662
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F] t659 = true := checkShortTree_node_of h660_ok t661_ok t662_ok
private def t695 : ShortTree := PF
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F] t695 = true := rfl
private def t652 : ShortTree := SN (some h653) t659 t695
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F] t652 = true := checkShortTree_node_of h653_ok t659_ok t695_ok
private def h697_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [T,T,F,F] [F,T,T,F,F]),(SF [3] [] [T,T,F,F] [F,T,T,F,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,T,T,F,F]] [] [F])] 3)
private def d698_tl : List DesubTree := [(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d698_tl_ok : checkDesubChildren certSigmaS10Tbl h697_st A0 0 F 4 d698_tl = true := rfl
private def d699 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0)])
private theorem d699_ok : checkDesubTree certSigmaS10Tbl h697_st (A0.setP 0 3) d699 = true := rfl
private def d698_l3 : List DesubTree := d699 :: d698_tl
private theorem d698_l3_ok : checkDesubChildren certSigmaS10Tbl h697_st A0 0 F 3 d698_l3 = true := checkDesubChildren_cons_of d699_ok d698_tl_ok
private def d700 : DesubTree := (DR 0)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl h697_st (A0.setP 0 2) d700 = true := rfl
private def d698_l2 : List DesubTree := d700 :: d698_l3
private theorem d698_l2_ok : checkDesubChildren certSigmaS10Tbl h697_st A0 0 F 2 d698_l2 = true := checkDesubChildren_cons_of d700_ok d698_l3_ok
private def d701_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d701_tl_ok : checkDesubChildren certSigmaS10Tbl h697_st (A0.setP 0 1) 1 T 6 d701_tl = true := rfl
private def d702 : DesubTree := (DG 0 0)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl h697_st ((A0.setP 0 1).setS 1 5) d702 = true := rfl
private def d701_l5 : List DesubTree := d702 :: d701_tl
private theorem d701_l5_ok : checkDesubChildren certSigmaS10Tbl h697_st (A0.setP 0 1) 1 T 5 d701_l5 = true := checkDesubChildren_cons_of d702_ok d701_tl_ok
private def d703 : DesubTree := (DG 0 0)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl h697_st ((A0.setP 0 1).setS 1 4) d703 = true := rfl
private def d701_l4 : List DesubTree := d703 :: d701_l5
private theorem d701_l4_ok : checkDesubChildren certSigmaS10Tbl h697_st (A0.setP 0 1) 1 T 4 d701_l4 = true := checkDesubChildren_cons_of d703_ok d701_l5_ok
private def d704 : DesubTree := (DG 0 0)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl h697_st ((A0.setP 0 1).setS 1 3) d704 = true := rfl
private def d701_l3 : List DesubTree := d704 :: d701_l4
private theorem d701_l3_ok : checkDesubChildren certSigmaS10Tbl h697_st (A0.setP 0 1) 1 T 3 d701_l3 = true := checkDesubChildren_cons_of d704_ok d701_l4_ok
private def d705 : DesubTree := (DG 0 0)
private theorem d705_ok : checkDesubTree certSigmaS10Tbl h697_st ((A0.setP 0 1).setS 1 2) d705 = true := rfl
private def d701_l2 : List DesubTree := d705 :: d701_l3
private theorem d701_l2_ok : checkDesubChildren certSigmaS10Tbl h697_st (A0.setP 0 1) 1 T 2 d701_l2 = true := checkDesubChildren_cons_of d705_ok d701_l3_ok
private def d706 : DesubTree := (DG 0 0)
private theorem d706_ok : checkDesubTree certSigmaS10Tbl h697_st ((A0.setP 0 1).setS 1 1) d706 = true := rfl
private def d701_l1 : List DesubTree := d706 :: d701_l2
private theorem d701_l1_ok : checkDesubChildren certSigmaS10Tbl h697_st (A0.setP 0 1) 1 T 1 d701_l1 = true := checkDesubChildren_cons_of d706_ok d701_l2_ok
private def d707 : DesubTree := (DG 0 0)
private theorem d707_ok : checkDesubTree certSigmaS10Tbl h697_st ((A0.setP 0 1).setS 1 0) d707 = true := rfl
private def d701_l0 : List DesubTree := d707 :: d701_l1
private theorem d701_l0_ok : checkDesubChildren certSigmaS10Tbl h697_st (A0.setP 0 1) 1 T 0 d701_l0 = true := checkDesubChildren_cons_of d707_ok d701_l1_ok
private def d701 : DesubTree := BS 1 d701_l0
private theorem d701_ok : checkDesubTree certSigmaS10Tbl h697_st (A0.setP 0 1) d701 = true := checkDesubTree_branchS_of rfl d701_l0_ok
private def d698_l1 : List DesubTree := d701 :: d698_l2
private theorem d698_l1_ok : checkDesubChildren certSigmaS10Tbl h697_st A0 0 F 1 d698_l1 = true := checkDesubChildren_cons_of d701_ok d698_l2_ok
private def d708 : DesubTree := (DR 6)
private theorem d708_ok : checkDesubTree certSigmaS10Tbl h697_st (A0.setP 0 0) d708 = true := rfl
private def d698_l0 : List DesubTree := d708 :: d698_l1
private theorem d698_l0_ok : checkDesubChildren certSigmaS10Tbl h697_st A0 0 F 0 d698_l0 = true := checkDesubChildren_cons_of d708_ok d698_l1_ok
private def d698 : DesubTree := BP 0 d698_l0
private theorem d698_ok : checkDesubTree certSigmaS10Tbl h697_st A0 d698 = true := checkDesubTree_branchP_of rfl d698_l0_ok
private def h697 : HereWit := HD d698
private theorem h697_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F] h697 = true := checkHereWit_deadDesub_of (st' := h697_st) rfl d698_ok
private def h710_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [3] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,F,T,T,F,F]] [] [F])] 3)
private def d711_tl : List DesubTree := [(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d711_tl_ok : checkDesubChildren certSigmaS10Tbl h710_st A0 0 F 1 d711_tl = true := rfl
private def d712_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d712_tl_ok : checkDesubChildren certSigmaS10Tbl h710_st (A0.setP 0 0) 1 T 4 d712_tl = true := rfl
private def d713 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d713_ok : checkDesubTree certSigmaS10Tbl h710_st ((A0.setP 0 0).setS 1 3) d713 = true := rfl
private def d712_l3 : List DesubTree := d713 :: d712_tl
private theorem d712_l3_ok : checkDesubChildren certSigmaS10Tbl h710_st (A0.setP 0 0) 1 T 3 d712_l3 = true := checkDesubChildren_cons_of d713_ok d712_tl_ok
private def d714 : DesubTree := (DG 0 0)
private theorem d714_ok : checkDesubTree certSigmaS10Tbl h710_st ((A0.setP 0 0).setS 1 2) d714 = true := rfl
private def d712_l2 : List DesubTree := d714 :: d712_l3
private theorem d712_l2_ok : checkDesubChildren certSigmaS10Tbl h710_st (A0.setP 0 0) 1 T 2 d712_l2 = true := checkDesubChildren_cons_of d714_ok d712_l3_ok
private def d715 : DesubTree := (DG 0 0)
private theorem d715_ok : checkDesubTree certSigmaS10Tbl h710_st ((A0.setP 0 0).setS 1 1) d715 = true := rfl
private def d712_l1 : List DesubTree := d715 :: d712_l2
private theorem d712_l1_ok : checkDesubChildren certSigmaS10Tbl h710_st (A0.setP 0 0) 1 T 1 d712_l1 = true := checkDesubChildren_cons_of d715_ok d712_l2_ok
private def d716 : DesubTree := (DG 0 0)
private theorem d716_ok : checkDesubTree certSigmaS10Tbl h710_st ((A0.setP 0 0).setS 1 0) d716 = true := rfl
private def d712_l0 : List DesubTree := d716 :: d712_l1
private theorem d712_l0_ok : checkDesubChildren certSigmaS10Tbl h710_st (A0.setP 0 0) 1 T 0 d712_l0 = true := checkDesubChildren_cons_of d716_ok d712_l1_ok
private def d712 : DesubTree := BS 1 d712_l0
private theorem d712_ok : checkDesubTree certSigmaS10Tbl h710_st (A0.setP 0 0) d712 = true := checkDesubTree_branchS_of rfl d712_l0_ok
private def d711_l0 : List DesubTree := d712 :: d711_tl
private theorem d711_l0_ok : checkDesubChildren certSigmaS10Tbl h710_st A0 0 F 0 d711_l0 = true := checkDesubChildren_cons_of d712_ok d711_tl_ok
private def d711 : DesubTree := BP 0 d711_l0
private theorem d711_ok : checkDesubTree certSigmaS10Tbl h710_st A0 d711 = true := checkDesubTree_branchP_of rfl d711_l0_ok
private def h710 : HereWit := HD d711
private theorem h710_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F] h710 = true := checkHereWit_deadDesub_of (st' := h710_st) rfl d711_ok
private def h718 : HereWit := (DF 1)
private theorem h718_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,T,F] h718 = true := rfl
private def t719 : ShortTree := PF
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,T,F] t719 = true := rfl
private def h721 : HereWit := (HS (SW 2596 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h721_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,T,F] h721 = true := rfl
private def h723 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h723_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,F,T,T,F] h723 = true := rfl
private def h725 : HereWit := (DF 1)
private theorem h725_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,F,F,T,T,F] h725 = true := rfl
private def t726 : ShortTree := PF
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,F,F,T,T,F] t726 = true := rfl
private def h728 : HereWit := (DF 1)
private theorem h728_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,F,F,T,T,F] h728 = true := rfl
private def t729 : ShortTree := PF
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,F,F,T,T,F] t729 = true := rfl
private def h731 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h731_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,F,F,T,T,F] h731 = true := rfl
private def h733 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h733_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F,F,T,F,F,T,T,F] h733 = true := rfl
private def t734 : ShortTree := (SL (DF 1))
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F,F,T,F,F,T,T,F] t734 = true := rfl
private def t735 : ShortTree := PF
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F,F,T,F,F,T,T,F] t735 = true := rfl
private def t732 : ShortTree := SN (some h733) t734 t735
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,F,F,T,T,F] t732 = true := checkShortTree_node_of h733_ok t734_ok t735_ok
private def t736 : ShortTree := PF
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,F,F,T,T,F] t736 = true := rfl
private def t730 : ShortTree := SN (some h731) t732 t736
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,F,F,T,T,F] t730 = true := checkShortTree_node_of h731_ok t732_ok t736_ok
private def t727 : ShortTree := SN (some h728) t729 t730
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,F,F,T,T,F] t727 = true := checkShortTree_node_of h728_ok t729_ok t730_ok
private def t724 : ShortTree := SN (some h725) t726 t727
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,F,T,T,F] t724 = true := checkShortTree_node_of h725_ok t726_ok t727_ok
private def t737 : ShortTree := PF
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,F,T,T,F] t737 = true := rfl
private def t722 : ShortTree := SN (some h723) t724 t737
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,T,F] t722 = true := checkShortTree_node_of h723_ok t724_ok t737_ok
private def h739 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h739_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,T,F] h739 = true := rfl
private def h741 : HereWit := (DF 1)
private theorem h741_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F,F,T,T,F] h741 = true := rfl
private def t742 : ShortTree := PF
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F,F,T,T,F] t742 = true := rfl
private def h744 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h744_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,T,T,F,F,T,T,F] h744 = true := rfl
private def h746 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h746_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,T,T,F,F,T,T,F] h746 = true := rfl
private def t747 : ShortTree := (SN (some (DF 1)) PF (SL (HS (SW 2597 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))))
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,T,T,F,F,T,T,F] t747 = true := rfl
private def t748 : ShortTree := PF
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,T,T,F,F,T,T,F] t748 = true := rfl
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,T,T,F,F,T,T,F] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def t749 : ShortTree := PF
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,T,T,F,F,T,T,F] t749 = true := rfl
private def t743 : ShortTree := SN (some h744) t745 t749
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F,F,T,T,F] t743 = true := checkShortTree_node_of h744_ok t745_ok t749_ok
private def t740 : ShortTree := SN (some h741) t742 t743
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,T,F] t740 = true := checkShortTree_node_of h741_ok t742_ok t743_ok
private def t750 : ShortTree := PF
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,T,F] t750 = true := rfl
private def t738 : ShortTree := SN (some h739) t740 t750
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,T,F] t738 = true := checkShortTree_node_of h739_ok t740_ok t750_ok
private def t720 : ShortTree := SN (some h721) t722 t738
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,T,F] t720 = true := checkShortTree_node_of h721_ok t722_ok t738_ok
private def t717 : ShortTree := SN (some h718) t719 t720
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F] t717 = true := checkShortTree_node_of h718_ok t719_ok t720_ok
private def h752 : HereWit := (HS (SW 2598 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h752_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,T,T,F] h752 = true := rfl
private def h754_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [3] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d755_tl : List DesubTree := [(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d755_tl_ok : checkDesubChildren certSigmaS10Tbl h754_st A0 0 F 1 d755_tl = true := rfl
private def d756_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d756_tl_ok : checkDesubChildren certSigmaS10Tbl h754_st (A0.setP 0 0) 1 T 4 d756_tl = true := rfl
private def d757 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d757_ok : checkDesubTree certSigmaS10Tbl h754_st ((A0.setP 0 0).setS 1 3) d757 = true := rfl
private def d756_l3 : List DesubTree := d757 :: d756_tl
private theorem d756_l3_ok : checkDesubChildren certSigmaS10Tbl h754_st (A0.setP 0 0) 1 T 3 d756_l3 = true := checkDesubChildren_cons_of d757_ok d756_tl_ok
private def d758 : DesubTree := (DG 0 0)
private theorem d758_ok : checkDesubTree certSigmaS10Tbl h754_st ((A0.setP 0 0).setS 1 2) d758 = true := rfl
private def d756_l2 : List DesubTree := d758 :: d756_l3
private theorem d756_l2_ok : checkDesubChildren certSigmaS10Tbl h754_st (A0.setP 0 0) 1 T 2 d756_l2 = true := checkDesubChildren_cons_of d758_ok d756_l3_ok
private def d759 : DesubTree := (DG 0 0)
private theorem d759_ok : checkDesubTree certSigmaS10Tbl h754_st ((A0.setP 0 0).setS 1 1) d759 = true := rfl
private def d756_l1 : List DesubTree := d759 :: d756_l2
private theorem d756_l1_ok : checkDesubChildren certSigmaS10Tbl h754_st (A0.setP 0 0) 1 T 1 d756_l1 = true := checkDesubChildren_cons_of d759_ok d756_l2_ok
private def d760 : DesubTree := (DG 0 0)
private theorem d760_ok : checkDesubTree certSigmaS10Tbl h754_st ((A0.setP 0 0).setS 1 0) d760 = true := rfl
private def d756_l0 : List DesubTree := d760 :: d756_l1
private theorem d756_l0_ok : checkDesubChildren certSigmaS10Tbl h754_st (A0.setP 0 0) 1 T 0 d756_l0 = true := checkDesubChildren_cons_of d760_ok d756_l1_ok
private def d756 : DesubTree := BS 1 d756_l0
private theorem d756_ok : checkDesubTree certSigmaS10Tbl h754_st (A0.setP 0 0) d756 = true := checkDesubTree_branchS_of rfl d756_l0_ok
private def d755_l0 : List DesubTree := d756 :: d755_tl
private theorem d755_l0_ok : checkDesubChildren certSigmaS10Tbl h754_st A0 0 F 0 d755_l0 = true := checkDesubChildren_cons_of d756_ok d755_tl_ok
private def d755 : DesubTree := BP 0 d755_l0
private theorem d755_ok : checkDesubTree certSigmaS10Tbl h754_st A0 d755 = true := checkDesubTree_branchP_of rfl d755_l0_ok
private def h754 : HereWit := HD d755
private theorem h754_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,T,T,F] h754 = true := checkHereWit_deadDesub_of (st' := h754_st) rfl d755_ok
private def h762 : HereWit := (DF 1)
private theorem h762_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,F,T,T,F] h762 = true := rfl
private def t763 : ShortTree := PF
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,F,T,T,F] t763 = true := rfl
private def h765_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [3] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d766_tl : List DesubTree := [(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d766_tl_ok : checkDesubChildren certSigmaS10Tbl h765_st A0 0 F 4 d766_tl = true := rfl
private def d767 : DesubTree := (DR 6)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl h765_st (A0.setP 0 3) d767 = true := rfl
private def d766_l3 : List DesubTree := d767 :: d766_tl
private theorem d766_l3_ok : checkDesubChildren certSigmaS10Tbl h765_st A0 0 F 3 d766_l3 = true := checkDesubChildren_cons_of d767_ok d766_tl_ok
private def d768 : DesubTree := (DR 0)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl h765_st (A0.setP 0 2) d768 = true := rfl
private def d766_l2 : List DesubTree := d768 :: d766_l3
private theorem d766_l2_ok : checkDesubChildren certSigmaS10Tbl h765_st A0 0 F 2 d766_l2 = true := checkDesubChildren_cons_of d768_ok d766_l3_ok
private def d769 : DesubTree := (DR 6)
private theorem d769_ok : checkDesubTree certSigmaS10Tbl h765_st (A0.setP 0 1) d769 = true := rfl
private def d766_l1 : List DesubTree := d769 :: d766_l2
private theorem d766_l1_ok : checkDesubChildren certSigmaS10Tbl h765_st A0 0 F 1 d766_l1 = true := checkDesubChildren_cons_of d769_ok d766_l2_ok
private def d770 : DesubTree := (DR 6)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl h765_st (A0.setP 0 0) d770 = true := rfl
private def d766_l0 : List DesubTree := d770 :: d766_l1
private theorem d766_l0_ok : checkDesubChildren certSigmaS10Tbl h765_st A0 0 F 0 d766_l0 = true := checkDesubChildren_cons_of d770_ok d766_l1_ok
private def d766 : DesubTree := BP 0 d766_l0
private theorem d766_ok : checkDesubTree certSigmaS10Tbl h765_st A0 d766 = true := checkDesubTree_branchP_of rfl d766_l0_ok
private def h765 : HereWit := HD d766
private theorem h765_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,F,T,T,F] h765 = true := checkHereWit_deadDesub_of (st' := h765_st) rfl d766_ok
private def h772_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [3] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d773_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0)]
private theorem d773_tl_ok : checkDesubChildren certSigmaS10Tbl h772_st A0 0 F 4 d773_tl = true := rfl
private def d774 : DesubTree := (DR 6)
private theorem d774_ok : checkDesubTree certSigmaS10Tbl h772_st (A0.setP 0 3) d774 = true := rfl
private def d773_l3 : List DesubTree := d774 :: d773_tl
private theorem d773_l3_ok : checkDesubChildren certSigmaS10Tbl h772_st A0 0 F 3 d773_l3 = true := checkDesubChildren_cons_of d774_ok d773_tl_ok
private def d775 : DesubTree := (DR 0)
private theorem d775_ok : checkDesubTree certSigmaS10Tbl h772_st (A0.setP 0 2) d775 = true := rfl
private def d773_l2 : List DesubTree := d775 :: d773_l3
private theorem d773_l2_ok : checkDesubChildren certSigmaS10Tbl h772_st A0 0 F 2 d773_l2 = true := checkDesubChildren_cons_of d775_ok d773_l3_ok
private def d776 : DesubTree := (DR 6)
private theorem d776_ok : checkDesubTree certSigmaS10Tbl h772_st (A0.setP 0 1) d776 = true := rfl
private def d773_l1 : List DesubTree := d776 :: d773_l2
private theorem d773_l1_ok : checkDesubChildren certSigmaS10Tbl h772_st A0 0 F 1 d773_l1 = true := checkDesubChildren_cons_of d776_ok d773_l2_ok
private def d777 : DesubTree := (DR 6)
private theorem d777_ok : checkDesubTree certSigmaS10Tbl h772_st (A0.setP 0 0) d777 = true := rfl
private def d773_l0 : List DesubTree := d777 :: d773_l1
private theorem d773_l0_ok : checkDesubChildren certSigmaS10Tbl h772_st A0 0 F 0 d773_l0 = true := checkDesubChildren_cons_of d777_ok d773_l1_ok
private def d773 : DesubTree := BP 0 d773_l0
private theorem d773_ok : checkDesubTree certSigmaS10Tbl h772_st A0 d773 = true := checkDesubTree_branchP_of rfl d773_l0_ok
private def h772 : HereWit := HD d773
private theorem h772_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,F,T,F,T,T,F] h772 = true := checkHereWit_deadDesub_of (st' := h772_st) rfl d773_ok
private def t778 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (HS (SW 2599 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))))
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,F,T,F,T,T,F] t778 = true := rfl
private def t779 : ShortTree := PF
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,F,T,F,T,T,F] t779 = true := rfl
private def t771 : ShortTree := SN (some h772) t778 t779
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,F,T,T,F] t771 = true := checkShortTree_node_of h772_ok t778_ok t779_ok
private def h781 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h781_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,F,T,T,F] h781 = true := rfl
private def h783 : HereWit := (DF 1)
private theorem h783_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F,F,T,F,T,T,F] h783 = true := rfl
private def t784 : ShortTree := PF
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F,F,T,F,T,T,F] t784 = true := rfl
private def h786 : HereWit := (HS (SW 2600 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h786_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,T,T,F,F,T,F,T,T,F] h786 = true := rfl
private def t787 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])))
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,T,T,F,F,T,F,T,T,F] t787 = true := rfl
private def t788 : ShortTree := PF
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,T,T,F,F,T,F,T,T,F] t788 = true := rfl
private def t785 : ShortTree := SN (some h786) t787 t788
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F,F,T,F,T,T,F] t785 = true := checkShortTree_node_of h786_ok t787_ok t788_ok
private def t782 : ShortTree := SN (some h783) t784 t785
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,F,T,T,F] t782 = true := checkShortTree_node_of h783_ok t784_ok t785_ok
private def t789 : ShortTree := PF
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,F,T,T,F] t789 = true := rfl
private def t780 : ShortTree := SN (some h781) t782 t789
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,F,T,T,F] t780 = true := checkShortTree_node_of h781_ok t782_ok t789_ok
private def t764 : ShortTree := SN (some h765) t771 t780
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,F,T,T,F] t764 = true := checkShortTree_node_of h765_ok t771_ok t780_ok
private def t761 : ShortTree := SN (some h762) t763 t764
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,T,T,F] t761 = true := checkShortTree_node_of h762_ok t763_ok t764_ok
private def t790 : ShortTree := PF
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,T,T,F] t790 = true := rfl
private def t753 : ShortTree := SN (some h754) t761 t790
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,T,T,F] t753 = true := checkShortTree_node_of h754_ok t761_ok t790_ok
private def t791 : ShortTree := PF
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,T,T,F] t791 = true := rfl
private def t751 : ShortTree := SN (some h752) t753 t791
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F] t751 = true := checkShortTree_node_of h752_ok t753_ok t791_ok
private def t709 : ShortTree := SN (some h710) t717 t751
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F] t709 = true := checkShortTree_node_of h710_ok t717_ok t751_ok
private def t792 : ShortTree := PF
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F] t792 = true := rfl
private def t696 : ShortTree := SN (some h697) t709 t792
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F] t696 = true := checkShortTree_node_of h697_ok t709_ok t792_ok
private def t645 : ShortTree := SN (some h646) t652 t696
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F] t645 = true := checkShortTree_node_of h646_ok t652_ok t696_ok
private def t642 : ShortTree := SN (some h643) t644 t645
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F] t642 = true := checkShortTree_node_of h643_ok t644_ok t645_ok
private def h794 : HereWit := (HS (SW 3736 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))
private theorem h794_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T] h794 = true := rfl
private def h796_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [F,T,F] [F,F,T,F]),(SF [3] [] [F,T,F] [F,F,T,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,F,T,F]] [] [F])] 3)
private def d797_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0)]
private theorem d797_tl_ok : checkDesubChildren certSigmaS10Tbl h796_st A0 0 F 4 d797_tl = true := rfl
private def d798 : DesubTree := (DR 6)
private theorem d798_ok : checkDesubTree certSigmaS10Tbl h796_st (A0.setP 0 3) d798 = true := rfl
private def d797_l3 : List DesubTree := d798 :: d797_tl
private theorem d797_l3_ok : checkDesubChildren certSigmaS10Tbl h796_st A0 0 F 3 d797_l3 = true := checkDesubChildren_cons_of d798_ok d797_tl_ok
private def d799 : DesubTree := (DR 0)
private theorem d799_ok : checkDesubTree certSigmaS10Tbl h796_st (A0.setP 0 2) d799 = true := rfl
private def d797_l2 : List DesubTree := d799 :: d797_l3
private theorem d797_l2_ok : checkDesubChildren certSigmaS10Tbl h796_st A0 0 F 2 d797_l2 = true := checkDesubChildren_cons_of d799_ok d797_l3_ok
private def d800 : DesubTree := (DR 6)
private theorem d800_ok : checkDesubTree certSigmaS10Tbl h796_st (A0.setP 0 1) d800 = true := rfl
private def d797_l1 : List DesubTree := d800 :: d797_l2
private theorem d797_l1_ok : checkDesubChildren certSigmaS10Tbl h796_st A0 0 F 1 d797_l1 = true := checkDesubChildren_cons_of d800_ok d797_l2_ok
private def d801_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d801_tl_ok : checkDesubChildren certSigmaS10Tbl h796_st (A0.setP 0 0) 1 T 4 d801_tl = true := rfl
private def d802 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)])
private theorem d802_ok : checkDesubTree certSigmaS10Tbl h796_st ((A0.setP 0 0).setS 1 3) d802 = true := rfl
private def d801_l3 : List DesubTree := d802 :: d801_tl
private theorem d801_l3_ok : checkDesubChildren certSigmaS10Tbl h796_st (A0.setP 0 0) 1 T 3 d801_l3 = true := checkDesubChildren_cons_of d802_ok d801_tl_ok
private def d803 : DesubTree := (DG 0 0)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl h796_st ((A0.setP 0 0).setS 1 2) d803 = true := rfl
private def d801_l2 : List DesubTree := d803 :: d801_l3
private theorem d801_l2_ok : checkDesubChildren certSigmaS10Tbl h796_st (A0.setP 0 0) 1 T 2 d801_l2 = true := checkDesubChildren_cons_of d803_ok d801_l3_ok
private def d804 : DesubTree := (DG 0 0)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl h796_st ((A0.setP 0 0).setS 1 1) d804 = true := rfl
private def d801_l1 : List DesubTree := d804 :: d801_l2
private theorem d801_l1_ok : checkDesubChildren certSigmaS10Tbl h796_st (A0.setP 0 0) 1 T 1 d801_l1 = true := checkDesubChildren_cons_of d804_ok d801_l2_ok
private def d805 : DesubTree := (DG 0 0)
private theorem d805_ok : checkDesubTree certSigmaS10Tbl h796_st ((A0.setP 0 0).setS 1 0) d805 = true := rfl
private def d801_l0 : List DesubTree := d805 :: d801_l1
private theorem d801_l0_ok : checkDesubChildren certSigmaS10Tbl h796_st (A0.setP 0 0) 1 T 0 d801_l0 = true := checkDesubChildren_cons_of d805_ok d801_l1_ok
private def d801 : DesubTree := BS 1 d801_l0
private theorem d801_ok : checkDesubTree certSigmaS10Tbl h796_st (A0.setP 0 0) d801 = true := checkDesubTree_branchS_of rfl d801_l0_ok
private def d797_l0 : List DesubTree := d801 :: d797_l1
private theorem d797_l0_ok : checkDesubChildren certSigmaS10Tbl h796_st A0 0 F 0 d797_l0 = true := checkDesubChildren_cons_of d801_ok d797_l1_ok
private def d797 : DesubTree := BP 0 d797_l0
private theorem d797_ok : checkDesubTree certSigmaS10Tbl h796_st A0 d797 = true := checkDesubTree_branchP_of rfl d797_l0_ok
private def h796 : HereWit := HD d797
private theorem h796_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T] h796 = true := checkHereWit_deadDesub_of (st' := h796_st) rfl d797_ok
private def h807 : HereWit := (DF 1)
private theorem h807_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T] h807 = true := rfl
private def t808 : ShortTree := PF
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T] t808 = true := rfl
private def h810 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h810_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T] h810 = true := rfl
private def h812 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h812_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,F,T] h812 = true := rfl
private def h814 : HereWit := (DF 1)
private theorem h814_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,F,F,T] h814 = true := rfl
private def t815 : ShortTree := PF
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,F,F,T] t815 = true := rfl
private def h817 : HereWit := (DF 1)
private theorem h817_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,F,F,T] h817 = true := rfl
private def t818 : ShortTree := PF
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,F,F,T] t818 = true := rfl
private def h820 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h820_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,F,F,T] h820 = true := rfl
private def h822 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h822_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F,F,T,F,F,T] h822 = true := rfl
private def h824 : HereWit := (DF 1)
private theorem h824_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,T,F,F,T,F,F,T] h824 = true := rfl
private def t825 : ShortTree := PF
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,T,F,F,T,F,F,T] t825 = true := rfl
private def h827 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h827_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,T,F,F,T,F,F,T] h827 = true := rfl
private def t828 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)])))
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,T,F,F,T,F,F,T] t828 = true := rfl
private def t829 : ShortTree := (SL (HS (SW 2601 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,T,F,F,T,F,F,T] t829 = true := rfl
private def t826 : ShortTree := SN (some h827) t828 t829
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,T,F,F,T,F,F,T] t826 = true := checkShortTree_node_of h827_ok t828_ok t829_ok
private def t823 : ShortTree := SN (some h824) t825 t826
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F,F,T,F,F,T] t823 = true := checkShortTree_node_of h824_ok t825_ok t826_ok
private def t830 : ShortTree := PF
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F,F,T,F,F,T] t830 = true := rfl
private def t821 : ShortTree := SN (some h822) t823 t830
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,F,F,T] t821 = true := checkShortTree_node_of h822_ok t823_ok t830_ok
private def t831 : ShortTree := PF
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,F,F,T] t831 = true := rfl
private def t819 : ShortTree := SN (some h820) t821 t831
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,F,F,T] t819 = true := checkShortTree_node_of h820_ok t821_ok t831_ok
private def t816 : ShortTree := SN (some h817) t818 t819
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,F,F,T] t816 = true := checkShortTree_node_of h817_ok t818_ok t819_ok
private def t813 : ShortTree := SN (some h814) t815 t816
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,F,T] t813 = true := checkShortTree_node_of h814_ok t815_ok t816_ok
private def t832 : ShortTree := PF
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,F,T] t832 = true := rfl
private def t811 : ShortTree := SN (some h812) t813 t832
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T] t811 = true := checkShortTree_node_of h812_ok t813_ok t832_ok
private def h834 : HereWit := (HS (SW 2602 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h834_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T] h834 = true := rfl
private def h836 : HereWit := (HS (SW 2603 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h836_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F,F,T] h836 = true := rfl
private def h838 : HereWit := (DF 1)
private theorem h838_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,T,F,F,T] h838 = true := rfl
private def t839 : ShortTree := PF
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,T,F,F,T] t839 = true := rfl
private def h841 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]))
private theorem h841_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,T,F,F,T] h841 = true := rfl
private def h843 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h843_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,F,T,T,F,F,T] h843 = true := rfl
private def h845 : HereWit := (DF 1)
private theorem h845_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,F,F,T,T,F,F,T] h845 = true := rfl
private def t846 : ShortTree := PF
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,F,F,T,T,F,F,T] t846 = true := rfl
private def h848 : HereWit := (DF 1)
private theorem h848_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,F,F,T,T,F,F,T] h848 = true := rfl
private def t849 : ShortTree := PF
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,F,F,T,T,F,F,T] t849 = true := rfl
private def t850 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 1 [(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t850_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,F,F,T,T,F,F,T] t850 = true := rfl
private def t847 : ShortTree := SN (some h848) t849 t850
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,F,F,T,T,F,F,T] t847 = true := checkShortTree_node_of h848_ok t849_ok t850_ok
private def t844 : ShortTree := SN (some h845) t846 t847
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,F,T,T,F,F,T] t844 = true := checkShortTree_node_of h845_ok t846_ok t847_ok
private def t851 : ShortTree := PF
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,F,T,T,F,F,T] t851 = true := rfl
private def t842 : ShortTree := SN (some h843) t844 t851
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,T,F,F,T] t842 = true := checkShortTree_node_of h843_ok t844_ok t851_ok
private def h853_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [3] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d854_tl : List DesubTree := [(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d854_tl_ok : checkDesubChildren certSigmaS10Tbl h853_st A0 0 F 4 d854_tl = true := rfl
private def d855 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)])
private theorem d855_ok : checkDesubTree certSigmaS10Tbl h853_st (A0.setP 0 3) d855 = true := rfl
private def d854_l3 : List DesubTree := d855 :: d854_tl
private theorem d854_l3_ok : checkDesubChildren certSigmaS10Tbl h853_st A0 0 F 3 d854_l3 = true := checkDesubChildren_cons_of d855_ok d854_tl_ok
private def d856 : DesubTree := (DR 0)
private theorem d856_ok : checkDesubTree certSigmaS10Tbl h853_st (A0.setP 0 2) d856 = true := rfl
private def d854_l2 : List DesubTree := d856 :: d854_l3
private theorem d854_l2_ok : checkDesubChildren certSigmaS10Tbl h853_st A0 0 F 2 d854_l2 = true := checkDesubChildren_cons_of d856_ok d854_l3_ok
private def d857 : DesubTree := (DR 6)
private theorem d857_ok : checkDesubTree certSigmaS10Tbl h853_st (A0.setP 0 1) d857 = true := rfl
private def d854_l1 : List DesubTree := d857 :: d854_l2
private theorem d854_l1_ok : checkDesubChildren certSigmaS10Tbl h853_st A0 0 F 1 d854_l1 = true := checkDesubChildren_cons_of d857_ok d854_l2_ok
private def d858 : DesubTree := (DR 6)
private theorem d858_ok : checkDesubTree certSigmaS10Tbl h853_st (A0.setP 0 0) d858 = true := rfl
private def d854_l0 : List DesubTree := d858 :: d854_l1
private theorem d854_l0_ok : checkDesubChildren certSigmaS10Tbl h853_st A0 0 F 0 d854_l0 = true := checkDesubChildren_cons_of d858_ok d854_l1_ok
private def d854 : DesubTree := BP 0 d854_l0
private theorem d854_ok : checkDesubTree certSigmaS10Tbl h853_st A0 d854 = true := checkDesubTree_branchP_of rfl d854_l0_ok
private def h853 : HereWit := HD d854
private theorem h853_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,T,F,F,T] h853 = true := checkHereWit_deadDesub_of (st' := h853_st) rfl d854_ok
private def h860 : HereWit := (DF 1)
private theorem h860_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F,F,T,T,F,F,T] h860 = true := rfl
private def t861 : ShortTree := PF
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F,F,T,T,F,F,T] t861 = true := rfl
private def h863_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [3] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d864_tl : List DesubTree := [(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d864_tl_ok : checkDesubChildren certSigmaS10Tbl h863_st A0 0 F 2 d864_tl = true := rfl
private def d865_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d865_tl_ok : checkDesubChildren certSigmaS10Tbl h863_st (A0.setP 0 1) 1 T 9 d865_tl = true := rfl
private def d866 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d866_ok : checkDesubTree certSigmaS10Tbl h863_st ((A0.setP 0 1).setS 1 8) d866 = true := rfl
private def d865_l8 : List DesubTree := d866 :: d865_tl
private theorem d865_l8_ok : checkDesubChildren certSigmaS10Tbl h863_st (A0.setP 0 1) 1 T 8 d865_l8 = true := checkDesubChildren_cons_of d866_ok d865_tl_ok
private def d867 : DesubTree := (DG 0 0)
private theorem d867_ok : checkDesubTree certSigmaS10Tbl h863_st ((A0.setP 0 1).setS 1 7) d867 = true := rfl
private def d865_l7 : List DesubTree := d867 :: d865_l8
private theorem d865_l7_ok : checkDesubChildren certSigmaS10Tbl h863_st (A0.setP 0 1) 1 T 7 d865_l7 = true := checkDesubChildren_cons_of d867_ok d865_l8_ok
private def d868 : DesubTree := (DG 0 0)
private theorem d868_ok : checkDesubTree certSigmaS10Tbl h863_st ((A0.setP 0 1).setS 1 6) d868 = true := rfl
private def d865_l6 : List DesubTree := d868 :: d865_l7
private theorem d865_l6_ok : checkDesubChildren certSigmaS10Tbl h863_st (A0.setP 0 1) 1 T 6 d865_l6 = true := checkDesubChildren_cons_of d868_ok d865_l7_ok
private def d869 : DesubTree := (DG 0 0)
private theorem d869_ok : checkDesubTree certSigmaS10Tbl h863_st ((A0.setP 0 1).setS 1 5) d869 = true := rfl
private def d865_l5 : List DesubTree := d869 :: d865_l6
private theorem d865_l5_ok : checkDesubChildren certSigmaS10Tbl h863_st (A0.setP 0 1) 1 T 5 d865_l5 = true := checkDesubChildren_cons_of d869_ok d865_l6_ok
private def d870 : DesubTree := (DG 0 0)
private theorem d870_ok : checkDesubTree certSigmaS10Tbl h863_st ((A0.setP 0 1).setS 1 4) d870 = true := rfl
private def d865_l4 : List DesubTree := d870 :: d865_l5
private theorem d865_l4_ok : checkDesubChildren certSigmaS10Tbl h863_st (A0.setP 0 1) 1 T 4 d865_l4 = true := checkDesubChildren_cons_of d870_ok d865_l5_ok
private def d871 : DesubTree := (DG 0 0)
private theorem d871_ok : checkDesubTree certSigmaS10Tbl h863_st ((A0.setP 0 1).setS 1 3) d871 = true := rfl
private def d865_l3 : List DesubTree := d871 :: d865_l4
private theorem d865_l3_ok : checkDesubChildren certSigmaS10Tbl h863_st (A0.setP 0 1) 1 T 3 d865_l3 = true := checkDesubChildren_cons_of d871_ok d865_l4_ok
private def d872 : DesubTree := (DG 0 0)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl h863_st ((A0.setP 0 1).setS 1 2) d872 = true := rfl
private def d865_l2 : List DesubTree := d872 :: d865_l3
private theorem d865_l2_ok : checkDesubChildren certSigmaS10Tbl h863_st (A0.setP 0 1) 1 T 2 d865_l2 = true := checkDesubChildren_cons_of d872_ok d865_l3_ok
private def d873 : DesubTree := (DG 0 0)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl h863_st ((A0.setP 0 1).setS 1 1) d873 = true := rfl
private def d865_l1 : List DesubTree := d873 :: d865_l2
private theorem d865_l1_ok : checkDesubChildren certSigmaS10Tbl h863_st (A0.setP 0 1) 1 T 1 d865_l1 = true := checkDesubChildren_cons_of d873_ok d865_l2_ok
private def d874 : DesubTree := (DG 0 0)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl h863_st ((A0.setP 0 1).setS 1 0) d874 = true := rfl
private def d865_l0 : List DesubTree := d874 :: d865_l1
private theorem d865_l0_ok : checkDesubChildren certSigmaS10Tbl h863_st (A0.setP 0 1) 1 T 0 d865_l0 = true := checkDesubChildren_cons_of d874_ok d865_l1_ok
private def d865 : DesubTree := BS 1 d865_l0
private theorem d865_ok : checkDesubTree certSigmaS10Tbl h863_st (A0.setP 0 1) d865 = true := checkDesubTree_branchS_of rfl d865_l0_ok
private def d864_l1 : List DesubTree := d865 :: d864_tl
private theorem d864_l1_ok : checkDesubChildren certSigmaS10Tbl h863_st A0 0 F 1 d864_l1 = true := checkDesubChildren_cons_of d865_ok d864_tl_ok
private def d875 : DesubTree := (DR 6)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl h863_st (A0.setP 0 0) d875 = true := rfl
private def d864_l0 : List DesubTree := d875 :: d864_l1
private theorem d864_l0_ok : checkDesubChildren certSigmaS10Tbl h863_st A0 0 F 0 d864_l0 = true := checkDesubChildren_cons_of d875_ok d864_l1_ok
private def d864 : DesubTree := BP 0 d864_l0
private theorem d864_ok : checkDesubTree certSigmaS10Tbl h863_st A0 d864 = true := checkDesubTree_branchP_of rfl d864_l0_ok
private def h863 : HereWit := HD d864
private theorem h863_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,T,T,F,F,T,T,F,F,T] h863 = true := checkHereWit_deadDesub_of (st' := h863_st) rfl d864_ok
private def t876 : ShortTree := (SL (HS (SW 2604 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t876_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,T,T,F,F,T,T,F,F,T] t876 = true := rfl
private def t877 : ShortTree := PF
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,T,T,F,F,T,T,F,F,T] t877 = true := rfl
private def t862 : ShortTree := SN (some h863) t876 t877
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F,F,T,T,F,F,T] t862 = true := checkShortTree_node_of h863_ok t876_ok t877_ok
private def t859 : ShortTree := SN (some h860) t861 t862
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,T,F,F,T] t859 = true := checkShortTree_node_of h860_ok t861_ok t862_ok
private def t878 : ShortTree := PF
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,T,F,F,T] t878 = true := rfl
private def t852 : ShortTree := SN (some h853) t859 t878
private theorem t852_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,T,F,F,T] t852 = true := checkShortTree_node_of h853_ok t859_ok t878_ok
private def t840 : ShortTree := SN (some h841) t842 t852
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,T,F,F,T] t840 = true := checkShortTree_node_of h841_ok t842_ok t852_ok
private def t837 : ShortTree := SN (some h838) t839 t840
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F,F,T] t837 = true := checkShortTree_node_of h838_ok t839_ok t840_ok
private def h880 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h880_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,T,T,F,F,T] h880 = true := rfl
private def h882 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h882_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,T,T,F,F,T] h882 = true := rfl
private def h884 : HereWit := (DF 1)
private theorem h884_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,F,T,T,F,F,T] h884 = true := rfl
private def t885 : ShortTree := PF
private theorem t885_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,F,T,T,F,F,T] t885 = true := rfl
private def h887 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h887_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,F,T,T,F,F,T] h887 = true := rfl
private def h889 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h889_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,F,T,F,T,T,F,F,T] h889 = true := rfl
private def t890 : ShortTree := (SL (DF 1))
private theorem t890_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,F,T,F,T,T,F,F,T] t890 = true := rfl
private def t891 : ShortTree := PF
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,F,T,F,T,T,F,F,T] t891 = true := rfl
private def t888 : ShortTree := SN (some h889) t890 t891
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,F,T,T,F,F,T] t888 = true := checkShortTree_node_of h889_ok t890_ok t891_ok
private def t892 : ShortTree := (PR 1 2)
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,F,T,T,F,F,T] t892 = true := rfl
private def t886 : ShortTree := SN (some h887) t888 t892
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,F,T,T,F,F,T] t886 = true := checkShortTree_node_of h887_ok t888_ok t892_ok
private def t883 : ShortTree := SN (some h884) t885 t886
private theorem t883_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,T,T,F,F,T] t883 = true := checkShortTree_node_of h884_ok t885_ok t886_ok
private def t893 : ShortTree := PF
private theorem t893_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,T,T,F,F,T] t893 = true := rfl
private def t881 : ShortTree := SN (some h882) t883 t893
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,T,T,F,F,T] t881 = true := checkShortTree_node_of h882_ok t883_ok t893_ok
private def t894 : ShortTree := PF
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,T,T,F,F,T] t894 = true := rfl
private def t879 : ShortTree := SN (some h880) t881 t894
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F,F,T] t879 = true := checkShortTree_node_of h880_ok t881_ok t894_ok
private def t835 : ShortTree := SN (some h836) t837 t879
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T] t835 = true := checkShortTree_node_of h836_ok t837_ok t879_ok
private def t895 : ShortTree := PF
private theorem t895_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T] t895 = true := rfl
private def t833 : ShortTree := SN (some h834) t835 t895
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T] t833 = true := checkShortTree_node_of h834_ok t835_ok t895_ok
private def t809 : ShortTree := SN (some h810) t811 t833
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T] t809 = true := checkShortTree_node_of h810_ok t811_ok t833_ok
private def t806 : ShortTree := SN (some h807) t808 t809
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T] t806 = true := checkShortTree_node_of h807_ok t808_ok t809_ok
private def t896 : ShortTree := (PR 1 2)
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T] t896 = true := rfl
private def t795 : ShortTree := SN (some h796) t806 t896
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T] t795 = true := checkShortTree_node_of h796_ok t806_ok t896_ok
private def h898_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [T,T,F] [F,T,T,F]),(SF [3] [] [T,T,F] [F,T,T,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,T,T,F]] [] [F])] 3)
private def d899_tl : List DesubTree := [(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d899_tl_ok : checkDesubChildren certSigmaS10Tbl h898_st A0 0 F 4 d899_tl = true := rfl
private def d900 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)])
private theorem d900_ok : checkDesubTree certSigmaS10Tbl h898_st (A0.setP 0 3) d900 = true := rfl
private def d899_l3 : List DesubTree := d900 :: d899_tl
private theorem d899_l3_ok : checkDesubChildren certSigmaS10Tbl h898_st A0 0 F 3 d899_l3 = true := checkDesubChildren_cons_of d900_ok d899_tl_ok
private def d901 : DesubTree := (DR 0)
private theorem d901_ok : checkDesubTree certSigmaS10Tbl h898_st (A0.setP 0 2) d901 = true := rfl
private def d899_l2 : List DesubTree := d901 :: d899_l3
private theorem d899_l2_ok : checkDesubChildren certSigmaS10Tbl h898_st A0 0 F 2 d899_l2 = true := checkDesubChildren_cons_of d901_ok d899_l3_ok
private def d902_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d902_tl_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 0 1) 1 T 6 d902_tl = true := rfl
private def d903 : DesubTree := (DG 0 0)
private theorem d903_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 0 1).setS 1 5) d903 = true := rfl
private def d902_l5 : List DesubTree := d903 :: d902_tl
private theorem d902_l5_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 0 1) 1 T 5 d902_l5 = true := checkDesubChildren_cons_of d903_ok d902_tl_ok
private def d904 : DesubTree := (DG 0 0)
private theorem d904_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 0 1).setS 1 4) d904 = true := rfl
private def d902_l4 : List DesubTree := d904 :: d902_l5
private theorem d902_l4_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 0 1) 1 T 4 d902_l4 = true := checkDesubChildren_cons_of d904_ok d902_l5_ok
private def d905 : DesubTree := (DG 0 0)
private theorem d905_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 0 1).setS 1 3) d905 = true := rfl
private def d902_l3 : List DesubTree := d905 :: d902_l4
private theorem d902_l3_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 0 1) 1 T 3 d902_l3 = true := checkDesubChildren_cons_of d905_ok d902_l4_ok
private def d906 : DesubTree := (DG 0 0)
private theorem d906_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 0 1).setS 1 2) d906 = true := rfl
private def d902_l2 : List DesubTree := d906 :: d902_l3
private theorem d902_l2_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 0 1) 1 T 2 d902_l2 = true := checkDesubChildren_cons_of d906_ok d902_l3_ok
private def d907 : DesubTree := (DG 0 0)
private theorem d907_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 0 1).setS 1 1) d907 = true := rfl
private def d902_l1 : List DesubTree := d907 :: d902_l2
private theorem d902_l1_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 0 1) 1 T 1 d902_l1 = true := checkDesubChildren_cons_of d907_ok d902_l2_ok
private def d908 : DesubTree := (DG 0 0)
private theorem d908_ok : checkDesubTree certSigmaS10Tbl h898_st ((A0.setP 0 1).setS 1 0) d908 = true := rfl
private def d902_l0 : List DesubTree := d908 :: d902_l1
private theorem d902_l0_ok : checkDesubChildren certSigmaS10Tbl h898_st (A0.setP 0 1) 1 T 0 d902_l0 = true := checkDesubChildren_cons_of d908_ok d902_l1_ok
private def d902 : DesubTree := BS 1 d902_l0
private theorem d902_ok : checkDesubTree certSigmaS10Tbl h898_st (A0.setP 0 1) d902 = true := checkDesubTree_branchS_of rfl d902_l0_ok
private def d899_l1 : List DesubTree := d902 :: d899_l2
private theorem d899_l1_ok : checkDesubChildren certSigmaS10Tbl h898_st A0 0 F 1 d899_l1 = true := checkDesubChildren_cons_of d902_ok d899_l2_ok
private def d909 : DesubTree := (DR 6)
private theorem d909_ok : checkDesubTree certSigmaS10Tbl h898_st (A0.setP 0 0) d909 = true := rfl
private def d899_l0 : List DesubTree := d909 :: d899_l1
private theorem d899_l0_ok : checkDesubChildren certSigmaS10Tbl h898_st A0 0 F 0 d899_l0 = true := checkDesubChildren_cons_of d909_ok d899_l1_ok
private def d899 : DesubTree := BP 0 d899_l0
private theorem d899_ok : checkDesubTree certSigmaS10Tbl h898_st A0 d899 = true := checkDesubTree_branchP_of rfl d899_l0_ok
private def h898 : HereWit := HD d899
private theorem h898_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T] h898 = true := checkHereWit_deadDesub_of (st' := h898_st) rfl d899_ok
private def h911_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [3] [] [F,T,T,F] [F,F,T,T,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,F,T,T,F]] [] [F])] 3)
private def d912_tl : List DesubTree := [(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d912_tl_ok : checkDesubChildren certSigmaS10Tbl h911_st A0 0 F 1 d912_tl = true := rfl
private def d913_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d913_tl_ok : checkDesubChildren certSigmaS10Tbl h911_st (A0.setP 0 0) 1 T 4 d913_tl = true := rfl
private def d914 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d914_ok : checkDesubTree certSigmaS10Tbl h911_st ((A0.setP 0 0).setS 1 3) d914 = true := rfl
private def d913_l3 : List DesubTree := d914 :: d913_tl
private theorem d913_l3_ok : checkDesubChildren certSigmaS10Tbl h911_st (A0.setP 0 0) 1 T 3 d913_l3 = true := checkDesubChildren_cons_of d914_ok d913_tl_ok
private def d915 : DesubTree := (DG 0 0)
private theorem d915_ok : checkDesubTree certSigmaS10Tbl h911_st ((A0.setP 0 0).setS 1 2) d915 = true := rfl
private def d913_l2 : List DesubTree := d915 :: d913_l3
private theorem d913_l2_ok : checkDesubChildren certSigmaS10Tbl h911_st (A0.setP 0 0) 1 T 2 d913_l2 = true := checkDesubChildren_cons_of d915_ok d913_l3_ok
private def d916 : DesubTree := (DG 0 0)
private theorem d916_ok : checkDesubTree certSigmaS10Tbl h911_st ((A0.setP 0 0).setS 1 1) d916 = true := rfl
private def d913_l1 : List DesubTree := d916 :: d913_l2
private theorem d913_l1_ok : checkDesubChildren certSigmaS10Tbl h911_st (A0.setP 0 0) 1 T 1 d913_l1 = true := checkDesubChildren_cons_of d916_ok d913_l2_ok
private def d917 : DesubTree := (DG 0 0)
private theorem d917_ok : checkDesubTree certSigmaS10Tbl h911_st ((A0.setP 0 0).setS 1 0) d917 = true := rfl
private def d913_l0 : List DesubTree := d917 :: d913_l1
private theorem d913_l0_ok : checkDesubChildren certSigmaS10Tbl h911_st (A0.setP 0 0) 1 T 0 d913_l0 = true := checkDesubChildren_cons_of d917_ok d913_l1_ok
private def d913 : DesubTree := BS 1 d913_l0
private theorem d913_ok : checkDesubTree certSigmaS10Tbl h911_st (A0.setP 0 0) d913 = true := checkDesubTree_branchS_of rfl d913_l0_ok
private def d912_l0 : List DesubTree := d913 :: d912_tl
private theorem d912_l0_ok : checkDesubChildren certSigmaS10Tbl h911_st A0 0 F 0 d912_l0 = true := checkDesubChildren_cons_of d913_ok d912_tl_ok
private def d912 : DesubTree := BP 0 d912_l0
private theorem d912_ok : checkDesubTree certSigmaS10Tbl h911_st A0 d912 = true := checkDesubTree_branchP_of rfl d912_l0_ok
private def h911 : HereWit := HD d912
private theorem h911_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T] h911 = true := checkHereWit_deadDesub_of (st' := h911_st) rfl d912_ok
private def h919 : HereWit := (DF 1)
private theorem h919_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,T] h919 = true := rfl
private def t920 : ShortTree := PF
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,T] t920 = true := rfl
private def h922 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h922_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,T] h922 = true := rfl
private def h924 : HereWit := (HS (SW 2605 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h924_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,F,T,T] h924 = true := rfl
private def h926 : HereWit := (DF 1)
private theorem h926_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,F,F,T,T] h926 = true := rfl
private def t927 : ShortTree := PF
private theorem t927_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,F,F,T,T] t927 = true := rfl
private def h929 : HereWit := (DF 1)
private theorem h929_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,F,F,T,T] h929 = true := rfl
private def t930 : ShortTree := PF
private theorem t930_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,F,F,T,T] t930 = true := rfl
private def h932 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h932_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,F,F,T,T] h932 = true := rfl
private def h934 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h934_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F,F,T,F,F,T,T] h934 = true := rfl
private def t935 : ShortTree := (SN (some (DF 1)) PF (SL (DF 1)))
private theorem t935_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F,F,T,F,F,T,T] t935 = true := rfl
private def t936 : ShortTree := PF
private theorem t936_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F,F,T,F,F,T,T] t936 = true := rfl
private def t933 : ShortTree := SN (some h934) t935 t936
private theorem t933_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,F,F,T,T] t933 = true := checkShortTree_node_of h934_ok t935_ok t936_ok
private def t937 : ShortTree := PF
private theorem t937_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,F,F,T,T] t937 = true := rfl
private def t931 : ShortTree := SN (some h932) t933 t937
private theorem t931_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,F,F,T,T] t931 = true := checkShortTree_node_of h932_ok t933_ok t937_ok
private def t928 : ShortTree := SN (some h929) t930 t931
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,F,F,T,T] t928 = true := checkShortTree_node_of h929_ok t930_ok t931_ok
private def t925 : ShortTree := SN (some h926) t927 t928
private theorem t925_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,F,T,T] t925 = true := checkShortTree_node_of h926_ok t927_ok t928_ok
private def t938 : ShortTree := PF
private theorem t938_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,F,T,T] t938 = true := rfl
private def t923 : ShortTree := SN (some h924) t925 t938
private theorem t923_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,T] t923 = true := checkShortTree_node_of h924_ok t925_ok t938_ok
private def h940 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h940_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,T] h940 = true := rfl
private def h942 : HereWit := (DF 1)
private theorem h942_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F,F,T,T] h942 = true := rfl
private def t943 : ShortTree := PF
private theorem t943_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F,F,T,T] t943 = true := rfl
private def h945 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h945_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,T,T,F,F,T,T] h945 = true := rfl
private def h947 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h947_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,T,T,F,F,T,T] h947 = true := rfl
private def h949 : HereWit := (DF 1)
private theorem h949_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,F,T,T,F,F,T,T] h949 = true := rfl
private def t950 : ShortTree := PF
private theorem t950_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,F,T,T,F,F,T,T] t950 = true := rfl
private def h952 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h952_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,F,T,T,F,F,T,T] h952 = true := rfl
private def t953 : ShortTree := (SL (HS (SW 2606 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,F,T,T,F,F,T,T] t953 = true := rfl
private def t954 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t954_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,F,T,T,F,F,T,T] t954 = true := rfl
private def t951 : ShortTree := SN (some h952) t953 t954
private theorem t951_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,F,T,T,F,F,T,T] t951 = true := checkShortTree_node_of h952_ok t953_ok t954_ok
private def t948 : ShortTree := SN (some h949) t950 t951
private theorem t948_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,T,T,F,F,T,T] t948 = true := checkShortTree_node_of h949_ok t950_ok t951_ok
private def t955 : ShortTree := PF
private theorem t955_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,T,T,F,F,T,T] t955 = true := rfl
private def t946 : ShortTree := SN (some h947) t948 t955
private theorem t946_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,T,T,F,F,T,T] t946 = true := checkShortTree_node_of h947_ok t948_ok t955_ok
private def t956 : ShortTree := PF
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,T,T,F,F,T,T] t956 = true := rfl
private def t944 : ShortTree := SN (some h945) t946 t956
private theorem t944_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F,F,T,T] t944 = true := checkShortTree_node_of h945_ok t946_ok t956_ok
private def t941 : ShortTree := SN (some h942) t943 t944
private theorem t941_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,T] t941 = true := checkShortTree_node_of h942_ok t943_ok t944_ok
private def t957 : ShortTree := PF
private theorem t957_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,T] t957 = true := rfl
private def t939 : ShortTree := SN (some h940) t941 t957
private theorem t939_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,T] t939 = true := checkShortTree_node_of h940_ok t941_ok t957_ok
private def t921 : ShortTree := SN (some h922) t923 t939
private theorem t921_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,T] t921 = true := checkShortTree_node_of h922_ok t923_ok t939_ok
private def t918 : ShortTree := SN (some h919) t920 t921
private theorem t918_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T] t918 = true := checkShortTree_node_of h919_ok t920_ok t921_ok
private def h959_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [3] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,T,F,T,T,F]] [] [F])] 3)
private def d960_tl : List DesubTree := [(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d960_tl_ok : checkDesubChildren certSigmaS10Tbl h959_st A0 0 F 2 d960_tl = true := rfl
private def d961_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d961_tl_ok : checkDesubChildren certSigmaS10Tbl h959_st (A0.setP 0 1) 1 T 9 d961_tl = true := rfl
private def d962 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d962_ok : checkDesubTree certSigmaS10Tbl h959_st ((A0.setP 0 1).setS 1 8) d962 = true := rfl
private def d961_l8 : List DesubTree := d962 :: d961_tl
private theorem d961_l8_ok : checkDesubChildren certSigmaS10Tbl h959_st (A0.setP 0 1) 1 T 8 d961_l8 = true := checkDesubChildren_cons_of d962_ok d961_tl_ok
private def d963 : DesubTree := (DG 0 0)
private theorem d963_ok : checkDesubTree certSigmaS10Tbl h959_st ((A0.setP 0 1).setS 1 7) d963 = true := rfl
private def d961_l7 : List DesubTree := d963 :: d961_l8
private theorem d961_l7_ok : checkDesubChildren certSigmaS10Tbl h959_st (A0.setP 0 1) 1 T 7 d961_l7 = true := checkDesubChildren_cons_of d963_ok d961_l8_ok
private def d964 : DesubTree := (DG 0 0)
private theorem d964_ok : checkDesubTree certSigmaS10Tbl h959_st ((A0.setP 0 1).setS 1 6) d964 = true := rfl
private def d961_l6 : List DesubTree := d964 :: d961_l7
private theorem d961_l6_ok : checkDesubChildren certSigmaS10Tbl h959_st (A0.setP 0 1) 1 T 6 d961_l6 = true := checkDesubChildren_cons_of d964_ok d961_l7_ok
private def d965 : DesubTree := (DG 0 0)
private theorem d965_ok : checkDesubTree certSigmaS10Tbl h959_st ((A0.setP 0 1).setS 1 5) d965 = true := rfl
private def d961_l5 : List DesubTree := d965 :: d961_l6
private theorem d961_l5_ok : checkDesubChildren certSigmaS10Tbl h959_st (A0.setP 0 1) 1 T 5 d961_l5 = true := checkDesubChildren_cons_of d965_ok d961_l6_ok
private def d966 : DesubTree := (DG 0 0)
private theorem d966_ok : checkDesubTree certSigmaS10Tbl h959_st ((A0.setP 0 1).setS 1 4) d966 = true := rfl
private def d961_l4 : List DesubTree := d966 :: d961_l5
private theorem d961_l4_ok : checkDesubChildren certSigmaS10Tbl h959_st (A0.setP 0 1) 1 T 4 d961_l4 = true := checkDesubChildren_cons_of d966_ok d961_l5_ok
private def d967 : DesubTree := (DG 0 0)
private theorem d967_ok : checkDesubTree certSigmaS10Tbl h959_st ((A0.setP 0 1).setS 1 3) d967 = true := rfl
private def d961_l3 : List DesubTree := d967 :: d961_l4
private theorem d961_l3_ok : checkDesubChildren certSigmaS10Tbl h959_st (A0.setP 0 1) 1 T 3 d961_l3 = true := checkDesubChildren_cons_of d967_ok d961_l4_ok
private def d968 : DesubTree := (DG 0 0)
private theorem d968_ok : checkDesubTree certSigmaS10Tbl h959_st ((A0.setP 0 1).setS 1 2) d968 = true := rfl
private def d961_l2 : List DesubTree := d968 :: d961_l3
private theorem d961_l2_ok : checkDesubChildren certSigmaS10Tbl h959_st (A0.setP 0 1) 1 T 2 d961_l2 = true := checkDesubChildren_cons_of d968_ok d961_l3_ok
private def d969 : DesubTree := (DG 0 0)
private theorem d969_ok : checkDesubTree certSigmaS10Tbl h959_st ((A0.setP 0 1).setS 1 1) d969 = true := rfl
private def d961_l1 : List DesubTree := d969 :: d961_l2
private theorem d961_l1_ok : checkDesubChildren certSigmaS10Tbl h959_st (A0.setP 0 1) 1 T 1 d961_l1 = true := checkDesubChildren_cons_of d969_ok d961_l2_ok
private def d970 : DesubTree := (DG 0 0)
private theorem d970_ok : checkDesubTree certSigmaS10Tbl h959_st ((A0.setP 0 1).setS 1 0) d970 = true := rfl
private def d961_l0 : List DesubTree := d970 :: d961_l1
private theorem d961_l0_ok : checkDesubChildren certSigmaS10Tbl h959_st (A0.setP 0 1) 1 T 0 d961_l0 = true := checkDesubChildren_cons_of d970_ok d961_l1_ok
private def d961 : DesubTree := BS 1 d961_l0
private theorem d961_ok : checkDesubTree certSigmaS10Tbl h959_st (A0.setP 0 1) d961 = true := checkDesubTree_branchS_of rfl d961_l0_ok
private def d960_l1 : List DesubTree := d961 :: d960_tl
private theorem d960_l1_ok : checkDesubChildren certSigmaS10Tbl h959_st A0 0 F 1 d960_l1 = true := checkDesubChildren_cons_of d961_ok d960_tl_ok
private def d971 : DesubTree := (DR 6)
private theorem d971_ok : checkDesubTree certSigmaS10Tbl h959_st (A0.setP 0 0) d971 = true := rfl
private def d960_l0 : List DesubTree := d971 :: d960_l1
private theorem d960_l0_ok : checkDesubChildren certSigmaS10Tbl h959_st A0 0 F 0 d960_l0 = true := checkDesubChildren_cons_of d971_ok d960_l1_ok
private def d960 : DesubTree := BP 0 d960_l0
private theorem d960_ok : checkDesubTree certSigmaS10Tbl h959_st A0 d960 = true := checkDesubTree_branchP_of rfl d960_l0_ok
private def h959 : HereWit := HD d960
private theorem h959_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,T,T] h959 = true := checkHereWit_deadDesub_of (st' := h959_st) rfl d960_ok
private def h973 : HereWit := (HS (SW 2607 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h973_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,T,T] h973 = true := rfl
private def h975 : HereWit := (DF 1)
private theorem h975_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,F,T,T] h975 = true := rfl
private def t976 : ShortTree := PF
private theorem t976_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,F,T,T] t976 = true := rfl
private def h978_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [3] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d979_tl : List DesubTree := [(DR 0),(DR 0),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d979_tl_ok : checkDesubChildren certSigmaS10Tbl h978_st A0 0 F 4 d979_tl = true := rfl
private def d980 : DesubTree := (DR 6)
private theorem d980_ok : checkDesubTree certSigmaS10Tbl h978_st (A0.setP 0 3) d980 = true := rfl
private def d979_l3 : List DesubTree := d980 :: d979_tl
private theorem d979_l3_ok : checkDesubChildren certSigmaS10Tbl h978_st A0 0 F 3 d979_l3 = true := checkDesubChildren_cons_of d980_ok d979_tl_ok
private def d981 : DesubTree := (DR 0)
private theorem d981_ok : checkDesubTree certSigmaS10Tbl h978_st (A0.setP 0 2) d981 = true := rfl
private def d979_l2 : List DesubTree := d981 :: d979_l3
private theorem d979_l2_ok : checkDesubChildren certSigmaS10Tbl h978_st A0 0 F 2 d979_l2 = true := checkDesubChildren_cons_of d981_ok d979_l3_ok
private def d982 : DesubTree := (DR 6)
private theorem d982_ok : checkDesubTree certSigmaS10Tbl h978_st (A0.setP 0 1) d982 = true := rfl
private def d979_l1 : List DesubTree := d982 :: d979_l2
private theorem d979_l1_ok : checkDesubChildren certSigmaS10Tbl h978_st A0 0 F 1 d979_l1 = true := checkDesubChildren_cons_of d982_ok d979_l2_ok
private def d983 : DesubTree := (DR 6)
private theorem d983_ok : checkDesubTree certSigmaS10Tbl h978_st (A0.setP 0 0) d983 = true := rfl
private def d979_l0 : List DesubTree := d983 :: d979_l1
private theorem d979_l0_ok : checkDesubChildren certSigmaS10Tbl h978_st A0 0 F 0 d979_l0 = true := checkDesubChildren_cons_of d983_ok d979_l1_ok
private def d979 : DesubTree := BP 0 d979_l0
private theorem d979_ok : checkDesubTree certSigmaS10Tbl h978_st A0 d979 = true := checkDesubTree_branchP_of rfl d979_l0_ok
private def h978 : HereWit := HD d979
private theorem h978_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,F,T,T] h978 = true := checkHereWit_deadDesub_of (st' := h978_st) rfl d979_ok
private def h985_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [3] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d986_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0)]
private theorem d986_tl_ok : checkDesubChildren certSigmaS10Tbl h985_st A0 0 F 4 d986_tl = true := rfl
private def d987 : DesubTree := (DR 6)
private theorem d987_ok : checkDesubTree certSigmaS10Tbl h985_st (A0.setP 0 3) d987 = true := rfl
private def d986_l3 : List DesubTree := d987 :: d986_tl
private theorem d986_l3_ok : checkDesubChildren certSigmaS10Tbl h985_st A0 0 F 3 d986_l3 = true := checkDesubChildren_cons_of d987_ok d986_tl_ok
private def d988 : DesubTree := (DR 0)
private theorem d988_ok : checkDesubTree certSigmaS10Tbl h985_st (A0.setP 0 2) d988 = true := rfl
private def d986_l2 : List DesubTree := d988 :: d986_l3
private theorem d986_l2_ok : checkDesubChildren certSigmaS10Tbl h985_st A0 0 F 2 d986_l2 = true := checkDesubChildren_cons_of d988_ok d986_l3_ok
private def d989 : DesubTree := (DR 6)
private theorem d989_ok : checkDesubTree certSigmaS10Tbl h985_st (A0.setP 0 1) d989 = true := rfl
private def d986_l1 : List DesubTree := d989 :: d986_l2
private theorem d986_l1_ok : checkDesubChildren certSigmaS10Tbl h985_st A0 0 F 1 d986_l1 = true := checkDesubChildren_cons_of d989_ok d986_l2_ok
private def d990 : DesubTree := (DR 6)
private theorem d990_ok : checkDesubTree certSigmaS10Tbl h985_st (A0.setP 0 0) d990 = true := rfl
private def d986_l0 : List DesubTree := d990 :: d986_l1
private theorem d986_l0_ok : checkDesubChildren certSigmaS10Tbl h985_st A0 0 F 0 d986_l0 = true := checkDesubChildren_cons_of d990_ok d986_l1_ok
private def d986 : DesubTree := BP 0 d986_l0
private theorem d986_ok : checkDesubTree certSigmaS10Tbl h985_st A0 d986 = true := checkDesubTree_branchP_of rfl d986_l0_ok
private def h985 : HereWit := HD d986
private theorem h985_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,F,F,T,F,T,T] h985 = true := checkHereWit_deadDesub_of (st' := h985_st) rfl d986_ok
private def h992 : HereWit := (DF 1)
private theorem h992_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,F,T,F,F,T,F,T,T] h992 = true := rfl
private def t993 : ShortTree := PF
private theorem t993_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,F,T,F,F,T,F,T,T] t993 = true := rfl
private def h995 : HereWit := (DF 1)
private theorem h995_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,F,T,F,F,T,F,T,T] h995 = true := rfl
private def t996 : ShortTree := PF
private theorem t996_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,F,F,T,F,T,T] t996 = true := rfl
private def h998_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [3] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,3] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d999_tl : List DesubTree := [(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]
private theorem d999_tl_ok : checkDesubChildren certSigmaS10Tbl h998_st A0 0 F 2 d999_tl = true := rfl
private def d1000_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1000_tl_ok : checkDesubChildren certSigmaS10Tbl h998_st (A0.setP 0 1) 1 T 9 d1000_tl = true := rfl
private def d1001 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1001_ok : checkDesubTree certSigmaS10Tbl h998_st ((A0.setP 0 1).setS 1 8) d1001 = true := rfl
private def d1000_l8 : List DesubTree := d1001 :: d1000_tl
private theorem d1000_l8_ok : checkDesubChildren certSigmaS10Tbl h998_st (A0.setP 0 1) 1 T 8 d1000_l8 = true := checkDesubChildren_cons_of d1001_ok d1000_tl_ok
private def d1002 : DesubTree := (DG 0 0)
private theorem d1002_ok : checkDesubTree certSigmaS10Tbl h998_st ((A0.setP 0 1).setS 1 7) d1002 = true := rfl
private def d1000_l7 : List DesubTree := d1002 :: d1000_l8
private theorem d1000_l7_ok : checkDesubChildren certSigmaS10Tbl h998_st (A0.setP 0 1) 1 T 7 d1000_l7 = true := checkDesubChildren_cons_of d1002_ok d1000_l8_ok
private def d1003 : DesubTree := (DG 0 0)
private theorem d1003_ok : checkDesubTree certSigmaS10Tbl h998_st ((A0.setP 0 1).setS 1 6) d1003 = true := rfl
private def d1000_l6 : List DesubTree := d1003 :: d1000_l7
private theorem d1000_l6_ok : checkDesubChildren certSigmaS10Tbl h998_st (A0.setP 0 1) 1 T 6 d1000_l6 = true := checkDesubChildren_cons_of d1003_ok d1000_l7_ok
private def d1004 : DesubTree := (DG 0 0)
private theorem d1004_ok : checkDesubTree certSigmaS10Tbl h998_st ((A0.setP 0 1).setS 1 5) d1004 = true := rfl
private def d1000_l5 : List DesubTree := d1004 :: d1000_l6
private theorem d1000_l5_ok : checkDesubChildren certSigmaS10Tbl h998_st (A0.setP 0 1) 1 T 5 d1000_l5 = true := checkDesubChildren_cons_of d1004_ok d1000_l6_ok
private def d1005 : DesubTree := (DG 0 0)
private theorem d1005_ok : checkDesubTree certSigmaS10Tbl h998_st ((A0.setP 0 1).setS 1 4) d1005 = true := rfl
private def d1000_l4 : List DesubTree := d1005 :: d1000_l5
private theorem d1000_l4_ok : checkDesubChildren certSigmaS10Tbl h998_st (A0.setP 0 1) 1 T 4 d1000_l4 = true := checkDesubChildren_cons_of d1005_ok d1000_l5_ok
private def d1006 : DesubTree := (DG 0 0)
private theorem d1006_ok : checkDesubTree certSigmaS10Tbl h998_st ((A0.setP 0 1).setS 1 3) d1006 = true := rfl
private def d1000_l3 : List DesubTree := d1006 :: d1000_l4
private theorem d1000_l3_ok : checkDesubChildren certSigmaS10Tbl h998_st (A0.setP 0 1) 1 T 3 d1000_l3 = true := checkDesubChildren_cons_of d1006_ok d1000_l4_ok
private def d1007 : DesubTree := (DG 0 0)
private theorem d1007_ok : checkDesubTree certSigmaS10Tbl h998_st ((A0.setP 0 1).setS 1 2) d1007 = true := rfl
private def d1000_l2 : List DesubTree := d1007 :: d1000_l3
private theorem d1000_l2_ok : checkDesubChildren certSigmaS10Tbl h998_st (A0.setP 0 1) 1 T 2 d1000_l2 = true := checkDesubChildren_cons_of d1007_ok d1000_l3_ok
private def d1008 : DesubTree := (DG 0 0)
private theorem d1008_ok : checkDesubTree certSigmaS10Tbl h998_st ((A0.setP 0 1).setS 1 1) d1008 = true := rfl
private def d1000_l1 : List DesubTree := d1008 :: d1000_l2
private theorem d1000_l1_ok : checkDesubChildren certSigmaS10Tbl h998_st (A0.setP 0 1) 1 T 1 d1000_l1 = true := checkDesubChildren_cons_of d1008_ok d1000_l2_ok
private def d1009 : DesubTree := (DG 0 0)
private theorem d1009_ok : checkDesubTree certSigmaS10Tbl h998_st ((A0.setP 0 1).setS 1 0) d1009 = true := rfl
private def d1000_l0 : List DesubTree := d1009 :: d1000_l1
private theorem d1000_l0_ok : checkDesubChildren certSigmaS10Tbl h998_st (A0.setP 0 1) 1 T 0 d1000_l0 = true := checkDesubChildren_cons_of d1009_ok d1000_l1_ok
private def d1000 : DesubTree := BS 1 d1000_l0
private theorem d1000_ok : checkDesubTree certSigmaS10Tbl h998_st (A0.setP 0 1) d1000 = true := checkDesubTree_branchS_of rfl d1000_l0_ok
private def d999_l1 : List DesubTree := d1000 :: d999_tl
private theorem d999_l1_ok : checkDesubChildren certSigmaS10Tbl h998_st A0 0 F 1 d999_l1 = true := checkDesubChildren_cons_of d1000_ok d999_tl_ok
private def d1010 : DesubTree := (DR 6)
private theorem d1010_ok : checkDesubTree certSigmaS10Tbl h998_st (A0.setP 0 0) d1010 = true := rfl
private def d999_l0 : List DesubTree := d1010 :: d999_l1
private theorem d999_l0_ok : checkDesubChildren certSigmaS10Tbl h998_st A0 0 F 0 d999_l0 = true := checkDesubChildren_cons_of d1010_ok d999_l1_ok
private def d999 : DesubTree := BP 0 d999_l0
private theorem d999_ok : checkDesubTree certSigmaS10Tbl h998_st A0 d999 = true := checkDesubTree_branchP_of rfl d999_l0_ok
private def h998 : HereWit := HD d999
private theorem h998_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,F,F,T,F,T,T] h998 = true := checkHereWit_deadDesub_of (st' := h998_st) rfl d999_ok
private def t1011 : ShortTree := (SL (HS (SW 2608 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t1011_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,F,F,T,F,T,T] t1011 = true := rfl
private def t1012 : ShortTree := PF
private theorem t1012_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,F,F,T,F,T,T] t1012 = true := rfl
private def t997 : ShortTree := SN (some h998) t1011 t1012
private theorem t997_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,F,F,T,F,T,T] t997 = true := checkShortTree_node_of h998_ok t1011_ok t1012_ok
private def t994 : ShortTree := SN (some h995) t996 t997
private theorem t994_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,F,F,T,F,T,T] t994 = true := checkShortTree_node_of h995_ok t996_ok t997_ok
private def t991 : ShortTree := SN (some h992) t993 t994
private theorem t991_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,F,T,F,T,T] t991 = true := checkShortTree_node_of h992_ok t993_ok t994_ok
private def t1013 : ShortTree := PF
private theorem t1013_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,F,T,F,T,T] t1013 = true := rfl
private def t984 : ShortTree := SN (some h985) t991 t1013
private theorem t984_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,F,T,F,T,T] t984 = true := checkShortTree_node_of h985_ok t991_ok t1013_ok
private def h1015 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h1015_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,T,F,F,T,F,T,T] h1015 = true := rfl
private def h1017 : HereWit := (DF 1)
private theorem h1017_ok : checkHereWit certSigmaS10Tbl st_1918 2 [F,T,T,F,F,T,F,T,T] h1017 = true := rfl
private def t1018 : ShortTree := PF
private theorem t1018_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,T,F,F,T,F,T,T] t1018 = true := rfl
private def h1020 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h1020_ok : checkHereWit certSigmaS10Tbl st_1918 2 [T,F,T,T,F,F,T,F,T,T] h1020 = true := rfl
private def t1021 : ShortTree := (SN (some (HS (SW 2609 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SL (DF 1)) PF)
private theorem t1021_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,T,T,F,F,T,F,T,T] t1021 = true := rfl
private def t1022 : ShortTree := PF
private theorem t1022_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,T,T,F,F,T,F,T,T] t1022 = true := rfl
private def t1019 : ShortTree := SN (some h1020) t1021 t1022
private theorem t1019_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T,F,F,T,F,T,T] t1019 = true := checkShortTree_node_of h1020_ok t1021_ok t1022_ok
private def t1016 : ShortTree := SN (some h1017) t1018 t1019
private theorem t1016_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T,F,F,T,F,T,T] t1016 = true := checkShortTree_node_of h1017_ok t1018_ok t1019_ok
private def t1023 : ShortTree := PF
private theorem t1023_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T,F,F,T,F,T,T] t1023 = true := rfl
private def t1014 : ShortTree := SN (some h1015) t1016 t1023
private theorem t1014_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,F,T,F,T,T] t1014 = true := checkShortTree_node_of h1015_ok t1016_ok t1023_ok
private def t977 : ShortTree := SN (some h978) t984 t1014
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,F,T,F,T,T] t977 = true := checkShortTree_node_of h978_ok t984_ok t1014_ok
private def t974 : ShortTree := SN (some h975) t976 t977
private theorem t974_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,F,T,F,T,T] t974 = true := checkShortTree_node_of h975_ok t976_ok t977_ok
private def t1024 : ShortTree := PF
private theorem t1024_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,F,T,T] t1024 = true := rfl
private def t972 : ShortTree := SN (some h973) t974 t1024
private theorem t972_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,F,T,T] t972 = true := checkShortTree_node_of h973_ok t974_ok t1024_ok
private def t1025 : ShortTree := PF
private theorem t1025_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,F,T,T] t1025 = true := rfl
private def t958 : ShortTree := SN (some h959) t972 t1025
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,F,T,T] t958 = true := checkShortTree_node_of h959_ok t972_ok t1025_ok
private def t910 : ShortTree := SN (some h911) t918 t958
private theorem t910_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [F,T,T] t910 = true := checkShortTree_node_of h911_ok t918_ok t958_ok
private def t1026 : ShortTree := PF
private theorem t1026_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T,T] t1026 = true := rfl
private def t897 : ShortTree := SN (some h898) t910 t1026
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T,T] t897 = true := checkShortTree_node_of h898_ok t910_ok t1026_ok
private def t793 : ShortTree := SN (some h794) t795 t897
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [T] t793 = true := checkShortTree_node_of h794_ok t795_ok t897_ok
private def t641 : ShortTree := SN none t642 t793
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_1918 2 F [] t641 = true := checkShortTree_node_of rfl t642_ok t793_ok
private theorem st_1918_ok : ∃ st mv, certSigmaS10Tbl.get 1918 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1918) (mv := MF 2 F (LS (SW 2593 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t641) rfl (checkSigmaMove_freeze_of rfl rfl t641_ok)

private def st_1919 : SState := (SS [(SF [0] [] [T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F] [F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F]] [] [F])] 1)
private def h1029 : HereWit := (DF 3)
private theorem h1029_ok : checkHereWit certSigmaS10Tbl st_1919 2 [F] h1029 = true := rfl
private def t1030 : ShortTree := (PR 3 2)
private theorem t1030_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [F,F] t1030 = true := rfl
private def h1032 : HereWit := (DF 7)
private theorem h1032_ok : checkHereWit certSigmaS10Tbl st_1919 2 [T,F] h1032 = true := rfl
private def t1033 : ShortTree := (PR 7 0)
private theorem t1033_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [F,T,F] t1033 = true := rfl
private def h1035 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0)]))
private theorem h1035_ok : checkHereWit certSigmaS10Tbl st_1919 2 [T,T,F] h1035 = true := rfl
private def h1037 : HereWit := (DF 7)
private theorem h1037_ok : checkHereWit certSigmaS10Tbl st_1919 2 [F,T,T,F] h1037 = true := rfl
private def h1039 : HereWit := (DF 3)
private theorem h1039_ok : checkHereWit certSigmaS10Tbl st_1919 2 [F,F,T,T,F] h1039 = true := rfl
private def t1040 : ShortTree := PF
private theorem t1040_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [F,F,F,T,T,F] t1040 = true := rfl
private def h1042 : HereWit := (DF 9)
private theorem h1042_ok : checkHereWit certSigmaS10Tbl st_1919 2 [T,F,F,T,T,F] h1042 = true := rfl
private def t1043 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) PF)
private theorem t1043_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [F,T,F,F,T,T,F] t1043 = true := rfl
private def t1044 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF)) PF)
private theorem t1044_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [T,T,F,F,T,T,F] t1044 = true := rfl
private def t1041 : ShortTree := SN (some h1042) t1043 t1044
private theorem t1041_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [T,F,F,T,T,F] t1041 = true := checkShortTree_node_of h1042_ok t1043_ok t1044_ok
private def t1038 : ShortTree := SN (some h1039) t1040 t1041
private theorem t1038_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [F,F,T,T,F] t1038 = true := checkShortTree_node_of h1039_ok t1040_ok t1041_ok
private def t1045 : ShortTree := (PR 7 0)
private theorem t1045_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [T,F,T,T,F] t1045 = true := rfl
private def t1036 : ShortTree := SN (some h1037) t1038 t1045
private theorem t1036_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [F,T,T,F] t1036 = true := checkShortTree_node_of h1037_ok t1038_ok t1045_ok
private def t1046 : ShortTree := PF
private theorem t1046_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [T,T,T,F] t1046 = true := rfl
private def t1034 : ShortTree := SN (some h1035) t1036 t1046
private theorem t1034_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [T,T,F] t1034 = true := checkShortTree_node_of h1035_ok t1036_ok t1046_ok
private def t1031 : ShortTree := SN (some h1032) t1033 t1034
private theorem t1031_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [T,F] t1031 = true := checkShortTree_node_of h1032_ok t1033_ok t1034_ok
private def t1028 : ShortTree := SN (some h1029) t1030 t1031
private theorem t1028_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [F] t1028 = true := checkShortTree_node_of h1029_ok t1030_ok t1031_ok
private def t1047 : ShortTree := (PR 7 0)
private theorem t1047_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [T] t1047 = true := rfl
private def t1027 : ShortTree := SN none t1028 t1047
private theorem t1027_ok : checkShortTree certSigmaS10Tbl st_1919 2 F [] t1027 = true := checkShortTree_node_of rfl t1028_ok t1047_ok
private theorem st_1919_ok : ∃ st mv, certSigmaS10Tbl.get 1919 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1919) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0)])) t1027) rfl (checkSigmaMove_freeze_of rfl rfl t1027_ok)

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 1) (PL 1 0)) (PL 1 0))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 1920 sl17 = true := rfl

private def st_1922 : SState := (SS [(SF [0] [] [F,T,F,F] [F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F] [F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F] [F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F]] [] [F])] 1)
private def t1049 : ShortTree := (PR 4 0)
private theorem t1049_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [F] t1049 = true := rfl
private def h1051 : HereWit := (DF 4)
private theorem h1051_ok : checkHereWit certSigmaS10Tbl st_1922 1 [T] h1051 = true := rfl
private def t1052 : ShortTree := (PR 4 0)
private theorem t1052_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [F,T] t1052 = true := rfl
private def h1054 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h1054_ok : checkHereWit certSigmaS10Tbl st_1922 1 [T,T] h1054 = true := rfl
private def h1056 : HereWit := (DF 4)
private theorem h1056_ok : checkHereWit certSigmaS10Tbl st_1922 1 [F,T,T] h1056 = true := rfl
private def h1058 : HereWit := (DF 2)
private theorem h1058_ok : checkHereWit certSigmaS10Tbl st_1922 1 [F,F,T,T] h1058 = true := rfl
private def t1059 : ShortTree := PF
private theorem t1059_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [F,F,F,T,T] t1059 = true := rfl
private def h1061 : HereWit := (DF 4)
private theorem h1061_ok : checkHereWit certSigmaS10Tbl st_1922 1 [T,F,F,T,T] h1061 = true := rfl
private def t1062 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF)
private theorem t1062_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [F,T,F,F,T,T] t1062 = true := rfl
private def t1063 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t1063_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [T,T,F,F,T,T] t1063 = true := rfl
private def t1060 : ShortTree := SN (some h1061) t1062 t1063
private theorem t1060_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [T,F,F,T,T] t1060 = true := checkShortTree_node_of h1061_ok t1062_ok t1063_ok
private def t1057 : ShortTree := SN (some h1058) t1059 t1060
private theorem t1057_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [F,F,T,T] t1057 = true := checkShortTree_node_of h1058_ok t1059_ok t1060_ok
private def t1064 : ShortTree := (PR 4 0)
private theorem t1064_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [T,F,T,T] t1064 = true := rfl
private def t1055 : ShortTree := SN (some h1056) t1057 t1064
private theorem t1055_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [F,T,T] t1055 = true := checkShortTree_node_of h1056_ok t1057_ok t1064_ok
private def t1065 : ShortTree := PF
private theorem t1065_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [T,T,T] t1065 = true := rfl
private def t1053 : ShortTree := SN (some h1054) t1055 t1065
private theorem t1053_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [T,T] t1053 = true := checkShortTree_node_of h1054_ok t1055_ok t1065_ok
private def t1050 : ShortTree := SN (some h1051) t1052 t1053
private theorem t1050_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [T] t1050 = true := checkShortTree_node_of h1051_ok t1052_ok t1053_ok
private def t1048 : ShortTree := SN none t1049 t1050
private theorem t1048_ok : checkShortTree certSigmaS10Tbl st_1922 1 F [] t1048 = true := checkShortTree_node_of rfl t1049_ok t1050_ok
private theorem st_1922_ok : ∃ st mv, certSigmaS10Tbl.get 1922 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1922) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t1048) rfl (checkSigmaMove_freeze_of rfl rfl t1048_ok)

private def sl18 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 1923 sl18 = true := rfl

private def st_1925 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F]] [] [F])] 1)
private def h1068 : HereWit := (DF 3)
private theorem h1068_ok : checkHereWit certSigmaS10Tbl st_1925 2 [F] h1068 = true := rfl
private def t1069 : ShortTree := (PR 3 2)
private theorem t1069_ok : checkShortTree certSigmaS10Tbl st_1925 2 F [F,F] t1069 = true := rfl
private def h1071 : HereWit := (DF 7)
private theorem h1071_ok : checkHereWit certSigmaS10Tbl st_1925 2 [T,F] h1071 = true := rfl
private def t1072 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF))) (PR 3 2)) PF))) PF)
private theorem t1072_ok : checkShortTree certSigmaS10Tbl st_1925 2 F [F,T,F] t1072 = true := rfl
private def t1073 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2611 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2612 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t1073_ok : checkShortTree certSigmaS10Tbl st_1925 2 F [T,T,F] t1073 = true := rfl
private def t1070 : ShortTree := SN (some h1071) t1072 t1073
private theorem t1070_ok : checkShortTree certSigmaS10Tbl st_1925 2 F [T,F] t1070 = true := checkShortTree_node_of h1071_ok t1072_ok t1073_ok
private def t1067 : ShortTree := SN (some h1068) t1069 t1070
private theorem t1067_ok : checkShortTree certSigmaS10Tbl st_1925 2 F [F] t1067 = true := checkShortTree_node_of h1068_ok t1069_ok t1070_ok
private def t1074 : ShortTree := (PR 7 0)
private theorem t1074_ok : checkShortTree certSigmaS10Tbl st_1925 2 F [T] t1074 = true := rfl
private def t1066 : ShortTree := SN none t1067 t1074
private theorem t1066_ok : checkShortTree certSigmaS10Tbl st_1925 2 F [] t1066 = true := checkShortTree_node_of rfl t1067_ok t1074_ok
private theorem st_1925_ok : ∃ st mv, certSigmaS10Tbl.get 1925 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1925) (mv := MF 2 F (LS (SW 2610 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t1066) rfl (checkSigmaMove_freeze_of rfl rfl t1066_ok)

private def st_1926 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 0)
private def h1077 : HereWit := (DF 3)
private theorem h1077_ok : checkHereWit certSigmaS10Tbl st_1926 1 [F] h1077 = true := rfl
private def t1078 : ShortTree := (PR 3 2)
private theorem t1078_ok : checkShortTree certSigmaS10Tbl st_1926 1 F [F,F] t1078 = true := rfl
private def h1080 : HereWit := (DF 4)
private theorem h1080_ok : checkHereWit certSigmaS10Tbl st_1926 1 [T,F] h1080 = true := rfl
private def t1081 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 7))) PF))) (PR 3 2)) PF))) PF)
private theorem t1081_ok : checkShortTree certSigmaS10Tbl st_1926 1 F [F,T,F] t1081 = true := rfl
private def t1082 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t1082_ok : checkShortTree certSigmaS10Tbl st_1926 1 F [T,T,F] t1082 = true := rfl
private def t1079 : ShortTree := SN (some h1080) t1081 t1082
private theorem t1079_ok : checkShortTree certSigmaS10Tbl st_1926 1 F [T,F] t1079 = true := checkShortTree_node_of h1080_ok t1081_ok t1082_ok
private def t1076 : ShortTree := SN (some h1077) t1078 t1079
private theorem t1076_ok : checkShortTree certSigmaS10Tbl st_1926 1 F [F] t1076 = true := checkShortTree_node_of h1077_ok t1078_ok t1079_ok
private def t1083 : ShortTree := (PR 4 0)
private theorem t1083_ok : checkShortTree certSigmaS10Tbl st_1926 1 F [T] t1083 = true := rfl
private def t1075 : ShortTree := SN none t1076 t1083
private theorem t1075_ok : checkShortTree certSigmaS10Tbl st_1926 1 F [] t1075 = true := checkShortTree_node_of rfl t1076_ok t1083_ok
private theorem st_1926_ok : ∃ st mv, certSigmaS10Tbl.get 1926 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1926) (mv := MF 1 F (LS (SW 2613 1 0 0 0 [4,5,7,6,0,1,3,2])) t1075) rfl (checkSigmaMove_freeze_of rfl rfl t1075_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LS (SW 2614 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 1927 sl19 = true := rfl

private def st_1928 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F]] [] [F])] 1)
private def t1085 : ShortTree := (PL 7 0)
private theorem t1085_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [F] t1085 = true := rfl
private def h1087 : HereWit := (DF 7)
private theorem h1087_ok : checkHereWit certSigmaS10Tbl st_1928 2 [T] h1087 = true := rfl
private def h1089 : HereWit := (DF 7)
private theorem h1089_ok : checkHereWit certSigmaS10Tbl st_1928 2 [T,F] h1089 = true := rfl
private def t1090 : ShortTree := (PL 7 0)
private theorem t1090_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,F] t1090 = true := rfl
private def h1092 : HereWit := (DF 3)
private theorem h1092_ok : checkHereWit certSigmaS10Tbl st_1928 2 [T,F,T] h1092 = true := rfl
private def t1093 : ShortTree := PF
private theorem t1093_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T,F] t1093 = true := rfl
private def h1095 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1095_ok : checkHereWit certSigmaS10Tbl st_1928 2 [T,F,T,T] h1095 = true := rfl
private def h1097 : HereWit := (DF 7)
private theorem h1097_ok : checkHereWit certSigmaS10Tbl st_1928 2 [T,F,T,T,F] h1097 = true := rfl
private def h1099 : HereWit := (DF 3)
private theorem h1099_ok : checkHereWit certSigmaS10Tbl st_1928 2 [T,F,T,T,F,F] h1099 = true := rfl
private def t1100 : ShortTree := PF
private theorem t1100_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T,T,F,F,F] t1100 = true := rfl
private def h1102 : HereWit := (DF 7)
private theorem h1102_ok : checkHereWit certSigmaS10Tbl st_1928 2 [T,F,T,T,F,F,T] h1102 = true := rfl
private def t1103 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) (SL (DF 3)) PF) PF)))
private theorem t1103_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T,T,F,F,T,F] t1103 = true := rfl
private def t1104 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 7)) PF)) PF) PF)
private theorem t1104_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T,T,F,F,T,T] t1104 = true := rfl
private def t1101 : ShortTree := SN (some h1102) t1103 t1104
private theorem t1101_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T,T,F,F,T] t1101 = true := checkShortTree_node_of h1102_ok t1103_ok t1104_ok
private def t1098 : ShortTree := SN (some h1099) t1100 t1101
private theorem t1098_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T,T,F,F] t1098 = true := checkShortTree_node_of h1099_ok t1100_ok t1101_ok
private def t1105 : ShortTree := PF
private theorem t1105_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T,T,F,T] t1105 = true := rfl
private def t1096 : ShortTree := SN (some h1097) t1098 t1105
private theorem t1096_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T,T,F] t1096 = true := checkShortTree_node_of h1097_ok t1098_ok t1105_ok
private def t1106 : ShortTree := PF
private theorem t1106_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T,T,T] t1106 = true := rfl
private def t1094 : ShortTree := SN (some h1095) t1096 t1106
private theorem t1094_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T,T] t1094 = true := checkShortTree_node_of h1095_ok t1096_ok t1106_ok
private def t1091 : ShortTree := SN (some h1092) t1093 t1094
private theorem t1091_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F,T] t1091 = true := checkShortTree_node_of h1092_ok t1093_ok t1094_ok
private def t1088 : ShortTree := SN (some h1089) t1090 t1091
private theorem t1088_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,F] t1088 = true := checkShortTree_node_of h1089_ok t1090_ok t1091_ok
private def t1107 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t1107_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T,T] t1107 = true := rfl
private def t1086 : ShortTree := SN (some h1087) t1088 t1107
private theorem t1086_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [T] t1086 = true := checkShortTree_node_of h1087_ok t1088_ok t1107_ok
private def t1084 : ShortTree := SN none t1085 t1086
private theorem t1084_ok : checkShortTree certSigmaS10Tbl st_1928 2 T [] t1084 = true := checkShortTree_node_of rfl t1085_ok t1086_ok
private theorem st_1928_ok : ∃ st mv, certSigmaS10Tbl.get 1928 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1928) (mv := MF 2 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t1084) rfl (checkSigmaMove_freeze_of rfl rfl t1084_ok)

private def sl20 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 1929 sl20 = true := rfl

private def st_1931 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F])] 1)
private def t1108 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 9 1))) PF) PF))) (PL 9 1)))
private theorem t1108_ok : checkShortTree certSigmaS10Tbl st_1931 2 T [] t1108 = true := rfl
private theorem st_1931_ok : ∃ st mv, certSigmaS10Tbl.get 1931 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1931) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DG 1 0)]),(DR 0)])) t1108) rfl (checkSigmaMove_freeze_of rfl rfl t1108_ok)

theorem sigmaS10P20_ok :
    ∀ i, 1847 ≤ i → i < 1932 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1890
  · 
    by_cases h1 : i < 1869
    · 
      by_cases h2 : i < 1857
      · 
        by_cases h3 : i < 1852
        · 
          by_cases h4 : i < 1849
          · 
            by_cases h5 : i < 1848
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1848; omega)
            · exact (by omega : 1848 = i) ▸ st_1848_ok
          · 
            by_cases h6 : i < 1851
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1851; omega)
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1852; omega)
        · 
          by_cases h7 : i < 1854
          · 
            by_cases h8 : i < 1853
            · exact (by omega : 1852 = i) ▸ st_1852_ok
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1854; omega)
          · 
            by_cases h9 : i < 1855
            · exact (by omega : 1854 = i) ▸ st_1854_ok
            · 
              by_cases h10 : i < 1856
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1856; omega)
              · exact (by omega : 1856 = i) ▸ st_1856_ok
      · 
        by_cases h11 : i < 1863
        · 
          by_cases h12 : i < 1860
          · 
            by_cases h13 : i < 1859
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1859; omega)
            · exact (by omega : 1859 = i) ▸ st_1859_ok
          · 
            by_cases h14 : i < 1861
            · exact (by omega : 1860 = i) ▸ st_1860_ok
            · 
              by_cases h15 : i < 1862
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1862; omega)
              · exact (by omega : 1862 = i) ▸ st_1862_ok
        · 
          by_cases h16 : i < 1865
          · 
            by_cases h17 : i < 1864
            · exact (by omega : 1863 = i) ▸ st_1863_ok
            · exact (by omega : 1864 = i) ▸ st_1864_ok
          · 
            by_cases h18 : i < 1866
            · exact (by omega : 1865 = i) ▸ st_1865_ok
            · 
              by_cases h19 : i < 1867
              · exact (by omega : 1866 = i) ▸ st_1866_ok
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1869; omega)
    · 
      by_cases h20 : i < 1879
      · 
        by_cases h21 : i < 1874
        · 
          by_cases h22 : i < 1871
          · 
            by_cases h23 : i < 1870
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1870; omega)
            · exact (by omega : 1870 = i) ▸ st_1870_ok
          · 
            by_cases h24 : i < 1872
            · exact (by omega : 1871 = i) ▸ st_1871_ok
            · 
              by_cases h25 : i < 1873
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1873; omega)
              · exact (by omega : 1873 = i) ▸ st_1873_ok
        · 
          by_cases h26 : i < 1876
          · 
            by_cases h27 : i < 1875
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1875; omega)
            · exact (by omega : 1875 = i) ▸ st_1875_ok
          · 
            by_cases h28 : i < 1877
            · exact (by omega : 1876 = i) ▸ st_1876_ok
            · 
              by_cases h29 : i < 1878
              · exact (by omega : 1877 = i) ▸ st_1877_ok
              · exact (by omega : 1878 = i) ▸ st_1878_ok
      · 
        by_cases h30 : i < 1885
        · 
          by_cases h31 : i < 1882
          · 
            by_cases h32 : i < 1881
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1881; omega)
            · exact (by omega : 1881 = i) ▸ st_1881_ok
          · 
            by_cases h33 : i < 1883
            · exact (by omega : 1882 = i) ▸ st_1882_ok
            · 
              by_cases h34 : i < 1884
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1884; omega)
              · exact (by omega : 1884 = i) ▸ st_1884_ok
        · 
          by_cases h35 : i < 1887
          · 
            by_cases h36 : i < 1886
            · exact (by omega : 1885 = i) ▸ st_1885_ok
            · exact (by omega : 1886 = i) ▸ st_1886_ok
          · 
            by_cases h37 : i < 1888
            · exact (by omega : 1887 = i) ▸ st_1887_ok
            · 
              by_cases h38 : i < 1889
              · exact (by omega : 1888 = i) ▸ st_1888_ok
              · exact (by omega : 1889 = i) ▸ st_1889_ok
  · 
    by_cases h39 : i < 1909
    · 
      by_cases h40 : i < 1899
      · 
        by_cases h41 : i < 1894
        · 
          by_cases h42 : i < 1892
          · 
            by_cases h43 : i < 1891
            · exact (by omega : 1890 = i) ▸ st_1890_ok
            · exact (by omega : 1891 = i) ▸ st_1891_ok
          · 
            by_cases h44 : i < 1893
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1893; omega)
            · exact (by omega : 1893 = i) ▸ st_1893_ok
        · 
          by_cases h45 : i < 1896
          · 
            by_cases h46 : i < 1895
            · exact (by omega : 1894 = i) ▸ st_1894_ok
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1896; omega)
          · 
            by_cases h47 : i < 1897
            · exact (by omega : 1896 = i) ▸ st_1896_ok
            · 
              by_cases h48 : i < 1898
              · exact (by omega : 1897 = i) ▸ st_1897_ok
              · exact (by omega : 1898 = i) ▸ st_1898_ok
      · 
        by_cases h49 : i < 1904
        · 
          by_cases h50 : i < 1901
          · 
            by_cases h51 : i < 1900
            · exact (by omega : 1899 = i) ▸ st_1899_ok
            · exact (by omega : 1900 = i) ▸ st_1900_ok
          · 
            by_cases h52 : i < 1902
            · exact (by omega : 1901 = i) ▸ st_1901_ok
            · 
              by_cases h53 : i < 1903
              · exact (by omega : 1902 = i) ▸ st_1902_ok
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1904; omega)
        · 
          by_cases h54 : i < 1906
          · 
            by_cases h55 : i < 1905
            · exact (by omega : 1904 = i) ▸ st_1904_ok
            · exact (by omega : 1905 = i) ▸ st_1905_ok
          · 
            by_cases h56 : i < 1907
            · exact (by omega : 1906 = i) ▸ st_1906_ok
            · 
              by_cases h57 : i < 1908
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1908; omega)
              · exact (by omega : 1908 = i) ▸ st_1908_ok
    · 
      by_cases h58 : i < 1919
      · 
        by_cases h59 : i < 1914
        · 
          by_cases h60 : i < 1911
          · 
            by_cases h61 : i < 1910
            · exact (by omega : 1909 = i) ▸ st_1909_ok
            · exact (by omega : 1910 = i) ▸ st_1910_ok
          · 
            by_cases h62 : i < 1912
            · exact (by omega : 1911 = i) ▸ st_1911_ok
            · 
              by_cases h63 : i < 1913
              · exact (by omega : 1912 = i) ▸ st_1912_ok
              · exact (by omega : 1913 = i) ▸ st_1913_ok
        · 
          by_cases h64 : i < 1916
          · 
            by_cases h65 : i < 1915
            · exact (by omega : 1914 = i) ▸ st_1914_ok
            · exact (by omega : 1915 = i) ▸ st_1915_ok
          · 
            by_cases h66 : i < 1917
            · exact (by omega : 1916 = i) ▸ st_1916_ok
            · 
              by_cases h67 : i < 1918
              · exact (by omega : 1917 = i) ▸ st_1917_ok
              · exact (by omega : 1918 = i) ▸ st_1918_ok
      · 
        by_cases h68 : i < 1926
        · 
          by_cases h69 : i < 1922
          · 
            by_cases h70 : i < 1920
            · exact (by omega : 1919 = i) ▸ st_1919_ok
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1922; omega)
          · 
            by_cases h71 : i < 1923
            · exact (by omega : 1922 = i) ▸ st_1922_ok
            · 
              by_cases h72 : i < 1925
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1925; omega)
              · exact (by omega : 1925 = i) ▸ st_1925_ok
        · 
          by_cases h73 : i < 1928
          · 
            by_cases h74 : i < 1927
            · exact (by omega : 1926 = i) ▸ st_1926_ok
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1928; omega)
          · 
            by_cases h75 : i < 1929
            · exact (by omega : 1928 = i) ▸ st_1928_ok
            · 
              by_cases h76 : i < 1931
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1931; omega)
              · exact (by omega : 1931 = i) ▸ st_1931_ok

end SigmaS10P20

end XYXAvoid
