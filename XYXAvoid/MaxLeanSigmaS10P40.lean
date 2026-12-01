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
# Pure-Kernel `W_sigma` Verification Part 40 for `S10` (states 3771..3906)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P40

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

private def st_3771 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t1 : ShortTree := (PL 9 1)
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [F] t1 = true := rfl
private def h3 : HereWit := (DF 7)
private theorem h3_ok : checkHereWit certSigmaS10Tbl st_3771 2 [T] h3 = true := rfl
private def h5 : HereWit := (DF 7)
private theorem h5_ok : checkHereWit certSigmaS10Tbl st_3771 2 [T,F] h5 = true := rfl
private def h7 : HereWit := (HS (SW 2120 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_3771 2 [T,F,F] h7 = true := rfl
private def t8 : ShortTree := PF
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [T,F,F,F] t8 = true := rfl
private def h10 : HereWit := (DF 7)
private theorem h10_ok : checkHereWit certSigmaS10Tbl st_3771 2 [T,F,F,T] h10 = true := rfl
private def t11 : ShortTree := (SN (some (DF 7)) (PL 3 1) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [T,F,F,T,F] t11 = true := rfl
private def t12 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3893 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF (SN (some (DF 3)) (SL (DF 7)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [T,F,F,T,T] t12 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [T,F,F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [T,F,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t13 : ShortTree := (PL 7 0)
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [T,F,T] t13 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t13
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t13_ok
private def t14 : ShortTree := (PL 7 0)
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [T,T] t14 = true := rfl
private def t2 : ShortTree := SN (some h3) t4 t14
private theorem t2_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t14_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_3771 2 T [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_3771_ok : ∃ st mv, certSigmaS10Tbl.get 3771 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3771) (mv := MF 2 T (LS (SW 2102 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_3772 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t16 : ShortTree := (PL 5 1)
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [F] t16 = true := rfl
private def h18 : HereWit := (DF 3)
private theorem h18_ok : checkHereWit certSigmaS10Tbl st_3772 1 [T] h18 = true := rfl
private def h20 : HereWit := (DF 3)
private theorem h20_ok : checkHereWit certSigmaS10Tbl st_3772 1 [T,F] h20 = true := rfl
private def h22 : HereWit := (HS (SW 2245 0 2 0 0 [0,3,1,2,5,4,6,7]))
private theorem h22_ok : checkHereWit certSigmaS10Tbl st_3772 1 [T,F,F] h22 = true := rfl
private def t23 : ShortTree := PF
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [T,F,F,F] t23 = true := rfl
private def h25 : HereWit := (DF 3)
private theorem h25_ok : checkHereWit certSigmaS10Tbl st_3772 1 [T,F,F,T] h25 = true := rfl
private def t26 : ShortTree := (SN (some (DF 3)) (PL 1 1) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 0) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [T,F,F,T,F] t26 = true := rfl
private def t27 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 3895 0 2 0 0 [0,3,1,2,5,4,6,7]))) PF (SN (some (DF 1)) (SL (DF 3)) (PL 1 1))) PF) PF)) PF) PF)
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [T,F,F,T,T] t27 = true := rfl
private def t24 : ShortTree := SN (some h25) t26 t27
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [T,F,F,T] t24 = true := checkShortTree_node_of h25_ok t26_ok t27_ok
private def t21 : ShortTree := SN (some h22) t23 t24
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [T,F,F] t21 = true := checkShortTree_node_of h22_ok t23_ok t24_ok
private def t28 : ShortTree := (PL 3 0)
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [T,F,T] t28 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t28
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [T,F] t19 = true := checkShortTree_node_of h20_ok t21_ok t28_ok
private def t29 : ShortTree := (PL 3 0)
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [T,T] t29 = true := rfl
private def t17 : ShortTree := SN (some h18) t19 t29
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [T] t17 = true := checkShortTree_node_of h18_ok t19_ok t29_ok
private def t15 : ShortTree := SN none t16 t17
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_3772 1 T [] t15 = true := checkShortTree_node_of rfl t16_ok t17_ok
private theorem st_3772_ok : ∃ st mv, certSigmaS10Tbl.get 3772 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3772) (mv := MF 1 T (LS (SW 3894 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) t15) rfl (checkSigmaMove_freeze_of rfl rfl t15_ok)

private def st_3773 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F])] 0)
private def t30 : ShortTree := (SN none (PL 6 1) (SN (some (HS (SW 3788 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 3)) (PL 3 1) (PL 7 1)) (PL 7 1))) (PL 4 0)) (PL 4 0)))
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_3773 1 T [] t30 = true := rfl
private theorem st_3773_ok : ∃ st mv, certSigmaS10Tbl.get 3773 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3773) (mv := MF 1 T (LD (BP 1 [(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4)])) t30) rfl (checkSigmaMove_freeze_of rfl rfl t30_ok)

private def sl0 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 7 1) (SN (some (DF 4)) (PL 6 1) (PL 4 0)))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 3774 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1))),
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 6 1) (PL 7 1)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 3777 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 3779 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 2 1) (PL 3 1))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 3 1) (PL 4 1)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 3782 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 2 1) (SN (some (DF 0)) (PL 1 0) (PL 0 0))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 3785 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PR 0 0) (PR 2 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 3896 1 0 0 0 [1,2,0,3,4]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 3788 sl5 = true := rfl

private def sl6 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 5),(DR 5),(BS 1 [(DG 7 0),(DL 5),(DL 5),(DL 5),(DG 7 0),(DL 5),(DG 8 0),(DG 7 0),(DL 5),(DL 5),(DL 5)]),(DR 5),(DR 5),(DR 5),(DR 5),(DR 5),(DR 5)])) (SN none (PL 7 1) (PL 8 1))),
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 7 0),(DL 4),(DL 4),(DL 4),(DG 7 0),(DL 4),(DG 8 0),(DG 7 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 7 1) (PL 8 1)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 3790 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 3 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 3 1))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 0)) (PL 2 1) (PL 3 1)) (PL 3 1))) (PL 0 0)) (PL 0 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 3792 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 3 1) (PL 4 1))),
  (MF 0 T (LS (SW 2036 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (HS (SW 2050 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 0)) (PL 0 0) (PL 3 2))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 3794 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 2 T (LS (SW 3897 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (HS (SW 3809 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PL 3 1) (SN (some (DF 7)) (PL 6 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 6 1) (PL 3 1)) (PL 3 1))) PF) PF))) (PL 9 1)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 3796 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 2 T (LS (SW 3898 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (SN none (SN (some (HS (SW 3786 0 1 0 0 [6,0,1,2,7,3,4,5]))) (PL 6 0) (SN (some (DF 6)) (PL 5 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 5 1) (PL 6 0)) (PL 6 0))) PF) PF))) (PL 9 1)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 3797 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 1 T (LS (SW 3899 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (SN none (SN (some (HS (SW 2163 0 2 0 0 [3,0,1,2,4,5,6,7]))) (PL 1 1) (SN (some (DF 3)) (PL 6 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 6 2) (PL 1 1)) (PL 1 1))) PF) PF))) (PL 5 1)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 3798 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 T (LS (SW 3900 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (HS (SW 3787 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PL 0 0) (SN (some (DF 0)) (PL 2 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 1 1)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 3799 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 3766 1 0 0 0 [0,1,2,3,4]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (SN (some (DF 0)) (PL 1 0) (PL 0 0)))),
  (MF 1 T (LD (BS 1 [(DL 6),(DL 6),(DL 5),(DL 5),(DL 6),(DL 5),(DL 6),(DL 6),(DL 5),(DL 5),(DL 5)])) (SN none (SN (some (DF 7)) (PL 4 1) (PL 7 1)) (PL 7 1)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 3800 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 7)) (PL 5 0) (PL 7 1)) (PL 7 1))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 1 0) (PL 2 1)) (PL 2 1)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 3802 sl14 = true := rfl

private def st_3804 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [T,T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,T,F]] [] [T])] 0)
private def t31 : ShortTree := (SN none (SN (some (HS (SW 3769 0 0 0 0 [0,4,1,2,3]))) (PL 4 0) (SN (some (DF 4)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 3 1) (PL 4 0)) (PL 4 0))) PF) PF))) (PL 7 1))
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_3804 1 T [] t31 = true := rfl
private theorem st_3804_ok : ∃ st mv, certSigmaS10Tbl.get 3804 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3804) (mv := MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 7 0),(DL 4)]),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4)])) t31) rfl (checkSigmaMove_freeze_of rfl rfl t31_ok)

private def sl15 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 2 1) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 3)) (PL 1 0) (PL 3 1)) (PL 3 1))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 3805 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 1 F (LD (BP 1 [(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4)])) (SN none (PR 6 1) (PR 4 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 3808 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 6 1) (PL 7 1)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 3810 sl17 = true := rfl

private def st_3811 : SState := (SS [(SF [0] [] [F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F] [T,F,F]),(SF [1,1] [[T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F]] [] [T])] 0)
private def t33 : ShortTree := (PL 0 0)
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [F] t33 = true := rfl
private def h35 : HereWit := (DF 2)
private theorem h35_ok : checkHereWit certSigmaS10Tbl st_3811 0 [T] h35 = true := rfl
private def h37 : HereWit := (DF 0)
private theorem h37_ok : checkHereWit certSigmaS10Tbl st_3811 0 [T,F] h37 = true := rfl
private def h39 : HereWit := (DF 0)
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_3811 0 [T,F,F] h39 = true := rfl
private def t40 : ShortTree := PF
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [T,F,F,F] t40 = true := rfl
private def h42 : HereWit := (HS (SW 3902 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h42_ok : checkHereWit certSigmaS10Tbl st_3811 0 [T,F,F,T] h42 = true := rfl
private def t43 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 3903 1 2 0 0 [2,0,3,4,1,6,7,5]))) (PL 2 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [T,F,F,T,F] t43 = true := rfl
private def t44 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [T,F,F,T,T] t44 = true := rfl
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [T,F,F,T] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def t38 : ShortTree := SN (some h39) t40 t41
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [T,F,F] t38 = true := checkShortTree_node_of h39_ok t40_ok t41_ok
private def t45 : ShortTree := (PL 2 2)
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [T,F,T] t45 = true := rfl
private def t36 : ShortTree := SN (some h37) t38 t45
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [T,F] t36 = true := checkShortTree_node_of h37_ok t38_ok t45_ok
private def t46 : ShortTree := (PL 2 2)
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [T,T] t46 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t46
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [T] t34 = true := checkShortTree_node_of h35_ok t36_ok t46_ok
private def t32 : ShortTree := SN none t33 t34
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_3811 0 T [] t32 = true := checkShortTree_node_of rfl t33_ok t34_ok
private theorem st_3811_ok : ∃ st mv, certSigmaS10Tbl.get 3811 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3811) (mv := MF 0 T (LS (SW 3901 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t32) rfl (checkSigmaMove_freeze_of rfl rfl t32_ok)

private def sl18 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])])) (SN none (PL 0 0) (PL 2 1)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 3812 sl18 = true := rfl

private def st_3813 : SState := (SS [(SF [0] [] [F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F] [T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F] [T,F,F]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F]] [] [T])] 0)
private def t48 : ShortTree := (PL 0 0)
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [F] t48 = true := rfl
private def h50 : HereWit := (DF 2)
private theorem h50_ok : checkHereWit certSigmaS10Tbl st_3813 0 [T] h50 = true := rfl
private def h52 : HereWit := (DF 0)
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_3813 0 [T,F] h52 = true := rfl
private def h54 : HereWit := (DF 0)
private theorem h54_ok : checkHereWit certSigmaS10Tbl st_3813 0 [T,F,F] h54 = true := rfl
private def t55 : ShortTree := PF
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [T,F,F,F] t55 = true := rfl
private def h57 : HereWit := (HS (SW 3905 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h57_ok : checkHereWit certSigmaS10Tbl st_3813 0 [T,F,F,T] h57 = true := rfl
private def t58 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 3906 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PL 2 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [T,F,F,T,F] t58 = true := rfl
private def t59 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [T,F,F,T,T] t59 = true := rfl
private def t56 : ShortTree := SN (some h57) t58 t59
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [T,F,F,T] t56 = true := checkShortTree_node_of h57_ok t58_ok t59_ok
private def t53 : ShortTree := SN (some h54) t55 t56
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [T,F,F] t53 = true := checkShortTree_node_of h54_ok t55_ok t56_ok
private def t60 : ShortTree := (PL 2 2)
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [T,F,T] t60 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t60
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [T,F] t51 = true := checkShortTree_node_of h52_ok t53_ok t60_ok
private def t61 : ShortTree := (PL 2 2)
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [T,T] t61 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t61
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [T] t49 = true := checkShortTree_node_of h50_ok t51_ok t61_ok
private def t47 : ShortTree := SN none t48 t49
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_3813 0 T [] t47 = true := checkShortTree_node_of rfl t48_ok t49_ok
private theorem st_3813_ok : ∃ st mv, certSigmaS10Tbl.get 3813 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3813) (mv := MF 0 T (LS (SW 3904 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t47) rfl (checkSigmaMove_freeze_of rfl rfl t47_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (PL 0 0) (PL 2 1))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (PL 0 0) (PL 3 1))),
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(DR 4),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 5)])) (SN none (PL 4 0) (PL 7 1)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 3814 sl19 = true := rfl

private def sl20 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (PL 6 1) (PL 7 1)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 3817 sl20 = true := rfl

private def st_3818 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F]] [F] [])] 1)
private def lst_3818 : SState := ⟨st_3818.frags, setBit4 st_3818.lmask 1⟩
private def d62_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]
private theorem d62_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3818 A0 0 T 6 d62_tl = true := rfl
private def d63 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])
private theorem d63_ok : checkDesubTree certSigmaS10Tbl lst_3818 (A0.setS 0 5) d63 = true := rfl
private def d62_l5 : List DesubTree := d63 :: d62_tl
private theorem d62_l5_ok : checkDesubChildren certSigmaS10Tbl lst_3818 A0 0 T 5 d62_l5 = true := checkDesubChildren_cons_of d63_ok d62_tl_ok
private def d64 : DesubTree := (DL 0)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl lst_3818 (A0.setS 0 4) d64 = true := rfl
private def d62_l4 : List DesubTree := d64 :: d62_l5
private theorem d62_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3818 A0 0 T 4 d62_l4 = true := checkDesubChildren_cons_of d64_ok d62_l5_ok
private def d65 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])
private theorem d65_ok : checkDesubTree certSigmaS10Tbl lst_3818 (A0.setS 0 3) d65 = true := rfl
private def d62_l3 : List DesubTree := d65 :: d62_l4
private theorem d62_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3818 A0 0 T 3 d62_l3 = true := checkDesubChildren_cons_of d65_ok d62_l4_ok
private def d66 : DesubTree := (DL 0)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl lst_3818 (A0.setS 0 2) d66 = true := rfl
private def d62_l2 : List DesubTree := d66 :: d62_l3
private theorem d62_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3818 A0 0 T 2 d62_l2 = true := checkDesubChildren_cons_of d66_ok d62_l3_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl lst_3818 (A0.setS 0 1) d67 = true := rfl
private def d62_l1 : List DesubTree := d67 :: d62_l2
private theorem d62_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3818 A0 0 T 1 d62_l1 = true := checkDesubChildren_cons_of d67_ok d62_l2_ok
private def d68 : DesubTree := (DL 0)
private theorem d68_ok : checkDesubTree certSigmaS10Tbl lst_3818 (A0.setS 0 0) d68 = true := rfl
private def d62_l0 : List DesubTree := d68 :: d62_l1
private theorem d62_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3818 A0 0 T 0 d62_l0 = true := checkDesubChildren_cons_of d68_ok d62_l1_ok
private def d62 : DesubTree := BS 0 d62_l0
private theorem d62_ok : checkDesubTree certSigmaS10Tbl lst_3818 A0 d62 = true := checkDesubTree_branchS_of rfl d62_l0_ok
private def h71 : HereWit := (DF 2)
private theorem h71_ok : checkHereWit certSigmaS10Tbl st_3818 1 [F] h71 = true := rfl
private def t72 : ShortTree := (PR 2 2)
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,F] t72 = true := rfl
private def h74 : HereWit := (DF 4)
private theorem h74_ok : checkHereWit certSigmaS10Tbl st_3818 1 [T,F] h74 = true := rfl
private def h76 : HereWit := (DF 4)
private theorem h76_ok : checkHereWit certSigmaS10Tbl st_3818 1 [F,T,F] h76 = true := rfl
private def h78 : HereWit := (DF 2)
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_3818 1 [F,F,T,F] h78 = true := rfl
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,F,F,T,F] t79 = true := rfl
private def h81 : HereWit := (DF 2)
private theorem h81_ok : checkHereWit certSigmaS10Tbl st_3818 1 [T,F,F,T,F] h81 = true := rfl
private def t82 : ShortTree := (PR 2 2)
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,T,F,F,T,F] t82 = true := rfl
private def h84 : HereWit := (DF 4)
private theorem h84_ok : checkHereWit certSigmaS10Tbl st_3818 1 [T,T,F,F,T,F] h84 = true := rfl
private def h86 : HereWit := (DF 5)
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_3818 1 [F,T,T,F,F,T,F] h86 = true := rfl
private def h88 : HereWit := (DF 2)
private theorem h88_ok : checkHereWit certSigmaS10Tbl st_3818 1 [F,F,T,T,F,F,T,F] h88 = true := rfl
private def t89 : ShortTree := PF
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,F,F,T,T,F,F,T,F] t89 = true := rfl
private def h91 : HereWit := (DF 4)
private theorem h91_ok : checkHereWit certSigmaS10Tbl st_3818 1 [T,F,F,T,T,F,F,T,F] h91 = true := rfl
private def t92 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,T,F,F,T,T,F,F,T,F] t92 = true := rfl
private def h94 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h94_ok : checkHereWit certSigmaS10Tbl st_3818 1 [T,T,F,F,T,T,F,F,T,F] h94 = true := rfl
private def t95 : ShortTree := (SN (some (DF 2)) PF (SL (DF 4)))
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,T,T,F,F,T,T,F,F,T,F] t95 = true := rfl
private def t96 : ShortTree := PF
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,T,T,F,F,T,T,F,F,T,F] t96 = true := rfl
private def t93 : ShortTree := SN (some h94) t95 t96
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,T,F,F,T,T,F,F,T,F] t93 = true := checkShortTree_node_of h94_ok t95_ok t96_ok
private def t90 : ShortTree := SN (some h91) t92 t93
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,F,F,T,T,F,F,T,F] t90 = true := checkShortTree_node_of h91_ok t92_ok t93_ok
private def t87 : ShortTree := SN (some h88) t89 t90
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,F,T,T,F,F,T,F] t87 = true := checkShortTree_node_of h88_ok t89_ok t90_ok
private def t97 : ShortTree := (PR 2 2)
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,F,T,T,F,F,T,F] t97 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t97
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,T,T,F,F,T,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t97_ok
private def t98 : ShortTree := PF
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,T,T,F,F,T,F] t98 = true := rfl
private def t83 : ShortTree := SN (some h84) t85 t98
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,T,F,F,T,F] t83 = true := checkShortTree_node_of h84_ok t85_ok t98_ok
private def t80 : ShortTree := SN (some h81) t82 t83
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,F,F,T,F] t80 = true := checkShortTree_node_of h81_ok t82_ok t83_ok
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,F,T,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t99 : ShortTree := PF
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,F,T,F] t99 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t99
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,T,F] t75 = true := checkShortTree_node_of h76_ok t77_ok t99_ok
private def h101 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h101_ok : checkHereWit certSigmaS10Tbl st_3818 1 [T,T,F] h101 = true := rfl
private def h103 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_3818 1 [F,T,T,F] h103 = true := rfl
private def h105 : HereWit := (DF 2)
private theorem h105_ok : checkHereWit certSigmaS10Tbl st_3818 1 [F,F,T,T,F] h105 = true := rfl
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,F,F,T,T,F] t106 = true := rfl
private def h108 : HereWit := (DF 4)
private theorem h108_ok : checkHereWit certSigmaS10Tbl st_3818 1 [T,F,F,T,T,F] h108 = true := rfl
private def t109 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF)
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,T,F,F,T,T,F] t109 = true := rfl
private def h111 : HereWit := (DF 5)
private theorem h111_ok : checkHereWit certSigmaS10Tbl st_3818 1 [T,T,F,F,T,T,F] h111 = true := rfl
private def h113 : HereWit := (DF 2)
private theorem h113_ok : checkHereWit certSigmaS10Tbl st_3818 1 [F,T,T,F,F,T,T,F] h113 = true := rfl
private def t114 : ShortTree := PF
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,F,T,T,F,F,T,T,F] t114 = true := rfl
private def h116 : HereWit := (DF 4)
private theorem h116_ok : checkHereWit certSigmaS10Tbl st_3818 1 [T,F,T,T,F,F,T,T,F] h116 = true := rfl
private def h118 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h118_ok : checkHereWit certSigmaS10Tbl st_3818 1 [F,T,F,T,T,F,F,T,T,F] h118 = true := rfl
private def t119 : ShortTree := (SN (some (DF 2)) PF (SL (DF 4)))
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,F,T,F,T,T,F,F,T,T,F] t119 = true := rfl
private def t120 : ShortTree := PF
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,F,T,F,T,T,F,F,T,T,F] t120 = true := rfl
private def t117 : ShortTree := SN (some h118) t119 t120
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,T,F,T,T,F,F,T,T,F] t117 = true := checkShortTree_node_of h118_ok t119_ok t120_ok
private def t121 : ShortTree := PF
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,T,F,T,T,F,F,T,T,F] t121 = true := rfl
private def t115 : ShortTree := SN (some h116) t117 t121
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,F,T,T,F,F,T,T,F] t115 = true := checkShortTree_node_of h116_ok t117_ok t121_ok
private def t112 : ShortTree := SN (some h113) t114 t115
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,T,T,F,F,T,T,F] t112 = true := checkShortTree_node_of h113_ok t114_ok t115_ok
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,T,T,F,F,T,T,F] t122 = true := rfl
private def t110 : ShortTree := SN (some h111) t112 t122
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,T,F,F,T,T,F] t110 = true := checkShortTree_node_of h111_ok t112_ok t122_ok
private def t107 : ShortTree := SN (some h108) t109 t110
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,F,F,T,T,F] t107 = true := checkShortTree_node_of h108_ok t109_ok t110_ok
private def t104 : ShortTree := SN (some h105) t106 t107
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,F,T,T,F] t104 = true := checkShortTree_node_of h105_ok t106_ok t107_ok
private def t123 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (PR 5 1))) PF) PF)
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,F,T,T,F] t123 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t123
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F,T,T,F] t102 = true := checkShortTree_node_of h103_ok t104_ok t123_ok
private def t124 : ShortTree := PF
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,T,T,F] t124 = true := rfl
private def t100 : ShortTree := SN (some h101) t102 t124
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,T,F] t100 = true := checkShortTree_node_of h101_ok t102_ok t124_ok
private def t73 : ShortTree := SN (some h74) t75 t100
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T,F] t73 = true := checkShortTree_node_of h74_ok t75_ok t100_ok
private def t70 : ShortTree := SN (some h71) t72 t73
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [F] t70 = true := checkShortTree_node_of h71_ok t72_ok t73_ok
private def t125 : ShortTree := (PR 5 1)
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [T] t125 = true := rfl
private def t69 : ShortTree := SN none t70 t125
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_3818 1 F [] t69 = true := checkShortTree_node_of rfl t70_ok t125_ok
private theorem st_3818_ok : ∃ st mv, certSigmaS10Tbl.get 3818 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3818) (mv := MF 1 F (LD d62) t69) rfl (checkSigmaMove_freeze_of rfl d62_ok t69_ok)

private def sl21 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 2 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 3819 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 2 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 3821 sl22 = true := rfl

private def st_3823 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_3823 : SState := ⟨st_3823.frags, setBit4 st_3823.lmask 1⟩
private def d126_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 5 0),(DG 2 0),(DG 5 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]
private theorem d126_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3823 A0 0 T 6 d126_tl = true := rfl
private def d127 : DesubTree := (BP 1 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 5 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d127_ok : checkDesubTree certSigmaS10Tbl lst_3823 (A0.setS 0 5) d127 = true := rfl
private def d126_l5 : List DesubTree := d127 :: d126_tl
private theorem d126_l5_ok : checkDesubChildren certSigmaS10Tbl lst_3823 A0 0 T 5 d126_l5 = true := checkDesubChildren_cons_of d127_ok d126_tl_ok
private def d128 : DesubTree := (DL 0)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl lst_3823 (A0.setS 0 4) d128 = true := rfl
private def d126_l4 : List DesubTree := d128 :: d126_l5
private theorem d126_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3823 A0 0 T 4 d126_l4 = true := checkDesubChildren_cons_of d128_ok d126_l5_ok
private def d129 : DesubTree := (BP 1 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 5 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d129_ok : checkDesubTree certSigmaS10Tbl lst_3823 (A0.setS 0 3) d129 = true := rfl
private def d126_l3 : List DesubTree := d129 :: d126_l4
private theorem d126_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3823 A0 0 T 3 d126_l3 = true := checkDesubChildren_cons_of d129_ok d126_l4_ok
private def d130 : DesubTree := (DL 0)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl lst_3823 (A0.setS 0 2) d130 = true := rfl
private def d126_l2 : List DesubTree := d130 :: d126_l3
private theorem d126_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3823 A0 0 T 2 d126_l2 = true := checkDesubChildren_cons_of d130_ok d126_l3_ok
private def d131 : DesubTree := (DL 0)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl lst_3823 (A0.setS 0 1) d131 = true := rfl
private def d126_l1 : List DesubTree := d131 :: d126_l2
private theorem d126_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3823 A0 0 T 1 d126_l1 = true := checkDesubChildren_cons_of d131_ok d126_l2_ok
private def d132 : DesubTree := (DL 0)
private theorem d132_ok : checkDesubTree certSigmaS10Tbl lst_3823 (A0.setS 0 0) d132 = true := rfl
private def d126_l0 : List DesubTree := d132 :: d126_l1
private theorem d126_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3823 A0 0 T 0 d126_l0 = true := checkDesubChildren_cons_of d132_ok d126_l1_ok
private def d126 : DesubTree := BS 0 d126_l0
private theorem d126_ok : checkDesubTree certSigmaS10Tbl lst_3823 A0 d126 = true := checkDesubTree_branchS_of rfl d126_l0_ok
private def t133 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 5)) (PR 6 1) (PR 2 2)) PF))) PF) (PR 6 1))) (PR 5 1))
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_3823 1 F [] t133 = true := rfl
private theorem st_3823_ok : ∃ st mv, certSigmaS10Tbl.get 3823 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3823) (mv := MF 1 F (LD d126) t133) rfl (checkSigmaMove_freeze_of rfl d126_ok t133_ok)

private def st_3824 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def h136 : HereWit := (HS (SW 3633 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h136_ok : checkHereWit certSigmaS10Tbl st_3824 1 [F] h136 = true := rfl
private def t137 : ShortTree := (PR 2 2)
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,F] t137 = true := rfl
private def h139 : HereWit := (DF 4)
private theorem h139_ok : checkHereWit certSigmaS10Tbl st_3824 1 [T,F] h139 = true := rfl
private def h141 : HereWit := (DF 2)
private theorem h141_ok : checkHereWit certSigmaS10Tbl st_3824 1 [F,T,F] h141 = true := rfl
private def h143 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h143_ok : checkHereWit certSigmaS10Tbl st_3824 1 [F,F,T,F] h143 = true := rfl
private def t144 : ShortTree := PF
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,F,F,T,F] t144 = true := rfl
private def t145 : ShortTree := (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 6 1) (PR 2 2)) PF))
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,F,F,T,F] t145 = true := rfl
private def t142 : ShortTree := SN (some h143) t144 t145
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,F,T,F] t142 = true := checkShortTree_node_of h143_ok t144_ok t145_ok
private def t146 : ShortTree := PF
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,F,T,F] t146 = true := rfl
private def t140 : ShortTree := SN (some h141) t142 t146
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,T,F] t140 = true := checkShortTree_node_of h141_ok t142_ok t146_ok
private def t147 : ShortTree := (PR 6 1)
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,T,F] t147 = true := rfl
private def t138 : ShortTree := SN (some h139) t140 t147
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,F] t138 = true := checkShortTree_node_of h139_ok t140_ok t147_ok
private def t135 : ShortTree := SN (some h136) t137 t138
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F] t135 = true := checkShortTree_node_of h136_ok t137_ok t138_ok
private def h149 : HereWit := (DF 4)
private theorem h149_ok : checkHereWit certSigmaS10Tbl st_3824 1 [T] h149 = true := rfl
private def h151 : HereWit := (DF 2)
private theorem h151_ok : checkHereWit certSigmaS10Tbl st_3824 1 [F,T] h151 = true := rfl
private def h153 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h153_ok : checkHereWit certSigmaS10Tbl st_3824 1 [F,F,T] h153 = true := rfl
private def t154 : ShortTree := PF
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,F,F,T] t154 = true := rfl
private def h156 : HereWit := (DF 4)
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_3824 1 [T,F,F,T] h156 = true := rfl
private def h158 : HereWit := (DF 2)
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_3824 1 [F,T,F,F,T] h158 = true := rfl
private def h160 : HereWit := (DF 5)
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_3824 1 [F,F,T,F,F,T] h160 = true := rfl
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,F,F,T,F,F,T] t161 = true := rfl
private def h163 : HereWit := (DF 4)
private theorem h163_ok : checkHereWit certSigmaS10Tbl st_3824 1 [T,F,F,T,F,F,T] h163 = true := rfl
private def t164 : ShortTree := PF
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,T,F,F,T,F,F,T] t164 = true := rfl
private def h166 : HereWit := (DF 2)
private theorem h166_ok : checkHereWit certSigmaS10Tbl st_3824 1 [T,T,F,F,T,F,F,T] h166 = true := rfl
private def h168 : HereWit := (DF 2)
private theorem h168_ok : checkHereWit certSigmaS10Tbl st_3824 1 [F,T,T,F,F,T,F,F,T] h168 = true := rfl
private def h170 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h170_ok : checkHereWit certSigmaS10Tbl st_3824 1 [F,F,T,T,F,F,T,F,F,T] h170 = true := rfl
private def t171 : ShortTree := PF
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,F,F,T,T,F,F,T,F,F,T] t171 = true := rfl
private def t172 : ShortTree := (SN (some (DF 4)) (PR 6 1) (SL (DF 2)))
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,F,F,T,T,F,F,T,F,F,T] t172 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t172
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,F,T,T,F,F,T,F,F,T] t169 = true := checkShortTree_node_of h170_ok t171_ok t172_ok
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,F,T,T,F,F,T,F,F,T] t173 = true := rfl
private def t167 : ShortTree := SN (some h168) t169 t173
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,T,T,F,F,T,F,F,T] t167 = true := checkShortTree_node_of h168_ok t169_ok t173_ok
private def t174 : ShortTree := PF
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,T,T,F,F,T,F,F,T] t174 = true := rfl
private def t165 : ShortTree := SN (some h166) t167 t174
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,T,F,F,T,F,F,T] t165 = true := checkShortTree_node_of h166_ok t167_ok t174_ok
private def t162 : ShortTree := SN (some h163) t164 t165
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,F,F,T,F,F,T] t162 = true := checkShortTree_node_of h163_ok t164_ok t165_ok
private def t159 : ShortTree := SN (some h160) t161 t162
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,F,T,F,F,T] t159 = true := checkShortTree_node_of h160_ok t161_ok t162_ok
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,F,T,F,F,T] t175 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t175
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,T,F,F,T] t157 = true := checkShortTree_node_of h158_ok t159_ok t175_ok
private def t176 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 5)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,T,F,F,T] t176 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t176
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,F,F,T] t155 = true := checkShortTree_node_of h156_ok t157_ok t176_ok
private def t152 : ShortTree := SN (some h153) t154 t155
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,F,T] t152 = true := checkShortTree_node_of h153_ok t154_ok t155_ok
private def t177 : ShortTree := (PR 2 2)
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,F,T] t177 = true := rfl
private def t150 : ShortTree := SN (some h151) t152 t177
private theorem t150_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [F,T] t150 = true := checkShortTree_node_of h151_ok t152_ok t177_ok
private def t178 : ShortTree := (PR 4 0)
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T,T] t178 = true := rfl
private def t148 : ShortTree := SN (some h149) t150 t178
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [T] t148 = true := checkShortTree_node_of h149_ok t150_ok t178_ok
private def t134 : ShortTree := SN none t135 t148
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_3824 1 F [] t134 = true := checkShortTree_node_of rfl t135_ok t148_ok
private theorem st_3824_ok : ∃ st mv, certSigmaS10Tbl.get 3824 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3824) (mv := MF 1 F (LD (BS 1 [(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(BP 0 [(DR 0),(DG 2 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) t134) rfl (checkSigmaMove_freeze_of rfl rfl t134_ok)

private def st_3825 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_3825 : SState := ⟨st_3825.frags, setBit4 st_3825.lmask 1⟩
private def d179_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 4 0),(DG 2 0),(DG 4 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]
private theorem d179_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3825 A0 0 T 6 d179_tl = true := rfl
private def d180 : DesubTree := (BP 1 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 4 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d180_ok : checkDesubTree certSigmaS10Tbl lst_3825 (A0.setS 0 5) d180 = true := rfl
private def d179_l5 : List DesubTree := d180 :: d179_tl
private theorem d179_l5_ok : checkDesubChildren certSigmaS10Tbl lst_3825 A0 0 T 5 d179_l5 = true := checkDesubChildren_cons_of d180_ok d179_tl_ok
private def d181 : DesubTree := (DL 0)
private theorem d181_ok : checkDesubTree certSigmaS10Tbl lst_3825 (A0.setS 0 4) d181 = true := rfl
private def d179_l4 : List DesubTree := d181 :: d179_l5
private theorem d179_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3825 A0 0 T 4 d179_l4 = true := checkDesubChildren_cons_of d181_ok d179_l5_ok
private def d182 : DesubTree := (BP 1 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 4 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d182_ok : checkDesubTree certSigmaS10Tbl lst_3825 (A0.setS 0 3) d182 = true := rfl
private def d179_l3 : List DesubTree := d182 :: d179_l4
private theorem d179_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3825 A0 0 T 3 d179_l3 = true := checkDesubChildren_cons_of d182_ok d179_l4_ok
private def d183 : DesubTree := (DL 0)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl lst_3825 (A0.setS 0 2) d183 = true := rfl
private def d179_l2 : List DesubTree := d183 :: d179_l3
private theorem d179_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3825 A0 0 T 2 d179_l2 = true := checkDesubChildren_cons_of d183_ok d179_l3_ok
private def d184 : DesubTree := (DL 0)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl lst_3825 (A0.setS 0 1) d184 = true := rfl
private def d179_l1 : List DesubTree := d184 :: d179_l2
private theorem d179_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3825 A0 0 T 1 d179_l1 = true := checkDesubChildren_cons_of d184_ok d179_l2_ok
private def d185 : DesubTree := (DL 0)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl lst_3825 (A0.setS 0 0) d185 = true := rfl
private def d179_l0 : List DesubTree := d185 :: d179_l1
private theorem d179_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3825 A0 0 T 0 d179_l0 = true := checkDesubChildren_cons_of d185_ok d179_l1_ok
private def d179 : DesubTree := BS 0 d179_l0
private theorem d179_ok : checkDesubTree certSigmaS10Tbl lst_3825 A0 d179 = true := checkDesubTree_branchS_of rfl d179_l0_ok
private def t186 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0)]))) (SN (some (DF 4)) (PR 5 1) (PR 2 2)) PF))) PF) (PR 5 1))) (PR 4 1))
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_3825 1 F [] t186 = true := rfl
private theorem st_3825_ok : ∃ st mv, certSigmaS10Tbl.get 3825 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3825) (mv := MF 1 F (LD d179) t186) rfl (checkSigmaMove_freeze_of rfl d179_ok t186_ok)

private def st_3826 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_3826 : SState := ⟨st_3826.frags, setBit4 st_3826.lmask 1⟩
private def d187_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]
private theorem d187_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3826 A0 0 T 6 d187_tl = true := rfl
private def d188 : DesubTree := (BP 1 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d188_ok : checkDesubTree certSigmaS10Tbl lst_3826 (A0.setS 0 5) d188 = true := rfl
private def d187_l5 : List DesubTree := d188 :: d187_tl
private theorem d187_l5_ok : checkDesubChildren certSigmaS10Tbl lst_3826 A0 0 T 5 d187_l5 = true := checkDesubChildren_cons_of d188_ok d187_tl_ok
private def d189 : DesubTree := (DL 0)
private theorem d189_ok : checkDesubTree certSigmaS10Tbl lst_3826 (A0.setS 0 4) d189 = true := rfl
private def d187_l4 : List DesubTree := d189 :: d187_l5
private theorem d187_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3826 A0 0 T 4 d187_l4 = true := checkDesubChildren_cons_of d189_ok d187_l5_ok
private def d190 : DesubTree := (BP 1 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d190_ok : checkDesubTree certSigmaS10Tbl lst_3826 (A0.setS 0 3) d190 = true := rfl
private def d187_l3 : List DesubTree := d190 :: d187_l4
private theorem d187_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3826 A0 0 T 3 d187_l3 = true := checkDesubChildren_cons_of d190_ok d187_l4_ok
private def d191 : DesubTree := (DL 0)
private theorem d191_ok : checkDesubTree certSigmaS10Tbl lst_3826 (A0.setS 0 2) d191 = true := rfl
private def d187_l2 : List DesubTree := d191 :: d187_l3
private theorem d187_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3826 A0 0 T 2 d187_l2 = true := checkDesubChildren_cons_of d191_ok d187_l3_ok
private def d192 : DesubTree := (DL 0)
private theorem d192_ok : checkDesubTree certSigmaS10Tbl lst_3826 (A0.setS 0 1) d192 = true := rfl
private def d187_l1 : List DesubTree := d192 :: d187_l2
private theorem d187_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3826 A0 0 T 1 d187_l1 = true := checkDesubChildren_cons_of d192_ok d187_l2_ok
private def d193 : DesubTree := (DL 0)
private theorem d193_ok : checkDesubTree certSigmaS10Tbl lst_3826 (A0.setS 0 0) d193 = true := rfl
private def d187_l0 : List DesubTree := d193 :: d187_l1
private theorem d187_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3826 A0 0 T 0 d187_l0 = true := checkDesubChildren_cons_of d193_ok d187_l1_ok
private def d187 : DesubTree := BS 0 d187_l0
private theorem d187_ok : checkDesubTree certSigmaS10Tbl lst_3826 A0 d187 = true := checkDesubTree_branchS_of rfl d187_l0_ok
private def t195 : ShortTree := (SN (some (HS (SW 3673 0 2 0 0 [0,3,1,2,5,4,6,8,7]))) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0)]))) PF (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 5 1) (PR 2 2)) PF))) PF) (PR 5 1)))
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [F] t195 = true := rfl
private def h197 : HereWit := (DF 4)
private theorem h197_ok : checkHereWit certSigmaS10Tbl st_3826 1 [T] h197 = true := rfl
private def h199 : HereWit := (DF 2)
private theorem h199_ok : checkHereWit certSigmaS10Tbl st_3826 1 [F,T] h199 = true := rfl
private def h201 : HereWit := (HD (BP 0 [(DR 0),(DR 3),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0)]))
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_3826 1 [F,F,T] h201 = true := rfl
private def t202 : ShortTree := PF
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [F,F,F,T] t202 = true := rfl
private def h204 : HereWit := (DF 4)
private theorem h204_ok : checkHereWit certSigmaS10Tbl st_3826 1 [T,F,F,T] h204 = true := rfl
private def t205 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BP 0 [(DR 0),(DR 3),(DR 0),(DR 3),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0)]))) PF (SN (some (DF 4)) (PR 5 1) (SL (DF 2)))) PF) PF))) PF)
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [F,T,F,F,T] t205 = true := rfl
private def t206 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [T,T,F,F,T] t206 = true := rfl
private def t203 : ShortTree := SN (some h204) t205 t206
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [T,F,F,T] t203 = true := checkShortTree_node_of h204_ok t205_ok t206_ok
private def t200 : ShortTree := SN (some h201) t202 t203
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [F,F,T] t200 = true := checkShortTree_node_of h201_ok t202_ok t203_ok
private def t207 : ShortTree := (PR 2 2)
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [T,F,T] t207 = true := rfl
private def t198 : ShortTree := SN (some h199) t200 t207
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [F,T] t198 = true := checkShortTree_node_of h199_ok t200_ok t207_ok
private def t208 : ShortTree := (PR 4 1)
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [T,T] t208 = true := rfl
private def t196 : ShortTree := SN (some h197) t198 t208
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [T] t196 = true := checkShortTree_node_of h197_ok t198_ok t208_ok
private def t194 : ShortTree := SN none t195 t196
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_3826 1 F [] t194 = true := checkShortTree_node_of rfl t195_ok t196_ok
private theorem st_3826_ok : ∃ st mv, certSigmaS10Tbl.get 3826 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3826) (mv := MF 1 F (LD d187) t194) rfl (checkSigmaMove_freeze_of rfl d187_ok t194_ok)

private def st_3827 : SState := (SS [(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_3827 : SState := ⟨st_3827.frags, setBit4 st_3827.lmask 1⟩
private def d209_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DG 5 0),(DR 3),(DR 3),(DR 3),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]
private theorem d209_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3827 A0 1 T 1 d209_tl = true := rfl
private def d210_tl : List DesubTree := [(DG 1 0),(BP 1 [(DR 3),(DG 5 0),(DR 3),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DG 5 0),(DR 3)]),(DG 1 0),(DG 1 0),(BP 1 [(DR 3),(DG 5 0),(DR 3),(BS 0 [(DL 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DL 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DG 5 0),(DR 3)])]
private theorem d210_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3827 (A0.setS 1 0) 0 F 4 d210_tl = true := rfl
private def d211 : DesubTree := (DG 1 0)
private theorem d211_ok : checkDesubTree certSigmaS10Tbl lst_3827 ((A0.setS 1 0).setP 0 3) d211 = true := rfl
private def d210_l3 : List DesubTree := d211 :: d210_tl
private theorem d210_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3827 (A0.setS 1 0) 0 F 3 d210_l3 = true := checkDesubChildren_cons_of d211_ok d210_tl_ok
private def d212 : DesubTree := (DG 1 0)
private theorem d212_ok : checkDesubTree certSigmaS10Tbl lst_3827 ((A0.setS 1 0).setP 0 2) d212 = true := rfl
private def d210_l2 : List DesubTree := d212 :: d210_l3
private theorem d210_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3827 (A0.setS 1 0) 0 F 2 d210_l2 = true := checkDesubChildren_cons_of d212_ok d210_l3_ok
private def d213 : DesubTree := (DG 1 0)
private theorem d213_ok : checkDesubTree certSigmaS10Tbl lst_3827 ((A0.setS 1 0).setP 0 1) d213 = true := rfl
private def d210_l1 : List DesubTree := d213 :: d210_l2
private theorem d210_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3827 (A0.setS 1 0) 0 F 1 d210_l1 = true := checkDesubChildren_cons_of d213_ok d210_l2_ok
private def d214 : DesubTree := (DG 1 0)
private theorem d214_ok : checkDesubTree certSigmaS10Tbl lst_3827 ((A0.setS 1 0).setP 0 0) d214 = true := rfl
private def d210_l0 : List DesubTree := d214 :: d210_l1
private theorem d210_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3827 (A0.setS 1 0) 0 F 0 d210_l0 = true := checkDesubChildren_cons_of d214_ok d210_l1_ok
private def d210 : DesubTree := BP 0 d210_l0
private theorem d210_ok : checkDesubTree certSigmaS10Tbl lst_3827 (A0.setS 1 0) d210 = true := checkDesubTree_branchP_of rfl d210_l0_ok
private def d209_l0 : List DesubTree := d210 :: d209_tl
private theorem d209_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3827 A0 1 T 0 d209_l0 = true := checkDesubChildren_cons_of d210_ok d209_tl_ok
private def d209 : DesubTree := BS 1 d209_l0
private theorem d209_ok : checkDesubTree certSigmaS10Tbl lst_3827 A0 d209 = true := checkDesubTree_branchS_of rfl d209_l0_ok
private def h217 : HereWit := (HS (SW 3708 2 0 0 0 [5,4,7,6,3,2,0,1]))
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_3827 1 [F] h217 = true := rfl
private def t218 : ShortTree := (PR 1 2)
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [F,F] t218 = true := rfl
private def h220 : HereWit := (DF 3)
private theorem h220_ok : checkHereWit certSigmaS10Tbl st_3827 1 [T,F] h220 = true := rfl
private def h222 : HereWit := (DF 1)
private theorem h222_ok : checkHereWit certSigmaS10Tbl st_3827 1 [F,T,F] h222 = true := rfl
private def t223 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]))) PF (SN (some (DF 3)) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 6 1) (PR 1 2)) PF)))
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [F,F,T,F] t223 = true := rfl
private def t224 : ShortTree := PF
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [T,F,T,F] t224 = true := rfl
private def t221 : ShortTree := SN (some h222) t223 t224
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [F,T,F] t221 = true := checkShortTree_node_of h222_ok t223_ok t224_ok
private def t225 : ShortTree := (PR 6 1)
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [T,T,F] t225 = true := rfl
private def t219 : ShortTree := SN (some h220) t221 t225
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [T,F] t219 = true := checkShortTree_node_of h220_ok t221_ok t225_ok
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [F] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def h227 : HereWit := (DF 3)
private theorem h227_ok : checkHereWit certSigmaS10Tbl st_3827 1 [T] h227 = true := rfl
private def h229 : HereWit := (DF 1)
private theorem h229_ok : checkHereWit certSigmaS10Tbl st_3827 1 [F,T] h229 = true := rfl
private def h231 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0)]),(DL 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0)]),(DL 3),(DL 0),(DL 3),(BP 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3)]))
private theorem h231_ok : checkHereWit certSigmaS10Tbl st_3827 1 [F,F,T] h231 = true := rfl
private def t232 : ShortTree := PF
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [F,F,F,T] t232 = true := rfl
private def h234 : HereWit := (DF 3)
private theorem h234_ok : checkHereWit certSigmaS10Tbl st_3827 1 [T,F,F,T] h234 = true := rfl
private def h236 : HereWit := (DF 1)
private theorem h236_ok : checkHereWit certSigmaS10Tbl st_3827 1 [F,T,F,F,T] h236 = true := rfl
private def t237 : ShortTree := (SN (some (DF 5)) PF (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(BP 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3)]))) PF (SN (some (DF 3)) (PR 6 1) (SL (DF 1)))) PF) PF)))
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [F,F,T,F,F,T] t237 = true := rfl
private def t238 : ShortTree := PF
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [T,F,T,F,F,T] t238 = true := rfl
private def t235 : ShortTree := SN (some h236) t237 t238
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [F,T,F,F,T] t235 = true := checkShortTree_node_of h236_ok t237_ok t238_ok
private def t239 : ShortTree := (SN (some (DF 1)) (SN (some (DF 3)) (PR 3 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 5)) PF) (PR 1 2))) PF) PF)) PF)
private theorem t239_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [T,T,F,F,T] t239 = true := rfl
private def t233 : ShortTree := SN (some h234) t235 t239
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [T,F,F,T] t233 = true := checkShortTree_node_of h234_ok t235_ok t239_ok
private def t230 : ShortTree := SN (some h231) t232 t233
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [F,F,T] t230 = true := checkShortTree_node_of h231_ok t232_ok t233_ok
private def t240 : ShortTree := (PR 1 2)
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [T,F,T] t240 = true := rfl
private def t228 : ShortTree := SN (some h229) t230 t240
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [F,T] t228 = true := checkShortTree_node_of h229_ok t230_ok t240_ok
private def t241 : ShortTree := (PR 3 0)
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [T,T] t241 = true := rfl
private def t226 : ShortTree := SN (some h227) t228 t241
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [T] t226 = true := checkShortTree_node_of h227_ok t228_ok t241_ok
private def t215 : ShortTree := SN none t216 t226
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_3827 1 F [] t215 = true := checkShortTree_node_of rfl t216_ok t226_ok
private theorem st_3827_ok : ∃ st mv, certSigmaS10Tbl.get 3827 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3827) (mv := MF 1 F (LD d209) t215) rfl (checkSigmaMove_freeze_of rfl d209_ok t215_ok)

private def sl23 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 3828 sl23 = true := rfl

private def st_3829 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_3829 : SState := ⟨st_3829.frags, setBit4 st_3829.lmask 1⟩
private def d242_tl : List DesubTree := [(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d242_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3829 A0 0 T 1 d242_tl = true := rfl
private def d243 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)])
private theorem d243_ok : checkDesubTree certSigmaS10Tbl lst_3829 (A0.setS 0 0) d243 = true := rfl
private def d242_l0 : List DesubTree := d243 :: d242_tl
private theorem d242_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3829 A0 0 T 0 d242_l0 = true := checkDesubChildren_cons_of d243_ok d242_tl_ok
private def d242 : DesubTree := BS 0 d242_l0
private theorem d242_ok : checkDesubTree certSigmaS10Tbl lst_3829 A0 d242 = true := checkDesubTree_branchS_of rfl d242_l0_ok
private def h246 : HereWit := (HS (SW 3635 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h246_ok : checkHereWit certSigmaS10Tbl st_3829 1 [F] h246 = true := rfl
private def t247 : ShortTree := (PR 4 0)
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,F] t247 = true := rfl
private def h249 : HereWit := (DF 2)
private theorem h249_ok : checkHereWit certSigmaS10Tbl st_3829 1 [T,F] h249 = true := rfl
private def h251 : HereWit := (DF 2)
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_3829 1 [F,T,F] h251 = true := rfl
private def t252 : ShortTree := (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 4 0)) PF)))
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,F,T,F] t252 = true := rfl
private def t253 : ShortTree := PF
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,F,T,F] t253 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,T,F] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t254 : ShortTree := (PR 2 2)
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,T,F] t254 = true := rfl
private def t248 : ShortTree := SN (some h249) t250 t254
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,F] t248 = true := checkShortTree_node_of h249_ok t250_ok t254_ok
private def t245 : ShortTree := SN (some h246) t247 t248
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F] t245 = true := checkShortTree_node_of h246_ok t247_ok t248_ok
private def h256 : HereWit := (DF 2)
private theorem h256_ok : checkHereWit certSigmaS10Tbl st_3829 1 [T] h256 = true := rfl
private def h258 : HereWit := (DF 4)
private theorem h258_ok : checkHereWit certSigmaS10Tbl st_3829 1 [F,T] h258 = true := rfl
private def h260 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h260_ok : checkHereWit certSigmaS10Tbl st_3829 1 [F,F,T] h260 = true := rfl
private def t261 : ShortTree := PF
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,F,F,T] t261 = true := rfl
private def h263 : HereWit := (DF 4)
private theorem h263_ok : checkHereWit certSigmaS10Tbl st_3829 1 [T,F,F,T] h263 = true := rfl
private def h265 : HereWit := (DF 2)
private theorem h265_ok : checkHereWit certSigmaS10Tbl st_3829 1 [F,T,F,F,T] h265 = true := rfl
private def h267 : HereWit := (DF 5)
private theorem h267_ok : checkHereWit certSigmaS10Tbl st_3829 1 [F,F,T,F,F,T] h267 = true := rfl
private def t268 : ShortTree := PF
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,F,F,T,F,F,T] t268 = true := rfl
private def h270 : HereWit := (DF 4)
private theorem h270_ok : checkHereWit certSigmaS10Tbl st_3829 1 [T,F,F,T,F,F,T] h270 = true := rfl
private def t271 : ShortTree := PF
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,T,F,F,T,F,F,T] t271 = true := rfl
private def h273 : HereWit := (DF 2)
private theorem h273_ok : checkHereWit certSigmaS10Tbl st_3829 1 [T,T,F,F,T,F,F,T] h273 = true := rfl
private def t274 : ShortTree := (SN (some (DF 2)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF)
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,T,T,F,F,T,F,F,T] t274 = true := rfl
private def t275 : ShortTree := PF
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,T,T,F,F,T,F,F,T] t275 = true := rfl
private def t272 : ShortTree := SN (some h273) t274 t275
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,T,F,F,T,F,F,T] t272 = true := checkShortTree_node_of h273_ok t274_ok t275_ok
private def t269 : ShortTree := SN (some h270) t271 t272
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,F,F,T,F,F,T] t269 = true := checkShortTree_node_of h270_ok t271_ok t272_ok
private def t266 : ShortTree := SN (some h267) t268 t269
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,F,T,F,F,T] t266 = true := checkShortTree_node_of h267_ok t268_ok t269_ok
private def t276 : ShortTree := PF
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,F,T,F,F,T] t276 = true := rfl
private def t264 : ShortTree := SN (some h265) t266 t276
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,T,F,F,T] t264 = true := checkShortTree_node_of h265_ok t266_ok t276_ok
private def t277 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 5)) PF) (PR 4 0))) PF) PF)) PF)
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,T,F,F,T] t277 = true := rfl
private def t262 : ShortTree := SN (some h263) t264 t277
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,F,F,T] t262 = true := checkShortTree_node_of h263_ok t264_ok t277_ok
private def t259 : ShortTree := SN (some h260) t261 t262
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,F,T] t259 = true := checkShortTree_node_of h260_ok t261_ok t262_ok
private def t278 : ShortTree := (PR 4 0)
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,F,T] t278 = true := rfl
private def t257 : ShortTree := SN (some h258) t259 t278
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [F,T] t257 = true := checkShortTree_node_of h258_ok t259_ok t278_ok
private def t279 : ShortTree := (PR 2 2)
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T,T] t279 = true := rfl
private def t255 : ShortTree := SN (some h256) t257 t279
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [T] t255 = true := checkShortTree_node_of h256_ok t257_ok t279_ok
private def t244 : ShortTree := SN none t245 t255
private theorem t244_ok : checkShortTree certSigmaS10Tbl st_3829 1 F [] t244 = true := checkShortTree_node_of rfl t245_ok t255_ok
private theorem st_3829_ok : ∃ st mv, certSigmaS10Tbl.get 3829 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3829) (mv := MF 1 F (LD d242) t244) rfl (checkSigmaMove_freeze_of rfl d242_ok t244_ok)

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0))),
  (MF 1 F (LD (BS 1 [(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 4)) (PR 6 1) (PR 4 0)) (SN (some (DF 3)) (SN (some (DF 4)) (PR 7 1) (PR 6 1)) (PR 3 2))))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 3830 sl24 = true := rfl

private def sl25 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PR 7 1) (SN (some (DF 3)) (SN (some (DF 4)) (PR 4 0) (PR 6 1)) (PR 3 2))))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 3832 sl25 = true := rfl

private def st_3833 : SState := (SS [(SF [0] [] [T,F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1] [] [T,F,T] [T,F,T]),(SF [1,1] [[T,F,T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2,0,2] [[T],[T]] [T] [T]),(SF [2,1,2] [[T],[T]] [T] [T]),(SF [2,2] [[T,F,T]] [T] [T])] 1)
private def t281 : ShortTree := (PL 4 0)
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [F] t281 = true := rfl
private def h283 : HereWit := (DF 2)
private theorem h283_ok : checkHereWit certSigmaS10Tbl st_3833 1 [T] h283 = true := rfl
private def h285 : HereWit := (DF 2)
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_3833 1 [T,F] h285 = true := rfl
private def h287 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h287_ok : checkHereWit certSigmaS10Tbl st_3833 1 [T,F,F] h287 = true := rfl
private def t288 : ShortTree := PF
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T,F,F,F] t288 = true := rfl
private def h290 : HereWit := (DF 4)
private theorem h290_ok : checkHereWit certSigmaS10Tbl st_3833 1 [T,F,F,T] h290 = true := rfl
private def t291 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T,F,F,T,F] t291 = true := rfl
private def h293 : HereWit := (DF 2)
private theorem h293_ok : checkHereWit certSigmaS10Tbl st_3833 1 [T,F,F,T,T] h293 = true := rfl
private def t294 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF)
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T,F,F,T,T,F] t294 = true := rfl
private def t295 : ShortTree := PF
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T,F,F,T,T,T] t295 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T,F,F,T,T] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t289 : ShortTree := SN (some h290) t291 t292
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T,F,F,T] t289 = true := checkShortTree_node_of h290_ok t291_ok t292_ok
private def t286 : ShortTree := SN (some h287) t288 t289
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T,F,F] t286 = true := checkShortTree_node_of h287_ok t288_ok t289_ok
private def t296 : ShortTree := (PL 2 1)
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T,F,T] t296 = true := rfl
private def t284 : ShortTree := SN (some h285) t286 t296
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T,F] t284 = true := checkShortTree_node_of h285_ok t286_ok t296_ok
private def t297 : ShortTree := (PL 2 1)
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T,T] t297 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t297
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [T] t282 = true := checkShortTree_node_of h283_ok t284_ok t297_ok
private def t280 : ShortTree := SN none t281 t282
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_3833 1 T [] t280 = true := checkShortTree_node_of rfl t281_ok t282_ok
private theorem st_3833_ok : ∃ st mv, certSigmaS10Tbl.get 3833 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3833) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t280) rfl (checkSigmaMove_freeze_of rfl rfl t280_ok)

private def sl26 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)) (PL 0 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 3834 sl26 = true := rfl

private def st_3836 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def lst_3836 : SState := ⟨st_3836.frags, setBit4 st_3836.lmask 1⟩
private def d298_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])]
private theorem d298_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3836 A0 0 T 9 d298_tl = true := rfl
private def d299 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d299_ok : checkDesubTree certSigmaS10Tbl lst_3836 (A0.setS 0 8) d299 = true := rfl
private def d298_l8 : List DesubTree := d299 :: d298_tl
private theorem d298_l8_ok : checkDesubChildren certSigmaS10Tbl lst_3836 A0 0 T 8 d298_l8 = true := checkDesubChildren_cons_of d299_ok d298_tl_ok
private def d300 : DesubTree := (DL 0)
private theorem d300_ok : checkDesubTree certSigmaS10Tbl lst_3836 (A0.setS 0 7) d300 = true := rfl
private def d298_l7 : List DesubTree := d300 :: d298_l8
private theorem d298_l7_ok : checkDesubChildren certSigmaS10Tbl lst_3836 A0 0 T 7 d298_l7 = true := checkDesubChildren_cons_of d300_ok d298_l8_ok
private def d301 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d301_ok : checkDesubTree certSigmaS10Tbl lst_3836 (A0.setS 0 6) d301 = true := rfl
private def d298_l6 : List DesubTree := d301 :: d298_l7
private theorem d298_l6_ok : checkDesubChildren certSigmaS10Tbl lst_3836 A0 0 T 6 d298_l6 = true := checkDesubChildren_cons_of d301_ok d298_l7_ok
private def d302 : DesubTree := (DL 0)
private theorem d302_ok : checkDesubTree certSigmaS10Tbl lst_3836 (A0.setS 0 5) d302 = true := rfl
private def d298_l5 : List DesubTree := d302 :: d298_l6
private theorem d298_l5_ok : checkDesubChildren certSigmaS10Tbl lst_3836 A0 0 T 5 d298_l5 = true := checkDesubChildren_cons_of d302_ok d298_l6_ok
private def d303 : DesubTree := (DL 0)
private theorem d303_ok : checkDesubTree certSigmaS10Tbl lst_3836 (A0.setS 0 4) d303 = true := rfl
private def d298_l4 : List DesubTree := d303 :: d298_l5
private theorem d298_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3836 A0 0 T 4 d298_l4 = true := checkDesubChildren_cons_of d303_ok d298_l5_ok
private def d304 : DesubTree := (DL 0)
private theorem d304_ok : checkDesubTree certSigmaS10Tbl lst_3836 (A0.setS 0 3) d304 = true := rfl
private def d298_l3 : List DesubTree := d304 :: d298_l4
private theorem d298_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3836 A0 0 T 3 d298_l3 = true := checkDesubChildren_cons_of d304_ok d298_l4_ok
private def d305 : DesubTree := (DL 0)
private theorem d305_ok : checkDesubTree certSigmaS10Tbl lst_3836 (A0.setS 0 2) d305 = true := rfl
private def d298_l2 : List DesubTree := d305 :: d298_l3
private theorem d298_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3836 A0 0 T 2 d298_l2 = true := checkDesubChildren_cons_of d305_ok d298_l3_ok
private def d306 : DesubTree := (DL 0)
private theorem d306_ok : checkDesubTree certSigmaS10Tbl lst_3836 (A0.setS 0 1) d306 = true := rfl
private def d298_l1 : List DesubTree := d306 :: d298_l2
private theorem d298_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3836 A0 0 T 1 d298_l1 = true := checkDesubChildren_cons_of d306_ok d298_l2_ok
private def d307 : DesubTree := (DL 0)
private theorem d307_ok : checkDesubTree certSigmaS10Tbl lst_3836 (A0.setS 0 0) d307 = true := rfl
private def d298_l0 : List DesubTree := d307 :: d298_l1
private theorem d298_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3836 A0 0 T 0 d298_l0 = true := checkDesubChildren_cons_of d307_ok d298_l1_ok
private def d298 : DesubTree := BS 0 d298_l0
private theorem d298_ok : checkDesubTree certSigmaS10Tbl lst_3836 A0 d298 = true := checkDesubTree_branchS_of rfl d298_l0_ok
private def t309 : ShortTree := (SN (some (DF 2)) (PR 2 2) (PR 4 0))
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [F] t309 = true := rfl
private def h311 : HereWit := (HS (SW 3632 2 0 0 0 [4,6,7,5,0,3,2,1]))
private theorem h311_ok : checkHereWit certSigmaS10Tbl st_3836 1 [T] h311 = true := rfl
private def h313 : HereWit := (DF 4)
private theorem h313_ok : checkHereWit certSigmaS10Tbl st_3836 1 [F,T] h313 = true := rfl
private def h315 : HereWit := (DF 2)
private theorem h315_ok : checkHereWit certSigmaS10Tbl st_3836 1 [F,F,T] h315 = true := rfl
private def t316 : ShortTree := PF
private theorem t316_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [F,F,F,T] t316 = true := rfl
private def h318 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])]))
private theorem h318_ok : checkHereWit certSigmaS10Tbl st_3836 1 [T,F,F,T] h318 = true := rfl
private def t319 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [F,T,F,F,T] t319 = true := rfl
private def t320 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [T,T,F,F,T] t320 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t320
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [T,F,F,T] t317 = true := checkShortTree_node_of h318_ok t319_ok t320_ok
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [F,F,T] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def t321 : ShortTree := (PR 2 2)
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [T,F,T] t321 = true := rfl
private def t312 : ShortTree := SN (some h313) t314 t321
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [F,T] t312 = true := checkShortTree_node_of h313_ok t314_ok t321_ok
private def t322 : ShortTree := (PR 4 0)
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [T,T] t322 = true := rfl
private def t310 : ShortTree := SN (some h311) t312 t322
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [T] t310 = true := checkShortTree_node_of h311_ok t312_ok t322_ok
private def t308 : ShortTree := SN none t309 t310
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_3836 1 F [] t308 = true := checkShortTree_node_of rfl t309_ok t310_ok
private theorem st_3836_ok : ∃ st mv, certSigmaS10Tbl.get 3836 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3836) (mv := MF 1 F (LD d298) t308) rfl (checkSigmaMove_freeze_of rfl d298_ok t308_ok)

private def sl27 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 0 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 3837 sl27 = true := rfl

private def st_3838 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F] [T,F]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def t323 : ShortTree := (SN none (SN (some (DF 4)) (PR 5 1) (PR 4 1)) (PR 4 1))
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_3838 1 F [] t323 = true := rfl
private theorem st_3838_ok : ∃ st mv, certSigmaS10Tbl.get 3838 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3838) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 4 0),(DG 2 0),(DG 2 0),(DG 4 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t323) rfl (checkSigmaMove_freeze_of rfl rfl t323_ok)

private def st_3839 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T] [T,F]),(SF [1,1] [[T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T]] [T] [])] 1)
private def t325 : ShortTree := (PL 4 0)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [F] t325 = true := rfl
private def h327 : HereWit := (DF 2)
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_3839 1 [T] h327 = true := rfl
private def h329 : HereWit := (DF 2)
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_3839 1 [T,F] h329 = true := rfl
private def h331 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h331_ok : checkHereWit certSigmaS10Tbl st_3839 1 [T,F,F] h331 = true := rfl
private def t332 : ShortTree := PF
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T,F,F,F] t332 = true := rfl
private def h334 : HereWit := (DF 5)
private theorem h334_ok : checkHereWit certSigmaS10Tbl st_3839 1 [T,F,F,T] h334 = true := rfl
private def t335 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T,F,F,T,F] t335 = true := rfl
private def h337 : HereWit := (DF 2)
private theorem h337_ok : checkHereWit certSigmaS10Tbl st_3839 1 [T,F,F,T,T] h337 = true := rfl
private def t338 : ShortTree := (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 5)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF)
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T,F,F,T,T,F] t338 = true := rfl
private def t339 : ShortTree := PF
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T,F,F,T,T,T] t339 = true := rfl
private def t336 : ShortTree := SN (some h337) t338 t339
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T,F,F,T,T] t336 = true := checkShortTree_node_of h337_ok t338_ok t339_ok
private def t333 : ShortTree := SN (some h334) t335 t336
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T,F,F,T] t333 = true := checkShortTree_node_of h334_ok t335_ok t336_ok
private def t330 : ShortTree := SN (some h331) t332 t333
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T,F,F] t330 = true := checkShortTree_node_of h331_ok t332_ok t333_ok
private def t340 : ShortTree := (PL 2 1)
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T,F,T] t340 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t340
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T,F] t328 = true := checkShortTree_node_of h329_ok t330_ok t340_ok
private def t341 : ShortTree := (PL 2 1)
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T,T] t341 = true := rfl
private def t326 : ShortTree := SN (some h327) t328 t341
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [T] t326 = true := checkShortTree_node_of h327_ok t328_ok t341_ok
private def t324 : ShortTree := SN none t325 t326
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_3839 1 T [] t324 = true := checkShortTree_node_of rfl t325_ok t326_ok
private theorem st_3839_ok : ∃ st mv, certSigmaS10Tbl.get 3839 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3839) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t324) rfl (checkSigmaMove_freeze_of rfl rfl t324_ok)

private def sl28 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)) (PL 0 0)))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 1 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 3840 sl28 = true := rfl

private def st_3842 : SState := (SS [(SF [0] [] [F,F,T] [F,F]),(SF [0,0] [[F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,F,T] [F,F]),(SF [1,1] [[F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T]] [T] [])] 1)
private def lst_3842 : SState := ⟨st_3842.frags, setBit4 st_3842.lmask 1⟩
private def d342_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]
private theorem d342_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3842 A0 0 F 1 d342_tl = true := rfl
private def d343 : DesubTree := (BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])
private theorem d343_ok : checkDesubTree certSigmaS10Tbl lst_3842 (A0.setP 0 0) d343 = true := rfl
private def d342_l0 : List DesubTree := d343 :: d342_tl
private theorem d342_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3842 A0 0 F 0 d342_l0 = true := checkDesubChildren_cons_of d343_ok d342_tl_ok
private def d342 : DesubTree := BP 0 d342_l0
private theorem d342_ok : checkDesubTree certSigmaS10Tbl lst_3842 A0 d342 = true := checkDesubTree_branchP_of rfl d342_l0_ok
private def t345 : ShortTree := (PR 4 0)
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_3842 1 F [F] t345 = true := rfl
private def h347 : HereWit := (DF 2)
private theorem h347_ok : checkHereWit certSigmaS10Tbl st_3842 1 [T] h347 = true := rfl
private def h349 : HereWit := (DF 4)
private theorem h349_ok : checkHereWit certSigmaS10Tbl st_3842 1 [F,T] h349 = true := rfl
private def h351 : HereWit := (DF 4)
private theorem h351_ok : checkHereWit certSigmaS10Tbl st_3842 1 [F,F,T] h351 = true := rfl
private def t352 : ShortTree := PF
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_3842 1 F [F,F,F,T] t352 = true := rfl
private def t353 : ShortTree := (SN (some (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 4 0)) PF))
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_3842 1 F [T,F,F,T] t353 = true := rfl
private def t350 : ShortTree := SN (some h351) t352 t353
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_3842 1 F [F,F,T] t350 = true := checkShortTree_node_of h351_ok t352_ok t353_ok
private def t354 : ShortTree := (PR 4 0)
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_3842 1 F [T,F,T] t354 = true := rfl
private def t348 : ShortTree := SN (some h349) t350 t354
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_3842 1 F [F,T] t348 = true := checkShortTree_node_of h349_ok t350_ok t354_ok
private def t355 : ShortTree := (PR 2 2)
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_3842 1 F [T,T] t355 = true := rfl
private def t346 : ShortTree := SN (some h347) t348 t355
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_3842 1 F [T] t346 = true := checkShortTree_node_of h347_ok t348_ok t355_ok
private def t344 : ShortTree := SN none t345 t346
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_3842 1 F [] t344 = true := checkShortTree_node_of rfl t345_ok t346_ok
private theorem st_3842_ok : ∃ st mv, certSigmaS10Tbl.get 3842 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3842) (mv := MF 1 F (LD d342) t344) rfl (checkSigmaMove_freeze_of rfl d342_ok t344_ok)

private def sl29 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 3843 sl29 = true := rfl

private def st_3845 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def h358 : HereWit := (HS (SW 3664 0 1 0 0 [0,1,3,2,4,7,5,6]))
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_3845 2 [F] h358 = true := rfl
private def t359 : ShortTree := (PR 3 2)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,F] t359 = true := rfl
private def h361 : HereWit := (DF 6)
private theorem h361_ok : checkHereWit certSigmaS10Tbl st_3845 2 [T,F] h361 = true := rfl
private def h363 : HereWit := (DF 3)
private theorem h363_ok : checkHereWit certSigmaS10Tbl st_3845 2 [F,T,F] h363 = true := rfl
private def h365 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_3845 2 [F,F,T,F] h365 = true := rfl
private def t366 : ShortTree := PF
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,F,F,T,F] t366 = true := rfl
private def t367 : ShortTree := (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 6 2) (PR 3 2)) PF))
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,F,F,T,F] t367 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t367
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,F,T,F] t364 = true := checkShortTree_node_of h365_ok t366_ok t367_ok
private def t368 : ShortTree := PF
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,F,T,F] t368 = true := rfl
private def t362 : ShortTree := SN (some h363) t364 t368
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,T,F] t362 = true := checkShortTree_node_of h363_ok t364_ok t368_ok
private def t369 : ShortTree := (PR 6 2)
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,T,F] t369 = true := rfl
private def t360 : ShortTree := SN (some h361) t362 t369
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,F] t360 = true := checkShortTree_node_of h361_ok t362_ok t369_ok
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def h371 : HereWit := (DF 6)
private theorem h371_ok : checkHereWit certSigmaS10Tbl st_3845 2 [T] h371 = true := rfl
private def h373 : HereWit := (DF 3)
private theorem h373_ok : checkHereWit certSigmaS10Tbl st_3845 2 [F,T] h373 = true := rfl
private def h375 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h375_ok : checkHereWit certSigmaS10Tbl st_3845 2 [F,F,T] h375 = true := rfl
private def t376 : ShortTree := PF
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,F,F,T] t376 = true := rfl
private def h378 : HereWit := (DF 7)
private theorem h378_ok : checkHereWit certSigmaS10Tbl st_3845 2 [T,F,F,T] h378 = true := rfl
private def h380 : HereWit := (DF 3)
private theorem h380_ok : checkHereWit certSigmaS10Tbl st_3845 2 [F,T,F,F,T] h380 = true := rfl
private def h382 : HereWit := (DF 9)
private theorem h382_ok : checkHereWit certSigmaS10Tbl st_3845 2 [F,F,T,F,F,T] h382 = true := rfl
private def t383 : ShortTree := PF
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,F,F,T,F,F,T] t383 = true := rfl
private def h385 : HereWit := (DF 7)
private theorem h385_ok : checkHereWit certSigmaS10Tbl st_3845 2 [T,F,F,T,F,F,T] h385 = true := rfl
private def t386 : ShortTree := PF
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,T,F,F,T,F,F,T] t386 = true := rfl
private def h388 : HereWit := (DF 3)
private theorem h388_ok : checkHereWit certSigmaS10Tbl st_3845 2 [T,T,F,F,T,F,F,T] h388 = true := rfl
private def h390 : HereWit := (DF 3)
private theorem h390_ok : checkHereWit certSigmaS10Tbl st_3845 2 [F,T,T,F,F,T,F,F,T] h390 = true := rfl
private def h392 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)]))
private theorem h392_ok : checkHereWit certSigmaS10Tbl st_3845 2 [F,F,T,T,F,F,T,F,F,T] h392 = true := rfl
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,F,F,T,T,F,F,T,F,F,T] t393 = true := rfl
private def t394 : ShortTree := (SN (some (DF 7)) (PR 6 2) (SL (DF 3)))
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,F,F,T,T,F,F,T,F,F,T] t394 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t394
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,F,T,T,F,F,T,F,F,T] t391 = true := checkShortTree_node_of h392_ok t393_ok t394_ok
private def t395 : ShortTree := PF
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,F,T,T,F,F,T,F,F,T] t395 = true := rfl
private def t389 : ShortTree := SN (some h390) t391 t395
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,T,T,F,F,T,F,F,T] t389 = true := checkShortTree_node_of h390_ok t391_ok t395_ok
private def t396 : ShortTree := PF
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,T,T,F,F,T,F,F,T] t396 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t396
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,T,F,F,T,F,F,T] t387 = true := checkShortTree_node_of h388_ok t389_ok t396_ok
private def t384 : ShortTree := SN (some h385) t386 t387
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,F,F,T,F,F,T] t384 = true := checkShortTree_node_of h385_ok t386_ok t387_ok
private def t381 : ShortTree := SN (some h382) t383 t384
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,F,T,F,F,T] t381 = true := checkShortTree_node_of h382_ok t383_ok t384_ok
private def t397 : ShortTree := PF
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,F,T,F,F,T] t397 = true := rfl
private def t379 : ShortTree := SN (some h380) t381 t397
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,T,F,F,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t397_ok
private def t398 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) (PR 3 2))) PF) PF)) PF)
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,T,F,F,T] t398 = true := rfl
private def t377 : ShortTree := SN (some h378) t379 t398
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,F,F,T] t377 = true := checkShortTree_node_of h378_ok t379_ok t398_ok
private def t374 : ShortTree := SN (some h375) t376 t377
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,F,T] t374 = true := checkShortTree_node_of h375_ok t376_ok t377_ok
private def t399 : ShortTree := (PR 3 2)
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,F,T] t399 = true := rfl
private def t372 : ShortTree := SN (some h373) t374 t399
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [F,T] t372 = true := checkShortTree_node_of h373_ok t374_ok t399_ok
private def t400 : ShortTree := (PR 6 2)
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T,T] t400 = true := rfl
private def t370 : ShortTree := SN (some h371) t372 t400
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [T] t370 = true := checkShortTree_node_of h371_ok t372_ok t400_ok
private def t356 : ShortTree := SN none t357 t370
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_3845 2 F [] t356 = true := checkShortTree_node_of rfl t357_ok t370_ok
private theorem st_3845_ok : ∃ st mv, certSigmaS10Tbl.get 3845 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3845) (mv := MF 2 F (LD (BS 2 [(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)])) t356) rfl (checkSigmaMove_freeze_of rfl rfl t356_ok)

private def st_3846 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def t402 : ShortTree := (SN (some (HS (SW 3678 0 1 0 0 [0,6,1,2,3,7,4,5]))) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0)]))) PF (SN (some (DF 6)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 6)) (PR 5 2) (PR 6 0)) PF))) PF) (PR 5 2)))
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [F] t402 = true := rfl
private def h404 : HereWit := (DF 5)
private theorem h404_ok : checkHereWit certSigmaS10Tbl st_3846 2 [T] h404 = true := rfl
private def h406 : HereWit := (DF 6)
private theorem h406_ok : checkHereWit certSigmaS10Tbl st_3846 2 [F,T] h406 = true := rfl
private def h408 : HereWit := (HD (BP 0 [(DR 0),(DR 6),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 6),(DR 0)]))
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_3846 2 [F,F,T] h408 = true := rfl
private def t409 : ShortTree := PF
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [F,F,F,T] t409 = true := rfl
private def h411 : HereWit := (DF 6)
private theorem h411_ok : checkHereWit certSigmaS10Tbl st_3846 2 [T,F,F,T] h411 = true := rfl
private def t412 : ShortTree := (SN (some (DF 5)) (SN (some (DF 9)) PF (SN (some (DF 6)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (HD (BP 0 [(DR 0),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 0),(DR 6),(DR 0)]))) PF (SN (some (DF 6)) (PR 5 2) (SL (DF 5)))) PF) PF))) PF)
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [F,T,F,F,T] t412 = true := rfl
private def t413 : ShortTree := (SN (some (DF 5)) (SN (some (DF 6)) (PR 5 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SL (DF 9)) PF) (PR 6 0))) PF) PF)) PF)
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [T,T,F,F,T] t413 = true := rfl
private def t410 : ShortTree := SN (some h411) t412 t413
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [T,F,F,T] t410 = true := checkShortTree_node_of h411_ok t412_ok t413_ok
private def t407 : ShortTree := SN (some h408) t409 t410
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [F,F,T] t407 = true := checkShortTree_node_of h408_ok t409_ok t410_ok
private def t414 : ShortTree := (PR 6 0)
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [T,F,T] t414 = true := rfl
private def t405 : ShortTree := SN (some h406) t407 t414
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [F,T] t405 = true := checkShortTree_node_of h406_ok t407_ok t414_ok
private def t415 : ShortTree := (PR 5 2)
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [T,T] t415 = true := rfl
private def t403 : ShortTree := SN (some h404) t405 t415
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [T] t403 = true := checkShortTree_node_of h404_ok t405_ok t415_ok
private def t401 : ShortTree := SN none t402 t403
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_3846 2 F [] t401 = true := checkShortTree_node_of rfl t402_ok t403_ok
private theorem st_3846_ok : ∃ st mv, certSigmaS10Tbl.get 3846 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3846) (mv := MF 2 F (LD (BS 2 [(BP 0 [(DR 0),(DG 7 1),(DR 0),(DG 7 1),(DR 0),(DR 0),(DR 0),(DG 7 1),(DR 0)]),(BP 0 [(DR 0),(DG 7 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DG 7 1),(DR 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])) t401) rfl (checkSigmaMove_freeze_of rfl rfl t401_ok)

private def st_3847 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_3847 : SState := ⟨st_3847.frags, setBit4 st_3847.lmask 2⟩
private def d416_tl : List DesubTree := [(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d416_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3847 A0 0 T 1 d416_tl = true := rfl
private def d417 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)])
private theorem d417_ok : checkDesubTree certSigmaS10Tbl lst_3847 (A0.setS 0 0) d417 = true := rfl
private def d416_l0 : List DesubTree := d417 :: d416_tl
private theorem d416_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3847 A0 0 T 0 d416_l0 = true := checkDesubChildren_cons_of d417_ok d416_tl_ok
private def d416 : DesubTree := BS 0 d416_l0
private theorem d416_ok : checkDesubTree certSigmaS10Tbl lst_3847 A0 d416 = true := checkDesubTree_branchS_of rfl d416_l0_ok
private def h420 : HereWit := (HS (SW 3663 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h420_ok : checkHereWit certSigmaS10Tbl st_3847 2 [F] h420 = true := rfl
private def t421 : ShortTree := (PR 6 2)
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,F] t421 = true := rfl
private def h423 : HereWit := (DF 3)
private theorem h423_ok : checkHereWit certSigmaS10Tbl st_3847 2 [T,F] h423 = true := rfl
private def h425 : HereWit := (DF 3)
private theorem h425_ok : checkHereWit certSigmaS10Tbl st_3847 2 [F,T,F] h425 = true := rfl
private def t426 : ShortTree := (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 6)) (PR 3 2) (PR 6 2)) PF)))
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,F,T,F] t426 = true := rfl
private def t427 : ShortTree := PF
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,F,T,F] t427 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t427
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,T,F] t424 = true := checkShortTree_node_of h425_ok t426_ok t427_ok
private def t428 : ShortTree := (PR 3 2)
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,T,F] t428 = true := rfl
private def t422 : ShortTree := SN (some h423) t424 t428
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,F] t422 = true := checkShortTree_node_of h423_ok t424_ok t428_ok
private def t419 : ShortTree := SN (some h420) t421 t422
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F] t419 = true := checkShortTree_node_of h420_ok t421_ok t422_ok
private def h430 : HereWit := (DF 3)
private theorem h430_ok : checkHereWit certSigmaS10Tbl st_3847 2 [T] h430 = true := rfl
private def h432 : HereWit := (DF 6)
private theorem h432_ok : checkHereWit certSigmaS10Tbl st_3847 2 [F,T] h432 = true := rfl
private def h434 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h434_ok : checkHereWit certSigmaS10Tbl st_3847 2 [F,F,T] h434 = true := rfl
private def t435 : ShortTree := PF
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,F,F,T] t435 = true := rfl
private def h437 : HereWit := (DF 7)
private theorem h437_ok : checkHereWit certSigmaS10Tbl st_3847 2 [T,F,F,T] h437 = true := rfl
private def h439 : HereWit := (DF 3)
private theorem h439_ok : checkHereWit certSigmaS10Tbl st_3847 2 [F,T,F,F,T] h439 = true := rfl
private def h441 : HereWit := (DF 9)
private theorem h441_ok : checkHereWit certSigmaS10Tbl st_3847 2 [F,F,T,F,F,T] h441 = true := rfl
private def t442 : ShortTree := PF
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,F,F,T,F,F,T] t442 = true := rfl
private def h444 : HereWit := (DF 7)
private theorem h444_ok : checkHereWit certSigmaS10Tbl st_3847 2 [T,F,F,T,F,F,T] h444 = true := rfl
private def t445 : ShortTree := PF
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,T,F,F,T,F,F,T] t445 = true := rfl
private def h447 : HereWit := (DF 3)
private theorem h447_ok : checkHereWit certSigmaS10Tbl st_3847 2 [T,T,F,F,T,F,F,T] h447 = true := rfl
private def t448 : ShortTree := (SN (some (DF 3)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 3 2) (SL (DF 3)))) PF)
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,T,T,F,F,T,F,F,T] t448 = true := rfl
private def t449 : ShortTree := PF
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,T,T,F,F,T,F,F,T] t449 = true := rfl
private def t446 : ShortTree := SN (some h447) t448 t449
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,T,F,F,T,F,F,T] t446 = true := checkShortTree_node_of h447_ok t448_ok t449_ok
private def t443 : ShortTree := SN (some h444) t445 t446
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,F,F,T,F,F,T] t443 = true := checkShortTree_node_of h444_ok t445_ok t446_ok
private def t440 : ShortTree := SN (some h441) t442 t443
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,F,T,F,F,T] t440 = true := checkShortTree_node_of h441_ok t442_ok t443_ok
private def t450 : ShortTree := PF
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,F,T,F,F,T] t450 = true := rfl
private def t438 : ShortTree := SN (some h439) t440 t450
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,T,F,F,T] t438 = true := checkShortTree_node_of h439_ok t440_ok t450_ok
private def t451 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 6)) (SN (some (DF 3)) (SL (DF 9)) PF) (PR 6 2))) PF) PF)) PF)
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,T,F,F,T] t451 = true := rfl
private def t436 : ShortTree := SN (some h437) t438 t451
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,F,F,T] t436 = true := checkShortTree_node_of h437_ok t438_ok t451_ok
private def t433 : ShortTree := SN (some h434) t435 t436
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,F,T] t433 = true := checkShortTree_node_of h434_ok t435_ok t436_ok
private def t452 : ShortTree := (PR 6 2)
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,F,T] t452 = true := rfl
private def t431 : ShortTree := SN (some h432) t433 t452
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [F,T] t431 = true := checkShortTree_node_of h432_ok t433_ok t452_ok
private def t453 : ShortTree := (PR 3 2)
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T,T] t453 = true := rfl
private def t429 : ShortTree := SN (some h430) t431 t453
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [T] t429 = true := checkShortTree_node_of h430_ok t431_ok t453_ok
private def t418 : ShortTree := SN none t419 t429
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_3847 2 F [] t418 = true := checkShortTree_node_of rfl t419_ok t429_ok
private theorem st_3847_ok : ∃ st mv, certSigmaS10Tbl.get 3847 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3847) (mv := MF 2 F (LD d416) t418) rfl (checkSigmaMove_freeze_of rfl d416_ok t418_ok)

private def st_3848 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0] [] [T,F,F,T,F] [T,F,F,T]),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T] [F,T]),(SF [1] [] [T,F,F,T,T] [T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] [])] 0)
private def h456 : HereWit := (DF 5)
private theorem h456_ok : checkHereWit certSigmaS10Tbl st_3848 1 [F] h456 = true := rfl
private def h458 : HereWit := (DF 3)
private theorem h458_ok : checkHereWit certSigmaS10Tbl st_3848 1 [F,F] h458 = true := rfl
private def t459 : ShortTree := PF
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_3848 1 T [F,F,F] t459 = true := rfl
private def t460 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SL (DF 3)) PF) PF)) PF) PF))) (PL 5 0)) (PL 5 0))
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_3848 1 T [F,F,T] t460 = true := rfl
private def t457 : ShortTree := SN (some h458) t459 t460
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_3848 1 T [F,F] t457 = true := checkShortTree_node_of h458_ok t459_ok t460_ok
private def t461 : ShortTree := (PL 4 0)
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_3848 1 T [F,T] t461 = true := rfl
private def t455 : ShortTree := SN (some h456) t457 t461
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_3848 1 T [F] t455 = true := checkShortTree_node_of h456_ok t457_ok t461_ok
private def t462 : ShortTree := (PL 4 0)
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_3848 1 T [T] t462 = true := rfl
private def t454 : ShortTree := SN none t455 t462
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_3848 1 T [] t454 = true := checkShortTree_node_of rfl t455_ok t462_ok
private theorem st_3848_ok : ∃ st mv, certSigmaS10Tbl.get 3848 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3848) (mv := MF 1 T (LD (BS 1 [(DL 5),(BP 1 [(DR 4),(DR 5),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 4),(DR 5),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) t454) rfl (checkSigmaMove_freeze_of rfl rfl t454_ok)

private def sl30 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 3849 sl30 = true := rfl

private def st_3850 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 1)
private def lst_3850 : SState := ⟨st_3850.frags, setBit4 st_3850.lmask 2⟩
private def d463_tl : List DesubTree := [(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d463_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3850 A0 0 T 1 d463_tl = true := rfl
private def d464 : DesubTree := (BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)])
private theorem d464_ok : checkDesubTree certSigmaS10Tbl lst_3850 (A0.setS 0 0) d464 = true := rfl
private def d463_l0 : List DesubTree := d464 :: d463_tl
private theorem d463_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3850 A0 0 T 0 d463_l0 = true := checkDesubChildren_cons_of d464_ok d463_tl_ok
private def d463 : DesubTree := BS 0 d463_l0
private theorem d463_ok : checkDesubTree certSigmaS10Tbl lst_3850 A0 d463 = true := checkDesubTree_branchS_of rfl d463_l0_ok
private def h467 : HereWit := (HS (SW 3665 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h467_ok : checkHereWit certSigmaS10Tbl st_3850 2 [F] h467 = true := rfl
private def t468 : ShortTree := (PR 7 0)
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,F] t468 = true := rfl
private def h470 : HereWit := (DF 3)
private theorem h470_ok : checkHereWit certSigmaS10Tbl st_3850 2 [T,F] h470 = true := rfl
private def h472 : HereWit := (DF 3)
private theorem h472_ok : checkHereWit certSigmaS10Tbl st_3850 2 [F,T,F] h472 = true := rfl
private def t473 : ShortTree := (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (PR 7 0)) PF)))
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,F,T,F] t473 = true := rfl
private def t474 : ShortTree := PF
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,F,T,F] t474 = true := rfl
private def t471 : ShortTree := SN (some h472) t473 t474
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,T,F] t471 = true := checkShortTree_node_of h472_ok t473_ok t474_ok
private def t475 : ShortTree := (PR 3 2)
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,T,F] t475 = true := rfl
private def t469 : ShortTree := SN (some h470) t471 t475
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,F] t469 = true := checkShortTree_node_of h470_ok t471_ok t475_ok
private def t466 : ShortTree := SN (some h467) t468 t469
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F] t466 = true := checkShortTree_node_of h467_ok t468_ok t469_ok
private def h477 : HereWit := (DF 3)
private theorem h477_ok : checkHereWit certSigmaS10Tbl st_3850 2 [T] h477 = true := rfl
private def h479 : HereWit := (DF 7)
private theorem h479_ok : checkHereWit certSigmaS10Tbl st_3850 2 [F,T] h479 = true := rfl
private def h481 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h481_ok : checkHereWit certSigmaS10Tbl st_3850 2 [F,F,T] h481 = true := rfl
private def t482 : ShortTree := PF
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,F,F,T] t482 = true := rfl
private def h484 : HereWit := (DF 7)
private theorem h484_ok : checkHereWit certSigmaS10Tbl st_3850 2 [T,F,F,T] h484 = true := rfl
private def h486 : HereWit := (DF 3)
private theorem h486_ok : checkHereWit certSigmaS10Tbl st_3850 2 [F,T,F,F,T] h486 = true := rfl
private def h488 : HereWit := (DF 9)
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_3850 2 [F,F,T,F,F,T] h488 = true := rfl
private def t489 : ShortTree := PF
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,F,F,T,F,F,T] t489 = true := rfl
private def h491 : HereWit := (DF 7)
private theorem h491_ok : checkHereWit certSigmaS10Tbl st_3850 2 [T,F,F,T,F,F,T] h491 = true := rfl
private def t492 : ShortTree := PF
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,T,F,F,T,F,F,T] t492 = true := rfl
private def h494 : HereWit := (DF 3)
private theorem h494_ok : checkHereWit certSigmaS10Tbl st_3850 2 [T,T,F,F,T,F,F,T] h494 = true := rfl
private def t495 : ShortTree := (SN (some (DF 3)) (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 3 2) (SL (DF 3)))) PF)
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,T,T,F,F,T,F,F,T] t495 = true := rfl
private def t496 : ShortTree := PF
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,T,T,F,F,T,F,F,T] t496 = true := rfl
private def t493 : ShortTree := SN (some h494) t495 t496
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,T,F,F,T,F,F,T] t493 = true := checkShortTree_node_of h494_ok t495_ok t496_ok
private def t490 : ShortTree := SN (some h491) t492 t493
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,F,F,T,F,F,T] t490 = true := checkShortTree_node_of h491_ok t492_ok t493_ok
private def t487 : ShortTree := SN (some h488) t489 t490
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,F,T,F,F,T] t487 = true := checkShortTree_node_of h488_ok t489_ok t490_ok
private def t497 : ShortTree := PF
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,F,T,F,F,T] t497 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t497
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,T,F,F,T] t485 = true := checkShortTree_node_of h486_ok t487_ok t497_ok
private def t498 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 9)) PF) (PR 7 0))) PF) PF)) PF)
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,T,F,F,T] t498 = true := rfl
private def t483 : ShortTree := SN (some h484) t485 t498
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,F,F,T] t483 = true := checkShortTree_node_of h484_ok t485_ok t498_ok
private def t480 : ShortTree := SN (some h481) t482 t483
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,F,T] t480 = true := checkShortTree_node_of h481_ok t482_ok t483_ok
private def t499 : ShortTree := (PR 7 0)
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,F,T] t499 = true := rfl
private def t478 : ShortTree := SN (some h479) t480 t499
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [F,T] t478 = true := checkShortTree_node_of h479_ok t480_ok t499_ok
private def t500 : ShortTree := (PR 3 2)
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T,T] t500 = true := rfl
private def t476 : ShortTree := SN (some h477) t478 t500
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [T] t476 = true := checkShortTree_node_of h477_ok t478_ok t500_ok
private def t465 : ShortTree := SN none t466 t476
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_3850 2 F [] t465 = true := checkShortTree_node_of rfl t466_ok t476_ok
private theorem st_3850_ok : ∃ st mv, certSigmaS10Tbl.get 3850 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3850) (mv := MF 2 F (LD d463) t465) rfl (checkSigmaMove_freeze_of rfl d463_ok t465_ok)

private def sl31 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0))),
  (MF 1 F (LD (BS 1 [(DL 5),(BP 1 [(DR 4),(DR 5),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 4),(DR 5),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 5)) (PR 4 0) (PR 5 0)) (SN (some (DF 3)) (SN (some (DF 4)) (PR 7 1) (PR 4 0)) (PR 3 2))))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 3851 sl31 = true := rfl

private def sl32 : List SigmaMove := [
  (MF 1 F (LD (BP 1 [(DR 4),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 4),(DR 5),(DR 4)])) (SN none (PR 7 1) (SN (some (DF 3)) (SN (some (DF 4)) (PR 5 0) (PR 4 0)) (PR 3 2))))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS10Tbl 3853 sl32 = true := rfl

private def st_3854 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 1)
private def lst_3854 : SState := ⟨st_3854.frags, setBit4 st_3854.lmask 2⟩
private def d501_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])]
private theorem d501_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3854 A0 0 T 9 d501_tl = true := rfl
private def d502 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d502_ok : checkDesubTree certSigmaS10Tbl lst_3854 (A0.setS 0 8) d502 = true := rfl
private def d501_l8 : List DesubTree := d502 :: d501_tl
private theorem d501_l8_ok : checkDesubChildren certSigmaS10Tbl lst_3854 A0 0 T 8 d501_l8 = true := checkDesubChildren_cons_of d502_ok d501_tl_ok
private def d503 : DesubTree := (DL 0)
private theorem d503_ok : checkDesubTree certSigmaS10Tbl lst_3854 (A0.setS 0 7) d503 = true := rfl
private def d501_l7 : List DesubTree := d503 :: d501_l8
private theorem d501_l7_ok : checkDesubChildren certSigmaS10Tbl lst_3854 A0 0 T 7 d501_l7 = true := checkDesubChildren_cons_of d503_ok d501_l8_ok
private def d504 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d504_ok : checkDesubTree certSigmaS10Tbl lst_3854 (A0.setS 0 6) d504 = true := rfl
private def d501_l6 : List DesubTree := d504 :: d501_l7
private theorem d501_l6_ok : checkDesubChildren certSigmaS10Tbl lst_3854 A0 0 T 6 d501_l6 = true := checkDesubChildren_cons_of d504_ok d501_l7_ok
private def d505 : DesubTree := (DL 0)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl lst_3854 (A0.setS 0 5) d505 = true := rfl
private def d501_l5 : List DesubTree := d505 :: d501_l6
private theorem d501_l5_ok : checkDesubChildren certSigmaS10Tbl lst_3854 A0 0 T 5 d501_l5 = true := checkDesubChildren_cons_of d505_ok d501_l6_ok
private def d506 : DesubTree := (DL 0)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl lst_3854 (A0.setS 0 4) d506 = true := rfl
private def d501_l4 : List DesubTree := d506 :: d501_l5
private theorem d501_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3854 A0 0 T 4 d501_l4 = true := checkDesubChildren_cons_of d506_ok d501_l5_ok
private def d507 : DesubTree := (DL 0)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl lst_3854 (A0.setS 0 3) d507 = true := rfl
private def d501_l3 : List DesubTree := d507 :: d501_l4
private theorem d501_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3854 A0 0 T 3 d501_l3 = true := checkDesubChildren_cons_of d507_ok d501_l4_ok
private def d508 : DesubTree := (DL 0)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl lst_3854 (A0.setS 0 2) d508 = true := rfl
private def d501_l2 : List DesubTree := d508 :: d501_l3
private theorem d501_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3854 A0 0 T 2 d501_l2 = true := checkDesubChildren_cons_of d508_ok d501_l3_ok
private def d509 : DesubTree := (DL 0)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl lst_3854 (A0.setS 0 1) d509 = true := rfl
private def d501_l1 : List DesubTree := d509 :: d501_l2
private theorem d501_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3854 A0 0 T 1 d501_l1 = true := checkDesubChildren_cons_of d509_ok d501_l2_ok
private def d510 : DesubTree := (DL 0)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl lst_3854 (A0.setS 0 0) d510 = true := rfl
private def d501_l0 : List DesubTree := d510 :: d501_l1
private theorem d501_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3854 A0 0 T 0 d501_l0 = true := checkDesubChildren_cons_of d510_ok d501_l1_ok
private def d501 : DesubTree := BS 0 d501_l0
private theorem d501_ok : checkDesubTree certSigmaS10Tbl lst_3854 A0 d501 = true := checkDesubTree_branchS_of rfl d501_l0_ok
private def t512 : ShortTree := (SN (some (DF 3)) (PR 3 2) (PR 7 0))
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [F] t512 = true := rfl
private def h514 : HereWit := (HS (SW 3706 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h514_ok : checkHereWit certSigmaS10Tbl st_3854 2 [T] h514 = true := rfl
private def h516 : HereWit := (DF 7)
private theorem h516_ok : checkHereWit certSigmaS10Tbl st_3854 2 [F,T] h516 = true := rfl
private def h518 : HereWit := (DF 3)
private theorem h518_ok : checkHereWit certSigmaS10Tbl st_3854 2 [F,F,T] h518 = true := rfl
private def t519 : ShortTree := PF
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [F,F,F,T] t519 = true := rfl
private def h521 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h521_ok : checkHereWit certSigmaS10Tbl st_3854 2 [T,F,F,T] h521 = true := rfl
private def t522 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 7)))) PF) PF))) PF)
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [F,T,F,F,T] t522 = true := rfl
private def t523 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 3 2))) PF) PF)) PF)
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [T,T,F,F,T] t523 = true := rfl
private def t520 : ShortTree := SN (some h521) t522 t523
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [T,F,F,T] t520 = true := checkShortTree_node_of h521_ok t522_ok t523_ok
private def t517 : ShortTree := SN (some h518) t519 t520
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [F,F,T] t517 = true := checkShortTree_node_of h518_ok t519_ok t520_ok
private def t524 : ShortTree := (PR 3 2)
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [T,F,T] t524 = true := rfl
private def t515 : ShortTree := SN (some h516) t517 t524
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [F,T] t515 = true := checkShortTree_node_of h516_ok t517_ok t524_ok
private def t525 : ShortTree := (PR 7 0)
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [T,T] t525 = true := rfl
private def t513 : ShortTree := SN (some h514) t515 t525
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [T] t513 = true := checkShortTree_node_of h514_ok t515_ok t525_ok
private def t511 : ShortTree := SN none t512 t513
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_3854 2 F [] t511 = true := checkShortTree_node_of rfl t512_ok t513_ok
private theorem st_3854_ok : ∃ st mv, certSigmaS10Tbl.get 3854 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3854) (mv := MF 2 F (LD d501) t511) rfl (checkSigmaMove_freeze_of rfl d501_ok t511_ok)

private def sl33 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 0 0))),
  (MF 2 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PR 6 2) (PR 7 0)) (PR 9 1)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS10Tbl 3855 sl33 = true := rfl

private def st_3857 : SState := (SS [(SF [0] [] [F,F,T] [F,F]),(SF [0,0] [[F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,F,T] [F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,F,T] [F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T]] [T] [])] 1)
private def t526 : ShortTree := (SN none (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 4 0)) PF))) (PR 4 0)) (PR 2 2)))
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_3857 1 F [] t526 = true := rfl
private theorem st_3857_ok : ∃ st mv, certSigmaS10Tbl.get 3857 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3857) (mv := MF 1 F (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t526) rfl (checkSigmaMove_freeze_of rfl rfl t526_ok)

private def sl34 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS10Tbl 3858 sl34 = true := rfl

private def st_3859 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def lst_3859 : SState := ⟨st_3859.frags, setBit4 st_3859.lmask 1⟩
private def d527_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]
private theorem d527_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3859 A0 0 F 1 d527_tl = true := rfl
private def d528 : DesubTree := (BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])
private theorem d528_ok : checkDesubTree certSigmaS10Tbl lst_3859 (A0.setP 0 0) d528 = true := rfl
private def d527_l0 : List DesubTree := d528 :: d527_tl
private theorem d527_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3859 A0 0 F 0 d527_l0 = true := checkDesubChildren_cons_of d528_ok d527_tl_ok
private def d527 : DesubTree := BP 0 d527_l0
private theorem d527_ok : checkDesubTree certSigmaS10Tbl lst_3859 A0 d527 = true := checkDesubTree_branchP_of rfl d527_l0_ok
private def h531 : HereWit := (DF 2)
private theorem h531_ok : checkHereWit certSigmaS10Tbl st_3859 1 [F] h531 = true := rfl
private def t532 : ShortTree := (PL 2 1)
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [F,F] t532 = true := rfl
private def h534 : HereWit := (DF 4)
private theorem h534_ok : checkHereWit certSigmaS10Tbl st_3859 1 [F,T] h534 = true := rfl
private def t535 : ShortTree := (PL 4 0)
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [F,T,F] t535 = true := rfl
private def h537 : HereWit := (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h537_ok : checkHereWit certSigmaS10Tbl st_3859 1 [F,T,T] h537 = true := rfl
private def t538 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF)
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [F,T,T,F] t538 = true := rfl
private def t539 : ShortTree := PF
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [F,T,T,T] t539 = true := rfl
private def t536 : ShortTree := SN (some h537) t538 t539
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [F,T,T] t536 = true := checkShortTree_node_of h537_ok t538_ok t539_ok
private def t533 : ShortTree := SN (some h534) t535 t536
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [F,T] t533 = true := checkShortTree_node_of h534_ok t535_ok t536_ok
private def t530 : ShortTree := SN (some h531) t532 t533
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [F] t530 = true := checkShortTree_node_of h531_ok t532_ok t533_ok
private def h541 : HereWit := (HS (SW 3732 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h541_ok : checkHereWit certSigmaS10Tbl st_3859 1 [T] h541 = true := rfl
private def h543 : HereWit := (DF 4)
private theorem h543_ok : checkHereWit certSigmaS10Tbl st_3859 1 [T,F] h543 = true := rfl
private def t544 : ShortTree := (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) (SN (some (DF 2)) (PL 2 1) (PL 5 1)) (PL 5 1)))
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [T,F,F] t544 = true := rfl
private def t545 : ShortTree := (PL 4 0)
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [T,F,T] t545 = true := rfl
private def t542 : ShortTree := SN (some h543) t544 t545
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [T,F] t542 = true := checkShortTree_node_of h543_ok t544_ok t545_ok
private def t546 : ShortTree := (PL 4 0)
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [T,T] t546 = true := rfl
private def t540 : ShortTree := SN (some h541) t542 t546
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [T] t540 = true := checkShortTree_node_of h541_ok t542_ok t546_ok
private def t529 : ShortTree := SN none t530 t540
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_3859 1 T [] t529 = true := checkShortTree_node_of rfl t530_ok t540_ok
private theorem st_3859_ok : ∃ st mv, certSigmaS10Tbl.get 3859 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3859) (mv := MF 1 T (LD d527) t529) rfl (checkSigmaMove_freeze_of rfl d527_ok t529_ok)

private def sl35 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 6)) (PL 6 1) (PL 7 1))) (PL 4 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS10Tbl 3860 sl35 = true := rfl

private def sl36 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS10Tbl 3863 sl36 = true := rfl

private def st_3864 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [F,T] [F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def lst_3864 : SState := ⟨st_3864.frags, setBit4 st_3864.lmask 1⟩
private def d547_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d547_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3864 A0 0 F 3 d547_tl = true := rfl
private def d548_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 4 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d548_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3864 (A0.setP 0 2) 1 T 5 d548_tl = true := rfl
private def d549 : DesubTree := (BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 4 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d549_ok : checkDesubTree certSigmaS10Tbl lst_3864 ((A0.setP 0 2).setS 1 4) d549 = true := rfl
private def d548_l4 : List DesubTree := d549 :: d548_tl
private theorem d548_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3864 (A0.setP 0 2) 1 T 4 d548_l4 = true := checkDesubChildren_cons_of d549_ok d548_tl_ok
private def d550 : DesubTree := (DG 2 0)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl lst_3864 ((A0.setP 0 2).setS 1 3) d550 = true := rfl
private def d548_l3 : List DesubTree := d550 :: d548_l4
private theorem d548_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3864 (A0.setP 0 2) 1 T 3 d548_l3 = true := checkDesubChildren_cons_of d550_ok d548_l4_ok
private def d551 : DesubTree := (DG 2 0)
private theorem d551_ok : checkDesubTree certSigmaS10Tbl lst_3864 ((A0.setP 0 2).setS 1 2) d551 = true := rfl
private def d548_l2 : List DesubTree := d551 :: d548_l3
private theorem d548_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3864 (A0.setP 0 2) 1 T 2 d548_l2 = true := checkDesubChildren_cons_of d551_ok d548_l3_ok
private def d552 : DesubTree := (DG 2 0)
private theorem d552_ok : checkDesubTree certSigmaS10Tbl lst_3864 ((A0.setP 0 2).setS 1 1) d552 = true := rfl
private def d548_l1 : List DesubTree := d552 :: d548_l2
private theorem d548_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3864 (A0.setP 0 2) 1 T 1 d548_l1 = true := checkDesubChildren_cons_of d552_ok d548_l2_ok
private def d553 : DesubTree := (DG 2 0)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl lst_3864 ((A0.setP 0 2).setS 1 0) d553 = true := rfl
private def d548_l0 : List DesubTree := d553 :: d548_l1
private theorem d548_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3864 (A0.setP 0 2) 1 T 0 d548_l0 = true := checkDesubChildren_cons_of d553_ok d548_l1_ok
private def d548 : DesubTree := BS 1 d548_l0
private theorem d548_ok : checkDesubTree certSigmaS10Tbl lst_3864 (A0.setP 0 2) d548 = true := checkDesubTree_branchS_of rfl d548_l0_ok
private def d547_l2 : List DesubTree := d548 :: d547_tl
private theorem d547_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3864 A0 0 F 2 d547_l2 = true := checkDesubChildren_cons_of d548_ok d547_tl_ok
private def d554 : DesubTree := (DR 0)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl lst_3864 (A0.setP 0 1) d554 = true := rfl
private def d547_l1 : List DesubTree := d554 :: d547_l2
private theorem d547_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3864 A0 0 F 1 d547_l1 = true := checkDesubChildren_cons_of d554_ok d547_l2_ok
private def d555 : DesubTree := (DR 0)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl lst_3864 (A0.setP 0 0) d555 = true := rfl
private def d547_l0 : List DesubTree := d555 :: d547_l1
private theorem d547_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3864 A0 0 F 0 d547_l0 = true := checkDesubChildren_cons_of d555_ok d547_l1_ok
private def d547 : DesubTree := BP 0 d547_l0
private theorem d547_ok : checkDesubTree certSigmaS10Tbl lst_3864 A0 d547 = true := checkDesubTree_branchP_of rfl d547_l0_ok
private def t557 : ShortTree := (PL 4 1)
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [F] t557 = true := rfl
private def h559 : HereWit := (DF 2)
private theorem h559_ok : checkHereWit certSigmaS10Tbl st_3864 1 [T] h559 = true := rfl
private def h561 : HereWit := (DF 2)
private theorem h561_ok : checkHereWit certSigmaS10Tbl st_3864 1 [T,F] h561 = true := rfl
private def h563 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h563_ok : checkHereWit certSigmaS10Tbl st_3864 1 [T,F,F] h563 = true := rfl
private def t564 : ShortTree := PF
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [T,F,F,F] t564 = true := rfl
private def h566 : HereWit := (DF 4)
private theorem h566_ok : checkHereWit certSigmaS10Tbl st_3864 1 [T,F,F,T] h566 = true := rfl
private def t567 : ShortTree := (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [T,F,F,T,F] t567 = true := rfl
private def t568 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 3),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 4)) (SL (DF 4)) (PL 5 2))) PF) PF)) PF) PF)
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [T,F,F,T,T] t568 = true := rfl
private def t565 : ShortTree := SN (some h566) t567 t568
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [T,F,F,T] t565 = true := checkShortTree_node_of h566_ok t567_ok t568_ok
private def t562 : ShortTree := SN (some h563) t564 t565
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [T,F,F] t562 = true := checkShortTree_node_of h563_ok t564_ok t565_ok
private def t569 : ShortTree := (PL 2 1)
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [T,F,T] t569 = true := rfl
private def t560 : ShortTree := SN (some h561) t562 t569
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [T,F] t560 = true := checkShortTree_node_of h561_ok t562_ok t569_ok
private def t570 : ShortTree := (PL 2 1)
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [T,T] t570 = true := rfl
private def t558 : ShortTree := SN (some h559) t560 t570
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [T] t558 = true := checkShortTree_node_of h559_ok t560_ok t570_ok
private def t556 : ShortTree := SN none t557 t558
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_3864 1 T [] t556 = true := checkShortTree_node_of rfl t557_ok t558_ok
private theorem st_3864_ok : ∃ st mv, certSigmaS10Tbl.get 3864 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3864) (mv := MF 1 T (LD d547) t556) rfl (checkSigmaMove_freeze_of rfl d547_ok t556_ok)

private def sl37 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS10Tbl 3865 sl37 = true := rfl

private def sl38 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS10Tbl 3866 sl38 = true := rfl

private def sl39 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 1 F (LD (BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4)])) (SN none (PR 6 1) (PR 4 0)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS10Tbl 3868 sl39 = true := rfl

private def st_3870 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [T,F,T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 1)
private def t572 : ShortTree := (PL 5 1)
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [F] t572 = true := rfl
private def h574 : HereWit := (DF 2)
private theorem h574_ok : checkHereWit certSigmaS10Tbl st_3870 1 [T] h574 = true := rfl
private def h576 : HereWit := (DF 2)
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_3870 1 [T,F] h576 = true := rfl
private def h578 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h578_ok : checkHereWit certSigmaS10Tbl st_3870 1 [T,F,F] h578 = true := rfl
private def t579 : ShortTree := PF
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T,F,F,F] t579 = true := rfl
private def h581 : HereWit := (DF 4)
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_3870 1 [T,F,F,T] h581 = true := rfl
private def t582 : ShortTree := (SN (some (DF 4)) (PL 5 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T,F,F,T,F] t582 = true := rfl
private def h584 : HereWit := (DF 2)
private theorem h584_ok : checkHereWit certSigmaS10Tbl st_3870 1 [T,F,F,T,T] h584 = true := rfl
private def t585 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF)
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T,F,F,T,T,F] t585 = true := rfl
private def t586 : ShortTree := PF
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T,F,F,T,T,T] t586 = true := rfl
private def t583 : ShortTree := SN (some h584) t585 t586
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T,F,F,T,T] t583 = true := checkShortTree_node_of h584_ok t585_ok t586_ok
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T,F,F,T] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T,F,F] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def t587 : ShortTree := (PL 2 1)
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T,F,T] t587 = true := rfl
private def t575 : ShortTree := SN (some h576) t577 t587
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T,F] t575 = true := checkShortTree_node_of h576_ok t577_ok t587_ok
private def t588 : ShortTree := (PL 2 1)
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T,T] t588 = true := rfl
private def t573 : ShortTree := SN (some h574) t575 t588
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [T] t573 = true := checkShortTree_node_of h574_ok t575_ok t588_ok
private def t571 : ShortTree := SN none t572 t573
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_3870 1 T [] t571 = true := checkShortTree_node_of rfl t572_ok t573_ok
private theorem st_3870_ok : ∃ st mv, certSigmaS10Tbl.get 3870 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3870) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t571) rfl (checkSigmaMove_freeze_of rfl rfl t571_ok)

private def sl40 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 1),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 2 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 1) (PL 1 0)) (PL 1 0))) (PL 0 0)) (PL 0 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS10Tbl 3871 sl40 = true := rfl

private def st_3873 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F]] [] [F])] 1)
private def lst_3873 : SState := ⟨st_3873.frags, setBit4 st_3873.lmask 1⟩
private def d589_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]
private theorem d589_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3873 A0 0 F 2 d589_tl = true := rfl
private def d590 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])
private theorem d590_ok : checkDesubTree certSigmaS10Tbl lst_3873 (A0.setP 0 1) d590 = true := rfl
private def d589_l1 : List DesubTree := d590 :: d589_tl
private theorem d589_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3873 A0 0 F 1 d589_l1 = true := checkDesubChildren_cons_of d590_ok d589_tl_ok
private def d591 : DesubTree := (DR 0)
private theorem d591_ok : checkDesubTree certSigmaS10Tbl lst_3873 (A0.setP 0 0) d591 = true := rfl
private def d589_l0 : List DesubTree := d591 :: d589_l1
private theorem d589_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3873 A0 0 F 0 d589_l0 = true := checkDesubChildren_cons_of d591_ok d589_l1_ok
private def d589 : DesubTree := BP 0 d589_l0
private theorem d589_ok : checkDesubTree certSigmaS10Tbl lst_3873 A0 d589 = true := checkDesubTree_branchP_of rfl d589_l0_ok
private def h594 : HereWit := (DF 2)
private theorem h594_ok : checkHereWit certSigmaS10Tbl st_3873 1 [F] h594 = true := rfl
private def t595 : ShortTree := (PR 2 2)
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,F] t595 = true := rfl
private def h597 : HereWit := (DF 4)
private theorem h597_ok : checkHereWit certSigmaS10Tbl st_3873 1 [T,F] h597 = true := rfl
private def h599 : HereWit := (DF 5)
private theorem h599_ok : checkHereWit certSigmaS10Tbl st_3873 1 [F,T,F] h599 = true := rfl
private def h601 : HereWit := (DF 2)
private theorem h601_ok : checkHereWit certSigmaS10Tbl st_3873 1 [F,F,T,F] h601 = true := rfl
private def t602 : ShortTree := PF
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,F,F,T,F] t602 = true := rfl
private def h604 : HereWit := (DF 2)
private theorem h604_ok : checkHereWit certSigmaS10Tbl st_3873 1 [T,F,F,T,F] h604 = true := rfl
private def t605 : ShortTree := (PR 2 2)
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,T,F,F,T,F] t605 = true := rfl
private def h607 : HereWit := (DF 4)
private theorem h607_ok : checkHereWit certSigmaS10Tbl st_3873 1 [T,T,F,F,T,F] h607 = true := rfl
private def h609 : HereWit := (DF 5)
private theorem h609_ok : checkHereWit certSigmaS10Tbl st_3873 1 [F,T,T,F,F,T,F] h609 = true := rfl
private def h611 : HereWit := (DF 2)
private theorem h611_ok : checkHereWit certSigmaS10Tbl st_3873 1 [F,F,T,T,F,F,T,F] h611 = true := rfl
private def t612 : ShortTree := PF
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,F,F,T,T,F,F,T,F] t612 = true := rfl
private def h614 : HereWit := (DF 4)
private theorem h614_ok : checkHereWit certSigmaS10Tbl st_3873 1 [T,F,F,T,T,F,F,T,F] h614 = true := rfl
private def t615 : ShortTree := (SN (some (DF 5)) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,T,F,F,T,T,F,F,T,F] t615 = true := rfl
private def t616 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))) (SN (some (DF 2)) PF (SL (DF 4))) PF)
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,T,F,F,T,T,F,F,T,F] t616 = true := rfl
private def t613 : ShortTree := SN (some h614) t615 t616
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,F,F,T,T,F,F,T,F] t613 = true := checkShortTree_node_of h614_ok t615_ok t616_ok
private def t610 : ShortTree := SN (some h611) t612 t613
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,F,T,T,F,F,T,F] t610 = true := checkShortTree_node_of h611_ok t612_ok t613_ok
private def t617 : ShortTree := (PR 2 2)
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,F,T,T,F,F,T,F] t617 = true := rfl
private def t608 : ShortTree := SN (some h609) t610 t617
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,T,T,F,F,T,F] t608 = true := checkShortTree_node_of h609_ok t610_ok t617_ok
private def t618 : ShortTree := PF
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,T,T,F,F,T,F] t618 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t618
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,T,F,F,T,F] t606 = true := checkShortTree_node_of h607_ok t608_ok t618_ok
private def t603 : ShortTree := SN (some h604) t605 t606
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,F,F,T,F] t603 = true := checkShortTree_node_of h604_ok t605_ok t606_ok
private def t600 : ShortTree := SN (some h601) t602 t603
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,F,T,F] t600 = true := checkShortTree_node_of h601_ok t602_ok t603_ok
private def t619 : ShortTree := PF
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,F,T,F] t619 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t619
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,T,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t619_ok
private def h621 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))
private theorem h621_ok : checkHereWit certSigmaS10Tbl st_3873 1 [T,T,F] h621 = true := rfl
private def h623 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_3873 1 [F,T,T,F] h623 = true := rfl
private def h625 : HereWit := (DF 2)
private theorem h625_ok : checkHereWit certSigmaS10Tbl st_3873 1 [F,F,T,T,F] h625 = true := rfl
private def t626 : ShortTree := PF
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,F,F,T,T,F] t626 = true := rfl
private def h628 : HereWit := (DF 4)
private theorem h628_ok : checkHereWit certSigmaS10Tbl st_3873 1 [T,F,F,T,T,F] h628 = true := rfl
private def t629 : ShortTree := (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SL (DF 2)) PF) PF))) PF)
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,T,F,F,T,T,F] t629 = true := rfl
private def h631 : HereWit := (DF 5)
private theorem h631_ok : checkHereWit certSigmaS10Tbl st_3873 1 [T,T,F,F,T,T,F] h631 = true := rfl
private def h633 : HereWit := (DF 2)
private theorem h633_ok : checkHereWit certSigmaS10Tbl st_3873 1 [F,T,T,F,F,T,T,F] h633 = true := rfl
private def t634 : ShortTree := PF
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,F,T,T,F,F,T,T,F] t634 = true := rfl
private def t635 : ShortTree := (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)
private theorem t635_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,F,T,T,F,F,T,T,F] t635 = true := rfl
private def t632 : ShortTree := SN (some h633) t634 t635
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,T,T,F,F,T,T,F] t632 = true := checkShortTree_node_of h633_ok t634_ok t635_ok
private def t636 : ShortTree := PF
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,T,T,F,F,T,T,F] t636 = true := rfl
private def t630 : ShortTree := SN (some h631) t632 t636
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,T,F,F,T,T,F] t630 = true := checkShortTree_node_of h631_ok t632_ok t636_ok
private def t627 : ShortTree := SN (some h628) t629 t630
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,F,F,T,T,F] t627 = true := checkShortTree_node_of h628_ok t629_ok t630_ok
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,F,T,T,F] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def t637 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (PR 4 0))) PF) PF)
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,F,T,T,F] t637 = true := rfl
private def t622 : ShortTree := SN (some h623) t624 t637
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F,T,T,F] t622 = true := checkShortTree_node_of h623_ok t624_ok t637_ok
private def t638 : ShortTree := PF
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,T,T,F] t638 = true := rfl
private def t620 : ShortTree := SN (some h621) t622 t638
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,T,F] t620 = true := checkShortTree_node_of h621_ok t622_ok t638_ok
private def t596 : ShortTree := SN (some h597) t598 t620
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T,F] t596 = true := checkShortTree_node_of h597_ok t598_ok t620_ok
private def t593 : ShortTree := SN (some h594) t595 t596
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [F] t593 = true := checkShortTree_node_of h594_ok t595_ok t596_ok
private def t639 : ShortTree := (PR 4 0)
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [T] t639 = true := rfl
private def t592 : ShortTree := SN none t593 t639
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_3873 1 F [] t592 = true := checkShortTree_node_of rfl t593_ok t639_ok
private theorem st_3873_ok : ∃ st mv, certSigmaS10Tbl.get 3873 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3873) (mv := MF 1 F (LD d589) t592) rfl (checkSigmaMove_freeze_of rfl d589_ok t592_ok)

private def sl41 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS10Tbl 3874 sl41 = true := rfl

private def sl42 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl42_ok : checkSigmaMoveSlice certSigmaS10Tbl 3876 sl42 = true := rfl

private def st_3879 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_3879 : SState := ⟨st_3879.frags, setBit4 st_3879.lmask 1⟩
private def d640_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 5 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]
private theorem d640_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3879 A0 0 F 4 d640_tl = true := rfl
private def d641 : DesubTree := (DR 0)
private theorem d641_ok : checkDesubTree certSigmaS10Tbl lst_3879 (A0.setP 0 3) d641 = true := rfl
private def d640_l3 : List DesubTree := d641 :: d640_tl
private theorem d640_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3879 A0 0 F 3 d640_l3 = true := checkDesubChildren_cons_of d641_ok d640_tl_ok
private def d642 : DesubTree := (DR 0)
private theorem d642_ok : checkDesubTree certSigmaS10Tbl lst_3879 (A0.setP 0 2) d642 = true := rfl
private def d640_l2 : List DesubTree := d642 :: d640_l3
private theorem d640_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3879 A0 0 F 2 d640_l2 = true := checkDesubChildren_cons_of d642_ok d640_l3_ok
private def d643_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 5 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 5 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])]
private theorem d643_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3879 (A0.setP 0 1) 1 T 6 d643_tl = true := rfl
private def d644 : DesubTree := (DG 2 0)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl lst_3879 ((A0.setP 0 1).setS 1 5) d644 = true := rfl
private def d643_l5 : List DesubTree := d644 :: d643_tl
private theorem d643_l5_ok : checkDesubChildren certSigmaS10Tbl lst_3879 (A0.setP 0 1) 1 T 5 d643_l5 = true := checkDesubChildren_cons_of d644_ok d643_tl_ok
private def d645 : DesubTree := (DG 2 0)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl lst_3879 ((A0.setP 0 1).setS 1 4) d645 = true := rfl
private def d643_l4 : List DesubTree := d645 :: d643_l5
private theorem d643_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3879 (A0.setP 0 1) 1 T 4 d643_l4 = true := checkDesubChildren_cons_of d645_ok d643_l5_ok
private def d646 : DesubTree := (DG 2 0)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl lst_3879 ((A0.setP 0 1).setS 1 3) d646 = true := rfl
private def d643_l3 : List DesubTree := d646 :: d643_l4
private theorem d643_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3879 (A0.setP 0 1) 1 T 3 d643_l3 = true := checkDesubChildren_cons_of d646_ok d643_l4_ok
private def d647 : DesubTree := (DG 2 0)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl lst_3879 ((A0.setP 0 1).setS 1 2) d647 = true := rfl
private def d643_l2 : List DesubTree := d647 :: d643_l3
private theorem d643_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3879 (A0.setP 0 1) 1 T 2 d643_l2 = true := checkDesubChildren_cons_of d647_ok d643_l3_ok
private def d648 : DesubTree := (DG 2 0)
private theorem d648_ok : checkDesubTree certSigmaS10Tbl lst_3879 ((A0.setP 0 1).setS 1 1) d648 = true := rfl
private def d643_l1 : List DesubTree := d648 :: d643_l2
private theorem d643_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3879 (A0.setP 0 1) 1 T 1 d643_l1 = true := checkDesubChildren_cons_of d648_ok d643_l2_ok
private def d649 : DesubTree := (DG 2 0)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl lst_3879 ((A0.setP 0 1).setS 1 0) d649 = true := rfl
private def d643_l0 : List DesubTree := d649 :: d643_l1
private theorem d643_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3879 (A0.setP 0 1) 1 T 0 d643_l0 = true := checkDesubChildren_cons_of d649_ok d643_l1_ok
private def d643 : DesubTree := BS 1 d643_l0
private theorem d643_ok : checkDesubTree certSigmaS10Tbl lst_3879 (A0.setP 0 1) d643 = true := checkDesubTree_branchS_of rfl d643_l0_ok
private def d640_l1 : List DesubTree := d643 :: d640_l2
private theorem d640_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3879 A0 0 F 1 d640_l1 = true := checkDesubChildren_cons_of d643_ok d640_l2_ok
private def d650 : DesubTree := (DR 0)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl lst_3879 (A0.setP 0 0) d650 = true := rfl
private def d640_l0 : List DesubTree := d650 :: d640_l1
private theorem d640_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3879 A0 0 F 0 d640_l0 = true := checkDesubChildren_cons_of d650_ok d640_l1_ok
private def d640 : DesubTree := BP 0 d640_l0
private theorem d640_ok : checkDesubTree certSigmaS10Tbl lst_3879 A0 d640 = true := checkDesubTree_branchP_of rfl d640_l0_ok
private def t651 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 5)) (PL 6 2) (SN (some (DF 5)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 4),(DL 4),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 5)) (PL 5 1) (PL 6 2)))
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_3879 1 T [] t651 = true := rfl
private theorem st_3879_ok : ∃ st mv, certSigmaS10Tbl.get 3879 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3879) (mv := MF 1 T (LD d640) t651) rfl (checkSigmaMove_freeze_of rfl d640_ok t651_ok)

private def sl43 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl43_ok : checkSigmaMoveSlice certSigmaS10Tbl 3880 sl43 = true := rfl

private def st_3881 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F] [F,T,F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F]] [] [F])] 1)
private def lst_3881 : SState := ⟨st_3881.frags, setBit4 st_3881.lmask 1⟩
private def d652_tl : List DesubTree := [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d652_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3881 A0 0 F 4 d652_tl = true := rfl
private def d653 : DesubTree := (DR 0)
private theorem d653_ok : checkDesubTree certSigmaS10Tbl lst_3881 (A0.setP 0 3) d653 = true := rfl
private def d652_l3 : List DesubTree := d653 :: d652_tl
private theorem d652_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3881 A0 0 F 3 d652_l3 = true := checkDesubChildren_cons_of d653_ok d652_tl_ok
private def d654_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d654_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3881 (A0.setP 0 2) 1 T 5 d654_tl = true := rfl
private def d655 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d655_ok : checkDesubTree certSigmaS10Tbl lst_3881 ((A0.setP 0 2).setS 1 4) d655 = true := rfl
private def d654_l4 : List DesubTree := d655 :: d654_tl
private theorem d654_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3881 (A0.setP 0 2) 1 T 4 d654_l4 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d656 : DesubTree := (DG 2 0)
private theorem d656_ok : checkDesubTree certSigmaS10Tbl lst_3881 ((A0.setP 0 2).setS 1 3) d656 = true := rfl
private def d654_l3 : List DesubTree := d656 :: d654_l4
private theorem d654_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3881 (A0.setP 0 2) 1 T 3 d654_l3 = true := checkDesubChildren_cons_of d656_ok d654_l4_ok
private def d657 : DesubTree := (DG 2 0)
private theorem d657_ok : checkDesubTree certSigmaS10Tbl lst_3881 ((A0.setP 0 2).setS 1 2) d657 = true := rfl
private def d654_l2 : List DesubTree := d657 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3881 (A0.setP 0 2) 1 T 2 d654_l2 = true := checkDesubChildren_cons_of d657_ok d654_l3_ok
private def d658 : DesubTree := (DG 2 0)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl lst_3881 ((A0.setP 0 2).setS 1 1) d658 = true := rfl
private def d654_l1 : List DesubTree := d658 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3881 (A0.setP 0 2) 1 T 1 d654_l1 = true := checkDesubChildren_cons_of d658_ok d654_l2_ok
private def d659 : DesubTree := (DG 2 0)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl lst_3881 ((A0.setP 0 2).setS 1 0) d659 = true := rfl
private def d654_l0 : List DesubTree := d659 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3881 (A0.setP 0 2) 1 T 0 d654_l0 = true := checkDesubChildren_cons_of d659_ok d654_l1_ok
private def d654 : DesubTree := BS 1 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS10Tbl lst_3881 (A0.setP 0 2) d654 = true := checkDesubTree_branchS_of rfl d654_l0_ok
private def d652_l2 : List DesubTree := d654 :: d652_l3
private theorem d652_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3881 A0 0 F 2 d652_l2 = true := checkDesubChildren_cons_of d654_ok d652_l3_ok
private def d660 : DesubTree := (DR 0)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl lst_3881 (A0.setP 0 1) d660 = true := rfl
private def d652_l1 : List DesubTree := d660 :: d652_l2
private theorem d652_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3881 A0 0 F 1 d652_l1 = true := checkDesubChildren_cons_of d660_ok d652_l2_ok
private def d661 : DesubTree := (DR 0)
private theorem d661_ok : checkDesubTree certSigmaS10Tbl lst_3881 (A0.setP 0 0) d661 = true := rfl
private def d652_l0 : List DesubTree := d661 :: d652_l1
private theorem d652_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3881 A0 0 F 0 d652_l0 = true := checkDesubChildren_cons_of d661_ok d652_l1_ok
private def d652 : DesubTree := BP 0 d652_l0
private theorem d652_ok : checkDesubTree certSigmaS10Tbl lst_3881 A0 d652 = true := checkDesubTree_branchP_of rfl d652_l0_ok
private def t662 : ShortTree := (SN none (SN (some (HS (SW 3780 2 0 0 0 [4,5,7,8,6,3,0,2,1]))) (PL 4 1) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 1)) (PL 4 1))) PF) PF))) (PL 4 1))
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_3881 1 T [] t662 = true := rfl
private theorem st_3881_ok : ∃ st mv, certSigmaS10Tbl.get 3881 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3881) (mv := MF 1 T (LD d652) t662) rfl (checkSigmaMove_freeze_of rfl d652_ok t662_ok)

private def st_3882 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_3882 : SState := ⟨st_3882.frags, setBit4 st_3882.lmask 1⟩
private def d663_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]
private theorem d663_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3882 A0 0 F 4 d663_tl = true := rfl
private def d664 : DesubTree := (DR 0)
private theorem d664_ok : checkDesubTree certSigmaS10Tbl lst_3882 (A0.setP 0 3) d664 = true := rfl
private def d663_l3 : List DesubTree := d664 :: d663_tl
private theorem d663_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3882 A0 0 F 3 d663_l3 = true := checkDesubChildren_cons_of d664_ok d663_tl_ok
private def d665 : DesubTree := (DR 0)
private theorem d665_ok : checkDesubTree certSigmaS10Tbl lst_3882 (A0.setP 0 2) d665 = true := rfl
private def d663_l2 : List DesubTree := d665 :: d663_l3
private theorem d663_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3882 A0 0 F 2 d663_l2 = true := checkDesubChildren_cons_of d665_ok d663_l3_ok
private def d666_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 4 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 4 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])]
private theorem d666_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3882 (A0.setP 0 1) 1 T 6 d666_tl = true := rfl
private def d667 : DesubTree := (DG 2 0)
private theorem d667_ok : checkDesubTree certSigmaS10Tbl lst_3882 ((A0.setP 0 1).setS 1 5) d667 = true := rfl
private def d666_l5 : List DesubTree := d667 :: d666_tl
private theorem d666_l5_ok : checkDesubChildren certSigmaS10Tbl lst_3882 (A0.setP 0 1) 1 T 5 d666_l5 = true := checkDesubChildren_cons_of d667_ok d666_tl_ok
private def d668 : DesubTree := (DG 2 0)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl lst_3882 ((A0.setP 0 1).setS 1 4) d668 = true := rfl
private def d666_l4 : List DesubTree := d668 :: d666_l5
private theorem d666_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3882 (A0.setP 0 1) 1 T 4 d666_l4 = true := checkDesubChildren_cons_of d668_ok d666_l5_ok
private def d669 : DesubTree := (DG 2 0)
private theorem d669_ok : checkDesubTree certSigmaS10Tbl lst_3882 ((A0.setP 0 1).setS 1 3) d669 = true := rfl
private def d666_l3 : List DesubTree := d669 :: d666_l4
private theorem d666_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3882 (A0.setP 0 1) 1 T 3 d666_l3 = true := checkDesubChildren_cons_of d669_ok d666_l4_ok
private def d670 : DesubTree := (DG 2 0)
private theorem d670_ok : checkDesubTree certSigmaS10Tbl lst_3882 ((A0.setP 0 1).setS 1 2) d670 = true := rfl
private def d666_l2 : List DesubTree := d670 :: d666_l3
private theorem d666_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3882 (A0.setP 0 1) 1 T 2 d666_l2 = true := checkDesubChildren_cons_of d670_ok d666_l3_ok
private def d671 : DesubTree := (DG 2 0)
private theorem d671_ok : checkDesubTree certSigmaS10Tbl lst_3882 ((A0.setP 0 1).setS 1 1) d671 = true := rfl
private def d666_l1 : List DesubTree := d671 :: d666_l2
private theorem d666_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3882 (A0.setP 0 1) 1 T 1 d666_l1 = true := checkDesubChildren_cons_of d671_ok d666_l2_ok
private def d672 : DesubTree := (DG 2 0)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl lst_3882 ((A0.setP 0 1).setS 1 0) d672 = true := rfl
private def d666_l0 : List DesubTree := d672 :: d666_l1
private theorem d666_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3882 (A0.setP 0 1) 1 T 0 d666_l0 = true := checkDesubChildren_cons_of d672_ok d666_l1_ok
private def d666 : DesubTree := BS 1 d666_l0
private theorem d666_ok : checkDesubTree certSigmaS10Tbl lst_3882 (A0.setP 0 1) d666 = true := checkDesubTree_branchS_of rfl d666_l0_ok
private def d663_l1 : List DesubTree := d666 :: d663_l2
private theorem d663_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3882 A0 0 F 1 d663_l1 = true := checkDesubChildren_cons_of d666_ok d663_l2_ok
private def d673 : DesubTree := (DR 0)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl lst_3882 (A0.setP 0 0) d673 = true := rfl
private def d663_l0 : List DesubTree := d673 :: d663_l1
private theorem d663_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3882 A0 0 F 0 d663_l0 = true := checkDesubChildren_cons_of d673_ok d663_l1_ok
private def d663 : DesubTree := BP 0 d663_l0
private theorem d663_ok : checkDesubTree certSigmaS10Tbl lst_3882 A0 d663 = true := checkDesubTree_branchP_of rfl d663_l0_ok
private def t674 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 5 2) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 5 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (PL 4 1) (PL 5 2)))
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_3882 1 T [] t674 = true := rfl
private theorem st_3882_ok : ∃ st mv, certSigmaS10Tbl.get 3882 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3882) (mv := MF 1 T (LD d663) t674) rfl (checkSigmaMove_freeze_of rfl d663_ok t674_ok)

private def sl44 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl44_ok : checkSigmaMoveSlice certSigmaS10Tbl 3883 sl44 = true := rfl

private def st_3884 : SState := (SS [(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_3884 : SState := ⟨st_3884.frags, setBit4 st_3884.lmask 2⟩
private def d675_tl : List DesubTree := [(BS 0 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DL 6),(DL 6),(DG 9 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(DL 6),(DG 9 0),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d675_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3884 A0 2 F 4 d675_tl = true := rfl
private def d676 : DesubTree := (DR 6)
private theorem d676_ok : checkDesubTree certSigmaS10Tbl lst_3884 (A0.setP 2 3) d676 = true := rfl
private def d675_l3 : List DesubTree := d676 :: d675_tl
private theorem d675_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3884 A0 2 F 3 d675_l3 = true := checkDesubChildren_cons_of d676_ok d675_tl_ok
private def d677_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 2 [(DL 6),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 9 0),(DL 6),(DG 9 0),(DL 6),(DL 6),(DL 6),(DG 9 0),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d677_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3884 (A0.setP 2 2) 0 T 5 d677_tl = true := rfl
private def d678 : DesubTree := (BS 2 [(DL 6),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 9 0),(DL 6),(DG 9 0),(DL 6),(DL 6),(DL 6),(DG 9 0),(DL 6)])
private theorem d678_ok : checkDesubTree certSigmaS10Tbl lst_3884 ((A0.setP 2 2).setS 0 4) d678 = true := rfl
private def d677_l4 : List DesubTree := d678 :: d677_tl
private theorem d677_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3884 (A0.setP 2 2) 0 T 4 d677_l4 = true := checkDesubChildren_cons_of d678_ok d677_tl_ok
private def d679 : DesubTree := (DG 2 1)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl lst_3884 ((A0.setP 2 2).setS 0 3) d679 = true := rfl
private def d677_l3 : List DesubTree := d679 :: d677_l4
private theorem d677_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3884 (A0.setP 2 2) 0 T 3 d677_l3 = true := checkDesubChildren_cons_of d679_ok d677_l4_ok
private def d680 : DesubTree := (DG 2 1)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl lst_3884 ((A0.setP 2 2).setS 0 2) d680 = true := rfl
private def d677_l2 : List DesubTree := d680 :: d677_l3
private theorem d677_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3884 (A0.setP 2 2) 0 T 2 d677_l2 = true := checkDesubChildren_cons_of d680_ok d677_l3_ok
private def d681 : DesubTree := (DG 2 1)
private theorem d681_ok : checkDesubTree certSigmaS10Tbl lst_3884 ((A0.setP 2 2).setS 0 1) d681 = true := rfl
private def d677_l1 : List DesubTree := d681 :: d677_l2
private theorem d677_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3884 (A0.setP 2 2) 0 T 1 d677_l1 = true := checkDesubChildren_cons_of d681_ok d677_l2_ok
private def d682 : DesubTree := (DG 2 1)
private theorem d682_ok : checkDesubTree certSigmaS10Tbl lst_3884 ((A0.setP 2 2).setS 0 0) d682 = true := rfl
private def d677_l0 : List DesubTree := d682 :: d677_l1
private theorem d677_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3884 (A0.setP 2 2) 0 T 0 d677_l0 = true := checkDesubChildren_cons_of d682_ok d677_l1_ok
private def d677 : DesubTree := BS 0 d677_l0
private theorem d677_ok : checkDesubTree certSigmaS10Tbl lst_3884 (A0.setP 2 2) d677 = true := checkDesubTree_branchS_of rfl d677_l0_ok
private def d675_l2 : List DesubTree := d677 :: d675_l3
private theorem d675_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3884 A0 2 F 2 d675_l2 = true := checkDesubChildren_cons_of d677_ok d675_l3_ok
private def d683 : DesubTree := (DR 6)
private theorem d683_ok : checkDesubTree certSigmaS10Tbl lst_3884 (A0.setP 2 1) d683 = true := rfl
private def d675_l1 : List DesubTree := d683 :: d675_l2
private theorem d675_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3884 A0 2 F 1 d675_l1 = true := checkDesubChildren_cons_of d683_ok d675_l2_ok
private def d684 : DesubTree := (DR 6)
private theorem d684_ok : checkDesubTree certSigmaS10Tbl lst_3884 (A0.setP 2 0) d684 = true := rfl
private def d675_l0 : List DesubTree := d684 :: d675_l1
private theorem d675_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3884 A0 2 F 0 d675_l0 = true := checkDesubChildren_cons_of d684_ok d675_l1_ok
private def d675 : DesubTree := BP 2 d675_l0
private theorem d675_ok : checkDesubTree certSigmaS10Tbl lst_3884 A0 d675 = true := checkDesubTree_branchP_of rfl d675_l0_ok
private def t685 : ShortTree := (SN none (SN (some (HS (SW 3776 1 0 0 0 [7,3,5,4,6,1,2,0]))) (PL 6 0) (SN (some (DF 6)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 2 1) (PL 6 0)) (PL 6 0))) PF) PF))) (PL 9 1))
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_3884 2 T [] t685 = true := rfl
private theorem st_3884_ok : ∃ st mv, certSigmaS10Tbl.get 3884 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3884) (mv := MF 2 T (LD d675) t685) rfl (checkSigmaMove_freeze_of rfl d675_ok t685_ok)

private def st_3885 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_3885 : SState := ⟨st_3885.frags, setBit4 st_3885.lmask 2⟩
private def d686_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d686_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3885 A0 0 F 3 d686_tl = true := rfl
private def d687 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d687_ok : checkDesubTree certSigmaS10Tbl lst_3885 (A0.setP 0 2) d687 = true := rfl
private def d686_l2 : List DesubTree := d687 :: d686_tl
private theorem d686_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3885 A0 0 F 2 d686_l2 = true := checkDesubChildren_cons_of d687_ok d686_tl_ok
private def d688 : DesubTree := (DR 0)
private theorem d688_ok : checkDesubTree certSigmaS10Tbl lst_3885 (A0.setP 0 1) d688 = true := rfl
private def d686_l1 : List DesubTree := d688 :: d686_l2
private theorem d686_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3885 A0 0 F 1 d686_l1 = true := checkDesubChildren_cons_of d688_ok d686_l2_ok
private def d689 : DesubTree := (DR 0)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl lst_3885 (A0.setP 0 0) d689 = true := rfl
private def d686_l0 : List DesubTree := d689 :: d686_l1
private theorem d686_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3885 A0 0 F 0 d686_l0 = true := checkDesubChildren_cons_of d689_ok d686_l1_ok
private def d686 : DesubTree := BP 0 d686_l0
private theorem d686_ok : checkDesubTree certSigmaS10Tbl lst_3885 A0 d686 = true := checkDesubTree_branchP_of rfl d686_l0_ok
private def t690 : ShortTree := (SN none (SN (some (HS (SW 3733 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PL 6 1) (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 3 1) (PL 6 1)) (PL 6 1))) PF) PF))) (PL 9 1))
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_3885 2 T [] t690 = true := rfl
private theorem st_3885_ok : ∃ st mv, certSigmaS10Tbl.get 3885 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3885) (mv := MF 2 T (LD d686) t690) rfl (checkSigmaMove_freeze_of rfl d686_ok t690_ok)

private def st_3886 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [T,T,F]),(SF [1,1] [[T,T,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_3886 : SState := ⟨st_3886.frags, setBit4 st_3886.lmask 1⟩
private def d691_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d691_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3886 A0 0 F 3 d691_tl = true := rfl
private def d692 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d692_ok : checkDesubTree certSigmaS10Tbl lst_3886 (A0.setP 0 2) d692 = true := rfl
private def d691_l2 : List DesubTree := d692 :: d691_tl
private theorem d691_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3886 A0 0 F 2 d691_l2 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d693 : DesubTree := (DR 0)
private theorem d693_ok : checkDesubTree certSigmaS10Tbl lst_3886 (A0.setP 0 1) d693 = true := rfl
private def d691_l1 : List DesubTree := d693 :: d691_l2
private theorem d691_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3886 A0 0 F 1 d691_l1 = true := checkDesubChildren_cons_of d693_ok d691_l2_ok
private def d694 : DesubTree := (DR 0)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl lst_3886 (A0.setP 0 0) d694 = true := rfl
private def d691_l0 : List DesubTree := d694 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3886 A0 0 F 0 d691_l0 = true := checkDesubChildren_cons_of d694_ok d691_l1_ok
private def d691 : DesubTree := BP 0 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS10Tbl lst_3886 A0 d691 = true := checkDesubTree_branchP_of rfl d691_l0_ok
private def t695 : ShortTree := (SN none (SN (some (HS (SW 3735 2 0 0 0 [4,6,7,5,0,3,2,1]))) (PL 4 0) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))) PF) PF))) (PL 5 1))
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_3886 1 T [] t695 = true := rfl
private theorem st_3886_ok : ∃ st mv, certSigmaS10Tbl.get 3886 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3886) (mv := MF 1 T (LD d691) t695) rfl (checkSigmaMove_freeze_of rfl d691_ok t695_ok)

private def st_3887 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,T,F]] [] [T])] 1)
private def t696 : ShortTree := (SN none (SN (some (HS (SW 2352 0 0 0 0 [0,4,1,3,2]))) (PL 4 0) (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 3 1) (PL 4 0)) (PL 4 0))) PF) PF))) (PL 7 1))
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_3887 1 T [] t696 = true := rfl
private theorem st_3887_ok : ∃ st mv, certSigmaS10Tbl.get 3887 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3887) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) t696) rfl (checkSigmaMove_freeze_of rfl rfl t696_ok)

private def sl45 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 3 1) (PL 2 0)))
]
private theorem sl45_ok : checkSigmaMoveSlice certSigmaS10Tbl 3888 sl45 = true := rfl

private def st_3889 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1] [] [T,F] [T,T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T])] 1)
private def t697 : ShortTree := (SN none (SN (some (HS (SW 2352 0 0 0 0 [0,4,1,3,2]))) (PL 4 0) (SN (some (DF 5)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 3 1) (PL 4 0)) (PL 4 0))) PF) PF))) (SN (some (DF 3)) (PL 5 0) (PL 3 1)))
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_3889 1 T [] t697 = true := rfl
private theorem st_3889_ok : ∃ st mv, certSigmaS10Tbl.get 3889 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3889) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(DL 4),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) t697) rfl (checkSigmaMove_freeze_of rfl rfl t697_ok)

private def st_3890 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T] [F,F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def lst_3890 : SState := ⟨st_3890.frags, setBit4 st_3890.lmask 2⟩
private def d698_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]
private theorem d698_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3890 A0 0 F 1 d698_tl = true := rfl
private def d699 : DesubTree := (BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)])
private theorem d699_ok : checkDesubTree certSigmaS10Tbl lst_3890 (A0.setP 0 0) d699 = true := rfl
private def d698_l0 : List DesubTree := d699 :: d698_tl
private theorem d698_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3890 A0 0 F 0 d698_l0 = true := checkDesubChildren_cons_of d699_ok d698_tl_ok
private def d698 : DesubTree := BP 0 d698_l0
private theorem d698_ok : checkDesubTree certSigmaS10Tbl lst_3890 A0 d698 = true := checkDesubTree_branchP_of rfl d698_l0_ok
private def h702 : HereWit := (DF 3)
private theorem h702_ok : checkHereWit certSigmaS10Tbl st_3890 2 [F] h702 = true := rfl
private def t703 : ShortTree := (PL 3 1)
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [F,F] t703 = true := rfl
private def h705 : HereWit := (DF 7)
private theorem h705_ok : checkHereWit certSigmaS10Tbl st_3890 2 [F,T] h705 = true := rfl
private def t706 : ShortTree := (PL 7 0)
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [F,T,F] t706 = true := rfl
private def h708 : HereWit := (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h708_ok : checkHereWit certSigmaS10Tbl st_3890 2 [F,T,T] h708 = true := rfl
private def t709 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 7 0) (PL 3 1)) (PL 3 1))) PF)
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [F,T,T,F] t709 = true := rfl
private def t710 : ShortTree := PF
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [F,T,T,T] t710 = true := rfl
private def t707 : ShortTree := SN (some h708) t709 t710
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [F,T,T] t707 = true := checkShortTree_node_of h708_ok t709_ok t710_ok
private def t704 : ShortTree := SN (some h705) t706 t707
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [F,T] t704 = true := checkShortTree_node_of h705_ok t706_ok t707_ok
private def t701 : ShortTree := SN (some h702) t703 t704
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [F] t701 = true := checkShortTree_node_of h702_ok t703_ok t704_ok
private def h712 : HereWit := (HS (SW 3775 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h712_ok : checkHereWit certSigmaS10Tbl st_3890 2 [T] h712 = true := rfl
private def h714 : HereWit := (DF 7)
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_3890 2 [T,F] h714 = true := rfl
private def t715 : ShortTree := (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) (SN (some (DF 3)) (PL 3 1) (PL 9 1)) (PL 9 1)))
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [T,F,F] t715 = true := rfl
private def t716 : ShortTree := (PL 7 0)
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [T,F,T] t716 = true := rfl
private def t713 : ShortTree := SN (some h714) t715 t716
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [T,F] t713 = true := checkShortTree_node_of h714_ok t715_ok t716_ok
private def t717 : ShortTree := (PL 7 0)
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [T,T] t717 = true := rfl
private def t711 : ShortTree := SN (some h712) t713 t717
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [T] t711 = true := checkShortTree_node_of h712_ok t713_ok t717_ok
private def t700 : ShortTree := SN none t701 t711
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_3890 2 T [] t700 = true := checkShortTree_node_of rfl t701_ok t711_ok
private theorem st_3890_ok : ∃ st mv, certSigmaS10Tbl.get 3890 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3890) (mv := MF 2 T (LD d698) t700) rfl (checkSigmaMove_freeze_of rfl d698_ok t700_ok)

private def sl46 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 5),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (PL 4 0) (PL 7 1))) (PL 5 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl46_ok : checkSigmaMoveSlice certSigmaS10Tbl 3891 sl46 = true := rfl

private def st_3894 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 1)
private def t719 : ShortTree := (PL 9 1)
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [F] t719 = true := rfl
private def h721 : HereWit := (DF 3)
private theorem h721_ok : checkHereWit certSigmaS10Tbl st_3894 2 [T] h721 = true := rfl
private def h723 : HereWit := (DF 3)
private theorem h723_ok : checkHereWit certSigmaS10Tbl st_3894 2 [T,F] h723 = true := rfl
private def h725 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h725_ok : checkHereWit certSigmaS10Tbl st_3894 2 [T,F,F] h725 = true := rfl
private def t726 : ShortTree := PF
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T,F,F,F] t726 = true := rfl
private def h728 : HereWit := (DF 7)
private theorem h728_ok : checkHereWit certSigmaS10Tbl st_3894 2 [T,F,F,T] h728 = true := rfl
private def t729 : ShortTree := (SN (some (DF 7)) (PL 6 1) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T,F,F,T,F] t729 = true := rfl
private def h731 : HereWit := (DF 3)
private theorem h731_ok : checkHereWit certSigmaS10Tbl st_3894 2 [T,F,F,T,T] h731 = true := rfl
private def t732 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 6)) (SL (DF 7)) (PL 6 1))) PF) PF)) PF)
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T,F,F,T,T,F] t732 = true := rfl
private def t733 : ShortTree := PF
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T,F,F,T,T,T] t733 = true := rfl
private def t730 : ShortTree := SN (some h731) t732 t733
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T,F,F,T,T] t730 = true := checkShortTree_node_of h731_ok t732_ok t733_ok
private def t727 : ShortTree := SN (some h728) t729 t730
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T,F,F,T] t727 = true := checkShortTree_node_of h728_ok t729_ok t730_ok
private def t724 : ShortTree := SN (some h725) t726 t727
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T,F,F] t724 = true := checkShortTree_node_of h725_ok t726_ok t727_ok
private def t734 : ShortTree := (PL 3 1)
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T,F,T] t734 = true := rfl
private def t722 : ShortTree := SN (some h723) t724 t734
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T,F] t722 = true := checkShortTree_node_of h723_ok t724_ok t734_ok
private def t735 : ShortTree := (PL 3 1)
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T,T] t735 = true := rfl
private def t720 : ShortTree := SN (some h721) t722 t735
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [T] t720 = true := checkShortTree_node_of h721_ok t722_ok t735_ok
private def t718 : ShortTree := SN none t719 t720
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_3894 2 T [] t718 = true := checkShortTree_node_of rfl t719_ok t720_ok
private theorem st_3894_ok : ∃ st mv, certSigmaS10Tbl.get 3894 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3894) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t718) rfl (checkSigmaMove_freeze_of rfl rfl t718_ok)

private def sl47 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 2),(DL 0),(DL 0),(DL 0),(DL 2),(DL 0),(DL 2),(DL 2),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 2 0)))
]
private theorem sl47_ok : checkSigmaMoveSlice certSigmaS10Tbl 3895 sl47 = true := rfl

private def st_3897 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [T,T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F] [F,T,F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F]] [] [F])] 1)
private def t736 : ShortTree := (SN none (SN (some (HS (SW 3780 2 0 0 0 [4,5,7,8,6,3,0,2,1]))) (PL 3 0) (SN (some (DF 3)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 2 1) (PL 3 0)) (PL 3 0))) PF) PF))) (SN (some (DF 2)) (PL 3 0) (PL 2 1)))
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_3897 1 T [] t736 = true := rfl
private theorem st_3897_ok : ∃ st mv, certSigmaS10Tbl.get 3897 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3897) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t736) rfl (checkSigmaMove_freeze_of rfl rfl t736_ok)

private def st_3898 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [F,T,F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def lst_3898 : SState := ⟨st_3898.frags, setBit4 st_3898.lmask 1⟩
private def d737_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d737_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3898 A0 0 F 3 d737_tl = true := rfl
private def d738 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d738_ok : checkDesubTree certSigmaS10Tbl lst_3898 (A0.setP 0 2) d738 = true := rfl
private def d737_l2 : List DesubTree := d738 :: d737_tl
private theorem d737_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3898 A0 0 F 2 d737_l2 = true := checkDesubChildren_cons_of d738_ok d737_tl_ok
private def d739 : DesubTree := (DR 0)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl lst_3898 (A0.setP 0 1) d739 = true := rfl
private def d737_l1 : List DesubTree := d739 :: d737_l2
private theorem d737_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3898 A0 0 F 1 d737_l1 = true := checkDesubChildren_cons_of d739_ok d737_l2_ok
private def d740 : DesubTree := (DR 0)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl lst_3898 (A0.setP 0 0) d740 = true := rfl
private def d737_l0 : List DesubTree := d740 :: d737_l1
private theorem d737_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3898 A0 0 F 0 d737_l0 = true := checkDesubChildren_cons_of d740_ok d737_l1_ok
private def d737 : DesubTree := BP 0 d737_l0
private theorem d737_ok : checkDesubTree certSigmaS10Tbl lst_3898 A0 d737 = true := checkDesubTree_branchP_of rfl d737_l0_ok
private def h743 : HereWit := (DF 4)
private theorem h743_ok : checkHereWit certSigmaS10Tbl st_3898 1 [F] h743 = true := rfl
private def t744 : ShortTree := (PL 4 0)
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [F,F] t744 = true := rfl
private def h746 : HereWit := (DF 2)
private theorem h746_ok : checkHereWit certSigmaS10Tbl st_3898 1 [F,T] h746 = true := rfl
private def t747 : ShortTree := (PL 2 1)
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [F,T,F] t747 = true := rfl
private def h749 : HereWit := (DF 4)
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_3898 1 [F,T,T] h749 = true := rfl
private def h751 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h751_ok : checkHereWit certSigmaS10Tbl st_3898 1 [F,T,T,F] h751 = true := rfl
private def t752 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [F,T,T,F,F] t752 = true := rfl
private def t753 : ShortTree := PF
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [F,T,T,F,T] t753 = true := rfl
private def t750 : ShortTree := SN (some h751) t752 t753
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [F,T,T,F] t750 = true := checkShortTree_node_of h751_ok t752_ok t753_ok
private def t754 : ShortTree := PF
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [F,T,T,T] t754 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t754
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [F,T,T] t748 = true := checkShortTree_node_of h749_ok t750_ok t754_ok
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [F,T] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def t742 : ShortTree := SN (some h743) t744 t745
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [F] t742 = true := checkShortTree_node_of h743_ok t744_ok t745_ok
private def t755 : ShortTree := (SN (some (DF 4)) (PL 4 0) (PL 2 1))
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [T] t755 = true := rfl
private def t741 : ShortTree := SN none t742 t755
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_3898 1 T [] t741 = true := checkShortTree_node_of rfl t742_ok t755_ok
private theorem st_3898_ok : ∃ st mv, certSigmaS10Tbl.get 3898 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3898) (mv := MF 1 T (LD d737) t741) rfl (checkSigmaMove_freeze_of rfl d737_ok t741_ok)

private def st_3899 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_3899 : SState := ⟨st_3899.frags, setBit4 st_3899.lmask 2⟩
private def d756_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d756_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3899 A0 0 F 3 d756_tl = true := rfl
private def d757 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d757_ok : checkDesubTree certSigmaS10Tbl lst_3899 (A0.setP 0 2) d757 = true := rfl
private def d756_l2 : List DesubTree := d757 :: d756_tl
private theorem d756_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3899 A0 0 F 2 d756_l2 = true := checkDesubChildren_cons_of d757_ok d756_tl_ok
private def d758 : DesubTree := (DR 0)
private theorem d758_ok : checkDesubTree certSigmaS10Tbl lst_3899 (A0.setP 0 1) d758 = true := rfl
private def d756_l1 : List DesubTree := d758 :: d756_l2
private theorem d756_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3899 A0 0 F 1 d756_l1 = true := checkDesubChildren_cons_of d758_ok d756_l2_ok
private def d759 : DesubTree := (DR 0)
private theorem d759_ok : checkDesubTree certSigmaS10Tbl lst_3899 (A0.setP 0 0) d759 = true := rfl
private def d756_l0 : List DesubTree := d759 :: d756_l1
private theorem d756_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3899 A0 0 F 0 d756_l0 = true := checkDesubChildren_cons_of d759_ok d756_l1_ok
private def d756 : DesubTree := BP 0 d756_l0
private theorem d756_ok : checkDesubTree certSigmaS10Tbl lst_3899 A0 d756 = true := checkDesubTree_branchP_of rfl d756_l0_ok
private def t760 : ShortTree := (SN none (SN (some (HS (SW 3808 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PL 6 1) (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 3 1) (PL 6 1)) (PL 6 1))) PF) PF))) (PL 9 1))
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_3899 2 T [] t760 = true := rfl
private theorem st_3899_ok : ∃ st mv, certSigmaS10Tbl.get 3899 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3899) (mv := MF 2 T (LD d756) t760) rfl (checkSigmaMove_freeze_of rfl d756_ok t760_ok)

private def st_3900 : SState := (SS [(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [T,T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F] [T,T,F]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_3900 : SState := ⟨st_3900.frags, setBit4 st_3900.lmask 2⟩
private def d761_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d761_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3900 A0 0 F 3 d761_tl = true := rfl
private def d762 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)])
private theorem d762_ok : checkDesubTree certSigmaS10Tbl lst_3900 (A0.setP 0 2) d762 = true := rfl
private def d761_l2 : List DesubTree := d762 :: d761_tl
private theorem d761_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3900 A0 0 F 2 d761_l2 = true := checkDesubChildren_cons_of d762_ok d761_tl_ok
private def d763 : DesubTree := (DR 0)
private theorem d763_ok : checkDesubTree certSigmaS10Tbl lst_3900 (A0.setP 0 1) d763 = true := rfl
private def d761_l1 : List DesubTree := d763 :: d761_l2
private theorem d761_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3900 A0 0 F 1 d761_l1 = true := checkDesubChildren_cons_of d763_ok d761_l2_ok
private def d764 : DesubTree := (DR 0)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl lst_3900 (A0.setP 0 0) d764 = true := rfl
private def d761_l0 : List DesubTree := d764 :: d761_l1
private theorem d761_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3900 A0 0 F 0 d761_l0 = true := checkDesubChildren_cons_of d764_ok d761_l1_ok
private def d761 : DesubTree := BP 0 d761_l0
private theorem d761_ok : checkDesubTree certSigmaS10Tbl lst_3900 A0 d761 = true := checkDesubTree_branchP_of rfl d761_l0_ok
private def t765 : ShortTree := (SN none (SN (some (HS (SW 3810 1 0 0 0 [7,4,6,5,0,2,3,1]))) (PL 7 0) (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 3 1) (PL 7 0)) (PL 7 0))) PF) PF))) (PL 9 1))
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_3900 2 T [] t765 = true := rfl
private theorem st_3900_ok : ∃ st mv, certSigmaS10Tbl.get 3900 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3900) (mv := MF 2 T (LD d761) t765) rfl (checkSigmaMove_freeze_of rfl d761_ok t765_ok)

private def st_3901 : SState := (SS [(SF [0] [] [F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F] [T,F,F]),(SF [1,1] [[T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F]] [] [T])] 1)
private def lst_3901 : SState := ⟨st_3901.frags, setBit4 st_3901.lmask 1⟩
private def d766_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])]
private theorem d766_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3901 A0 0 T 9 d766_tl = true := rfl
private def d767 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d767_ok : checkDesubTree certSigmaS10Tbl lst_3901 (A0.setS 0 8) d767 = true := rfl
private def d766_l8 : List DesubTree := d767 :: d766_tl
private theorem d766_l8_ok : checkDesubChildren certSigmaS10Tbl lst_3901 A0 0 T 8 d766_l8 = true := checkDesubChildren_cons_of d767_ok d766_tl_ok
private def d768 : DesubTree := (DL 0)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl lst_3901 (A0.setS 0 7) d768 = true := rfl
private def d766_l7 : List DesubTree := d768 :: d766_l8
private theorem d766_l7_ok : checkDesubChildren certSigmaS10Tbl lst_3901 A0 0 T 7 d766_l7 = true := checkDesubChildren_cons_of d768_ok d766_l8_ok
private def d769 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d769_ok : checkDesubTree certSigmaS10Tbl lst_3901 (A0.setS 0 6) d769 = true := rfl
private def d766_l6 : List DesubTree := d769 :: d766_l7
private theorem d766_l6_ok : checkDesubChildren certSigmaS10Tbl lst_3901 A0 0 T 6 d766_l6 = true := checkDesubChildren_cons_of d769_ok d766_l7_ok
private def d770 : DesubTree := (DL 0)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl lst_3901 (A0.setS 0 5) d770 = true := rfl
private def d766_l5 : List DesubTree := d770 :: d766_l6
private theorem d766_l5_ok : checkDesubChildren certSigmaS10Tbl lst_3901 A0 0 T 5 d766_l5 = true := checkDesubChildren_cons_of d770_ok d766_l6_ok
private def d771 : DesubTree := (DL 0)
private theorem d771_ok : checkDesubTree certSigmaS10Tbl lst_3901 (A0.setS 0 4) d771 = true := rfl
private def d766_l4 : List DesubTree := d771 :: d766_l5
private theorem d766_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3901 A0 0 T 4 d766_l4 = true := checkDesubChildren_cons_of d771_ok d766_l5_ok
private def d772 : DesubTree := (DL 0)
private theorem d772_ok : checkDesubTree certSigmaS10Tbl lst_3901 (A0.setS 0 3) d772 = true := rfl
private def d766_l3 : List DesubTree := d772 :: d766_l4
private theorem d766_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3901 A0 0 T 3 d766_l3 = true := checkDesubChildren_cons_of d772_ok d766_l4_ok
private def d773 : DesubTree := (DL 0)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl lst_3901 (A0.setS 0 2) d773 = true := rfl
private def d766_l2 : List DesubTree := d773 :: d766_l3
private theorem d766_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3901 A0 0 T 2 d766_l2 = true := checkDesubChildren_cons_of d773_ok d766_l3_ok
private def d774 : DesubTree := (DL 0)
private theorem d774_ok : checkDesubTree certSigmaS10Tbl lst_3901 (A0.setS 0 1) d774 = true := rfl
private def d766_l1 : List DesubTree := d774 :: d766_l2
private theorem d766_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3901 A0 0 T 1 d766_l1 = true := checkDesubChildren_cons_of d774_ok d766_l2_ok
private def d775 : DesubTree := (DL 0)
private theorem d775_ok : checkDesubTree certSigmaS10Tbl lst_3901 (A0.setS 0 0) d775 = true := rfl
private def d766_l0 : List DesubTree := d775 :: d766_l1
private theorem d766_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3901 A0 0 T 0 d766_l0 = true := checkDesubChildren_cons_of d775_ok d766_l1_ok
private def d766 : DesubTree := BS 0 d766_l0
private theorem d766_ok : checkDesubTree certSigmaS10Tbl lst_3901 A0 d766 = true := checkDesubTree_branchS_of rfl d766_l0_ok
private def t777 : ShortTree := (PL 4 0)
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [F] t777 = true := rfl
private def h779 : HereWit := (DF 2)
private theorem h779_ok : checkHereWit certSigmaS10Tbl st_3901 1 [T] h779 = true := rfl
private def h781 : HereWit := (DF 2)
private theorem h781_ok : checkHereWit certSigmaS10Tbl st_3901 1 [T,F] h781 = true := rfl
private def h783 : HereWit := (DF 4)
private theorem h783_ok : checkHereWit certSigmaS10Tbl st_3901 1 [T,F,F] h783 = true := rfl
private def t784 : ShortTree := PF
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,F] t784 = true := rfl
private def h786 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])]))
private theorem h786_ok : checkHereWit certSigmaS10Tbl st_3901 1 [T,F,F,T] h786 = true := rfl
private def h788 : HereWit := (DF 4)
private theorem h788_ok : checkHereWit certSigmaS10Tbl st_3901 1 [T,F,F,T,F] h788 = true := rfl
private def t789 : ShortTree := (PL 4 0)
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,F] t789 = true := rfl
private def h791 : HereWit := (DF 5)
private theorem h791_ok : checkHereWit certSigmaS10Tbl st_3901 1 [T,F,F,T,F,T] h791 = true := rfl
private def t792 : ShortTree := PF
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T,F] t792 = true := rfl
private def h794 : HereWit := (DF 2)
private theorem h794_ok : checkHereWit certSigmaS10Tbl st_3901 1 [T,F,F,T,F,T,T] h794 = true := rfl
private def h796 : HereWit := (DF 2)
private theorem h796_ok : checkHereWit certSigmaS10Tbl st_3901 1 [T,F,F,T,F,T,T,F] h796 = true := rfl
private def h798 : HereWit := (DF 4)
private theorem h798_ok : checkHereWit certSigmaS10Tbl st_3901 1 [T,F,F,T,F,T,T,F,F] h798 = true := rfl
private def t799 : ShortTree := PF
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T,T,F,F,F] t799 = true := rfl
private def h801 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])]))
private theorem h801_ok : checkHereWit certSigmaS10Tbl st_3901 1 [T,F,F,T,F,T,T,F,F,T] h801 = true := rfl
private def t802 : ShortTree := (PL 2 1)
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T,T,F,F,T,F] t802 = true := rfl
private def t803 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T,T,F,F,T,T] t803 = true := rfl
private def t800 : ShortTree := SN (some h801) t802 t803
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T,T,F,F,T] t800 = true := checkShortTree_node_of h801_ok t802_ok t803_ok
private def t797 : ShortTree := SN (some h798) t799 t800
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T,T,F,F] t797 = true := checkShortTree_node_of h798_ok t799_ok t800_ok
private def t804 : ShortTree := PF
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T,T,F,T] t804 = true := rfl
private def t795 : ShortTree := SN (some h796) t797 t804
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T,T,F] t795 = true := checkShortTree_node_of h796_ok t797_ok t804_ok
private def t805 : ShortTree := PF
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T,T,T] t805 = true := rfl
private def t793 : ShortTree := SN (some h794) t795 t805
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T,T] t793 = true := checkShortTree_node_of h794_ok t795_ok t805_ok
private def t790 : ShortTree := SN (some h791) t792 t793
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F,T] t790 = true := checkShortTree_node_of h791_ok t792_ok t793_ok
private def t787 : ShortTree := SN (some h788) t789 t790
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,F] t787 = true := checkShortTree_node_of h788_ok t789_ok t790_ok
private def t806 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T,T] t806 = true := rfl
private def t785 : ShortTree := SN (some h786) t787 t806
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F,T] t785 = true := checkShortTree_node_of h786_ok t787_ok t806_ok
private def t782 : ShortTree := SN (some h783) t784 t785
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,F] t782 = true := checkShortTree_node_of h783_ok t784_ok t785_ok
private def t807 : ShortTree := (PL 2 1)
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F,T] t807 = true := rfl
private def t780 : ShortTree := SN (some h781) t782 t807
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,F] t780 = true := checkShortTree_node_of h781_ok t782_ok t807_ok
private def t808 : ShortTree := (PL 2 1)
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T,T] t808 = true := rfl
private def t778 : ShortTree := SN (some h779) t780 t808
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [T] t778 = true := checkShortTree_node_of h779_ok t780_ok t808_ok
private def t776 : ShortTree := SN none t777 t778
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_3901 1 T [] t776 = true := checkShortTree_node_of rfl t777_ok t778_ok
private theorem st_3901_ok : ∃ st mv, certSigmaS10Tbl.get 3901 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3901) (mv := MF 1 T (LD d766) t776) rfl (checkSigmaMove_freeze_of rfl d766_ok t776_ok)

private def sl48 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl48_ok : checkSigmaMoveSlice certSigmaS10Tbl 3902 sl48 = true := rfl

private def st_3904 : SState := (SS [(SF [0] [] [F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F] [T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F] [T,F,F]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F]] [] [T])] 1)
private def lst_3904 : SState := ⟨st_3904.frags, setBit4 st_3904.lmask 2⟩
private def d809_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])]
private theorem d809_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3904 A0 0 T 9 d809_tl = true := rfl
private def d810 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d810_ok : checkDesubTree certSigmaS10Tbl lst_3904 (A0.setS 0 8) d810 = true := rfl
private def d809_l8 : List DesubTree := d810 :: d809_tl
private theorem d809_l8_ok : checkDesubChildren certSigmaS10Tbl lst_3904 A0 0 T 8 d809_l8 = true := checkDesubChildren_cons_of d810_ok d809_tl_ok
private def d811 : DesubTree := (DL 0)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl lst_3904 (A0.setS 0 7) d811 = true := rfl
private def d809_l7 : List DesubTree := d811 :: d809_l8
private theorem d809_l7_ok : checkDesubChildren certSigmaS10Tbl lst_3904 A0 0 T 7 d809_l7 = true := checkDesubChildren_cons_of d811_ok d809_l8_ok
private def d812 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d812_ok : checkDesubTree certSigmaS10Tbl lst_3904 (A0.setS 0 6) d812 = true := rfl
private def d809_l6 : List DesubTree := d812 :: d809_l7
private theorem d809_l6_ok : checkDesubChildren certSigmaS10Tbl lst_3904 A0 0 T 6 d809_l6 = true := checkDesubChildren_cons_of d812_ok d809_l7_ok
private def d813 : DesubTree := (DL 0)
private theorem d813_ok : checkDesubTree certSigmaS10Tbl lst_3904 (A0.setS 0 5) d813 = true := rfl
private def d809_l5 : List DesubTree := d813 :: d809_l6
private theorem d809_l5_ok : checkDesubChildren certSigmaS10Tbl lst_3904 A0 0 T 5 d809_l5 = true := checkDesubChildren_cons_of d813_ok d809_l6_ok
private def d814 : DesubTree := (DL 0)
private theorem d814_ok : checkDesubTree certSigmaS10Tbl lst_3904 (A0.setS 0 4) d814 = true := rfl
private def d809_l4 : List DesubTree := d814 :: d809_l5
private theorem d809_l4_ok : checkDesubChildren certSigmaS10Tbl lst_3904 A0 0 T 4 d809_l4 = true := checkDesubChildren_cons_of d814_ok d809_l5_ok
private def d815 : DesubTree := (DL 0)
private theorem d815_ok : checkDesubTree certSigmaS10Tbl lst_3904 (A0.setS 0 3) d815 = true := rfl
private def d809_l3 : List DesubTree := d815 :: d809_l4
private theorem d809_l3_ok : checkDesubChildren certSigmaS10Tbl lst_3904 A0 0 T 3 d809_l3 = true := checkDesubChildren_cons_of d815_ok d809_l4_ok
private def d816 : DesubTree := (DL 0)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl lst_3904 (A0.setS 0 2) d816 = true := rfl
private def d809_l2 : List DesubTree := d816 :: d809_l3
private theorem d809_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3904 A0 0 T 2 d809_l2 = true := checkDesubChildren_cons_of d816_ok d809_l3_ok
private def d817 : DesubTree := (DL 0)
private theorem d817_ok : checkDesubTree certSigmaS10Tbl lst_3904 (A0.setS 0 1) d817 = true := rfl
private def d809_l1 : List DesubTree := d817 :: d809_l2
private theorem d809_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3904 A0 0 T 1 d809_l1 = true := checkDesubChildren_cons_of d817_ok d809_l2_ok
private def d818 : DesubTree := (DL 0)
private theorem d818_ok : checkDesubTree certSigmaS10Tbl lst_3904 (A0.setS 0 0) d818 = true := rfl
private def d809_l0 : List DesubTree := d818 :: d809_l1
private theorem d809_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3904 A0 0 T 0 d809_l0 = true := checkDesubChildren_cons_of d818_ok d809_l1_ok
private def d809 : DesubTree := BS 0 d809_l0
private theorem d809_ok : checkDesubTree certSigmaS10Tbl lst_3904 A0 d809 = true := checkDesubTree_branchS_of rfl d809_l0_ok
private def t820 : ShortTree := (PL 7 0)
private theorem t820_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [F] t820 = true := rfl
private def h822 : HereWit := (DF 3)
private theorem h822_ok : checkHereWit certSigmaS10Tbl st_3904 2 [T] h822 = true := rfl
private def h824 : HereWit := (DF 3)
private theorem h824_ok : checkHereWit certSigmaS10Tbl st_3904 2 [T,F] h824 = true := rfl
private def h826 : HereWit := (DF 7)
private theorem h826_ok : checkHereWit certSigmaS10Tbl st_3904 2 [T,F,F] h826 = true := rfl
private def t827 : ShortTree := PF
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,F] t827 = true := rfl
private def h829 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h829_ok : checkHereWit certSigmaS10Tbl st_3904 2 [T,F,F,T] h829 = true := rfl
private def h831 : HereWit := (DF 7)
private theorem h831_ok : checkHereWit certSigmaS10Tbl st_3904 2 [T,F,F,T,F] h831 = true := rfl
private def t832 : ShortTree := (PL 7 0)
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,F] t832 = true := rfl
private def h834 : HereWit := (DF 9)
private theorem h834_ok : checkHereWit certSigmaS10Tbl st_3904 2 [T,F,F,T,F,T] h834 = true := rfl
private def t835 : ShortTree := PF
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T,F] t835 = true := rfl
private def h837 : HereWit := (DF 3)
private theorem h837_ok : checkHereWit certSigmaS10Tbl st_3904 2 [T,F,F,T,F,T,T] h837 = true := rfl
private def h839 : HereWit := (DF 3)
private theorem h839_ok : checkHereWit certSigmaS10Tbl st_3904 2 [T,F,F,T,F,T,T,F] h839 = true := rfl
private def h841 : HereWit := (DF 7)
private theorem h841_ok : checkHereWit certSigmaS10Tbl st_3904 2 [T,F,F,T,F,T,T,F,F] h841 = true := rfl
private def t842 : ShortTree := PF
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T,T,F,F,F] t842 = true := rfl
private def h844 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h844_ok : checkHereWit certSigmaS10Tbl st_3904 2 [T,F,F,T,F,T,T,F,F,T] h844 = true := rfl
private def t845 : ShortTree := (PL 3 1)
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T,T,F,F,T,F] t845 = true := rfl
private def t846 : ShortTree := (SN (some (DF 3)) (SL (DF 3)) PF)
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T,T,F,F,T,T] t846 = true := rfl
private def t843 : ShortTree := SN (some h844) t845 t846
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T,T,F,F,T] t843 = true := checkShortTree_node_of h844_ok t845_ok t846_ok
private def t840 : ShortTree := SN (some h841) t842 t843
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T,T,F,F] t840 = true := checkShortTree_node_of h841_ok t842_ok t843_ok
private def t847 : ShortTree := PF
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T,T,F,T] t847 = true := rfl
private def t838 : ShortTree := SN (some h839) t840 t847
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T,T,F] t838 = true := checkShortTree_node_of h839_ok t840_ok t847_ok
private def t848 : ShortTree := PF
private theorem t848_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T,T,T] t848 = true := rfl
private def t836 : ShortTree := SN (some h837) t838 t848
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T,T] t836 = true := checkShortTree_node_of h837_ok t838_ok t848_ok
private def t833 : ShortTree := SN (some h834) t835 t836
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F,T] t833 = true := checkShortTree_node_of h834_ok t835_ok t836_ok
private def t830 : ShortTree := SN (some h831) t832 t833
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,F] t830 = true := checkShortTree_node_of h831_ok t832_ok t833_ok
private def t849 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (PL 7 0))) PF) PF)) PF) PF)
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T,T] t849 = true := rfl
private def t828 : ShortTree := SN (some h829) t830 t849
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F,T] t828 = true := checkShortTree_node_of h829_ok t830_ok t849_ok
private def t825 : ShortTree := SN (some h826) t827 t828
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,F] t825 = true := checkShortTree_node_of h826_ok t827_ok t828_ok
private def t850 : ShortTree := (PL 3 1)
private theorem t850_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F,T] t850 = true := rfl
private def t823 : ShortTree := SN (some h824) t825 t850
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,F] t823 = true := checkShortTree_node_of h824_ok t825_ok t850_ok
private def t851 : ShortTree := (PL 3 1)
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T,T] t851 = true := rfl
private def t821 : ShortTree := SN (some h822) t823 t851
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [T] t821 = true := checkShortTree_node_of h822_ok t823_ok t851_ok
private def t819 : ShortTree := SN none t820 t821
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_3904 2 T [] t819 = true := checkShortTree_node_of rfl t820_ok t821_ok
private theorem st_3904_ok : ∃ st mv, certSigmaS10Tbl.get 3904 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3904) (mv := MF 2 T (LD d809) t819) rfl (checkSigmaMove_freeze_of rfl d809_ok t819_ok)

private def sl49 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl49_ok : checkSigmaMoveSlice certSigmaS10Tbl 3905 sl49 = true := rfl

theorem sigmaS10P40_ok :
    ∀ i, 3771 ≤ i → i < 3907 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 3843
  · 
    by_cases h1 : i < 3812
    · 
      by_cases h2 : i < 3794
      · 
        by_cases h3 : i < 3779
        · 
          by_cases h4 : i < 3773
          · 
            by_cases h5 : i < 3772
            · exact (by omega : 3771 = i) ▸ st_3771_ok
            · exact (by omega : 3772 = i) ▸ st_3772_ok
          · 
            by_cases h6 : i < 3774
            · exact (by omega : 3773 = i) ▸ st_3773_ok
            · 
              by_cases h7 : i < 3777
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 3777; omega)
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 3779; omega)
        · 
          by_cases h8 : i < 3788
          · 
            by_cases h9 : i < 3782
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 3782; omega)
            · 
              by_cases h10 : i < 3785
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 3785; omega)
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 3788; omega)
          · 
            by_cases h11 : i < 3790
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 3790; omega)
            · 
              by_cases h12 : i < 3792
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 3792; omega)
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 3794; omega)
      · 
        by_cases h13 : i < 3802
        · 
          by_cases h14 : i < 3798
          · 
            by_cases h15 : i < 3796
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 3796; omega)
            · 
              by_cases h16 : i < 3797
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 3797; omega)
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 3798; omega)
          · 
            by_cases h17 : i < 3799
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 3799; omega)
            · 
              by_cases h18 : i < 3800
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 3800; omega)
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 3802; omega)
        · 
          by_cases h19 : i < 3808
          · 
            by_cases h20 : i < 3804
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 3804; omega)
            · 
              by_cases h21 : i < 3805
              · exact (by omega : 3804 = i) ▸ st_3804_ok
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 3808; omega)
          · 
            by_cases h22 : i < 3810
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 3810; omega)
            · 
              by_cases h23 : i < 3811
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 3811; omega)
              · exact (by omega : 3811 = i) ▸ st_3811_ok
    · 
      by_cases h24 : i < 3828
      · 
        by_cases h25 : i < 3821
        · 
          by_cases h26 : i < 3817
          · 
            by_cases h27 : i < 3813
            · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 3813; omega)
            · 
              by_cases h28 : i < 3814
              · exact (by omega : 3813 = i) ▸ st_3813_ok
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 3817; omega)
          · 
            by_cases h29 : i < 3818
            · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 3818; omega)
            · 
              by_cases h30 : i < 3819
              · exact (by omega : 3818 = i) ▸ st_3818_ok
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 3821; omega)
        · 
          by_cases h31 : i < 3825
          · 
            by_cases h32 : i < 3823
            · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 3823; omega)
            · 
              by_cases h33 : i < 3824
              · exact (by omega : 3823 = i) ▸ st_3823_ok
              · exact (by omega : 3824 = i) ▸ st_3824_ok
          · 
            by_cases h34 : i < 3826
            · exact (by omega : 3825 = i) ▸ st_3825_ok
            · 
              by_cases h35 : i < 3827
              · exact (by omega : 3826 = i) ▸ st_3826_ok
              · exact (by omega : 3827 = i) ▸ st_3827_ok
      · 
        by_cases h36 : i < 3836
        · 
          by_cases h37 : i < 3832
          · 
            by_cases h38 : i < 3829
            · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 3829; omega)
            · 
              by_cases h39 : i < 3830
              · exact (by omega : 3829 = i) ▸ st_3829_ok
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 3832; omega)
          · 
            by_cases h40 : i < 3833
            · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 3833; omega)
            · 
              by_cases h41 : i < 3834
              · exact (by omega : 3833 = i) ▸ st_3833_ok
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 3836; omega)
        · 
          by_cases h42 : i < 3839
          · 
            by_cases h43 : i < 3837
            · exact (by omega : 3836 = i) ▸ st_3836_ok
            · 
              by_cases h44 : i < 3838
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 3838; omega)
              · exact (by omega : 3838 = i) ▸ st_3838_ok
          · 
            by_cases h45 : i < 3840
            · exact (by omega : 3839 = i) ▸ st_3839_ok
            · 
              by_cases h46 : i < 3842
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 3842; omega)
              · exact (by omega : 3842 = i) ▸ st_3842_ok
  · 
    by_cases h47 : i < 3876
    · 
      by_cases h48 : i < 3858
      · 
        by_cases h49 : i < 3850
        · 
          by_cases h50 : i < 3847
          · 
            by_cases h51 : i < 3845
            · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 3845; omega)
            · 
              by_cases h52 : i < 3846
              · exact (by omega : 3845 = i) ▸ st_3845_ok
              · exact (by omega : 3846 = i) ▸ st_3846_ok
          · 
            by_cases h53 : i < 3848
            · exact (by omega : 3847 = i) ▸ st_3847_ok
            · 
              by_cases h54 : i < 3849
              · exact (by omega : 3848 = i) ▸ st_3848_ok
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 3850; omega)
        · 
          by_cases h55 : i < 3854
          · 
            by_cases h56 : i < 3851
            · exact (by omega : 3850 = i) ▸ st_3850_ok
            · 
              by_cases h57 : i < 3853
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 3853; omega)
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 3854; omega)
          · 
            by_cases h58 : i < 3855
            · exact (by omega : 3854 = i) ▸ st_3854_ok
            · 
              by_cases h59 : i < 3857
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 3857; omega)
              · exact (by omega : 3857 = i) ▸ st_3857_ok
      · 
        by_cases h60 : i < 3866
        · 
          by_cases h61 : i < 3863
          · 
            by_cases h62 : i < 3859
            · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 3859; omega)
            · 
              by_cases h63 : i < 3860
              · exact (by omega : 3859 = i) ▸ st_3859_ok
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 3863; omega)
          · 
            by_cases h64 : i < 3864
            · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 3864; omega)
            · 
              by_cases h65 : i < 3865
              · exact (by omega : 3864 = i) ▸ st_3864_ok
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 3866; omega)
        · 
          by_cases h66 : i < 3871
          · 
            by_cases h67 : i < 3868
            · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 3868; omega)
            · 
              by_cases h68 : i < 3870
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 3870; omega)
              · exact (by omega : 3870 = i) ▸ st_3870_ok
          · 
            by_cases h69 : i < 3873
            · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 3873; omega)
            · 
              by_cases h70 : i < 3874
              · exact (by omega : 3873 = i) ▸ st_3873_ok
              · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 3876; omega)
    · 
      by_cases h71 : i < 3890
      · 
        by_cases h72 : i < 3884
        · 
          by_cases h73 : i < 3881
          · 
            by_cases h74 : i < 3879
            · exact sigma_step_of_checkMoveSlice sl42_ok i (by omega) (by change i < 3879; omega)
            · 
              by_cases h75 : i < 3880
              · exact (by omega : 3879 = i) ▸ st_3879_ok
              · exact sigma_step_of_checkMoveSlice sl43_ok i (by omega) (by change i < 3881; omega)
          · 
            by_cases h76 : i < 3882
            · exact (by omega : 3881 = i) ▸ st_3881_ok
            · 
              by_cases h77 : i < 3883
              · exact (by omega : 3882 = i) ▸ st_3882_ok
              · exact sigma_step_of_checkMoveSlice sl44_ok i (by omega) (by change i < 3884; omega)
        · 
          by_cases h78 : i < 3887
          · 
            by_cases h79 : i < 3885
            · exact (by omega : 3884 = i) ▸ st_3884_ok
            · 
              by_cases h80 : i < 3886
              · exact (by omega : 3885 = i) ▸ st_3885_ok
              · exact (by omega : 3886 = i) ▸ st_3886_ok
          · 
            by_cases h81 : i < 3888
            · exact (by omega : 3887 = i) ▸ st_3887_ok
            · 
              by_cases h82 : i < 3889
              · exact sigma_step_of_checkMoveSlice sl45_ok i (by omega) (by change i < 3889; omega)
              · exact (by omega : 3889 = i) ▸ st_3889_ok
      · 
        by_cases h83 : i < 3899
        · 
          by_cases h84 : i < 3895
          · 
            by_cases h85 : i < 3891
            · exact (by omega : 3890 = i) ▸ st_3890_ok
            · 
              by_cases h86 : i < 3894
              · exact sigma_step_of_checkMoveSlice sl46_ok i (by omega) (by change i < 3894; omega)
              · exact (by omega : 3894 = i) ▸ st_3894_ok
          · 
            by_cases h87 : i < 3897
            · exact sigma_step_of_checkMoveSlice sl47_ok i (by omega) (by change i < 3897; omega)
            · 
              by_cases h88 : i < 3898
              · exact (by omega : 3897 = i) ▸ st_3897_ok
              · exact (by omega : 3898 = i) ▸ st_3898_ok
        · 
          by_cases h89 : i < 3902
          · 
            by_cases h90 : i < 3900
            · exact (by omega : 3899 = i) ▸ st_3899_ok
            · 
              by_cases h91 : i < 3901
              · exact (by omega : 3900 = i) ▸ st_3900_ok
              · exact (by omega : 3901 = i) ▸ st_3901_ok
          · 
            by_cases h92 : i < 3904
            · exact sigma_step_of_checkMoveSlice sl48_ok i (by omega) (by change i < 3904; omega)
            · 
              by_cases h93 : i < 3905
              · exact (by omega : 3904 = i) ▸ st_3904_ok
              · exact sigma_step_of_checkMoveSlice sl49_ok i (by omega) (by change i < 3907; omega)

end SigmaS10P40

end XYXAvoid
