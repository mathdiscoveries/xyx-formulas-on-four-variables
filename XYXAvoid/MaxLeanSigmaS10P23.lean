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
# Pure-Kernel `W_sigma` Verification Part 23 for `S10` (states 2168..2259)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P23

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
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2168 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2169 sl1 = true := rfl

private def st_2170 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def h2 : HereWit := (DF 3)
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_2170 1 [F] h2 = true := rfl
private def t3 : ShortTree := (PR 1 2)
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [F,F] t3 = true := rfl
private def h5 : HereWit := (DF 3)
private theorem h5_ok : checkHereWit certSigmaS10Tbl st_2170 1 [T,F] h5 = true := rfl
private def t6 : ShortTree := (PR 3 0)
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [F,T,F] t6 = true := rfl
private def h8 : HereWit := (DF 1)
private theorem h8_ok : checkHereWit certSigmaS10Tbl st_2170 1 [T,T,F] h8 = true := rfl
private def h10 : HereWit := (DF 3)
private theorem h10_ok : checkHereWit certSigmaS10Tbl st_2170 1 [F,T,T,F] h10 = true := rfl
private def t11 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2720 0 2 0 0 [0,3,1,2,5,4,6,7]))) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 3)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SL (HS (SW 2721 0 2 0 0 [0,3,1,2,5,4,6,7])))) PF) PF)) PF)))
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [F,F,T,T,F] t11 = true := rfl
private def t12 : ShortTree := (PR 3 0)
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [T,F,T,T,F] t12 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [F,T,T,F] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t13 : ShortTree := PF
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [T,T,T,F] t13 = true := rfl
private def t7 : ShortTree := SN (some h8) t9 t13
private theorem t7_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [T,T,F] t7 = true := checkShortTree_node_of h8_ok t9_ok t13_ok
private def t4 : ShortTree := SN (some h5) t6 t7
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t7_ok
private def t1 : ShortTree := SN (some h2) t3 t4
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t4_ok
private def t14 : ShortTree := (PR 3 0)
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [T] t14 = true := rfl
private def t0 : ShortTree := SN none t1 t14
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_2170 1 F [] t0 = true := checkShortTree_node_of rfl t1_ok t14_ok
private theorem st_2170_ok : ∃ st mv, certSigmaS10Tbl.get 2170 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2170) (mv := MF 1 F (LS (SW 2719 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2171 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 0)
private def t15 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 2723 1 0 0 0 [1,0,2,3,4]))) PF))) PF) PF))) (PL 3 1))) (PL 0 0)) (PL 0 0)))
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_2171 0 T [] t15 = true := rfl
private theorem st_2171_ok : ∃ st mv, certSigmaS10Tbl.get 2171 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2171) (mv := MF 0 T (LS (SW 2722 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t15) rfl (checkSigmaMove_freeze_of rfl rfl t15_ok)

private def sl2 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2172 sl2 = true := rfl

private def st_2173 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 1)
private def t17 : ShortTree := (SN (some (DF 3)) (PL 3 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (PL 3 0) (PL 6 2))) PF) PF)))
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_2173 1 T [F] t17 = true := rfl
private def t18 : ShortTree := (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 6 2) (PL 3 0)) (PL 3 0))) (PL 1 1)) (PL 1 1))
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_2173 1 T [T] t18 = true := rfl
private def t16 : ShortTree := SN none t17 t18
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_2173 1 T [] t16 = true := checkShortTree_node_of rfl t17_ok t18_ok
private theorem st_2173_ok : ∃ st mv, certSigmaS10Tbl.get 2173 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2173) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 3),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t16) rfl (checkSigmaMove_freeze_of rfl rfl t16_ok)

private def sl3 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2174 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2175 sl4 = true := rfl

private def st_2176 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def t19 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 5 1))
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_2176 1 T [] t19 = true := rfl
private theorem st_2176_ok : ∃ st mv, certSigmaS10Tbl.get 2176 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2176) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t19) rfl (checkSigmaMove_freeze_of rfl rfl t19_ok)

private def st_2177 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def t20 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (HS (SW 2725 0 2 0 0 [0,2,1,3,4,5,6,7]))) PF))) PF) PF))) (PL 5 1))) (PL 4 0)) (PL 4 0)))
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_2177 1 T [] t20 = true := rfl
private theorem st_2177_ok : ∃ st mv, certSigmaS10Tbl.get 2177 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2177) (mv := MF 1 T (LS (SW 2724 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t20) rfl (checkSigmaMove_freeze_of rfl rfl t20_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LS (SW 2726 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) (PL 2 1))) (PL 0 0)) (PL 0 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2178 sl5 = true := rfl

private def st_2179 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 3)
private def h23 : HereWit := (HS (SW 3728 2 1 0 0 [9,7,6,5,8,4,3,1,0,2]))
private theorem h23_ok : checkHereWit certSigmaS10Tbl st_2179 3 [F] h23 = true := rfl
private def t24 : ShortTree := (PL 7 1)
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [F,F] t24 = true := rfl
private def h26_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T]] [] [F]),(SF [1] [] [F,T,T] [T,F,T,T]),(SF [2] [] [F,T,T] [F,F,T,T])] 3)
private def d27_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d27_tl_ok : checkDesubChildren certSigmaS10Tbl h26_st A0 1 F 3 d27_tl = true := rfl
private def d28_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d28_tl_ok : checkDesubChildren certSigmaS10Tbl h26_st (A0.setP 1 2) 0 T 5 d28_tl = true := rfl
private def d29 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d29_ok : checkDesubTree certSigmaS10Tbl h26_st ((A0.setP 1 2).setS 0 4) d29 = true := rfl
private def d28_l4 : List DesubTree := d29 :: d28_tl
private theorem d28_l4_ok : checkDesubChildren certSigmaS10Tbl h26_st (A0.setP 1 2) 0 T 4 d28_l4 = true := checkDesubChildren_cons_of d29_ok d28_tl_ok
private def d30 : DesubTree := (DG 0 1)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl h26_st ((A0.setP 1 2).setS 0 3) d30 = true := rfl
private def d28_l3 : List DesubTree := d30 :: d28_l4
private theorem d28_l3_ok : checkDesubChildren certSigmaS10Tbl h26_st (A0.setP 1 2) 0 T 3 d28_l3 = true := checkDesubChildren_cons_of d30_ok d28_l4_ok
private def d31 : DesubTree := (DG 0 1)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl h26_st ((A0.setP 1 2).setS 0 2) d31 = true := rfl
private def d28_l2 : List DesubTree := d31 :: d28_l3
private theorem d28_l2_ok : checkDesubChildren certSigmaS10Tbl h26_st (A0.setP 1 2) 0 T 2 d28_l2 = true := checkDesubChildren_cons_of d31_ok d28_l3_ok
private def d32 : DesubTree := (DG 0 1)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl h26_st ((A0.setP 1 2).setS 0 1) d32 = true := rfl
private def d28_l1 : List DesubTree := d32 :: d28_l2
private theorem d28_l1_ok : checkDesubChildren certSigmaS10Tbl h26_st (A0.setP 1 2) 0 T 1 d28_l1 = true := checkDesubChildren_cons_of d32_ok d28_l2_ok
private def d33 : DesubTree := (DG 0 1)
private theorem d33_ok : checkDesubTree certSigmaS10Tbl h26_st ((A0.setP 1 2).setS 0 0) d33 = true := rfl
private def d28_l0 : List DesubTree := d33 :: d28_l1
private theorem d28_l0_ok : checkDesubChildren certSigmaS10Tbl h26_st (A0.setP 1 2) 0 T 0 d28_l0 = true := checkDesubChildren_cons_of d33_ok d28_l1_ok
private def d28 : DesubTree := BS 0 d28_l0
private theorem d28_ok : checkDesubTree certSigmaS10Tbl h26_st (A0.setP 1 2) d28 = true := checkDesubTree_branchS_of rfl d28_l0_ok
private def d27_l2 : List DesubTree := d28 :: d27_tl
private theorem d27_l2_ok : checkDesubChildren certSigmaS10Tbl h26_st A0 1 F 2 d27_l2 = true := checkDesubChildren_cons_of d28_ok d27_tl_ok
private def d34 : DesubTree := (DR 3)
private theorem d34_ok : checkDesubTree certSigmaS10Tbl h26_st (A0.setP 1 1) d34 = true := rfl
private def d27_l1 : List DesubTree := d34 :: d27_l2
private theorem d27_l1_ok : checkDesubChildren certSigmaS10Tbl h26_st A0 1 F 1 d27_l1 = true := checkDesubChildren_cons_of d34_ok d27_l2_ok
private def d35 : DesubTree := (DR 3)
private theorem d35_ok : checkDesubTree certSigmaS10Tbl h26_st (A0.setP 1 0) d35 = true := rfl
private def d27_l0 : List DesubTree := d35 :: d27_l1
private theorem d27_l0_ok : checkDesubChildren certSigmaS10Tbl h26_st A0 1 F 0 d27_l0 = true := checkDesubChildren_cons_of d35_ok d27_l1_ok
private def d27 : DesubTree := BP 1 d27_l0
private theorem d27_ok : checkDesubTree certSigmaS10Tbl h26_st A0 d27 = true := checkDesubTree_branchP_of rfl d27_l0_ok
private def h26 : HereWit := HD d27
private theorem h26_ok : checkHereWit certSigmaS10Tbl st_2179 3 [F,T] h26 = true := checkHereWit_deadDesub_of (st' := h26_st) rfl d27_ok
private def t36 : ShortTree := (PL 2 1)
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [F,T,F] t36 = true := rfl
private def t37 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2728 1 0 2 0 [8,4,3,0,2,1,9,6,5,7]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 2 1) (PL 7 1)) (PL 7 1))) PF) PF)
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [F,T,T] t37 = true := rfl
private def t25 : ShortTree := SN (some h26) t36 t37
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [F,T] t25 = true := checkShortTree_node_of h26_ok t36_ok t37_ok
private def t22 : ShortTree := SN (some h23) t24 t25
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [F] t22 = true := checkShortTree_node_of h23_ok t24_ok t25_ok
private def h39 : HereWit := (DF 2)
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T] h39 = true := rfl
private def h41 : HereWit := (DF 2)
private theorem h41_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F] h41 = true := rfl
private def h43_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T]] [] [F]),(SF [1] [] [T,F,F,T] [T,T,F,F,T]),(SF [2] [] [T,F,F,T] [F,T,F,F,T])] 3)
private def d44_tl : List DesubTree := [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d44_tl_ok : checkDesubChildren certSigmaS10Tbl h43_st A0 1 F 4 d44_tl = true := rfl
private def d45 : DesubTree := (DR 8)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl h43_st (A0.setP 1 3) d45 = true := rfl
private def d44_l3 : List DesubTree := d45 :: d44_tl
private theorem d44_l3_ok : checkDesubChildren certSigmaS10Tbl h43_st A0 1 F 3 d44_l3 = true := checkDesubChildren_cons_of d45_ok d44_tl_ok
private def d46_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d46_tl_ok : checkDesubChildren certSigmaS10Tbl h43_st (A0.setP 1 2) 0 T 5 d46_tl = true := rfl
private def d47 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d47_ok : checkDesubTree certSigmaS10Tbl h43_st ((A0.setP 1 2).setS 0 4) d47 = true := rfl
private def d46_l4 : List DesubTree := d47 :: d46_tl
private theorem d46_l4_ok : checkDesubChildren certSigmaS10Tbl h43_st (A0.setP 1 2) 0 T 4 d46_l4 = true := checkDesubChildren_cons_of d47_ok d46_tl_ok
private def d48 : DesubTree := (DG 0 1)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl h43_st ((A0.setP 1 2).setS 0 3) d48 = true := rfl
private def d46_l3 : List DesubTree := d48 :: d46_l4
private theorem d46_l3_ok : checkDesubChildren certSigmaS10Tbl h43_st (A0.setP 1 2) 0 T 3 d46_l3 = true := checkDesubChildren_cons_of d48_ok d46_l4_ok
private def d49 : DesubTree := (DG 0 1)
private theorem d49_ok : checkDesubTree certSigmaS10Tbl h43_st ((A0.setP 1 2).setS 0 2) d49 = true := rfl
private def d46_l2 : List DesubTree := d49 :: d46_l3
private theorem d46_l2_ok : checkDesubChildren certSigmaS10Tbl h43_st (A0.setP 1 2) 0 T 2 d46_l2 = true := checkDesubChildren_cons_of d49_ok d46_l3_ok
private def d50 : DesubTree := (DG 0 1)
private theorem d50_ok : checkDesubTree certSigmaS10Tbl h43_st ((A0.setP 1 2).setS 0 1) d50 = true := rfl
private def d46_l1 : List DesubTree := d50 :: d46_l2
private theorem d46_l1_ok : checkDesubChildren certSigmaS10Tbl h43_st (A0.setP 1 2) 0 T 1 d46_l1 = true := checkDesubChildren_cons_of d50_ok d46_l2_ok
private def d51 : DesubTree := (DG 0 1)
private theorem d51_ok : checkDesubTree certSigmaS10Tbl h43_st ((A0.setP 1 2).setS 0 0) d51 = true := rfl
private def d46_l0 : List DesubTree := d51 :: d46_l1
private theorem d46_l0_ok : checkDesubChildren certSigmaS10Tbl h43_st (A0.setP 1 2) 0 T 0 d46_l0 = true := checkDesubChildren_cons_of d51_ok d46_l1_ok
private def d46 : DesubTree := BS 0 d46_l0
private theorem d46_ok : checkDesubTree certSigmaS10Tbl h43_st (A0.setP 1 2) d46 = true := checkDesubTree_branchS_of rfl d46_l0_ok
private def d44_l2 : List DesubTree := d46 :: d44_l3
private theorem d44_l2_ok : checkDesubChildren certSigmaS10Tbl h43_st A0 1 F 2 d44_l2 = true := checkDesubChildren_cons_of d46_ok d44_l3_ok
private def d52 : DesubTree := (DR 3)
private theorem d52_ok : checkDesubTree certSigmaS10Tbl h43_st (A0.setP 1 1) d52 = true := rfl
private def d44_l1 : List DesubTree := d52 :: d44_l2
private theorem d44_l1_ok : checkDesubChildren certSigmaS10Tbl h43_st A0 1 F 1 d44_l1 = true := checkDesubChildren_cons_of d52_ok d44_l2_ok
private def d53 : DesubTree := (DR 3)
private theorem d53_ok : checkDesubTree certSigmaS10Tbl h43_st (A0.setP 1 0) d53 = true := rfl
private def d44_l0 : List DesubTree := d53 :: d44_l1
private theorem d44_l0_ok : checkDesubChildren certSigmaS10Tbl h43_st A0 1 F 0 d44_l0 = true := checkDesubChildren_cons_of d53_ok d44_l1_ok
private def d44 : DesubTree := BP 1 d44_l0
private theorem d44_ok : checkDesubTree certSigmaS10Tbl h43_st A0 d44 = true := checkDesubTree_branchP_of rfl d44_l0_ok
private def h43 : HereWit := HD d44
private theorem h43_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F] h43 = true := checkHereWit_deadDesub_of (st' := h43_st) rfl d44_ok
private def t54 : ShortTree := PF
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,F] t54 = true := rfl
private def h56 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h56_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T] h56 = true := rfl
private def h58 : HereWit := (HS (SW 2729 1 0 2 0 [8,4,3,0,2,1,9,6,5,7]))
private theorem h58_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,F] h58 = true := rfl
private def t59 : ShortTree := (PL 7 1)
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,F] t59 = true := rfl
private def h61_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [2] [] [T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T])] 3)
private def d62_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d62_tl_ok : checkDesubChildren certSigmaS10Tbl h61_st A0 1 T 1 d62_tl = true := rfl
private def d63_tl : List DesubTree := [(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DR 0),(DR 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3),(DR 3),(DG 4 0)])]
private theorem d63_tl_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setS 1 0) 0 F 4 d63_tl = true := rfl
private def d64 : DesubTree := (DG 0 0)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl h61_st ((A0.setS 1 0).setP 0 3) d64 = true := rfl
private def d63_l3 : List DesubTree := d64 :: d63_tl
private theorem d63_l3_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setS 1 0) 0 F 3 d63_l3 = true := checkDesubChildren_cons_of d64_ok d63_tl_ok
private def d65 : DesubTree := (DG 0 0)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl h61_st ((A0.setS 1 0).setP 0 2) d65 = true := rfl
private def d63_l2 : List DesubTree := d65 :: d63_l3
private theorem d63_l2_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setS 1 0) 0 F 2 d63_l2 = true := checkDesubChildren_cons_of d65_ok d63_l3_ok
private def d66 : DesubTree := (DR 0)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl h61_st ((A0.setS 1 0).setP 0 1) d66 = true := rfl
private def d63_l1 : List DesubTree := d66 :: d63_l2
private theorem d63_l1_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setS 1 0) 0 F 1 d63_l1 = true := checkDesubChildren_cons_of d66_ok d63_l2_ok
private def d67 : DesubTree := (DR 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl h61_st ((A0.setS 1 0).setP 0 0) d67 = true := rfl
private def d63_l0 : List DesubTree := d67 :: d63_l1
private theorem d63_l0_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setS 1 0) 0 F 0 d63_l0 = true := checkDesubChildren_cons_of d67_ok d63_l1_ok
private def d63 : DesubTree := BP 0 d63_l0
private theorem d63_ok : checkDesubTree certSigmaS10Tbl h61_st (A0.setS 1 0) d63 = true := checkDesubTree_branchP_of rfl d63_l0_ok
private def d62_l0 : List DesubTree := d63 :: d62_tl
private theorem d62_l0_ok : checkDesubChildren certSigmaS10Tbl h61_st A0 1 T 0 d62_l0 = true := checkDesubChildren_cons_of d63_ok d62_tl_ok
private def d62 : DesubTree := BS 1 d62_l0
private theorem d62_ok : checkDesubTree certSigmaS10Tbl h61_st A0 d62 = true := checkDesubTree_branchS_of rfl d62_l0_ok
private def h61 : HereWit := HD d62
private theorem h61_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,F,T] h61 = true := checkHereWit_deadDesub_of (st' := h61_st) rfl d62_ok
private def t68 : ShortTree := PF
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T,F] t68 = true := rfl
private def h70 : HereWit := (DF 2)
private theorem h70_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,F,T,T] h70 = true := rfl
private def h72 : HereWit := (DF 2)
private theorem h72_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,F,T,T,F] h72 = true := rfl
private def h74 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 8),(DR 8),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]))
private theorem h74_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,F,T,T,F,F] h74 = true := rfl
private def t75 : ShortTree := PF
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T,T,F,F,F] t75 = true := rfl
private def h77 : HereWit := (HD (BS 1 [(DL 8),(BP 0 [(DR 0),(DR 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]))
private theorem h77_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,F,T,T,F,F,T] h77 = true := rfl
private def t78 : ShortTree := (PL 2 1)
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T,T,F,F,T,F] t78 = true := rfl
private def t79 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T,T,F,F,T,T] t79 = true := rfl
private def t76 : ShortTree := SN (some h77) t78 t79
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T,T,F,F,T] t76 = true := checkShortTree_node_of h77_ok t78_ok t79_ok
private def t73 : ShortTree := SN (some h74) t75 t76
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T,T,F,F] t73 = true := checkShortTree_node_of h74_ok t75_ok t76_ok
private def t80 : ShortTree := PF
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T,T,F,T] t80 = true := rfl
private def t71 : ShortTree := SN (some h72) t73 t80
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T,T,F] t71 = true := checkShortTree_node_of h72_ok t73_ok t80_ok
private def t81 : ShortTree := PF
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T,T,T] t81 = true := rfl
private def t69 : ShortTree := SN (some h70) t71 t81
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T,T] t69 = true := checkShortTree_node_of h70_ok t71_ok t81_ok
private def t60 : ShortTree := SN (some h61) t68 t69
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F,T] t60 = true := checkShortTree_node_of h61_ok t68_ok t69_ok
private def t57 : ShortTree := SN (some h58) t59 t60
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,F] t57 = true := checkShortTree_node_of h58_ok t59_ok t60_ok
private def h83 : HereWit := (DF 2)
private theorem h83_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,T] h83 = true := rfl
private def h85 : HereWit := (DF 2)
private theorem h85_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,T,F] h85 = true := rfl
private def h87_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F,T])] 3)
private def d88_tl : List DesubTree := [(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8),(DL 8)]
private theorem d88_tl_ok : checkDesubChildren certSigmaS10Tbl h87_st A0 1 T 1 d88_tl = true := rfl
private def d89_tl : List DesubTree := [(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DR 0),(DR 0),(BP 1 [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3),(DR 3),(DG 4 0)])]
private theorem d89_tl_ok : checkDesubChildren certSigmaS10Tbl h87_st (A0.setS 1 0) 0 F 4 d89_tl = true := rfl
private def d90 : DesubTree := (DG 0 0)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl h87_st ((A0.setS 1 0).setP 0 3) d90 = true := rfl
private def d89_l3 : List DesubTree := d90 :: d89_tl
private theorem d89_l3_ok : checkDesubChildren certSigmaS10Tbl h87_st (A0.setS 1 0) 0 F 3 d89_l3 = true := checkDesubChildren_cons_of d90_ok d89_tl_ok
private def d91 : DesubTree := (DG 0 0)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl h87_st ((A0.setS 1 0).setP 0 2) d91 = true := rfl
private def d89_l2 : List DesubTree := d91 :: d89_l3
private theorem d89_l2_ok : checkDesubChildren certSigmaS10Tbl h87_st (A0.setS 1 0) 0 F 2 d89_l2 = true := checkDesubChildren_cons_of d91_ok d89_l3_ok
private def d92 : DesubTree := (DR 0)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl h87_st ((A0.setS 1 0).setP 0 1) d92 = true := rfl
private def d89_l1 : List DesubTree := d92 :: d89_l2
private theorem d89_l1_ok : checkDesubChildren certSigmaS10Tbl h87_st (A0.setS 1 0) 0 F 1 d89_l1 = true := checkDesubChildren_cons_of d92_ok d89_l2_ok
private def d93 : DesubTree := (DR 0)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl h87_st ((A0.setS 1 0).setP 0 0) d93 = true := rfl
private def d89_l0 : List DesubTree := d93 :: d89_l1
private theorem d89_l0_ok : checkDesubChildren certSigmaS10Tbl h87_st (A0.setS 1 0) 0 F 0 d89_l0 = true := checkDesubChildren_cons_of d93_ok d89_l1_ok
private def d89 : DesubTree := BP 0 d89_l0
private theorem d89_ok : checkDesubTree certSigmaS10Tbl h87_st (A0.setS 1 0) d89 = true := checkDesubTree_branchP_of rfl d89_l0_ok
private def d88_l0 : List DesubTree := d89 :: d88_tl
private theorem d88_l0_ok : checkDesubChildren certSigmaS10Tbl h87_st A0 1 T 0 d88_l0 = true := checkDesubChildren_cons_of d89_ok d88_tl_ok
private def d88 : DesubTree := BS 1 d88_l0
private theorem d88_ok : checkDesubTree certSigmaS10Tbl h87_st A0 d88 = true := checkDesubTree_branchS_of rfl d88_l0_ok
private def h87 : HereWit := HD d88
private theorem h87_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,T,F,F] h87 = true := checkHereWit_deadDesub_of (st' := h87_st) rfl d88_ok
private def t94 : ShortTree := PF
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F,F,F] t94 = true := rfl
private def h96 : HereWit := (DF 2)
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,T,F,F,T] h96 = true := rfl
private def h98 : HereWit := (DF 2)
private theorem h98_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,T,F,F,T,F] h98 = true := rfl
private def h100_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T])] 3)
private def d101_tl : List DesubTree := [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 3),(DR 3),(DR 8)]
private theorem d101_tl_ok : checkDesubChildren certSigmaS10Tbl h100_st A0 1 F 4 d101_tl = true := rfl
private def d102 : DesubTree := (DR 8)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl h100_st (A0.setP 1 3) d102 = true := rfl
private def d101_l3 : List DesubTree := d102 :: d101_tl
private theorem d101_l3_ok : checkDesubChildren certSigmaS10Tbl h100_st A0 1 F 3 d101_l3 = true := checkDesubChildren_cons_of d102_ok d101_tl_ok
private def d103 : DesubTree := (DR 8)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl h100_st (A0.setP 1 2) d103 = true := rfl
private def d101_l2 : List DesubTree := d103 :: d101_l3
private theorem d101_l2_ok : checkDesubChildren certSigmaS10Tbl h100_st A0 1 F 2 d101_l2 = true := checkDesubChildren_cons_of d103_ok d101_l3_ok
private def d104 : DesubTree := (DR 3)
private theorem d104_ok : checkDesubTree certSigmaS10Tbl h100_st (A0.setP 1 1) d104 = true := rfl
private def d101_l1 : List DesubTree := d104 :: d101_l2
private theorem d101_l1_ok : checkDesubChildren certSigmaS10Tbl h100_st A0 1 F 1 d101_l1 = true := checkDesubChildren_cons_of d104_ok d101_l2_ok
private def d105 : DesubTree := (DR 3)
private theorem d105_ok : checkDesubTree certSigmaS10Tbl h100_st (A0.setP 1 0) d105 = true := rfl
private def d101_l0 : List DesubTree := d105 :: d101_l1
private theorem d101_l0_ok : checkDesubChildren certSigmaS10Tbl h100_st A0 1 F 0 d101_l0 = true := checkDesubChildren_cons_of d105_ok d101_l1_ok
private def d101 : DesubTree := BP 1 d101_l0
private theorem d101_ok : checkDesubTree certSigmaS10Tbl h100_st A0 d101 = true := checkDesubTree_branchP_of rfl d101_l0_ok
private def h100 : HereWit := HD d101
private theorem h100_ok : checkHereWit certSigmaS10Tbl st_2179 3 [T,F,F,T,T,F,F,T,F,F] h100 = true := checkHereWit_deadDesub_of (st' := h100_st) rfl d101_ok
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F,F,T,F,F,F] t106 = true := rfl
private def t107 : ShortTree := (SN (some (DF 7)) (SL (HS (SW 2730 1 0 2 0 [8,4,3,0,2,1,9,6,5,7]))) (PL 7 1))
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F,F,T,F,F,T] t107 = true := rfl
private def t99 : ShortTree := SN (some h100) t106 t107
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F,F,T,F,F] t99 = true := checkShortTree_node_of h100_ok t106_ok t107_ok
private def t108 : ShortTree := PF
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F,F,T,F,T] t108 = true := rfl
private def t97 : ShortTree := SN (some h98) t99 t108
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F,F,T,F] t97 = true := checkShortTree_node_of h98_ok t99_ok t108_ok
private def t109 : ShortTree := PF
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F,F,T,T] t109 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t109
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F,F,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t109_ok
private def t86 : ShortTree := SN (some h87) t94 t95
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F,F] t86 = true := checkShortTree_node_of h87_ok t94_ok t95_ok
private def t110 : ShortTree := PF
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F,T] t110 = true := rfl
private def t84 : ShortTree := SN (some h85) t86 t110
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,F] t84 = true := checkShortTree_node_of h85_ok t86_ok t110_ok
private def t111 : ShortTree := PF
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T,T] t111 = true := rfl
private def t82 : ShortTree := SN (some h83) t84 t111
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T,T] t82 = true := checkShortTree_node_of h83_ok t84_ok t111_ok
private def t55 : ShortTree := SN (some h56) t57 t82
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F,T] t55 = true := checkShortTree_node_of h56_ok t57_ok t82_ok
private def t42 : ShortTree := SN (some h43) t54 t55
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,F] t42 = true := checkShortTree_node_of h43_ok t54_ok t55_ok
private def t112 : ShortTree := (PL 2 1)
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F,T] t112 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t112
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t112_ok
private def t113 : ShortTree := (PL 2 1)
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T,T] t113 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t113
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [T] t38 = true := checkShortTree_node_of h39_ok t40_ok t113_ok
private def t21 : ShortTree := SN none t22 t38
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_2179 3 T [] t21 = true := checkShortTree_node_of rfl t22_ok t38_ok
private theorem st_2179_ok : ∃ st mv, certSigmaS10Tbl.get 2179 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2179) (mv := MF 3 T (LS (SW 2727 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) t21) rfl (checkSigmaMove_freeze_of rfl rfl t21_ok)

private def st_2180 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 1)
private def t115 : ShortTree := (PL 9 1)
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [F] t115 = true := rfl
private def h117 : HereWit := (DF 3)
private theorem h117_ok : checkHereWit certSigmaS10Tbl st_2180 2 [T] h117 = true := rfl
private def h119 : HereWit := (DF 3)
private theorem h119_ok : checkHereWit certSigmaS10Tbl st_2180 2 [T,F] h119 = true := rfl
private def h121 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h121_ok : checkHereWit certSigmaS10Tbl st_2180 2 [T,F,F] h121 = true := rfl
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T,F,F,F] t122 = true := rfl
private def h124 : HereWit := (DF 7)
private theorem h124_ok : checkHereWit certSigmaS10Tbl st_2180 2 [T,F,F,T] h124 = true := rfl
private def t125 : ShortTree := (SN (some (DF 7)) (PL 6 1) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T,F,F,T,F] t125 = true := rfl
private def h127 : HereWit := (DF 3)
private theorem h127_ok : checkHereWit certSigmaS10Tbl st_2180 2 [T,F,F,T,T] h127 = true := rfl
private def t128 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 6)) (SL (DF 7)) (PL 6 1))) PF) PF)) PF)
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T,F,F,T,T,F] t128 = true := rfl
private def t129 : ShortTree := PF
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T,F,F,T,T,T] t129 = true := rfl
private def t126 : ShortTree := SN (some h127) t128 t129
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T,F,F,T,T] t126 = true := checkShortTree_node_of h127_ok t128_ok t129_ok
private def t123 : ShortTree := SN (some h124) t125 t126
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T,F,F,T] t123 = true := checkShortTree_node_of h124_ok t125_ok t126_ok
private def t120 : ShortTree := SN (some h121) t122 t123
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T,F,F] t120 = true := checkShortTree_node_of h121_ok t122_ok t123_ok
private def t130 : ShortTree := (PL 3 1)
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T,F,T] t130 = true := rfl
private def t118 : ShortTree := SN (some h119) t120 t130
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T,F] t118 = true := checkShortTree_node_of h119_ok t120_ok t130_ok
private def t131 : ShortTree := (PL 3 1)
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T,T] t131 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t131
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [T] t116 = true := checkShortTree_node_of h117_ok t118_ok t131_ok
private def t114 : ShortTree := SN none t115 t116
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_2180 2 T [] t114 = true := checkShortTree_node_of rfl t115_ok t116_ok
private theorem st_2180_ok : ∃ st mv, certSigmaS10Tbl.get 2180 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2180) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t114) rfl (checkSigmaMove_freeze_of rfl rfl t114_ok)

private def sl6 : List SigmaMove := [
  (MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2181 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 2 T (LS (SW 2731 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 7)) (PL 6 1) (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 6)) (PL 7 0) (PL 6 1))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0))) (PL 3 1)) (PL 3 1))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2182 sl7 = true := rfl

private def st_2183 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T] [T,T,F,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T]] [] [T])] 1)
private def lst_2183 : SState := ⟨st_2183.frags, setBit4 st_2183.lmask 2⟩
private def d132_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d132_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2183 A0 0 F 5 d132_tl = true := rfl
private def d133_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d133_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2183 (A0.setP 0 4) 0 T 5 d133_tl = true := rfl
private def d134 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d134_ok : checkDesubTree certSigmaS10Tbl lst_2183 ((A0.setP 0 4).setS 0 4) d134 = true := rfl
private def d133_l4 : List DesubTree := d134 :: d133_tl
private theorem d133_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2183 (A0.setP 0 4) 0 T 4 d133_l4 = true := checkDesubChildren_cons_of d134_ok d133_tl_ok
private def d135 : DesubTree := (DL 0)
private theorem d135_ok : checkDesubTree certSigmaS10Tbl lst_2183 ((A0.setP 0 4).setS 0 3) d135 = true := rfl
private def d133_l3 : List DesubTree := d135 :: d133_l4
private theorem d133_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2183 (A0.setP 0 4) 0 T 3 d133_l3 = true := checkDesubChildren_cons_of d135_ok d133_l4_ok
private def d136 : DesubTree := (DL 0)
private theorem d136_ok : checkDesubTree certSigmaS10Tbl lst_2183 ((A0.setP 0 4).setS 0 2) d136 = true := rfl
private def d133_l2 : List DesubTree := d136 :: d133_l3
private theorem d133_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2183 (A0.setP 0 4) 0 T 2 d133_l2 = true := checkDesubChildren_cons_of d136_ok d133_l3_ok
private def d137 : DesubTree := (DL 0)
private theorem d137_ok : checkDesubTree certSigmaS10Tbl lst_2183 ((A0.setP 0 4).setS 0 1) d137 = true := rfl
private def d133_l1 : List DesubTree := d137 :: d133_l2
private theorem d133_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2183 (A0.setP 0 4) 0 T 1 d133_l1 = true := checkDesubChildren_cons_of d137_ok d133_l2_ok
private def d138 : DesubTree := (DG 1 0)
private theorem d138_ok : checkDesubTree certSigmaS10Tbl lst_2183 ((A0.setP 0 4).setS 0 0) d138 = true := rfl
private def d133_l0 : List DesubTree := d138 :: d133_l1
private theorem d133_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2183 (A0.setP 0 4) 0 T 0 d133_l0 = true := checkDesubChildren_cons_of d138_ok d133_l1_ok
private def d133 : DesubTree := BS 0 d133_l0
private theorem d133_ok : checkDesubTree certSigmaS10Tbl lst_2183 (A0.setP 0 4) d133 = true := checkDesubTree_branchS_of rfl d133_l0_ok
private def d132_l4 : List DesubTree := d133 :: d132_tl
private theorem d132_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2183 A0 0 F 4 d132_l4 = true := checkDesubChildren_cons_of d133_ok d132_tl_ok
private def d139 : DesubTree := (DR 0)
private theorem d139_ok : checkDesubTree certSigmaS10Tbl lst_2183 (A0.setP 0 3) d139 = true := rfl
private def d132_l3 : List DesubTree := d139 :: d132_l4
private theorem d132_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2183 A0 0 F 3 d132_l3 = true := checkDesubChildren_cons_of d139_ok d132_l4_ok
private def d140 : DesubTree := (BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d140_ok : checkDesubTree certSigmaS10Tbl lst_2183 (A0.setP 0 2) d140 = true := rfl
private def d132_l2 : List DesubTree := d140 :: d132_l3
private theorem d132_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2183 A0 0 F 2 d132_l2 = true := checkDesubChildren_cons_of d140_ok d132_l3_ok
private def d141 : DesubTree := (DR 0)
private theorem d141_ok : checkDesubTree certSigmaS10Tbl lst_2183 (A0.setP 0 1) d141 = true := rfl
private def d132_l1 : List DesubTree := d141 :: d132_l2
private theorem d132_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2183 A0 0 F 1 d132_l1 = true := checkDesubChildren_cons_of d141_ok d132_l2_ok
private def d142 : DesubTree := (DR 0)
private theorem d142_ok : checkDesubTree certSigmaS10Tbl lst_2183 (A0.setP 0 0) d142 = true := rfl
private def d132_l0 : List DesubTree := d142 :: d132_l1
private theorem d132_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2183 A0 0 F 0 d132_l0 = true := checkDesubChildren_cons_of d142_ok d132_l1_ok
private def d132 : DesubTree := BP 0 d132_l0
private theorem d132_ok : checkDesubTree certSigmaS10Tbl lst_2183 A0 d132 = true := checkDesubTree_branchP_of rfl d132_l0_ok
private def t143 : ShortTree := (SN none (SN (some (HS (SW 3865 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PL 6 1) (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 6)) (PL 9 1) (PL 6 1))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0))) (PL 3 1)) (PL 3 1)))
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_2183 2 T [] t143 = true := rfl
private theorem st_2183_ok : ∃ st mv, certSigmaS10Tbl.get 2183 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2183) (mv := MF 2 T (LD d132) t143) rfl (checkSigmaMove_freeze_of rfl d132_ok t143_ok)

private def sl8 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 2184 sl8 = true := rfl

private def st_2185 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 1)
private def t144 : ShortTree := (SN none (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 9 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 6)) (SL (HS (SW 2733 0 1 0 0 [0,1,3,2,7,4,5,6]))) (PL 6 1))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1)))
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_2185 2 T [] t144 = true := rfl
private theorem st_2185_ok : ∃ st mv, certSigmaS10Tbl.get 2185 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2185) (mv := MF 2 T (LS (SW 2732 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t144) rfl (checkSigmaMove_freeze_of rfl rfl t144_ok)

private def sl9 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 2186 sl9 = true := rfl

private def st_2187 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 1)
private def t145 : ShortTree := (SN none (PL 9 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0))) (PL 3 1)) (PL 3 1)))
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_2187 2 T [] t145 = true := rfl
private theorem st_2187_ok : ∃ st mv, certSigmaS10Tbl.get 2187 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2187) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t145) rfl (checkSigmaMove_freeze_of rfl rfl t145_ok)

private def sl10 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 2188 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 2189 sl11 = true := rfl

private def st_2190 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def lst_2190 : SState := ⟨st_2190.frags, setBit4 st_2190.lmask 1⟩
private def d146_tl : List DesubTree := [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d146_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2190 A0 0 F 4 d146_tl = true := rfl
private def d147 : DesubTree := (DR 0)
private theorem d147_ok : checkDesubTree certSigmaS10Tbl lst_2190 (A0.setP 0 3) d147 = true := rfl
private def d146_l3 : List DesubTree := d147 :: d146_tl
private theorem d146_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2190 A0 0 F 3 d146_l3 = true := checkDesubChildren_cons_of d147_ok d146_tl_ok
private def d148 : DesubTree := (DR 0)
private theorem d148_ok : checkDesubTree certSigmaS10Tbl lst_2190 (A0.setP 0 2) d148 = true := rfl
private def d146_l2 : List DesubTree := d148 :: d146_l3
private theorem d146_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2190 A0 0 F 2 d146_l2 = true := checkDesubChildren_cons_of d148_ok d146_l3_ok
private def d149 : DesubTree := (DR 0)
private theorem d149_ok : checkDesubTree certSigmaS10Tbl lst_2190 (A0.setP 0 1) d149 = true := rfl
private def d146_l1 : List DesubTree := d149 :: d146_l2
private theorem d146_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2190 A0 0 F 1 d146_l1 = true := checkDesubChildren_cons_of d149_ok d146_l2_ok
private def d150 : DesubTree := (DR 0)
private theorem d150_ok : checkDesubTree certSigmaS10Tbl lst_2190 (A0.setP 0 0) d150 = true := rfl
private def d146_l0 : List DesubTree := d150 :: d146_l1
private theorem d146_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2190 A0 0 F 0 d146_l0 = true := checkDesubChildren_cons_of d150_ok d146_l1_ok
private def d146 : DesubTree := BP 0 d146_l0
private theorem d146_ok : checkDesubTree certSigmaS10Tbl lst_2190 A0 d146 = true := checkDesubTree_branchP_of rfl d146_l0_ok
private def h153 : HereWit := (DF 5)
private theorem h153_ok : checkHereWit certSigmaS10Tbl st_2190 1 [F] h153 = true := rfl
private def t154 : ShortTree := (PL 5 1)
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_2190 1 T [F,F] t154 = true := rfl
private def h156 : HereWit := (DF 2)
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_2190 1 [F,T] h156 = true := rfl
private def t157 : ShortTree := (PL 2 1)
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_2190 1 T [F,T,F] t157 = true := rfl
private def t158 : ShortTree := (SN (some (DF 5)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) (PL 5 1))) PF) PF)
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_2190 1 T [F,T,T] t158 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t158
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_2190 1 T [F,T] t155 = true := checkShortTree_node_of h156_ok t157_ok t158_ok
private def t152 : ShortTree := SN (some h153) t154 t155
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_2190 1 T [F] t152 = true := checkShortTree_node_of h153_ok t154_ok t155_ok
private def t159 : ShortTree := (PL 5 1)
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2190 1 T [T] t159 = true := rfl
private def t151 : ShortTree := SN none t152 t159
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_2190 1 T [] t151 = true := checkShortTree_node_of rfl t152_ok t159_ok
private theorem st_2190_ok : ∃ st mv, certSigmaS10Tbl.get 2190 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2190) (mv := MF 1 T (LD d146) t151) rfl (checkSigmaMove_freeze_of rfl d146_ok t151_ok)

private def st_2191 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t160 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (HS (SW 2735 0 1 0 0 [0,3,1,2,7,4,6,5]))) (PR 7 0) (SN (some (DF 3)) (SN (some (DF 6)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 7 0))
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_2191 2 F [] t160 = true := rfl
private theorem st_2191_ok : ∃ st mv, certSigmaS10Tbl.get 2191 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2191) (mv := MF 2 F (LS (SW 2734 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t160) rfl (checkSigmaMove_freeze_of rfl rfl t160_ok)

private def st_2192 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [F,T] [F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def lst_2192 : SState := ⟨st_2192.frags, setBit4 st_2192.lmask 1⟩
private def d161_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d161_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2192 A0 0 F 3 d161_tl = true := rfl
private def d162_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d162_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2192 (A0.setP 0 2) 1 T 5 d162_tl = true := rfl
private def d163 : DesubTree := (BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d163_ok : checkDesubTree certSigmaS10Tbl lst_2192 ((A0.setP 0 2).setS 1 4) d163 = true := rfl
private def d162_l4 : List DesubTree := d163 :: d162_tl
private theorem d162_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2192 (A0.setP 0 2) 1 T 4 d162_l4 = true := checkDesubChildren_cons_of d163_ok d162_tl_ok
private def d164 : DesubTree := (DG 2 0)
private theorem d164_ok : checkDesubTree certSigmaS10Tbl lst_2192 ((A0.setP 0 2).setS 1 3) d164 = true := rfl
private def d162_l3 : List DesubTree := d164 :: d162_l4
private theorem d162_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2192 (A0.setP 0 2) 1 T 3 d162_l3 = true := checkDesubChildren_cons_of d164_ok d162_l4_ok
private def d165 : DesubTree := (DG 2 0)
private theorem d165_ok : checkDesubTree certSigmaS10Tbl lst_2192 ((A0.setP 0 2).setS 1 2) d165 = true := rfl
private def d162_l2 : List DesubTree := d165 :: d162_l3
private theorem d162_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2192 (A0.setP 0 2) 1 T 2 d162_l2 = true := checkDesubChildren_cons_of d165_ok d162_l3_ok
private def d166 : DesubTree := (DG 2 0)
private theorem d166_ok : checkDesubTree certSigmaS10Tbl lst_2192 ((A0.setP 0 2).setS 1 1) d166 = true := rfl
private def d162_l1 : List DesubTree := d166 :: d162_l2
private theorem d162_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2192 (A0.setP 0 2) 1 T 1 d162_l1 = true := checkDesubChildren_cons_of d166_ok d162_l2_ok
private def d167 : DesubTree := (DG 2 0)
private theorem d167_ok : checkDesubTree certSigmaS10Tbl lst_2192 ((A0.setP 0 2).setS 1 0) d167 = true := rfl
private def d162_l0 : List DesubTree := d167 :: d162_l1
private theorem d162_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2192 (A0.setP 0 2) 1 T 0 d162_l0 = true := checkDesubChildren_cons_of d167_ok d162_l1_ok
private def d162 : DesubTree := BS 1 d162_l0
private theorem d162_ok : checkDesubTree certSigmaS10Tbl lst_2192 (A0.setP 0 2) d162 = true := checkDesubTree_branchS_of rfl d162_l0_ok
private def d161_l2 : List DesubTree := d162 :: d161_tl
private theorem d161_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2192 A0 0 F 2 d161_l2 = true := checkDesubChildren_cons_of d162_ok d161_tl_ok
private def d168 : DesubTree := (DR 0)
private theorem d168_ok : checkDesubTree certSigmaS10Tbl lst_2192 (A0.setP 0 1) d168 = true := rfl
private def d161_l1 : List DesubTree := d168 :: d161_l2
private theorem d161_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2192 A0 0 F 1 d161_l1 = true := checkDesubChildren_cons_of d168_ok d161_l2_ok
private def d169 : DesubTree := (DR 0)
private theorem d169_ok : checkDesubTree certSigmaS10Tbl lst_2192 (A0.setP 0 0) d169 = true := rfl
private def d161_l0 : List DesubTree := d169 :: d161_l1
private theorem d161_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2192 A0 0 F 0 d161_l0 = true := checkDesubChildren_cons_of d169_ok d161_l1_ok
private def d161 : DesubTree := BP 0 d161_l0
private theorem d161_ok : checkDesubTree certSigmaS10Tbl lst_2192 A0 d161 = true := checkDesubTree_branchP_of rfl d161_l0_ok
private def h172 : HereWit := (DF 3)
private theorem h172_ok : checkHereWit certSigmaS10Tbl st_2192 1 [F] h172 = true := rfl
private def h174 : HereWit := (DF 5)
private theorem h174_ok : checkHereWit certSigmaS10Tbl st_2192 1 [F,F] h174 = true := rfl
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [F,F,F] t175 = true := rfl
private def h177 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_2192 1 [T,F,F] h177 = true := rfl
private def t178 : ShortTree := (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 5)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 3),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 2)) (SL (DF 3)) PF) (SN (some (DF 2)) (SL (DF 5)) PF))) PF) PF))) PF)
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [F,T,F,F] t178 = true := rfl
private def h180 : HereWit := (DF 2)
private theorem h180_ok : checkHereWit certSigmaS10Tbl st_2192 1 [T,T,F,F] h180 = true := rfl
private def h182 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h182_ok : checkHereWit certSigmaS10Tbl st_2192 1 [F,T,T,F,F] h182 = true := rfl
private def t183 : ShortTree := (PR 3 0)
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [F,F,T,T,F,F] t183 = true := rfl
private def t184 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SL (DF 5))) PF) (PR 3 0))) PF) PF)
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [T,F,T,T,F,F] t184 = true := rfl
private def t181 : ShortTree := SN (some h182) t183 t184
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [F,T,T,F,F] t181 = true := checkShortTree_node_of h182_ok t183_ok t184_ok
private def t185 : ShortTree := PF
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [T,T,T,F,F] t185 = true := rfl
private def t179 : ShortTree := SN (some h180) t181 t185
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [T,T,F,F] t179 = true := checkShortTree_node_of h180_ok t181_ok t185_ok
private def t176 : ShortTree := SN (some h177) t178 t179
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [T,F,F] t176 = true := checkShortTree_node_of h177_ok t178_ok t179_ok
private def t173 : ShortTree := SN (some h174) t175 t176
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [F,F] t173 = true := checkShortTree_node_of h174_ok t175_ok t176_ok
private def t186 : ShortTree := (PR 3 0)
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [T,F] t186 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t186
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [F] t171 = true := checkShortTree_node_of h172_ok t173_ok t186_ok
private def t187 : ShortTree := (PR 3 0)
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [T] t187 = true := rfl
private def t170 : ShortTree := SN none t171 t187
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_2192 1 F [] t170 = true := checkShortTree_node_of rfl t171_ok t187_ok
private theorem st_2192_ok : ∃ st mv, certSigmaS10Tbl.get 2192 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2192) (mv := MF 1 F (LD d161) t170) rfl (checkSigmaMove_freeze_of rfl d161_ok t170_ok)

private def sl12 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 2193 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 2194 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 7),(DG 2 0),(DG 2 0),(DL 7),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 2195 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 2 T (LS (SW 2736 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])) (SN none (SN (some (DF 7)) (PL 6 1) (SN (some (DF 7)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 7)) PF (SN (some (DF 6)) (PL 7 0) (PL 6 1))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0))) (PL 2 1)) (PL 2 1))))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 2196 sl15 = true := rfl

private def st_2197 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T] [F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T]] [] [F])] 1)
private def lst_2197 : SState := ⟨st_2197.frags, setBit4 st_2197.lmask 1⟩
private def d188_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d188_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2197 A0 0 F 3 d188_tl = true := rfl
private def d189_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DR 3)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d189_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2197 (A0.setP 0 2) 1 T 5 d189_tl = true := rfl
private def d190 : DesubTree := (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DR 3)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d190_ok : checkDesubTree certSigmaS10Tbl lst_2197 ((A0.setP 0 2).setS 1 4) d190 = true := rfl
private def d189_l4 : List DesubTree := d190 :: d189_tl
private theorem d189_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2197 (A0.setP 0 2) 1 T 4 d189_l4 = true := checkDesubChildren_cons_of d190_ok d189_tl_ok
private def d191 : DesubTree := (DG 2 0)
private theorem d191_ok : checkDesubTree certSigmaS10Tbl lst_2197 ((A0.setP 0 2).setS 1 3) d191 = true := rfl
private def d189_l3 : List DesubTree := d191 :: d189_l4
private theorem d189_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2197 (A0.setP 0 2) 1 T 3 d189_l3 = true := checkDesubChildren_cons_of d191_ok d189_l4_ok
private def d192 : DesubTree := (DG 2 0)
private theorem d192_ok : checkDesubTree certSigmaS10Tbl lst_2197 ((A0.setP 0 2).setS 1 2) d192 = true := rfl
private def d189_l2 : List DesubTree := d192 :: d189_l3
private theorem d189_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2197 (A0.setP 0 2) 1 T 2 d189_l2 = true := checkDesubChildren_cons_of d192_ok d189_l3_ok
private def d193 : DesubTree := (DG 2 0)
private theorem d193_ok : checkDesubTree certSigmaS10Tbl lst_2197 ((A0.setP 0 2).setS 1 1) d193 = true := rfl
private def d189_l1 : List DesubTree := d193 :: d189_l2
private theorem d189_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2197 (A0.setP 0 2) 1 T 1 d189_l1 = true := checkDesubChildren_cons_of d193_ok d189_l2_ok
private def d194 : DesubTree := (DG 2 0)
private theorem d194_ok : checkDesubTree certSigmaS10Tbl lst_2197 ((A0.setP 0 2).setS 1 0) d194 = true := rfl
private def d189_l0 : List DesubTree := d194 :: d189_l1
private theorem d189_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2197 (A0.setP 0 2) 1 T 0 d189_l0 = true := checkDesubChildren_cons_of d194_ok d189_l1_ok
private def d189 : DesubTree := BS 1 d189_l0
private theorem d189_ok : checkDesubTree certSigmaS10Tbl lst_2197 (A0.setP 0 2) d189 = true := checkDesubTree_branchS_of rfl d189_l0_ok
private def d188_l2 : List DesubTree := d189 :: d188_tl
private theorem d188_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2197 A0 0 F 2 d188_l2 = true := checkDesubChildren_cons_of d189_ok d188_tl_ok
private def d195 : DesubTree := (DR 0)
private theorem d195_ok : checkDesubTree certSigmaS10Tbl lst_2197 (A0.setP 0 1) d195 = true := rfl
private def d188_l1 : List DesubTree := d195 :: d188_l2
private theorem d188_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2197 A0 0 F 1 d188_l1 = true := checkDesubChildren_cons_of d195_ok d188_l2_ok
private def d196 : DesubTree := (DR 0)
private theorem d196_ok : checkDesubTree certSigmaS10Tbl lst_2197 (A0.setP 0 0) d196 = true := rfl
private def d188_l0 : List DesubTree := d196 :: d188_l1
private theorem d188_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2197 A0 0 F 0 d188_l0 = true := checkDesubChildren_cons_of d196_ok d188_l1_ok
private def d188 : DesubTree := BP 0 d188_l0
private theorem d188_ok : checkDesubTree certSigmaS10Tbl lst_2197 A0 d188 = true := checkDesubTree_branchP_of rfl d188_l0_ok
private def h199 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 3),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h199_ok : checkHereWit certSigmaS10Tbl st_2197 1 [F] h199 = true := rfl
private def t200 : ShortTree := (PL 5 2)
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_2197 1 T [F,F] t200 = true := rfl
private def t201 : ShortTree := (SN (some (DF 3)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 3),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 3)) (SN (some (DF 5)) (PL 2 1) (PL 5 2)) (PL 5 2))) PF) PF))
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_2197 1 T [F,T] t201 = true := rfl
private def t198 : ShortTree := SN (some h199) t200 t201
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_2197 1 T [F] t198 = true := checkShortTree_node_of h199_ok t200_ok t201_ok
private def t202 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 5 2) (PL 3 0)) (PL 3 0))) (PL 2 1)) (PL 2 1))
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_2197 1 T [T] t202 = true := rfl
private def t197 : ShortTree := SN none t198 t202
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_2197 1 T [] t197 = true := checkShortTree_node_of rfl t198_ok t202_ok
private theorem st_2197_ok : ∃ st mv, certSigmaS10Tbl.get 2197 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2197) (mv := MF 1 T (LD d188) t197) rfl (checkSigmaMove_freeze_of rfl d188_ok t197_ok)

private def sl16 : List SigmaMove := [
  (MF 1 F (LD (BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4)])) (SN none (PR 6 1) (PR 4 0))),
  (MF 2 T (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 2198 sl16 = true := rfl

private def st_2200 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 1)
private def t203 : ShortTree := (SN none (PL 7 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 9 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 7)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 7)) PF (SN (some (DF 6)) (SL (HS (SW 2738 0 1 0 0 [0,7,2,1,3,4,5,6]))) (PL 6 1))) PF) PF)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_2200 2 T [] t203 = true := rfl
private theorem st_2200_ok : ∃ st mv, certSigmaS10Tbl.get 2200 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2200) (mv := MF 2 T (LS (SW 2737 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])) t203) rfl (checkSigmaMove_freeze_of rfl rfl t203_ok)

private def sl17 : List SigmaMove := [
  (MF 1 F (LS (SW 2739 1 0 0 0 [5,6,7,8,0,1,4,2,3])) (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) (PR 4 2))) (PR 5 0))),
  (MF 2 T (LD (BS 0 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DR 7)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 2201 sl17 = true := rfl

private def st_2203 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 1)
private def t204 : ShortTree := (SN none (SN (some (DF 3)) (PL 3 0) (SN (some (DF 3)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 0) (PL 5 2))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 5 2) (PL 3 0)) (PL 3 0))) (PL 2 1)) (PL 2 1)))
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_2203 1 T [] t204 = true := rfl
private theorem st_2203_ok : ∃ st mv, certSigmaS10Tbl.get 2203 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2203) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t204) rfl (checkSigmaMove_freeze_of rfl rfl t204_ok)

private def sl18 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0))),
  (MF 2 T (LD (BS 0 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 7),(DG 2 1),(DG 2 1),(DR 7)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 2204 sl18 = true := rfl

private def st_2206 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def t206 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0)]))) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_2206 1 T [F] t206 = true := rfl
private def t207 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_2206 1 T [T] t207 = true := rfl
private def t205 : ShortTree := SN none t206 t207
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_2206 1 T [] t205 = true := checkShortTree_node_of rfl t206_ok t207_ok
private theorem st_2206_ok : ∃ st mv, certSigmaS10Tbl.get 2206 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2206) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t205) rfl (checkSigmaMove_freeze_of rfl rfl t205_ok)

private def st_2207 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t208 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 2201 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF))) PF) (PR 2 2))) (PR 4 0))
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_2207 1 F [] t208 = true := rfl
private theorem st_2207_ok : ∃ st mv, certSigmaS10Tbl.get 2207 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2207) (mv := MF 1 F (LS (SW 2740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t208) rfl (checkSigmaMove_freeze_of rfl rfl t208_ok)

private def sl19 : List SigmaMove := [
  (MF 0 F (LS (SW 2741 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2742 1 0 0 0 [0,1,2,3,4]))) (PR 1 0) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 2208 sl19 = true := rfl

private def st_2209 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[F]] [] [F])] 3)
private def h211 : HereWit := (DF 7)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_2209 2 [F] h211 = true := rfl
private def t212 : ShortTree := (PL 7 2)
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,F] t212 = true := rfl
private def h214 : HereWit := (DF 1)
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_2209 2 [F,T] h214 = true := rfl
private def t215 : ShortTree := (PL 1 1)
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T,F] t215 = true := rfl
private def h217_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [F,T,T,F] [T,F,T,T,F]),(SF [3] [] [F,T,T,F] [F,F,T,T,F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,F,T,T,F]] [] [F])] 3)
private def d218_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d218_tl_ok : checkDesubChildren certSigmaS10Tbl h217_st A0 0 F 3 d218_tl = true := rfl
private def d219_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d219_tl_ok : checkDesubChildren certSigmaS10Tbl h217_st (A0.setP 0 2) 1 T 5 d219_tl = true := rfl
private def d220 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d220_ok : checkDesubTree certSigmaS10Tbl h217_st ((A0.setP 0 2).setS 1 4) d220 = true := rfl
private def d219_l4 : List DesubTree := d220 :: d219_tl
private theorem d219_l4_ok : checkDesubChildren certSigmaS10Tbl h217_st (A0.setP 0 2) 1 T 4 d219_l4 = true := checkDesubChildren_cons_of d220_ok d219_tl_ok
private def d221 : DesubTree := (DG 0 0)
private theorem d221_ok : checkDesubTree certSigmaS10Tbl h217_st ((A0.setP 0 2).setS 1 3) d221 = true := rfl
private def d219_l3 : List DesubTree := d221 :: d219_l4
private theorem d219_l3_ok : checkDesubChildren certSigmaS10Tbl h217_st (A0.setP 0 2) 1 T 3 d219_l3 = true := checkDesubChildren_cons_of d221_ok d219_l4_ok
private def d222 : DesubTree := (DG 0 0)
private theorem d222_ok : checkDesubTree certSigmaS10Tbl h217_st ((A0.setP 0 2).setS 1 2) d222 = true := rfl
private def d219_l2 : List DesubTree := d222 :: d219_l3
private theorem d219_l2_ok : checkDesubChildren certSigmaS10Tbl h217_st (A0.setP 0 2) 1 T 2 d219_l2 = true := checkDesubChildren_cons_of d222_ok d219_l3_ok
private def d223 : DesubTree := (DG 0 0)
private theorem d223_ok : checkDesubTree certSigmaS10Tbl h217_st ((A0.setP 0 2).setS 1 1) d223 = true := rfl
private def d219_l1 : List DesubTree := d223 :: d219_l2
private theorem d219_l1_ok : checkDesubChildren certSigmaS10Tbl h217_st (A0.setP 0 2) 1 T 1 d219_l1 = true := checkDesubChildren_cons_of d223_ok d219_l2_ok
private def d224 : DesubTree := (DG 0 0)
private theorem d224_ok : checkDesubTree certSigmaS10Tbl h217_st ((A0.setP 0 2).setS 1 0) d224 = true := rfl
private def d219_l0 : List DesubTree := d224 :: d219_l1
private theorem d219_l0_ok : checkDesubChildren certSigmaS10Tbl h217_st (A0.setP 0 2) 1 T 0 d219_l0 = true := checkDesubChildren_cons_of d224_ok d219_l1_ok
private def d219 : DesubTree := BS 1 d219_l0
private theorem d219_ok : checkDesubTree certSigmaS10Tbl h217_st (A0.setP 0 2) d219 = true := checkDesubTree_branchS_of rfl d219_l0_ok
private def d218_l2 : List DesubTree := d219 :: d218_tl
private theorem d218_l2_ok : checkDesubChildren certSigmaS10Tbl h217_st A0 0 F 2 d218_l2 = true := checkDesubChildren_cons_of d219_ok d218_tl_ok
private def d225 : DesubTree := (DR 0)
private theorem d225_ok : checkDesubTree certSigmaS10Tbl h217_st (A0.setP 0 1) d225 = true := rfl
private def d218_l1 : List DesubTree := d225 :: d218_l2
private theorem d218_l1_ok : checkDesubChildren certSigmaS10Tbl h217_st A0 0 F 1 d218_l1 = true := checkDesubChildren_cons_of d225_ok d218_l2_ok
private def d226 : DesubTree := (DR 0)
private theorem d226_ok : checkDesubTree certSigmaS10Tbl h217_st (A0.setP 0 0) d226 = true := rfl
private def d218_l0 : List DesubTree := d226 :: d218_l1
private theorem d218_l0_ok : checkDesubChildren certSigmaS10Tbl h217_st A0 0 F 0 d218_l0 = true := checkDesubChildren_cons_of d226_ok d218_l1_ok
private def d218 : DesubTree := BP 0 d218_l0
private theorem d218_ok : checkDesubTree certSigmaS10Tbl h217_st A0 d218 = true := checkDesubTree_branchP_of rfl d218_l0_ok
private def h217 : HereWit := HD d218
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_2209 2 [F,T,T] h217 = true := checkHereWit_deadDesub_of (st' := h217_st) rfl d218_ok
private def h228_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [3] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,F,T,T,F,F]] [] [F])] 3)
private def d229_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d229_tl_ok : checkDesubChildren certSigmaS10Tbl h228_st A0 0 F 3 d229_tl = true := rfl
private def d230_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d230_tl_ok : checkDesubChildren certSigmaS10Tbl h228_st (A0.setP 0 2) 1 T 5 d230_tl = true := rfl
private def d231 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d231_ok : checkDesubTree certSigmaS10Tbl h228_st ((A0.setP 0 2).setS 1 4) d231 = true := rfl
private def d230_l4 : List DesubTree := d231 :: d230_tl
private theorem d230_l4_ok : checkDesubChildren certSigmaS10Tbl h228_st (A0.setP 0 2) 1 T 4 d230_l4 = true := checkDesubChildren_cons_of d231_ok d230_tl_ok
private def d232 : DesubTree := (DG 0 0)
private theorem d232_ok : checkDesubTree certSigmaS10Tbl h228_st ((A0.setP 0 2).setS 1 3) d232 = true := rfl
private def d230_l3 : List DesubTree := d232 :: d230_l4
private theorem d230_l3_ok : checkDesubChildren certSigmaS10Tbl h228_st (A0.setP 0 2) 1 T 3 d230_l3 = true := checkDesubChildren_cons_of d232_ok d230_l4_ok
private def d233 : DesubTree := (DG 0 0)
private theorem d233_ok : checkDesubTree certSigmaS10Tbl h228_st ((A0.setP 0 2).setS 1 2) d233 = true := rfl
private def d230_l2 : List DesubTree := d233 :: d230_l3
private theorem d230_l2_ok : checkDesubChildren certSigmaS10Tbl h228_st (A0.setP 0 2) 1 T 2 d230_l2 = true := checkDesubChildren_cons_of d233_ok d230_l3_ok
private def d234 : DesubTree := (DG 0 0)
private theorem d234_ok : checkDesubTree certSigmaS10Tbl h228_st ((A0.setP 0 2).setS 1 1) d234 = true := rfl
private def d230_l1 : List DesubTree := d234 :: d230_l2
private theorem d230_l1_ok : checkDesubChildren certSigmaS10Tbl h228_st (A0.setP 0 2) 1 T 1 d230_l1 = true := checkDesubChildren_cons_of d234_ok d230_l2_ok
private def d235 : DesubTree := (DG 0 0)
private theorem d235_ok : checkDesubTree certSigmaS10Tbl h228_st ((A0.setP 0 2).setS 1 0) d235 = true := rfl
private def d230_l0 : List DesubTree := d235 :: d230_l1
private theorem d230_l0_ok : checkDesubChildren certSigmaS10Tbl h228_st (A0.setP 0 2) 1 T 0 d230_l0 = true := checkDesubChildren_cons_of d235_ok d230_l1_ok
private def d230 : DesubTree := BS 1 d230_l0
private theorem d230_ok : checkDesubTree certSigmaS10Tbl h228_st (A0.setP 0 2) d230 = true := checkDesubTree_branchS_of rfl d230_l0_ok
private def d229_l2 : List DesubTree := d230 :: d229_tl
private theorem d229_l2_ok : checkDesubChildren certSigmaS10Tbl h228_st A0 0 F 2 d229_l2 = true := checkDesubChildren_cons_of d230_ok d229_tl_ok
private def d236 : DesubTree := (DR 0)
private theorem d236_ok : checkDesubTree certSigmaS10Tbl h228_st (A0.setP 0 1) d236 = true := rfl
private def d229_l1 : List DesubTree := d236 :: d229_l2
private theorem d229_l1_ok : checkDesubChildren certSigmaS10Tbl h228_st A0 0 F 1 d229_l1 = true := checkDesubChildren_cons_of d236_ok d229_l2_ok
private def d237 : DesubTree := (DR 0)
private theorem d237_ok : checkDesubTree certSigmaS10Tbl h228_st (A0.setP 0 0) d237 = true := rfl
private def d229_l0 : List DesubTree := d237 :: d229_l1
private theorem d229_l0_ok : checkDesubChildren certSigmaS10Tbl h228_st A0 0 F 0 d229_l0 = true := checkDesubChildren_cons_of d237_ok d229_l1_ok
private def d229 : DesubTree := BP 0 d229_l0
private theorem d229_ok : checkDesubTree certSigmaS10Tbl h228_st A0 d229 = true := checkDesubTree_branchP_of rfl d229_l0_ok
private def h228 : HereWit := HD d229
private theorem h228_ok : checkHereWit certSigmaS10Tbl st_2209 2 [F,T,T,F] h228 = true := checkHereWit_deadDesub_of (st' := h228_st) rfl d229_ok
private def h239 : HereWit := (DF 1)
private theorem h239_ok : checkHereWit certSigmaS10Tbl st_2209 2 [F,T,T,F,F] h239 = true := rfl
private def t240 : ShortTree := PF
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T,T,F,F,F] t240 = true := rfl
private def h242_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [3] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d243_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d243_tl_ok : checkDesubChildren certSigmaS10Tbl h242_st A0 0 F 3 d243_tl = true := rfl
private def d244_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d244_tl_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 0 2) 1 T 5 d244_tl = true := rfl
private def d245 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)])
private theorem d245_ok : checkDesubTree certSigmaS10Tbl h242_st ((A0.setP 0 2).setS 1 4) d245 = true := rfl
private def d244_l4 : List DesubTree := d245 :: d244_tl
private theorem d244_l4_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 0 2) 1 T 4 d244_l4 = true := checkDesubChildren_cons_of d245_ok d244_tl_ok
private def d246 : DesubTree := (DG 0 0)
private theorem d246_ok : checkDesubTree certSigmaS10Tbl h242_st ((A0.setP 0 2).setS 1 3) d246 = true := rfl
private def d244_l3 : List DesubTree := d246 :: d244_l4
private theorem d244_l3_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 0 2) 1 T 3 d244_l3 = true := checkDesubChildren_cons_of d246_ok d244_l4_ok
private def d247 : DesubTree := (DG 0 0)
private theorem d247_ok : checkDesubTree certSigmaS10Tbl h242_st ((A0.setP 0 2).setS 1 2) d247 = true := rfl
private def d244_l2 : List DesubTree := d247 :: d244_l3
private theorem d244_l2_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 0 2) 1 T 2 d244_l2 = true := checkDesubChildren_cons_of d247_ok d244_l3_ok
private def d248 : DesubTree := (DG 0 0)
private theorem d248_ok : checkDesubTree certSigmaS10Tbl h242_st ((A0.setP 0 2).setS 1 1) d248 = true := rfl
private def d244_l1 : List DesubTree := d248 :: d244_l2
private theorem d244_l1_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 0 2) 1 T 1 d244_l1 = true := checkDesubChildren_cons_of d248_ok d244_l2_ok
private def d249 : DesubTree := (DG 0 0)
private theorem d249_ok : checkDesubTree certSigmaS10Tbl h242_st ((A0.setP 0 2).setS 1 0) d249 = true := rfl
private def d244_l0 : List DesubTree := d249 :: d244_l1
private theorem d244_l0_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 0 2) 1 T 0 d244_l0 = true := checkDesubChildren_cons_of d249_ok d244_l1_ok
private def d244 : DesubTree := BS 1 d244_l0
private theorem d244_ok : checkDesubTree certSigmaS10Tbl h242_st (A0.setP 0 2) d244 = true := checkDesubTree_branchS_of rfl d244_l0_ok
private def d243_l2 : List DesubTree := d244 :: d243_tl
private theorem d243_l2_ok : checkDesubChildren certSigmaS10Tbl h242_st A0 0 F 2 d243_l2 = true := checkDesubChildren_cons_of d244_ok d243_tl_ok
private def d250 : DesubTree := (DR 0)
private theorem d250_ok : checkDesubTree certSigmaS10Tbl h242_st (A0.setP 0 1) d250 = true := rfl
private def d243_l1 : List DesubTree := d250 :: d243_l2
private theorem d243_l1_ok : checkDesubChildren certSigmaS10Tbl h242_st A0 0 F 1 d243_l1 = true := checkDesubChildren_cons_of d250_ok d243_l2_ok
private def d251 : DesubTree := (DR 0)
private theorem d251_ok : checkDesubTree certSigmaS10Tbl h242_st (A0.setP 0 0) d251 = true := rfl
private def d243_l0 : List DesubTree := d251 :: d243_l1
private theorem d243_l0_ok : checkDesubChildren certSigmaS10Tbl h242_st A0 0 F 0 d243_l0 = true := checkDesubChildren_cons_of d251_ok d243_l1_ok
private def d243 : DesubTree := BP 0 d243_l0
private theorem d243_ok : checkDesubTree certSigmaS10Tbl h242_st A0 d243 = true := checkDesubTree_branchP_of rfl d243_l0_ok
private def h242 : HereWit := HD d243
private theorem h242_ok : checkHereWit certSigmaS10Tbl st_2209 2 [F,T,T,F,F,T] h242 = true := checkHereWit_deadDesub_of (st' := h242_st) rfl d243_ok
private def t252 : ShortTree := (SN (some (DF 1)) (PL 1 1) (PL 7 2))
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T,T,F,F,T,F] t252 = true := rfl
private def t253 : ShortTree := (PL 7 2)
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T,T,F,F,T,T] t253 = true := rfl
private def t241 : ShortTree := SN (some h242) t252 t253
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T,T,F,F,T] t241 = true := checkShortTree_node_of h242_ok t252_ok t253_ok
private def t238 : ShortTree := SN (some h239) t240 t241
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T,T,F,F] t238 = true := checkShortTree_node_of h239_ok t240_ok t241_ok
private def t254 : ShortTree := PF
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T,T,F,T] t254 = true := rfl
private def t227 : ShortTree := SN (some h228) t238 t254
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T,T,F] t227 = true := checkShortTree_node_of h228_ok t238_ok t254_ok
private def t255 : ShortTree := PF
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T,T,T] t255 = true := rfl
private def t216 : ShortTree := SN (some h217) t227 t255
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T,T] t216 = true := checkShortTree_node_of h217_ok t227_ok t255_ok
private def t213 : ShortTree := SN (some h214) t215 t216
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F,T] t213 = true := checkShortTree_node_of h214_ok t215_ok t216_ok
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def h257 : HereWit := (HS (SW 3741 3 1 0 0 [7,9,8,5,4,3,6,2,0,1]))
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T] h257 = true := rfl
private def h259_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [T,F,F] [T,T,F,F]),(SF [3] [] [T,F,F] [F,T,F,F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F]] [] [F])] 3)
private def d260_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d260_tl_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 0 F 4 d260_tl = true := rfl
private def d261 : DesubTree := (DR 6)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setP 0 3) d261 = true := rfl
private def d260_l3 : List DesubTree := d261 :: d260_tl
private theorem d260_l3_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 0 F 3 d260_l3 = true := checkDesubChildren_cons_of d261_ok d260_tl_ok
private def d262_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d262_tl_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setP 0 2) 1 T 5 d262_tl = true := rfl
private def d263 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d263_ok : checkDesubTree certSigmaS10Tbl h259_st ((A0.setP 0 2).setS 1 4) d263 = true := rfl
private def d262_l4 : List DesubTree := d263 :: d262_tl
private theorem d262_l4_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setP 0 2) 1 T 4 d262_l4 = true := checkDesubChildren_cons_of d263_ok d262_tl_ok
private def d264 : DesubTree := (DG 0 0)
private theorem d264_ok : checkDesubTree certSigmaS10Tbl h259_st ((A0.setP 0 2).setS 1 3) d264 = true := rfl
private def d262_l3 : List DesubTree := d264 :: d262_l4
private theorem d262_l3_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setP 0 2) 1 T 3 d262_l3 = true := checkDesubChildren_cons_of d264_ok d262_l4_ok
private def d265 : DesubTree := (DG 0 0)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl h259_st ((A0.setP 0 2).setS 1 2) d265 = true := rfl
private def d262_l2 : List DesubTree := d265 :: d262_l3
private theorem d262_l2_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setP 0 2) 1 T 2 d262_l2 = true := checkDesubChildren_cons_of d265_ok d262_l3_ok
private def d266 : DesubTree := (DG 0 0)
private theorem d266_ok : checkDesubTree certSigmaS10Tbl h259_st ((A0.setP 0 2).setS 1 1) d266 = true := rfl
private def d262_l1 : List DesubTree := d266 :: d262_l2
private theorem d262_l1_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setP 0 2) 1 T 1 d262_l1 = true := checkDesubChildren_cons_of d266_ok d262_l2_ok
private def d267 : DesubTree := (DG 0 0)
private theorem d267_ok : checkDesubTree certSigmaS10Tbl h259_st ((A0.setP 0 2).setS 1 0) d267 = true := rfl
private def d262_l0 : List DesubTree := d267 :: d262_l1
private theorem d262_l0_ok : checkDesubChildren certSigmaS10Tbl h259_st (A0.setP 0 2) 1 T 0 d262_l0 = true := checkDesubChildren_cons_of d267_ok d262_l1_ok
private def d262 : DesubTree := BS 1 d262_l0
private theorem d262_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setP 0 2) d262 = true := checkDesubTree_branchS_of rfl d262_l0_ok
private def d260_l2 : List DesubTree := d262 :: d260_l3
private theorem d260_l2_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 0 F 2 d260_l2 = true := checkDesubChildren_cons_of d262_ok d260_l3_ok
private def d268 : DesubTree := (DR 0)
private theorem d268_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setP 0 1) d268 = true := rfl
private def d260_l1 : List DesubTree := d268 :: d260_l2
private theorem d260_l1_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 0 F 1 d260_l1 = true := checkDesubChildren_cons_of d268_ok d260_l2_ok
private def d269 : DesubTree := (DR 0)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl h259_st (A0.setP 0 0) d269 = true := rfl
private def d260_l0 : List DesubTree := d269 :: d260_l1
private theorem d260_l0_ok : checkDesubChildren certSigmaS10Tbl h259_st A0 0 F 0 d260_l0 = true := checkDesubChildren_cons_of d269_ok d260_l1_ok
private def d260 : DesubTree := BP 0 d260_l0
private theorem d260_ok : checkDesubTree certSigmaS10Tbl h259_st A0 d260 = true := checkDesubTree_branchP_of rfl d260_l0_ok
private def h259 : HereWit := HD d260
private theorem h259_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F] h259 = true := checkHereWit_deadDesub_of (st' := h259_st) rfl d260_ok
private def h271 : HereWit := (DF 1)
private theorem h271_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F] h271 = true := rfl
private def t272 : ShortTree := PF
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,F] t272 = true := rfl
private def h274_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [3] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F,T,F]] [] [F])] 3)
private def d275_tl : List DesubTree := [(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d275_tl_ok : checkDesubChildren certSigmaS10Tbl h274_st A0 0 F 3 d275_tl = true := rfl
private def d276_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d276_tl_ok : checkDesubChildren certSigmaS10Tbl h274_st (A0.setP 0 2) 1 T 5 d276_tl = true := rfl
private def d277 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d277_ok : checkDesubTree certSigmaS10Tbl h274_st ((A0.setP 0 2).setS 1 4) d277 = true := rfl
private def d276_l4 : List DesubTree := d277 :: d276_tl
private theorem d276_l4_ok : checkDesubChildren certSigmaS10Tbl h274_st (A0.setP 0 2) 1 T 4 d276_l4 = true := checkDesubChildren_cons_of d277_ok d276_tl_ok
private def d278 : DesubTree := (DG 0 0)
private theorem d278_ok : checkDesubTree certSigmaS10Tbl h274_st ((A0.setP 0 2).setS 1 3) d278 = true := rfl
private def d276_l3 : List DesubTree := d278 :: d276_l4
private theorem d276_l3_ok : checkDesubChildren certSigmaS10Tbl h274_st (A0.setP 0 2) 1 T 3 d276_l3 = true := checkDesubChildren_cons_of d278_ok d276_l4_ok
private def d279 : DesubTree := (DG 0 0)
private theorem d279_ok : checkDesubTree certSigmaS10Tbl h274_st ((A0.setP 0 2).setS 1 2) d279 = true := rfl
private def d276_l2 : List DesubTree := d279 :: d276_l3
private theorem d276_l2_ok : checkDesubChildren certSigmaS10Tbl h274_st (A0.setP 0 2) 1 T 2 d276_l2 = true := checkDesubChildren_cons_of d279_ok d276_l3_ok
private def d280 : DesubTree := (DG 0 0)
private theorem d280_ok : checkDesubTree certSigmaS10Tbl h274_st ((A0.setP 0 2).setS 1 1) d280 = true := rfl
private def d276_l1 : List DesubTree := d280 :: d276_l2
private theorem d276_l1_ok : checkDesubChildren certSigmaS10Tbl h274_st (A0.setP 0 2) 1 T 1 d276_l1 = true := checkDesubChildren_cons_of d280_ok d276_l2_ok
private def d281 : DesubTree := (DG 0 0)
private theorem d281_ok : checkDesubTree certSigmaS10Tbl h274_st ((A0.setP 0 2).setS 1 0) d281 = true := rfl
private def d276_l0 : List DesubTree := d281 :: d276_l1
private theorem d276_l0_ok : checkDesubChildren certSigmaS10Tbl h274_st (A0.setP 0 2) 1 T 0 d276_l0 = true := checkDesubChildren_cons_of d281_ok d276_l1_ok
private def d276 : DesubTree := BS 1 d276_l0
private theorem d276_ok : checkDesubTree certSigmaS10Tbl h274_st (A0.setP 0 2) d276 = true := checkDesubTree_branchS_of rfl d276_l0_ok
private def d275_l2 : List DesubTree := d276 :: d275_tl
private theorem d275_l2_ok : checkDesubChildren certSigmaS10Tbl h274_st A0 0 F 2 d275_l2 = true := checkDesubChildren_cons_of d276_ok d275_tl_ok
private def d282 : DesubTree := (DR 0)
private theorem d282_ok : checkDesubTree certSigmaS10Tbl h274_st (A0.setP 0 1) d282 = true := rfl
private def d275_l1 : List DesubTree := d282 :: d275_l2
private theorem d275_l1_ok : checkDesubChildren certSigmaS10Tbl h274_st A0 0 F 1 d275_l1 = true := checkDesubChildren_cons_of d282_ok d275_l2_ok
private def d283 : DesubTree := (DR 0)
private theorem d283_ok : checkDesubTree certSigmaS10Tbl h274_st (A0.setP 0 0) d283 = true := rfl
private def d275_l0 : List DesubTree := d283 :: d275_l1
private theorem d275_l0_ok : checkDesubChildren certSigmaS10Tbl h274_st A0 0 F 0 d275_l0 = true := checkDesubChildren_cons_of d283_ok d275_l1_ok
private def d275 : DesubTree := BP 0 d275_l0
private theorem d275_ok : checkDesubTree certSigmaS10Tbl h274_st A0 d275 = true := checkDesubTree_branchP_of rfl d275_l0_ok
private def h274 : HereWit := HD d275
private theorem h274_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F,T] h274 = true := checkHereWit_deadDesub_of (st' := h274_st) rfl d275_ok
private def h285 : HereWit := (DF 7)
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F,T,F] h285 = true := rfl
private def t286 : ShortTree := (PL 7 2)
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,F,F] t286 = true := rfl
private def h288 : HereWit := (DF 1)
private theorem h288_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F,T,F,T] h288 = true := rfl
private def t289 : ShortTree := PF
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,F,T,F] t289 = true := rfl
private def h291 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h291_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F,T,F,T,T] h291 = true := rfl
private def h293 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h293_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F,T,F,T,T,F] h293 = true := rfl
private def t294 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 1) (SN (some (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SL (HS (SW 2744 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF)))
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,F,T,T,F,F] t294 = true := rfl
private def t295 : ShortTree := PF
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,F,T,T,F,T] t295 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,F,T,T,F] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t296 : ShortTree := PF
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,F,T,T,T] t296 = true := rfl
private def t290 : ShortTree := SN (some h291) t292 t296
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,F,T,T] t290 = true := checkShortTree_node_of h291_ok t292_ok t296_ok
private def t287 : ShortTree := SN (some h288) t289 t290
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,F,T] t287 = true := checkShortTree_node_of h288_ok t289_ok t290_ok
private def t284 : ShortTree := SN (some h285) t286 t287
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,F] t284 = true := checkShortTree_node_of h285_ok t286_ok t287_ok
private def h298 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h298_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F,T,T] h298 = true := rfl
private def h300 : HereWit := (HS (SW 2745 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h300_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F,T,T,F] h300 = true := rfl
private def h302 : HereWit := (DF 1)
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F,T,T,F,F] h302 = true := rfl
private def t303 : ShortTree := PF
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T,F,F,F] t303 = true := rfl
private def h305_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [3] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d306_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d306_tl_ok : checkDesubChildren certSigmaS10Tbl h305_st A0 0 F 4 d306_tl = true := rfl
private def d307 : DesubTree := (DR 6)
private theorem d307_ok : checkDesubTree certSigmaS10Tbl h305_st (A0.setP 0 3) d307 = true := rfl
private def d306_l3 : List DesubTree := d307 :: d306_tl
private theorem d306_l3_ok : checkDesubChildren certSigmaS10Tbl h305_st A0 0 F 3 d306_l3 = true := checkDesubChildren_cons_of d307_ok d306_tl_ok
private def d308 : DesubTree := (DR 6)
private theorem d308_ok : checkDesubTree certSigmaS10Tbl h305_st (A0.setP 0 2) d308 = true := rfl
private def d306_l2 : List DesubTree := d308 :: d306_l3
private theorem d306_l2_ok : checkDesubChildren certSigmaS10Tbl h305_st A0 0 F 2 d306_l2 = true := checkDesubChildren_cons_of d308_ok d306_l3_ok
private def d309 : DesubTree := (DR 0)
private theorem d309_ok : checkDesubTree certSigmaS10Tbl h305_st (A0.setP 0 1) d309 = true := rfl
private def d306_l1 : List DesubTree := d309 :: d306_l2
private theorem d306_l1_ok : checkDesubChildren certSigmaS10Tbl h305_st A0 0 F 1 d306_l1 = true := checkDesubChildren_cons_of d309_ok d306_l2_ok
private def d310 : DesubTree := (DR 0)
private theorem d310_ok : checkDesubTree certSigmaS10Tbl h305_st (A0.setP 0 0) d310 = true := rfl
private def d306_l0 : List DesubTree := d310 :: d306_l1
private theorem d306_l0_ok : checkDesubChildren certSigmaS10Tbl h305_st A0 0 F 0 d306_l0 = true := checkDesubChildren_cons_of d310_ok d306_l1_ok
private def d306 : DesubTree := BP 0 d306_l0
private theorem d306_ok : checkDesubTree certSigmaS10Tbl h305_st A0 d306 = true := checkDesubTree_branchP_of rfl d306_l0_ok
private def h305 : HereWit := HD d306
private theorem h305_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F,T,T,F,F,T] h305 = true := checkHereWit_deadDesub_of (st' := h305_st) rfl d306_ok
private def h312_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [3] [] [T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d313_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d313_tl_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 0 F 4 d313_tl = true := rfl
private def d314 : DesubTree := (DR 6)
private theorem d314_ok : checkDesubTree certSigmaS10Tbl h312_st (A0.setP 0 3) d314 = true := rfl
private def d313_l3 : List DesubTree := d314 :: d313_tl
private theorem d313_l3_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 0 F 3 d313_l3 = true := checkDesubChildren_cons_of d314_ok d313_tl_ok
private def d315 : DesubTree := (DR 6)
private theorem d315_ok : checkDesubTree certSigmaS10Tbl h312_st (A0.setP 0 2) d315 = true := rfl
private def d313_l2 : List DesubTree := d315 :: d313_l3
private theorem d313_l2_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 0 F 2 d313_l2 = true := checkDesubChildren_cons_of d315_ok d313_l3_ok
private def d316 : DesubTree := (DR 0)
private theorem d316_ok : checkDesubTree certSigmaS10Tbl h312_st (A0.setP 0 1) d316 = true := rfl
private def d313_l1 : List DesubTree := d316 :: d313_l2
private theorem d313_l1_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 0 F 1 d313_l1 = true := checkDesubChildren_cons_of d316_ok d313_l2_ok
private def d317 : DesubTree := (DR 0)
private theorem d317_ok : checkDesubTree certSigmaS10Tbl h312_st (A0.setP 0 0) d317 = true := rfl
private def d313_l0 : List DesubTree := d317 :: d313_l1
private theorem d313_l0_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 0 F 0 d313_l0 = true := checkDesubChildren_cons_of d317_ok d313_l1_ok
private def d313 : DesubTree := BP 0 d313_l0
private theorem d313_ok : checkDesubTree certSigmaS10Tbl h312_st A0 d313 = true := checkDesubTree_branchP_of rfl d313_l0_ok
private def h312 : HereWit := HD d313
private theorem h312_ok : checkHereWit certSigmaS10Tbl st_2209 2 [T,F,F,T,T,F,F,T,F] h312 = true := checkHereWit_deadDesub_of (st' := h312_st) rfl d313_ok
private def t318 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))) (SL (DF 1)) (PL 7 2)))
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T,F,F,T,F,F] t318 = true := rfl
private def t319 : ShortTree := PF
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T,F,F,T,F,T] t319 = true := rfl
private def t311 : ShortTree := SN (some h312) t318 t319
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T,F,F,T,F] t311 = true := checkShortTree_node_of h312_ok t318_ok t319_ok
private def t320 : ShortTree := PF
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T,F,F,T,T] t320 = true := rfl
private def t304 : ShortTree := SN (some h305) t311 t320
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T,F,F,T] t304 = true := checkShortTree_node_of h305_ok t311_ok t320_ok
private def t301 : ShortTree := SN (some h302) t303 t304
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T,F,F] t301 = true := checkShortTree_node_of h302_ok t303_ok t304_ok
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T,F,T] t321 = true := rfl
private def t299 : ShortTree := SN (some h300) t301 t321
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T,F] t299 = true := checkShortTree_node_of h300_ok t301_ok t321_ok
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T,T] t322 = true := rfl
private def t297 : ShortTree := SN (some h298) t299 t322
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T,T] t297 = true := checkShortTree_node_of h298_ok t299_ok t322_ok
private def t273 : ShortTree := SN (some h274) t284 t297
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F,T] t273 = true := checkShortTree_node_of h274_ok t284_ok t297_ok
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,F] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t323 : ShortTree := (PL 1 1)
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F,T] t323 = true := rfl
private def t258 : ShortTree := SN (some h259) t270 t323
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,F] t258 = true := checkShortTree_node_of h259_ok t270_ok t323_ok
private def t324 : ShortTree := (PL 1 1)
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T,T] t324 = true := rfl
private def t256 : ShortTree := SN (some h257) t258 t324
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [T] t256 = true := checkShortTree_node_of h257_ok t258_ok t324_ok
private def t209 : ShortTree := SN none t210 t256
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_2209 2 T [] t209 = true := checkShortTree_node_of rfl t210_ok t256_ok
private theorem st_2209_ok : ∃ st mv, certSigmaS10Tbl.get 2209 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2209) (mv := MF 2 T (LS (SW 2743 2 0 1 3 [6,7,1,0,2,4,3,5,9,8])) t209) rfl (checkSigmaMove_freeze_of rfl rfl t209_ok)

private def st_2210 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T] [F,F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def t326 : ShortTree := (SN (some (DF 6)) (PL 6 1) (SN (some (DF 3)) (PL 3 1) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) (PL 3 1) (PL 6 1)) (PL 6 1))) PF) PF)))
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_2210 2 T [F] t326 = true := rfl
private def t327 : ShortTree := (SN (some (HS (SW 3776 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 6)) (PL 6 1) (PL 9 1)) (PL 9 1))) (PL 3 1)) (PL 3 1))
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_2210 2 T [T] t327 = true := rfl
private def t325 : ShortTree := SN none t326 t327
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_2210 2 T [] t325 = true := checkShortTree_node_of rfl t326_ok t327_ok
private theorem st_2210_ok : ∃ st mv, certSigmaS10Tbl.get 2210 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2210) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t325) rfl (checkSigmaMove_freeze_of rfl rfl t325_ok)

private def sl20 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 3 0)) (PL 3 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 2211 sl20 = true := rfl

private def st_2214 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T])] 1)
private def t328 : ShortTree := (SN none (SN (some (DF 6)) (PL 5 1) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 5)) (PL 6 0) (PL 5 1))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 5 1) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0)))
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_2214 2 T [] t328 = true := rfl
private theorem st_2214_ok : ∃ st mv, certSigmaS10Tbl.get 2214 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2214) (mv := MF 2 T (LD (BP 0 [(BS 0 [(BP 2 [(DR 6),(DR 6),(DG 7 0),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t328) rfl (checkSigmaMove_freeze_of rfl rfl t328_ok)

private def st_2215 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T] [F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T]] [] [F])] 1)
private def t330 : ShortTree := (SN (some (DF 4)) (PL 6 2) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (PL 6 2)) (PL 6 2))) PF) PF)))
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_2215 1 T [F] t330 = true := rfl
private def t331 : ShortTree := (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 4 0)) (PL 4 0))) (PL 2 1)) (PL 2 1))
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_2215 1 T [T] t331 = true := rfl
private def t329 : ShortTree := SN none t330 t331
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_2215 1 T [] t329 = true := checkShortTree_node_of rfl t330_ok t331_ok
private theorem st_2215_ok : ∃ st mv, certSigmaS10Tbl.get 2215 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2215) (mv := MF 1 T (LD (BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0)]),(DR 4)])) t329) rfl (checkSigmaMove_freeze_of rfl rfl t329_ok)

private def sl21 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 3 0)) (PL 3 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 2216 sl21 = true := rfl

private def st_2217 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def h334 : HereWit := (DF 4)
private theorem h334_ok : checkHereWit certSigmaS10Tbl st_2217 1 [F] h334 = true := rfl
private def t335 : ShortTree := (PR 2 2)
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [F,F] t335 = true := rfl
private def h337 : HereWit := (DF 4)
private theorem h337_ok : checkHereWit certSigmaS10Tbl st_2217 1 [T,F] h337 = true := rfl
private def t338 : ShortTree := (PR 4 0)
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [F,T,F] t338 = true := rfl
private def h340 : HereWit := (DF 2)
private theorem h340_ok : checkHereWit certSigmaS10Tbl st_2217 1 [T,T,F] h340 = true := rfl
private def h342 : HereWit := (DF 4)
private theorem h342_ok : checkHereWit certSigmaS10Tbl st_2217 1 [F,T,T,F] h342 = true := rfl
private def t343 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 2747 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 2748 0 2 0 0 [0,4,1,2,3,6,5,8,7])))) PF) PF)) PF)))
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [F,F,T,T,F] t343 = true := rfl
private def t344 : ShortTree := (PR 4 0)
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [T,F,T,T,F] t344 = true := rfl
private def t341 : ShortTree := SN (some h342) t343 t344
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [F,T,T,F] t341 = true := checkShortTree_node_of h342_ok t343_ok t344_ok
private def t345 : ShortTree := PF
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [T,T,T,F] t345 = true := rfl
private def t339 : ShortTree := SN (some h340) t341 t345
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [T,T,F] t339 = true := checkShortTree_node_of h340_ok t341_ok t345_ok
private def t336 : ShortTree := SN (some h337) t338 t339
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [T,F] t336 = true := checkShortTree_node_of h337_ok t338_ok t339_ok
private def t333 : ShortTree := SN (some h334) t335 t336
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [F] t333 = true := checkShortTree_node_of h334_ok t335_ok t336_ok
private def t346 : ShortTree := (PR 4 0)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [T] t346 = true := rfl
private def t332 : ShortTree := SN none t333 t346
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_2217 1 F [] t332 = true := checkShortTree_node_of rfl t333_ok t346_ok
private theorem st_2217_ok : ∃ st mv, certSigmaS10Tbl.get 2217 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2217) (mv := MF 1 F (LS (SW 2746 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) t332) rfl (checkSigmaMove_freeze_of rfl rfl t332_ok)

private def st_2218 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 0)
private def t347 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (HS (SW 2697 0 0 0 0 [0,4,1,2,3]))) PF))) PF) PF))) (PL 7 1))) (PL 4 0)) (PL 4 0)))
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_2218 1 T [] t347 = true := rfl
private theorem st_2218_ok : ∃ st mv, certSigmaS10Tbl.get 2218 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2218) (mv := MF 1 T (LS (SW 2749 1 0 0 0 [4,5,7,6,0,1,3,2])) t347) rfl (checkSigmaMove_freeze_of rfl rfl t347_ok)

private def sl22 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 3 0)) (PL 3 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 2219 sl22 = true := rfl

private def st_2220 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 1)
private def t349 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (PL 6 2))) PF) PF)))
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_2220 1 T [F] t349 = true := rfl
private def t350 : ShortTree := (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 4 0)) (PL 4 0))) (PL 2 1)) (PL 2 1))
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_2220 1 T [T] t350 = true := rfl
private def t348 : ShortTree := SN none t349 t350
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_2220 1 T [] t348 = true := checkShortTree_node_of rfl t349_ok t350_ok
private theorem st_2220_ok : ∃ st mv, certSigmaS10Tbl.get 2220 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2220) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t348) rfl (checkSigmaMove_freeze_of rfl rfl t348_ok)

private def sl23 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 3 0)) (PL 3 0))),
  (MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 3 0)) (PL 3 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 2221 sl23 = true := rfl

private def st_2223 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def t351 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SL (DF 3))) PF) PF)) PF))) (PR 3 0)) PF))) (PR 3 0))
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_2223 1 F [] t351 = true := rfl
private theorem st_2223_ok : ∃ st mv, certSigmaS10Tbl.get 2223 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2223) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t351) rfl (checkSigmaMove_freeze_of rfl rfl t351_ok)

private def st_2224 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t352 : ShortTree := (SN none (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (HS (SW 2218 1 0 0 0 [7,3,5,4,6,0,2,1]))) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 5)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SL (DF 6)) PF)) PF) PF)) PF))) PF) (PR 5 2))) (PR 6 0))
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_2224 2 F [] t352 = true := rfl
private theorem st_2224_ok : ∃ st mv, certSigmaS10Tbl.get 2224 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2224) (mv := MF 2 F (LS (SW 2750 0 2 1 0 [0,1,2,6,7,9,8,3,4,5])) t352) rfl (checkSigmaMove_freeze_of rfl rfl t352_ok)

private def sl24 : List SigmaMove := [
  (MF 0 T (LS (SW 2751 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 2 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 0) (PL 0 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 2225 sl24 = true := rfl

private def st_2226 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 3)
private def h355 : HereWit := (HS (SW 3772 2 0 1 0 [9,5,6,7,1,2,0,8,3,4]))
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_2226 3 [F] h355 = true := rfl
private def t356 : ShortTree := (PL 9 2)
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [F,F] t356 = true := rfl
private def h358 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 7),(DR 7),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_2226 3 [F,T] h358 = true := rfl
private def t359 : ShortTree := (PL 2 1)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [F,T,F] t359 = true := rfl
private def t360 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2753 0 1 2 0 [7,2,0,1,8,4,3,9,5,6]))) PF (SN (some (DF 9)) (SN (some (DF 9)) (PL 2 1) (PL 9 2)) (PL 9 2))) PF) PF)
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [F,T,T] t360 = true := rfl
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [F,T] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [F] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def h362 : HereWit := (DF 2)
private theorem h362_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T] h362 = true := rfl
private def h364 : HereWit := (DF 2)
private theorem h364_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F] h364 = true := rfl
private def h366_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [1] [] [T,F,F,T] [T,T,F,F,T]),(SF [2] [] [T,F,F,T] [F,T,F,F,T])] 3)
private def d367_tl : List DesubTree := [(DR 7),(DR 0),(DR 0),(DR 7)]
private theorem d367_tl_ok : checkDesubChildren certSigmaS10Tbl h366_st A0 0 F 5 d367_tl = true := rfl
private def d368_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d368_tl_ok : checkDesubChildren certSigmaS10Tbl h366_st (A0.setP 0 4) 0 T 5 d368_tl = true := rfl
private def d369 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d369_ok : checkDesubTree certSigmaS10Tbl h366_st ((A0.setP 0 4).setS 0 4) d369 = true := rfl
private def d368_l4 : List DesubTree := d369 :: d368_tl
private theorem d368_l4_ok : checkDesubChildren certSigmaS10Tbl h366_st (A0.setP 0 4) 0 T 4 d368_l4 = true := checkDesubChildren_cons_of d369_ok d368_tl_ok
private def d370 : DesubTree := (DG 2 0)
private theorem d370_ok : checkDesubTree certSigmaS10Tbl h366_st ((A0.setP 0 4).setS 0 3) d370 = true := rfl
private def d368_l3 : List DesubTree := d370 :: d368_l4
private theorem d368_l3_ok : checkDesubChildren certSigmaS10Tbl h366_st (A0.setP 0 4) 0 T 3 d368_l3 = true := checkDesubChildren_cons_of d370_ok d368_l4_ok
private def d371 : DesubTree := (DG 2 0)
private theorem d371_ok : checkDesubTree certSigmaS10Tbl h366_st ((A0.setP 0 4).setS 0 2) d371 = true := rfl
private def d368_l2 : List DesubTree := d371 :: d368_l3
private theorem d368_l2_ok : checkDesubChildren certSigmaS10Tbl h366_st (A0.setP 0 4) 0 T 2 d368_l2 = true := checkDesubChildren_cons_of d371_ok d368_l3_ok
private def d372 : DesubTree := (DG 2 0)
private theorem d372_ok : checkDesubTree certSigmaS10Tbl h366_st ((A0.setP 0 4).setS 0 1) d372 = true := rfl
private def d368_l1 : List DesubTree := d372 :: d368_l2
private theorem d368_l1_ok : checkDesubChildren certSigmaS10Tbl h366_st (A0.setP 0 4) 0 T 1 d368_l1 = true := checkDesubChildren_cons_of d372_ok d368_l2_ok
private def d373 : DesubTree := (DG 2 0)
private theorem d373_ok : checkDesubTree certSigmaS10Tbl h366_st ((A0.setP 0 4).setS 0 0) d373 = true := rfl
private def d368_l0 : List DesubTree := d373 :: d368_l1
private theorem d368_l0_ok : checkDesubChildren certSigmaS10Tbl h366_st (A0.setP 0 4) 0 T 0 d368_l0 = true := checkDesubChildren_cons_of d373_ok d368_l1_ok
private def d368 : DesubTree := BS 0 d368_l0
private theorem d368_ok : checkDesubTree certSigmaS10Tbl h366_st (A0.setP 0 4) d368 = true := checkDesubTree_branchS_of rfl d368_l0_ok
private def d367_l4 : List DesubTree := d368 :: d367_tl
private theorem d367_l4_ok : checkDesubChildren certSigmaS10Tbl h366_st A0 0 F 4 d367_l4 = true := checkDesubChildren_cons_of d368_ok d367_tl_ok
private def d374 : DesubTree := (DR 7)
private theorem d374_ok : checkDesubTree certSigmaS10Tbl h366_st (A0.setP 0 3) d374 = true := rfl
private def d367_l3 : List DesubTree := d374 :: d367_l4
private theorem d367_l3_ok : checkDesubChildren certSigmaS10Tbl h366_st A0 0 F 3 d367_l3 = true := checkDesubChildren_cons_of d374_ok d367_l4_ok
private def d375 : DesubTree := (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DR 8)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d375_ok : checkDesubTree certSigmaS10Tbl h366_st (A0.setP 0 2) d375 = true := rfl
private def d367_l2 : List DesubTree := d375 :: d367_l3
private theorem d367_l2_ok : checkDesubChildren certSigmaS10Tbl h366_st A0 0 F 2 d367_l2 = true := checkDesubChildren_cons_of d375_ok d367_l3_ok
private def d376 : DesubTree := (DR 0)
private theorem d376_ok : checkDesubTree certSigmaS10Tbl h366_st (A0.setP 0 1) d376 = true := rfl
private def d367_l1 : List DesubTree := d376 :: d367_l2
private theorem d367_l1_ok : checkDesubChildren certSigmaS10Tbl h366_st A0 0 F 1 d367_l1 = true := checkDesubChildren_cons_of d376_ok d367_l2_ok
private def d377 : DesubTree := (DR 0)
private theorem d377_ok : checkDesubTree certSigmaS10Tbl h366_st (A0.setP 0 0) d377 = true := rfl
private def d367_l0 : List DesubTree := d377 :: d367_l1
private theorem d367_l0_ok : checkDesubChildren certSigmaS10Tbl h366_st A0 0 F 0 d367_l0 = true := checkDesubChildren_cons_of d377_ok d367_l1_ok
private def d367 : DesubTree := BP 0 d367_l0
private theorem d367_ok : checkDesubTree certSigmaS10Tbl h366_st A0 d367 = true := checkDesubTree_branchP_of rfl d367_l0_ok
private def h366 : HereWit := HD d367
private theorem h366_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F] h366 = true := checkHereWit_deadDesub_of (st' := h366_st) rfl d367_ok
private def t378 : ShortTree := PF
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,F] t378 = true := rfl
private def h380 : HereWit := (HD (BS 0 [(DL 7),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h380_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T] h380 = true := rfl
private def h382 : HereWit := (HS (SW 2754 0 1 2 0 [7,2,0,1,8,4,3,9,5,6]))
private theorem h382_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,F] h382 = true := rfl
private def t383 : ShortTree := (PL 9 2)
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F,F] t383 = true := rfl
private def h385 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h385_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,F,T] h385 = true := rfl
private def t386 : ShortTree := PF
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F,T,F] t386 = true := rfl
private def h388 : HereWit := (DF 2)
private theorem h388_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,F,T,T] h388 = true := rfl
private def h390 : HereWit := (DF 2)
private theorem h390_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,F,T,T,F] h390 = true := rfl
private def h392 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 7),(BS 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h392_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,F,T,T,F,F] h392 = true := rfl
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F,T,T,F,F,F] t393 = true := rfl
private def t394 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F,T,T,F,F,T] t394 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t394
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F,T,T,F,F] t391 = true := checkShortTree_node_of h392_ok t393_ok t394_ok
private def t395 : ShortTree := PF
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F,T,T,F,T] t395 = true := rfl
private def t389 : ShortTree := SN (some h390) t391 t395
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F,T,T,F] t389 = true := checkShortTree_node_of h390_ok t391_ok t395_ok
private def t396 : ShortTree := PF
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F,T,T,T] t396 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t396
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F,T,T] t387 = true := checkShortTree_node_of h388_ok t389_ok t396_ok
private def t384 : ShortTree := SN (some h385) t386 t387
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F,T] t384 = true := checkShortTree_node_of h385_ok t386_ok t387_ok
private def t381 : ShortTree := SN (some h382) t383 t384
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,F] t381 = true := checkShortTree_node_of h382_ok t383_ok t384_ok
private def h398 : HereWit := (DF 2)
private theorem h398_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,T] h398 = true := rfl
private def h400 : HereWit := (DF 2)
private theorem h400_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,T,F] h400 = true := rfl
private def h402 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]))
private theorem h402_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,T,F,F] h402 = true := rfl
private def t403 : ShortTree := PF
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F,F,F] t403 = true := rfl
private def h405 : HereWit := (DF 2)
private theorem h405_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,T,F,F,T] h405 = true := rfl
private def h407 : HereWit := (DF 2)
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,T,F,F,T,F] h407 = true := rfl
private def h409 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 7),(BS 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(BP 1 [(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 7),(DR 0),(DR 0),(DR 7)]))
private theorem h409_ok : checkHereWit certSigmaS10Tbl st_2226 3 [T,F,F,T,T,F,F,T,F,F] h409 = true := rfl
private def t410 : ShortTree := PF
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F,F,T,F,F,F] t410 = true := rfl
private def t411 : ShortTree := (SN (some (DF 9)) (SL (HS (SW 2755 0 1 2 0 [7,2,0,1,8,4,3,9,5,6]))) (PL 9 2))
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F,F,T,F,F,T] t411 = true := rfl
private def t408 : ShortTree := SN (some h409) t410 t411
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F,F,T,F,F] t408 = true := checkShortTree_node_of h409_ok t410_ok t411_ok
private def t412 : ShortTree := PF
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F,F,T,F,T] t412 = true := rfl
private def t406 : ShortTree := SN (some h407) t408 t412
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F,F,T,F] t406 = true := checkShortTree_node_of h407_ok t408_ok t412_ok
private def t413 : ShortTree := PF
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F,F,T,T] t413 = true := rfl
private def t404 : ShortTree := SN (some h405) t406 t413
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F,F,T] t404 = true := checkShortTree_node_of h405_ok t406_ok t413_ok
private def t401 : ShortTree := SN (some h402) t403 t404
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F,F] t401 = true := checkShortTree_node_of h402_ok t403_ok t404_ok
private def t414 : ShortTree := PF
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F,T] t414 = true := rfl
private def t399 : ShortTree := SN (some h400) t401 t414
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,F] t399 = true := checkShortTree_node_of h400_ok t401_ok t414_ok
private def t415 : ShortTree := PF
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T,T] t415 = true := rfl
private def t397 : ShortTree := SN (some h398) t399 t415
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T,T] t397 = true := checkShortTree_node_of h398_ok t399_ok t415_ok
private def t379 : ShortTree := SN (some h380) t381 t397
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t397_ok
private def t365 : ShortTree := SN (some h366) t378 t379
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,F] t365 = true := checkShortTree_node_of h366_ok t378_ok t379_ok
private def t416 : ShortTree := (PL 2 1)
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F,T] t416 = true := rfl
private def t363 : ShortTree := SN (some h364) t365 t416
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,F] t363 = true := checkShortTree_node_of h364_ok t365_ok t416_ok
private def t417 : ShortTree := (PL 2 1)
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T,T] t417 = true := rfl
private def t361 : ShortTree := SN (some h362) t363 t417
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [T] t361 = true := checkShortTree_node_of h362_ok t363_ok t417_ok
private def t353 : ShortTree := SN none t354 t361
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_2226 3 T [] t353 = true := checkShortTree_node_of rfl t354_ok t361_ok
private theorem st_2226_ok : ∃ st mv, certSigmaS10Tbl.get 2226 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2226) (mv := MF 3 T (LS (SW 2752 3 0 1 2 [7,8,9,2,0,1,4,3,5,6])) t353) rfl (checkSigmaMove_freeze_of rfl rfl t353_ok)

private def st_2227 : SState := (SS [(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 1)
private def lst_2227 : SState := ⟨st_2227.frags, setBit4 st_2227.lmask 2⟩
private def d418_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d418_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2227 A0 2 F 3 d418_tl = true := rfl
private def d419_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 2 [(DG 9 0),(DL 6),(DL 6),(DL 6),(DG 9 0),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 9 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d419_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2227 (A0.setP 2 2) 0 T 5 d419_tl = true := rfl
private def d420 : DesubTree := (BS 2 [(DG 9 0),(DL 6),(DL 6),(DL 6),(DG 9 0),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 9 0),(DL 6),(DL 6),(DL 6)])
private theorem d420_ok : checkDesubTree certSigmaS10Tbl lst_2227 ((A0.setP 2 2).setS 0 4) d420 = true := rfl
private def d419_l4 : List DesubTree := d420 :: d419_tl
private theorem d419_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2227 (A0.setP 2 2) 0 T 4 d419_l4 = true := checkDesubChildren_cons_of d420_ok d419_tl_ok
private def d421 : DesubTree := (DG 2 1)
private theorem d421_ok : checkDesubTree certSigmaS10Tbl lst_2227 ((A0.setP 2 2).setS 0 3) d421 = true := rfl
private def d419_l3 : List DesubTree := d421 :: d419_l4
private theorem d419_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2227 (A0.setP 2 2) 0 T 3 d419_l3 = true := checkDesubChildren_cons_of d421_ok d419_l4_ok
private def d422 : DesubTree := (DG 2 1)
private theorem d422_ok : checkDesubTree certSigmaS10Tbl lst_2227 ((A0.setP 2 2).setS 0 2) d422 = true := rfl
private def d419_l2 : List DesubTree := d422 :: d419_l3
private theorem d419_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2227 (A0.setP 2 2) 0 T 2 d419_l2 = true := checkDesubChildren_cons_of d422_ok d419_l3_ok
private def d423 : DesubTree := (DG 2 1)
private theorem d423_ok : checkDesubTree certSigmaS10Tbl lst_2227 ((A0.setP 2 2).setS 0 1) d423 = true := rfl
private def d419_l1 : List DesubTree := d423 :: d419_l2
private theorem d419_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2227 (A0.setP 2 2) 0 T 1 d419_l1 = true := checkDesubChildren_cons_of d423_ok d419_l2_ok
private def d424 : DesubTree := (DG 2 1)
private theorem d424_ok : checkDesubTree certSigmaS10Tbl lst_2227 ((A0.setP 2 2).setS 0 0) d424 = true := rfl
private def d419_l0 : List DesubTree := d424 :: d419_l1
private theorem d419_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2227 (A0.setP 2 2) 0 T 0 d419_l0 = true := checkDesubChildren_cons_of d424_ok d419_l1_ok
private def d419 : DesubTree := BS 0 d419_l0
private theorem d419_ok : checkDesubTree certSigmaS10Tbl lst_2227 (A0.setP 2 2) d419 = true := checkDesubTree_branchS_of rfl d419_l0_ok
private def d418_l2 : List DesubTree := d419 :: d418_tl
private theorem d418_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2227 A0 2 F 2 d418_l2 = true := checkDesubChildren_cons_of d419_ok d418_tl_ok
private def d425 : DesubTree := (DR 6)
private theorem d425_ok : checkDesubTree certSigmaS10Tbl lst_2227 (A0.setP 2 1) d425 = true := rfl
private def d418_l1 : List DesubTree := d425 :: d418_l2
private theorem d418_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2227 A0 2 F 1 d418_l1 = true := checkDesubChildren_cons_of d425_ok d418_l2_ok
private def d426 : DesubTree := (DR 6)
private theorem d426_ok : checkDesubTree certSigmaS10Tbl lst_2227 (A0.setP 2 0) d426 = true := rfl
private def d418_l0 : List DesubTree := d426 :: d418_l1
private theorem d418_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2227 A0 2 F 0 d418_l0 = true := checkDesubChildren_cons_of d426_ok d418_l1_ok
private def d418 : DesubTree := BP 2 d418_l0
private theorem d418_ok : checkDesubTree certSigmaS10Tbl lst_2227 A0 d418 = true := checkDesubTree_branchP_of rfl d418_l0_ok
private def t428 : ShortTree := (PL 9 1)
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [F] t428 = true := rfl
private def h430 : HereWit := (DF 2)
private theorem h430_ok : checkHereWit certSigmaS10Tbl st_2227 2 [T] h430 = true := rfl
private def h432 : HereWit := (DF 2)
private theorem h432_ok : checkHereWit certSigmaS10Tbl st_2227 2 [T,F] h432 = true := rfl
private def h434 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h434_ok : checkHereWit certSigmaS10Tbl st_2227 2 [T,F,F] h434 = true := rfl
private def t435 : ShortTree := PF
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T,F,F,F] t435 = true := rfl
private def h437 : HereWit := (DF 6)
private theorem h437_ok : checkHereWit certSigmaS10Tbl st_2227 2 [T,F,F,T] h437 = true := rfl
private def t438 : ShortTree := (SN (some (DF 6)) (PL 8 2) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T,F,F,T,F] t438 = true := rfl
private def h440 : HereWit := (DF 2)
private theorem h440_ok : checkHereWit certSigmaS10Tbl st_2227 2 [T,F,F,T,T] h440 = true := rfl
private def t441 : ShortTree := (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))) PF (SN (some (DF 6)) (SL (DF 6)) (PL 8 2))) PF) PF)) PF)
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T,F,F,T,T,F] t441 = true := rfl
private def t442 : ShortTree := PF
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T,F,F,T,T,T] t442 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T,F,F,T,T] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T,F,F,T] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t433 : ShortTree := SN (some h434) t435 t436
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T,F,F] t433 = true := checkShortTree_node_of h434_ok t435_ok t436_ok
private def t443 : ShortTree := (PL 2 1)
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T,F,T] t443 = true := rfl
private def t431 : ShortTree := SN (some h432) t433 t443
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T,F] t431 = true := checkShortTree_node_of h432_ok t433_ok t443_ok
private def t444 : ShortTree := (PL 2 1)
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T,T] t444 = true := rfl
private def t429 : ShortTree := SN (some h430) t431 t444
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [T] t429 = true := checkShortTree_node_of h430_ok t431_ok t444_ok
private def t427 : ShortTree := SN none t428 t429
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_2227 2 T [] t427 = true := checkShortTree_node_of rfl t428_ok t429_ok
private theorem st_2227_ok : ∃ st mv, certSigmaS10Tbl.get 2227 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2227) (mv := MF 2 T (LD d418) t427) rfl (checkSigmaMove_freeze_of rfl d418_ok t427_ok)

private def st_2228 : SState := (SS [(SF [0,0] [[T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T] [F,F,T,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T,T]] [] [F]),(SF [2] [] [F,T,T] [T,F,T,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T]] [] [T])] 1)
private def lst_2228 : SState := ⟨st_2228.frags, setBit4 st_2228.lmask 2⟩
private def d445_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2228 A0 2 F 3 d445_tl = true := rfl
private def d446_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 2 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 9 0),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d446_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2228 (A0.setP 2 2) 0 T 5 d446_tl = true := rfl
private def d447 : DesubTree := (BS 2 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 9 0),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])
private theorem d447_ok : checkDesubTree certSigmaS10Tbl lst_2228 ((A0.setP 2 2).setS 0 4) d447 = true := rfl
private def d446_l4 : List DesubTree := d447 :: d446_tl
private theorem d446_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2228 (A0.setP 2 2) 0 T 4 d446_l4 = true := checkDesubChildren_cons_of d447_ok d446_tl_ok
private def d448 : DesubTree := (DG 2 1)
private theorem d448_ok : checkDesubTree certSigmaS10Tbl lst_2228 ((A0.setP 2 2).setS 0 3) d448 = true := rfl
private def d446_l3 : List DesubTree := d448 :: d446_l4
private theorem d446_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2228 (A0.setP 2 2) 0 T 3 d446_l3 = true := checkDesubChildren_cons_of d448_ok d446_l4_ok
private def d449 : DesubTree := (DG 2 1)
private theorem d449_ok : checkDesubTree certSigmaS10Tbl lst_2228 ((A0.setP 2 2).setS 0 2) d449 = true := rfl
private def d446_l2 : List DesubTree := d449 :: d446_l3
private theorem d446_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2228 (A0.setP 2 2) 0 T 2 d446_l2 = true := checkDesubChildren_cons_of d449_ok d446_l3_ok
private def d450 : DesubTree := (DG 2 1)
private theorem d450_ok : checkDesubTree certSigmaS10Tbl lst_2228 ((A0.setP 2 2).setS 0 1) d450 = true := rfl
private def d446_l1 : List DesubTree := d450 :: d446_l2
private theorem d446_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2228 (A0.setP 2 2) 0 T 1 d446_l1 = true := checkDesubChildren_cons_of d450_ok d446_l2_ok
private def d451 : DesubTree := (DG 2 1)
private theorem d451_ok : checkDesubTree certSigmaS10Tbl lst_2228 ((A0.setP 2 2).setS 0 0) d451 = true := rfl
private def d446_l0 : List DesubTree := d451 :: d446_l1
private theorem d446_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2228 (A0.setP 2 2) 0 T 0 d446_l0 = true := checkDesubChildren_cons_of d451_ok d446_l1_ok
private def d446 : DesubTree := BS 0 d446_l0
private theorem d446_ok : checkDesubTree certSigmaS10Tbl lst_2228 (A0.setP 2 2) d446 = true := checkDesubTree_branchS_of rfl d446_l0_ok
private def d445_l2 : List DesubTree := d446 :: d445_tl
private theorem d445_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2228 A0 2 F 2 d445_l2 = true := checkDesubChildren_cons_of d446_ok d445_tl_ok
private def d452 : DesubTree := (DR 6)
private theorem d452_ok : checkDesubTree certSigmaS10Tbl lst_2228 (A0.setP 2 1) d452 = true := rfl
private def d445_l1 : List DesubTree := d452 :: d445_l2
private theorem d445_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2228 A0 2 F 1 d445_l1 = true := checkDesubChildren_cons_of d452_ok d445_l2_ok
private def d453 : DesubTree := (DR 6)
private theorem d453_ok : checkDesubTree certSigmaS10Tbl lst_2228 (A0.setP 2 0) d453 = true := rfl
private def d445_l0 : List DesubTree := d453 :: d445_l1
private theorem d445_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2228 A0 2 F 0 d445_l0 = true := checkDesubChildren_cons_of d453_ok d445_l1_ok
private def d445 : DesubTree := BP 2 d445_l0
private theorem d445_ok : checkDesubTree certSigmaS10Tbl lst_2228 A0 d445 = true := checkDesubTree_branchP_of rfl d445_l0_ok
private def t454 : ShortTree := (SN none (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0))
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_2228 2 T [] t454 = true := rfl
private theorem st_2228_ok : ∃ st mv, certSigmaS10Tbl.get 2228 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2228) (mv := MF 2 T (LD d445) t454) rfl (checkSigmaMove_freeze_of rfl d445_ok t454_ok)

private def sl25 : List SigmaMove := [
  (MF 2 T (LS (SW 2756 2 0 1 0 [6,9,7,8,2,0,1,3,4,5])) (SN none (SN (some (DF 6)) (PL 8 2) (SN (some (DF 6)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 6 0) (PL 8 2))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0))) (PL 2 1)) (PL 2 1))))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 2229 sl25 = true := rfl

private def st_2230 : SState := (SS [(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [2] [] [T,F,F,T] [T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T]] [] [T])] 1)
private def lst_2230 : SState := ⟨st_2230.frags, setBit4 st_2230.lmask 2⟩
private def d455_tl : List DesubTree := [(BS 0 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 9 0),(DL 6),(DL 6),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d455_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2230 A0 2 F 4 d455_tl = true := rfl
private def d456 : DesubTree := (DR 6)
private theorem d456_ok : checkDesubTree certSigmaS10Tbl lst_2230 (A0.setP 2 3) d456 = true := rfl
private def d455_l3 : List DesubTree := d456 :: d455_tl
private theorem d455_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2230 A0 2 F 3 d455_l3 = true := checkDesubChildren_cons_of d456_ok d455_tl_ok
private def d457_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 2 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(DL 6),(DG 9 0),(DL 6),(DL 6),(DG 9 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d457_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2230 (A0.setP 2 2) 0 T 5 d457_tl = true := rfl
private def d458 : DesubTree := (BS 2 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(DL 6),(DG 9 0),(DL 6),(DL 6),(DG 9 0),(DL 6),(DL 6),(DL 6)])
private theorem d458_ok : checkDesubTree certSigmaS10Tbl lst_2230 ((A0.setP 2 2).setS 0 4) d458 = true := rfl
private def d457_l4 : List DesubTree := d458 :: d457_tl
private theorem d457_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2230 (A0.setP 2 2) 0 T 4 d457_l4 = true := checkDesubChildren_cons_of d458_ok d457_tl_ok
private def d459 : DesubTree := (DG 2 1)
private theorem d459_ok : checkDesubTree certSigmaS10Tbl lst_2230 ((A0.setP 2 2).setS 0 3) d459 = true := rfl
private def d457_l3 : List DesubTree := d459 :: d457_l4
private theorem d457_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2230 (A0.setP 2 2) 0 T 3 d457_l3 = true := checkDesubChildren_cons_of d459_ok d457_l4_ok
private def d460 : DesubTree := (DG 2 1)
private theorem d460_ok : checkDesubTree certSigmaS10Tbl lst_2230 ((A0.setP 2 2).setS 0 2) d460 = true := rfl
private def d457_l2 : List DesubTree := d460 :: d457_l3
private theorem d457_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2230 (A0.setP 2 2) 0 T 2 d457_l2 = true := checkDesubChildren_cons_of d460_ok d457_l3_ok
private def d461 : DesubTree := (DG 2 1)
private theorem d461_ok : checkDesubTree certSigmaS10Tbl lst_2230 ((A0.setP 2 2).setS 0 1) d461 = true := rfl
private def d457_l1 : List DesubTree := d461 :: d457_l2
private theorem d457_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2230 (A0.setP 2 2) 0 T 1 d457_l1 = true := checkDesubChildren_cons_of d461_ok d457_l2_ok
private def d462 : DesubTree := (DG 2 1)
private theorem d462_ok : checkDesubTree certSigmaS10Tbl lst_2230 ((A0.setP 2 2).setS 0 0) d462 = true := rfl
private def d457_l0 : List DesubTree := d462 :: d457_l1
private theorem d457_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2230 (A0.setP 2 2) 0 T 0 d457_l0 = true := checkDesubChildren_cons_of d462_ok d457_l1_ok
private def d457 : DesubTree := BS 0 d457_l0
private theorem d457_ok : checkDesubTree certSigmaS10Tbl lst_2230 (A0.setP 2 2) d457 = true := checkDesubTree_branchS_of rfl d457_l0_ok
private def d455_l2 : List DesubTree := d457 :: d455_l3
private theorem d455_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2230 A0 2 F 2 d455_l2 = true := checkDesubChildren_cons_of d457_ok d455_l3_ok
private def d463 : DesubTree := (DR 6)
private theorem d463_ok : checkDesubTree certSigmaS10Tbl lst_2230 (A0.setP 2 1) d463 = true := rfl
private def d455_l1 : List DesubTree := d463 :: d455_l2
private theorem d455_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2230 A0 2 F 1 d455_l1 = true := checkDesubChildren_cons_of d463_ok d455_l2_ok
private def d464 : DesubTree := (DR 6)
private theorem d464_ok : checkDesubTree certSigmaS10Tbl lst_2230 (A0.setP 2 0) d464 = true := rfl
private def d455_l0 : List DesubTree := d464 :: d455_l1
private theorem d455_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2230 A0 2 F 0 d455_l0 = true := checkDesubChildren_cons_of d464_ok d455_l1_ok
private def d455 : DesubTree := BP 2 d455_l0
private theorem d455_ok : checkDesubTree certSigmaS10Tbl lst_2230 A0 d455 = true := checkDesubTree_branchP_of rfl d455_l0_ok
private def t466 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))) (PL 8 2) (SN (some (DF 6)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 9)) PF (SN (some (DF 6)) (PL 9 1) (PL 8 2))) PF) PF)))
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_2230 2 T [F] t466 = true := rfl
private def t467 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0))) (PL 2 1)) (PL 2 1))
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_2230 2 T [T] t467 = true := rfl
private def t465 : ShortTree := SN none t466 t467
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_2230 2 T [] t465 = true := checkShortTree_node_of rfl t466_ok t467_ok
private theorem st_2230_ok : ∃ st mv, certSigmaS10Tbl.get 2230 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2230) (mv := MF 2 T (LD d455) t465) rfl (checkSigmaMove_freeze_of rfl d455_ok t465_ok)

private def st_2231 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T] [F,T,F,F,T,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T]] [] [F]),(SF [2] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T]] [] [T])] 1)
private def t468 : ShortTree := (SN none (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0))
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_2231 2 T [] t468 = true := rfl
private theorem st_2231_ok : ∃ st mv, certSigmaS10Tbl.get 2231 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2231) (mv := MF 2 T (LD (BS 2 [(DL 6),(BP 0 [(DR 0),(DR 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]),(DG 2 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])) t468) rfl (checkSigmaMove_freeze_of rfl rfl t468_ok)

private def st_2232 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 1)
private def t469 : ShortTree := (SN none (PL 6 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 9 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SL (HS (SW 2758 0 1 0 0 [6,0,2,1,3,7,4,5]))) (PL 8 2))) PF) PF)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_2232 2 T [] t469 = true := rfl
private theorem st_2232_ok : ∃ st mv, certSigmaS10Tbl.get 2232 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2232) (mv := MF 2 T (LS (SW 2757 2 0 1 0 [6,9,7,8,2,0,1,3,4,5])) t469) rfl (checkSigmaMove_freeze_of rfl rfl t469_ok)

private def st_2233 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T]] [] [T])] 1)
private def lst_2233 : SState := ⟨st_2233.frags, setBit4 st_2233.lmask 2⟩
private def d470_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d470_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2233 A0 2 T 1 d470_tl = true := rfl
private def d471_tl : List DesubTree := [(DG 2 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]),(DR 0),(DR 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)])]
private theorem d471_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2233 (A0.setS 2 0) 0 F 4 d471_tl = true := rfl
private def d472 : DesubTree := (DG 2 0)
private theorem d472_ok : checkDesubTree certSigmaS10Tbl lst_2233 ((A0.setS 2 0).setP 0 3) d472 = true := rfl
private def d471_l3 : List DesubTree := d472 :: d471_tl
private theorem d471_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2233 (A0.setS 2 0) 0 F 3 d471_l3 = true := checkDesubChildren_cons_of d472_ok d471_tl_ok
private def d473 : DesubTree := (DG 2 0)
private theorem d473_ok : checkDesubTree certSigmaS10Tbl lst_2233 ((A0.setS 2 0).setP 0 2) d473 = true := rfl
private def d471_l2 : List DesubTree := d473 :: d471_l3
private theorem d471_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2233 (A0.setS 2 0) 0 F 2 d471_l2 = true := checkDesubChildren_cons_of d473_ok d471_l3_ok
private def d474 : DesubTree := (DR 0)
private theorem d474_ok : checkDesubTree certSigmaS10Tbl lst_2233 ((A0.setS 2 0).setP 0 1) d474 = true := rfl
private def d471_l1 : List DesubTree := d474 :: d471_l2
private theorem d471_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2233 (A0.setS 2 0) 0 F 1 d471_l1 = true := checkDesubChildren_cons_of d474_ok d471_l2_ok
private def d475 : DesubTree := (DR 0)
private theorem d475_ok : checkDesubTree certSigmaS10Tbl lst_2233 ((A0.setS 2 0).setP 0 0) d475 = true := rfl
private def d471_l0 : List DesubTree := d475 :: d471_l1
private theorem d471_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2233 (A0.setS 2 0) 0 F 0 d471_l0 = true := checkDesubChildren_cons_of d475_ok d471_l1_ok
private def d471 : DesubTree := BP 0 d471_l0
private theorem d471_ok : checkDesubTree certSigmaS10Tbl lst_2233 (A0.setS 2 0) d471 = true := checkDesubTree_branchP_of rfl d471_l0_ok
private def d470_l0 : List DesubTree := d471 :: d470_tl
private theorem d470_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2233 A0 2 T 0 d470_l0 = true := checkDesubChildren_cons_of d471_ok d470_tl_ok
private def d470 : DesubTree := BS 2 d470_l0
private theorem d470_ok : checkDesubTree certSigmaS10Tbl lst_2233 A0 d470 = true := checkDesubTree_branchS_of rfl d470_l0_ok
private def t476 : ShortTree := (SN none (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0))
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_2233 2 T [] t476 = true := rfl
private theorem st_2233_ok : ∃ st mv, certSigmaS10Tbl.get 2233 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2233) (mv := MF 2 T (LD d470) t476) rfl (checkSigmaMove_freeze_of rfl d470_ok t476_ok)

private def st_2234 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 1)
private def t477 : ShortTree := (SN none (PL 9 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0))) (PL 2 1)) (PL 2 1)))
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_2234 2 T [] t477 = true := rfl
private theorem st_2234_ok : ∃ st mv, certSigmaS10Tbl.get 2234 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2234) (mv := MF 2 T (LD (BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DG 9 0),(DL 6),(DL 6),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DR 6),(DR 6),(DR 6),(DR 6)])) t477) rfl (checkSigmaMove_freeze_of rfl rfl t477_ok)

private def st_2235 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 1)
private def t478 : ShortTree := (SN none (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0))
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_2235 2 T [] t478 = true := rfl
private theorem st_2235_ok : ∃ st mv, certSigmaS10Tbl.get 2235 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2235) (mv := MF 2 T (LD (BS 2 [(DL 6),(BP 0 [(DR 0),(DR 0),(DG 2 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]),(DG 2 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])) t478) rfl (checkSigmaMove_freeze_of rfl rfl t478_ok)

private def st_2236 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [] [T])] 1)
private def lst_2236 : SState := ⟨st_2236.frags, setBit4 st_2236.lmask 2⟩
private def d479_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d479_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2236 A0 2 T 1 d479_tl = true := rfl
private def d480_tl : List DesubTree := [(DG 2 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]),(DR 0),(DR 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)])]
private theorem d480_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2236 (A0.setS 2 0) 0 F 4 d480_tl = true := rfl
private def d481 : DesubTree := (DG 2 0)
private theorem d481_ok : checkDesubTree certSigmaS10Tbl lst_2236 ((A0.setS 2 0).setP 0 3) d481 = true := rfl
private def d480_l3 : List DesubTree := d481 :: d480_tl
private theorem d480_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2236 (A0.setS 2 0) 0 F 3 d480_l3 = true := checkDesubChildren_cons_of d481_ok d480_tl_ok
private def d482 : DesubTree := (DG 2 0)
private theorem d482_ok : checkDesubTree certSigmaS10Tbl lst_2236 ((A0.setS 2 0).setP 0 2) d482 = true := rfl
private def d480_l2 : List DesubTree := d482 :: d480_l3
private theorem d480_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2236 (A0.setS 2 0) 0 F 2 d480_l2 = true := checkDesubChildren_cons_of d482_ok d480_l3_ok
private def d483 : DesubTree := (DR 0)
private theorem d483_ok : checkDesubTree certSigmaS10Tbl lst_2236 ((A0.setS 2 0).setP 0 1) d483 = true := rfl
private def d480_l1 : List DesubTree := d483 :: d480_l2
private theorem d480_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2236 (A0.setS 2 0) 0 F 1 d480_l1 = true := checkDesubChildren_cons_of d483_ok d480_l2_ok
private def d484 : DesubTree := (DR 0)
private theorem d484_ok : checkDesubTree certSigmaS10Tbl lst_2236 ((A0.setS 2 0).setP 0 0) d484 = true := rfl
private def d480_l0 : List DesubTree := d484 :: d480_l1
private theorem d480_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2236 (A0.setS 2 0) 0 F 0 d480_l0 = true := checkDesubChildren_cons_of d484_ok d480_l1_ok
private def d480 : DesubTree := BP 0 d480_l0
private theorem d480_ok : checkDesubTree certSigmaS10Tbl lst_2236 (A0.setS 2 0) d480 = true := checkDesubTree_branchP_of rfl d480_l0_ok
private def d479_l0 : List DesubTree := d480 :: d479_tl
private theorem d479_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2236 A0 2 T 0 d479_l0 = true := checkDesubChildren_cons_of d480_ok d479_tl_ok
private def d479 : DesubTree := BS 2 d479_l0
private theorem d479_ok : checkDesubTree certSigmaS10Tbl lst_2236 A0 d479 = true := checkDesubTree_branchS_of rfl d479_l0_ok
private def t485 : ShortTree := (SN none (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0))
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_2236 2 T [] t485 = true := rfl
private theorem st_2236_ok : ∃ st mv, certSigmaS10Tbl.get 2236 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2236) (mv := MF 2 T (LD d479) t485) rfl (checkSigmaMove_freeze_of rfl d479_ok t485_ok)

private def st_2237 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def t486 : ShortTree := (SN none (SN (some (DF 3)) (PL 3 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) (PL 5 1))) PF) PF))) (PL 5 1))
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_2237 1 T [] t486 = true := rfl
private theorem st_2237_ok : ∃ st mv, certSigmaS10Tbl.get 2237 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2237) (mv := MF 1 T (LD (BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DR 3)])) t486) rfl (checkSigmaMove_freeze_of rfl rfl t486_ok)

private def st_2238 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t487 : ShortTree := (SN none (PL 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 3 0) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 1) (SN (some (DF 3)) (SL (HS (SW 2760 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF))) PF) PF))) (PL 5 1))) (PL 1 1)) (PL 1 1)))
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_2238 1 T [] t487 = true := rfl
private theorem st_2238_ok : ∃ st mv, certSigmaS10Tbl.get 2238 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2238) (mv := MF 1 T (LS (SW 2759 1 0 2 0 [3,5,4,1,0,2,6,8,7,9])) t487) rfl (checkSigmaMove_freeze_of rfl rfl t487_ok)

private def st_2239 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def lst_2239 : SState := ⟨st_2239.frags, setBit4 st_2239.lmask 2⟩
private def d488_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d488_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2239 A0 0 F 3 d488_tl = true := rfl
private def d489_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d489_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2239 (A0.setP 0 2) 2 T 5 d489_tl = true := rfl
private def d490 : DesubTree := (BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d490_ok : checkDesubTree certSigmaS10Tbl lst_2239 ((A0.setP 0 2).setS 2 4) d490 = true := rfl
private def d489_l4 : List DesubTree := d490 :: d489_tl
private theorem d489_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2239 (A0.setP 0 2) 2 T 4 d489_l4 = true := checkDesubChildren_cons_of d490_ok d489_tl_ok
private def d491 : DesubTree := (DG 3 0)
private theorem d491_ok : checkDesubTree certSigmaS10Tbl lst_2239 ((A0.setP 0 2).setS 2 3) d491 = true := rfl
private def d489_l3 : List DesubTree := d491 :: d489_l4
private theorem d489_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2239 (A0.setP 0 2) 2 T 3 d489_l3 = true := checkDesubChildren_cons_of d491_ok d489_l4_ok
private def d492 : DesubTree := (DG 3 0)
private theorem d492_ok : checkDesubTree certSigmaS10Tbl lst_2239 ((A0.setP 0 2).setS 2 2) d492 = true := rfl
private def d489_l2 : List DesubTree := d492 :: d489_l3
private theorem d489_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2239 (A0.setP 0 2) 2 T 2 d489_l2 = true := checkDesubChildren_cons_of d492_ok d489_l3_ok
private def d493 : DesubTree := (DG 3 0)
private theorem d493_ok : checkDesubTree certSigmaS10Tbl lst_2239 ((A0.setP 0 2).setS 2 1) d493 = true := rfl
private def d489_l1 : List DesubTree := d493 :: d489_l2
private theorem d489_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2239 (A0.setP 0 2) 2 T 1 d489_l1 = true := checkDesubChildren_cons_of d493_ok d489_l2_ok
private def d494 : DesubTree := (DG 3 0)
private theorem d494_ok : checkDesubTree certSigmaS10Tbl lst_2239 ((A0.setP 0 2).setS 2 0) d494 = true := rfl
private def d489_l0 : List DesubTree := d494 :: d489_l1
private theorem d489_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2239 (A0.setP 0 2) 2 T 0 d489_l0 = true := checkDesubChildren_cons_of d494_ok d489_l1_ok
private def d489 : DesubTree := BS 2 d489_l0
private theorem d489_ok : checkDesubTree certSigmaS10Tbl lst_2239 (A0.setP 0 2) d489 = true := checkDesubTree_branchS_of rfl d489_l0_ok
private def d488_l2 : List DesubTree := d489 :: d488_tl
private theorem d488_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2239 A0 0 F 2 d488_l2 = true := checkDesubChildren_cons_of d489_ok d488_tl_ok
private def d495 : DesubTree := (DR 0)
private theorem d495_ok : checkDesubTree certSigmaS10Tbl lst_2239 (A0.setP 0 1) d495 = true := rfl
private def d488_l1 : List DesubTree := d495 :: d488_l2
private theorem d488_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2239 A0 0 F 1 d488_l1 = true := checkDesubChildren_cons_of d495_ok d488_l2_ok
private def d496 : DesubTree := (DR 0)
private theorem d496_ok : checkDesubTree certSigmaS10Tbl lst_2239 (A0.setP 0 0) d496 = true := rfl
private def d488_l0 : List DesubTree := d496 :: d488_l1
private theorem d488_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2239 A0 0 F 0 d488_l0 = true := checkDesubChildren_cons_of d496_ok d488_l1_ok
private def d488 : DesubTree := BP 0 d488_l0
private theorem d488_ok : checkDesubTree certSigmaS10Tbl lst_2239 A0 d488 = true := checkDesubTree_branchP_of rfl d488_l0_ok
private def h499 : HereWit := (DF 7)
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_2239 2 [F] h499 = true := rfl
private def h501 : HereWit := (DF 6)
private theorem h501_ok : checkHereWit certSigmaS10Tbl st_2239 2 [F,F] h501 = true := rfl
private def t502 : ShortTree := PF
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [F,F,F] t502 = true := rfl
private def h504 : HereWit := (HS (SW 3867 1 0 0 0 [4,8,5,6,0,7,2,1,3]))
private theorem h504_ok : checkHereWit certSigmaS10Tbl st_2239 2 [T,F,F] h504 = true := rfl
private def t505 : ShortTree := (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 6)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (HS (SW 3868 1 0 0 0 [4,8,5,6,0,7,2,1,3]))) (SN (some (DF 3)) (SL (DF 6)) PF) (SN (some (DF 3)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [F,T,F,F] t505 = true := rfl
private def h507 : HereWit := (DF 3)
private theorem h507_ok : checkHereWit certSigmaS10Tbl st_2239 2 [T,T,F,F] h507 = true := rfl
private def h509 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h509_ok : checkHereWit certSigmaS10Tbl st_2239 2 [F,T,T,F,F] h509 = true := rfl
private def t510 : ShortTree := (PR 7 0)
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [F,F,T,T,F,F] t510 = true := rfl
private def t511 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SN (some (DF 6)) PF (SL (DF 6))) PF) (PR 7 0))) PF) PF)
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [T,F,T,T,F,F] t511 = true := rfl
private def t508 : ShortTree := SN (some h509) t510 t511
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [F,T,T,F,F] t508 = true := checkShortTree_node_of h509_ok t510_ok t511_ok
private def t512 : ShortTree := PF
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [T,T,T,F,F] t512 = true := rfl
private def t506 : ShortTree := SN (some h507) t508 t512
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [T,T,F,F] t506 = true := checkShortTree_node_of h507_ok t508_ok t512_ok
private def t503 : ShortTree := SN (some h504) t505 t506
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [T,F,F] t503 = true := checkShortTree_node_of h504_ok t505_ok t506_ok
private def t500 : ShortTree := SN (some h501) t502 t503
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [F,F] t500 = true := checkShortTree_node_of h501_ok t502_ok t503_ok
private def t513 : ShortTree := (PR 7 0)
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [T,F] t513 = true := rfl
private def t498 : ShortTree := SN (some h499) t500 t513
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [F] t498 = true := checkShortTree_node_of h499_ok t500_ok t513_ok
private def t514 : ShortTree := (PR 7 0)
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [T] t514 = true := rfl
private def t497 : ShortTree := SN none t498 t514
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_2239 2 F [] t497 = true := checkShortTree_node_of rfl t498_ok t514_ok
private theorem st_2239_ok : ∃ st mv, certSigmaS10Tbl.get 2239 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2239) (mv := MF 2 F (LD d488) t497) rfl (checkSigmaMove_freeze_of rfl d488_ok t497_ok)

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 2 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 6),(DG 2 0),(DG 2 0),(DL 6),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 2240 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 2 T (LS (SW 2761 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (SN none (SN (some (DF 6)) (PL 8 2) (SN (some (DF 6)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 6 0) (PL 8 2))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0))) (PL 2 1)) (PL 2 1))))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 2243 sl27 = true := rfl

private def st_2244 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T] [T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def lst_2244 : SState := ⟨st_2244.frags, setBit4 st_2244.lmask 2⟩
private def d515_tl : List DesubTree := [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d515_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2244 A0 0 F 3 d515_tl = true := rfl
private def d516_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d516_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2244 (A0.setP 0 2) 2 T 5 d516_tl = true := rfl
private def d517 : DesubTree := (BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d517_ok : checkDesubTree certSigmaS10Tbl lst_2244 ((A0.setP 0 2).setS 2 4) d517 = true := rfl
private def d516_l4 : List DesubTree := d517 :: d516_tl
private theorem d516_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2244 (A0.setP 0 2) 2 T 4 d516_l4 = true := checkDesubChildren_cons_of d517_ok d516_tl_ok
private def d518 : DesubTree := (DG 3 0)
private theorem d518_ok : checkDesubTree certSigmaS10Tbl lst_2244 ((A0.setP 0 2).setS 2 3) d518 = true := rfl
private def d516_l3 : List DesubTree := d518 :: d516_l4
private theorem d516_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2244 (A0.setP 0 2) 2 T 3 d516_l3 = true := checkDesubChildren_cons_of d518_ok d516_l4_ok
private def d519 : DesubTree := (DG 3 0)
private theorem d519_ok : checkDesubTree certSigmaS10Tbl lst_2244 ((A0.setP 0 2).setS 2 2) d519 = true := rfl
private def d516_l2 : List DesubTree := d519 :: d516_l3
private theorem d516_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2244 (A0.setP 0 2) 2 T 2 d516_l2 = true := checkDesubChildren_cons_of d519_ok d516_l3_ok
private def d520 : DesubTree := (DG 3 0)
private theorem d520_ok : checkDesubTree certSigmaS10Tbl lst_2244 ((A0.setP 0 2).setS 2 1) d520 = true := rfl
private def d516_l1 : List DesubTree := d520 :: d516_l2
private theorem d516_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2244 (A0.setP 0 2) 2 T 1 d516_l1 = true := checkDesubChildren_cons_of d520_ok d516_l2_ok
private def d521 : DesubTree := (DG 3 0)
private theorem d521_ok : checkDesubTree certSigmaS10Tbl lst_2244 ((A0.setP 0 2).setS 2 0) d521 = true := rfl
private def d516_l0 : List DesubTree := d521 :: d516_l1
private theorem d516_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2244 (A0.setP 0 2) 2 T 0 d516_l0 = true := checkDesubChildren_cons_of d521_ok d516_l1_ok
private def d516 : DesubTree := BS 2 d516_l0
private theorem d516_ok : checkDesubTree certSigmaS10Tbl lst_2244 (A0.setP 0 2) d516 = true := checkDesubTree_branchS_of rfl d516_l0_ok
private def d515_l2 : List DesubTree := d516 :: d515_tl
private theorem d515_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2244 A0 0 F 2 d515_l2 = true := checkDesubChildren_cons_of d516_ok d515_tl_ok
private def d522 : DesubTree := (DR 0)
private theorem d522_ok : checkDesubTree certSigmaS10Tbl lst_2244 (A0.setP 0 1) d522 = true := rfl
private def d515_l1 : List DesubTree := d522 :: d515_l2
private theorem d515_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2244 A0 0 F 1 d515_l1 = true := checkDesubChildren_cons_of d522_ok d515_l2_ok
private def d523 : DesubTree := (DR 0)
private theorem d523_ok : checkDesubTree certSigmaS10Tbl lst_2244 (A0.setP 0 0) d523 = true := rfl
private def d515_l0 : List DesubTree := d523 :: d515_l1
private theorem d515_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2244 A0 0 F 0 d515_l0 = true := checkDesubChildren_cons_of d523_ok d515_l1_ok
private def d515 : DesubTree := BP 0 d515_l0
private theorem d515_ok : checkDesubTree certSigmaS10Tbl lst_2244 A0 d515 = true := checkDesubTree_branchP_of rfl d515_l0_ok
private def h526 : HereWit := (HS (SW 3867 1 0 0 0 [8,4,6,5,7,0,2,3,1]))
private theorem h526_ok : checkHereWit certSigmaS10Tbl st_2244 2 [F] h526 = true := rfl
private def t527 : ShortTree := (PL 6 1)
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_2244 2 T [F,F] t527 = true := rfl
private def t528 : ShortTree := (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 3 1) (PL 6 1)) (PL 6 1))) PF) PF))
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_2244 2 T [F,T] t528 = true := rfl
private def t525 : ShortTree := SN (some h526) t527 t528
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_2244 2 T [F] t525 = true := checkShortTree_node_of h526_ok t527_ok t528_ok
private def t529 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0))) (PL 3 1)) (PL 3 1))
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_2244 2 T [T] t529 = true := rfl
private def t524 : ShortTree := SN none t525 t529
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_2244 2 T [] t524 = true := checkShortTree_node_of rfl t525_ok t529_ok
private theorem st_2244_ok : ∃ st mv, certSigmaS10Tbl.get 2244 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2244) (mv := MF 2 T (LD d515) t524) rfl (checkSigmaMove_freeze_of rfl d515_ok t524_ok)

private def sl28 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 2 T (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 6),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 2245 sl28 = true := rfl

private def st_2247 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 1)
private def t530 : ShortTree := (SN none (PL 6 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (PL 9 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 6)) (SL (HS (SW 2763 0 1 0 0 [0,6,2,1,3,7,4,5]))) (PL 8 2))) PF) PF)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_2247 2 T [] t530 = true := rfl
private theorem st_2247_ok : ∃ st mv, certSigmaS10Tbl.get 2247 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2247) (mv := MF 2 T (LS (SW 2762 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) t530) rfl (checkSigmaMove_freeze_of rfl rfl t530_ok)

private def sl29 : List SigmaMove := [
  (MF 1 F (LS (SW 2764 1 0 0 0 [4,5,7,8,6,0,1,2,3])) (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) (PR 4 0))) (PR 4 0))),
  (MF 2 T (LD (BS 0 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 6),(DG 2 1),(DG 2 1),(DR 6)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 2248 sl29 = true := rfl

private def st_2250 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def t531 : ShortTree := (SN none (SN (some (DF 7)) (PL 6 1) (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 6)) (PL 7 0) (PL 6 1))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 6 1) (PL 7 0)) (PL 7 0))) (PL 3 1)) (PL 3 1)))
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_2250 2 T [] t531 = true := rfl
private theorem st_2250_ok : ∃ st mv, certSigmaS10Tbl.get 2250 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2250) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t531) rfl (checkSigmaMove_freeze_of rfl rfl t531_ok)

private def sl30 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(DL 0),(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 6),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0))),
  (MF 2 T (LD (BS 0 [(BP 2 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 6),(DG 2 1),(DG 2 1),(DR 6)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 6)) (PL 8 2) (PL 6 0)) (PL 6 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 2251 sl30 = true := rfl

private def st_2253 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def t532 : ShortTree := (SN none (SN (some (HS (SW 3868 0 2 0 0 [3,0,2,1,4,5,6,7,8]))) (PL 2 1) (SN (some (DF 3)) (PL 3 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 3 0) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 3)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 2 1) (PL 3 0)) (PL 3 0))) (PL 3 0)) (PL 3 0)))
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_2253 1 T [] t532 = true := rfl
private theorem st_2253_ok : ∃ st mv, certSigmaS10Tbl.get 2253 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2253) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t532) rfl (checkSigmaMove_freeze_of rfl rfl t532_ok)

private def st_2254 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t533 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (HS (SW 2248 0 2 0 0 [3,0,2,1,4,5,6,7,8]))) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF))) PF) (PR 2 2))) (PR 3 0))
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_2254 1 F [] t533 = true := rfl
private theorem st_2254_ok : ∃ st mv, certSigmaS10Tbl.get 2254 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2254) (mv := MF 1 F (LS (SW 2765 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t533) rfl (checkSigmaMove_freeze_of rfl rfl t533_ok)

private def sl31 : List SigmaMove := [
  (MF 0 F (LS (SW 2766 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2767 1 0 0 0 [0,1,2,3,4]))) (PR 1 0) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 2255 sl31 = true := rfl

private def st_2256 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 3)
private def h536 : HereWit := (HS (SW 3731 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))
private theorem h536_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F] h536 = true := rfl
private def h538_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T] [T,F,F,T]),(SF [3] [] [F,F,T] [T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T]] [] [T])] 3)
private def d539_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6)]
private theorem d539_tl_ok : checkDesubChildren certSigmaS10Tbl h538_st A0 0 T 6 d539_tl = true := rfl
private def d540 : DesubTree := (DL 6)
private theorem d540_ok : checkDesubTree certSigmaS10Tbl h538_st (A0.setS 0 5) d540 = true := rfl
private def d539_l5 : List DesubTree := d540 :: d539_tl
private theorem d539_l5_ok : checkDesubChildren certSigmaS10Tbl h538_st A0 0 T 5 d539_l5 = true := checkDesubChildren_cons_of d540_ok d539_tl_ok
private def d541 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d541_ok : checkDesubTree certSigmaS10Tbl h538_st (A0.setS 0 4) d541 = true := rfl
private def d539_l4 : List DesubTree := d541 :: d539_l5
private theorem d539_l4_ok : checkDesubChildren certSigmaS10Tbl h538_st A0 0 T 4 d539_l4 = true := checkDesubChildren_cons_of d541_ok d539_l5_ok
private def d542 : DesubTree := (DL 6)
private theorem d542_ok : checkDesubTree certSigmaS10Tbl h538_st (A0.setS 0 3) d542 = true := rfl
private def d539_l3 : List DesubTree := d542 :: d539_l4
private theorem d539_l3_ok : checkDesubChildren certSigmaS10Tbl h538_st A0 0 T 3 d539_l3 = true := checkDesubChildren_cons_of d542_ok d539_l4_ok
private def d543 : DesubTree := (DL 6)
private theorem d543_ok : checkDesubTree certSigmaS10Tbl h538_st (A0.setS 0 2) d543 = true := rfl
private def d539_l2 : List DesubTree := d543 :: d539_l3
private theorem d539_l2_ok : checkDesubChildren certSigmaS10Tbl h538_st A0 0 T 2 d539_l2 = true := checkDesubChildren_cons_of d543_ok d539_l3_ok
private def d544 : DesubTree := (DL 6)
private theorem d544_ok : checkDesubTree certSigmaS10Tbl h538_st (A0.setS 0 1) d544 = true := rfl
private def d539_l1 : List DesubTree := d544 :: d539_l2
private theorem d539_l1_ok : checkDesubChildren certSigmaS10Tbl h538_st A0 0 T 1 d539_l1 = true := checkDesubChildren_cons_of d544_ok d539_l2_ok
private def d545_tl : List DesubTree := [(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d545_tl_ok : checkDesubChildren certSigmaS10Tbl h538_st (A0.setS 0 0) 1 F 4 d545_tl = true := rfl
private def d546 : DesubTree := (DG 0 1)
private theorem d546_ok : checkDesubTree certSigmaS10Tbl h538_st ((A0.setS 0 0).setP 1 3) d546 = true := rfl
private def d545_l3 : List DesubTree := d546 :: d545_tl
private theorem d545_l3_ok : checkDesubChildren certSigmaS10Tbl h538_st (A0.setS 0 0) 1 F 3 d545_l3 = true := checkDesubChildren_cons_of d546_ok d545_tl_ok
private def d547 : DesubTree := (DG 0 1)
private theorem d547_ok : checkDesubTree certSigmaS10Tbl h538_st ((A0.setS 0 0).setP 1 2) d547 = true := rfl
private def d545_l2 : List DesubTree := d547 :: d545_l3
private theorem d545_l2_ok : checkDesubChildren certSigmaS10Tbl h538_st (A0.setS 0 0) 1 F 2 d545_l2 = true := checkDesubChildren_cons_of d547_ok d545_l3_ok
private def d548 : DesubTree := (DG 0 1)
private theorem d548_ok : checkDesubTree certSigmaS10Tbl h538_st ((A0.setS 0 0).setP 1 1) d548 = true := rfl
private def d545_l1 : List DesubTree := d548 :: d545_l2
private theorem d545_l1_ok : checkDesubChildren certSigmaS10Tbl h538_st (A0.setS 0 0) 1 F 1 d545_l1 = true := checkDesubChildren_cons_of d548_ok d545_l2_ok
private def d549 : DesubTree := (DG 0 1)
private theorem d549_ok : checkDesubTree certSigmaS10Tbl h538_st ((A0.setS 0 0).setP 1 0) d549 = true := rfl
private def d545_l0 : List DesubTree := d549 :: d545_l1
private theorem d545_l0_ok : checkDesubChildren certSigmaS10Tbl h538_st (A0.setS 0 0) 1 F 0 d545_l0 = true := checkDesubChildren_cons_of d549_ok d545_l1_ok
private def d545 : DesubTree := BP 1 d545_l0
private theorem d545_ok : checkDesubTree certSigmaS10Tbl h538_st (A0.setS 0 0) d545 = true := checkDesubTree_branchP_of rfl d545_l0_ok
private def d539_l0 : List DesubTree := d545 :: d539_l1
private theorem d539_l0_ok : checkDesubChildren certSigmaS10Tbl h538_st A0 0 T 0 d539_l0 = true := checkDesubChildren_cons_of d545_ok d539_l1_ok
private def d539 : DesubTree := BS 0 d539_l0
private theorem d539_ok : checkDesubTree certSigmaS10Tbl h538_st A0 d539 = true := checkDesubTree_branchS_of rfl d539_l0_ok
private def h538 : HereWit := HD d539
private theorem h538_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F] h538 = true := checkHereWit_deadDesub_of (st' := h538_st) rfl d539_ok
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,F] t550 = true := rfl
private def h552_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T,T] [T,F,F,T,T]),(SF [3] [] [F,F,T,T] [T,F,F,T,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T,T]] [] [T])] 3)
private def d553_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d553_tl_ok : checkDesubChildren certSigmaS10Tbl h552_st A0 0 T 2 d553_tl = true := rfl
private def d554 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d554_ok : checkDesubTree certSigmaS10Tbl h552_st (A0.setS 0 1) d554 = true := rfl
private def d553_l1 : List DesubTree := d554 :: d553_tl
private theorem d553_l1_ok : checkDesubChildren certSigmaS10Tbl h552_st A0 0 T 1 d553_l1 = true := checkDesubChildren_cons_of d554_ok d553_tl_ok
private def d555 : DesubTree := (DL 6)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl h552_st (A0.setS 0 0) d555 = true := rfl
private def d553_l0 : List DesubTree := d555 :: d553_l1
private theorem d553_l0_ok : checkDesubChildren certSigmaS10Tbl h552_st A0 0 T 0 d553_l0 = true := checkDesubChildren_cons_of d555_ok d553_l1_ok
private def d553 : DesubTree := BS 0 d553_l0
private theorem d553_ok : checkDesubTree certSigmaS10Tbl h552_st A0 d553 = true := checkDesubTree_branchS_of rfl d553_l0_ok
private def h552 : HereWit := HD d553
private theorem h552_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T] h552 = true := checkHereWit_deadDesub_of (st' := h552_st) rfl d553_ok
private def h557_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [3] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T,F,T]] [] [T])] 3)
private def d558_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d558_tl_ok : checkDesubChildren certSigmaS10Tbl h557_st A0 0 T 6 d558_tl = true := rfl
private def d559 : DesubTree := (DL 6)
private theorem d559_ok : checkDesubTree certSigmaS10Tbl h557_st (A0.setS 0 5) d559 = true := rfl
private def d558_l5 : List DesubTree := d559 :: d558_tl
private theorem d558_l5_ok : checkDesubChildren certSigmaS10Tbl h557_st A0 0 T 5 d558_l5 = true := checkDesubChildren_cons_of d559_ok d558_tl_ok
private def d560 : DesubTree := (DL 6)
private theorem d560_ok : checkDesubTree certSigmaS10Tbl h557_st (A0.setS 0 4) d560 = true := rfl
private def d558_l4 : List DesubTree := d560 :: d558_l5
private theorem d558_l4_ok : checkDesubChildren certSigmaS10Tbl h557_st A0 0 T 4 d558_l4 = true := checkDesubChildren_cons_of d560_ok d558_l5_ok
private def d561 : DesubTree := (DL 6)
private theorem d561_ok : checkDesubTree certSigmaS10Tbl h557_st (A0.setS 0 3) d561 = true := rfl
private def d558_l3 : List DesubTree := d561 :: d558_l4
private theorem d558_l3_ok : checkDesubChildren certSigmaS10Tbl h557_st A0 0 T 3 d558_l3 = true := checkDesubChildren_cons_of d561_ok d558_l4_ok
private def d562 : DesubTree := (DL 6)
private theorem d562_ok : checkDesubTree certSigmaS10Tbl h557_st (A0.setS 0 2) d562 = true := rfl
private def d558_l2 : List DesubTree := d562 :: d558_l3
private theorem d558_l2_ok : checkDesubChildren certSigmaS10Tbl h557_st A0 0 T 2 d558_l2 = true := checkDesubChildren_cons_of d562_ok d558_l3_ok
private def d563 : DesubTree := (DL 6)
private theorem d563_ok : checkDesubTree certSigmaS10Tbl h557_st (A0.setS 0 1) d563 = true := rfl
private def d558_l1 : List DesubTree := d563 :: d558_l2
private theorem d558_l1_ok : checkDesubChildren certSigmaS10Tbl h557_st A0 0 T 1 d558_l1 = true := checkDesubChildren_cons_of d563_ok d558_l2_ok
private def d564 : DesubTree := (DL 6)
private theorem d564_ok : checkDesubTree certSigmaS10Tbl h557_st (A0.setS 0 0) d564 = true := rfl
private def d558_l0 : List DesubTree := d564 :: d558_l1
private theorem d558_l0_ok : checkDesubChildren certSigmaS10Tbl h557_st A0 0 T 0 d558_l0 = true := checkDesubChildren_cons_of d564_ok d558_l1_ok
private def d558 : DesubTree := BS 0 d558_l0
private theorem d558_ok : checkDesubTree certSigmaS10Tbl h557_st A0 d558 = true := checkDesubTree_branchS_of rfl d558_l0_ok
private def h557 : HereWit := HD d558
private theorem h557_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F] h557 = true := checkHereWit_deadDesub_of (st' := h557_st) rfl d558_ok
private def h566_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [3] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T,F,F,T]] [] [T])] 3)
private def d567_tl : List DesubTree := [(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 F 4 d567_tl = true := rfl
private def d568 : DesubTree := (BS 1 [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d568_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setP 0 3) d568 = true := rfl
private def d567_l3 : List DesubTree := d568 :: d567_tl
private theorem d567_l3_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 F 3 d567_l3 = true := checkDesubChildren_cons_of d568_ok d567_tl_ok
private def d569 : DesubTree := (DR 6)
private theorem d569_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setP 0 2) d569 = true := rfl
private def d567_l2 : List DesubTree := d569 :: d567_l3
private theorem d567_l2_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 F 2 d567_l2 = true := checkDesubChildren_cons_of d569_ok d567_l3_ok
private def d570 : DesubTree := (DR 0)
private theorem d570_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setP 0 1) d570 = true := rfl
private def d567_l1 : List DesubTree := d570 :: d567_l2
private theorem d567_l1_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 F 1 d567_l1 = true := checkDesubChildren_cons_of d570_ok d567_l2_ok
private def d571 : DesubTree := (DR 0)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setP 0 0) d571 = true := rfl
private def d567_l0 : List DesubTree := d571 :: d567_l1
private theorem d567_l0_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 F 0 d567_l0 = true := checkDesubChildren_cons_of d571_ok d567_l1_ok
private def d567 : DesubTree := BP 0 d567_l0
private theorem d567_ok : checkDesubTree certSigmaS10Tbl h566_st A0 d567 = true := checkDesubTree_branchP_of rfl d567_l0_ok
private def h566 : HereWit := HD d567
private theorem h566_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F] h566 = true := checkHereWit_deadDesub_of (st' := h566_st) rfl d567_ok
private def t572 : ShortTree := PF
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,F] t572 = true := rfl
private def h574 : HereWit := (HS (SW 2769 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h574_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T] h574 = true := rfl
private def h576 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T,F] h576 = true := rfl
private def t577 : ShortTree := PF
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F,F] t577 = true := rfl
private def h579_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [3] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d580_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d580_tl_ok : checkDesubChildren certSigmaS10Tbl h579_st A0 0 T 1 d580_tl = true := rfl
private def d581_tl : List DesubTree := [(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d581_tl_ok : checkDesubChildren certSigmaS10Tbl h579_st (A0.setS 0 0) 1 F 4 d581_tl = true := rfl
private def d582 : DesubTree := (DG 0 1)
private theorem d582_ok : checkDesubTree certSigmaS10Tbl h579_st ((A0.setS 0 0).setP 1 3) d582 = true := rfl
private def d581_l3 : List DesubTree := d582 :: d581_tl
private theorem d581_l3_ok : checkDesubChildren certSigmaS10Tbl h579_st (A0.setS 0 0) 1 F 3 d581_l3 = true := checkDesubChildren_cons_of d582_ok d581_tl_ok
private def d583 : DesubTree := (DG 0 1)
private theorem d583_ok : checkDesubTree certSigmaS10Tbl h579_st ((A0.setS 0 0).setP 1 2) d583 = true := rfl
private def d581_l2 : List DesubTree := d583 :: d581_l3
private theorem d581_l2_ok : checkDesubChildren certSigmaS10Tbl h579_st (A0.setS 0 0) 1 F 2 d581_l2 = true := checkDesubChildren_cons_of d583_ok d581_l3_ok
private def d584 : DesubTree := (DG 0 1)
private theorem d584_ok : checkDesubTree certSigmaS10Tbl h579_st ((A0.setS 0 0).setP 1 1) d584 = true := rfl
private def d581_l1 : List DesubTree := d584 :: d581_l2
private theorem d581_l1_ok : checkDesubChildren certSigmaS10Tbl h579_st (A0.setS 0 0) 1 F 1 d581_l1 = true := checkDesubChildren_cons_of d584_ok d581_l2_ok
private def d585 : DesubTree := (DG 0 1)
private theorem d585_ok : checkDesubTree certSigmaS10Tbl h579_st ((A0.setS 0 0).setP 1 0) d585 = true := rfl
private def d581_l0 : List DesubTree := d585 :: d581_l1
private theorem d581_l0_ok : checkDesubChildren certSigmaS10Tbl h579_st (A0.setS 0 0) 1 F 0 d581_l0 = true := checkDesubChildren_cons_of d585_ok d581_l1_ok
private def d581 : DesubTree := BP 1 d581_l0
private theorem d581_ok : checkDesubTree certSigmaS10Tbl h579_st (A0.setS 0 0) d581 = true := checkDesubTree_branchP_of rfl d581_l0_ok
private def d580_l0 : List DesubTree := d581 :: d580_tl
private theorem d580_l0_ok : checkDesubChildren certSigmaS10Tbl h579_st A0 0 T 0 d580_l0 = true := checkDesubChildren_cons_of d581_ok d580_tl_ok
private def d580 : DesubTree := BS 0 d580_l0
private theorem d580_ok : checkDesubTree certSigmaS10Tbl h579_st A0 d580 = true := checkDesubTree_branchS_of rfl d580_l0_ok
private def h579 : HereWit := HD d580
private theorem h579_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T,F,T] h579 = true := checkHereWit_deadDesub_of (st' := h579_st) rfl d580_ok
private def t586 : ShortTree := PF
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F,T,F] t586 = true := rfl
private def h588 : HereWit := (DF 1)
private theorem h588_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T,F,T,T] h588 = true := rfl
private def h590 : HereWit := (DF 1)
private theorem h590_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T,F,T,T,F] h590 = true := rfl
private def h592_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [3] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d593_tl : List DesubTree := [(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d593_tl_ok : checkDesubChildren certSigmaS10Tbl h592_st A0 0 F 4 d593_tl = true := rfl
private def d594 : DesubTree := (BS 1 [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d594_ok : checkDesubTree certSigmaS10Tbl h592_st (A0.setP 0 3) d594 = true := rfl
private def d593_l3 : List DesubTree := d594 :: d593_tl
private theorem d593_l3_ok : checkDesubChildren certSigmaS10Tbl h592_st A0 0 F 3 d593_l3 = true := checkDesubChildren_cons_of d594_ok d593_tl_ok
private def d595 : DesubTree := (DR 6)
private theorem d595_ok : checkDesubTree certSigmaS10Tbl h592_st (A0.setP 0 2) d595 = true := rfl
private def d593_l2 : List DesubTree := d595 :: d593_l3
private theorem d593_l2_ok : checkDesubChildren certSigmaS10Tbl h592_st A0 0 F 2 d593_l2 = true := checkDesubChildren_cons_of d595_ok d593_l3_ok
private def d596 : DesubTree := (DR 0)
private theorem d596_ok : checkDesubTree certSigmaS10Tbl h592_st (A0.setP 0 1) d596 = true := rfl
private def d593_l1 : List DesubTree := d596 :: d593_l2
private theorem d593_l1_ok : checkDesubChildren certSigmaS10Tbl h592_st A0 0 F 1 d593_l1 = true := checkDesubChildren_cons_of d596_ok d593_l2_ok
private def d597 : DesubTree := (DR 0)
private theorem d597_ok : checkDesubTree certSigmaS10Tbl h592_st (A0.setP 0 0) d597 = true := rfl
private def d593_l0 : List DesubTree := d597 :: d593_l1
private theorem d593_l0_ok : checkDesubChildren certSigmaS10Tbl h592_st A0 0 F 0 d593_l0 = true := checkDesubChildren_cons_of d597_ok d593_l1_ok
private def d593 : DesubTree := BP 0 d593_l0
private theorem d593_ok : checkDesubTree certSigmaS10Tbl h592_st A0 d593 = true := checkDesubTree_branchP_of rfl d593_l0_ok
private def h592 : HereWit := HD d593
private theorem h592_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T,F,T,T,F,F] h592 = true := checkHereWit_deadDesub_of (st' := h592_st) rfl d593_ok
private def t598 : ShortTree := PF
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F,T,T,F,F,F] t598 = true := rfl
private def t599 : ShortTree := (SL (HS (SW 2770 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F,T,T,F,F,T] t599 = true := rfl
private def t591 : ShortTree := SN (some h592) t598 t599
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F,T,T,F,F] t591 = true := checkShortTree_node_of h592_ok t598_ok t599_ok
private def t600 : ShortTree := PF
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F,T,T,F,T] t600 = true := rfl
private def t589 : ShortTree := SN (some h590) t591 t600
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F,T,T,F] t589 = true := checkShortTree_node_of h590_ok t591_ok t600_ok
private def t601 : ShortTree := PF
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F,T,T,T] t601 = true := rfl
private def t587 : ShortTree := SN (some h588) t589 t601
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F,T,T] t587 = true := checkShortTree_node_of h588_ok t589_ok t601_ok
private def t578 : ShortTree := SN (some h579) t586 t587
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F,T] t578 = true := checkShortTree_node_of h579_ok t586_ok t587_ok
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,F] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def h603 : HereWit := (DF 1)
private theorem h603_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T,T] h603 = true := rfl
private def h605 : HereWit := (DF 1)
private theorem h605_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T,T,F] h605 = true := rfl
private def h607_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [3] [] [F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d608_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d608_tl_ok : checkDesubChildren certSigmaS10Tbl h607_st A0 0 T 1 d608_tl = true := rfl
private def d609_tl : List DesubTree := [(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d609_tl_ok : checkDesubChildren certSigmaS10Tbl h607_st (A0.setS 0 0) 1 F 4 d609_tl = true := rfl
private def d610 : DesubTree := (DG 0 1)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl h607_st ((A0.setS 0 0).setP 1 3) d610 = true := rfl
private def d609_l3 : List DesubTree := d610 :: d609_tl
private theorem d609_l3_ok : checkDesubChildren certSigmaS10Tbl h607_st (A0.setS 0 0) 1 F 3 d609_l3 = true := checkDesubChildren_cons_of d610_ok d609_tl_ok
private def d611 : DesubTree := (DG 0 1)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl h607_st ((A0.setS 0 0).setP 1 2) d611 = true := rfl
private def d609_l2 : List DesubTree := d611 :: d609_l3
private theorem d609_l2_ok : checkDesubChildren certSigmaS10Tbl h607_st (A0.setS 0 0) 1 F 2 d609_l2 = true := checkDesubChildren_cons_of d611_ok d609_l3_ok
private def d612 : DesubTree := (DG 0 1)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl h607_st ((A0.setS 0 0).setP 1 1) d612 = true := rfl
private def d609_l1 : List DesubTree := d612 :: d609_l2
private theorem d609_l1_ok : checkDesubChildren certSigmaS10Tbl h607_st (A0.setS 0 0) 1 F 1 d609_l1 = true := checkDesubChildren_cons_of d612_ok d609_l2_ok
private def d613 : DesubTree := (DG 0 1)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl h607_st ((A0.setS 0 0).setP 1 0) d613 = true := rfl
private def d609_l0 : List DesubTree := d613 :: d609_l1
private theorem d609_l0_ok : checkDesubChildren certSigmaS10Tbl h607_st (A0.setS 0 0) 1 F 0 d609_l0 = true := checkDesubChildren_cons_of d613_ok d609_l1_ok
private def d609 : DesubTree := BP 1 d609_l0
private theorem d609_ok : checkDesubTree certSigmaS10Tbl h607_st (A0.setS 0 0) d609 = true := checkDesubTree_branchP_of rfl d609_l0_ok
private def d608_l0 : List DesubTree := d609 :: d608_tl
private theorem d608_l0_ok : checkDesubChildren certSigmaS10Tbl h607_st A0 0 T 0 d608_l0 = true := checkDesubChildren_cons_of d609_ok d608_tl_ok
private def d608 : DesubTree := BS 0 d608_l0
private theorem d608_ok : checkDesubTree certSigmaS10Tbl h607_st A0 d608 = true := checkDesubTree_branchS_of rfl d608_l0_ok
private def h607 : HereWit := HD d608
private theorem h607_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T,T,F,F] h607 = true := checkHereWit_deadDesub_of (st' := h607_st) rfl d608_ok
private def t614 : ShortTree := PF
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T,F,F,F] t614 = true := rfl
private def h616 : HereWit := (DF 1)
private theorem h616_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T,T,F,F,T] h616 = true := rfl
private def h618 : HereWit := (DF 1)
private theorem h618_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,F,T,T,F,F,T,F] h618 = true := rfl
private def t619 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T,F,F,T,F,F] t619 = true := rfl
private def t620 : ShortTree := PF
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T,F,F,T,F,T] t620 = true := rfl
private def t617 : ShortTree := SN (some h618) t619 t620
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T,F,F,T,F] t617 = true := checkShortTree_node_of h618_ok t619_ok t620_ok
private def t621 : ShortTree := PF
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T,F,F,T,T] t621 = true := rfl
private def t615 : ShortTree := SN (some h616) t617 t621
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T,F,F,T] t615 = true := checkShortTree_node_of h616_ok t617_ok t621_ok
private def t606 : ShortTree := SN (some h607) t614 t615
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T,F,F] t606 = true := checkShortTree_node_of h607_ok t614_ok t615_ok
private def t622 : ShortTree := PF
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T,F,T] t622 = true := rfl
private def t604 : ShortTree := SN (some h605) t606 t622
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T,F] t604 = true := checkShortTree_node_of h605_ok t606_ok t622_ok
private def t623 : ShortTree := PF
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T,T] t623 = true := rfl
private def t602 : ShortTree := SN (some h603) t604 t623
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T,T] t602 = true := checkShortTree_node_of h603_ok t604_ok t623_ok
private def t573 : ShortTree := SN (some h574) t575 t602
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F,T] t573 = true := checkShortTree_node_of h574_ok t575_ok t602_ok
private def t565 : ShortTree := SN (some h566) t572 t573
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,F] t565 = true := checkShortTree_node_of h566_ok t572_ok t573_ok
private def h625 : HereWit := (HS (SW 2771 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h625_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,T] h625 = true := rfl
private def t626 : ShortTree := PF
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,F] t626 = true := rfl
private def h628 : HereWit := (DF 1)
private theorem h628_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,T,T] h628 = true := rfl
private def h630 : HereWit := (DF 1)
private theorem h630_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,T,T,F] h630 = true := rfl
private def h632_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [3] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d633_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6)]
private theorem d633_tl_ok : checkDesubChildren certSigmaS10Tbl h632_st A0 0 T 6 d633_tl = true := rfl
private def d634 : DesubTree := (DL 6)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl h632_st (A0.setS 0 5) d634 = true := rfl
private def d633_l5 : List DesubTree := d634 :: d633_tl
private theorem d633_l5_ok : checkDesubChildren certSigmaS10Tbl h632_st A0 0 T 5 d633_l5 = true := checkDesubChildren_cons_of d634_ok d633_tl_ok
private def d635 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d635_ok : checkDesubTree certSigmaS10Tbl h632_st (A0.setS 0 4) d635 = true := rfl
private def d633_l4 : List DesubTree := d635 :: d633_l5
private theorem d633_l4_ok : checkDesubChildren certSigmaS10Tbl h632_st A0 0 T 4 d633_l4 = true := checkDesubChildren_cons_of d635_ok d633_l5_ok
private def d636 : DesubTree := (DL 6)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl h632_st (A0.setS 0 3) d636 = true := rfl
private def d633_l3 : List DesubTree := d636 :: d633_l4
private theorem d633_l3_ok : checkDesubChildren certSigmaS10Tbl h632_st A0 0 T 3 d633_l3 = true := checkDesubChildren_cons_of d636_ok d633_l4_ok
private def d637 : DesubTree := (DL 6)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl h632_st (A0.setS 0 2) d637 = true := rfl
private def d633_l2 : List DesubTree := d637 :: d633_l3
private theorem d633_l2_ok : checkDesubChildren certSigmaS10Tbl h632_st A0 0 T 2 d633_l2 = true := checkDesubChildren_cons_of d637_ok d633_l3_ok
private def d638 : DesubTree := (DL 6)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl h632_st (A0.setS 0 1) d638 = true := rfl
private def d633_l1 : List DesubTree := d638 :: d633_l2
private theorem d633_l1_ok : checkDesubChildren certSigmaS10Tbl h632_st A0 0 T 1 d633_l1 = true := checkDesubChildren_cons_of d638_ok d633_l2_ok
private def d639 : DesubTree := (DL 6)
private theorem d639_ok : checkDesubTree certSigmaS10Tbl h632_st (A0.setS 0 0) d639 = true := rfl
private def d633_l0 : List DesubTree := d639 :: d633_l1
private theorem d633_l0_ok : checkDesubChildren certSigmaS10Tbl h632_st A0 0 T 0 d633_l0 = true := checkDesubChildren_cons_of d639_ok d633_l1_ok
private def d633 : DesubTree := BS 0 d633_l0
private theorem d633_ok : checkDesubTree certSigmaS10Tbl h632_st A0 d633 = true := checkDesubTree_branchS_of rfl d633_l0_ok
private def h632 : HereWit := HD d633
private theorem h632_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,T,T,F,F] h632 = true := checkHereWit_deadDesub_of (st' := h632_st) rfl d633_ok
private def t640 : ShortTree := PF
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T,F,F,F] t640 = true := rfl
private def h642_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [3] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 3)
private def d643_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d643_tl_ok : checkDesubChildren certSigmaS10Tbl h642_st A0 0 T 2 d643_tl = true := rfl
private def d644 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d644_ok : checkDesubTree certSigmaS10Tbl h642_st (A0.setS 0 1) d644 = true := rfl
private def d643_l1 : List DesubTree := d644 :: d643_tl
private theorem d643_l1_ok : checkDesubChildren certSigmaS10Tbl h642_st A0 0 T 1 d643_l1 = true := checkDesubChildren_cons_of d644_ok d643_tl_ok
private def d645 : DesubTree := (DL 6)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl h642_st (A0.setS 0 0) d645 = true := rfl
private def d643_l0 : List DesubTree := d645 :: d643_l1
private theorem d643_l0_ok : checkDesubChildren certSigmaS10Tbl h642_st A0 0 T 0 d643_l0 = true := checkDesubChildren_cons_of d645_ok d643_l1_ok
private def d643 : DesubTree := BS 0 d643_l0
private theorem d643_ok : checkDesubTree certSigmaS10Tbl h642_st A0 d643 = true := checkDesubTree_branchS_of rfl d643_l0_ok
private def h642 : HereWit := HD d643
private theorem h642_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,T,T,F,F,T] h642 = true := checkHereWit_deadDesub_of (st' := h642_st) rfl d643_ok
private def h647 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h647_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,F,T,T,F,F,T,F] h647 = true := rfl
private def t648 : ShortTree := PF
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T,F,F,T,F,F] t648 = true := rfl
private def t649 : ShortTree := (SN (some (HS (SW 2772 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SL (DF 1)))
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T,F,F,T,F,T] t649 = true := rfl
private def t646 : ShortTree := SN (some h647) t648 t649
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T,F,F,T,F] t646 = true := checkShortTree_node_of h647_ok t648_ok t649_ok
private def t650 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 2773 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF) PF)
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T,F,F,T,T] t650 = true := rfl
private def t641 : ShortTree := SN (some h642) t646 t650
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T,F,F,T] t641 = true := checkShortTree_node_of h642_ok t646_ok t650_ok
private def t631 : ShortTree := SN (some h632) t640 t641
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T,F,F] t631 = true := checkShortTree_node_of h632_ok t640_ok t641_ok
private def t651 : ShortTree := PF
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T,F,T] t651 = true := rfl
private def t629 : ShortTree := SN (some h630) t631 t651
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T,F] t629 = true := checkShortTree_node_of h630_ok t631_ok t651_ok
private def t652 : ShortTree := PF
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T,T] t652 = true := rfl
private def t627 : ShortTree := SN (some h628) t629 t652
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T,T] t627 = true := checkShortTree_node_of h628_ok t629_ok t652_ok
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F,T] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def t556 : ShortTree := SN (some h557) t565 t624
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,F] t556 = true := checkShortTree_node_of h557_ok t565_ok t624_ok
private def h654 : HereWit := (DF 1)
private theorem h654_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,T] h654 = true := rfl
private def h656 : HereWit := (DF 1)
private theorem h656_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,T,F] h656 = true := rfl
private def h658 : HereWit := (HS (SW 2774 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h658_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,T,F,F] h658 = true := rfl
private def t659 : ShortTree := PF
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,F] t659 = true := rfl
private def h661 : HereWit := (DF 1)
private theorem h661_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,T,F,F,T] h661 = true := rfl
private def h663 : HereWit := (DF 1)
private theorem h663_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,T,F,F,T,F] h663 = true := rfl
private def h665_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [3] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d666_tl : List DesubTree := [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6)]
private theorem d666_tl_ok : checkDesubChildren certSigmaS10Tbl h665_st A0 0 T 5 d666_tl = true := rfl
private def d667 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d667_ok : checkDesubTree certSigmaS10Tbl h665_st (A0.setS 0 4) d667 = true := rfl
private def d666_l4 : List DesubTree := d667 :: d666_tl
private theorem d666_l4_ok : checkDesubChildren certSigmaS10Tbl h665_st A0 0 T 4 d666_l4 = true := checkDesubChildren_cons_of d667_ok d666_tl_ok
private def d668 : DesubTree := (DL 6)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl h665_st (A0.setS 0 3) d668 = true := rfl
private def d666_l3 : List DesubTree := d668 :: d666_l4
private theorem d666_l3_ok : checkDesubChildren certSigmaS10Tbl h665_st A0 0 T 3 d666_l3 = true := checkDesubChildren_cons_of d668_ok d666_l4_ok
private def d669 : DesubTree := (DL 6)
private theorem d669_ok : checkDesubTree certSigmaS10Tbl h665_st (A0.setS 0 2) d669 = true := rfl
private def d666_l2 : List DesubTree := d669 :: d666_l3
private theorem d666_l2_ok : checkDesubChildren certSigmaS10Tbl h665_st A0 0 T 2 d666_l2 = true := checkDesubChildren_cons_of d669_ok d666_l3_ok
private def d670 : DesubTree := (DL 6)
private theorem d670_ok : checkDesubTree certSigmaS10Tbl h665_st (A0.setS 0 1) d670 = true := rfl
private def d666_l1 : List DesubTree := d670 :: d666_l2
private theorem d666_l1_ok : checkDesubChildren certSigmaS10Tbl h665_st A0 0 T 1 d666_l1 = true := checkDesubChildren_cons_of d670_ok d666_l2_ok
private def d671 : DesubTree := (DL 6)
private theorem d671_ok : checkDesubTree certSigmaS10Tbl h665_st (A0.setS 0 0) d671 = true := rfl
private def d666_l0 : List DesubTree := d671 :: d666_l1
private theorem d666_l0_ok : checkDesubChildren certSigmaS10Tbl h665_st A0 0 T 0 d666_l0 = true := checkDesubChildren_cons_of d671_ok d666_l1_ok
private def d666 : DesubTree := BS 0 d666_l0
private theorem d666_ok : checkDesubTree certSigmaS10Tbl h665_st A0 d666 = true := checkDesubTree_branchS_of rfl d666_l0_ok
private def h665 : HereWit := HD d666
private theorem h665_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,T,F,F,T,F,F] h665 = true := checkHereWit_deadDesub_of (st' := h665_st) rfl d666_ok
private def t672 : ShortTree := PF
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T,F,F,F] t672 = true := rfl
private def h674 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h674_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,T,F,F,T,F,F,T] h674 = true := rfl
private def h676_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [3] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d677_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d677_tl_ok : checkDesubChildren certSigmaS10Tbl h676_st A0 0 T 6 d677_tl = true := rfl
private def d678 : DesubTree := (DL 6)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl h676_st (A0.setS 0 5) d678 = true := rfl
private def d677_l5 : List DesubTree := d678 :: d677_tl
private theorem d677_l5_ok : checkDesubChildren certSigmaS10Tbl h676_st A0 0 T 5 d677_l5 = true := checkDesubChildren_cons_of d678_ok d677_tl_ok
private def d679 : DesubTree := (DL 6)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl h676_st (A0.setS 0 4) d679 = true := rfl
private def d677_l4 : List DesubTree := d679 :: d677_l5
private theorem d677_l4_ok : checkDesubChildren certSigmaS10Tbl h676_st A0 0 T 4 d677_l4 = true := checkDesubChildren_cons_of d679_ok d677_l5_ok
private def d680 : DesubTree := (DL 6)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl h676_st (A0.setS 0 3) d680 = true := rfl
private def d677_l3 : List DesubTree := d680 :: d677_l4
private theorem d677_l3_ok : checkDesubChildren certSigmaS10Tbl h676_st A0 0 T 3 d677_l3 = true := checkDesubChildren_cons_of d680_ok d677_l4_ok
private def d681 : DesubTree := (DL 6)
private theorem d681_ok : checkDesubTree certSigmaS10Tbl h676_st (A0.setS 0 2) d681 = true := rfl
private def d677_l2 : List DesubTree := d681 :: d677_l3
private theorem d677_l2_ok : checkDesubChildren certSigmaS10Tbl h676_st A0 0 T 2 d677_l2 = true := checkDesubChildren_cons_of d681_ok d677_l3_ok
private def d682 : DesubTree := (DL 6)
private theorem d682_ok : checkDesubTree certSigmaS10Tbl h676_st (A0.setS 0 1) d682 = true := rfl
private def d677_l1 : List DesubTree := d682 :: d677_l2
private theorem d677_l1_ok : checkDesubChildren certSigmaS10Tbl h676_st A0 0 T 1 d677_l1 = true := checkDesubChildren_cons_of d682_ok d677_l2_ok
private def d683 : DesubTree := (DL 6)
private theorem d683_ok : checkDesubTree certSigmaS10Tbl h676_st (A0.setS 0 0) d683 = true := rfl
private def d677_l0 : List DesubTree := d683 :: d677_l1
private theorem d677_l0_ok : checkDesubChildren certSigmaS10Tbl h676_st A0 0 T 0 d677_l0 = true := checkDesubChildren_cons_of d683_ok d677_l1_ok
private def d677 : DesubTree := BS 0 d677_l0
private theorem d677_ok : checkDesubTree certSigmaS10Tbl h676_st A0 d677 = true := checkDesubTree_branchS_of rfl d677_l0_ok
private def h676 : HereWit := HD d677
private theorem h676_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,F,T,T,F,F,T,F,F,T,F] h676 = true := checkHereWit_deadDesub_of (st' := h676_st) rfl d677_ok
private def t684 : ShortTree := PF
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T,F,F,T,F,F] t684 = true := rfl
private def t685 : ShortTree := (SL (HS (SW 2775 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T,F,F,T,F,T] t685 = true := rfl
private def t675 : ShortTree := SN (some h676) t684 t685
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T,F,F,T,F] t675 = true := checkShortTree_node_of h676_ok t684_ok t685_ok
private def t686 : ShortTree := (SN (some (DF 1)) (SL (DF 1)) PF)
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T,F,F,T,T] t686 = true := rfl
private def t673 : ShortTree := SN (some h674) t675 t686
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T,F,F,T] t673 = true := checkShortTree_node_of h674_ok t675_ok t686_ok
private def t664 : ShortTree := SN (some h665) t672 t673
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T,F,F] t664 = true := checkShortTree_node_of h665_ok t672_ok t673_ok
private def t687 : ShortTree := PF
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T,F,T] t687 = true := rfl
private def t662 : ShortTree := SN (some h663) t664 t687
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T,F] t662 = true := checkShortTree_node_of h663_ok t664_ok t687_ok
private def t688 : ShortTree := PF
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T,T] t688 = true := rfl
private def t660 : ShortTree := SN (some h661) t662 t688
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F,T] t660 = true := checkShortTree_node_of h661_ok t662_ok t688_ok
private def t657 : ShortTree := SN (some h658) t659 t660
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,F] t657 = true := checkShortTree_node_of h658_ok t659_ok t660_ok
private def t689 : ShortTree := PF
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F,T] t689 = true := rfl
private def t655 : ShortTree := SN (some h656) t657 t689
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,F] t655 = true := checkShortTree_node_of h656_ok t657_ok t689_ok
private def t690 : ShortTree := PF
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T,T] t690 = true := rfl
private def t653 : ShortTree := SN (some h654) t655 t690
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T,T] t653 = true := checkShortTree_node_of h654_ok t655_ok t690_ok
private def t551 : ShortTree := SN (some h552) t556 t653
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F,T] t551 = true := checkShortTree_node_of h552_ok t556_ok t653_ok
private def t537 : ShortTree := SN (some h538) t550 t551
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,F] t537 = true := checkShortTree_node_of h538_ok t550_ok t551_ok
private def h692_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,T,T] [T,F,T,T]),(SF [3] [] [F,T,T] [T,F,T,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,T,T]] [] [T])] 3)
private def d693_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d693_tl_ok : checkDesubChildren certSigmaS10Tbl h692_st A0 0 F 3 d693_tl = true := rfl
private def d694_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d694_tl_ok : checkDesubChildren certSigmaS10Tbl h692_st (A0.setP 0 2) 1 T 5 d694_tl = true := rfl
private def d695 : DesubTree := (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d695_ok : checkDesubTree certSigmaS10Tbl h692_st ((A0.setP 0 2).setS 1 4) d695 = true := rfl
private def d694_l4 : List DesubTree := d695 :: d694_tl
private theorem d694_l4_ok : checkDesubChildren certSigmaS10Tbl h692_st (A0.setP 0 2) 1 T 4 d694_l4 = true := checkDesubChildren_cons_of d695_ok d694_tl_ok
private def d696 : DesubTree := (DG 0 0)
private theorem d696_ok : checkDesubTree certSigmaS10Tbl h692_st ((A0.setP 0 2).setS 1 3) d696 = true := rfl
private def d694_l3 : List DesubTree := d696 :: d694_l4
private theorem d694_l3_ok : checkDesubChildren certSigmaS10Tbl h692_st (A0.setP 0 2) 1 T 3 d694_l3 = true := checkDesubChildren_cons_of d696_ok d694_l4_ok
private def d697 : DesubTree := (DG 0 0)
private theorem d697_ok : checkDesubTree certSigmaS10Tbl h692_st ((A0.setP 0 2).setS 1 2) d697 = true := rfl
private def d694_l2 : List DesubTree := d697 :: d694_l3
private theorem d694_l2_ok : checkDesubChildren certSigmaS10Tbl h692_st (A0.setP 0 2) 1 T 2 d694_l2 = true := checkDesubChildren_cons_of d697_ok d694_l3_ok
private def d698 : DesubTree := (DG 0 0)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl h692_st ((A0.setP 0 2).setS 1 1) d698 = true := rfl
private def d694_l1 : List DesubTree := d698 :: d694_l2
private theorem d694_l1_ok : checkDesubChildren certSigmaS10Tbl h692_st (A0.setP 0 2) 1 T 1 d694_l1 = true := checkDesubChildren_cons_of d698_ok d694_l2_ok
private def d699 : DesubTree := (DG 0 0)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl h692_st ((A0.setP 0 2).setS 1 0) d699 = true := rfl
private def d694_l0 : List DesubTree := d699 :: d694_l1
private theorem d694_l0_ok : checkDesubChildren certSigmaS10Tbl h692_st (A0.setP 0 2) 1 T 0 d694_l0 = true := checkDesubChildren_cons_of d699_ok d694_l1_ok
private def d694 : DesubTree := BS 1 d694_l0
private theorem d694_ok : checkDesubTree certSigmaS10Tbl h692_st (A0.setP 0 2) d694 = true := checkDesubTree_branchS_of rfl d694_l0_ok
private def d693_l2 : List DesubTree := d694 :: d693_tl
private theorem d693_l2_ok : checkDesubChildren certSigmaS10Tbl h692_st A0 0 F 2 d693_l2 = true := checkDesubChildren_cons_of d694_ok d693_tl_ok
private def d700 : DesubTree := (DR 0)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl h692_st (A0.setP 0 1) d700 = true := rfl
private def d693_l1 : List DesubTree := d700 :: d693_l2
private theorem d693_l1_ok : checkDesubChildren certSigmaS10Tbl h692_st A0 0 F 1 d693_l1 = true := checkDesubChildren_cons_of d700_ok d693_l2_ok
private def d701 : DesubTree := (DR 0)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl h692_st (A0.setP 0 0) d701 = true := rfl
private def d693_l0 : List DesubTree := d701 :: d693_l1
private theorem d693_l0_ok : checkDesubChildren certSigmaS10Tbl h692_st A0 0 F 0 d693_l0 = true := checkDesubChildren_cons_of d701_ok d693_l1_ok
private def d693 : DesubTree := BP 0 d693_l0
private theorem d693_ok : checkDesubTree certSigmaS10Tbl h692_st A0 d693 = true := checkDesubTree_branchP_of rfl d693_l0_ok
private def h692 : HereWit := HD d693
private theorem h692_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T] h692 = true := checkHereWit_deadDesub_of (st' := h692_st) rfl d693_ok
private def t702 : ShortTree := (PL 1 1)
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,F] t702 = true := rfl
private def h704 : HereWit := (DF 1)
private theorem h704_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T] h704 = true := rfl
private def h706 : HereWit := (DF 1)
private theorem h706_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F] h706 = true := rfl
private def h708 : HereWit := (HS (SW 2776 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h708_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F,F] h708 = true := rfl
private def t709 : ShortTree := PF
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,F] t709 = true := rfl
private def h711 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h711_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F,F,T] h711 = true := rfl
private def h713 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h713_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F,F,T,F] h713 = true := rfl
private def t714 : ShortTree := (PL 1 1)
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F,F] t714 = true := rfl
private def h716_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [3] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,T,T,F,F,T,F,T,T]] [] [T])] 3)
private def d717_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d717_tl_ok : checkDesubChildren certSigmaS10Tbl h716_st A0 0 T 1 d717_tl = true := rfl
private def d718_tl : List DesubTree := [(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d718_tl_ok : checkDesubChildren certSigmaS10Tbl h716_st (A0.setS 0 0) 1 F 4 d718_tl = true := rfl
private def d719 : DesubTree := (DG 0 1)
private theorem d719_ok : checkDesubTree certSigmaS10Tbl h716_st ((A0.setS 0 0).setP 1 3) d719 = true := rfl
private def d718_l3 : List DesubTree := d719 :: d718_tl
private theorem d718_l3_ok : checkDesubChildren certSigmaS10Tbl h716_st (A0.setS 0 0) 1 F 3 d718_l3 = true := checkDesubChildren_cons_of d719_ok d718_tl_ok
private def d720 : DesubTree := (DG 0 1)
private theorem d720_ok : checkDesubTree certSigmaS10Tbl h716_st ((A0.setS 0 0).setP 1 2) d720 = true := rfl
private def d718_l2 : List DesubTree := d720 :: d718_l3
private theorem d718_l2_ok : checkDesubChildren certSigmaS10Tbl h716_st (A0.setS 0 0) 1 F 2 d718_l2 = true := checkDesubChildren_cons_of d720_ok d718_l3_ok
private def d721 : DesubTree := (DG 0 1)
private theorem d721_ok : checkDesubTree certSigmaS10Tbl h716_st ((A0.setS 0 0).setP 1 1) d721 = true := rfl
private def d718_l1 : List DesubTree := d721 :: d718_l2
private theorem d718_l1_ok : checkDesubChildren certSigmaS10Tbl h716_st (A0.setS 0 0) 1 F 1 d718_l1 = true := checkDesubChildren_cons_of d721_ok d718_l2_ok
private def d722 : DesubTree := (DG 0 1)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl h716_st ((A0.setS 0 0).setP 1 0) d722 = true := rfl
private def d718_l0 : List DesubTree := d722 :: d718_l1
private theorem d718_l0_ok : checkDesubChildren certSigmaS10Tbl h716_st (A0.setS 0 0) 1 F 0 d718_l0 = true := checkDesubChildren_cons_of d722_ok d718_l1_ok
private def d718 : DesubTree := BP 1 d718_l0
private theorem d718_ok : checkDesubTree certSigmaS10Tbl h716_st (A0.setS 0 0) d718 = true := checkDesubTree_branchP_of rfl d718_l0_ok
private def d717_l0 : List DesubTree := d718 :: d717_tl
private theorem d717_l0_ok : checkDesubChildren certSigmaS10Tbl h716_st A0 0 T 0 d717_l0 = true := checkDesubChildren_cons_of d718_ok d717_tl_ok
private def d717 : DesubTree := BS 0 d717_l0
private theorem d717_ok : checkDesubTree certSigmaS10Tbl h716_st A0 d717 = true := checkDesubTree_branchS_of rfl d717_l0_ok
private def h716 : HereWit := HD d717
private theorem h716_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F,F,T,F,T] h716 = true := checkHereWit_deadDesub_of (st' := h716_st) rfl d717_ok
private def t723 : ShortTree := PF
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F,T,F] t723 = true := rfl
private def h725 : HereWit := (DF 1)
private theorem h725_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F,F,T,F,T,T] h725 = true := rfl
private def h727 : HereWit := (DF 1)
private theorem h727_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F,F,T,F,T,T,F] h727 = true := rfl
private def h729 : HereWit := (HS (SW 2777 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h729_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F,F,T,F,T,T,F,F] h729 = true := rfl
private def t730 : ShortTree := PF
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F,T,T,F,F,F] t730 = true := rfl
private def t731 : ShortTree := (SL (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F,T,T,F,F,T] t731 = true := rfl
private def t728 : ShortTree := SN (some h729) t730 t731
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F,T,T,F,F] t728 = true := checkShortTree_node_of h729_ok t730_ok t731_ok
private def t732 : ShortTree := PF
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F,T,T,F,T] t732 = true := rfl
private def t726 : ShortTree := SN (some h727) t728 t732
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F,T,T,F] t726 = true := checkShortTree_node_of h727_ok t728_ok t732_ok
private def t733 : ShortTree := PF
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F,T,T,T] t733 = true := rfl
private def t724 : ShortTree := SN (some h725) t726 t733
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F,T,T] t724 = true := checkShortTree_node_of h725_ok t726_ok t733_ok
private def t715 : ShortTree := SN (some h716) t723 t724
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F,T] t715 = true := checkShortTree_node_of h716_ok t723_ok t724_ok
private def t712 : ShortTree := SN (some h713) t714 t715
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,F] t712 = true := checkShortTree_node_of h713_ok t714_ok t715_ok
private def h735 : HereWit := (DF 1)
private theorem h735_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F,F,T,T] h735 = true := rfl
private def h737 : HereWit := (DF 1)
private theorem h737_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F,F,T,T,F] h737 = true := rfl
private def h739_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [3] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d740_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d740_tl_ok : checkDesubChildren certSigmaS10Tbl h739_st A0 0 T 1 d740_tl = true := rfl
private def d741_tl : List DesubTree := [(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d741_tl_ok : checkDesubChildren certSigmaS10Tbl h739_st (A0.setS 0 0) 1 F 4 d741_tl = true := rfl
private def d742 : DesubTree := (DG 0 1)
private theorem d742_ok : checkDesubTree certSigmaS10Tbl h739_st ((A0.setS 0 0).setP 1 3) d742 = true := rfl
private def d741_l3 : List DesubTree := d742 :: d741_tl
private theorem d741_l3_ok : checkDesubChildren certSigmaS10Tbl h739_st (A0.setS 0 0) 1 F 3 d741_l3 = true := checkDesubChildren_cons_of d742_ok d741_tl_ok
private def d743 : DesubTree := (DG 0 1)
private theorem d743_ok : checkDesubTree certSigmaS10Tbl h739_st ((A0.setS 0 0).setP 1 2) d743 = true := rfl
private def d741_l2 : List DesubTree := d743 :: d741_l3
private theorem d741_l2_ok : checkDesubChildren certSigmaS10Tbl h739_st (A0.setS 0 0) 1 F 2 d741_l2 = true := checkDesubChildren_cons_of d743_ok d741_l3_ok
private def d744 : DesubTree := (DG 0 1)
private theorem d744_ok : checkDesubTree certSigmaS10Tbl h739_st ((A0.setS 0 0).setP 1 1) d744 = true := rfl
private def d741_l1 : List DesubTree := d744 :: d741_l2
private theorem d741_l1_ok : checkDesubChildren certSigmaS10Tbl h739_st (A0.setS 0 0) 1 F 1 d741_l1 = true := checkDesubChildren_cons_of d744_ok d741_l2_ok
private def d745 : DesubTree := (DG 0 1)
private theorem d745_ok : checkDesubTree certSigmaS10Tbl h739_st ((A0.setS 0 0).setP 1 0) d745 = true := rfl
private def d741_l0 : List DesubTree := d745 :: d741_l1
private theorem d741_l0_ok : checkDesubChildren certSigmaS10Tbl h739_st (A0.setS 0 0) 1 F 0 d741_l0 = true := checkDesubChildren_cons_of d745_ok d741_l1_ok
private def d741 : DesubTree := BP 1 d741_l0
private theorem d741_ok : checkDesubTree certSigmaS10Tbl h739_st (A0.setS 0 0) d741 = true := checkDesubTree_branchP_of rfl d741_l0_ok
private def d740_l0 : List DesubTree := d741 :: d740_tl
private theorem d740_l0_ok : checkDesubChildren certSigmaS10Tbl h739_st A0 0 T 0 d740_l0 = true := checkDesubChildren_cons_of d741_ok d740_tl_ok
private def d740 : DesubTree := BS 0 d740_l0
private theorem d740_ok : checkDesubTree certSigmaS10Tbl h739_st A0 d740 = true := checkDesubTree_branchS_of rfl d740_l0_ok
private def h739 : HereWit := HD d740
private theorem h739_ok : checkHereWit certSigmaS10Tbl st_2256 2 [F,T,T,F,F,T,T,F,F] h739 = true := checkHereWit_deadDesub_of (st' := h739_st) rfl d740_ok
private def t746 : ShortTree := PF
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,T,F,F,F] t746 = true := rfl
private def t747 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 2778 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF) PF)
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,T,F,F,T] t747 = true := rfl
private def t738 : ShortTree := SN (some h739) t746 t747
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,T,F,F] t738 = true := checkShortTree_node_of h739_ok t746_ok t747_ok
private def t748 : ShortTree := PF
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,T,F,T] t748 = true := rfl
private def t736 : ShortTree := SN (some h737) t738 t748
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,T,F] t736 = true := checkShortTree_node_of h737_ok t738_ok t748_ok
private def t749 : ShortTree := PF
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,T,T] t749 = true := rfl
private def t734 : ShortTree := SN (some h735) t736 t749
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T,T] t734 = true := checkShortTree_node_of h735_ok t736_ok t749_ok
private def t710 : ShortTree := SN (some h711) t712 t734
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F,T] t710 = true := checkShortTree_node_of h711_ok t712_ok t734_ok
private def t707 : ShortTree := SN (some h708) t709 t710
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,F] t707 = true := checkShortTree_node_of h708_ok t709_ok t710_ok
private def t750 : ShortTree := PF
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F,T] t750 = true := rfl
private def t705 : ShortTree := SN (some h706) t707 t750
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,F] t705 = true := checkShortTree_node_of h706_ok t707_ok t750_ok
private def t751 : ShortTree := PF
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T,T] t751 = true := rfl
private def t703 : ShortTree := SN (some h704) t705 t751
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T,T] t703 = true := checkShortTree_node_of h704_ok t705_ok t751_ok
private def t691 : ShortTree := SN (some h692) t702 t703
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F,T] t691 = true := checkShortTree_node_of h692_ok t702_ok t703_ok
private def t535 : ShortTree := SN (some h536) t537 t691
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [F] t535 = true := checkShortTree_node_of h536_ok t537_ok t691_ok
private def h753 : HereWit := (DF 1)
private theorem h753_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T] h753 = true := rfl
private def h755 : HereWit := (DF 1)
private theorem h755_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F] h755 = true := rfl
private def h757_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [3] [] [T,F,F,T] [T,T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,T,F,F,T]] [] [T])] 3)
private def d758_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d758_tl_ok : checkDesubChildren certSigmaS10Tbl h757_st A0 0 F 4 d758_tl = true := rfl
private def d759 : DesubTree := (DR 6)
private theorem d759_ok : checkDesubTree certSigmaS10Tbl h757_st (A0.setP 0 3) d759 = true := rfl
private def d758_l3 : List DesubTree := d759 :: d758_tl
private theorem d758_l3_ok : checkDesubChildren certSigmaS10Tbl h757_st A0 0 F 3 d758_l3 = true := checkDesubChildren_cons_of d759_ok d758_tl_ok
private def d760_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d760_tl_ok : checkDesubChildren certSigmaS10Tbl h757_st (A0.setP 0 2) 1 T 5 d760_tl = true := rfl
private def d761 : DesubTree := (BS 0 [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d761_ok : checkDesubTree certSigmaS10Tbl h757_st ((A0.setP 0 2).setS 1 4) d761 = true := rfl
private def d760_l4 : List DesubTree := d761 :: d760_tl
private theorem d760_l4_ok : checkDesubChildren certSigmaS10Tbl h757_st (A0.setP 0 2) 1 T 4 d760_l4 = true := checkDesubChildren_cons_of d761_ok d760_tl_ok
private def d762 : DesubTree := (DG 0 0)
private theorem d762_ok : checkDesubTree certSigmaS10Tbl h757_st ((A0.setP 0 2).setS 1 3) d762 = true := rfl
private def d760_l3 : List DesubTree := d762 :: d760_l4
private theorem d760_l3_ok : checkDesubChildren certSigmaS10Tbl h757_st (A0.setP 0 2) 1 T 3 d760_l3 = true := checkDesubChildren_cons_of d762_ok d760_l4_ok
private def d763 : DesubTree := (DG 0 0)
private theorem d763_ok : checkDesubTree certSigmaS10Tbl h757_st ((A0.setP 0 2).setS 1 2) d763 = true := rfl
private def d760_l2 : List DesubTree := d763 :: d760_l3
private theorem d760_l2_ok : checkDesubChildren certSigmaS10Tbl h757_st (A0.setP 0 2) 1 T 2 d760_l2 = true := checkDesubChildren_cons_of d763_ok d760_l3_ok
private def d764 : DesubTree := (DG 0 0)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl h757_st ((A0.setP 0 2).setS 1 1) d764 = true := rfl
private def d760_l1 : List DesubTree := d764 :: d760_l2
private theorem d760_l1_ok : checkDesubChildren certSigmaS10Tbl h757_st (A0.setP 0 2) 1 T 1 d760_l1 = true := checkDesubChildren_cons_of d764_ok d760_l2_ok
private def d765 : DesubTree := (DG 0 0)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl h757_st ((A0.setP 0 2).setS 1 0) d765 = true := rfl
private def d760_l0 : List DesubTree := d765 :: d760_l1
private theorem d760_l0_ok : checkDesubChildren certSigmaS10Tbl h757_st (A0.setP 0 2) 1 T 0 d760_l0 = true := checkDesubChildren_cons_of d765_ok d760_l1_ok
private def d760 : DesubTree := BS 1 d760_l0
private theorem d760_ok : checkDesubTree certSigmaS10Tbl h757_st (A0.setP 0 2) d760 = true := checkDesubTree_branchS_of rfl d760_l0_ok
private def d758_l2 : List DesubTree := d760 :: d758_l3
private theorem d758_l2_ok : checkDesubChildren certSigmaS10Tbl h757_st A0 0 F 2 d758_l2 = true := checkDesubChildren_cons_of d760_ok d758_l3_ok
private def d766 : DesubTree := (DR 0)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl h757_st (A0.setP 0 1) d766 = true := rfl
private def d758_l1 : List DesubTree := d766 :: d758_l2
private theorem d758_l1_ok : checkDesubChildren certSigmaS10Tbl h757_st A0 0 F 1 d758_l1 = true := checkDesubChildren_cons_of d766_ok d758_l2_ok
private def d767 : DesubTree := (DR 0)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl h757_st (A0.setP 0 0) d767 = true := rfl
private def d758_l0 : List DesubTree := d767 :: d758_l1
private theorem d758_l0_ok : checkDesubChildren certSigmaS10Tbl h757_st A0 0 F 0 d758_l0 = true := checkDesubChildren_cons_of d767_ok d758_l1_ok
private def d758 : DesubTree := BP 0 d758_l0
private theorem d758_ok : checkDesubTree certSigmaS10Tbl h757_st A0 d758 = true := checkDesubTree_branchP_of rfl d758_l0_ok
private def h757 : HereWit := HD d758
private theorem h757_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F] h757 = true := checkHereWit_deadDesub_of (st' := h757_st) rfl d758_ok
private def t768 : ShortTree := PF
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,F] t768 = true := rfl
private def h770 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h770_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T] h770 = true := rfl
private def h772 : HereWit := (HS (SW 2779 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h772_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F] h772 = true := rfl
private def h774 : HereWit := (HS (SW 2780 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h774_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,F] h774 = true := rfl
private def t775 : ShortTree := PF
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,F] t775 = true := rfl
private def h777 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h777_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,F,T] h777 = true := rfl
private def h779 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h779_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,F,T,F] h779 = true := rfl
private def t780 : ShortTree := PF
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,F,F] t780 = true := rfl
private def h782_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [3] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d783_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d783_tl_ok : checkDesubChildren certSigmaS10Tbl h782_st A0 0 T 1 d783_tl = true := rfl
private def d784_tl : List DesubTree := [(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d784_tl_ok : checkDesubChildren certSigmaS10Tbl h782_st (A0.setS 0 0) 1 F 4 d784_tl = true := rfl
private def d785 : DesubTree := (DG 0 1)
private theorem d785_ok : checkDesubTree certSigmaS10Tbl h782_st ((A0.setS 0 0).setP 1 3) d785 = true := rfl
private def d784_l3 : List DesubTree := d785 :: d784_tl
private theorem d784_l3_ok : checkDesubChildren certSigmaS10Tbl h782_st (A0.setS 0 0) 1 F 3 d784_l3 = true := checkDesubChildren_cons_of d785_ok d784_tl_ok
private def d786 : DesubTree := (DG 0 1)
private theorem d786_ok : checkDesubTree certSigmaS10Tbl h782_st ((A0.setS 0 0).setP 1 2) d786 = true := rfl
private def d784_l2 : List DesubTree := d786 :: d784_l3
private theorem d784_l2_ok : checkDesubChildren certSigmaS10Tbl h782_st (A0.setS 0 0) 1 F 2 d784_l2 = true := checkDesubChildren_cons_of d786_ok d784_l3_ok
private def d787 : DesubTree := (DG 0 1)
private theorem d787_ok : checkDesubTree certSigmaS10Tbl h782_st ((A0.setS 0 0).setP 1 1) d787 = true := rfl
private def d784_l1 : List DesubTree := d787 :: d784_l2
private theorem d784_l1_ok : checkDesubChildren certSigmaS10Tbl h782_st (A0.setS 0 0) 1 F 1 d784_l1 = true := checkDesubChildren_cons_of d787_ok d784_l2_ok
private def d788 : DesubTree := (DG 0 1)
private theorem d788_ok : checkDesubTree certSigmaS10Tbl h782_st ((A0.setS 0 0).setP 1 0) d788 = true := rfl
private def d784_l0 : List DesubTree := d788 :: d784_l1
private theorem d784_l0_ok : checkDesubChildren certSigmaS10Tbl h782_st (A0.setS 0 0) 1 F 0 d784_l0 = true := checkDesubChildren_cons_of d788_ok d784_l1_ok
private def d784 : DesubTree := BP 1 d784_l0
private theorem d784_ok : checkDesubTree certSigmaS10Tbl h782_st (A0.setS 0 0) d784 = true := checkDesubTree_branchP_of rfl d784_l0_ok
private def d783_l0 : List DesubTree := d784 :: d783_tl
private theorem d783_l0_ok : checkDesubChildren certSigmaS10Tbl h782_st A0 0 T 0 d783_l0 = true := checkDesubChildren_cons_of d784_ok d783_tl_ok
private def d783 : DesubTree := BS 0 d783_l0
private theorem d783_ok : checkDesubTree certSigmaS10Tbl h782_st A0 d783 = true := checkDesubTree_branchS_of rfl d783_l0_ok
private def h782 : HereWit := HD d783
private theorem h782_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,F,T,F,T] h782 = true := checkHereWit_deadDesub_of (st' := h782_st) rfl d783_ok
private def t789 : ShortTree := PF
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,F,T,F] t789 = true := rfl
private def t790 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 2781 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF) PF)
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,F,T,T] t790 = true := rfl
private def t781 : ShortTree := SN (some h782) t789 t790
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,F,T] t781 = true := checkShortTree_node_of h782_ok t789_ok t790_ok
private def t778 : ShortTree := SN (some h779) t780 t781
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,F] t778 = true := checkShortTree_node_of h779_ok t780_ok t781_ok
private def h792 : HereWit := (DF 1)
private theorem h792_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,F,T,T] h792 = true := rfl
private def h794 : HereWit := (DF 1)
private theorem h794_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,F,T,T,F] h794 = true := rfl
private def h796_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [3] [] [T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d797_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d797_tl_ok : checkDesubChildren certSigmaS10Tbl h796_st A0 0 T 1 d797_tl = true := rfl
private def d798_tl : List DesubTree := [(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d798_tl_ok : checkDesubChildren certSigmaS10Tbl h796_st (A0.setS 0 0) 1 F 4 d798_tl = true := rfl
private def d799 : DesubTree := (DG 0 1)
private theorem d799_ok : checkDesubTree certSigmaS10Tbl h796_st ((A0.setS 0 0).setP 1 3) d799 = true := rfl
private def d798_l3 : List DesubTree := d799 :: d798_tl
private theorem d798_l3_ok : checkDesubChildren certSigmaS10Tbl h796_st (A0.setS 0 0) 1 F 3 d798_l3 = true := checkDesubChildren_cons_of d799_ok d798_tl_ok
private def d800 : DesubTree := (DG 0 1)
private theorem d800_ok : checkDesubTree certSigmaS10Tbl h796_st ((A0.setS 0 0).setP 1 2) d800 = true := rfl
private def d798_l2 : List DesubTree := d800 :: d798_l3
private theorem d798_l2_ok : checkDesubChildren certSigmaS10Tbl h796_st (A0.setS 0 0) 1 F 2 d798_l2 = true := checkDesubChildren_cons_of d800_ok d798_l3_ok
private def d801 : DesubTree := (DG 0 1)
private theorem d801_ok : checkDesubTree certSigmaS10Tbl h796_st ((A0.setS 0 0).setP 1 1) d801 = true := rfl
private def d798_l1 : List DesubTree := d801 :: d798_l2
private theorem d798_l1_ok : checkDesubChildren certSigmaS10Tbl h796_st (A0.setS 0 0) 1 F 1 d798_l1 = true := checkDesubChildren_cons_of d801_ok d798_l2_ok
private def d802 : DesubTree := (DG 0 1)
private theorem d802_ok : checkDesubTree certSigmaS10Tbl h796_st ((A0.setS 0 0).setP 1 0) d802 = true := rfl
private def d798_l0 : List DesubTree := d802 :: d798_l1
private theorem d798_l0_ok : checkDesubChildren certSigmaS10Tbl h796_st (A0.setS 0 0) 1 F 0 d798_l0 = true := checkDesubChildren_cons_of d802_ok d798_l1_ok
private def d798 : DesubTree := BP 1 d798_l0
private theorem d798_ok : checkDesubTree certSigmaS10Tbl h796_st (A0.setS 0 0) d798 = true := checkDesubTree_branchP_of rfl d798_l0_ok
private def d797_l0 : List DesubTree := d798 :: d797_tl
private theorem d797_l0_ok : checkDesubChildren certSigmaS10Tbl h796_st A0 0 T 0 d797_l0 = true := checkDesubChildren_cons_of d798_ok d797_tl_ok
private def d797 : DesubTree := BS 0 d797_l0
private theorem d797_ok : checkDesubTree certSigmaS10Tbl h796_st A0 d797 = true := checkDesubTree_branchS_of rfl d797_l0_ok
private def h796 : HereWit := HD d797
private theorem h796_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,F,T,T,F,F] h796 = true := checkHereWit_deadDesub_of (st' := h796_st) rfl d797_ok
private def t803 : ShortTree := PF
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,T,F,F,F] t803 = true := rfl
private def t804 : ShortTree := (SN (some (DF 1)) (SL (DF 1)) PF)
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,T,F,F,T] t804 = true := rfl
private def t795 : ShortTree := SN (some h796) t803 t804
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,T,F,F] t795 = true := checkShortTree_node_of h796_ok t803_ok t804_ok
private def t805 : ShortTree := PF
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,T,F,T] t805 = true := rfl
private def t793 : ShortTree := SN (some h794) t795 t805
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,T,F] t793 = true := checkShortTree_node_of h794_ok t795_ok t805_ok
private def t806 : ShortTree := PF
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,T,T] t806 = true := rfl
private def t791 : ShortTree := SN (some h792) t793 t806
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T,T] t791 = true := checkShortTree_node_of h792_ok t793_ok t806_ok
private def t776 : ShortTree := SN (some h777) t778 t791
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F,T] t776 = true := checkShortTree_node_of h777_ok t778_ok t791_ok
private def t773 : ShortTree := SN (some h774) t775 t776
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,F] t773 = true := checkShortTree_node_of h774_ok t775_ok t776_ok
private def h808_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [3] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,T,F,F,T,F,T,T]] [] [T])] 3)
private def d809_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d809_tl_ok : checkDesubChildren certSigmaS10Tbl h808_st A0 0 T 1 d809_tl = true := rfl
private def d810_tl : List DesubTree := [(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d810_tl_ok : checkDesubChildren certSigmaS10Tbl h808_st (A0.setS 0 0) 1 F 4 d810_tl = true := rfl
private def d811 : DesubTree := (DG 0 1)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl h808_st ((A0.setS 0 0).setP 1 3) d811 = true := rfl
private def d810_l3 : List DesubTree := d811 :: d810_tl
private theorem d810_l3_ok : checkDesubChildren certSigmaS10Tbl h808_st (A0.setS 0 0) 1 F 3 d810_l3 = true := checkDesubChildren_cons_of d811_ok d810_tl_ok
private def d812 : DesubTree := (DG 0 1)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl h808_st ((A0.setS 0 0).setP 1 2) d812 = true := rfl
private def d810_l2 : List DesubTree := d812 :: d810_l3
private theorem d810_l2_ok : checkDesubChildren certSigmaS10Tbl h808_st (A0.setS 0 0) 1 F 2 d810_l2 = true := checkDesubChildren_cons_of d812_ok d810_l3_ok
private def d813 : DesubTree := (DG 0 1)
private theorem d813_ok : checkDesubTree certSigmaS10Tbl h808_st ((A0.setS 0 0).setP 1 1) d813 = true := rfl
private def d810_l1 : List DesubTree := d813 :: d810_l2
private theorem d810_l1_ok : checkDesubChildren certSigmaS10Tbl h808_st (A0.setS 0 0) 1 F 1 d810_l1 = true := checkDesubChildren_cons_of d813_ok d810_l2_ok
private def d814 : DesubTree := (DG 0 1)
private theorem d814_ok : checkDesubTree certSigmaS10Tbl h808_st ((A0.setS 0 0).setP 1 0) d814 = true := rfl
private def d810_l0 : List DesubTree := d814 :: d810_l1
private theorem d810_l0_ok : checkDesubChildren certSigmaS10Tbl h808_st (A0.setS 0 0) 1 F 0 d810_l0 = true := checkDesubChildren_cons_of d814_ok d810_l1_ok
private def d810 : DesubTree := BP 1 d810_l0
private theorem d810_ok : checkDesubTree certSigmaS10Tbl h808_st (A0.setS 0 0) d810 = true := checkDesubTree_branchP_of rfl d810_l0_ok
private def d809_l0 : List DesubTree := d810 :: d809_tl
private theorem d809_l0_ok : checkDesubChildren certSigmaS10Tbl h808_st A0 0 T 0 d809_l0 = true := checkDesubChildren_cons_of d810_ok d809_tl_ok
private def d809 : DesubTree := BS 0 d809_l0
private theorem d809_ok : checkDesubTree certSigmaS10Tbl h808_st A0 d809 = true := checkDesubTree_branchS_of rfl d809_l0_ok
private def h808 : HereWit := HD d809
private theorem h808_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,T] h808 = true := checkHereWit_deadDesub_of (st' := h808_st) rfl d809_ok
private def t815 : ShortTree := PF
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T,F] t815 = true := rfl
private def h817 : HereWit := (DF 1)
private theorem h817_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,T,T] h817 = true := rfl
private def h819 : HereWit := (DF 1)
private theorem h819_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,T,T,F] h819 = true := rfl
private def h821 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h821_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,T,T,F,F] h821 = true := rfl
private def t822 : ShortTree := PF
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T,T,F,F,F] t822 = true := rfl
private def h824 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h824_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,F,T,T,F,F,T] h824 = true := rfl
private def t825 : ShortTree := (PL 1 1)
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T,T,F,F,T,F] t825 = true := rfl
private def t826 : ShortTree := (SN (some (DF 1)) (SL (DF 1)) PF)
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T,T,F,F,T,T] t826 = true := rfl
private def t823 : ShortTree := SN (some h824) t825 t826
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T,T,F,F,T] t823 = true := checkShortTree_node_of h824_ok t825_ok t826_ok
private def t820 : ShortTree := SN (some h821) t822 t823
private theorem t820_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T,T,F,F] t820 = true := checkShortTree_node_of h821_ok t822_ok t823_ok
private def t827 : ShortTree := PF
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T,T,F,T] t827 = true := rfl
private def t818 : ShortTree := SN (some h819) t820 t827
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T,T,F] t818 = true := checkShortTree_node_of h819_ok t820_ok t827_ok
private def t828 : ShortTree := PF
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T,T,T] t828 = true := rfl
private def t816 : ShortTree := SN (some h817) t818 t828
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T,T] t816 = true := checkShortTree_node_of h817_ok t818_ok t828_ok
private def t807 : ShortTree := SN (some h808) t815 t816
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F,T] t807 = true := checkShortTree_node_of h808_ok t815_ok t816_ok
private def t771 : ShortTree := SN (some h772) t773 t807
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,F] t771 = true := checkShortTree_node_of h772_ok t773_ok t807_ok
private def h830 : HereWit := (DF 1)
private theorem h830_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,T] h830 = true := rfl
private def h832 : HereWit := (DF 1)
private theorem h832_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,T,F] h832 = true := rfl
private def h834_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [3] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d835_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d835_tl_ok : checkDesubChildren certSigmaS10Tbl h834_st A0 0 T 1 d835_tl = true := rfl
private def d836_tl : List DesubTree := [(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d836_tl_ok : checkDesubChildren certSigmaS10Tbl h834_st (A0.setS 0 0) 1 F 4 d836_tl = true := rfl
private def d837 : DesubTree := (DG 0 1)
private theorem d837_ok : checkDesubTree certSigmaS10Tbl h834_st ((A0.setS 0 0).setP 1 3) d837 = true := rfl
private def d836_l3 : List DesubTree := d837 :: d836_tl
private theorem d836_l3_ok : checkDesubChildren certSigmaS10Tbl h834_st (A0.setS 0 0) 1 F 3 d836_l3 = true := checkDesubChildren_cons_of d837_ok d836_tl_ok
private def d838 : DesubTree := (DG 0 1)
private theorem d838_ok : checkDesubTree certSigmaS10Tbl h834_st ((A0.setS 0 0).setP 1 2) d838 = true := rfl
private def d836_l2 : List DesubTree := d838 :: d836_l3
private theorem d836_l2_ok : checkDesubChildren certSigmaS10Tbl h834_st (A0.setS 0 0) 1 F 2 d836_l2 = true := checkDesubChildren_cons_of d838_ok d836_l3_ok
private def d839 : DesubTree := (DG 0 1)
private theorem d839_ok : checkDesubTree certSigmaS10Tbl h834_st ((A0.setS 0 0).setP 1 1) d839 = true := rfl
private def d836_l1 : List DesubTree := d839 :: d836_l2
private theorem d836_l1_ok : checkDesubChildren certSigmaS10Tbl h834_st (A0.setS 0 0) 1 F 1 d836_l1 = true := checkDesubChildren_cons_of d839_ok d836_l2_ok
private def d840 : DesubTree := (DG 0 1)
private theorem d840_ok : checkDesubTree certSigmaS10Tbl h834_st ((A0.setS 0 0).setP 1 0) d840 = true := rfl
private def d836_l0 : List DesubTree := d840 :: d836_l1
private theorem d836_l0_ok : checkDesubChildren certSigmaS10Tbl h834_st (A0.setS 0 0) 1 F 0 d836_l0 = true := checkDesubChildren_cons_of d840_ok d836_l1_ok
private def d836 : DesubTree := BP 1 d836_l0
private theorem d836_ok : checkDesubTree certSigmaS10Tbl h834_st (A0.setS 0 0) d836 = true := checkDesubTree_branchP_of rfl d836_l0_ok
private def d835_l0 : List DesubTree := d836 :: d835_tl
private theorem d835_l0_ok : checkDesubChildren certSigmaS10Tbl h834_st A0 0 T 0 d835_l0 = true := checkDesubChildren_cons_of d836_ok d835_tl_ok
private def d835 : DesubTree := BS 0 d835_l0
private theorem d835_ok : checkDesubTree certSigmaS10Tbl h834_st A0 d835 = true := checkDesubTree_branchS_of rfl d835_l0_ok
private def h834 : HereWit := HD d835
private theorem h834_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,T,F,F] h834 = true := checkHereWit_deadDesub_of (st' := h834_st) rfl d835_ok
private def t841 : ShortTree := PF
private theorem t841_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F,F] t841 = true := rfl
private def h843 : HereWit := (DF 1)
private theorem h843_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,T,F,F,T] h843 = true := rfl
private def h845 : HereWit := (DF 1)
private theorem h845_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,T,F,F,T,F] h845 = true := rfl
private def h847_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [3] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,3] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d848_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d848_tl_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 F 4 d848_tl = true := rfl
private def d849 : DesubTree := (DR 6)
private theorem d849_ok : checkDesubTree certSigmaS10Tbl h847_st (A0.setP 0 3) d849 = true := rfl
private def d848_l3 : List DesubTree := d849 :: d848_tl
private theorem d848_l3_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 F 3 d848_l3 = true := checkDesubChildren_cons_of d849_ok d848_tl_ok
private def d850 : DesubTree := (DR 6)
private theorem d850_ok : checkDesubTree certSigmaS10Tbl h847_st (A0.setP 0 2) d850 = true := rfl
private def d848_l2 : List DesubTree := d850 :: d848_l3
private theorem d848_l2_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 F 2 d848_l2 = true := checkDesubChildren_cons_of d850_ok d848_l3_ok
private def d851 : DesubTree := (DR 0)
private theorem d851_ok : checkDesubTree certSigmaS10Tbl h847_st (A0.setP 0 1) d851 = true := rfl
private def d848_l1 : List DesubTree := d851 :: d848_l2
private theorem d848_l1_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 F 1 d848_l1 = true := checkDesubChildren_cons_of d851_ok d848_l2_ok
private def d852 : DesubTree := (DR 0)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl h847_st (A0.setP 0 0) d852 = true := rfl
private def d848_l0 : List DesubTree := d852 :: d848_l1
private theorem d848_l0_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 F 0 d848_l0 = true := checkDesubChildren_cons_of d852_ok d848_l1_ok
private def d848 : DesubTree := BP 0 d848_l0
private theorem d848_ok : checkDesubTree certSigmaS10Tbl h847_st A0 d848 = true := checkDesubTree_branchP_of rfl d848_l0_ok
private def h847 : HereWit := HD d848
private theorem h847_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,T,F,F,T,F,F] h847 = true := checkHereWit_deadDesub_of (st' := h847_st) rfl d848_ok
private def t853 : ShortTree := PF
private theorem t853_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F,T,F,F,F] t853 = true := rfl
private def h855 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h855_ok : checkHereWit certSigmaS10Tbl st_2256 2 [T,F,F,T,T,F,F,T,F,F,T] h855 = true := rfl
private def t856 : ShortTree := (SL (HS (SW 2782 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F,T,F,F,T,F] t856 = true := rfl
private def t857 : ShortTree := (SL (DF 1))
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F,T,F,F,T,T] t857 = true := rfl
private def t854 : ShortTree := SN (some h855) t856 t857
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F,T,F,F,T] t854 = true := checkShortTree_node_of h855_ok t856_ok t857_ok
private def t846 : ShortTree := SN (some h847) t853 t854
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F,T,F,F] t846 = true := checkShortTree_node_of h847_ok t853_ok t854_ok
private def t858 : ShortTree := PF
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F,T,F,T] t858 = true := rfl
private def t844 : ShortTree := SN (some h845) t846 t858
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F,T,F] t844 = true := checkShortTree_node_of h845_ok t846_ok t858_ok
private def t859 : ShortTree := PF
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F,T,T] t859 = true := rfl
private def t842 : ShortTree := SN (some h843) t844 t859
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F,T] t842 = true := checkShortTree_node_of h843_ok t844_ok t859_ok
private def t833 : ShortTree := SN (some h834) t841 t842
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,F] t833 = true := checkShortTree_node_of h834_ok t841_ok t842_ok
private def t860 : ShortTree := PF
private theorem t860_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F,T] t860 = true := rfl
private def t831 : ShortTree := SN (some h832) t833 t860
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,F] t831 = true := checkShortTree_node_of h832_ok t833_ok t860_ok
private def t861 : ShortTree := PF
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T,T] t861 = true := rfl
private def t829 : ShortTree := SN (some h830) t831 t861
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T,T] t829 = true := checkShortTree_node_of h830_ok t831_ok t861_ok
private def t769 : ShortTree := SN (some h770) t771 t829
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F,T] t769 = true := checkShortTree_node_of h770_ok t771_ok t829_ok
private def t756 : ShortTree := SN (some h757) t768 t769
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,F] t756 = true := checkShortTree_node_of h757_ok t768_ok t769_ok
private def t862 : ShortTree := (PL 1 1)
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F,T] t862 = true := rfl
private def t754 : ShortTree := SN (some h755) t756 t862
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,F] t754 = true := checkShortTree_node_of h755_ok t756_ok t862_ok
private def t863 : ShortTree := (PL 1 1)
private theorem t863_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T,T] t863 = true := rfl
private def t752 : ShortTree := SN (some h753) t754 t863
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [T] t752 = true := checkShortTree_node_of h753_ok t754_ok t863_ok
private def t534 : ShortTree := SN none t535 t752
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_2256 2 T [] t534 = true := checkShortTree_node_of rfl t535_ok t752_ok
private theorem st_2256_ok : ∃ st mv, certSigmaS10Tbl.get 2256 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2256) (mv := MF 2 T (LS (SW 2768 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t534) rfl (checkSigmaMove_freeze_of rfl rfl t534_ok)

private def st_2257 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T] [T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 1)
private def t865 : ShortTree := (PL 9 1)
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [F] t865 = true := rfl
private def h867 : HereWit := (DF 3)
private theorem h867_ok : checkHereWit certSigmaS10Tbl st_2257 2 [T] h867 = true := rfl
private def h869 : HereWit := (DF 3)
private theorem h869_ok : checkHereWit certSigmaS10Tbl st_2257 2 [T,F] h869 = true := rfl
private def h871 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h871_ok : checkHereWit certSigmaS10Tbl st_2257 2 [T,F,F] h871 = true := rfl
private def t872 : ShortTree := PF
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T,F,F,F] t872 = true := rfl
private def h874 : HereWit := (DF 7)
private theorem h874_ok : checkHereWit certSigmaS10Tbl st_2257 2 [T,F,F,T] h874 = true := rfl
private def t875 : ShortTree := (SN (some (DF 7)) (PL 9 1) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T,F,F,T,F] t875 = true := rfl
private def h877 : HereWit := (DF 3)
private theorem h877_ok : checkHereWit certSigmaS10Tbl st_2257 2 [T,F,F,T,T] h877 = true := rfl
private def t878 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 3)))) PF) PF)) PF)
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T,F,F,T,T,F] t878 = true := rfl
private def t879 : ShortTree := PF
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T,F,F,T,T,T] t879 = true := rfl
private def t876 : ShortTree := SN (some h877) t878 t879
private theorem t876_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T,F,F,T,T] t876 = true := checkShortTree_node_of h877_ok t878_ok t879_ok
private def t873 : ShortTree := SN (some h874) t875 t876
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T,F,F,T] t873 = true := checkShortTree_node_of h874_ok t875_ok t876_ok
private def t870 : ShortTree := SN (some h871) t872 t873
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T,F,F] t870 = true := checkShortTree_node_of h871_ok t872_ok t873_ok
private def t880 : ShortTree := (PL 3 1)
private theorem t880_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T,F,T] t880 = true := rfl
private def t868 : ShortTree := SN (some h869) t870 t880
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T,F] t868 = true := checkShortTree_node_of h869_ok t870_ok t880_ok
private def t881 : ShortTree := (PL 3 1)
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T,T] t881 = true := rfl
private def t866 : ShortTree := SN (some h867) t868 t881
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [T] t866 = true := checkShortTree_node_of h867_ok t868_ok t881_ok
private def t864 : ShortTree := SN none t865 t866
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_2257 2 T [] t864 = true := checkShortTree_node_of rfl t865_ok t866_ok
private theorem st_2257_ok : ∃ st mv, certSigmaS10Tbl.get 2257 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2257) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t864) rfl (checkSigmaMove_freeze_of rfl rfl t864_ok)

private def sl32 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 1),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 2 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 1) (PL 1 0)) (PL 1 0))) (PL 0 0)) (PL 0 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS10Tbl 2258 sl32 = true := rfl

theorem sigmaS10P23_ok :
    ∀ i, 2168 ≤ i → i < 2260 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2211
  · 
    by_cases h1 : i < 2188
    · 
      by_cases h2 : i < 2178
      · 
        by_cases h3 : i < 2173
        · 
          by_cases h4 : i < 2170
          · 
            by_cases h5 : i < 2169
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2169; omega)
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2170; omega)
          · 
            by_cases h6 : i < 2171
            · exact (by omega : 2170 = i) ▸ st_2170_ok
            · 
              by_cases h7 : i < 2172
              · exact (by omega : 2171 = i) ▸ st_2171_ok
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2173; omega)
        · 
          by_cases h8 : i < 2175
          · 
            by_cases h9 : i < 2174
            · exact (by omega : 2173 = i) ▸ st_2173_ok
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2175; omega)
          · 
            by_cases h10 : i < 2176
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2176; omega)
            · 
              by_cases h11 : i < 2177
              · exact (by omega : 2176 = i) ▸ st_2176_ok
              · exact (by omega : 2177 = i) ▸ st_2177_ok
      · 
        by_cases h12 : i < 2183
        · 
          by_cases h13 : i < 2180
          · 
            by_cases h14 : i < 2179
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2179; omega)
            · exact (by omega : 2179 = i) ▸ st_2179_ok
          · 
            by_cases h15 : i < 2181
            · exact (by omega : 2180 = i) ▸ st_2180_ok
            · 
              by_cases h16 : i < 2182
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2182; omega)
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2183; omega)
        · 
          by_cases h17 : i < 2185
          · 
            by_cases h18 : i < 2184
            · exact (by omega : 2183 = i) ▸ st_2183_ok
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2185; omega)
          · 
            by_cases h19 : i < 2186
            · exact (by omega : 2185 = i) ▸ st_2185_ok
            · 
              by_cases h20 : i < 2187
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2187; omega)
              · exact (by omega : 2187 = i) ▸ st_2187_ok
    · 
      by_cases h21 : i < 2198
      · 
        by_cases h22 : i < 2193
        · 
          by_cases h23 : i < 2190
          · 
            by_cases h24 : i < 2189
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2189; omega)
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2190; omega)
          · 
            by_cases h25 : i < 2191
            · exact (by omega : 2190 = i) ▸ st_2190_ok
            · 
              by_cases h26 : i < 2192
              · exact (by omega : 2191 = i) ▸ st_2191_ok
              · exact (by omega : 2192 = i) ▸ st_2192_ok
        · 
          by_cases h27 : i < 2195
          · 
            by_cases h28 : i < 2194
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2194; omega)
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 2195; omega)
          · 
            by_cases h29 : i < 2196
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 2196; omega)
            · 
              by_cases h30 : i < 2197
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 2197; omega)
              · exact (by omega : 2197 = i) ▸ st_2197_ok
      · 
        by_cases h31 : i < 2206
        · 
          by_cases h32 : i < 2201
          · 
            by_cases h33 : i < 2200
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 2200; omega)
            · exact (by omega : 2200 = i) ▸ st_2200_ok
          · 
            by_cases h34 : i < 2203
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 2203; omega)
            · 
              by_cases h35 : i < 2204
              · exact (by omega : 2203 = i) ▸ st_2203_ok
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 2206; omega)
        · 
          by_cases h36 : i < 2208
          · 
            by_cases h37 : i < 2207
            · exact (by omega : 2206 = i) ▸ st_2206_ok
            · exact (by omega : 2207 = i) ▸ st_2207_ok
          · 
            by_cases h38 : i < 2209
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 2209; omega)
            · 
              by_cases h39 : i < 2210
              · exact (by omega : 2209 = i) ▸ st_2209_ok
              · exact (by omega : 2210 = i) ▸ st_2210_ok
  · 
    by_cases h40 : i < 2234
    · 
      by_cases h41 : i < 2224
      · 
        by_cases h42 : i < 2218
        · 
          by_cases h43 : i < 2215
          · 
            by_cases h44 : i < 2214
            · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 2214; omega)
            · exact (by omega : 2214 = i) ▸ st_2214_ok
          · 
            by_cases h45 : i < 2216
            · exact (by omega : 2215 = i) ▸ st_2215_ok
            · 
              by_cases h46 : i < 2217
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 2217; omega)
              · exact (by omega : 2217 = i) ▸ st_2217_ok
        · 
          by_cases h47 : i < 2220
          · 
            by_cases h48 : i < 2219
            · exact (by omega : 2218 = i) ▸ st_2218_ok
            · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 2220; omega)
          · 
            by_cases h49 : i < 2221
            · exact (by omega : 2220 = i) ▸ st_2220_ok
            · 
              by_cases h50 : i < 2223
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 2223; omega)
              · exact (by omega : 2223 = i) ▸ st_2223_ok
      · 
        by_cases h51 : i < 2229
        · 
          by_cases h52 : i < 2226
          · 
            by_cases h53 : i < 2225
            · exact (by omega : 2224 = i) ▸ st_2224_ok
            · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 2226; omega)
          · 
            by_cases h54 : i < 2227
            · exact (by omega : 2226 = i) ▸ st_2226_ok
            · 
              by_cases h55 : i < 2228
              · exact (by omega : 2227 = i) ▸ st_2227_ok
              · exact (by omega : 2228 = i) ▸ st_2228_ok
        · 
          by_cases h56 : i < 2231
          · 
            by_cases h57 : i < 2230
            · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 2230; omega)
            · exact (by omega : 2230 = i) ▸ st_2230_ok
          · 
            by_cases h58 : i < 2232
            · exact (by omega : 2231 = i) ▸ st_2231_ok
            · 
              by_cases h59 : i < 2233
              · exact (by omega : 2232 = i) ▸ st_2232_ok
              · exact (by omega : 2233 = i) ▸ st_2233_ok
    · 
      by_cases h60 : i < 2247
      · 
        by_cases h61 : i < 2239
        · 
          by_cases h62 : i < 2236
          · 
            by_cases h63 : i < 2235
            · exact (by omega : 2234 = i) ▸ st_2234_ok
            · exact (by omega : 2235 = i) ▸ st_2235_ok
          · 
            by_cases h64 : i < 2237
            · exact (by omega : 2236 = i) ▸ st_2236_ok
            · 
              by_cases h65 : i < 2238
              · exact (by omega : 2237 = i) ▸ st_2237_ok
              · exact (by omega : 2238 = i) ▸ st_2238_ok
        · 
          by_cases h66 : i < 2243
          · 
            by_cases h67 : i < 2240
            · exact (by omega : 2239 = i) ▸ st_2239_ok
            · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 2243; omega)
          · 
            by_cases h68 : i < 2244
            · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 2244; omega)
            · 
              by_cases h69 : i < 2245
              · exact (by omega : 2244 = i) ▸ st_2244_ok
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 2247; omega)
      · 
        by_cases h70 : i < 2254
        · 
          by_cases h71 : i < 2250
          · 
            by_cases h72 : i < 2248
            · exact (by omega : 2247 = i) ▸ st_2247_ok
            · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 2250; omega)
          · 
            by_cases h73 : i < 2251
            · exact (by omega : 2250 = i) ▸ st_2250_ok
            · 
              by_cases h74 : i < 2253
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 2253; omega)
              · exact (by omega : 2253 = i) ▸ st_2253_ok
        · 
          by_cases h75 : i < 2256
          · 
            by_cases h76 : i < 2255
            · exact (by omega : 2254 = i) ▸ st_2254_ok
            · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 2256; omega)
          · 
            by_cases h77 : i < 2257
            · exact (by omega : 2256 = i) ▸ st_2256_ok
            · 
              by_cases h78 : i < 2258
              · exact (by omega : 2257 = i) ▸ st_2257_ok
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 2260; omega)

end SigmaS10P23

end XYXAvoid
