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
# Pure-Kernel `W_sigma` Verification Part 22 for `S10` (states 2045..2167)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P22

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

private def st_2045 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F]] [] [T])] 1)
private def t0 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 4 0))
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_2045 1 T [] t0 = true := rfl
private theorem st_2045_ok : ∃ st mv, certSigmaS10Tbl.get 2045 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2045) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def sl0 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 6 2)) (PL 6 2)))),
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (PL 6 2))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2046 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 6)) (PL 6 2) (PL 5 1))) (PL 4 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2048 sl1 = true := rfl

private def st_2049 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def t2 : ShortTree := (PL 4 0)
private theorem t2_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [F] t2 = true := rfl
private def h4 : HereWit := (HS (SW 3880 0 2 0 0 [0,1,2,3,5,4,6,7]))
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_2049 1 [T] h4 = true := rfl
private def h6 : HereWit := (DF 4)
private theorem h6_ok : checkHereWit certSigmaS10Tbl st_2049 1 [T,F] h6 = true := rfl
private def h8 : HereWit := (DF 2)
private theorem h8_ok : checkHereWit certSigmaS10Tbl st_2049 1 [T,F,F] h8 = true := rfl
private def t9 : ShortTree := PF
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T,F,F,F] t9 = true := rfl
private def h11 : HereWit := (DF 4)
private theorem h11_ok : checkHereWit certSigmaS10Tbl st_2049 1 [T,F,F,T] h11 = true := rfl
private def h13 : HereWit := (DF 2)
private theorem h13_ok : checkHereWit certSigmaS10Tbl st_2049 1 [T,F,F,T,F] h13 = true := rfl
private def t14 : ShortTree := (PL 2 1)
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T,F,F,T,F,F] t14 = true := rfl
private def t15 : ShortTree := (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T,F,F,T,F,T] t15 = true := rfl
private def t12 : ShortTree := SN (some h13) t14 t15
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T,F,F,T,F] t12 = true := checkShortTree_node_of h13_ok t14_ok t15_ok
private def t16 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T,F,F,T,T] t16 = true := rfl
private def t10 : ShortTree := SN (some h11) t12 t16
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T,F,F,T] t10 = true := checkShortTree_node_of h11_ok t12_ok t16_ok
private def t7 : ShortTree := SN (some h8) t9 t10
private theorem t7_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T,F,F] t7 = true := checkShortTree_node_of h8_ok t9_ok t10_ok
private def t17 : ShortTree := (PL 5 1)
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T,F,T] t17 = true := rfl
private def t5 : ShortTree := SN (some h6) t7 t17
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T,F] t5 = true := checkShortTree_node_of h6_ok t7_ok t17_ok
private def t18 : ShortTree := (PL 5 1)
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T,T] t18 = true := rfl
private def t3 : ShortTree := SN (some h4) t5 t18
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [T] t3 = true := checkShortTree_node_of h4_ok t5_ok t18_ok
private def t1 : ShortTree := SN none t2 t3
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_2049 1 T [] t1 = true := checkShortTree_node_of rfl t2_ok t3_ok
private theorem st_2049_ok : ∃ st mv, certSigmaS10Tbl.get 2049 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2049) (mv := MF 1 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t1) rfl (checkSigmaMove_freeze_of rfl rfl t1_ok)

private def sl2 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 1 T (LS (SW 2671 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 5 1)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2050 sl2 = true := rfl

private def st_2053 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def lst_2053 : SState := ⟨st_2053.frags, setBit4 st_2053.lmask 1⟩
private def d19_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2053 A0 0 F 2 d19_tl = true := rfl
private def d20 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])
private theorem d20_ok : checkDesubTree certSigmaS10Tbl lst_2053 (A0.setP 0 1) d20 = true := rfl
private def d19_l1 : List DesubTree := d20 :: d19_tl
private theorem d19_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2053 A0 0 F 1 d19_l1 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DR 0)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl lst_2053 (A0.setP 0 0) d21 = true := rfl
private def d19_l0 : List DesubTree := d21 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2053 A0 0 F 0 d19_l0 = true := checkDesubChildren_cons_of d21_ok d19_l1_ok
private def d19 : DesubTree := BP 0 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS10Tbl lst_2053 A0 d19 = true := checkDesubTree_branchP_of rfl d19_l0_ok
private def h24 : HereWit := (DF 2)
private theorem h24_ok : checkHereWit certSigmaS10Tbl st_2053 1 [F] h24 = true := rfl
private def t25 : ShortTree := (PL 2 1)
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [F,F] t25 = true := rfl
private def h27 : HereWit := (DF 4)
private theorem h27_ok : checkHereWit certSigmaS10Tbl st_2053 1 [F,T] h27 = true := rfl
private def t28 : ShortTree := (PL 6 2)
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [F,T,F] t28 = true := rfl
private def h30 : HereWit := (DF 4)
private theorem h30_ok : checkHereWit certSigmaS10Tbl st_2053 1 [F,T,T] h30 = true := rfl
private def h32 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))
private theorem h32_ok : checkHereWit certSigmaS10Tbl st_2053 1 [F,T,T,F] h32 = true := rfl
private def t33 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (PL 6 2) (PL 2 1)) (PL 2 1)))
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [F,T,T,F,F] t33 = true := rfl
private def t34 : ShortTree := PF
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [F,T,T,F,T] t34 = true := rfl
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [F,T,T,F] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t35 : ShortTree := PF
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [F,T,T,T] t35 = true := rfl
private def t29 : ShortTree := SN (some h30) t31 t35
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [F,T,T] t29 = true := checkShortTree_node_of h30_ok t31_ok t35_ok
private def t26 : ShortTree := SN (some h27) t28 t29
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [F,T] t26 = true := checkShortTree_node_of h27_ok t28_ok t29_ok
private def t23 : ShortTree := SN (some h24) t25 t26
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [F] t23 = true := checkShortTree_node_of h24_ok t25_ok t26_ok
private def t36 : ShortTree := (SN (some (DF 4)) (PL 4 0) (PL 6 2))
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [T] t36 = true := rfl
private def t22 : ShortTree := SN none t23 t36
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_2053 1 T [] t22 = true := checkShortTree_node_of rfl t23_ok t36_ok
private theorem st_2053_ok : ∃ st mv, certSigmaS10Tbl.get 2053 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2053) (mv := MF 1 T (LD d19) t22) rfl (checkSigmaMove_freeze_of rfl d19_ok t22_ok)

private def sl3 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2054 sl3 = true := rfl

private def st_2055 : SState := (SS [(SF [0] [] [T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F]),(SF [1,1] [[F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F] [T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def t37 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 5 1) (PL 6 2)) (PL 6 2)))
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_2055 1 T [] t37 = true := rfl
private theorem st_2055_ok : ∃ st mv, certSigmaS10Tbl.get 2055 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2055) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 0)])) t37) rfl (checkSigmaMove_freeze_of rfl rfl t37_ok)

private def sl4 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DR 0)])) (SN none (PL 5 1) (SN (some (DF 4)) (PL 4 0) (PL 6 2))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2056 sl4 = true := rfl

private def st_2057 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def t39 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t39_ok : checkShortTree certSigmaS10Tbl st_2057 1 T [F] t39 = true := rfl
private def t40 : ShortTree := (PL 4 0)
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_2057 1 T [T] t40 = true := rfl
private def t38 : ShortTree := SN none t39 t40
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_2057 1 T [] t38 = true := checkShortTree_node_of rfl t39_ok t40_ok
private theorem st_2057_ok : ∃ st mv, certSigmaS10Tbl.get 2057 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2057) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t38) rfl (checkSigmaMove_freeze_of rfl rfl t38_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2058 sl5 = true := rfl

private def st_2059 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def t41 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 6 2)) (PL 6 2)))
private theorem t41_ok : checkShortTree certSigmaS10Tbl st_2059 1 T [] t41 = true := rfl
private theorem st_2059_ok : ∃ st mv, certSigmaS10Tbl.get 2059 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2059) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 0)])) t41) rfl (checkSigmaMove_freeze_of rfl rfl t41_ok)

private def sl6 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (PL 4 0))) (PL 4 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2060 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 1 T (LS (SW 2672 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 5 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2061 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (PL 4 0))) (PL 4 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 2062 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 1 T (LS (SW 2673 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 6 2) (PL 5 1))) PF) PF))) (PL 5 1))) (PL 4 0)) (PL 4 0))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 2063 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (PL 5 1))) (PL 4 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 2064 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DG 1 0)]),(DR 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 6 2)) (PL 5 1))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 2065 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (PL 6 2))))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 2066 sl12 = true := rfl

private def st_2067 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 3)
private def h44 : HereWit := (DF 1)
private theorem h44_ok : checkHereWit certSigmaS10Tbl st_2067 2 [F] h44 = true := rfl
private def t45 : ShortTree := (PL 1 1)
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [F,F] t45 = true := rfl
private def h47 : HereWit := (DF 6)
private theorem h47_ok : checkHereWit certSigmaS10Tbl st_2067 2 [F,T] h47 = true := rfl
private def t48 : ShortTree := (PL 6 2)
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [F,T,F] t48 = true := rfl
private def h50_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F]] [] [F]),(SF [1] [] [F,T,T,F] [F,F,T,T,F]),(SF [3] [] [F,T,T,F] [T,F,T,T,F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,F,T,T,F]] [] [T])] 3)
private def d51_tl : List DesubTree := [(DR 5),(DR 3),(DR 5),(DR 3),(DR 3),(DR 5),(DR 5),(DR 3)]
private theorem d51_tl_ok : checkDesubChildren certSigmaS10Tbl h50_st A0 1 F 1 d51_tl = true := rfl
private def d52_tl : List DesubTree := [(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 1 0),(DG 0 0),(DR 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d52_tl_ok : checkDesubChildren certSigmaS10Tbl h50_st (A0.setP 1 0) 0 T 4 d52_tl = true := rfl
private def d53 : DesubTree := (BS 1 [(DG 4 0),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 1 0),(DG 0 0),(DR 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d53_ok : checkDesubTree certSigmaS10Tbl h50_st ((A0.setP 1 0).setS 0 3) d53 = true := rfl
private def d52_l3 : List DesubTree := d53 :: d52_tl
private theorem d52_l3_ok : checkDesubChildren certSigmaS10Tbl h50_st (A0.setP 1 0) 0 T 3 d52_l3 = true := checkDesubChildren_cons_of d53_ok d52_tl_ok
private def d54 : DesubTree := (DG 0 1)
private theorem d54_ok : checkDesubTree certSigmaS10Tbl h50_st ((A0.setP 1 0).setS 0 2) d54 = true := rfl
private def d52_l2 : List DesubTree := d54 :: d52_l3
private theorem d52_l2_ok : checkDesubChildren certSigmaS10Tbl h50_st (A0.setP 1 0) 0 T 2 d52_l2 = true := checkDesubChildren_cons_of d54_ok d52_l3_ok
private def d55 : DesubTree := (DG 0 1)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl h50_st ((A0.setP 1 0).setS 0 1) d55 = true := rfl
private def d52_l1 : List DesubTree := d55 :: d52_l2
private theorem d52_l1_ok : checkDesubChildren certSigmaS10Tbl h50_st (A0.setP 1 0) 0 T 1 d52_l1 = true := checkDesubChildren_cons_of d55_ok d52_l2_ok
private def d56 : DesubTree := (DG 0 1)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl h50_st ((A0.setP 1 0).setS 0 0) d56 = true := rfl
private def d52_l0 : List DesubTree := d56 :: d52_l1
private theorem d52_l0_ok : checkDesubChildren certSigmaS10Tbl h50_st (A0.setP 1 0) 0 T 0 d52_l0 = true := checkDesubChildren_cons_of d56_ok d52_l1_ok
private def d52 : DesubTree := BS 0 d52_l0
private theorem d52_ok : checkDesubTree certSigmaS10Tbl h50_st (A0.setP 1 0) d52 = true := checkDesubTree_branchS_of rfl d52_l0_ok
private def d51_l0 : List DesubTree := d52 :: d51_tl
private theorem d51_l0_ok : checkDesubChildren certSigmaS10Tbl h50_st A0 1 F 0 d51_l0 = true := checkDesubChildren_cons_of d52_ok d51_tl_ok
private def d51 : DesubTree := BP 1 d51_l0
private theorem d51_ok : checkDesubTree certSigmaS10Tbl h50_st A0 d51 = true := checkDesubTree_branchP_of rfl d51_l0_ok
private def h50 : HereWit := HD d51
private theorem h50_ok : checkHereWit certSigmaS10Tbl st_2067 2 [F,T,T] h50 = true := checkHereWit_deadDesub_of (st' := h50_st) rfl d51_ok
private def h58_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [3] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,F,T,T,F,F]] [] [T])] 3)
private def d59_tl : List DesubTree := [(DR 5),(DR 3),(DR 5),(DR 3),(DR 3),(DR 5),(DR 5),(DR 3)]
private theorem d59_tl_ok : checkDesubChildren certSigmaS10Tbl h58_st A0 1 F 1 d59_tl = true := rfl
private def d60_tl : List DesubTree := [(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 1 0),(DR 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d60_tl_ok : checkDesubChildren certSigmaS10Tbl h58_st (A0.setP 1 0) 0 T 4 d60_tl = true := rfl
private def d61 : DesubTree := (BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 1 0),(DR 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d61_ok : checkDesubTree certSigmaS10Tbl h58_st ((A0.setP 1 0).setS 0 3) d61 = true := rfl
private def d60_l3 : List DesubTree := d61 :: d60_tl
private theorem d60_l3_ok : checkDesubChildren certSigmaS10Tbl h58_st (A0.setP 1 0) 0 T 3 d60_l3 = true := checkDesubChildren_cons_of d61_ok d60_tl_ok
private def d62 : DesubTree := (DG 0 1)
private theorem d62_ok : checkDesubTree certSigmaS10Tbl h58_st ((A0.setP 1 0).setS 0 2) d62 = true := rfl
private def d60_l2 : List DesubTree := d62 :: d60_l3
private theorem d60_l2_ok : checkDesubChildren certSigmaS10Tbl h58_st (A0.setP 1 0) 0 T 2 d60_l2 = true := checkDesubChildren_cons_of d62_ok d60_l3_ok
private def d63 : DesubTree := (DG 0 1)
private theorem d63_ok : checkDesubTree certSigmaS10Tbl h58_st ((A0.setP 1 0).setS 0 1) d63 = true := rfl
private def d60_l1 : List DesubTree := d63 :: d60_l2
private theorem d60_l1_ok : checkDesubChildren certSigmaS10Tbl h58_st (A0.setP 1 0) 0 T 1 d60_l1 = true := checkDesubChildren_cons_of d63_ok d60_l2_ok
private def d64 : DesubTree := (DG 0 1)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl h58_st ((A0.setP 1 0).setS 0 0) d64 = true := rfl
private def d60_l0 : List DesubTree := d64 :: d60_l1
private theorem d60_l0_ok : checkDesubChildren certSigmaS10Tbl h58_st (A0.setP 1 0) 0 T 0 d60_l0 = true := checkDesubChildren_cons_of d64_ok d60_l1_ok
private def d60 : DesubTree := BS 0 d60_l0
private theorem d60_ok : checkDesubTree certSigmaS10Tbl h58_st (A0.setP 1 0) d60 = true := checkDesubTree_branchS_of rfl d60_l0_ok
private def d59_l0 : List DesubTree := d60 :: d59_tl
private theorem d59_l0_ok : checkDesubChildren certSigmaS10Tbl h58_st A0 1 F 0 d59_l0 = true := checkDesubChildren_cons_of d60_ok d59_tl_ok
private def d59 : DesubTree := BP 1 d59_l0
private theorem d59_ok : checkDesubTree certSigmaS10Tbl h58_st A0 d59 = true := checkDesubTree_branchP_of rfl d59_l0_ok
private def h58 : HereWit := HD d59
private theorem h58_ok : checkHereWit certSigmaS10Tbl st_2067 2 [F,T,T,F] h58 = true := checkHereWit_deadDesub_of (st' := h58_st) rfl d59_ok
private def t65 : ShortTree := (SN (some (DF 1)) PF (SN (some (HS (SW 2675 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (SN (some (DF 6)) (PL 6 2) (PL 1 1)) (PL 1 1)))
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [F,T,T,F,F] t65 = true := rfl
private def t66 : ShortTree := PF
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [F,T,T,F,T] t66 = true := rfl
private def t57 : ShortTree := SN (some h58) t65 t66
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [F,T,T,F] t57 = true := checkShortTree_node_of h58_ok t65_ok t66_ok
private def t67 : ShortTree := PF
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [F,T,T,T] t67 = true := rfl
private def t49 : ShortTree := SN (some h50) t57 t67
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [F,T,T] t49 = true := checkShortTree_node_of h50_ok t57_ok t67_ok
private def t46 : ShortTree := SN (some h47) t48 t49
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [F,T] t46 = true := checkShortTree_node_of h47_ok t48_ok t49_ok
private def t43 : ShortTree := SN (some h44) t45 t46
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [F] t43 = true := checkShortTree_node_of h44_ok t45_ok t46_ok
private def h69 : HereWit := (HS (SW 3740 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))
private theorem h69_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T] h69 = true := rfl
private def h71_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F]),(SF [3] [] [T,F,F] [T,T,F,F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F]] [] [T])] 3)
private def d72_tl : List DesubTree := [(DR 3),(DR 3),(DR 5),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 0 0),(DG 1 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 1 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]
private theorem d72_tl_ok : checkDesubChildren certSigmaS10Tbl h71_st A0 1 F 4 d72_tl = true := rfl
private def d73 : DesubTree := (DR 5)
private theorem d73_ok : checkDesubTree certSigmaS10Tbl h71_st (A0.setP 1 3) d73 = true := rfl
private def d72_l3 : List DesubTree := d73 :: d72_tl
private theorem d72_l3_ok : checkDesubChildren certSigmaS10Tbl h71_st A0 1 F 3 d72_l3 = true := checkDesubChildren_cons_of d73_ok d72_tl_ok
private def d74 : DesubTree := (DR 3)
private theorem d74_ok : checkDesubTree certSigmaS10Tbl h71_st (A0.setP 1 2) d74 = true := rfl
private def d72_l2 : List DesubTree := d74 :: d72_l3
private theorem d72_l2_ok : checkDesubChildren certSigmaS10Tbl h71_st A0 1 F 2 d72_l2 = true := checkDesubChildren_cons_of d74_ok d72_l3_ok
private def d75 : DesubTree := (DR 5)
private theorem d75_ok : checkDesubTree certSigmaS10Tbl h71_st (A0.setP 1 1) d75 = true := rfl
private def d72_l1 : List DesubTree := d75 :: d72_l2
private theorem d72_l1_ok : checkDesubChildren certSigmaS10Tbl h71_st A0 1 F 1 d72_l1 = true := checkDesubChildren_cons_of d75_ok d72_l2_ok
private def d76 : DesubTree := (DR 5)
private theorem d76_ok : checkDesubTree certSigmaS10Tbl h71_st (A0.setP 1 0) d76 = true := rfl
private def d72_l0 : List DesubTree := d76 :: d72_l1
private theorem d72_l0_ok : checkDesubChildren certSigmaS10Tbl h71_st A0 1 F 0 d72_l0 = true := checkDesubChildren_cons_of d76_ok d72_l1_ok
private def d72 : DesubTree := BP 1 d72_l0
private theorem d72_ok : checkDesubTree certSigmaS10Tbl h71_st A0 d72 = true := checkDesubTree_branchP_of rfl d72_l0_ok
private def h71 : HereWit := HD d72
private theorem h71_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F] h71 = true := checkHereWit_deadDesub_of (st' := h71_st) rfl d72_ok
private def h78 : HereWit := (DF 1)
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F] h78 = true := rfl
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,F] t79 = true := rfl
private def h81 : HereWit := (HD (BP 1 [(DR 5),(DR 5),(DR 3),(DR 5),(DR 3),(DR 3),(DR 5),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h81_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T] h81 = true := rfl
private def h83 : HereWit := (DF 1)
private theorem h83_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,F] h83 = true := rfl
private def t84 : ShortTree := (PL 1 1)
private theorem t84_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,F] t84 = true := rfl
private def h86 : HereWit := (DF 1)
private theorem h86_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,F,T] h86 = true := rfl
private def t87 : ShortTree := PF
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,F] t87 = true := rfl
private def h89_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [3] [] [T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,F,T,T,F]] [] [T])] 3)
private def d90_tl : List DesubTree := [(DR 3),(DR 3),(DR 5),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]
private theorem d90_tl_ok : checkDesubChildren certSigmaS10Tbl h89_st A0 1 F 4 d90_tl = true := rfl
private def d91 : DesubTree := (DR 5)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl h89_st (A0.setP 1 3) d91 = true := rfl
private def d90_l3 : List DesubTree := d91 :: d90_tl
private theorem d90_l3_ok : checkDesubChildren certSigmaS10Tbl h89_st A0 1 F 3 d90_l3 = true := checkDesubChildren_cons_of d91_ok d90_tl_ok
private def d92 : DesubTree := (DR 3)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl h89_st (A0.setP 1 2) d92 = true := rfl
private def d90_l2 : List DesubTree := d92 :: d90_l3
private theorem d90_l2_ok : checkDesubChildren certSigmaS10Tbl h89_st A0 1 F 2 d90_l2 = true := checkDesubChildren_cons_of d92_ok d90_l3_ok
private def d93 : DesubTree := (DR 5)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl h89_st (A0.setP 1 1) d93 = true := rfl
private def d90_l1 : List DesubTree := d93 :: d90_l2
private theorem d90_l1_ok : checkDesubChildren certSigmaS10Tbl h89_st A0 1 F 1 d90_l1 = true := checkDesubChildren_cons_of d93_ok d90_l2_ok
private def d94 : DesubTree := (DR 5)
private theorem d94_ok : checkDesubTree certSigmaS10Tbl h89_st (A0.setP 1 0) d94 = true := rfl
private def d90_l0 : List DesubTree := d94 :: d90_l1
private theorem d90_l0_ok : checkDesubChildren certSigmaS10Tbl h89_st A0 1 F 0 d90_l0 = true := checkDesubChildren_cons_of d94_ok d90_l1_ok
private def d90 : DesubTree := BP 1 d90_l0
private theorem d90_ok : checkDesubTree certSigmaS10Tbl h89_st A0 d90 = true := checkDesubTree_branchP_of rfl d90_l0_ok
private def h89 : HereWit := HD d90
private theorem h89_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,F,T,T] h89 = true := checkHereWit_deadDesub_of (st' := h89_st) rfl d90_ok
private def h96_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [3] [] [T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,F,T,T,F,F]] [] [T])] 3)
private def d97_tl : List DesubTree := [(DR 3),(DR 3),(DR 5),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 0 0),(DG 1 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DG 4 0),(BP 0 [(DG 0 0),(DG 1 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]
private theorem d97_tl_ok : checkDesubChildren certSigmaS10Tbl h96_st A0 1 F 4 d97_tl = true := rfl
private def d98 : DesubTree := (DR 5)
private theorem d98_ok : checkDesubTree certSigmaS10Tbl h96_st (A0.setP 1 3) d98 = true := rfl
private def d97_l3 : List DesubTree := d98 :: d97_tl
private theorem d97_l3_ok : checkDesubChildren certSigmaS10Tbl h96_st A0 1 F 3 d97_l3 = true := checkDesubChildren_cons_of d98_ok d97_tl_ok
private def d99 : DesubTree := (DR 3)
private theorem d99_ok : checkDesubTree certSigmaS10Tbl h96_st (A0.setP 1 2) d99 = true := rfl
private def d97_l2 : List DesubTree := d99 :: d97_l3
private theorem d97_l2_ok : checkDesubChildren certSigmaS10Tbl h96_st A0 1 F 2 d97_l2 = true := checkDesubChildren_cons_of d99_ok d97_l3_ok
private def d100 : DesubTree := (DR 5)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl h96_st (A0.setP 1 1) d100 = true := rfl
private def d97_l1 : List DesubTree := d100 :: d97_l2
private theorem d97_l1_ok : checkDesubChildren certSigmaS10Tbl h96_st A0 1 F 1 d97_l1 = true := checkDesubChildren_cons_of d100_ok d97_l2_ok
private def d101 : DesubTree := (DR 5)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl h96_st (A0.setP 1 0) d101 = true := rfl
private def d97_l0 : List DesubTree := d101 :: d97_l1
private theorem d97_l0_ok : checkDesubChildren certSigmaS10Tbl h96_st A0 1 F 0 d97_l0 = true := checkDesubChildren_cons_of d101_ok d97_l1_ok
private def d97 : DesubTree := BP 1 d97_l0
private theorem d97_ok : checkDesubTree certSigmaS10Tbl h96_st A0 d97 = true := checkDesubTree_branchP_of rfl d97_l0_ok
private def h96 : HereWit := HD d97
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,F,T,T,F] h96 = true := checkHereWit_deadDesub_of (st' := h96_st) rfl d97_ok
private def h103 : HereWit := (DF 1)
private theorem h103_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,F,T,T,F,F] h103 = true := rfl
private def t104 : ShortTree := PF
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T,F,F,F] t104 = true := rfl
private def h106 : HereWit := (DF 6)
private theorem h106_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,F,T,T,F,F,T] h106 = true := rfl
private def t107 : ShortTree := (PL 6 2)
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T,F,F,T,F] t107 = true := rfl
private def h109 : HereWit := (HD (BS 1 [(DL 5),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0),(DR 0)]),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]))
private theorem h109_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,F,T,T,F,F,T,T] h109 = true := rfl
private def t110 : ShortTree := (SL (HS (SW 2676 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])))
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T,F,F,T,T,F] t110 = true := rfl
private def t111 : ShortTree := PF
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T,F,F,T,T,T] t111 = true := rfl
private def t108 : ShortTree := SN (some h109) t110 t111
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T,F,F,T,T] t108 = true := checkShortTree_node_of h109_ok t110_ok t111_ok
private def t105 : ShortTree := SN (some h106) t107 t108
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T,F,F,T] t105 = true := checkShortTree_node_of h106_ok t107_ok t108_ok
private def t102 : ShortTree := SN (some h103) t104 t105
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T,F,F] t102 = true := checkShortTree_node_of h103_ok t104_ok t105_ok
private def t112 : ShortTree := PF
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T,F,T] t112 = true := rfl
private def t95 : ShortTree := SN (some h96) t102 t112
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T,F] t95 = true := checkShortTree_node_of h96_ok t102_ok t112_ok
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T,T] t113 = true := rfl
private def t88 : ShortTree := SN (some h89) t95 t113
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T,T] t88 = true := checkShortTree_node_of h89_ok t95_ok t113_ok
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F,T] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t82 : ShortTree := SN (some h83) t84 t85
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,F] t82 = true := checkShortTree_node_of h83_ok t84_ok t85_ok
private def h115 : HereWit := (HD (BS 1 [(DL 5),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0),(DR 0)]),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]))
private theorem h115_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,T] h115 = true := rfl
private def h117 : HereWit := (HS (SW 2677 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))
private theorem h117_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,T,F] h117 = true := rfl
private def h119 : HereWit := (DF 1)
private theorem h119_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,T,F,F] h119 = true := rfl
private def t120 : ShortTree := PF
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F,F] t120 = true := rfl
private def h122 : HereWit := (HD (BP 1 [(DR 5),(DR 5),(DR 3),(DR 5),(DR 3),(DR 3),(DR 5),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 0 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h122_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,T,F,F,T] h122 = true := rfl
private def h124 : HereWit := (HD (BP 1 [(DR 5),(DR 5),(DR 3),(DR 5),(DR 3),(DR 3),(DR 5),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 0 0),(DG 1 0),(DR 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]))
private theorem h124_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,T,F,F,T,F] h124 = true := rfl
private def h126 : HereWit := (DF 1)
private theorem h126_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,T,F,F,T,F,F] h126 = true := rfl
private def t127 : ShortTree := PF
private theorem t127_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F,T,F,F,F] t127 = true := rfl
private def h129 : HereWit := (HD (BS 1 [(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(BP 0 [(DG 0 0),(DG 0 0),(DR 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DR 0)]),(DL 5)]))
private theorem h129_ok : checkHereWit certSigmaS10Tbl st_2067 2 [T,F,F,T,T,F,F,T,F,F,T] h129 = true := rfl
private def t130 : ShortTree := (SL (DF 1))
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F,T,F,F,T,F] t130 = true := rfl
private def t131 : ShortTree := (PL 1 1)
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F,T,F,F,T,T] t131 = true := rfl
private def t128 : ShortTree := SN (some h129) t130 t131
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F,T,F,F,T] t128 = true := checkShortTree_node_of h129_ok t130_ok t131_ok
private def t125 : ShortTree := SN (some h126) t127 t128
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F,T,F,F] t125 = true := checkShortTree_node_of h126_ok t127_ok t128_ok
private def t132 : ShortTree := PF
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F,T,F,T] t132 = true := rfl
private def t123 : ShortTree := SN (some h124) t125 t132
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F,T,F] t123 = true := checkShortTree_node_of h124_ok t125_ok t132_ok
private def t133 : ShortTree := PF
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F,T,T] t133 = true := rfl
private def t121 : ShortTree := SN (some h122) t123 t133
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F,T] t121 = true := checkShortTree_node_of h122_ok t123_ok t133_ok
private def t118 : ShortTree := SN (some h119) t120 t121
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,F] t118 = true := checkShortTree_node_of h119_ok t120_ok t121_ok
private def t134 : ShortTree := PF
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F,T] t134 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t134
private theorem t116_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,F] t116 = true := checkShortTree_node_of h117_ok t118_ok t134_ok
private def t135 : ShortTree := PF
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T,T] t135 = true := rfl
private def t114 : ShortTree := SN (some h115) t116 t135
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T,T] t114 = true := checkShortTree_node_of h115_ok t116_ok t135_ok
private def t80 : ShortTree := SN (some h81) t82 t114
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F,T] t80 = true := checkShortTree_node_of h81_ok t82_ok t114_ok
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t136 : ShortTree := (PL 6 2)
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F,T] t136 = true := rfl
private def t70 : ShortTree := SN (some h71) t77 t136
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,F] t70 = true := checkShortTree_node_of h71_ok t77_ok t136_ok
private def t137 : ShortTree := (PL 6 2)
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T,T] t137 = true := rfl
private def t68 : ShortTree := SN (some h69) t70 t137
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [T] t68 = true := checkShortTree_node_of h69_ok t70_ok t137_ok
private def t42 : ShortTree := SN none t43 t68
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_2067 2 T [] t42 = true := checkShortTree_node_of rfl t43_ok t68_ok
private theorem st_2067_ok : ∃ st mv, certSigmaS10Tbl.get 2067 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2067) (mv := MF 2 T (LS (SW 2674 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t42) rfl (checkSigmaMove_freeze_of rfl rfl t42_ok)

private def sl13 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 6)) (PL 6 2) (PL 5 1))) (PL 4 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 2068 sl13 = true := rfl

private def st_2069 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F]] [] [T])] 1)
private def t139 : ShortTree := (PL 4 0)
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [F] t139 = true := rfl
private def h141 : HereWit := (HS (SW 3883 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h141_ok : checkHereWit certSigmaS10Tbl st_2069 1 [T] h141 = true := rfl
private def h143 : HereWit := (DF 4)
private theorem h143_ok : checkHereWit certSigmaS10Tbl st_2069 1 [T,F] h143 = true := rfl
private def h145 : HereWit := (DF 2)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_2069 1 [T,F,F] h145 = true := rfl
private def t146 : ShortTree := PF
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T,F,F,F] t146 = true := rfl
private def h148 : HereWit := (DF 4)
private theorem h148_ok : checkHereWit certSigmaS10Tbl st_2069 1 [T,F,F,T] h148 = true := rfl
private def h150 : HereWit := (DF 2)
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_2069 1 [T,F,F,T,F] h150 = true := rfl
private def t151 : ShortTree := (PL 2 1)
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T,F,F,T,F,F] t151 = true := rfl
private def t152 : ShortTree := (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF))
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T,F,F,T,F,T] t152 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t152
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T,F,F,T,F] t149 = true := checkShortTree_node_of h150_ok t151_ok t152_ok
private def t153 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T,F,F,T,T] t153 = true := rfl
private def t147 : ShortTree := SN (some h148) t149 t153
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T,F,F,T] t147 = true := checkShortTree_node_of h148_ok t149_ok t153_ok
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T,F,F] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t154 : ShortTree := (PL 5 1)
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T,F,T] t154 = true := rfl
private def t142 : ShortTree := SN (some h143) t144 t154
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T,F] t142 = true := checkShortTree_node_of h143_ok t144_ok t154_ok
private def t155 : ShortTree := (PL 5 1)
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T,T] t155 = true := rfl
private def t140 : ShortTree := SN (some h141) t142 t155
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [T] t140 = true := checkShortTree_node_of h141_ok t142_ok t155_ok
private def t138 : ShortTree := SN none t139 t140
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_2069 1 T [] t138 = true := checkShortTree_node_of rfl t139_ok t140_ok
private theorem st_2069_ok : ∃ st mv, certSigmaS10Tbl.get 2069 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2069) (mv := MF 1 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t138) rfl (checkSigmaMove_freeze_of rfl rfl t138_ok)

private def sl14 : List SigmaMove := [
  (MF 1 T (LS (SW 2678 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 5 1)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 2070 sl14 = true := rfl

private def st_2071 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_2071 : SState := ⟨st_2071.frags, setBit4 st_2071.lmask 1⟩
private def d156_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]
private theorem d156_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2071 A0 0 F 2 d156_tl = true := rfl
private def d157 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])
private theorem d157_ok : checkDesubTree certSigmaS10Tbl lst_2071 (A0.setP 0 1) d157 = true := rfl
private def d156_l1 : List DesubTree := d157 :: d156_tl
private theorem d156_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2071 A0 0 F 1 d156_l1 = true := checkDesubChildren_cons_of d157_ok d156_tl_ok
private def d158 : DesubTree := (DR 0)
private theorem d158_ok : checkDesubTree certSigmaS10Tbl lst_2071 (A0.setP 0 0) d158 = true := rfl
private def d156_l0 : List DesubTree := d158 :: d156_l1
private theorem d156_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2071 A0 0 F 0 d156_l0 = true := checkDesubChildren_cons_of d158_ok d156_l1_ok
private def d156 : DesubTree := BP 0 d156_l0
private theorem d156_ok : checkDesubTree certSigmaS10Tbl lst_2071 A0 d156 = true := checkDesubTree_branchP_of rfl d156_l0_ok
private def h161 : HereWit := (DF 2)
private theorem h161_ok : checkHereWit certSigmaS10Tbl st_2071 1 [F] h161 = true := rfl
private def t162 : ShortTree := (PL 2 1)
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [F,F] t162 = true := rfl
private def h164 : HereWit := (DF 4)
private theorem h164_ok : checkHereWit certSigmaS10Tbl st_2071 1 [F,T] h164 = true := rfl
private def t165 : ShortTree := (PL 6 2)
private theorem t165_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [F,T,F] t165 = true := rfl
private def h167 : HereWit := (DF 4)
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_2071 1 [F,T,T] h167 = true := rfl
private def h169 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))
private theorem h169_ok : checkHereWit certSigmaS10Tbl st_2071 1 [F,T,T,F] h169 = true := rfl
private def t170 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (PL 6 2) (PL 2 1)) (PL 2 1)))
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [F,T,T,F,F] t170 = true := rfl
private def t171 : ShortTree := PF
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [F,T,T,F,T] t171 = true := rfl
private def t168 : ShortTree := SN (some h169) t170 t171
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [F,T,T,F] t168 = true := checkShortTree_node_of h169_ok t170_ok t171_ok
private def t172 : ShortTree := PF
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [F,T,T,T] t172 = true := rfl
private def t166 : ShortTree := SN (some h167) t168 t172
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [F,T,T] t166 = true := checkShortTree_node_of h167_ok t168_ok t172_ok
private def t163 : ShortTree := SN (some h164) t165 t166
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [F,T] t163 = true := checkShortTree_node_of h164_ok t165_ok t166_ok
private def t160 : ShortTree := SN (some h161) t162 t163
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [F] t160 = true := checkShortTree_node_of h161_ok t162_ok t163_ok
private def t173 : ShortTree := (SN (some (DF 4)) (PL 4 0) (PL 6 2))
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [T] t173 = true := rfl
private def t159 : ShortTree := SN none t160 t173
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2071 1 T [] t159 = true := checkShortTree_node_of rfl t160_ok t173_ok
private theorem st_2071_ok : ∃ st mv, certSigmaS10Tbl.get 2071 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2071) (mv := MF 1 T (LD d156) t159) rfl (checkSigmaMove_freeze_of rfl d156_ok t159_ok)

private def st_2072 : SState := (SS [(SF [0] [] [T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F]),(SF [1,1] [[F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F]] [] [T])] 1)
private def t174 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 5 1) (PL 6 2)) (PL 6 2)))
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_2072 1 T [] t174 = true := rfl
private theorem st_2072_ok : ∃ st mv, certSigmaS10Tbl.get 2072 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2072) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 0)])) t174) rfl (checkSigmaMove_freeze_of rfl rfl t174_ok)

private def sl15 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DR 0)])) (SN none (PL 5 1) (SN (some (DF 4)) (PL 4 0) (PL 6 2))))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 2073 sl15 = true := rfl

private def st_2074 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F]] [] [T])] 1)
private def t176 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_2074 1 T [F] t176 = true := rfl
private def t177 : ShortTree := (PL 4 0)
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_2074 1 T [T] t177 = true := rfl
private def t175 : ShortTree := SN none t176 t177
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_2074 1 T [] t175 = true := checkShortTree_node_of rfl t176_ok t177_ok
private theorem st_2074_ok : ∃ st mv, certSigmaS10Tbl.get 2074 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2074) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t175) rfl (checkSigmaMove_freeze_of rfl rfl t175_ok)

private def st_2075 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F]] [] [T])] 1)
private def t178 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 6 2)) (PL 6 2)))
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_2075 1 T [] t178 = true := rfl
private theorem st_2075_ok : ∃ st mv, certSigmaS10Tbl.get 2075 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2075) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 0)])) t178) rfl (checkSigmaMove_freeze_of rfl rfl t178_ok)

private def sl16 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (PL 4 0))) (PL 4 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 2076 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 1 T (LS (SW 2679 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 5 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 2077 sl17 = true := rfl

private def sl18 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (PL 4 0))) (PL 4 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 2078 sl18 = true := rfl

private def sl19 : List SigmaMove := [
  (MF 1 T (LS (SW 2680 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 6 2) (PL 5 1))) PF) PF))) (PL 5 1))) (PL 4 0)) (PL 4 0))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 2079 sl19 = true := rfl

private def sl20 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (PL 5 1))) (PL 4 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 2080 sl20 = true := rfl

private def sl21 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DG 1 0)]),(DR 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 6 2)) (PL 5 1))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 2081 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (PL 6 2))))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 2082 sl22 = true := rfl

private def st_2083 : SState := (SS [(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F] [T,F,T,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F]] [] [T])] 1)
private def lst_2083 : SState := ⟨st_2083.frags, setBit4 st_2083.lmask 1⟩
private def d179_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d179_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2083 A0 0 F 1 d179_tl = true := rfl
private def d180_tl : List DesubTree := [(DG 2 0),(BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d180_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2083 (A0.setP 0 0) 1 T 4 d180_tl = true := rfl
private def d181 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])
private theorem d181_ok : checkDesubTree certSigmaS10Tbl lst_2083 ((A0.setP 0 0).setS 1 3) d181 = true := rfl
private def d180_l3 : List DesubTree := d181 :: d180_tl
private theorem d180_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2083 (A0.setP 0 0) 1 T 3 d180_l3 = true := checkDesubChildren_cons_of d181_ok d180_tl_ok
private def d182 : DesubTree := (DG 2 0)
private theorem d182_ok : checkDesubTree certSigmaS10Tbl lst_2083 ((A0.setP 0 0).setS 1 2) d182 = true := rfl
private def d180_l2 : List DesubTree := d182 :: d180_l3
private theorem d180_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2083 (A0.setP 0 0) 1 T 2 d180_l2 = true := checkDesubChildren_cons_of d182_ok d180_l3_ok
private def d183 : DesubTree := (DG 2 0)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl lst_2083 ((A0.setP 0 0).setS 1 1) d183 = true := rfl
private def d180_l1 : List DesubTree := d183 :: d180_l2
private theorem d180_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2083 (A0.setP 0 0) 1 T 1 d180_l1 = true := checkDesubChildren_cons_of d183_ok d180_l2_ok
private def d184 : DesubTree := (DG 2 0)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl lst_2083 ((A0.setP 0 0).setS 1 0) d184 = true := rfl
private def d180_l0 : List DesubTree := d184 :: d180_l1
private theorem d180_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2083 (A0.setP 0 0) 1 T 0 d180_l0 = true := checkDesubChildren_cons_of d184_ok d180_l1_ok
private def d180 : DesubTree := BS 1 d180_l0
private theorem d180_ok : checkDesubTree certSigmaS10Tbl lst_2083 (A0.setP 0 0) d180 = true := checkDesubTree_branchS_of rfl d180_l0_ok
private def d179_l0 : List DesubTree := d180 :: d179_tl
private theorem d179_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2083 A0 0 F 0 d179_l0 = true := checkDesubChildren_cons_of d180_ok d179_tl_ok
private def d179 : DesubTree := BP 0 d179_l0
private theorem d179_ok : checkDesubTree certSigmaS10Tbl lst_2083 A0 d179 = true := checkDesubTree_branchP_of rfl d179_l0_ok
private def t186 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 5)) (PL 5 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) (PL 5 2) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_2083 1 T [F] t186 = true := rfl
private def t187 : ShortTree := (PL 3 0)
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_2083 1 T [T] t187 = true := rfl
private def t185 : ShortTree := SN none t186 t187
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_2083 1 T [] t185 = true := checkShortTree_node_of rfl t186_ok t187_ok
private theorem st_2083_ok : ∃ st mv, certSigmaS10Tbl.get 2083 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2083) (mv := MF 1 T (LD d179) t185) rfl (checkSigmaMove_freeze_of rfl d179_ok t185_ok)

private def st_2084 : SState := (SS [(SF [0] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F]] [] [F])] 1)
private def t189 : ShortTree := (PL 4 0)
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [F] t189 = true := rfl
private def h191 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h191_ok : checkHereWit certSigmaS10Tbl st_2084 1 [T] h191 = true := rfl
private def h193 : HereWit := (DF 4)
private theorem h193_ok : checkHereWit certSigmaS10Tbl st_2084 1 [T,F] h193 = true := rfl
private def h195 : HereWit := (DF 2)
private theorem h195_ok : checkHereWit certSigmaS10Tbl st_2084 1 [T,F,F] h195 = true := rfl
private def t196 : ShortTree := PF
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [T,F,F,F] t196 = true := rfl
private def h198 : HereWit := (DF 4)
private theorem h198_ok : checkHereWit certSigmaS10Tbl st_2084 1 [T,F,F,T] h198 = true := rfl
private def t199 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [T,F,F,T,F] t199 = true := rfl
private def t200 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [T,F,F,T,T] t200 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t200
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [T,F,F,T] t197 = true := checkShortTree_node_of h198_ok t199_ok t200_ok
private def t194 : ShortTree := SN (some h195) t196 t197
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [T,F,F] t194 = true := checkShortTree_node_of h195_ok t196_ok t197_ok
private def t201 : ShortTree := (PL 2 1)
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [T,F,T] t201 = true := rfl
private def t192 : ShortTree := SN (some h193) t194 t201
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [T,F] t192 = true := checkShortTree_node_of h193_ok t194_ok t201_ok
private def t202 : ShortTree := (PL 2 1)
private theorem t202_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [T,T] t202 = true := rfl
private def t190 : ShortTree := SN (some h191) t192 t202
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [T] t190 = true := checkShortTree_node_of h191_ok t192_ok t202_ok
private def t188 : ShortTree := SN none t189 t190
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_2084 1 T [] t188 = true := checkShortTree_node_of rfl t189_ok t190_ok
private theorem st_2084_ok : ∃ st mv, certSigmaS10Tbl.get 2084 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2084) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t188) rfl (checkSigmaMove_freeze_of rfl rfl t188_ok)

private def sl23 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 1 T (LS (SW 2681 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 3)) (PL 5 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 5 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 3)) (PL 3 0) (PL 5 2))))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 2085 sl23 = true := rfl

private def st_2087 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def t203 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 3)) (PL 5 2) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 3),(DL 3),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 5)) (PL 5 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 3)) (PL 3 0) (PL 5 2)))
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_2087 1 T [] t203 = true := rfl
private theorem st_2087_ok : ∃ st mv, certSigmaS10Tbl.get 2087 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2087) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DL 3)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t203) rfl (checkSigmaMove_freeze_of rfl rfl t203_ok)

private def sl24 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 2088 sl24 = true := rfl

private def st_2089 : SState := (SS [(SF [0] [] [T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F] [T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F]] [] [T])] 1)
private def lst_2089 : SState := ⟨st_2089.frags, setBit4 st_2089.lmask 1⟩
private def d204_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]
private theorem d204_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2089 A0 0 F 4 d204_tl = true := rfl
private def d205 : DesubTree := (DR 0)
private theorem d205_ok : checkDesubTree certSigmaS10Tbl lst_2089 (A0.setP 0 3) d205 = true := rfl
private def d204_l3 : List DesubTree := d205 :: d204_tl
private theorem d204_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2089 A0 0 F 3 d204_l3 = true := checkDesubChildren_cons_of d205_ok d204_tl_ok
private def d206 : DesubTree := (DR 0)
private theorem d206_ok : checkDesubTree certSigmaS10Tbl lst_2089 (A0.setP 0 2) d206 = true := rfl
private def d204_l2 : List DesubTree := d206 :: d204_l3
private theorem d204_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2089 A0 0 F 2 d204_l2 = true := checkDesubChildren_cons_of d206_ok d204_l3_ok
private def d207 : DesubTree := (DR 0)
private theorem d207_ok : checkDesubTree certSigmaS10Tbl lst_2089 (A0.setP 0 1) d207 = true := rfl
private def d204_l1 : List DesubTree := d207 :: d204_l2
private theorem d204_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2089 A0 0 F 1 d204_l1 = true := checkDesubChildren_cons_of d207_ok d204_l2_ok
private def d208 : DesubTree := (DR 0)
private theorem d208_ok : checkDesubTree certSigmaS10Tbl lst_2089 (A0.setP 0 0) d208 = true := rfl
private def d204_l0 : List DesubTree := d208 :: d204_l1
private theorem d204_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2089 A0 0 F 0 d204_l0 = true := checkDesubChildren_cons_of d208_ok d204_l1_ok
private def d204 : DesubTree := BP 0 d204_l0
private theorem d204_ok : checkDesubTree certSigmaS10Tbl lst_2089 A0 d204 = true := checkDesubTree_branchP_of rfl d204_l0_ok
private def h211 : HereWit := (DF 2)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_2089 1 [F] h211 = true := rfl
private def t212 : ShortTree := (PR 2 2)
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [F,F] t212 = true := rfl
private def h214 : HereWit := (DF 3)
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_2089 1 [T,F] h214 = true := rfl
private def t215 : ShortTree := (PR 3 0)
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [F,T,F] t215 = true := rfl
private def h217 : HereWit := (DF 5)
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_2089 1 [T,T,F] h217 = true := rfl
private def h219 : HereWit := (DF 3)
private theorem h219_ok : checkHereWit certSigmaS10Tbl st_2089 1 [F,T,T,F] h219 = true := rfl
private def h221 : HereWit := (DF 2)
private theorem h221_ok : checkHereWit certSigmaS10Tbl st_2089 1 [F,F,T,T,F] h221 = true := rfl
private def t222 : ShortTree := PF
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [F,F,F,T,T,F] t222 = true := rfl
private def h224 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 3),(DL 0),(DL 3)]))
private theorem h224_ok : checkHereWit certSigmaS10Tbl st_2089 1 [T,F,F,T,T,F] h224 = true := rfl
private def t225 : ShortTree := (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 3)) (SL (DF 2)) PF) PF))) PF)
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [F,T,F,F,T,T,F] t225 = true := rfl
private def t226 : ShortTree := (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 3),(DL 0),(DL 3)])))) PF) PF)) PF)
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [T,T,F,F,T,T,F] t226 = true := rfl
private def t223 : ShortTree := SN (some h224) t225 t226
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [T,F,F,T,T,F] t223 = true := checkShortTree_node_of h224_ok t225_ok t226_ok
private def t220 : ShortTree := SN (some h221) t222 t223
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [F,F,T,T,F] t220 = true := checkShortTree_node_of h221_ok t222_ok t223_ok
private def t227 : ShortTree := (PR 3 0)
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [T,F,T,T,F] t227 = true := rfl
private def t218 : ShortTree := SN (some h219) t220 t227
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [F,T,T,F] t218 = true := checkShortTree_node_of h219_ok t220_ok t227_ok
private def t228 : ShortTree := PF
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [T,T,T,F] t228 = true := rfl
private def t216 : ShortTree := SN (some h217) t218 t228
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [T,T,F] t216 = true := checkShortTree_node_of h217_ok t218_ok t228_ok
private def t213 : ShortTree := SN (some h214) t215 t216
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [T,F] t213 = true := checkShortTree_node_of h214_ok t215_ok t216_ok
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t229 : ShortTree := (PR 3 0)
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [T] t229 = true := rfl
private def t209 : ShortTree := SN none t210 t229
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_2089 1 F [] t209 = true := checkShortTree_node_of rfl t210_ok t229_ok
private theorem st_2089_ok : ∃ st mv, certSigmaS10Tbl.get 2089 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2089) (mv := MF 1 F (LD d204) t209) rfl (checkSigmaMove_freeze_of rfl d204_ok t209_ok)

private def st_2090 : SState := (SS [(SF [0] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F]] [] [T])] 1)
private def t230 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 3)) (PL 5 2) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 5 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 3)) (PL 3 0) (PL 5 2)))
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_2090 1 T [] t230 = true := rfl
private theorem st_2090_ok : ∃ st mv, certSigmaS10Tbl.get 2090 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2090) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t230) rfl (checkSigmaMove_freeze_of rfl rfl t230_ok)

private def st_2091 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F]] [] [T])] 1)
private def t231 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 3)) (PL 5 2) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 5 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 3 0))
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_2091 1 T [] t231 = true := rfl
private theorem st_2091_ok : ∃ st mv, certSigmaS10Tbl.get 2091 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2091) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t231) rfl (checkSigmaMove_freeze_of rfl rfl t231_ok)

private def sl25 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) (SN none (PL 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (PL 3 0) (PL 5 2)) (PL 5 2))))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 2092 sl25 = true := rfl

private def sl26 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 3)) (PL 5 2) (PL 3 0))) (PL 3 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 2094 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 1 F (LS (SW 2682 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SL (DF 3))) PF) PF)) PF))) (PR 3 0)) PF))) (PR 3 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 2095 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 3)) (PL 5 2) (PL 3 0))) (PL 3 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 2096 sl28 = true := rfl

private def st_2097 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 1)
private def t232 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PR 3 0) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SL (HS (SW 2684 0 2 0 0 [3,0,2,1,4,5,6,7,8])))) PF) PF)) PF))) (PR 3 0)) PF))) (PR 3 0))
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_2097 1 F [] t232 = true := rfl
private theorem st_2097_ok : ∃ st mv, certSigmaS10Tbl.get 2097 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2097) (mv := MF 1 F (LS (SW 2683 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t232) rfl (checkSigmaMove_freeze_of rfl rfl t232_ok)

private def st_2098 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F]] [] [T])] 1)
private def t233 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 3)) (PL 5 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 5 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 3 0))
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_2098 1 T [] t233 = true := rfl
private theorem st_2098_ok : ∃ st mv, certSigmaS10Tbl.get 2098 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2098) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t233) rfl (checkSigmaMove_freeze_of rfl rfl t233_ok)

private def sl29 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) (SN none (PL 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (PL 3 0) (PL 5 2)) (PL 5 2)))),
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PL 3 0) (SN (some (DF 3)) (PL 3 0) (PL 5 2))))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 2099 sl29 = true := rfl

private def st_2101 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[F]] [] [F])] 3)
private def h236 : HereWit := (DF 6)
private theorem h236_ok : checkHereWit certSigmaS10Tbl st_2101 2 [F] h236 = true := rfl
private def t237 : ShortTree := (PL 6 2)
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,F] t237 = true := rfl
private def h239 : HereWit := (DF 1)
private theorem h239_ok : checkHereWit certSigmaS10Tbl st_2101 2 [F,T] h239 = true := rfl
private def t240 : ShortTree := (PL 1 1)
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T,F] t240 = true := rfl
private def h242_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F]] [] [T]),(SF [1] [] [F,T,T,F] [T,F,T,T,F]),(SF [3] [] [F,T,T,F] [F,F,T,T,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,F,T,T,F]] [] [F])] 3)
private def d243_tl : List DesubTree := [(DR 5),(DR 5),(DR 5),(DR 3),(DR 3),(DR 5)]
private theorem d243_tl_ok : checkDesubChildren certSigmaS10Tbl h242_st A0 1 F 3 d243_tl = true := rfl
private def d244_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d244_tl_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 1 2) 0 T 5 d244_tl = true := rfl
private def d245 : DesubTree := (BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d245_ok : checkDesubTree certSigmaS10Tbl h242_st ((A0.setP 1 2).setS 0 4) d245 = true := rfl
private def d244_l4 : List DesubTree := d245 :: d244_tl
private theorem d244_l4_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 1 2) 0 T 4 d244_l4 = true := checkDesubChildren_cons_of d245_ok d244_tl_ok
private def d246 : DesubTree := (DG 0 1)
private theorem d246_ok : checkDesubTree certSigmaS10Tbl h242_st ((A0.setP 1 2).setS 0 3) d246 = true := rfl
private def d244_l3 : List DesubTree := d246 :: d244_l4
private theorem d244_l3_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 1 2) 0 T 3 d244_l3 = true := checkDesubChildren_cons_of d246_ok d244_l4_ok
private def d247 : DesubTree := (DG 0 1)
private theorem d247_ok : checkDesubTree certSigmaS10Tbl h242_st ((A0.setP 1 2).setS 0 2) d247 = true := rfl
private def d244_l2 : List DesubTree := d247 :: d244_l3
private theorem d244_l2_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 1 2) 0 T 2 d244_l2 = true := checkDesubChildren_cons_of d247_ok d244_l3_ok
private def d248 : DesubTree := (DG 0 1)
private theorem d248_ok : checkDesubTree certSigmaS10Tbl h242_st ((A0.setP 1 2).setS 0 1) d248 = true := rfl
private def d244_l1 : List DesubTree := d248 :: d244_l2
private theorem d244_l1_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 1 2) 0 T 1 d244_l1 = true := checkDesubChildren_cons_of d248_ok d244_l2_ok
private def d249 : DesubTree := (DG 0 1)
private theorem d249_ok : checkDesubTree certSigmaS10Tbl h242_st ((A0.setP 1 2).setS 0 0) d249 = true := rfl
private def d244_l0 : List DesubTree := d249 :: d244_l1
private theorem d244_l0_ok : checkDesubChildren certSigmaS10Tbl h242_st (A0.setP 1 2) 0 T 0 d244_l0 = true := checkDesubChildren_cons_of d249_ok d244_l1_ok
private def d244 : DesubTree := BS 0 d244_l0
private theorem d244_ok : checkDesubTree certSigmaS10Tbl h242_st (A0.setP 1 2) d244 = true := checkDesubTree_branchS_of rfl d244_l0_ok
private def d243_l2 : List DesubTree := d244 :: d243_tl
private theorem d243_l2_ok : checkDesubChildren certSigmaS10Tbl h242_st A0 1 F 2 d243_l2 = true := checkDesubChildren_cons_of d244_ok d243_tl_ok
private def d250 : DesubTree := (DR 3)
private theorem d250_ok : checkDesubTree certSigmaS10Tbl h242_st (A0.setP 1 1) d250 = true := rfl
private def d243_l1 : List DesubTree := d250 :: d243_l2
private theorem d243_l1_ok : checkDesubChildren certSigmaS10Tbl h242_st A0 1 F 1 d243_l1 = true := checkDesubChildren_cons_of d250_ok d243_l2_ok
private def d251 : DesubTree := (DR 3)
private theorem d251_ok : checkDesubTree certSigmaS10Tbl h242_st (A0.setP 1 0) d251 = true := rfl
private def d243_l0 : List DesubTree := d251 :: d243_l1
private theorem d243_l0_ok : checkDesubChildren certSigmaS10Tbl h242_st A0 1 F 0 d243_l0 = true := checkDesubChildren_cons_of d251_ok d243_l1_ok
private def d243 : DesubTree := BP 1 d243_l0
private theorem d243_ok : checkDesubTree certSigmaS10Tbl h242_st A0 d243 = true := checkDesubTree_branchP_of rfl d243_l0_ok
private def h242 : HereWit := HD d243
private theorem h242_ok : checkHereWit certSigmaS10Tbl st_2101 2 [F,T,T] h242 = true := checkHereWit_deadDesub_of (st' := h242_st) rfl d243_ok
private def h253_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F]] [] [T]),(SF [1] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [3] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,F,T,T,F,F]] [] [F])] 3)
private def d254_tl : List DesubTree := [(DR 5),(DR 5),(DR 5),(DR 3),(DR 3),(DR 5)]
private theorem d254_tl_ok : checkDesubChildren certSigmaS10Tbl h253_st A0 1 F 3 d254_tl = true := rfl
private def d255_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d255_tl_ok : checkDesubChildren certSigmaS10Tbl h253_st (A0.setP 1 2) 0 T 5 d255_tl = true := rfl
private def d256 : DesubTree := (BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])])
private theorem d256_ok : checkDesubTree certSigmaS10Tbl h253_st ((A0.setP 1 2).setS 0 4) d256 = true := rfl
private def d255_l4 : List DesubTree := d256 :: d255_tl
private theorem d255_l4_ok : checkDesubChildren certSigmaS10Tbl h253_st (A0.setP 1 2) 0 T 4 d255_l4 = true := checkDesubChildren_cons_of d256_ok d255_tl_ok
private def d257 : DesubTree := (DG 0 1)
private theorem d257_ok : checkDesubTree certSigmaS10Tbl h253_st ((A0.setP 1 2).setS 0 3) d257 = true := rfl
private def d255_l3 : List DesubTree := d257 :: d255_l4
private theorem d255_l3_ok : checkDesubChildren certSigmaS10Tbl h253_st (A0.setP 1 2) 0 T 3 d255_l3 = true := checkDesubChildren_cons_of d257_ok d255_l4_ok
private def d258 : DesubTree := (DG 0 1)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl h253_st ((A0.setP 1 2).setS 0 2) d258 = true := rfl
private def d255_l2 : List DesubTree := d258 :: d255_l3
private theorem d255_l2_ok : checkDesubChildren certSigmaS10Tbl h253_st (A0.setP 1 2) 0 T 2 d255_l2 = true := checkDesubChildren_cons_of d258_ok d255_l3_ok
private def d259 : DesubTree := (DG 0 1)
private theorem d259_ok : checkDesubTree certSigmaS10Tbl h253_st ((A0.setP 1 2).setS 0 1) d259 = true := rfl
private def d255_l1 : List DesubTree := d259 :: d255_l2
private theorem d255_l1_ok : checkDesubChildren certSigmaS10Tbl h253_st (A0.setP 1 2) 0 T 1 d255_l1 = true := checkDesubChildren_cons_of d259_ok d255_l2_ok
private def d260 : DesubTree := (DG 0 1)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl h253_st ((A0.setP 1 2).setS 0 0) d260 = true := rfl
private def d255_l0 : List DesubTree := d260 :: d255_l1
private theorem d255_l0_ok : checkDesubChildren certSigmaS10Tbl h253_st (A0.setP 1 2) 0 T 0 d255_l0 = true := checkDesubChildren_cons_of d260_ok d255_l1_ok
private def d255 : DesubTree := BS 0 d255_l0
private theorem d255_ok : checkDesubTree certSigmaS10Tbl h253_st (A0.setP 1 2) d255 = true := checkDesubTree_branchS_of rfl d255_l0_ok
private def d254_l2 : List DesubTree := d255 :: d254_tl
private theorem d254_l2_ok : checkDesubChildren certSigmaS10Tbl h253_st A0 1 F 2 d254_l2 = true := checkDesubChildren_cons_of d255_ok d254_tl_ok
private def d261 : DesubTree := (DR 3)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl h253_st (A0.setP 1 1) d261 = true := rfl
private def d254_l1 : List DesubTree := d261 :: d254_l2
private theorem d254_l1_ok : checkDesubChildren certSigmaS10Tbl h253_st A0 1 F 1 d254_l1 = true := checkDesubChildren_cons_of d261_ok d254_l2_ok
private def d262 : DesubTree := (DR 3)
private theorem d262_ok : checkDesubTree certSigmaS10Tbl h253_st (A0.setP 1 0) d262 = true := rfl
private def d254_l0 : List DesubTree := d262 :: d254_l1
private theorem d254_l0_ok : checkDesubChildren certSigmaS10Tbl h253_st A0 1 F 0 d254_l0 = true := checkDesubChildren_cons_of d262_ok d254_l1_ok
private def d254 : DesubTree := BP 1 d254_l0
private theorem d254_ok : checkDesubTree certSigmaS10Tbl h253_st A0 d254 = true := checkDesubTree_branchP_of rfl d254_l0_ok
private def h253 : HereWit := HD d254
private theorem h253_ok : checkHereWit certSigmaS10Tbl st_2101 2 [F,T,T,F] h253 = true := checkHereWit_deadDesub_of (st' := h253_st) rfl d254_ok
private def h264 : HereWit := (DF 1)
private theorem h264_ok : checkHereWit certSigmaS10Tbl st_2101 2 [F,T,T,F,F] h264 = true := rfl
private def t265 : ShortTree := PF
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T,T,F,F,F] t265 = true := rfl
private def h267_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F] [T,F,T,T,F,F,T,F]),(SF [3] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d268_tl : List DesubTree := [(DR 5),(DR 5),(DR 5),(DR 3),(DR 3),(DR 5)]
private theorem d268_tl_ok : checkDesubChildren certSigmaS10Tbl h267_st A0 1 F 3 d268_tl = true := rfl
private def d269_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d269_tl_ok : checkDesubChildren certSigmaS10Tbl h267_st (A0.setP 1 2) 0 T 5 d269_tl = true := rfl
private def d270 : DesubTree := (BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0)])
private theorem d270_ok : checkDesubTree certSigmaS10Tbl h267_st ((A0.setP 1 2).setS 0 4) d270 = true := rfl
private def d269_l4 : List DesubTree := d270 :: d269_tl
private theorem d269_l4_ok : checkDesubChildren certSigmaS10Tbl h267_st (A0.setP 1 2) 0 T 4 d269_l4 = true := checkDesubChildren_cons_of d270_ok d269_tl_ok
private def d271 : DesubTree := (DG 0 1)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl h267_st ((A0.setP 1 2).setS 0 3) d271 = true := rfl
private def d269_l3 : List DesubTree := d271 :: d269_l4
private theorem d269_l3_ok : checkDesubChildren certSigmaS10Tbl h267_st (A0.setP 1 2) 0 T 3 d269_l3 = true := checkDesubChildren_cons_of d271_ok d269_l4_ok
private def d272 : DesubTree := (DG 0 1)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl h267_st ((A0.setP 1 2).setS 0 2) d272 = true := rfl
private def d269_l2 : List DesubTree := d272 :: d269_l3
private theorem d269_l2_ok : checkDesubChildren certSigmaS10Tbl h267_st (A0.setP 1 2) 0 T 2 d269_l2 = true := checkDesubChildren_cons_of d272_ok d269_l3_ok
private def d273 : DesubTree := (DG 0 1)
private theorem d273_ok : checkDesubTree certSigmaS10Tbl h267_st ((A0.setP 1 2).setS 0 1) d273 = true := rfl
private def d269_l1 : List DesubTree := d273 :: d269_l2
private theorem d269_l1_ok : checkDesubChildren certSigmaS10Tbl h267_st (A0.setP 1 2) 0 T 1 d269_l1 = true := checkDesubChildren_cons_of d273_ok d269_l2_ok
private def d274 : DesubTree := (DG 0 1)
private theorem d274_ok : checkDesubTree certSigmaS10Tbl h267_st ((A0.setP 1 2).setS 0 0) d274 = true := rfl
private def d269_l0 : List DesubTree := d274 :: d269_l1
private theorem d269_l0_ok : checkDesubChildren certSigmaS10Tbl h267_st (A0.setP 1 2) 0 T 0 d269_l0 = true := checkDesubChildren_cons_of d274_ok d269_l1_ok
private def d269 : DesubTree := BS 0 d269_l0
private theorem d269_ok : checkDesubTree certSigmaS10Tbl h267_st (A0.setP 1 2) d269 = true := checkDesubTree_branchS_of rfl d269_l0_ok
private def d268_l2 : List DesubTree := d269 :: d268_tl
private theorem d268_l2_ok : checkDesubChildren certSigmaS10Tbl h267_st A0 1 F 2 d268_l2 = true := checkDesubChildren_cons_of d269_ok d268_tl_ok
private def d275 : DesubTree := (DR 3)
private theorem d275_ok : checkDesubTree certSigmaS10Tbl h267_st (A0.setP 1 1) d275 = true := rfl
private def d268_l1 : List DesubTree := d275 :: d268_l2
private theorem d268_l1_ok : checkDesubChildren certSigmaS10Tbl h267_st A0 1 F 1 d268_l1 = true := checkDesubChildren_cons_of d275_ok d268_l2_ok
private def d276 : DesubTree := (DR 3)
private theorem d276_ok : checkDesubTree certSigmaS10Tbl h267_st (A0.setP 1 0) d276 = true := rfl
private def d268_l0 : List DesubTree := d276 :: d268_l1
private theorem d268_l0_ok : checkDesubChildren certSigmaS10Tbl h267_st A0 1 F 0 d268_l0 = true := checkDesubChildren_cons_of d276_ok d268_l1_ok
private def d268 : DesubTree := BP 1 d268_l0
private theorem d268_ok : checkDesubTree certSigmaS10Tbl h267_st A0 d268 = true := checkDesubTree_branchP_of rfl d268_l0_ok
private def h267 : HereWit := HD d268
private theorem h267_ok : checkHereWit certSigmaS10Tbl st_2101 2 [F,T,T,F,F,T] h267 = true := checkHereWit_deadDesub_of (st' := h267_st) rfl d268_ok
private def t277 : ShortTree := (SN (some (DF 1)) (PL 1 1) (PL 6 2))
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T,T,F,F,T,F] t277 = true := rfl
private def t278 : ShortTree := (PL 6 2)
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T,T,F,F,T,T] t278 = true := rfl
private def t266 : ShortTree := SN (some h267) t277 t278
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T,T,F,F,T] t266 = true := checkShortTree_node_of h267_ok t277_ok t278_ok
private def t263 : ShortTree := SN (some h264) t265 t266
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T,T,F,F] t263 = true := checkShortTree_node_of h264_ok t265_ok t266_ok
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T,T,F,T] t279 = true := rfl
private def t252 : ShortTree := SN (some h253) t263 t279
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T,T,F] t252 = true := checkShortTree_node_of h253_ok t263_ok t279_ok
private def t280 : ShortTree := PF
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T,T,T] t280 = true := rfl
private def t241 : ShortTree := SN (some h242) t252 t280
private theorem t241_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T,T] t241 = true := checkShortTree_node_of h242_ok t252_ok t280_ok
private def t238 : ShortTree := SN (some h239) t240 t241
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F,T] t238 = true := checkShortTree_node_of h239_ok t240_ok t241_ok
private def t235 : ShortTree := SN (some h236) t237 t238
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [F] t235 = true := checkShortTree_node_of h236_ok t237_ok t238_ok
private def h282 : HereWit := (HS (SW 3739 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))
private theorem h282_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T] h282 = true := rfl
private def h284_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F]] [] [T]),(SF [1] [] [T,F,F] [T,T,F,F]),(SF [3] [] [T,F,F] [F,T,F,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F]] [] [F])] 3)
private def d285_tl : List DesubTree := [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 5),(DR 3),(DR 3),(DR 5)]
private theorem d285_tl_ok : checkDesubChildren certSigmaS10Tbl h284_st A0 1 F 4 d285_tl = true := rfl
private def d286 : DesubTree := (DR 5)
private theorem d286_ok : checkDesubTree certSigmaS10Tbl h284_st (A0.setP 1 3) d286 = true := rfl
private def d285_l3 : List DesubTree := d286 :: d285_tl
private theorem d285_l3_ok : checkDesubChildren certSigmaS10Tbl h284_st A0 1 F 3 d285_l3 = true := checkDesubChildren_cons_of d286_ok d285_tl_ok
private def d287_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d287_tl_ok : checkDesubChildren certSigmaS10Tbl h284_st (A0.setP 1 2) 0 T 5 d287_tl = true := rfl
private def d288 : DesubTree := (BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d288_ok : checkDesubTree certSigmaS10Tbl h284_st ((A0.setP 1 2).setS 0 4) d288 = true := rfl
private def d287_l4 : List DesubTree := d288 :: d287_tl
private theorem d287_l4_ok : checkDesubChildren certSigmaS10Tbl h284_st (A0.setP 1 2) 0 T 4 d287_l4 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d289 : DesubTree := (DG 0 1)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl h284_st ((A0.setP 1 2).setS 0 3) d289 = true := rfl
private def d287_l3 : List DesubTree := d289 :: d287_l4
private theorem d287_l3_ok : checkDesubChildren certSigmaS10Tbl h284_st (A0.setP 1 2) 0 T 3 d287_l3 = true := checkDesubChildren_cons_of d289_ok d287_l4_ok
private def d290 : DesubTree := (DG 0 1)
private theorem d290_ok : checkDesubTree certSigmaS10Tbl h284_st ((A0.setP 1 2).setS 0 2) d290 = true := rfl
private def d287_l2 : List DesubTree := d290 :: d287_l3
private theorem d287_l2_ok : checkDesubChildren certSigmaS10Tbl h284_st (A0.setP 1 2) 0 T 2 d287_l2 = true := checkDesubChildren_cons_of d290_ok d287_l3_ok
private def d291 : DesubTree := (DG 0 1)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl h284_st ((A0.setP 1 2).setS 0 1) d291 = true := rfl
private def d287_l1 : List DesubTree := d291 :: d287_l2
private theorem d287_l1_ok : checkDesubChildren certSigmaS10Tbl h284_st (A0.setP 1 2) 0 T 1 d287_l1 = true := checkDesubChildren_cons_of d291_ok d287_l2_ok
private def d292 : DesubTree := (DG 0 1)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl h284_st ((A0.setP 1 2).setS 0 0) d292 = true := rfl
private def d287_l0 : List DesubTree := d292 :: d287_l1
private theorem d287_l0_ok : checkDesubChildren certSigmaS10Tbl h284_st (A0.setP 1 2) 0 T 0 d287_l0 = true := checkDesubChildren_cons_of d292_ok d287_l1_ok
private def d287 : DesubTree := BS 0 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS10Tbl h284_st (A0.setP 1 2) d287 = true := checkDesubTree_branchS_of rfl d287_l0_ok
private def d285_l2 : List DesubTree := d287 :: d285_l3
private theorem d285_l2_ok : checkDesubChildren certSigmaS10Tbl h284_st A0 1 F 2 d285_l2 = true := checkDesubChildren_cons_of d287_ok d285_l3_ok
private def d293 : DesubTree := (DR 3)
private theorem d293_ok : checkDesubTree certSigmaS10Tbl h284_st (A0.setP 1 1) d293 = true := rfl
private def d285_l1 : List DesubTree := d293 :: d285_l2
private theorem d285_l1_ok : checkDesubChildren certSigmaS10Tbl h284_st A0 1 F 1 d285_l1 = true := checkDesubChildren_cons_of d293_ok d285_l2_ok
private def d294 : DesubTree := (DR 3)
private theorem d294_ok : checkDesubTree certSigmaS10Tbl h284_st (A0.setP 1 0) d294 = true := rfl
private def d285_l0 : List DesubTree := d294 :: d285_l1
private theorem d285_l0_ok : checkDesubChildren certSigmaS10Tbl h284_st A0 1 F 0 d285_l0 = true := checkDesubChildren_cons_of d294_ok d285_l1_ok
private def d285 : DesubTree := BP 1 d285_l0
private theorem d285_ok : checkDesubTree certSigmaS10Tbl h284_st A0 d285 = true := checkDesubTree_branchP_of rfl d285_l0_ok
private def h284 : HereWit := HD d285
private theorem h284_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F] h284 = true := checkHereWit_deadDesub_of (st' := h284_st) rfl d285_ok
private def h296 : HereWit := (DF 1)
private theorem h296_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F] h296 = true := rfl
private def t297 : ShortTree := PF
private theorem t297_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,F] t297 = true := rfl
private def h299_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F]] [] [T]),(SF [1] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [3] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F,T,F]] [] [F])] 3)
private def d300_tl : List DesubTree := [(DR 5),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 5),(DR 3),(DR 3),(DR 5)]
private theorem d300_tl_ok : checkDesubChildren certSigmaS10Tbl h299_st A0 1 F 3 d300_tl = true := rfl
private def d301_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d301_tl_ok : checkDesubChildren certSigmaS10Tbl h299_st (A0.setP 1 2) 0 T 5 d301_tl = true := rfl
private def d302 : DesubTree := (BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d302_ok : checkDesubTree certSigmaS10Tbl h299_st ((A0.setP 1 2).setS 0 4) d302 = true := rfl
private def d301_l4 : List DesubTree := d302 :: d301_tl
private theorem d301_l4_ok : checkDesubChildren certSigmaS10Tbl h299_st (A0.setP 1 2) 0 T 4 d301_l4 = true := checkDesubChildren_cons_of d302_ok d301_tl_ok
private def d303 : DesubTree := (DG 0 1)
private theorem d303_ok : checkDesubTree certSigmaS10Tbl h299_st ((A0.setP 1 2).setS 0 3) d303 = true := rfl
private def d301_l3 : List DesubTree := d303 :: d301_l4
private theorem d301_l3_ok : checkDesubChildren certSigmaS10Tbl h299_st (A0.setP 1 2) 0 T 3 d301_l3 = true := checkDesubChildren_cons_of d303_ok d301_l4_ok
private def d304 : DesubTree := (DG 0 1)
private theorem d304_ok : checkDesubTree certSigmaS10Tbl h299_st ((A0.setP 1 2).setS 0 2) d304 = true := rfl
private def d301_l2 : List DesubTree := d304 :: d301_l3
private theorem d301_l2_ok : checkDesubChildren certSigmaS10Tbl h299_st (A0.setP 1 2) 0 T 2 d301_l2 = true := checkDesubChildren_cons_of d304_ok d301_l3_ok
private def d305 : DesubTree := (DG 0 1)
private theorem d305_ok : checkDesubTree certSigmaS10Tbl h299_st ((A0.setP 1 2).setS 0 1) d305 = true := rfl
private def d301_l1 : List DesubTree := d305 :: d301_l2
private theorem d301_l1_ok : checkDesubChildren certSigmaS10Tbl h299_st (A0.setP 1 2) 0 T 1 d301_l1 = true := checkDesubChildren_cons_of d305_ok d301_l2_ok
private def d306 : DesubTree := (DG 0 1)
private theorem d306_ok : checkDesubTree certSigmaS10Tbl h299_st ((A0.setP 1 2).setS 0 0) d306 = true := rfl
private def d301_l0 : List DesubTree := d306 :: d301_l1
private theorem d301_l0_ok : checkDesubChildren certSigmaS10Tbl h299_st (A0.setP 1 2) 0 T 0 d301_l0 = true := checkDesubChildren_cons_of d306_ok d301_l1_ok
private def d301 : DesubTree := BS 0 d301_l0
private theorem d301_ok : checkDesubTree certSigmaS10Tbl h299_st (A0.setP 1 2) d301 = true := checkDesubTree_branchS_of rfl d301_l0_ok
private def d300_l2 : List DesubTree := d301 :: d300_tl
private theorem d300_l2_ok : checkDesubChildren certSigmaS10Tbl h299_st A0 1 F 2 d300_l2 = true := checkDesubChildren_cons_of d301_ok d300_tl_ok
private def d307 : DesubTree := (DR 3)
private theorem d307_ok : checkDesubTree certSigmaS10Tbl h299_st (A0.setP 1 1) d307 = true := rfl
private def d300_l1 : List DesubTree := d307 :: d300_l2
private theorem d300_l1_ok : checkDesubChildren certSigmaS10Tbl h299_st A0 1 F 1 d300_l1 = true := checkDesubChildren_cons_of d307_ok d300_l2_ok
private def d308 : DesubTree := (DR 3)
private theorem d308_ok : checkDesubTree certSigmaS10Tbl h299_st (A0.setP 1 0) d308 = true := rfl
private def d300_l0 : List DesubTree := d308 :: d300_l1
private theorem d300_l0_ok : checkDesubChildren certSigmaS10Tbl h299_st A0 1 F 0 d300_l0 = true := checkDesubChildren_cons_of d308_ok d300_l1_ok
private def d300 : DesubTree := BP 1 d300_l0
private theorem d300_ok : checkDesubTree certSigmaS10Tbl h299_st A0 d300 = true := checkDesubTree_branchP_of rfl d300_l0_ok
private def h299 : HereWit := HD d300
private theorem h299_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F,T] h299 = true := checkHereWit_deadDesub_of (st' := h299_st) rfl d300_ok
private def h310 : HereWit := (DF 6)
private theorem h310_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F,T,F] h310 = true := rfl
private def t311 : ShortTree := (PL 6 2)
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,F,F] t311 = true := rfl
private def h313 : HereWit := (DF 1)
private theorem h313_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F,T,F,T] h313 = true := rfl
private def t314 : ShortTree := PF
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,F,T,F] t314 = true := rfl
private def h316 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 5),(DR 5),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 5),(DR 3),(DR 3),(DR 5)]))
private theorem h316_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F,T,F,T,T] h316 = true := rfl
private def h318 : HereWit := (HD (BP 1 [(DR 3),(DR 3),(DR 5),(DR 5),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 5),(DR 3),(DR 3),(DR 5)]))
private theorem h318_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F,T,F,T,T,F] h318 = true := rfl
private def t319 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 1) (SN (some (HD (BS 1 [(DL 5),(DL 5),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]))) (SL (HS (SW 2686 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF)))
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,F,T,T,F,F] t319 = true := rfl
private def t320 : ShortTree := PF
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,F,T,T,F,T] t320 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t320
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,F,T,T,F] t317 = true := checkShortTree_node_of h318_ok t319_ok t320_ok
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,F,T,T,T] t321 = true := rfl
private def t315 : ShortTree := SN (some h316) t317 t321
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,F,T,T] t315 = true := checkShortTree_node_of h316_ok t317_ok t321_ok
private def t312 : ShortTree := SN (some h313) t314 t315
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,F,T] t312 = true := checkShortTree_node_of h313_ok t314_ok t315_ok
private def t309 : ShortTree := SN (some h310) t311 t312
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,F] t309 = true := checkShortTree_node_of h310_ok t311_ok t312_ok
private def h323 : HereWit := (HD (BS 1 [(DL 5),(DL 5),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]))
private theorem h323_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F,T,T] h323 = true := rfl
private def h325 : HereWit := (HS (SW 2687 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))
private theorem h325_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F,T,T,F] h325 = true := rfl
private def h327 : HereWit := (DF 1)
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F,T,T,F,F] h327 = true := rfl
private def t328 : ShortTree := PF
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T,F,F,F] t328 = true := rfl
private def h330_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [3] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d331_tl : List DesubTree := [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 5),(DR 3),(DR 3),(DR 5)]
private theorem d331_tl_ok : checkDesubChildren certSigmaS10Tbl h330_st A0 1 F 4 d331_tl = true := rfl
private def d332 : DesubTree := (DR 5)
private theorem d332_ok : checkDesubTree certSigmaS10Tbl h330_st (A0.setP 1 3) d332 = true := rfl
private def d331_l3 : List DesubTree := d332 :: d331_tl
private theorem d331_l3_ok : checkDesubChildren certSigmaS10Tbl h330_st A0 1 F 3 d331_l3 = true := checkDesubChildren_cons_of d332_ok d331_tl_ok
private def d333 : DesubTree := (DR 5)
private theorem d333_ok : checkDesubTree certSigmaS10Tbl h330_st (A0.setP 1 2) d333 = true := rfl
private def d331_l2 : List DesubTree := d333 :: d331_l3
private theorem d331_l2_ok : checkDesubChildren certSigmaS10Tbl h330_st A0 1 F 2 d331_l2 = true := checkDesubChildren_cons_of d333_ok d331_l3_ok
private def d334 : DesubTree := (DR 3)
private theorem d334_ok : checkDesubTree certSigmaS10Tbl h330_st (A0.setP 1 1) d334 = true := rfl
private def d331_l1 : List DesubTree := d334 :: d331_l2
private theorem d331_l1_ok : checkDesubChildren certSigmaS10Tbl h330_st A0 1 F 1 d331_l1 = true := checkDesubChildren_cons_of d334_ok d331_l2_ok
private def d335 : DesubTree := (DR 3)
private theorem d335_ok : checkDesubTree certSigmaS10Tbl h330_st (A0.setP 1 0) d335 = true := rfl
private def d331_l0 : List DesubTree := d335 :: d331_l1
private theorem d331_l0_ok : checkDesubChildren certSigmaS10Tbl h330_st A0 1 F 0 d331_l0 = true := checkDesubChildren_cons_of d335_ok d331_l1_ok
private def d331 : DesubTree := BP 1 d331_l0
private theorem d331_ok : checkDesubTree certSigmaS10Tbl h330_st A0 d331 = true := checkDesubTree_branchP_of rfl d331_l0_ok
private def h330 : HereWit := HD d331
private theorem h330_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F,T,T,F,F,T] h330 = true := checkHereWit_deadDesub_of (st' := h330_st) rfl d331_ok
private def h337_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [3] [] [T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d338_tl : List DesubTree := [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 4 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 5),(DR 3),(DR 3),(DR 5)]
private theorem d338_tl_ok : checkDesubChildren certSigmaS10Tbl h337_st A0 1 F 4 d338_tl = true := rfl
private def d339 : DesubTree := (DR 5)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl h337_st (A0.setP 1 3) d339 = true := rfl
private def d338_l3 : List DesubTree := d339 :: d338_tl
private theorem d338_l3_ok : checkDesubChildren certSigmaS10Tbl h337_st A0 1 F 3 d338_l3 = true := checkDesubChildren_cons_of d339_ok d338_tl_ok
private def d340 : DesubTree := (DR 5)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl h337_st (A0.setP 1 2) d340 = true := rfl
private def d338_l2 : List DesubTree := d340 :: d338_l3
private theorem d338_l2_ok : checkDesubChildren certSigmaS10Tbl h337_st A0 1 F 2 d338_l2 = true := checkDesubChildren_cons_of d340_ok d338_l3_ok
private def d341 : DesubTree := (DR 3)
private theorem d341_ok : checkDesubTree certSigmaS10Tbl h337_st (A0.setP 1 1) d341 = true := rfl
private def d338_l1 : List DesubTree := d341 :: d338_l2
private theorem d338_l1_ok : checkDesubChildren certSigmaS10Tbl h337_st A0 1 F 1 d338_l1 = true := checkDesubChildren_cons_of d341_ok d338_l2_ok
private def d342 : DesubTree := (DR 3)
private theorem d342_ok : checkDesubTree certSigmaS10Tbl h337_st (A0.setP 1 0) d342 = true := rfl
private def d338_l0 : List DesubTree := d342 :: d338_l1
private theorem d338_l0_ok : checkDesubChildren certSigmaS10Tbl h337_st A0 1 F 0 d338_l0 = true := checkDesubChildren_cons_of d342_ok d338_l1_ok
private def d338 : DesubTree := BP 1 d338_l0
private theorem d338_ok : checkDesubTree certSigmaS10Tbl h337_st A0 d338 = true := checkDesubTree_branchP_of rfl d338_l0_ok
private def h337 : HereWit := HD d338
private theorem h337_ok : checkHereWit certSigmaS10Tbl st_2101 2 [T,F,F,T,T,F,F,T,F] h337 = true := checkHereWit_deadDesub_of (st' := h337_st) rfl d338_ok
private def t343 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BS 1 [(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 5)]))) (SL (DF 1)) (PL 6 2)))
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T,F,F,T,F,F] t343 = true := rfl
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T,F,F,T,F,T] t344 = true := rfl
private def t336 : ShortTree := SN (some h337) t343 t344
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T,F,F,T,F] t336 = true := checkShortTree_node_of h337_ok t343_ok t344_ok
private def t345 : ShortTree := PF
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T,F,F,T,T] t345 = true := rfl
private def t329 : ShortTree := SN (some h330) t336 t345
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T,F,F,T] t329 = true := checkShortTree_node_of h330_ok t336_ok t345_ok
private def t326 : ShortTree := SN (some h327) t328 t329
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T,F,F] t326 = true := checkShortTree_node_of h327_ok t328_ok t329_ok
private def t346 : ShortTree := PF
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T,F,T] t346 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t346
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T,F] t324 = true := checkShortTree_node_of h325_ok t326_ok t346_ok
private def t347 : ShortTree := PF
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T,T] t347 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t347
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T,T] t322 = true := checkShortTree_node_of h323_ok t324_ok t347_ok
private def t298 : ShortTree := SN (some h299) t309 t322
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F,T] t298 = true := checkShortTree_node_of h299_ok t309_ok t322_ok
private def t295 : ShortTree := SN (some h296) t297 t298
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,F] t295 = true := checkShortTree_node_of h296_ok t297_ok t298_ok
private def t348 : ShortTree := (PL 1 1)
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F,T] t348 = true := rfl
private def t283 : ShortTree := SN (some h284) t295 t348
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,F] t283 = true := checkShortTree_node_of h284_ok t295_ok t348_ok
private def t349 : ShortTree := (PL 1 1)
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T,T] t349 = true := rfl
private def t281 : ShortTree := SN (some h282) t283 t349
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [T] t281 = true := checkShortTree_node_of h282_ok t283_ok t349_ok
private def t234 : ShortTree := SN none t235 t281
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_2101 2 T [] t234 = true := checkShortTree_node_of rfl t235_ok t281_ok
private theorem st_2101_ok : ∃ st mv, certSigmaS10Tbl.get 2101 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2101) (mv := MF 2 T (LS (SW 2685 2 1 0 3 [5,6,4,3,1,0,2,9,8,7])) t234) rfl (checkSigmaMove_freeze_of rfl rfl t234_ok)

private def st_2102 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T] [F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def t351 : ShortTree := (SN (some (DF 5)) (PL 5 1) (SN (some (DF 6)) (PL 6 0) (SN (some (HD (BS 0 [(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 6 0) (PL 5 1)) (PL 5 1))) PF) PF)))
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_2102 2 T [F] t351 = true := rfl
private def t352 : ShortTree := (SN (some (HS (SW 3786 1 0 0 0 [3,7,5,4,0,6,2,1]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (HD (BS 0 [(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 5)) (PL 5 1) (PL 9 1)) (PL 9 1))) (PL 6 0)) (PL 6 0))
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_2102 2 T [T] t352 = true := rfl
private def t350 : ShortTree := SN none t351 t352
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_2102 2 T [] t350 = true := checkShortTree_node_of rfl t351_ok t352_ok
private theorem st_2102_ok : ∃ st mv, certSigmaS10Tbl.get 2102 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2102) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 7 0),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DG 7 0),(DR 6),(DR 6)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t350) rfl (checkSigmaMove_freeze_of rfl rfl t350_ok)

private def sl30 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 3)) (PL 5 2) (PL 3 0)) (PL 3 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 2103 sl30 = true := rfl

private def st_2104 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 1)
private def t353 : ShortTree := (SN none (SN (some (DF 5)) (PL 5 1) (PL 9 1)) (PL 9 1))
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_2104 2 T [] t353 = true := rfl
private theorem st_2104_ok : ∃ st mv, certSigmaS10Tbl.get 2104 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2104) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 7 0),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]),(DL 0),(DL 0),(BP 2 [(DG 7 0),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t353) rfl (checkSigmaMove_freeze_of rfl rfl t353_ok)

private def st_2105 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T] [F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T]] [] [F])] 1)
private def t355 : ShortTree := (SN (some (DF 3)) (PL 5 2) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 2 1) (PL 5 2)) (PL 5 2))) PF) PF)))
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_2105 1 T [F] t355 = true := rfl
private def t356 : ShortTree := (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 3),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 5 2) (PL 3 0)) (PL 3 0))) (PL 2 1)) (PL 2 1))
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_2105 1 T [T] t356 = true := rfl
private def t354 : ShortTree := SN none t355 t356
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_2105 1 T [] t354 = true := checkShortTree_node_of rfl t355_ok t356_ok
private theorem st_2105_ok : ∃ st mv, certSigmaS10Tbl.get 2105 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2105) (mv := MF 1 T (LD (BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0)]),(DR 3)])) t354) rfl (checkSigmaMove_freeze_of rfl rfl t354_ok)

private def sl31 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PL 5 2) (PL 3 0)) (PL 3 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 2106 sl31 = true := rfl

private def st_2107 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def h359 : HereWit := (DF 3)
private theorem h359_ok : checkHereWit certSigmaS10Tbl st_2107 1 [F] h359 = true := rfl
private def t360 : ShortTree := (PR 2 2)
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [F,F] t360 = true := rfl
private def h362 : HereWit := (DF 3)
private theorem h362_ok : checkHereWit certSigmaS10Tbl st_2107 1 [T,F] h362 = true := rfl
private def t363 : ShortTree := (PR 3 0)
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [F,T,F] t363 = true := rfl
private def h365 : HereWit := (DF 2)
private theorem h365_ok : checkHereWit certSigmaS10Tbl st_2107 1 [T,T,F] h365 = true := rfl
private def h367 : HereWit := (DF 3)
private theorem h367_ok : checkHereWit certSigmaS10Tbl st_2107 1 [F,T,T,F] h367 = true := rfl
private def t368 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2689 0 2 0 0 [0,3,1,2,5,4,6,8,7]))) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 3)) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SL (HS (SW 2690 0 2 0 0 [0,3,1,2,5,4,6,8,7])))) PF) PF)) PF)))
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [F,F,T,T,F] t368 = true := rfl
private def t369 : ShortTree := (PR 3 0)
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [T,F,T,T,F] t369 = true := rfl
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [F,T,T,F] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t370 : ShortTree := PF
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [T,T,T,F] t370 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t370
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [T,T,F] t364 = true := checkShortTree_node_of h365_ok t366_ok t370_ok
private def t361 : ShortTree := SN (some h362) t363 t364
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [T,F] t361 = true := checkShortTree_node_of h362_ok t363_ok t364_ok
private def t358 : ShortTree := SN (some h359) t360 t361
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [F] t358 = true := checkShortTree_node_of h359_ok t360_ok t361_ok
private def t371 : ShortTree := (PR 3 0)
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [T] t371 = true := rfl
private def t357 : ShortTree := SN none t358 t371
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_2107 1 F [] t357 = true := checkShortTree_node_of rfl t358_ok t371_ok
private theorem st_2107_ok : ∃ st mv, certSigmaS10Tbl.get 2107 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2107) (mv := MF 1 F (LS (SW 2688 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) t357) rfl (checkSigmaMove_freeze_of rfl rfl t357_ok)

private def sl32 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 3)) (PL 5 2) (PL 3 0)) (PL 3 0)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS10Tbl 2108 sl32 = true := rfl

private def st_2109 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 1)
private def t373 : ShortTree := (SN (some (DF 3)) (PL 3 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PL 3 0) (PL 5 2))) PF) PF)))
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_2109 1 T [F] t373 = true := rfl
private def t374 : ShortTree := (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 5 2) (PL 3 0)) (PL 3 0))) (PL 2 1)) (PL 2 1))
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_2109 1 T [T] t374 = true := rfl
private def t372 : ShortTree := SN none t373 t374
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_2109 1 T [] t372 = true := checkShortTree_node_of rfl t373_ok t374_ok
private theorem st_2109_ok : ∃ st mv, certSigmaS10Tbl.get 2109 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2109) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t372) rfl (checkSigmaMove_freeze_of rfl rfl t372_ok)

private def sl33 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PL 5 2) (PL 3 0)) (PL 3 0))),
  (MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 3)) (PL 5 2) (PL 3 0)) (PL 3 0)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS10Tbl 2110 sl33 = true := rfl

private def st_2112 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F])] 1)
private def t375 : ShortTree := (SN none (SN (some (DF 5)) (PL 5 1) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 6 0) (PL 5 1)) (PL 5 1))) PF) PF))) (PL 9 1))
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_2112 2 T [] t375 = true := rfl
private theorem st_2112_ok : ∃ st mv, certSigmaS10Tbl.get 2112 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2112) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DG 7 0),(DR 6)]),(DL 0),(DL 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DG 7 0),(DR 6)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t375) rfl (checkSigmaMove_freeze_of rfl rfl t375_ok)

private def st_2113 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t376 : ShortTree := (SN none (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) (PL 5 1) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SL (HS (SW 2692 0 1 0 0 [6,0,1,2,7,3,4,5]))) PF))) PF) PF))) (PL 9 1))) (PL 6 0)) (PL 6 0)))
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_2113 2 T [] t376 = true := rfl
private theorem st_2113_ok : ∃ st mv, certSigmaS10Tbl.get 2113 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2113) (mv := MF 2 T (LS (SW 2691 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) t376) rfl (checkSigmaMove_freeze_of rfl rfl t376_ok)

private def st_2114 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def t378 : ShortTree := (SN (some (DF 4)) (PL 6 2) (SN (some (DF 2)) (PL 2 1) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (PL 6 2)) (PL 6 2))) PF) PF)))
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_2114 1 T [F] t378 = true := rfl
private def t379 : ShortTree := (SN (some (HS (SW 3734 0 2 0 0 [0,1,2,3,4,5,7,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 4)) (PL 6 2) (PL 5 1)) (PL 5 1))) (PL 2 1)) (PL 2 1))
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_2114 1 T [T] t379 = true := rfl
private def t377 : ShortTree := SN none t378 t379
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_2114 1 T [] t377 = true := checkShortTree_node_of rfl t378_ok t379_ok
private theorem st_2114_ok : ∃ st mv, certSigmaS10Tbl.get 2114 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2114) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t377) rfl (checkSigmaMove_freeze_of rfl rfl t377_ok)

private def sl34 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS10Tbl 2115 sl34 = true := rfl

private def st_2117 : SState := (SS [(SF [0] [] [F,T,T] [F,F,T,T]),(SF [0,0] [[F,F,T,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T] [T,F,T,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T]] [] [T])] 1)
private def lst_2117 : SState := ⟨st_2117.frags, setBit4 st_2117.lmask 1⟩
private def d380_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d380_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2117 A0 0 F 1 d380_tl = true := rfl
private def d381_tl : List DesubTree := [(DG 2 0),(BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d381_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2117 (A0.setP 0 0) 1 T 4 d381_tl = true := rfl
private def d382 : DesubTree := (BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])
private theorem d382_ok : checkDesubTree certSigmaS10Tbl lst_2117 ((A0.setP 0 0).setS 1 3) d382 = true := rfl
private def d381_l3 : List DesubTree := d382 :: d381_tl
private theorem d381_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2117 (A0.setP 0 0) 1 T 3 d381_l3 = true := checkDesubChildren_cons_of d382_ok d381_tl_ok
private def d383 : DesubTree := (DG 2 0)
private theorem d383_ok : checkDesubTree certSigmaS10Tbl lst_2117 ((A0.setP 0 0).setS 1 2) d383 = true := rfl
private def d381_l2 : List DesubTree := d383 :: d381_l3
private theorem d381_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2117 (A0.setP 0 0) 1 T 2 d381_l2 = true := checkDesubChildren_cons_of d383_ok d381_l3_ok
private def d384 : DesubTree := (DG 2 0)
private theorem d384_ok : checkDesubTree certSigmaS10Tbl lst_2117 ((A0.setP 0 0).setS 1 1) d384 = true := rfl
private def d381_l1 : List DesubTree := d384 :: d381_l2
private theorem d381_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2117 (A0.setP 0 0) 1 T 1 d381_l1 = true := checkDesubChildren_cons_of d384_ok d381_l2_ok
private def d385 : DesubTree := (DG 2 0)
private theorem d385_ok : checkDesubTree certSigmaS10Tbl lst_2117 ((A0.setP 0 0).setS 1 0) d385 = true := rfl
private def d381_l0 : List DesubTree := d385 :: d381_l1
private theorem d381_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2117 (A0.setP 0 0) 1 T 0 d381_l0 = true := checkDesubChildren_cons_of d385_ok d381_l1_ok
private def d381 : DesubTree := BS 1 d381_l0
private theorem d381_ok : checkDesubTree certSigmaS10Tbl lst_2117 (A0.setP 0 0) d381 = true := checkDesubTree_branchS_of rfl d381_l0_ok
private def d380_l0 : List DesubTree := d381 :: d380_tl
private theorem d380_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2117 A0 0 F 0 d380_l0 = true := checkDesubChildren_cons_of d381_ok d380_tl_ok
private def d380 : DesubTree := BP 0 d380_l0
private theorem d380_ok : checkDesubTree certSigmaS10Tbl lst_2117 A0 d380 = true := checkDesubTree_branchP_of rfl d380_l0_ok
private def t386 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 1)) (PL 4 1))
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_2117 1 T [] t386 = true := rfl
private theorem st_2117_ok : ∃ st mv, certSigmaS10Tbl.get 2117 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2117) (mv := MF 1 T (LD d380) t386) rfl (checkSigmaMove_freeze_of rfl d380_ok t386_ok)

private def st_2118 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T])] 1)
private def lst_2118 : SState := ⟨st_2118.frags, setBit4 st_2118.lmask 1⟩
private def d387_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d387_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2118 A0 0 F 1 d387_tl = true := rfl
private def d388_tl : List DesubTree := [(DG 2 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d388_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2118 (A0.setP 0 0) 1 T 4 d388_tl = true := rfl
private def d389 : DesubTree := (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d389_ok : checkDesubTree certSigmaS10Tbl lst_2118 ((A0.setP 0 0).setS 1 3) d389 = true := rfl
private def d388_l3 : List DesubTree := d389 :: d388_tl
private theorem d388_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2118 (A0.setP 0 0) 1 T 3 d388_l3 = true := checkDesubChildren_cons_of d389_ok d388_tl_ok
private def d390 : DesubTree := (DG 2 0)
private theorem d390_ok : checkDesubTree certSigmaS10Tbl lst_2118 ((A0.setP 0 0).setS 1 2) d390 = true := rfl
private def d388_l2 : List DesubTree := d390 :: d388_l3
private theorem d388_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2118 (A0.setP 0 0) 1 T 2 d388_l2 = true := checkDesubChildren_cons_of d390_ok d388_l3_ok
private def d391 : DesubTree := (DG 2 0)
private theorem d391_ok : checkDesubTree certSigmaS10Tbl lst_2118 ((A0.setP 0 0).setS 1 1) d391 = true := rfl
private def d388_l1 : List DesubTree := d391 :: d388_l2
private theorem d388_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2118 (A0.setP 0 0) 1 T 1 d388_l1 = true := checkDesubChildren_cons_of d391_ok d388_l2_ok
private def d392 : DesubTree := (DG 2 0)
private theorem d392_ok : checkDesubTree certSigmaS10Tbl lst_2118 ((A0.setP 0 0).setS 1 0) d392 = true := rfl
private def d388_l0 : List DesubTree := d392 :: d388_l1
private theorem d388_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2118 (A0.setP 0 0) 1 T 0 d388_l0 = true := checkDesubChildren_cons_of d392_ok d388_l1_ok
private def d388 : DesubTree := BS 1 d388_l0
private theorem d388_ok : checkDesubTree certSigmaS10Tbl lst_2118 (A0.setP 0 0) d388 = true := checkDesubTree_branchS_of rfl d388_l0_ok
private def d387_l0 : List DesubTree := d388 :: d387_tl
private theorem d387_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2118 A0 0 F 0 d387_l0 = true := checkDesubChildren_cons_of d388_ok d387_tl_ok
private def d387 : DesubTree := BP 0 d387_l0
private theorem d387_ok : checkDesubTree certSigmaS10Tbl lst_2118 A0 d387 = true := checkDesubTree_branchP_of rfl d387_l0_ok
private def t393 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 1)) (PL 4 1))
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_2118 1 T [] t393 = true := rfl
private theorem st_2118_ok : ∃ st mv, certSigmaS10Tbl.get 2118 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2118) (mv := MF 1 T (LD d387) t393) rfl (checkSigmaMove_freeze_of rfl d387_ok t393_ok)

private def st_2119 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T]] [] [F])] 1)
private def t395 : ShortTree := (SN (some (DF 4)) (PL 5 1) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (PL 6 2)) (PL 6 2))) PF) PF)))
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_2119 1 T [F] t395 = true := rfl
private def h397 : HereWit := (DF 4)
private theorem h397_ok : checkHereWit certSigmaS10Tbl st_2119 1 [T] h397 = true := rfl
private def h399 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h399_ok : checkHereWit certSigmaS10Tbl st_2119 1 [T,F] h399 = true := rfl
private def t400 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 4 0)) (PL 4 0)))
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_2119 1 T [T,F,F] t400 = true := rfl
private def t401 : ShortTree := (PL 2 1)
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_2119 1 T [T,F,T] t401 = true := rfl
private def t398 : ShortTree := SN (some h399) t400 t401
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_2119 1 T [T,F] t398 = true := checkShortTree_node_of h399_ok t400_ok t401_ok
private def t402 : ShortTree := (PL 2 1)
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_2119 1 T [T,T] t402 = true := rfl
private def t396 : ShortTree := SN (some h397) t398 t402
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_2119 1 T [T] t396 = true := checkShortTree_node_of h397_ok t398_ok t402_ok
private def t394 : ShortTree := SN none t395 t396
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_2119 1 T [] t394 = true := checkShortTree_node_of rfl t395_ok t396_ok
private theorem st_2119_ok : ∃ st mv, certSigmaS10Tbl.get 2119 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2119) (mv := MF 1 T (LD (BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0)]),(DR 4)])) t394) rfl (checkSigmaMove_freeze_of rfl rfl t394_ok)

private def sl35 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 1)) (PL 4 1)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS10Tbl 2120 sl35 = true := rfl

private def st_2122 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def h405 : HereWit := (DF 4)
private theorem h405_ok : checkHereWit certSigmaS10Tbl st_2122 1 [F] h405 = true := rfl
private def t406 : ShortTree := (PR 2 2)
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [F,F] t406 = true := rfl
private def h408 : HereWit := (DF 4)
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_2122 1 [T,F] h408 = true := rfl
private def t409 : ShortTree := (PR 4 0)
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [F,T,F] t409 = true := rfl
private def h411 : HereWit := (DF 2)
private theorem h411_ok : checkHereWit certSigmaS10Tbl st_2122 1 [T,T,F] h411 = true := rfl
private def h413 : HereWit := (DF 4)
private theorem h413_ok : checkHereWit certSigmaS10Tbl st_2122 1 [F,T,T,F] h413 = true := rfl
private def t414 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 2694 0 2 0 0 [0,1,2,3,4,5,7,6]))) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 2695 0 2 0 0 [0,1,2,3,4,5,7,6])))) PF) PF)) PF)))
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [F,F,T,T,F] t414 = true := rfl
private def t415 : ShortTree := (PR 4 0)
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [T,F,T,T,F] t415 = true := rfl
private def t412 : ShortTree := SN (some h413) t414 t415
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [F,T,T,F] t412 = true := checkShortTree_node_of h413_ok t414_ok t415_ok
private def t416 : ShortTree := PF
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [T,T,T,F] t416 = true := rfl
private def t410 : ShortTree := SN (some h411) t412 t416
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [T,T,F] t410 = true := checkShortTree_node_of h411_ok t412_ok t416_ok
private def t407 : ShortTree := SN (some h408) t409 t410
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [T,F] t407 = true := checkShortTree_node_of h408_ok t409_ok t410_ok
private def t404 : ShortTree := SN (some h405) t406 t407
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [F] t404 = true := checkShortTree_node_of h405_ok t406_ok t407_ok
private def t417 : ShortTree := (PR 4 0)
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [T] t417 = true := rfl
private def t403 : ShortTree := SN none t404 t417
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_2122 1 F [] t403 = true := checkShortTree_node_of rfl t404_ok t417_ok
private theorem st_2122_ok : ∃ st mv, certSigmaS10Tbl.get 2122 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2122) (mv := MF 1 F (LS (SW 2693 1 0 2 0 [4,5,6,0,2,1,3,8,7,9])) t403) rfl (checkSigmaMove_freeze_of rfl rfl t403_ok)

private def st_2123 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 0)
private def t418 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (HS (SW 2697 0 0 0 0 [0,4,1,2,3]))) PF))) PF) PF))) (PL 7 1))) (PL 4 0)) (PL 4 0)))
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_2123 1 T [] t418 = true := rfl
private theorem st_2123_ok : ∃ st mv, certSigmaS10Tbl.get 2123 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2123) (mv := MF 1 T (LS (SW 2696 1 0 0 0 [4,6,7,5,0,1,3,2])) t418) rfl (checkSigmaMove_freeze_of rfl rfl t418_ok)

private def sl36 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 1)) (PL 4 1)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS10Tbl 2124 sl36 = true := rfl

private def st_2125 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 1)
private def t420 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (PL 6 2))) PF) PF)))
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_2125 1 T [F] t420 = true := rfl
private def t421 : ShortTree := (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 2) (PL 4 0)) (PL 4 0))) (PL 2 1)) (PL 2 1))
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_2125 1 T [T] t421 = true := rfl
private def t419 : ShortTree := SN none t420 t421
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_2125 1 T [] t419 = true := checkShortTree_node_of rfl t420_ok t421_ok
private theorem st_2125_ok : ∃ st mv, certSigmaS10Tbl.get 2125 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2125) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t419) rfl (checkSigmaMove_freeze_of rfl rfl t419_ok)

private def sl37 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 1)) (PL 4 1))),
  (MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 1)) (PL 4 1)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS10Tbl 2126 sl37 = true := rfl

private def st_2128 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def t422 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 1) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 1) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 4 1))
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_2128 1 T [] t422 = true := rfl
private theorem st_2128_ok : ∃ st mv, certSigmaS10Tbl.get 2128 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2128) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t422) rfl (checkSigmaMove_freeze_of rfl rfl t422_ok)

private def st_2129 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t423 : ShortTree := (SN none (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (HS (SW 2699 0 1 0 0 [6,0,1,2,7,3,5,4]))) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 5)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SL (DF 6)) PF)) PF) PF)) PF))) PF) (PR 5 2))) (PR 6 0))
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_2129 2 F [] t423 = true := rfl
private theorem st_2129_ok : ∃ st mv, certSigmaS10Tbl.get 2129 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2129) (mv := MF 2 F (LS (SW 2698 0 2 1 0 [0,1,2,6,7,9,8,3,5,4])) t423) rfl (checkSigmaMove_freeze_of rfl rfl t423_ok)

private def sl38 : List SigmaMove := [
  (MF 0 T (LS (SW 2700 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (PL 2 1))) (PL 0 0)) (PL 0 0))))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS10Tbl 2130 sl38 = true := rfl

private def st_2131 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[F]] [] [F])] 3)
private def h426 : HereWit := (DF 6)
private theorem h426_ok : checkHereWit certSigmaS10Tbl st_2131 2 [F] h426 = true := rfl
private def t427 : ShortTree := (PL 6 2)
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [F,F] t427 = true := rfl
private def h429 : HereWit := (DF 1)
private theorem h429_ok : checkHereWit certSigmaS10Tbl st_2131 2 [F,T] h429 = true := rfl
private def t430 : ShortTree := (PL 1 1)
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [F,T,F] t430 = true := rfl
private def h432 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 4),(DR 4),(DR 4),(DR 0),(DR 0),(DR 4)]))
private theorem h432_ok : checkHereWit certSigmaS10Tbl st_2131 2 [F,T,T] h432 = true := rfl
private def h434 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 4),(DR 4),(DR 4),(DR 0),(DR 0),(DR 4)]))
private theorem h434_ok : checkHereWit certSigmaS10Tbl st_2131 2 [F,T,T,F] h434 = true := rfl
private def t435 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 4),(DR 4),(DR 4),(DR 0),(DR 0),(DR 4)]))) (SN (some (DF 1)) (PL 1 1) (PL 6 2)) (PL 6 2)))
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [F,T,T,F,F] t435 = true := rfl
private def t436 : ShortTree := PF
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [F,T,T,F,T] t436 = true := rfl
private def t433 : ShortTree := SN (some h434) t435 t436
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [F,T,T,F] t433 = true := checkShortTree_node_of h434_ok t435_ok t436_ok
private def t437 : ShortTree := PF
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [F,T,T,T] t437 = true := rfl
private def t431 : ShortTree := SN (some h432) t433 t437
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [F,T,T] t431 = true := checkShortTree_node_of h432_ok t433_ok t437_ok
private def t428 : ShortTree := SN (some h429) t430 t431
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [F,T] t428 = true := checkShortTree_node_of h429_ok t430_ok t431_ok
private def t425 : ShortTree := SN (some h426) t427 t428
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [F] t425 = true := checkShortTree_node_of h426_ok t427_ok t428_ok
private def h439 : HereWit := (HS (SW 3796 3 1 0 0 [6,9,8,7,5,3,2,4,0,1]))
private theorem h439_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T] h439 = true := rfl
private def h441_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [T,F,F] [T,T,F,F]),(SF [1] [] [T,F,F] [T,T,F,F]),(SF [3] [] [T,F,F] [F,T,F,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F]] [] [F])] 3)
private def d442_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 4),(DR 0),(DR 0),(DR 4)]
private theorem d442_tl_ok : checkDesubChildren certSigmaS10Tbl h441_st A0 0 F 4 d442_tl = true := rfl
private def d443 : DesubTree := (DR 4)
private theorem d443_ok : checkDesubTree certSigmaS10Tbl h441_st (A0.setP 0 3) d443 = true := rfl
private def d442_l3 : List DesubTree := d443 :: d442_tl
private theorem d442_l3_ok : checkDesubChildren certSigmaS10Tbl h441_st A0 0 F 3 d442_l3 = true := checkDesubChildren_cons_of d443_ok d442_tl_ok
private def d444 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d444_ok : checkDesubTree certSigmaS10Tbl h441_st (A0.setP 0 2) d444 = true := rfl
private def d442_l2 : List DesubTree := d444 :: d442_l3
private theorem d442_l2_ok : checkDesubChildren certSigmaS10Tbl h441_st A0 0 F 2 d442_l2 = true := checkDesubChildren_cons_of d444_ok d442_l3_ok
private def d445 : DesubTree := (DR 0)
private theorem d445_ok : checkDesubTree certSigmaS10Tbl h441_st (A0.setP 0 1) d445 = true := rfl
private def d442_l1 : List DesubTree := d445 :: d442_l2
private theorem d442_l1_ok : checkDesubChildren certSigmaS10Tbl h441_st A0 0 F 1 d442_l1 = true := checkDesubChildren_cons_of d445_ok d442_l2_ok
private def d446 : DesubTree := (DR 0)
private theorem d446_ok : checkDesubTree certSigmaS10Tbl h441_st (A0.setP 0 0) d446 = true := rfl
private def d442_l0 : List DesubTree := d446 :: d442_l1
private theorem d442_l0_ok : checkDesubChildren certSigmaS10Tbl h441_st A0 0 F 0 d442_l0 = true := checkDesubChildren_cons_of d446_ok d442_l1_ok
private def d442 : DesubTree := BP 0 d442_l0
private theorem d442_ok : checkDesubTree certSigmaS10Tbl h441_st A0 d442 = true := checkDesubTree_branchP_of rfl d442_l0_ok
private def h441 : HereWit := HD d442
private theorem h441_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F] h441 = true := checkHereWit_deadDesub_of (st' := h441_st) rfl d442_ok
private def h448 : HereWit := (DF 1)
private theorem h448_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F] h448 = true := rfl
private def t449 : ShortTree := PF
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,F] t449 = true := rfl
private def h451 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 4),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 4),(DR 0),(DR 0),(DR 4)]))
private theorem h451_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F,T] h451 = true := rfl
private def h453 : HereWit := (DF 6)
private theorem h453_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F,T,F] h453 = true := rfl
private def t454 : ShortTree := (PL 6 2)
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,F,F] t454 = true := rfl
private def h456 : HereWit := (DF 1)
private theorem h456_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F,T,F,T] h456 = true := rfl
private def t457 : ShortTree := PF
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,F,T,F] t457 = true := rfl
private def h459 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 4),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 4),(DR 0),(DR 0),(DR 4)]))
private theorem h459_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F,T,F,T,T] h459 = true := rfl
private def h461 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 4),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 4),(DR 0),(DR 0),(DR 4)]))
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F,T,F,T,T,F] h461 = true := rfl
private def t462 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 1) (SN (some (HD (BS 0 [(DL 4),(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]))) (SL (HS (SW 2702 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF)))
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,F,T,T,F,F] t462 = true := rfl
private def t463 : ShortTree := PF
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,F,T,T,F,T] t463 = true := rfl
private def t460 : ShortTree := SN (some h461) t462 t463
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,F,T,T,F] t460 = true := checkShortTree_node_of h461_ok t462_ok t463_ok
private def t464 : ShortTree := PF
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,F,T,T,T] t464 = true := rfl
private def t458 : ShortTree := SN (some h459) t460 t464
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,F,T,T] t458 = true := checkShortTree_node_of h459_ok t460_ok t464_ok
private def t455 : ShortTree := SN (some h456) t457 t458
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,F,T] t455 = true := checkShortTree_node_of h456_ok t457_ok t458_ok
private def t452 : ShortTree := SN (some h453) t454 t455
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,F] t452 = true := checkShortTree_node_of h453_ok t454_ok t455_ok
private def h466 : HereWit := (HD (BS 0 [(DL 4),(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]))
private theorem h466_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F,T,T] h466 = true := rfl
private def h468 : HereWit := (HS (SW 2703 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))
private theorem h468_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F,T,T,F] h468 = true := rfl
private def h470 : HereWit := (DF 1)
private theorem h470_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F,T,T,F,F] h470 = true := rfl
private def t471 : ShortTree := PF
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T,F,F,F] t471 = true := rfl
private def h473 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 4),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 4),(DR 0),(DR 0),(DR 4)]))
private theorem h473_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F,T,T,F,F,T] h473 = true := rfl
private def h475 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 4),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 5),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 4),(DR 0),(DR 0),(DR 4)]))
private theorem h475_ok : checkHereWit certSigmaS10Tbl st_2131 2 [T,F,F,T,T,F,F,T,F] h475 = true := rfl
private def t476 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BS 0 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 4)]))) (SL (DF 1)) (PL 6 2)))
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T,F,F,T,F,F] t476 = true := rfl
private def t477 : ShortTree := PF
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T,F,F,T,F,T] t477 = true := rfl
private def t474 : ShortTree := SN (some h475) t476 t477
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T,F,F,T,F] t474 = true := checkShortTree_node_of h475_ok t476_ok t477_ok
private def t478 : ShortTree := PF
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T,F,F,T,T] t478 = true := rfl
private def t472 : ShortTree := SN (some h473) t474 t478
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T,F,F,T] t472 = true := checkShortTree_node_of h473_ok t474_ok t478_ok
private def t469 : ShortTree := SN (some h470) t471 t472
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T,F,F] t469 = true := checkShortTree_node_of h470_ok t471_ok t472_ok
private def t479 : ShortTree := PF
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T,F,T] t479 = true := rfl
private def t467 : ShortTree := SN (some h468) t469 t479
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T,F] t467 = true := checkShortTree_node_of h468_ok t469_ok t479_ok
private def t480 : ShortTree := PF
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T,T] t480 = true := rfl
private def t465 : ShortTree := SN (some h466) t467 t480
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T,T] t465 = true := checkShortTree_node_of h466_ok t467_ok t480_ok
private def t450 : ShortTree := SN (some h451) t452 t465
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F,T] t450 = true := checkShortTree_node_of h451_ok t452_ok t465_ok
private def t447 : ShortTree := SN (some h448) t449 t450
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,F] t447 = true := checkShortTree_node_of h448_ok t449_ok t450_ok
private def t481 : ShortTree := (PL 1 1)
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F,T] t481 = true := rfl
private def t440 : ShortTree := SN (some h441) t447 t481
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,F] t440 = true := checkShortTree_node_of h441_ok t447_ok t481_ok
private def t482 : ShortTree := (PL 1 1)
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T,T] t482 = true := rfl
private def t438 : ShortTree := SN (some h439) t440 t482
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [T] t438 = true := checkShortTree_node_of h439_ok t440_ok t482_ok
private def t424 : ShortTree := SN none t425 t438
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_2131 2 T [] t424 = true := checkShortTree_node_of rfl t425_ok t438_ok
private theorem st_2131_ok : ∃ st mv, certSigmaS10Tbl.get 2131 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2131) (mv := MF 2 T (LS (SW 2701 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) t424) rfl (checkSigmaMove_freeze_of rfl rfl t424_ok)

private def st_2132 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T] [F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def t484 : ShortTree := (SN (some (DF 5)) (PL 5 1) (SN (some (DF 6)) (PL 6 0) (SN (some (HD (BS 0 [(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 6 0) (PL 5 1)) (PL 5 1))) PF) PF)))
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_2132 2 T [F] t484 = true := rfl
private def t485 : ShortTree := (SN (some (HS (SW 3809 0 1 0 0 [0,6,1,2,7,3,4,5]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (HD (BS 0 [(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 5)) (PL 5 1) (PL 9 1)) (PL 9 1))) (PL 6 0)) (PL 6 0))
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_2132 2 T [T] t485 = true := rfl
private def t483 : ShortTree := SN none t484 t485
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_2132 2 T [] t483 = true := checkShortTree_node_of rfl t484_ok t485_ok
private theorem st_2132_ok : ∃ st mv, certSigmaS10Tbl.get 2132 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2132) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 7 0),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DG 7 0),(DR 6),(DR 6)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t483) rfl (checkSigmaMove_freeze_of rfl rfl t483_ok)

private def sl39 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS10Tbl 2133 sl39 = true := rfl

private def sl40 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS10Tbl 2134 sl40 = true := rfl

private def st_2135 : SState := (SS [(SF [0] [] [F,T,T] [F,F,T,T]),(SF [0,0] [[F,F,T,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T] [T,F,T,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T]] [] [T])] 1)
private def lst_2135 : SState := ⟨st_2135.frags, setBit4 st_2135.lmask 1⟩
private def d486_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d486_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2135 A0 0 F 1 d486_tl = true := rfl
private def d487_tl : List DesubTree := [(DG 2 0),(BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d487_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2135 (A0.setP 0 0) 1 T 4 d487_tl = true := rfl
private def d488 : DesubTree := (BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])
private theorem d488_ok : checkDesubTree certSigmaS10Tbl lst_2135 ((A0.setP 0 0).setS 1 3) d488 = true := rfl
private def d487_l3 : List DesubTree := d488 :: d487_tl
private theorem d487_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2135 (A0.setP 0 0) 1 T 3 d487_l3 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d489 : DesubTree := (DG 2 0)
private theorem d489_ok : checkDesubTree certSigmaS10Tbl lst_2135 ((A0.setP 0 0).setS 1 2) d489 = true := rfl
private def d487_l2 : List DesubTree := d489 :: d487_l3
private theorem d487_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2135 (A0.setP 0 0) 1 T 2 d487_l2 = true := checkDesubChildren_cons_of d489_ok d487_l3_ok
private def d490 : DesubTree := (DG 2 0)
private theorem d490_ok : checkDesubTree certSigmaS10Tbl lst_2135 ((A0.setP 0 0).setS 1 1) d490 = true := rfl
private def d487_l1 : List DesubTree := d490 :: d487_l2
private theorem d487_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2135 (A0.setP 0 0) 1 T 1 d487_l1 = true := checkDesubChildren_cons_of d490_ok d487_l2_ok
private def d491 : DesubTree := (DG 2 0)
private theorem d491_ok : checkDesubTree certSigmaS10Tbl lst_2135 ((A0.setP 0 0).setS 1 0) d491 = true := rfl
private def d487_l0 : List DesubTree := d491 :: d487_l1
private theorem d487_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2135 (A0.setP 0 0) 1 T 0 d487_l0 = true := checkDesubChildren_cons_of d491_ok d487_l1_ok
private def d487 : DesubTree := BS 1 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS10Tbl lst_2135 (A0.setP 0 0) d487 = true := checkDesubTree_branchS_of rfl d487_l0_ok
private def d486_l0 : List DesubTree := d487 :: d486_tl
private theorem d486_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2135 A0 0 F 0 d486_l0 = true := checkDesubChildren_cons_of d487_ok d486_tl_ok
private def d486 : DesubTree := BP 0 d486_l0
private theorem d486_ok : checkDesubTree certSigmaS10Tbl lst_2135 A0 d486 = true := checkDesubTree_branchP_of rfl d486_l0_ok
private def t492 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (PL 5 1)) (PL 5 1))
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_2135 1 T [] t492 = true := rfl
private theorem st_2135_ok : ∃ st mv, certSigmaS10Tbl.get 2135 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2135) (mv := MF 1 T (LD d486) t492) rfl (checkSigmaMove_freeze_of rfl d486_ok t492_ok)

private def st_2136 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T])] 1)
private def lst_2136 : SState := ⟨st_2136.frags, setBit4 st_2136.lmask 1⟩
private def d493_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d493_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2136 A0 0 F 1 d493_tl = true := rfl
private def d494_tl : List DesubTree := [(DG 2 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d494_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2136 (A0.setP 0 0) 1 T 4 d494_tl = true := rfl
private def d495 : DesubTree := (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d495_ok : checkDesubTree certSigmaS10Tbl lst_2136 ((A0.setP 0 0).setS 1 3) d495 = true := rfl
private def d494_l3 : List DesubTree := d495 :: d494_tl
private theorem d494_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2136 (A0.setP 0 0) 1 T 3 d494_l3 = true := checkDesubChildren_cons_of d495_ok d494_tl_ok
private def d496 : DesubTree := (DG 2 0)
private theorem d496_ok : checkDesubTree certSigmaS10Tbl lst_2136 ((A0.setP 0 0).setS 1 2) d496 = true := rfl
private def d494_l2 : List DesubTree := d496 :: d494_l3
private theorem d494_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2136 (A0.setP 0 0) 1 T 2 d494_l2 = true := checkDesubChildren_cons_of d496_ok d494_l3_ok
private def d497 : DesubTree := (DG 2 0)
private theorem d497_ok : checkDesubTree certSigmaS10Tbl lst_2136 ((A0.setP 0 0).setS 1 1) d497 = true := rfl
private def d494_l1 : List DesubTree := d497 :: d494_l2
private theorem d494_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2136 (A0.setP 0 0) 1 T 1 d494_l1 = true := checkDesubChildren_cons_of d497_ok d494_l2_ok
private def d498 : DesubTree := (DG 2 0)
private theorem d498_ok : checkDesubTree certSigmaS10Tbl lst_2136 ((A0.setP 0 0).setS 1 0) d498 = true := rfl
private def d494_l0 : List DesubTree := d498 :: d494_l1
private theorem d494_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2136 (A0.setP 0 0) 1 T 0 d494_l0 = true := checkDesubChildren_cons_of d498_ok d494_l1_ok
private def d494 : DesubTree := BS 1 d494_l0
private theorem d494_ok : checkDesubTree certSigmaS10Tbl lst_2136 (A0.setP 0 0) d494 = true := checkDesubTree_branchS_of rfl d494_l0_ok
private def d493_l0 : List DesubTree := d494 :: d493_tl
private theorem d493_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2136 A0 0 F 0 d493_l0 = true := checkDesubChildren_cons_of d494_ok d493_tl_ok
private def d493 : DesubTree := BP 0 d493_l0
private theorem d493_ok : checkDesubTree certSigmaS10Tbl lst_2136 A0 d493 = true := checkDesubTree_branchP_of rfl d493_l0_ok
private def t499 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (PL 5 1)) (PL 5 1))
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_2136 1 T [] t499 = true := rfl
private theorem st_2136_ok : ∃ st mv, certSigmaS10Tbl.get 2136 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2136) (mv := MF 1 T (LD d493) t499) rfl (checkSigmaMove_freeze_of rfl d493_ok t499_ok)

private def st_2137 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T] [F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T]] [] [F])] 1)
private def t501 : ShortTree := (SN (some (DF 5)) (PL 5 1) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 6 0) (PL 5 1)) (PL 5 1))) PF) PF)))
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_2137 2 T [F] t501 = true := rfl
private def t502 : ShortTree := (SN (some (DF 6)) (SN (some (HD (BS 0 [(DL 6),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) (PL 5 1) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0))
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_2137 2 T [T] t502 = true := rfl
private def t500 : ShortTree := SN none t501 t502
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_2137 2 T [] t500 = true := checkShortTree_node_of rfl t501_ok t502_ok
private theorem st_2137_ok : ∃ st mv, certSigmaS10Tbl.get 2137 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2137) (mv := MF 2 T (LD (BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DG 7 0),(DL 0),(DL 0),(DL 0),(DG 7 0),(DL 0),(DL 0),(DG 7 0),(DL 0),(DL 0),(DL 0)]),(DR 6)])) t500) rfl (checkSigmaMove_freeze_of rfl rfl t500_ok)

private def sl41 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 5 1)) (PL 5 1)))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS10Tbl 2138 sl41 = true := rfl

private def st_2139 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def h505 : HereWit := (DF 5)
private theorem h505_ok : checkHereWit certSigmaS10Tbl st_2139 2 [F] h505 = true := rfl
private def t506 : ShortTree := (PR 5 2)
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [F,F] t506 = true := rfl
private def h508 : HereWit := (DF 6)
private theorem h508_ok : checkHereWit certSigmaS10Tbl st_2139 2 [T,F] h508 = true := rfl
private def t509 : ShortTree := (PR 6 0)
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [F,T,F] t509 = true := rfl
private def h511 : HereWit := (DF 6)
private theorem h511_ok : checkHereWit certSigmaS10Tbl st_2139 2 [T,T,F] h511 = true := rfl
private def h513 : HereWit := (DF 6)
private theorem h513_ok : checkHereWit certSigmaS10Tbl st_2139 2 [F,T,T,F] h513 = true := rfl
private def t514 : ShortTree := (SN (some (DF 5)) PF (SN (some (HS (SW 2705 0 1 0 0 [0,6,1,2,7,3,4,5]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 5)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (HS (SW 2706 0 1 0 0 [0,6,1,2,7,3,4,5])))) PF) PF)) PF)))
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [F,F,T,T,F] t514 = true := rfl
private def t515 : ShortTree := (PR 6 0)
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [T,F,T,T,F] t515 = true := rfl
private def t512 : ShortTree := SN (some h513) t514 t515
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [F,T,T,F] t512 = true := checkShortTree_node_of h513_ok t514_ok t515_ok
private def t516 : ShortTree := PF
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [T,T,T,F] t516 = true := rfl
private def t510 : ShortTree := SN (some h511) t512 t516
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [T,T,F] t510 = true := checkShortTree_node_of h511_ok t512_ok t516_ok
private def t507 : ShortTree := SN (some h508) t509 t510
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [T,F] t507 = true := checkShortTree_node_of h508_ok t509_ok t510_ok
private def t504 : ShortTree := SN (some h505) t506 t507
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [F] t504 = true := checkShortTree_node_of h505_ok t506_ok t507_ok
private def t517 : ShortTree := (PR 6 0)
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [T] t517 = true := rfl
private def t503 : ShortTree := SN none t504 t517
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_2139 2 F [] t503 = true := checkShortTree_node_of rfl t504_ok t517_ok
private theorem st_2139_ok : ∃ st mv, certSigmaS10Tbl.get 2139 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2139) (mv := MF 2 F (LS (SW 2704 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t503) rfl (checkSigmaMove_freeze_of rfl rfl t503_ok)

private def st_2140 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 0)
private def t518 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 2708 1 0 0 0 [0,1,3,2,4]))) PF))) PF) PF))) (PL 2 1))) (PL 0 0)) (PL 0 0)))
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_2140 0 T [] t518 = true := rfl
private theorem st_2140_ok : ∃ st mv, certSigmaS10Tbl.get 2140 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2140) (mv := MF 0 T (LS (SW 2707 0 1 0 0 [0,1,2,3,4,5,6,7])) t518) rfl (checkSigmaMove_freeze_of rfl rfl t518_ok)

private def sl42 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 5 1)) (PL 5 1)))
]
private theorem sl42_ok : checkSigmaMoveSlice certSigmaS10Tbl 2141 sl42 = true := rfl

private def st_2142 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 1)
private def t520 : ShortTree := (SN (some (DF 5)) (PL 5 1) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PL 6 0) (PL 5 1))) PF) PF)))
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_2142 2 T [F] t520 = true := rfl
private def t521 : ShortTree := (SN (some (DF 6)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) (PL 5 1) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0))
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_2142 2 T [T] t521 = true := rfl
private def t519 : ShortTree := SN none t520 t521
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_2142 2 T [] t519 = true := checkShortTree_node_of rfl t520_ok t521_ok
private theorem st_2142_ok : ∃ st mv, certSigmaS10Tbl.get 2142 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2142) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(BP 2 [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DG 7 0),(DR 6)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t519) rfl (checkSigmaMove_freeze_of rfl rfl t519_ok)

private def sl43 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 5 1)) (PL 5 1))),
  (MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 5 1)) (PL 5 1)))
]
private theorem sl43_ok : checkSigmaMoveSlice certSigmaS10Tbl 2143 sl43 = true := rfl

private def st_2145 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def t522 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 5)) (PL 5 1) (SN (some (DF 5)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 5 1) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 5 1))
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_2145 1 T [] t522 = true := rfl
private theorem st_2145_ok : ∃ st mv, certSigmaS10Tbl.get 2145 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2145) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t522) rfl (checkSigmaMove_freeze_of rfl rfl t522_ok)

private def st_2146 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t523 : ShortTree := (SN none (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2140 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 7 0))
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_2146 2 F [] t523 = true := rfl
private theorem st_2146_ok : ∃ st mv, certSigmaS10Tbl.get 2146 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2146) (mv := MF 2 F (LS (SW 2709 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t523) rfl (checkSigmaMove_freeze_of rfl rfl t523_ok)

private def sl44 : List SigmaMove := [
  (MF 0 T (LS (SW 2710 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 1 1) (PL 2 1))) (PL 0 0)) (PL 0 0))))
]
private theorem sl44_ok : checkSigmaMoveSlice certSigmaS10Tbl 2147 sl44 = true := rfl

private def st_2148 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F])] 3)
private def h526 : HereWit := (DF 7)
private theorem h526_ok : checkHereWit certSigmaS10Tbl st_2148 2 [F] h526 = true := rfl
private def t527 : ShortTree := (PL 7 2)
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [F,F] t527 = true := rfl
private def h529 : HereWit := (DF 1)
private theorem h529_ok : checkHereWit certSigmaS10Tbl st_2148 2 [F,T] h529 = true := rfl
private def t530 : ShortTree := (PL 1 1)
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [F,T,F] t530 = true := rfl
private def h532 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 5),(DR 5),(DR 5),(DR 0),(DR 0),(DR 5)]))
private theorem h532_ok : checkHereWit certSigmaS10Tbl st_2148 2 [F,T,T] h532 = true := rfl
private def h534 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DR 5),(DR 5),(DR 5),(DR 0),(DR 0),(DR 5)]))
private theorem h534_ok : checkHereWit certSigmaS10Tbl st_2148 2 [F,T,T,F] h534 = true := rfl
private def t535 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DR 5),(DR 5),(DR 5),(DR 0),(DR 0),(DR 5)]))) (SN (some (DF 1)) (PL 1 1) (PL 7 2)) (PL 7 2)))
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [F,T,T,F,F] t535 = true := rfl
private def t536 : ShortTree := PF
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [F,T,T,F,T] t536 = true := rfl
private def t533 : ShortTree := SN (some h534) t535 t536
private theorem t533_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [F,T,T,F] t533 = true := checkShortTree_node_of h534_ok t535_ok t536_ok
private def t537 : ShortTree := PF
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [F,T,T,T] t537 = true := rfl
private def t531 : ShortTree := SN (some h532) t533 t537
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [F,T,T] t531 = true := checkShortTree_node_of h532_ok t533_ok t537_ok
private def t528 : ShortTree := SN (some h529) t530 t531
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [F,T] t528 = true := checkShortTree_node_of h529_ok t530_ok t531_ok
private def t525 : ShortTree := SN (some h526) t527 t528
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [F] t525 = true := checkShortTree_node_of h526_ok t527_ok t528_ok
private def h539 : HereWit := (HS (SW 3798 3 0 1 0 [7,8,9,5,2,1,0,6,4,3]))
private theorem h539_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T] h539 = true := rfl
private def h541_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [T,F,F] [T,T,F,F]),(SF [1] [] [T,F,F] [T,T,F,F]),(SF [3] [] [T,F,F] [F,T,F,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F])] 3)
private def d542_tl : List DesubTree := [(DR 5),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DR 5),(DR 0),(DR 0),(DR 5)]
private theorem d542_tl_ok : checkDesubChildren certSigmaS10Tbl h541_st A0 0 F 3 d542_tl = true := rfl
private def d543 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 3 0),(DG 0 0),(DG 0 0),(DG 3 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d543_ok : checkDesubTree certSigmaS10Tbl h541_st (A0.setP 0 2) d543 = true := rfl
private def d542_l2 : List DesubTree := d543 :: d542_tl
private theorem d542_l2_ok : checkDesubChildren certSigmaS10Tbl h541_st A0 0 F 2 d542_l2 = true := checkDesubChildren_cons_of d543_ok d542_tl_ok
private def d544 : DesubTree := (DR 0)
private theorem d544_ok : checkDesubTree certSigmaS10Tbl h541_st (A0.setP 0 1) d544 = true := rfl
private def d542_l1 : List DesubTree := d544 :: d542_l2
private theorem d542_l1_ok : checkDesubChildren certSigmaS10Tbl h541_st A0 0 F 1 d542_l1 = true := checkDesubChildren_cons_of d544_ok d542_l2_ok
private def d545 : DesubTree := (DR 0)
private theorem d545_ok : checkDesubTree certSigmaS10Tbl h541_st (A0.setP 0 0) d545 = true := rfl
private def d542_l0 : List DesubTree := d545 :: d542_l1
private theorem d542_l0_ok : checkDesubChildren certSigmaS10Tbl h541_st A0 0 F 0 d542_l0 = true := checkDesubChildren_cons_of d545_ok d542_l1_ok
private def d542 : DesubTree := BP 0 d542_l0
private theorem d542_ok : checkDesubTree certSigmaS10Tbl h541_st A0 d542 = true := checkDesubTree_branchP_of rfl d542_l0_ok
private def h541 : HereWit := HD d542
private theorem h541_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F] h541 = true := checkHereWit_deadDesub_of (st' := h541_st) rfl d542_ok
private def h547 : HereWit := (DF 1)
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F] h547 = true := rfl
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,F] t548 = true := rfl
private def h550_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [1] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [3] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F])] 3)
private def d551_tl : List DesubTree := [(DR 5),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DR 5),(DR 0),(DR 0),(DR 5)]
private theorem d551_tl_ok : checkDesubChildren certSigmaS10Tbl h550_st A0 0 F 3 d551_tl = true := rfl
private def d552 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d552_ok : checkDesubTree certSigmaS10Tbl h550_st (A0.setP 0 2) d552 = true := rfl
private def d551_l2 : List DesubTree := d552 :: d551_tl
private theorem d551_l2_ok : checkDesubChildren certSigmaS10Tbl h550_st A0 0 F 2 d551_l2 = true := checkDesubChildren_cons_of d552_ok d551_tl_ok
private def d553 : DesubTree := (DR 0)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl h550_st (A0.setP 0 1) d553 = true := rfl
private def d551_l1 : List DesubTree := d553 :: d551_l2
private theorem d551_l1_ok : checkDesubChildren certSigmaS10Tbl h550_st A0 0 F 1 d551_l1 = true := checkDesubChildren_cons_of d553_ok d551_l2_ok
private def d554 : DesubTree := (DR 0)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl h550_st (A0.setP 0 0) d554 = true := rfl
private def d551_l0 : List DesubTree := d554 :: d551_l1
private theorem d551_l0_ok : checkDesubChildren certSigmaS10Tbl h550_st A0 0 F 0 d551_l0 = true := checkDesubChildren_cons_of d554_ok d551_l1_ok
private def d551 : DesubTree := BP 0 d551_l0
private theorem d551_ok : checkDesubTree certSigmaS10Tbl h550_st A0 d551 = true := checkDesubTree_branchP_of rfl d551_l0_ok
private def h550 : HereWit := HD d551
private theorem h550_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T] h550 = true := checkHereWit_deadDesub_of (st' := h550_st) rfl d551_ok
private def h556 : HereWit := (DF 7)
private theorem h556_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T,F] h556 = true := rfl
private def t557 : ShortTree := (PL 7 2)
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F,F] t557 = true := rfl
private def h559 : HereWit := (DF 1)
private theorem h559_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T,F,T] h559 = true := rfl
private def t560 : ShortTree := PF
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F,T,F] t560 = true := rfl
private def h562 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 5),(DR 5),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 5),(DR 0),(DR 0),(DR 5)]))
private theorem h562_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T,F,T,T] h562 = true := rfl
private def h564 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 5),(DR 5),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DR 5),(DR 0),(DR 0),(DR 5)]))
private theorem h564_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T,F,T,T,F] h564 = true := rfl
private def h566 : HereWit := (DF 1)
private theorem h566_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T,F,T,T,F,F] h566 = true := rfl
private def t567 : ShortTree := PF
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F,T,T,F,F,F] t567 = true := rfl
private def t568 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (HD (BS 0 [(DL 5),(DL 5),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 6),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]))) (SL (HS (SW 2712 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF))
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F,T,T,F,F,T] t568 = true := rfl
private def t565 : ShortTree := SN (some h566) t567 t568
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F,T,T,F,F] t565 = true := checkShortTree_node_of h566_ok t567_ok t568_ok
private def t569 : ShortTree := PF
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F,T,T,F,T] t569 = true := rfl
private def t563 : ShortTree := SN (some h564) t565 t569
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F,T,T,F] t563 = true := checkShortTree_node_of h564_ok t565_ok t569_ok
private def t570 : ShortTree := PF
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F,T,T,T] t570 = true := rfl
private def t561 : ShortTree := SN (some h562) t563 t570
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F,T,T] t561 = true := checkShortTree_node_of h562_ok t563_ok t570_ok
private def t558 : ShortTree := SN (some h559) t560 t561
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F,T] t558 = true := checkShortTree_node_of h559_ok t560_ok t561_ok
private def t555 : ShortTree := SN (some h556) t557 t558
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,F] t555 = true := checkShortTree_node_of h556_ok t557_ok t558_ok
private def h572 : HereWit := (HD (BS 0 [(DL 5),(DL 5),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 6),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)]))
private theorem h572_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T,T] h572 = true := rfl
private def h574 : HereWit := (HS (SW 2713 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))
private theorem h574_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T,T,F] h574 = true := rfl
private def h576 : HereWit := (DF 1)
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T,T,F,F] h576 = true := rfl
private def t577 : ShortTree := PF
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T,F,F,F] t577 = true := rfl
private def h579 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 5),(DR 5),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 5),(DR 0),(DR 0),(DR 5)]))
private theorem h579_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T,T,F,F,T] h579 = true := rfl
private def h581 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 5),(DR 5),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DR 5),(DR 0),(DR 0),(DR 5)]))
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_2148 2 [T,F,F,T,T,F,F,T,F] h581 = true := rfl
private def t582 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BS 0 [(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 6),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 5)]))) (SL (DF 1)) (PL 7 2)))
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T,F,F,T,F,F] t582 = true := rfl
private def t583 : ShortTree := PF
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T,F,F,T,F,T] t583 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T,F,F,T,F] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t584 : ShortTree := PF
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T,F,F,T,T] t584 = true := rfl
private def t578 : ShortTree := SN (some h579) t580 t584
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T,F,F,T] t578 = true := checkShortTree_node_of h579_ok t580_ok t584_ok
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T,F,F] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def t585 : ShortTree := PF
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T,F,T] t585 = true := rfl
private def t573 : ShortTree := SN (some h574) t575 t585
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T,F] t573 = true := checkShortTree_node_of h574_ok t575_ok t585_ok
private def t586 : ShortTree := PF
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T,T] t586 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t586
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T,T] t571 = true := checkShortTree_node_of h572_ok t573_ok t586_ok
private def t549 : ShortTree := SN (some h550) t555 t571
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F,T] t549 = true := checkShortTree_node_of h550_ok t555_ok t571_ok
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,F] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t587 : ShortTree := (PL 1 1)
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F,T] t587 = true := rfl
private def t540 : ShortTree := SN (some h541) t546 t587
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,F] t540 = true := checkShortTree_node_of h541_ok t546_ok t587_ok
private def t588 : ShortTree := (PL 1 1)
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T,T] t588 = true := rfl
private def t538 : ShortTree := SN (some h539) t540 t588
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [T] t538 = true := checkShortTree_node_of h539_ok t540_ok t588_ok
private def t524 : ShortTree := SN none t525 t538
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_2148 2 T [] t524 = true := checkShortTree_node_of rfl t525_ok t538_ok
private theorem st_2148_ok : ∃ st mv, certSigmaS10Tbl.get 2148 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2148) (mv := MF 2 T (LS (SW 2711 2 0 1 3 [5,6,7,1,0,2,3,4,8,9])) t524) rfl (checkSigmaMove_freeze_of rfl rfl t524_ok)

private def st_2149 : SState := (SS [(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T] [F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def lst_2149 : SState := ⟨st_2149.frags, setBit4 st_2149.lmask 1⟩
private def d589_tl : List DesubTree := [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 1 1),(DG 1 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DR 3),(DR 3)]
private theorem d589_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2149 A0 1 F 1 d589_tl = true := rfl
private def d590_tl : List DesubTree := [(DG 1 1),(BS 1 [(DG 5 0),(DL 3),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d590_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2149 (A0.setP 1 0) 0 T 4 d590_tl = true := rfl
private def d591 : DesubTree := (BS 1 [(DG 5 0),(DL 3),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)])
private theorem d591_ok : checkDesubTree certSigmaS10Tbl lst_2149 ((A0.setP 1 0).setS 0 3) d591 = true := rfl
private def d590_l3 : List DesubTree := d591 :: d590_tl
private theorem d590_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2149 (A0.setP 1 0) 0 T 3 d590_l3 = true := checkDesubChildren_cons_of d591_ok d590_tl_ok
private def d592 : DesubTree := (DG 1 1)
private theorem d592_ok : checkDesubTree certSigmaS10Tbl lst_2149 ((A0.setP 1 0).setS 0 2) d592 = true := rfl
private def d590_l2 : List DesubTree := d592 :: d590_l3
private theorem d590_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2149 (A0.setP 1 0) 0 T 2 d590_l2 = true := checkDesubChildren_cons_of d592_ok d590_l3_ok
private def d593 : DesubTree := (DG 1 1)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl lst_2149 ((A0.setP 1 0).setS 0 1) d593 = true := rfl
private def d590_l1 : List DesubTree := d593 :: d590_l2
private theorem d590_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2149 (A0.setP 1 0) 0 T 1 d590_l1 = true := checkDesubChildren_cons_of d593_ok d590_l2_ok
private def d594 : DesubTree := (DG 1 1)
private theorem d594_ok : checkDesubTree certSigmaS10Tbl lst_2149 ((A0.setP 1 0).setS 0 0) d594 = true := rfl
private def d590_l0 : List DesubTree := d594 :: d590_l1
private theorem d590_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2149 (A0.setP 1 0) 0 T 0 d590_l0 = true := checkDesubChildren_cons_of d594_ok d590_l1_ok
private def d590 : DesubTree := BS 0 d590_l0
private theorem d590_ok : checkDesubTree certSigmaS10Tbl lst_2149 (A0.setP 1 0) d590 = true := checkDesubTree_branchS_of rfl d590_l0_ok
private def d589_l0 : List DesubTree := d590 :: d589_tl
private theorem d589_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2149 A0 1 F 0 d589_l0 = true := checkDesubChildren_cons_of d590_ok d589_tl_ok
private def d589 : DesubTree := BP 1 d589_l0
private theorem d589_ok : checkDesubTree certSigmaS10Tbl lst_2149 A0 d589 = true := checkDesubTree_branchP_of rfl d589_l0_ok
private def t596 : ShortTree := (SN (some (DF 3)) (PL 6 2) (SN (some (DF 1)) (PL 1 1) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 1)) (PL 1 1) (PL 6 2)) (PL 6 2))) PF) PF)))
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_2149 1 T [F] t596 = true := rfl
private def h598 : HereWit := (HS (SW 3808 2 0 0 0 [5,4,7,6,3,2,0,1]))
private theorem h598_ok : checkHereWit certSigmaS10Tbl st_2149 1 [T] h598 = true := rfl
private def h600 : HereWit := (DF 3)
private theorem h600_ok : checkHereWit certSigmaS10Tbl st_2149 1 [T,F] h600 = true := rfl
private def t601 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 3)) (PL 6 2) (PL 5 1)) (PL 5 1)))
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_2149 1 T [T,F,F] t601 = true := rfl
private def t602 : ShortTree := (PL 1 1)
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_2149 1 T [T,F,T] t602 = true := rfl
private def t599 : ShortTree := SN (some h600) t601 t602
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_2149 1 T [T,F] t599 = true := checkShortTree_node_of h600_ok t601_ok t602_ok
private def t603 : ShortTree := (PL 1 1)
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_2149 1 T [T,T] t603 = true := rfl
private def t597 : ShortTree := SN (some h598) t599 t603
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_2149 1 T [T] t597 = true := checkShortTree_node_of h598_ok t599_ok t603_ok
private def t595 : ShortTree := SN none t596 t597
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_2149 1 T [] t595 = true := checkShortTree_node_of rfl t596_ok t597_ok
private theorem st_2149_ok : ∃ st mv, certSigmaS10Tbl.get 2149 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2149) (mv := MF 1 T (LD d589) t595) rfl (checkSigmaMove_freeze_of rfl d589_ok t595_ok)

private def st_2150 : SState := (SS [(SF [0,0] [[T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T,T] [F,F,T,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T] [F,F,T,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T]] [] [F])] 1)
private def lst_2150 : SState := ⟨st_2150.frags, setBit4 st_2150.lmask 1⟩
private def d604_tl : List DesubTree := [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3)]
private theorem d604_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2150 A0 1 F 1 d604_tl = true := rfl
private def d605_tl : List DesubTree := [(DG 1 1),(BS 1 [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d605_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2150 (A0.setP 1 0) 0 T 4 d605_tl = true := rfl
private def d606 : DesubTree := (BS 1 [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)])
private theorem d606_ok : checkDesubTree certSigmaS10Tbl lst_2150 ((A0.setP 1 0).setS 0 3) d606 = true := rfl
private def d605_l3 : List DesubTree := d606 :: d605_tl
private theorem d605_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2150 (A0.setP 1 0) 0 T 3 d605_l3 = true := checkDesubChildren_cons_of d606_ok d605_tl_ok
private def d607 : DesubTree := (DG 1 1)
private theorem d607_ok : checkDesubTree certSigmaS10Tbl lst_2150 ((A0.setP 1 0).setS 0 2) d607 = true := rfl
private def d605_l2 : List DesubTree := d607 :: d605_l3
private theorem d605_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2150 (A0.setP 1 0) 0 T 2 d605_l2 = true := checkDesubChildren_cons_of d607_ok d605_l3_ok
private def d608 : DesubTree := (DG 1 1)
private theorem d608_ok : checkDesubTree certSigmaS10Tbl lst_2150 ((A0.setP 1 0).setS 0 1) d608 = true := rfl
private def d605_l1 : List DesubTree := d608 :: d605_l2
private theorem d605_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2150 (A0.setP 1 0) 0 T 1 d605_l1 = true := checkDesubChildren_cons_of d608_ok d605_l2_ok
private def d609 : DesubTree := (DG 1 1)
private theorem d609_ok : checkDesubTree certSigmaS10Tbl lst_2150 ((A0.setP 1 0).setS 0 0) d609 = true := rfl
private def d605_l0 : List DesubTree := d609 :: d605_l1
private theorem d605_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2150 (A0.setP 1 0) 0 T 0 d605_l0 = true := checkDesubChildren_cons_of d609_ok d605_l1_ok
private def d605 : DesubTree := BS 0 d605_l0
private theorem d605_ok : checkDesubTree certSigmaS10Tbl lst_2150 (A0.setP 1 0) d605 = true := checkDesubTree_branchS_of rfl d605_l0_ok
private def d604_l0 : List DesubTree := d605 :: d604_tl
private theorem d604_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2150 A0 1 F 0 d604_l0 = true := checkDesubChildren_cons_of d605_ok d604_tl_ok
private def d604 : DesubTree := BP 1 d604_l0
private theorem d604_ok : checkDesubTree certSigmaS10Tbl lst_2150 A0 d604 = true := checkDesubTree_branchP_of rfl d604_l0_ok
private def t610 : ShortTree := (SN none (SN (some (DF 3)) (PL 6 2) (PL 3 0)) (PL 3 0))
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_2150 1 T [] t610 = true := rfl
private theorem st_2150_ok : ∃ st mv, certSigmaS10Tbl.get 2150 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2150) (mv := MF 1 T (LD d604) t610) rfl (checkSigmaMove_freeze_of rfl d604_ok t610_ok)

private def st_2151 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 1)
private def lst_2151 : SState := ⟨st_2151.frags, setBit4 st_2151.lmask 1⟩
private def d611_tl : List DesubTree := [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3)]
private theorem d611_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2151 A0 1 F 1 d611_tl = true := rfl
private def d612_tl : List DesubTree := [(DG 1 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d612_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2151 (A0.setP 1 0) 0 T 4 d612_tl = true := rfl
private def d613 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DL 3),(DL 3)])
private theorem d613_ok : checkDesubTree certSigmaS10Tbl lst_2151 ((A0.setP 1 0).setS 0 3) d613 = true := rfl
private def d612_l3 : List DesubTree := d613 :: d612_tl
private theorem d612_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2151 (A0.setP 1 0) 0 T 3 d612_l3 = true := checkDesubChildren_cons_of d613_ok d612_tl_ok
private def d614 : DesubTree := (DG 1 1)
private theorem d614_ok : checkDesubTree certSigmaS10Tbl lst_2151 ((A0.setP 1 0).setS 0 2) d614 = true := rfl
private def d612_l2 : List DesubTree := d614 :: d612_l3
private theorem d612_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2151 (A0.setP 1 0) 0 T 2 d612_l2 = true := checkDesubChildren_cons_of d614_ok d612_l3_ok
private def d615 : DesubTree := (DG 1 1)
private theorem d615_ok : checkDesubTree certSigmaS10Tbl lst_2151 ((A0.setP 1 0).setS 0 1) d615 = true := rfl
private def d612_l1 : List DesubTree := d615 :: d612_l2
private theorem d612_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2151 (A0.setP 1 0) 0 T 1 d612_l1 = true := checkDesubChildren_cons_of d615_ok d612_l2_ok
private def d616 : DesubTree := (DG 1 1)
private theorem d616_ok : checkDesubTree certSigmaS10Tbl lst_2151 ((A0.setP 1 0).setS 0 0) d616 = true := rfl
private def d612_l0 : List DesubTree := d616 :: d612_l1
private theorem d612_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2151 (A0.setP 1 0) 0 T 0 d612_l0 = true := checkDesubChildren_cons_of d616_ok d612_l1_ok
private def d612 : DesubTree := BS 0 d612_l0
private theorem d612_ok : checkDesubTree certSigmaS10Tbl lst_2151 (A0.setP 1 0) d612 = true := checkDesubTree_branchS_of rfl d612_l0_ok
private def d611_l0 : List DesubTree := d612 :: d611_tl
private theorem d611_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2151 A0 1 F 0 d611_l0 = true := checkDesubChildren_cons_of d612_ok d611_tl_ok
private def d611 : DesubTree := BP 1 d611_l0
private theorem d611_ok : checkDesubTree certSigmaS10Tbl lst_2151 A0 d611 = true := checkDesubTree_branchP_of rfl d611_l0_ok
private def t617 : ShortTree := (SN none (SN (some (DF 3)) (PL 6 2) (PL 5 1)) (PL 5 1))
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_2151 1 T [] t617 = true := rfl
private theorem st_2151_ok : ∃ st mv, certSigmaS10Tbl.get 2151 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2151) (mv := MF 1 T (LD d611) t617) rfl (checkSigmaMove_freeze_of rfl d611_ok t617_ok)

private def st_2152 : SState := (SS [(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T] [F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T]] [] [F])] 1)
private def lst_2152 : SState := ⟨st_2152.frags, setBit4 st_2152.lmask 1⟩
private def d618_tl : List DesubTree := [(DR 3),(DR 3),(DR 3),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 5 0),(DL 3),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DR 3)]
private theorem d618_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2152 A0 1 F 4 d618_tl = true := rfl
private def d619 : DesubTree := (DR 3)
private theorem d619_ok : checkDesubTree certSigmaS10Tbl lst_2152 (A0.setP 1 3) d619 = true := rfl
private def d618_l3 : List DesubTree := d619 :: d618_tl
private theorem d618_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2152 A0 1 F 3 d618_l3 = true := checkDesubChildren_cons_of d619_ok d618_tl_ok
private def d620 : DesubTree := (DR 3)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl lst_2152 (A0.setP 1 2) d620 = true := rfl
private def d618_l2 : List DesubTree := d620 :: d618_l3
private theorem d618_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2152 A0 1 F 2 d618_l2 = true := checkDesubChildren_cons_of d620_ok d618_l3_ok
private def d621 : DesubTree := (DR 3)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl lst_2152 (A0.setP 1 1) d621 = true := rfl
private def d618_l1 : List DesubTree := d621 :: d618_l2
private theorem d618_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2152 A0 1 F 1 d618_l1 = true := checkDesubChildren_cons_of d621_ok d618_l2_ok
private def d622 : DesubTree := (DR 3)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl lst_2152 (A0.setP 1 0) d622 = true := rfl
private def d618_l0 : List DesubTree := d622 :: d618_l1
private theorem d618_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2152 A0 1 F 0 d618_l0 = true := checkDesubChildren_cons_of d622_ok d618_l1_ok
private def d618 : DesubTree := BP 1 d618_l0
private theorem d618_ok : checkDesubTree certSigmaS10Tbl lst_2152 A0 d618 = true := checkDesubTree_branchP_of rfl d618_l0_ok
private def t624 : ShortTree := (SN (some (DF 3)) (PL 5 1) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 1)) (PL 1 1) (PL 6 2)) (PL 6 2))) PF) PF)))
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_2152 1 T [F] t624 = true := rfl
private def h626 : HereWit := (DF 3)
private theorem h626_ok : checkHereWit certSigmaS10Tbl st_2152 1 [T] h626 = true := rfl
private def h628 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h628_ok : checkHereWit certSigmaS10Tbl st_2152 1 [T,F] h628 = true := rfl
private def t629 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 6 2) (PL 3 0)) (PL 3 0)))
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_2152 1 T [T,F,F] t629 = true := rfl
private def t630 : ShortTree := (PL 1 1)
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_2152 1 T [T,F,T] t630 = true := rfl
private def t627 : ShortTree := SN (some h628) t629 t630
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_2152 1 T [T,F] t627 = true := checkShortTree_node_of h628_ok t629_ok t630_ok
private def t631 : ShortTree := (PL 1 1)
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_2152 1 T [T,T] t631 = true := rfl
private def t625 : ShortTree := SN (some h626) t627 t631
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_2152 1 T [T] t625 = true := checkShortTree_node_of h626_ok t627_ok t631_ok
private def t623 : ShortTree := SN none t624 t625
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_2152 1 T [] t623 = true := checkShortTree_node_of rfl t624_ok t625_ok
private theorem st_2152_ok : ∃ st mv, certSigmaS10Tbl.get 2152 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2152) (mv := MF 1 T (LD d618) t623) rfl (checkSigmaMove_freeze_of rfl d618_ok t623_ok)

private def st_2153 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T] [F,T,F,F,T,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T] [F,T,F,F,T,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T]] [] [F])] 1)
private def t632 : ShortTree := (SN none (SN (some (DF 6)) (PL 6 2) (PL 3 0)) (PL 3 0))
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_2153 1 T [] t632 = true := rfl
private theorem st_2153_ok : ∃ st mv, certSigmaS10Tbl.get 2153 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2153) (mv := MF 1 T (LD (BS 1 [(DL 3),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)])) t632) rfl (checkSigmaMove_freeze_of rfl rfl t632_ok)

private def st_2154 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def h635 : HereWit := (DF 3)
private theorem h635_ok : checkHereWit certSigmaS10Tbl st_2154 1 [F] h635 = true := rfl
private def t636 : ShortTree := (PR 1 2)
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [F,F] t636 = true := rfl
private def h638 : HereWit := (DF 3)
private theorem h638_ok : checkHereWit certSigmaS10Tbl st_2154 1 [T,F] h638 = true := rfl
private def t639 : ShortTree := (PR 3 0)
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [F,T,F] t639 = true := rfl
private def h641 : HereWit := (DF 1)
private theorem h641_ok : checkHereWit certSigmaS10Tbl st_2154 1 [T,T,F] h641 = true := rfl
private def h643 : HereWit := (DF 3)
private theorem h643_ok : checkHereWit certSigmaS10Tbl st_2154 1 [F,T,T,F] h643 = true := rfl
private def t644 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2715 0 2 0 0 [3,0,1,2,5,4,6,7]))) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 3)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SL (HS (SW 2716 0 2 0 0 [3,0,1,2,5,4,6,7])))) PF) PF)) PF)))
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [F,F,T,T,F] t644 = true := rfl
private def t645 : ShortTree := (PR 3 0)
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [T,F,T,T,F] t645 = true := rfl
private def t642 : ShortTree := SN (some h643) t644 t645
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [F,T,T,F] t642 = true := checkShortTree_node_of h643_ok t644_ok t645_ok
private def t646 : ShortTree := PF
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [T,T,T,F] t646 = true := rfl
private def t640 : ShortTree := SN (some h641) t642 t646
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [T,T,F] t640 = true := checkShortTree_node_of h641_ok t642_ok t646_ok
private def t637 : ShortTree := SN (some h638) t639 t640
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [T,F] t637 = true := checkShortTree_node_of h638_ok t639_ok t640_ok
private def t634 : ShortTree := SN (some h635) t636 t637
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [F] t634 = true := checkShortTree_node_of h635_ok t636_ok t637_ok
private def t647 : ShortTree := (PR 3 0)
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [T] t647 = true := rfl
private def t633 : ShortTree := SN none t634 t647
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_2154 1 F [] t633 = true := checkShortTree_node_of rfl t634_ok t647_ok
private theorem st_2154_ok : ∃ st mv, certSigmaS10Tbl.get 2154 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2154) (mv := MF 1 F (LS (SW 2714 1 0 2 0 [3,5,4,6,1,0,2,7,8,9])) t633) rfl (checkSigmaMove_freeze_of rfl rfl t633_ok)

private def st_2155 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T]] [] [F])] 1)
private def lst_2155 : SState := ⟨st_2155.frags, setBit4 st_2155.lmask 1⟩
private def d648_tl : List DesubTree := [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]
private theorem d648_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2155 A0 1 T 1 d648_tl = true := rfl
private def d649_tl : List DesubTree := [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DR 0),(DR 0),(BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)])]
private theorem d649_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2155 (A0.setS 1 0) 0 F 4 d649_tl = true := rfl
private def d650 : DesubTree := (DG 1 0)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl lst_2155 ((A0.setS 1 0).setP 0 3) d650 = true := rfl
private def d649_l3 : List DesubTree := d650 :: d649_tl
private theorem d649_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2155 (A0.setS 1 0) 0 F 3 d649_l3 = true := checkDesubChildren_cons_of d650_ok d649_tl_ok
private def d651 : DesubTree := (DG 1 0)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl lst_2155 ((A0.setS 1 0).setP 0 2) d651 = true := rfl
private def d649_l2 : List DesubTree := d651 :: d649_l3
private theorem d649_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2155 (A0.setS 1 0) 0 F 2 d649_l2 = true := checkDesubChildren_cons_of d651_ok d649_l3_ok
private def d652 : DesubTree := (DR 0)
private theorem d652_ok : checkDesubTree certSigmaS10Tbl lst_2155 ((A0.setS 1 0).setP 0 1) d652 = true := rfl
private def d649_l1 : List DesubTree := d652 :: d649_l2
private theorem d649_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2155 (A0.setS 1 0) 0 F 1 d649_l1 = true := checkDesubChildren_cons_of d652_ok d649_l2_ok
private def d653 : DesubTree := (DR 0)
private theorem d653_ok : checkDesubTree certSigmaS10Tbl lst_2155 ((A0.setS 1 0).setP 0 0) d653 = true := rfl
private def d649_l0 : List DesubTree := d653 :: d649_l1
private theorem d649_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2155 (A0.setS 1 0) 0 F 0 d649_l0 = true := checkDesubChildren_cons_of d653_ok d649_l1_ok
private def d649 : DesubTree := BP 0 d649_l0
private theorem d649_ok : checkDesubTree certSigmaS10Tbl lst_2155 (A0.setS 1 0) d649 = true := checkDesubTree_branchP_of rfl d649_l0_ok
private def d648_l0 : List DesubTree := d649 :: d648_tl
private theorem d648_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2155 A0 1 T 0 d648_l0 = true := checkDesubChildren_cons_of d649_ok d648_tl_ok
private def d648 : DesubTree := BS 1 d648_l0
private theorem d648_ok : checkDesubTree certSigmaS10Tbl lst_2155 A0 d648 = true := checkDesubTree_branchS_of rfl d648_l0_ok
private def t654 : ShortTree := (SN none (SN (some (DF 3)) (PL 6 2) (PL 3 0)) (PL 3 0))
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_2155 1 T [] t654 = true := rfl
private theorem st_2155_ok : ∃ st mv, certSigmaS10Tbl.get 2155 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2155) (mv := MF 1 T (LD d648) t654) rfl (checkSigmaMove_freeze_of rfl d648_ok t654_ok)

private def st_2156 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 1)
private def lst_2156 : SState := ⟨st_2156.frags, setBit4 st_2156.lmask 1⟩
private def d655_tl : List DesubTree := [(DR 3),(DR 3),(DR 3),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DR 3)]
private theorem d655_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2156 A0 1 F 4 d655_tl = true := rfl
private def d656 : DesubTree := (DR 3)
private theorem d656_ok : checkDesubTree certSigmaS10Tbl lst_2156 (A0.setP 1 3) d656 = true := rfl
private def d655_l3 : List DesubTree := d656 :: d655_tl
private theorem d655_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2156 A0 1 F 3 d655_l3 = true := checkDesubChildren_cons_of d656_ok d655_tl_ok
private def d657 : DesubTree := (DR 3)
private theorem d657_ok : checkDesubTree certSigmaS10Tbl lst_2156 (A0.setP 1 2) d657 = true := rfl
private def d655_l2 : List DesubTree := d657 :: d655_l3
private theorem d655_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2156 A0 1 F 2 d655_l2 = true := checkDesubChildren_cons_of d657_ok d655_l3_ok
private def d658 : DesubTree := (DR 3)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl lst_2156 (A0.setP 1 1) d658 = true := rfl
private def d655_l1 : List DesubTree := d658 :: d655_l2
private theorem d655_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2156 A0 1 F 1 d655_l1 = true := checkDesubChildren_cons_of d658_ok d655_l2_ok
private def d659 : DesubTree := (DR 3)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl lst_2156 (A0.setP 1 0) d659 = true := rfl
private def d655_l0 : List DesubTree := d659 :: d655_l1
private theorem d655_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2156 A0 1 F 0 d655_l0 = true := checkDesubChildren_cons_of d659_ok d655_l1_ok
private def d655 : DesubTree := BP 1 d655_l0
private theorem d655_ok : checkDesubTree certSigmaS10Tbl lst_2156 A0 d655 = true := checkDesubTree_branchP_of rfl d655_l0_ok
private def t661 : ShortTree := (SN (some (DF 3)) (PL 3 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (PL 3 0) (PL 6 2))) PF) PF)))
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_2156 1 T [F] t661 = true := rfl
private def h663 : HereWit := (DF 3)
private theorem h663_ok : checkHereWit certSigmaS10Tbl st_2156 1 [T] h663 = true := rfl
private def h665 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h665_ok : checkHereWit certSigmaS10Tbl st_2156 1 [T,F] h665 = true := rfl
private def t666 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 6 2) (PL 3 0)) (PL 3 0)))
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_2156 1 T [T,F,F] t666 = true := rfl
private def t667 : ShortTree := (PL 1 1)
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_2156 1 T [T,F,T] t667 = true := rfl
private def t664 : ShortTree := SN (some h665) t666 t667
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_2156 1 T [T,F] t664 = true := checkShortTree_node_of h665_ok t666_ok t667_ok
private def t668 : ShortTree := (PL 1 1)
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_2156 1 T [T,T] t668 = true := rfl
private def t662 : ShortTree := SN (some h663) t664 t668
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_2156 1 T [T] t662 = true := checkShortTree_node_of h663_ok t664_ok t668_ok
private def t660 : ShortTree := SN none t661 t662
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_2156 1 T [] t660 = true := checkShortTree_node_of rfl t661_ok t662_ok
private theorem st_2156_ok : ∃ st mv, certSigmaS10Tbl.get 2156 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2156) (mv := MF 1 T (LD d655) t660) rfl (checkSigmaMove_freeze_of rfl d655_ok t660_ok)

private def st_2157 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] [F])] 1)
private def t669 : ShortTree := (SN none (SN (some (DF 6)) (PL 6 2) (PL 3 0)) (PL 3 0))
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_2157 1 T [] t669 = true := rfl
private theorem st_2157_ok : ∃ st mv, certSigmaS10Tbl.get 2157 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2157) (mv := MF 1 T (LD (BS 1 [(DL 3),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)])) t669) rfl (checkSigmaMove_freeze_of rfl rfl t669_ok)

private def st_2158 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T] [F,T,F,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T]] [] [F])] 1)
private def lst_2158 : SState := ⟨st_2158.frags, setBit4 st_2158.lmask 1⟩
private def d670_tl : List DesubTree := [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]
private theorem d670_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2158 A0 1 T 1 d670_tl = true := rfl
private def d671_tl : List DesubTree := [(DG 1 0),(BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DR 0),(DR 0),(BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)])]
private theorem d671_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2158 (A0.setS 1 0) 0 F 4 d671_tl = true := rfl
private def d672 : DesubTree := (DG 1 0)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl lst_2158 ((A0.setS 1 0).setP 0 3) d672 = true := rfl
private def d671_l3 : List DesubTree := d672 :: d671_tl
private theorem d671_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2158 (A0.setS 1 0) 0 F 3 d671_l3 = true := checkDesubChildren_cons_of d672_ok d671_tl_ok
private def d673 : DesubTree := (DG 1 0)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl lst_2158 ((A0.setS 1 0).setP 0 2) d673 = true := rfl
private def d671_l2 : List DesubTree := d673 :: d671_l3
private theorem d671_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2158 (A0.setS 1 0) 0 F 2 d671_l2 = true := checkDesubChildren_cons_of d673_ok d671_l3_ok
private def d674 : DesubTree := (DR 0)
private theorem d674_ok : checkDesubTree certSigmaS10Tbl lst_2158 ((A0.setS 1 0).setP 0 1) d674 = true := rfl
private def d671_l1 : List DesubTree := d674 :: d671_l2
private theorem d671_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2158 (A0.setS 1 0) 0 F 1 d671_l1 = true := checkDesubChildren_cons_of d674_ok d671_l2_ok
private def d675 : DesubTree := (DR 0)
private theorem d675_ok : checkDesubTree certSigmaS10Tbl lst_2158 ((A0.setS 1 0).setP 0 0) d675 = true := rfl
private def d671_l0 : List DesubTree := d675 :: d671_l1
private theorem d671_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2158 (A0.setS 1 0) 0 F 0 d671_l0 = true := checkDesubChildren_cons_of d675_ok d671_l1_ok
private def d671 : DesubTree := BP 0 d671_l0
private theorem d671_ok : checkDesubTree certSigmaS10Tbl lst_2158 (A0.setS 1 0) d671 = true := checkDesubTree_branchP_of rfl d671_l0_ok
private def d670_l0 : List DesubTree := d671 :: d670_tl
private theorem d670_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2158 A0 1 T 0 d670_l0 = true := checkDesubChildren_cons_of d671_ok d670_tl_ok
private def d670 : DesubTree := BS 1 d670_l0
private theorem d670_ok : checkDesubTree certSigmaS10Tbl lst_2158 A0 d670 = true := checkDesubTree_branchS_of rfl d670_l0_ok
private def t676 : ShortTree := (SN none (SN (some (DF 3)) (PL 6 2) (PL 3 0)) (PL 3 0))
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_2158 1 T [] t676 = true := rfl
private theorem st_2158_ok : ∃ st mv, certSigmaS10Tbl.get 2158 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2158) (mv := MF 1 T (LD d670) t676) rfl (checkSigmaMove_freeze_of rfl d670_ok t676_ok)

private def st_2159 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F])] 1)
private def t677 : ShortTree := (SN none (SN (some (DF 3)) (PL 3 0) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 1)) (PL 1 1) (PL 6 2)) (PL 5 1))) PF) PF))) (PL 5 1))
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_2159 1 T [] t677 = true := rfl
private theorem st_2159_ok : ∃ st mv, certSigmaS10Tbl.get 2159 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2159) (mv := MF 1 T (LD (BP 1 [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DR 3)])) t677) rfl (checkSigmaMove_freeze_of rfl rfl t677_ok)

private def st_2160 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t678 : ShortTree := (SN none (PL 3 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 3 0) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 1) (SN (some (DF 3)) (SL (HS (SW 2718 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF))) PF) PF))) (PL 5 1))) (PL 1 1)) (PL 1 1)))
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_2160 1 T [] t678 = true := rfl
private theorem st_2160_ok : ∃ st mv, certSigmaS10Tbl.get 2160 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2160) (mv := MF 1 T (LS (SW 2717 1 0 2 0 [3,5,4,6,1,0,2,7,8,9])) t678) rfl (checkSigmaMove_freeze_of rfl rfl t678_ok)

private def st_2161 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def lst_2161 : SState := ⟨st_2161.frags, setBit4 st_2161.lmask 1⟩
private def d679_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]
private theorem d679_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2161 A0 0 F 1 d679_tl = true := rfl
private def d680 : DesubTree := (BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])
private theorem d680_ok : checkDesubTree certSigmaS10Tbl lst_2161 (A0.setP 0 0) d680 = true := rfl
private def d679_l0 : List DesubTree := d680 :: d679_tl
private theorem d679_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2161 A0 0 F 0 d679_l0 = true := checkDesubChildren_cons_of d680_ok d679_tl_ok
private def d679 : DesubTree := BP 0 d679_l0
private theorem d679_ok : checkDesubTree certSigmaS10Tbl lst_2161 A0 d679 = true := checkDesubTree_branchP_of rfl d679_l0_ok
private def h683 : HereWit := (DF 2)
private theorem h683_ok : checkHereWit certSigmaS10Tbl st_2161 1 [F] h683 = true := rfl
private def t684 : ShortTree := (PL 2 1)
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [F,F] t684 = true := rfl
private def h686 : HereWit := (DF 4)
private theorem h686_ok : checkHereWit certSigmaS10Tbl st_2161 1 [F,T] h686 = true := rfl
private def t687 : ShortTree := (PL 4 0)
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [F,T,F] t687 = true := rfl
private def h689 : HereWit := (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))
private theorem h689_ok : checkHereWit certSigmaS10Tbl st_2161 1 [F,T,T] h689 = true := rfl
private def t690 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF)
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [F,T,T,F] t690 = true := rfl
private def t691 : ShortTree := PF
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [F,T,T,T] t691 = true := rfl
private def t688 : ShortTree := SN (some h689) t690 t691
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [F,T,T] t688 = true := checkShortTree_node_of h689_ok t690_ok t691_ok
private def t685 : ShortTree := SN (some h686) t687 t688
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [F,T] t685 = true := checkShortTree_node_of h686_ok t687_ok t688_ok
private def t682 : ShortTree := SN (some h683) t684 t685
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [F] t682 = true := checkShortTree_node_of h683_ok t684_ok t685_ok
private def h693 : HereWit := (HS (SW 3777 0 2 0 0 [0,1,2,3,5,4,6,7]))
private theorem h693_ok : checkHereWit certSigmaS10Tbl st_2161 1 [T] h693 = true := rfl
private def h695 : HereWit := (DF 4)
private theorem h695_ok : checkHereWit certSigmaS10Tbl st_2161 1 [T,F] h695 = true := rfl
private def t696 : ShortTree := (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)]))) (SN (some (DF 2)) (PL 2 1) (PL 5 1)) (PL 5 1)))
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [T,F,F] t696 = true := rfl
private def t697 : ShortTree := (PL 4 0)
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [T,F,T] t697 = true := rfl
private def t694 : ShortTree := SN (some h695) t696 t697
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [T,F] t694 = true := checkShortTree_node_of h695_ok t696_ok t697_ok
private def t698 : ShortTree := (PL 4 0)
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [T,T] t698 = true := rfl
private def t692 : ShortTree := SN (some h693) t694 t698
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [T] t692 = true := checkShortTree_node_of h693_ok t694_ok t698_ok
private def t681 : ShortTree := SN none t682 t692
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_2161 1 T [] t681 = true := checkShortTree_node_of rfl t682_ok t692_ok
private theorem st_2161_ok : ∃ st mv, certSigmaS10Tbl.get 2161 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2161) (mv := MF 1 T (LD d679) t681) rfl (checkSigmaMove_freeze_of rfl d679_ok t681_ok)

private def sl45 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl45_ok : checkSigmaMoveSlice certSigmaS10Tbl 2162 sl45 = true := rfl

private def sl46 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 1 T (LD (BP 0 [(BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl46_ok : checkSigmaMoveSlice certSigmaS10Tbl 2164 sl46 = true := rfl

private def sl47 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 5 1)) (PL 5 1)))
]
private theorem sl47_ok : checkSigmaMoveSlice certSigmaS10Tbl 2166 sl47 = true := rfl

private def st_2167 : SState := (SS [(SF [0] [] [T,F,F,T] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T] [T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def t700 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_2167 1 T [F] t700 = true := rfl
private def t701 : ShortTree := (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_2167 1 T [T] t701 = true := rfl
private def t699 : ShortTree := SN none t700 t701
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_2167 1 T [] t699 = true := checkShortTree_node_of rfl t700_ok t701_ok
private theorem st_2167_ok : ∃ st mv, certSigmaS10Tbl.get 2167 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2167) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t699) rfl (checkSigmaMove_freeze_of rfl rfl t699_ok)

theorem sigmaS10P22_ok :
    ∀ i, 2045 ≤ i → i < 2168 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2106
  · 
    by_cases h1 : i < 2075
    · 
      by_cases h2 : i < 2061
      · 
        by_cases h3 : i < 2054
        · 
          by_cases h4 : i < 2049
          · 
            by_cases h5 : i < 2046
            · exact (by omega : 2045 = i) ▸ st_2045_ok
            · 
              by_cases h6 : i < 2048
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2048; omega)
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2049; omega)
          · 
            by_cases h7 : i < 2050
            · exact (by omega : 2049 = i) ▸ st_2049_ok
            · 
              by_cases h8 : i < 2053
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2053; omega)
              · exact (by omega : 2053 = i) ▸ st_2053_ok
        · 
          by_cases h9 : i < 2057
          · 
            by_cases h10 : i < 2055
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2055; omega)
            · 
              by_cases h11 : i < 2056
              · exact (by omega : 2055 = i) ▸ st_2055_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2057; omega)
          · 
            by_cases h12 : i < 2059
            · 
              by_cases h13 : i < 2058
              · exact (by omega : 2057 = i) ▸ st_2057_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2059; omega)
            · 
              by_cases h14 : i < 2060
              · exact (by omega : 2059 = i) ▸ st_2059_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2061; omega)
      · 
        by_cases h15 : i < 2068
        · 
          by_cases h16 : i < 2064
          · 
            by_cases h17 : i < 2062
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2062; omega)
            · 
              by_cases h18 : i < 2063
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2063; omega)
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2064; omega)
          · 
            by_cases h19 : i < 2066
            · 
              by_cases h20 : i < 2065
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2065; omega)
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2066; omega)
            · 
              by_cases h21 : i < 2067
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2067; omega)
              · exact (by omega : 2067 = i) ▸ st_2067_ok
        · 
          by_cases h22 : i < 2071
          · 
            by_cases h23 : i < 2069
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 2069; omega)
            · 
              by_cases h24 : i < 2070
              · exact (by omega : 2069 = i) ▸ st_2069_ok
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 2071; omega)
          · 
            by_cases h25 : i < 2073
            · 
              by_cases h26 : i < 2072
              · exact (by omega : 2071 = i) ▸ st_2071_ok
              · exact (by omega : 2072 = i) ▸ st_2072_ok
            · 
              by_cases h27 : i < 2074
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 2074; omega)
              · exact (by omega : 2074 = i) ▸ st_2074_ok
    · 
      by_cases h28 : i < 2090
      · 
        by_cases h29 : i < 2082
        · 
          by_cases h30 : i < 2078
          · 
            by_cases h31 : i < 2076
            · exact (by omega : 2075 = i) ▸ st_2075_ok
            · 
              by_cases h32 : i < 2077
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 2077; omega)
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 2078; omega)
          · 
            by_cases h33 : i < 2080
            · 
              by_cases h34 : i < 2079
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 2079; omega)
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 2080; omega)
            · 
              by_cases h35 : i < 2081
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 2081; omega)
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 2082; omega)
        · 
          by_cases h36 : i < 2085
          · 
            by_cases h37 : i < 2083
            · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 2083; omega)
            · 
              by_cases h38 : i < 2084
              · exact (by omega : 2083 = i) ▸ st_2083_ok
              · exact (by omega : 2084 = i) ▸ st_2084_ok
          · 
            by_cases h39 : i < 2088
            · 
              by_cases h40 : i < 2087
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 2087; omega)
              · exact (by omega : 2087 = i) ▸ st_2087_ok
            · 
              by_cases h41 : i < 2089
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 2089; omega)
              · exact (by omega : 2089 = i) ▸ st_2089_ok
      · 
        by_cases h42 : i < 2098
        · 
          by_cases h43 : i < 2094
          · 
            by_cases h44 : i < 2091
            · exact (by omega : 2090 = i) ▸ st_2090_ok
            · 
              by_cases h45 : i < 2092
              · exact (by omega : 2091 = i) ▸ st_2091_ok
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 2094; omega)
          · 
            by_cases h46 : i < 2096
            · 
              by_cases h47 : i < 2095
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 2095; omega)
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 2096; omega)
            · 
              by_cases h48 : i < 2097
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 2097; omega)
              · exact (by omega : 2097 = i) ▸ st_2097_ok
        · 
          by_cases h49 : i < 2102
          · 
            by_cases h50 : i < 2099
            · exact (by omega : 2098 = i) ▸ st_2098_ok
            · 
              by_cases h51 : i < 2101
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 2101; omega)
              · exact (by omega : 2101 = i) ▸ st_2101_ok
          · 
            by_cases h52 : i < 2104
            · 
              by_cases h53 : i < 2103
              · exact (by omega : 2102 = i) ▸ st_2102_ok
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 2104; omega)
            · 
              by_cases h54 : i < 2105
              · exact (by omega : 2104 = i) ▸ st_2104_ok
              · exact (by omega : 2105 = i) ▸ st_2105_ok
  · 
    by_cases h55 : i < 2137
    · 
      by_cases h56 : i < 2122
      · 
        by_cases h57 : i < 2113
        · 
          by_cases h58 : i < 2109
          · 
            by_cases h59 : i < 2107
            · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 2107; omega)
            · 
              by_cases h60 : i < 2108
              · exact (by omega : 2107 = i) ▸ st_2107_ok
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 2109; omega)
          · 
            by_cases h61 : i < 2110
            · exact (by omega : 2109 = i) ▸ st_2109_ok
            · 
              by_cases h62 : i < 2112
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 2112; omega)
              · exact (by omega : 2112 = i) ▸ st_2112_ok
        · 
          by_cases h63 : i < 2117
          · 
            by_cases h64 : i < 2114
            · exact (by omega : 2113 = i) ▸ st_2113_ok
            · 
              by_cases h65 : i < 2115
              · exact (by omega : 2114 = i) ▸ st_2114_ok
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 2117; omega)
          · 
            by_cases h66 : i < 2119
            · 
              by_cases h67 : i < 2118
              · exact (by omega : 2117 = i) ▸ st_2117_ok
              · exact (by omega : 2118 = i) ▸ st_2118_ok
            · 
              by_cases h68 : i < 2120
              · exact (by omega : 2119 = i) ▸ st_2119_ok
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 2122; omega)
      · 
        by_cases h69 : i < 2130
        · 
          by_cases h70 : i < 2125
          · 
            by_cases h71 : i < 2123
            · exact (by omega : 2122 = i) ▸ st_2122_ok
            · 
              by_cases h72 : i < 2124
              · exact (by omega : 2123 = i) ▸ st_2123_ok
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 2125; omega)
          · 
            by_cases h73 : i < 2128
            · 
              by_cases h74 : i < 2126
              · exact (by omega : 2125 = i) ▸ st_2125_ok
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 2128; omega)
            · 
              by_cases h75 : i < 2129
              · exact (by omega : 2128 = i) ▸ st_2128_ok
              · exact (by omega : 2129 = i) ▸ st_2129_ok
        · 
          by_cases h76 : i < 2133
          · 
            by_cases h77 : i < 2131
            · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 2131; omega)
            · 
              by_cases h78 : i < 2132
              · exact (by omega : 2131 = i) ▸ st_2131_ok
              · exact (by omega : 2132 = i) ▸ st_2132_ok
          · 
            by_cases h79 : i < 2135
            · 
              by_cases h80 : i < 2134
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 2134; omega)
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 2135; omega)
            · 
              by_cases h81 : i < 2136
              · exact (by omega : 2135 = i) ▸ st_2135_ok
              · exact (by omega : 2136 = i) ▸ st_2136_ok
    · 
      by_cases h82 : i < 2152
      · 
        by_cases h83 : i < 2145
        · 
          by_cases h84 : i < 2140
          · 
            by_cases h85 : i < 2138
            · exact (by omega : 2137 = i) ▸ st_2137_ok
            · 
              by_cases h86 : i < 2139
              · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 2139; omega)
              · exact (by omega : 2139 = i) ▸ st_2139_ok
          · 
            by_cases h87 : i < 2142
            · 
              by_cases h88 : i < 2141
              · exact (by omega : 2140 = i) ▸ st_2140_ok
              · exact sigma_step_of_checkMoveSlice sl42_ok i (by omega) (by change i < 2142; omega)
            · 
              by_cases h89 : i < 2143
              · exact (by omega : 2142 = i) ▸ st_2142_ok
              · exact sigma_step_of_checkMoveSlice sl43_ok i (by omega) (by change i < 2145; omega)
        · 
          by_cases h90 : i < 2148
          · 
            by_cases h91 : i < 2146
            · exact (by omega : 2145 = i) ▸ st_2145_ok
            · 
              by_cases h92 : i < 2147
              · exact (by omega : 2146 = i) ▸ st_2146_ok
              · exact sigma_step_of_checkMoveSlice sl44_ok i (by omega) (by change i < 2148; omega)
          · 
            by_cases h93 : i < 2150
            · 
              by_cases h94 : i < 2149
              · exact (by omega : 2148 = i) ▸ st_2148_ok
              · exact (by omega : 2149 = i) ▸ st_2149_ok
            · 
              by_cases h95 : i < 2151
              · exact (by omega : 2150 = i) ▸ st_2150_ok
              · exact (by omega : 2151 = i) ▸ st_2151_ok
      · 
        by_cases h96 : i < 2159
        · 
          by_cases h97 : i < 2155
          · 
            by_cases h98 : i < 2153
            · exact (by omega : 2152 = i) ▸ st_2152_ok
            · 
              by_cases h99 : i < 2154
              · exact (by omega : 2153 = i) ▸ st_2153_ok
              · exact (by omega : 2154 = i) ▸ st_2154_ok
          · 
            by_cases h100 : i < 2157
            · 
              by_cases h101 : i < 2156
              · exact (by omega : 2155 = i) ▸ st_2155_ok
              · exact (by omega : 2156 = i) ▸ st_2156_ok
            · 
              by_cases h102 : i < 2158
              · exact (by omega : 2157 = i) ▸ st_2157_ok
              · exact (by omega : 2158 = i) ▸ st_2158_ok
        · 
          by_cases h103 : i < 2162
          · 
            by_cases h104 : i < 2160
            · exact (by omega : 2159 = i) ▸ st_2159_ok
            · 
              by_cases h105 : i < 2161
              · exact (by omega : 2160 = i) ▸ st_2160_ok
              · exact (by omega : 2161 = i) ▸ st_2161_ok
          · 
            by_cases h106 : i < 2166
            · 
              by_cases h107 : i < 2164
              · exact sigma_step_of_checkMoveSlice sl45_ok i (by omega) (by change i < 2164; omega)
              · exact sigma_step_of_checkMoveSlice sl46_ok i (by omega) (by change i < 2166; omega)
            · 
              by_cases h108 : i < 2167
              · exact sigma_step_of_checkMoveSlice sl47_ok i (by omega) (by change i < 2167; omega)
              · exact (by omega : 2167 = i) ▸ st_2167_ok

end SigmaS10P22

end XYXAvoid
