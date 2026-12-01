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
# Pure-Kernel `W_sigma` Verification Part 15 for `S10` (states 1394..1484)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P15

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

private def st_1394 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1394 : SState := ⟨st_1394.frags, setBit4 st_1394.lmask 1⟩
private def d0_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1394 A0 0 F 4 d0_tl = true := rfl
private def d1 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d1_ok : checkDesubTree certSigmaS10Tbl lst_1394 (A0.setP 0 3) d1 = true := rfl
private def d0_l3 : List DesubTree := d1 :: d0_tl
private theorem d0_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1394 A0 0 F 3 d0_l3 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d2 : DesubTree := (DR 0)
private theorem d2_ok : checkDesubTree certSigmaS10Tbl lst_1394 (A0.setP 0 2) d2 = true := rfl
private def d0_l2 : List DesubTree := d2 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1394 A0 0 F 2 d0_l2 = true := checkDesubChildren_cons_of d2_ok d0_l3_ok
private def d3 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])
private theorem d3_ok : checkDesubTree certSigmaS10Tbl lst_1394 (A0.setP 0 1) d3 = true := rfl
private def d0_l1 : List DesubTree := d3 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1394 A0 0 F 1 d0_l1 = true := checkDesubChildren_cons_of d3_ok d0_l2_ok
private def d4 : DesubTree := (DR 0)
private theorem d4_ok : checkDesubTree certSigmaS10Tbl lst_1394 (A0.setP 0 0) d4 = true := rfl
private def d0_l0 : List DesubTree := d4 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1394 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d4_ok d0_l1_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl lst_1394 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private def h7 : HereWit := (DF 2)
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_1394 1 [F] h7 = true := rfl
private def t8 : ShortTree := (PL 2 1)
private theorem t8_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [F,F] t8 = true := rfl
private def h10 : HereWit := (DF 4)
private theorem h10_ok : checkHereWit certSigmaS10Tbl st_1394 1 [F,T] h10 = true := rfl
private def t11 : ShortTree := (PL 4 0)
private theorem t11_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [F,T,F] t11 = true := rfl
private def h13 : HereWit := (DF 4)
private theorem h13_ok : checkHereWit certSigmaS10Tbl st_1394 1 [F,T,T] h13 = true := rfl
private def h15_st : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def d16 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d16_ok : checkDesubTree certSigmaS10Tbl h15_st A0 d16 = true := rfl
private def h15 : HereWit := HD d16
private theorem h15_ok : checkHereWit certSigmaS10Tbl st_1394 1 [F,T,T,F] h15 = true := checkHereWit_deadDesub_of (st' := h15_st) rfl d16_ok
private def t17 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1)))
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [F,T,T,F,F] t17 = true := rfl
private def t18 : ShortTree := PF
private theorem t18_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [F,T,T,F,T] t18 = true := rfl
private def t14 : ShortTree := SN (some h15) t17 t18
private theorem t14_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [F,T,T,F] t14 = true := checkShortTree_node_of h15_ok t17_ok t18_ok
private def t19 : ShortTree := PF
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [F,T,T,T] t19 = true := rfl
private def t12 : ShortTree := SN (some h13) t14 t19
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [F,T,T] t12 = true := checkShortTree_node_of h13_ok t14_ok t19_ok
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [F] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def h21 : HereWit := (DF 4)
private theorem h21_ok : checkHereWit certSigmaS10Tbl st_1394 1 [T] h21 = true := rfl
private def h23_st : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [2] [] [T,F,F] [F,T,F,F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def d24 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d24_ok : checkDesubTree certSigmaS10Tbl h23_st A0 d24 = true := rfl
private def h23 : HereWit := HD d24
private theorem h23_ok : checkHereWit certSigmaS10Tbl st_1394 1 [T,F] h23 = true := checkHereWit_deadDesub_of (st' := h23_st) rfl d24_ok
private def h26 : HereWit := (DF 2)
private theorem h26_ok : checkHereWit certSigmaS10Tbl st_1394 1 [T,F,F] h26 = true := rfl
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [T,F,F,F] t27 = true := rfl
private def h29_st : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def d30 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d30_ok : checkDesubTree certSigmaS10Tbl h29_st A0 d30 = true := rfl
private def h29 : HereWit := HD d30
private theorem h29_ok : checkHereWit certSigmaS10Tbl st_1394 1 [T,F,F,T] h29 = true := checkHereWit_deadDesub_of (st' := h29_st) rfl d30_ok
private def t31 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 5)) PF))) PF) PF)))
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [T,F,F,T,F] t31 = true := rfl
private def t32 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [T,F,F,T,T] t32 = true := rfl
private def t28 : ShortTree := SN (some h29) t31 t32
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [T,F,F,T] t28 = true := checkShortTree_node_of h29_ok t31_ok t32_ok
private def t25 : ShortTree := SN (some h26) t27 t28
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [T,F,F] t25 = true := checkShortTree_node_of h26_ok t27_ok t28_ok
private def t33 : ShortTree := (PL 4 0)
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [T,F,T] t33 = true := rfl
private def t22 : ShortTree := SN (some h23) t25 t33
private theorem t22_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [T,F] t22 = true := checkShortTree_node_of h23_ok t25_ok t33_ok
private def t34 : ShortTree := (PL 4 0)
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [T,T] t34 = true := rfl
private def t20 : ShortTree := SN (some h21) t22 t34
private theorem t20_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [T] t20 = true := checkShortTree_node_of h21_ok t22_ok t34_ok
private def t5 : ShortTree := SN none t6 t20
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_1394 1 T [] t5 = true := checkShortTree_node_of rfl t6_ok t20_ok
private theorem st_1394_ok : ∃ st mv, certSigmaS10Tbl.get 1394 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1394) (mv := MF 1 T (LD d0) t5) rfl (checkSigmaMove_freeze_of rfl d0_ok t5_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DR 4)])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 7 1) (PL 6 1)) (PL 6 1))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 1395 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DR 4)])) (SN none (PL 7 1) (SN (some (DF 4)) (PL 4 0) (PL 6 1))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 1397 sl1 = true := rfl

private def st_1398 : SState := (SS [(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T] [F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1398 : SState := ⟨st_1398.frags, setBit4 st_1398.lmask 1⟩
private def d35_tl : List DesubTree := [(DR 3),(DR 3),(DR 3),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DR 3)]
private theorem d35_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1398 A0 1 F 4 d35_tl = true := rfl
private def d36 : DesubTree := (BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(DG 5 0),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 5 0),(DL 3),(DL 3),(DL 3)]),(DG 1 1)])
private theorem d36_ok : checkDesubTree certSigmaS10Tbl lst_1398 (A0.setP 1 3) d36 = true := rfl
private def d35_l3 : List DesubTree := d36 :: d35_tl
private theorem d35_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1398 A0 1 F 3 d35_l3 = true := checkDesubChildren_cons_of d36_ok d35_tl_ok
private def d37 : DesubTree := (DR 3)
private theorem d37_ok : checkDesubTree certSigmaS10Tbl lst_1398 (A0.setP 1 2) d37 = true := rfl
private def d35_l2 : List DesubTree := d37 :: d35_l3
private theorem d35_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1398 A0 1 F 2 d35_l2 = true := checkDesubChildren_cons_of d37_ok d35_l3_ok
private def d38_tl : List DesubTree := [(DG 1 1),(BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)])]
private theorem d38_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1398 (A0.setP 1 1) 0 T 9 d38_tl = true := rfl
private def d39 : DesubTree := (BS 1 [(DG 5 0),(DG 5 0),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 3),(DL 3),(DL 3)])
private theorem d39_ok : checkDesubTree certSigmaS10Tbl lst_1398 ((A0.setP 1 1).setS 0 8) d39 = true := rfl
private def d38_l8 : List DesubTree := d39 :: d38_tl
private theorem d38_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1398 (A0.setP 1 1) 0 T 8 d38_l8 = true := checkDesubChildren_cons_of d39_ok d38_tl_ok
private def d40 : DesubTree := (DG 1 1)
private theorem d40_ok : checkDesubTree certSigmaS10Tbl lst_1398 ((A0.setP 1 1).setS 0 7) d40 = true := rfl
private def d38_l7 : List DesubTree := d40 :: d38_l8
private theorem d38_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1398 (A0.setP 1 1) 0 T 7 d38_l7 = true := checkDesubChildren_cons_of d40_ok d38_l8_ok
private def d41 : DesubTree := (DG 1 1)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl lst_1398 ((A0.setP 1 1).setS 0 6) d41 = true := rfl
private def d38_l6 : List DesubTree := d41 :: d38_l7
private theorem d38_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1398 (A0.setP 1 1) 0 T 6 d38_l6 = true := checkDesubChildren_cons_of d41_ok d38_l7_ok
private def d42 : DesubTree := (DG 1 1)
private theorem d42_ok : checkDesubTree certSigmaS10Tbl lst_1398 ((A0.setP 1 1).setS 0 5) d42 = true := rfl
private def d38_l5 : List DesubTree := d42 :: d38_l6
private theorem d38_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1398 (A0.setP 1 1) 0 T 5 d38_l5 = true := checkDesubChildren_cons_of d42_ok d38_l6_ok
private def d43 : DesubTree := (DG 1 1)
private theorem d43_ok : checkDesubTree certSigmaS10Tbl lst_1398 ((A0.setP 1 1).setS 0 4) d43 = true := rfl
private def d38_l4 : List DesubTree := d43 :: d38_l5
private theorem d38_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1398 (A0.setP 1 1) 0 T 4 d38_l4 = true := checkDesubChildren_cons_of d43_ok d38_l5_ok
private def d44 : DesubTree := (DG 1 1)
private theorem d44_ok : checkDesubTree certSigmaS10Tbl lst_1398 ((A0.setP 1 1).setS 0 3) d44 = true := rfl
private def d38_l3 : List DesubTree := d44 :: d38_l4
private theorem d38_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1398 (A0.setP 1 1) 0 T 3 d38_l3 = true := checkDesubChildren_cons_of d44_ok d38_l4_ok
private def d45 : DesubTree := (DG 1 1)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl lst_1398 ((A0.setP 1 1).setS 0 2) d45 = true := rfl
private def d38_l2 : List DesubTree := d45 :: d38_l3
private theorem d38_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1398 (A0.setP 1 1) 0 T 2 d38_l2 = true := checkDesubChildren_cons_of d45_ok d38_l3_ok
private def d46 : DesubTree := (DG 1 1)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl lst_1398 ((A0.setP 1 1).setS 0 1) d46 = true := rfl
private def d38_l1 : List DesubTree := d46 :: d38_l2
private theorem d38_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1398 (A0.setP 1 1) 0 T 1 d38_l1 = true := checkDesubChildren_cons_of d46_ok d38_l2_ok
private def d47 : DesubTree := (DG 1 1)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl lst_1398 ((A0.setP 1 1).setS 0 0) d47 = true := rfl
private def d38_l0 : List DesubTree := d47 :: d38_l1
private theorem d38_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1398 (A0.setP 1 1) 0 T 0 d38_l0 = true := checkDesubChildren_cons_of d47_ok d38_l1_ok
private def d38 : DesubTree := BS 0 d38_l0
private theorem d38_ok : checkDesubTree certSigmaS10Tbl lst_1398 (A0.setP 1 1) d38 = true := checkDesubTree_branchS_of rfl d38_l0_ok
private def d35_l1 : List DesubTree := d38 :: d35_l2
private theorem d35_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1398 A0 1 F 1 d35_l1 = true := checkDesubChildren_cons_of d38_ok d35_l2_ok
private def d48 : DesubTree := (DR 3)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl lst_1398 (A0.setP 1 0) d48 = true := rfl
private def d35_l0 : List DesubTree := d48 :: d35_l1
private theorem d35_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1398 A0 1 F 0 d35_l0 = true := checkDesubChildren_cons_of d48_ok d35_l1_ok
private def d35 : DesubTree := BP 1 d35_l0
private theorem d35_ok : checkDesubTree certSigmaS10Tbl lst_1398 A0 d35 = true := checkDesubTree_branchP_of rfl d35_l0_ok
private def t50 : ShortTree := (SN (some (DF 6)) (PL 6 2) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 1)) PF (SN (some (DF 5)) (SN (some (DF 1)) (PL 1 1) (PL 6 2)) (PL 6 2))) PF) PF)))
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [F] t50 = true := rfl
private def h52 : HereWit := (DF 3)
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_1398 1 [T] h52 = true := rfl
private def h54 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h54_ok : checkHereWit certSigmaS10Tbl st_1398 1 [T,F] h54 = true := rfl
private def h56 : HereWit := (DF 1)
private theorem h56_ok : checkHereWit certSigmaS10Tbl st_1398 1 [T,F,F] h56 = true := rfl
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [T,F,F,F] t57 = true := rfl
private def h59 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h59_ok : checkHereWit certSigmaS10Tbl st_1398 1 [T,F,F,T] h59 = true := rfl
private def t60 : ShortTree := (SN (some (DF 6)) (PL 6 2) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 5)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 1) (SN (some (DF 3)) (SL (DF 5)) PF))) PF) PF)))
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [T,F,F,T,F] t60 = true := rfl
private def t61 : ShortTree := (SN (some (DF 3)) (SN (some (DF 5)) (SN (some (DF 1)) PF (SN (some (DF 3)) (SN (some (DF 5)) (SN (some (DF 1)) PF (SN (some (DF 5)) (SL (DF 1)) (PL 6 2))) PF) PF)) PF) PF)
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [T,F,F,T,T] t61 = true := rfl
private def t58 : ShortTree := SN (some h59) t60 t61
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [T,F,F,T] t58 = true := checkShortTree_node_of h59_ok t60_ok t61_ok
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [T,F,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def t62 : ShortTree := (PL 1 1)
private theorem t62_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [T,F,T] t62 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t62
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [T,F] t53 = true := checkShortTree_node_of h54_ok t55_ok t62_ok
private def t63 : ShortTree := (PL 1 1)
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [T,T] t63 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t63
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [T] t51 = true := checkShortTree_node_of h52_ok t53_ok t63_ok
private def t49 : ShortTree := SN none t50 t51
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_1398 1 T [] t49 = true := checkShortTree_node_of rfl t50_ok t51_ok
private theorem st_1398_ok : ∃ st mv, certSigmaS10Tbl.get 1398 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1398) (mv := MF 1 T (LD d35) t49) rfl (checkSigmaMove_freeze_of rfl d35_ok t49_ok)

private def st_1399 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T] [F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1399 : SState := ⟨st_1399.frags, setBit4 st_1399.lmask 2⟩
private def d64_tl : List DesubTree := [(DR 0),(BS 0 [(BP 2 [(DR 6),(DG 7 0),(DR 6),(DG 7 0),(DR 6),(DR 6),(DR 6),(DG 7 0),(DR 6)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d64_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1399 A0 0 F 3 d64_tl = true := rfl
private def d65 : DesubTree := (BS 0 [(DG 1 0),(BP 2 [(DR 6),(DG 7 0),(DR 6),(DG 7 0),(DR 6),(DR 6),(DR 6),(DG 7 0),(DR 6)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d65_ok : checkDesubTree certSigmaS10Tbl lst_1399 (A0.setP 0 2) d65 = true := rfl
private def d64_l2 : List DesubTree := d65 :: d64_tl
private theorem d64_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1399 A0 0 F 2 d64_l2 = true := checkDesubChildren_cons_of d65_ok d64_tl_ok
private def d66 : DesubTree := (DR 0)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl lst_1399 (A0.setP 0 1) d66 = true := rfl
private def d64_l1 : List DesubTree := d66 :: d64_l2
private theorem d64_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1399 A0 0 F 1 d64_l1 = true := checkDesubChildren_cons_of d66_ok d64_l2_ok
private def d67 : DesubTree := (DR 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl lst_1399 (A0.setP 0 0) d67 = true := rfl
private def d64_l0 : List DesubTree := d67 :: d64_l1
private theorem d64_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1399 A0 0 F 0 d64_l0 = true := checkDesubChildren_cons_of d67_ok d64_l1_ok
private def d64 : DesubTree := BP 0 d64_l0
private theorem d64_ok : checkDesubTree certSigmaS10Tbl lst_1399 A0 d64 = true := checkDesubTree_branchP_of rfl d64_l0_ok
private def t69 : ShortTree := (SN (some (DF 5)) (PL 5 1) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 5)) PF (SN (some (DF 9)) (SN (some (DF 6)) (PL 6 0) (PL 5 1)) (PL 5 1))) PF) PF)))
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [F] t69 = true := rfl
private def h71 : HereWit := (DF 6)
private theorem h71_ok : checkHereWit certSigmaS10Tbl st_1399 2 [T] h71 = true := rfl
private def h73 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h73_ok : checkHereWit certSigmaS10Tbl st_1399 2 [T,F] h73 = true := rfl
private def h75 : HereWit := (DF 5)
private theorem h75_ok : checkHereWit certSigmaS10Tbl st_1399 2 [T,F,F] h75 = true := rfl
private def t76 : ShortTree := PF
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [T,F,F,F] t76 = true := rfl
private def h78 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h78_ok : checkHereWit certSigmaS10Tbl st_1399 2 [T,F,F,T] h78 = true := rfl
private def t79 : ShortTree := (SN (some (DF 5)) (PL 5 1) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SL (DF 9)) PF))) PF) PF)))
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [T,F,F,T,F] t79 = true := rfl
private def t80 : ShortTree := (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 9)) (SL (DF 5)) (PL 5 1))) PF) PF)) PF) PF)
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [T,F,F,T,T] t80 = true := rfl
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [T,F,F,T] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t74 : ShortTree := SN (some h75) t76 t77
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [T,F,F] t74 = true := checkShortTree_node_of h75_ok t76_ok t77_ok
private def t81 : ShortTree := (PL 6 0)
private theorem t81_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [T,F,T] t81 = true := rfl
private def t72 : ShortTree := SN (some h73) t74 t81
private theorem t72_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [T,F] t72 = true := checkShortTree_node_of h73_ok t74_ok t81_ok
private def t82 : ShortTree := (PL 6 0)
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [T,T] t82 = true := rfl
private def t70 : ShortTree := SN (some h71) t72 t82
private theorem t70_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [T] t70 = true := checkShortTree_node_of h71_ok t72_ok t82_ok
private def t68 : ShortTree := SN none t69 t70
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_1399 2 T [] t68 = true := checkShortTree_node_of rfl t69_ok t70_ok
private theorem st_1399_ok : ∃ st mv, certSigmaS10Tbl.get 1399 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1399) (mv := MF 2 T (LD d64) t68) rfl (checkSigmaMove_freeze_of rfl d64_ok t68_ok)

private def st_1400 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T] [F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1400 : SState := ⟨st_1400.frags, setBit4 st_1400.lmask 1⟩
private def d83_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 4 0),(DG 2 1),(DG 2 1),(DG 4 0)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d83_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1400 A0 0 F 3 d83_tl = true := rfl
private def d84_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 4 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d84_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1400 (A0.setP 0 2) 1 T 5 d84_tl = true := rfl
private def d85 : DesubTree := (BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 4 0),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d85_ok : checkDesubTree certSigmaS10Tbl lst_1400 ((A0.setP 0 2).setS 1 4) d85 = true := rfl
private def d84_l4 : List DesubTree := d85 :: d84_tl
private theorem d84_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1400 (A0.setP 0 2) 1 T 4 d84_l4 = true := checkDesubChildren_cons_of d85_ok d84_tl_ok
private def d86 : DesubTree := (DG 2 0)
private theorem d86_ok : checkDesubTree certSigmaS10Tbl lst_1400 ((A0.setP 0 2).setS 1 3) d86 = true := rfl
private def d84_l3 : List DesubTree := d86 :: d84_l4
private theorem d84_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1400 (A0.setP 0 2) 1 T 3 d84_l3 = true := checkDesubChildren_cons_of d86_ok d84_l4_ok
private def d87 : DesubTree := (DG 2 0)
private theorem d87_ok : checkDesubTree certSigmaS10Tbl lst_1400 ((A0.setP 0 2).setS 1 2) d87 = true := rfl
private def d84_l2 : List DesubTree := d87 :: d84_l3
private theorem d84_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1400 (A0.setP 0 2) 1 T 2 d84_l2 = true := checkDesubChildren_cons_of d87_ok d84_l3_ok
private def d88 : DesubTree := (DG 2 0)
private theorem d88_ok : checkDesubTree certSigmaS10Tbl lst_1400 ((A0.setP 0 2).setS 1 1) d88 = true := rfl
private def d84_l1 : List DesubTree := d88 :: d84_l2
private theorem d84_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1400 (A0.setP 0 2) 1 T 1 d84_l1 = true := checkDesubChildren_cons_of d88_ok d84_l2_ok
private def d89 : DesubTree := (DG 2 0)
private theorem d89_ok : checkDesubTree certSigmaS10Tbl lst_1400 ((A0.setP 0 2).setS 1 0) d89 = true := rfl
private def d84_l0 : List DesubTree := d89 :: d84_l1
private theorem d84_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1400 (A0.setP 0 2) 1 T 0 d84_l0 = true := checkDesubChildren_cons_of d89_ok d84_l1_ok
private def d84 : DesubTree := BS 1 d84_l0
private theorem d84_ok : checkDesubTree certSigmaS10Tbl lst_1400 (A0.setP 0 2) d84 = true := checkDesubTree_branchS_of rfl d84_l0_ok
private def d83_l2 : List DesubTree := d84 :: d83_tl
private theorem d83_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1400 A0 0 F 2 d83_l2 = true := checkDesubChildren_cons_of d84_ok d83_tl_ok
private def d90 : DesubTree := (DR 0)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl lst_1400 (A0.setP 0 1) d90 = true := rfl
private def d83_l1 : List DesubTree := d90 :: d83_l2
private theorem d83_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1400 A0 0 F 1 d83_l1 = true := checkDesubChildren_cons_of d90_ok d83_l2_ok
private def d91 : DesubTree := (DR 0)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl lst_1400 (A0.setP 0 0) d91 = true := rfl
private def d83_l0 : List DesubTree := d91 :: d83_l1
private theorem d83_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1400 A0 0 F 0 d83_l0 = true := checkDesubChildren_cons_of d91_ok d83_l1_ok
private def d83 : DesubTree := BP 0 d83_l0
private theorem d83_ok : checkDesubTree certSigmaS10Tbl lst_1400 A0 d83 = true := checkDesubTree_branchP_of rfl d83_l0_ok
private def t92 : ShortTree := (SN none (SN (some (DF 4)) (PL 5 2) (PL 4 1)) (PL 4 1))
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_1400 1 T [] t92 = true := rfl
private theorem st_1400_ok : ∃ st mv, certSigmaS10Tbl.get 1400 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1400) (mv := MF 1 T (LD d83) t92) rfl (checkSigmaMove_freeze_of rfl d83_ok t92_ok)

private def st_1401 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1401 : SState := ⟨st_1401.frags, setBit4 st_1401.lmask 1⟩
private def d93_tl : List DesubTree := [(DR 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d93_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1401 A0 0 F 3 d93_tl = true := rfl
private def d94 : DesubTree := (BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d94_ok : checkDesubTree certSigmaS10Tbl lst_1401 (A0.setP 0 2) d94 = true := rfl
private def d93_l2 : List DesubTree := d94 :: d93_tl
private theorem d93_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1401 A0 0 F 2 d93_l2 = true := checkDesubChildren_cons_of d94_ok d93_tl_ok
private def d95 : DesubTree := (DR 0)
private theorem d95_ok : checkDesubTree certSigmaS10Tbl lst_1401 (A0.setP 0 1) d95 = true := rfl
private def d93_l1 : List DesubTree := d95 :: d93_l2
private theorem d93_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1401 A0 0 F 1 d93_l1 = true := checkDesubChildren_cons_of d95_ok d93_l2_ok
private def d96 : DesubTree := (DR 0)
private theorem d96_ok : checkDesubTree certSigmaS10Tbl lst_1401 (A0.setP 0 0) d96 = true := rfl
private def d93_l0 : List DesubTree := d96 :: d93_l1
private theorem d93_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1401 A0 0 F 0 d93_l0 = true := checkDesubChildren_cons_of d96_ok d93_l1_ok
private def d93 : DesubTree := BP 0 d93_l0
private theorem d93_ok : checkDesubTree certSigmaS10Tbl lst_1401 A0 d93 = true := checkDesubTree_branchP_of rfl d93_l0_ok
private def h99 : HereWit := (DF 6)
private theorem h99_ok : checkHereWit certSigmaS10Tbl st_1401 1 [F] h99 = true := rfl
private def t100 : ShortTree := (PL 6 2)
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [F,F] t100 = true := rfl
private def h102 : HereWit := (DF 2)
private theorem h102_ok : checkHereWit certSigmaS10Tbl st_1401 1 [F,T] h102 = true := rfl
private def t103 : ShortTree := (PL 2 1)
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [F,T,F] t103 = true := rfl
private def h105 : HereWit := (DF 4)
private theorem h105_ok : checkHereWit certSigmaS10Tbl st_1401 1 [F,T,T] h105 = true := rfl
private def h107 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h107_ok : checkHereWit certSigmaS10Tbl st_1401 1 [F,T,T,F] h107 = true := rfl
private def t108 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 2)) (PL 2 1) (PL 6 2)) (PL 6 2)))
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [F,T,T,F,F] t108 = true := rfl
private def t109 : ShortTree := PF
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [F,T,T,F,T] t109 = true := rfl
private def t106 : ShortTree := SN (some h107) t108 t109
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [F,T,T,F] t106 = true := checkShortTree_node_of h107_ok t108_ok t109_ok
private def t110 : ShortTree := PF
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [F,T,T,T] t110 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t110
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [F,T,T] t104 = true := checkShortTree_node_of h105_ok t106_ok t110_ok
private def t101 : ShortTree := SN (some h102) t103 t104
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [F,T] t101 = true := checkShortTree_node_of h102_ok t103_ok t104_ok
private def t98 : ShortTree := SN (some h99) t100 t101
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [F] t98 = true := checkShortTree_node_of h99_ok t100_ok t101_ok
private def h112 : HereWit := (DF 4)
private theorem h112_ok : checkHereWit certSigmaS10Tbl st_1401 1 [T] h112 = true := rfl
private def h114 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h114_ok : checkHereWit certSigmaS10Tbl st_1401 1 [T,F] h114 = true := rfl
private def h116 : HereWit := (DF 2)
private theorem h116_ok : checkHereWit certSigmaS10Tbl st_1401 1 [T,F,F] h116 = true := rfl
private def t117 : ShortTree := PF
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [T,F,F,F] t117 = true := rfl
private def h119 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h119_ok : checkHereWit certSigmaS10Tbl st_1401 1 [T,F,F,T] h119 = true := rfl
private def t120 : ShortTree := (SN (some (DF 6)) (PL 6 2) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SL (DF 5)) PF))) PF) PF)))
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [T,F,F,T,F] t120 = true := rfl
private def t121 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SL (DF 2)) (PL 6 2))) PF) PF)) PF) PF)
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [T,F,F,T,T] t121 = true := rfl
private def t118 : ShortTree := SN (some h119) t120 t121
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [T,F,F,T] t118 = true := checkShortTree_node_of h119_ok t120_ok t121_ok
private def t115 : ShortTree := SN (some h116) t117 t118
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [T,F,F] t115 = true := checkShortTree_node_of h116_ok t117_ok t118_ok
private def t122 : ShortTree := (PL 2 1)
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [T,F,T] t122 = true := rfl
private def t113 : ShortTree := SN (some h114) t115 t122
private theorem t113_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [T,F] t113 = true := checkShortTree_node_of h114_ok t115_ok t122_ok
private def t123 : ShortTree := (PL 2 1)
private theorem t123_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [T,T] t123 = true := rfl
private def t111 : ShortTree := SN (some h112) t113 t123
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [T] t111 = true := checkShortTree_node_of h112_ok t113_ok t123_ok
private def t97 : ShortTree := SN none t98 t111
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_1401 1 T [] t97 = true := checkShortTree_node_of rfl t98_ok t111_ok
private theorem st_1401_ok : ∃ st mv, certSigmaS10Tbl.get 1401 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1401) (mv := MF 1 T (LD d93) t97) rfl (checkSigmaMove_freeze_of rfl d93_ok t97_ok)

private def st_1402 : SState := (SS [(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [2] [] [T] [T,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 1)
private def lst_1402 : SState := ⟨st_1402.frags, setBit4 st_1402.lmask 2⟩
private def d124_tl : List DesubTree := [(DR 6),(BS 0 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DG 9 0),(DL 6),(DL 6),(DG 9 0),(DL 6),(DG 9 0),(DG 9 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d124_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1402 A0 2 F 3 d124_tl = true := rfl
private def d125_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 2 [(DG 9 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(DG 9 0),(DL 6),(DG 9 0),(DG 9 0),(DL 6),(DL 6),(DL 6)]),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d125_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1402 (A0.setP 2 2) 0 T 5 d125_tl = true := rfl
private def d126 : DesubTree := (BS 2 [(DG 9 0),(BP 0 [(DR 0),(DR 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DR 0),(DR 0),(DG 0 0)]),(DL 6),(DL 6),(DG 9 0),(DL 6),(DG 9 0),(DG 9 0),(DL 6),(DL 6),(DL 6)])
private theorem d126_ok : checkDesubTree certSigmaS10Tbl lst_1402 ((A0.setP 2 2).setS 0 4) d126 = true := rfl
private def d125_l4 : List DesubTree := d126 :: d125_tl
private theorem d125_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1402 (A0.setP 2 2) 0 T 4 d125_l4 = true := checkDesubChildren_cons_of d126_ok d125_tl_ok
private def d127 : DesubTree := (DG 2 1)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl lst_1402 ((A0.setP 2 2).setS 0 3) d127 = true := rfl
private def d125_l3 : List DesubTree := d127 :: d125_l4
private theorem d125_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1402 (A0.setP 2 2) 0 T 3 d125_l3 = true := checkDesubChildren_cons_of d127_ok d125_l4_ok
private def d128 : DesubTree := (DG 2 1)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl lst_1402 ((A0.setP 2 2).setS 0 2) d128 = true := rfl
private def d125_l2 : List DesubTree := d128 :: d125_l3
private theorem d125_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1402 (A0.setP 2 2) 0 T 2 d125_l2 = true := checkDesubChildren_cons_of d128_ok d125_l3_ok
private def d129 : DesubTree := (DG 2 1)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl lst_1402 ((A0.setP 2 2).setS 0 1) d129 = true := rfl
private def d125_l1 : List DesubTree := d129 :: d125_l2
private theorem d125_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1402 (A0.setP 2 2) 0 T 1 d125_l1 = true := checkDesubChildren_cons_of d129_ok d125_l2_ok
private def d130 : DesubTree := (DG 2 1)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl lst_1402 ((A0.setP 2 2).setS 0 0) d130 = true := rfl
private def d125_l0 : List DesubTree := d130 :: d125_l1
private theorem d125_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1402 (A0.setP 2 2) 0 T 0 d125_l0 = true := checkDesubChildren_cons_of d130_ok d125_l1_ok
private def d125 : DesubTree := BS 0 d125_l0
private theorem d125_ok : checkDesubTree certSigmaS10Tbl lst_1402 (A0.setP 2 2) d125 = true := checkDesubTree_branchS_of rfl d125_l0_ok
private def d124_l2 : List DesubTree := d125 :: d124_tl
private theorem d124_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1402 A0 2 F 2 d124_l2 = true := checkDesubChildren_cons_of d125_ok d124_tl_ok
private def d131 : DesubTree := (DR 6)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl lst_1402 (A0.setP 2 1) d131 = true := rfl
private def d124_l1 : List DesubTree := d131 :: d124_l2
private theorem d124_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1402 A0 2 F 1 d124_l1 = true := checkDesubChildren_cons_of d131_ok d124_l2_ok
private def d132 : DesubTree := (DR 6)
private theorem d132_ok : checkDesubTree certSigmaS10Tbl lst_1402 (A0.setP 2 0) d132 = true := rfl
private def d124_l0 : List DesubTree := d132 :: d124_l1
private theorem d124_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1402 A0 2 F 0 d124_l0 = true := checkDesubChildren_cons_of d132_ok d124_l1_ok
private def d124 : DesubTree := BP 2 d124_l0
private theorem d124_ok : checkDesubTree certSigmaS10Tbl lst_1402 A0 d124 = true := checkDesubTree_branchP_of rfl d124_l0_ok
private def t133 : ShortTree := (SN none (SN (some (DF 9)) (PL 8 2) (PL 9 1)) (PL 9 1))
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_1402 2 T [] t133 = true := rfl
private theorem st_1402_ok : ∃ st mv, certSigmaS10Tbl.get 1402 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1402) (mv := MF 2 T (LD d124) t133) rfl (checkSigmaMove_freeze_of rfl d124_ok t133_ok)

private def st_1403 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T] [T,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 1)
private def lst_1403 : SState := ⟨st_1403.frags, setBit4 st_1403.lmask 2⟩
private def d134_tl : List DesubTree := [(DR 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d134_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1403 A0 0 F 3 d134_tl = true := rfl
private def d135 : DesubTree := (BS 0 [(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d135_ok : checkDesubTree certSigmaS10Tbl lst_1403 (A0.setP 0 2) d135 = true := rfl
private def d134_l2 : List DesubTree := d135 :: d134_tl
private theorem d134_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1403 A0 0 F 2 d134_l2 = true := checkDesubChildren_cons_of d135_ok d134_tl_ok
private def d136 : DesubTree := (DR 0)
private theorem d136_ok : checkDesubTree certSigmaS10Tbl lst_1403 (A0.setP 0 1) d136 = true := rfl
private def d134_l1 : List DesubTree := d136 :: d134_l2
private theorem d134_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1403 A0 0 F 1 d134_l1 = true := checkDesubChildren_cons_of d136_ok d134_l2_ok
private def d137 : DesubTree := (DR 0)
private theorem d137_ok : checkDesubTree certSigmaS10Tbl lst_1403 (A0.setP 0 0) d137 = true := rfl
private def d134_l0 : List DesubTree := d137 :: d134_l1
private theorem d134_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1403 A0 0 F 0 d134_l0 = true := checkDesubChildren_cons_of d137_ok d134_l1_ok
private def d134 : DesubTree := BP 0 d134_l0
private theorem d134_ok : checkDesubTree certSigmaS10Tbl lst_1403 A0 d134 = true := checkDesubTree_branchP_of rfl d134_l0_ok
private def t138 : ShortTree := (SN none (SN (some (DF 9)) (PL 6 1) (PL 9 1)) (PL 9 1))
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_1403 2 T [] t138 = true := rfl
private theorem st_1403_ok : ∃ st mv, certSigmaS10Tbl.get 1403 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1403) (mv := MF 2 T (LD d134) t138) rfl (checkSigmaMove_freeze_of rfl d134_ok t138_ok)

private def st_1404 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [T,T]),(SF [1,1] [[T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 1)
private def lst_1404 : SState := ⟨st_1404.frags, setBit4 st_1404.lmask 1⟩
private def d139_tl : List DesubTree := [(DR 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d139_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1404 A0 0 F 3 d139_tl = true := rfl
private def d140 : DesubTree := (BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d140_ok : checkDesubTree certSigmaS10Tbl lst_1404 (A0.setP 0 2) d140 = true := rfl
private def d139_l2 : List DesubTree := d140 :: d139_tl
private theorem d139_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1404 A0 0 F 2 d139_l2 = true := checkDesubChildren_cons_of d140_ok d139_tl_ok
private def d141 : DesubTree := (DR 0)
private theorem d141_ok : checkDesubTree certSigmaS10Tbl lst_1404 (A0.setP 0 1) d141 = true := rfl
private def d139_l1 : List DesubTree := d141 :: d139_l2
private theorem d139_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1404 A0 0 F 1 d139_l1 = true := checkDesubChildren_cons_of d141_ok d139_l2_ok
private def d142 : DesubTree := (DR 0)
private theorem d142_ok : checkDesubTree certSigmaS10Tbl lst_1404 (A0.setP 0 0) d142 = true := rfl
private def d139_l0 : List DesubTree := d142 :: d139_l1
private theorem d139_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1404 A0 0 F 0 d139_l0 = true := checkDesubChildren_cons_of d142_ok d139_l1_ok
private def d139 : DesubTree := BP 0 d139_l0
private theorem d139_ok : checkDesubTree certSigmaS10Tbl lst_1404 A0 d139 = true := checkDesubTree_branchP_of rfl d139_l0_ok
private def h145 : HereWit := (DF 5)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_1404 1 [F] h145 = true := rfl
private def h147 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_1404 1 [F,F] h147 = true := rfl
private def t148 : ShortTree := PF
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F,F,F] t148 = true := rfl
private def h150 : HereWit := (DF 4)
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_1404 1 [F,F,T] h150 = true := rfl
private def h152 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h152_ok : checkHereWit certSigmaS10Tbl st_1404 1 [F,F,T,F] h152 = true := rfl
private def h154 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h154_ok : checkHereWit certSigmaS10Tbl st_1404 1 [F,F,T,F,F] h154 = true := rfl
private def t155 : ShortTree := PF
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F,F,T,F,F,F] t155 = true := rfl
private def t156 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F,F,T,F,F,T] t156 = true := rfl
private def t153 : ShortTree := SN (some h154) t155 t156
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F,F,T,F,F] t153 = true := checkShortTree_node_of h154_ok t155_ok t156_ok
private def t157 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 4)) (PL 5 1) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF))
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F,F,T,F,T] t157 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t157
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F,F,T,F] t151 = true := checkShortTree_node_of h152_ok t153_ok t157_ok
private def t158 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F,F,T,T] t158 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t158
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F,F,T] t149 = true := checkShortTree_node_of h150_ok t151_ok t158_ok
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F,F] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t159 : ShortTree := (PL 5 1)
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F,T] t159 = true := rfl
private def t144 : ShortTree := SN (some h145) t146 t159
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [F] t144 = true := checkShortTree_node_of h145_ok t146_ok t159_ok
private def t160 : ShortTree := (PL 5 1)
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [T] t160 = true := rfl
private def t143 : ShortTree := SN none t144 t160
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_1404 1 T [] t143 = true := checkShortTree_node_of rfl t144_ok t160_ok
private theorem st_1404_ok : ∃ st mv, certSigmaS10Tbl.get 1404 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1404) (mv := MF 1 T (LD d139) t143) rfl (checkSigmaMove_freeze_of rfl d139_ok t143_ok)

private def sl2 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (PL 0 0) (PL 2 1))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 1405 sl2 = true := rfl

private def st_1408 : SState := (SS [(SF [0] [] [T,T] [T,T]),(SF [0,0] [[T,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1] [] [T,T] [T,T]),(SF [1,0,1] [[T],[T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2] [] [T,T] [T,T]),(SF [2,1,2] [[T],[T]] [T] [T]),(SF [2,2] [[T,T]] [T] [T])] 1)
private def lst_1408 : SState := ⟨st_1408.frags, setBit4 st_1408.lmask 2⟩
private def d161_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d161_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1408 A0 0 T 1 d161_tl = true := rfl
private def d162 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])
private theorem d162_ok : checkDesubTree certSigmaS10Tbl lst_1408 (A0.setS 0 0) d162 = true := rfl
private def d161_l0 : List DesubTree := d162 :: d161_tl
private theorem d161_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1408 A0 0 T 0 d161_l0 = true := checkDesubChildren_cons_of d162_ok d161_tl_ok
private def d161 : DesubTree := BS 0 d161_l0
private theorem d161_ok : checkDesubTree certSigmaS10Tbl lst_1408 A0 d161 = true := checkDesubTree_branchS_of rfl d161_l0_ok
private def h165 : HereWit := (DF 7)
private theorem h165_ok : checkHereWit certSigmaS10Tbl st_1408 2 [F] h165 = true := rfl
private def h167 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_1408 2 [F,F] h167 = true := rfl
private def t168 : ShortTree := PF
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F,F,F] t168 = true := rfl
private def h170 : HereWit := (DF 7)
private theorem h170_ok : checkHereWit certSigmaS10Tbl st_1408 2 [F,F,T] h170 = true := rfl
private def h172 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h172_ok : checkHereWit certSigmaS10Tbl st_1408 2 [F,F,T,F] h172 = true := rfl
private def h174 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h174_ok : checkHereWit certSigmaS10Tbl st_1408 2 [F,F,T,F,F] h174 = true := rfl
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F,F,T,F,F,F] t175 = true := rfl
private def t176 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F,F,T,F,F,T] t176 = true := rfl
private def t173 : ShortTree := SN (some h174) t175 t176
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F,F,T,F,F] t173 = true := checkShortTree_node_of h174_ok t175_ok t176_ok
private def t177 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF))
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F,F,T,F,T] t177 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t177
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F,F,T,F] t171 = true := checkShortTree_node_of h172_ok t173_ok t177_ok
private def t178 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F,F,T,T] t178 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t178
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F,F,T] t169 = true := checkShortTree_node_of h170_ok t171_ok t178_ok
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F,F] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def t179 : ShortTree := (PL 7 0)
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F,T] t179 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t179
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [F] t164 = true := checkShortTree_node_of h165_ok t166_ok t179_ok
private def t180 : ShortTree := (PL 7 0)
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [T] t180 = true := rfl
private def t163 : ShortTree := SN none t164 t180
private theorem t163_ok : checkShortTree certSigmaS10Tbl st_1408 2 T [] t163 = true := checkShortTree_node_of rfl t164_ok t180_ok
private theorem st_1408_ok : ∃ st mv, certSigmaS10Tbl.get 1408 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1408) (mv := MF 2 T (LD d161) t163) rfl (checkSigmaMove_freeze_of rfl d161_ok t163_ok)

private def sl3 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 1409 sl3 = true := rfl

private def st_1412 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F] [F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F]] [F] [])] 1)
private def lst_1412 : SState := ⟨st_1412.frags, setBit4 st_1412.lmask 2⟩
private def d181_tl : List DesubTree := [(DL 0),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]
private theorem d181_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1412 A0 0 T 7 d181_tl = true := rfl
private def d182 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0)])
private theorem d182_ok : checkDesubTree certSigmaS10Tbl lst_1412 (A0.setS 0 6) d182 = true := rfl
private def d181_l6 : List DesubTree := d182 :: d181_tl
private theorem d181_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1412 A0 0 T 6 d181_l6 = true := checkDesubChildren_cons_of d182_ok d181_tl_ok
private def d183 : DesubTree := (DL 0)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl lst_1412 (A0.setS 0 5) d183 = true := rfl
private def d181_l5 : List DesubTree := d183 :: d181_l6
private theorem d181_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1412 A0 0 T 5 d181_l5 = true := checkDesubChildren_cons_of d183_ok d181_l6_ok
private def d184 : DesubTree := (DL 0)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl lst_1412 (A0.setS 0 4) d184 = true := rfl
private def d181_l4 : List DesubTree := d184 :: d181_l5
private theorem d181_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1412 A0 0 T 4 d181_l4 = true := checkDesubChildren_cons_of d184_ok d181_l5_ok
private def d185 : DesubTree := (DL 0)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl lst_1412 (A0.setS 0 3) d185 = true := rfl
private def d181_l3 : List DesubTree := d185 :: d181_l4
private theorem d181_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1412 A0 0 T 3 d181_l3 = true := checkDesubChildren_cons_of d185_ok d181_l4_ok
private def d186 : DesubTree := (DL 0)
private theorem d186_ok : checkDesubTree certSigmaS10Tbl lst_1412 (A0.setS 0 2) d186 = true := rfl
private def d181_l2 : List DesubTree := d186 :: d181_l3
private theorem d181_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1412 A0 0 T 2 d181_l2 = true := checkDesubChildren_cons_of d186_ok d181_l3_ok
private def d187 : DesubTree := (DL 0)
private theorem d187_ok : checkDesubTree certSigmaS10Tbl lst_1412 (A0.setS 0 1) d187 = true := rfl
private def d181_l1 : List DesubTree := d187 :: d181_l2
private theorem d181_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1412 A0 0 T 1 d181_l1 = true := checkDesubChildren_cons_of d187_ok d181_l2_ok
private def d188 : DesubTree := (DL 0)
private theorem d188_ok : checkDesubTree certSigmaS10Tbl lst_1412 (A0.setS 0 0) d188 = true := rfl
private def d181_l0 : List DesubTree := d188 :: d181_l1
private theorem d181_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1412 A0 0 T 0 d181_l0 = true := checkDesubChildren_cons_of d188_ok d181_l1_ok
private def d181 : DesubTree := BS 0 d181_l0
private theorem d181_ok : checkDesubTree certSigmaS10Tbl lst_1412 A0 d181 = true := checkDesubTree_branchS_of rfl d181_l0_ok
private def t190 : ShortTree := (PR 9 1)
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F] t190 = true := rfl
private def h192 : HereWit := (HS (SW 3683 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h192_ok : checkHereWit certSigmaS10Tbl st_1412 2 [T] h192 = true := rfl
private def h194 : HereWit := (DF 7)
private theorem h194_ok : checkHereWit certSigmaS10Tbl st_1412 2 [F,T] h194 = true := rfl
private def h196 : HereWit := (DF 3)
private theorem h196_ok : checkHereWit certSigmaS10Tbl st_1412 2 [F,F,T] h196 = true := rfl
private def t197 : ShortTree := PF
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,F,F,T] t197 = true := rfl
private def h199 : HereWit := (DF 9)
private theorem h199_ok : checkHereWit certSigmaS10Tbl st_1412 2 [T,F,F,T] h199 = true := rfl
private def t200 : ShortTree := (PR 9 1)
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,T,F,F,T] t200 = true := rfl
private def h202 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h202_ok : checkHereWit certSigmaS10Tbl st_1412 2 [T,T,F,F,T] h202 = true := rfl
private def h204 : HereWit := (DF 7)
private theorem h204_ok : checkHereWit certSigmaS10Tbl st_1412 2 [F,T,T,F,F,T] h204 = true := rfl
private def h206 : HereWit := (DF 3)
private theorem h206_ok : checkHereWit certSigmaS10Tbl st_1412 2 [F,F,T,T,F,F,T] h206 = true := rfl
private def t207 : ShortTree := PF
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,F,F,T,T,F,F,T] t207 = true := rfl
private def h209 : HereWit := (DF 9)
private theorem h209_ok : checkHereWit certSigmaS10Tbl st_1412 2 [T,F,F,T,T,F,F,T] h209 = true := rfl
private def t210 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 9)))) PF)
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,T,F,F,T,T,F,F,T] t210 = true := rfl
private def h212 : HereWit := (DF 7)
private theorem h212_ok : checkHereWit certSigmaS10Tbl st_1412 2 [T,T,F,F,T,T,F,F,T] h212 = true := rfl
private def h214 : HereWit := (DF 3)
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_1412 2 [F,T,T,F,F,T,T,F,F,T] h214 = true := rfl
private def t215 : ShortTree := PF
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,F,T,T,F,F,T,T,F,F,T] t215 = true := rfl
private def h217 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_1412 2 [T,F,T,T,F,F,T,T,F,F,T] h217 = true := rfl
private def t218 : ShortTree := (SL (DF 7))
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,T,F,T,T,F,F,T,T,F,F,T] t218 = true := rfl
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,T,F,T,T,F,F,T,T,F,F,T] t219 = true := rfl
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,F,T,T,F,F,T,T,F,F,T] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t213 : ShortTree := SN (some h214) t215 t216
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,T,T,F,F,T,T,F,F,T] t213 = true := checkShortTree_node_of h214_ok t215_ok t216_ok
private def t220 : ShortTree := PF
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,T,T,F,F,T,T,F,F,T] t220 = true := rfl
private def t211 : ShortTree := SN (some h212) t213 t220
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,T,F,F,T,T,F,F,T] t211 = true := checkShortTree_node_of h212_ok t213_ok t220_ok
private def t208 : ShortTree := SN (some h209) t210 t211
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,F,F,T,T,F,F,T] t208 = true := checkShortTree_node_of h209_ok t210_ok t211_ok
private def t205 : ShortTree := SN (some h206) t207 t208
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,F,T,T,F,F,T] t205 = true := checkShortTree_node_of h206_ok t207_ok t208_ok
private def t221 : ShortTree := (PR 9 1)
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,F,T,T,F,F,T] t221 = true := rfl
private def t203 : ShortTree := SN (some h204) t205 t221
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,T,T,F,F,T] t203 = true := checkShortTree_node_of h204_ok t205_ok t221_ok
private def t222 : ShortTree := PF
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,T,T,F,F,T] t222 = true := rfl
private def t201 : ShortTree := SN (some h202) t203 t222
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,T,F,F,T] t201 = true := checkShortTree_node_of h202_ok t203_ok t222_ok
private def t198 : ShortTree := SN (some h199) t200 t201
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,F,F,T] t198 = true := checkShortTree_node_of h199_ok t200_ok t201_ok
private def t195 : ShortTree := SN (some h196) t197 t198
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,F,T] t195 = true := checkShortTree_node_of h196_ok t197_ok t198_ok
private def t223 : ShortTree := (PR 3 2)
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,F,T] t223 = true := rfl
private def t193 : ShortTree := SN (some h194) t195 t223
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,T] t193 = true := checkShortTree_node_of h194_ok t195_ok t223_ok
private def h225 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h225_ok : checkHereWit certSigmaS10Tbl st_1412 2 [T,T] h225 = true := rfl
private def h227 : HereWit := (DF 7)
private theorem h227_ok : checkHereWit certSigmaS10Tbl st_1412 2 [F,T,T] h227 = true := rfl
private def h229 : HereWit := (DF 3)
private theorem h229_ok : checkHereWit certSigmaS10Tbl st_1412 2 [F,F,T,T] h229 = true := rfl
private def t230 : ShortTree := PF
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,F,F,T,T] t230 = true := rfl
private def t231 : ShortTree := (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) PF))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 7)) (SL (DF 7)))) PF) PF)) PF))
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,F,F,T,T] t231 = true := rfl
private def t228 : ShortTree := SN (some h229) t230 t231
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,F,T,T] t228 = true := checkShortTree_node_of h229_ok t230_ok t231_ok
private def h233 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h233_ok : checkHereWit certSigmaS10Tbl st_1412 2 [T,F,T,T] h233 = true := rfl
private def t234 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 7)) PF))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SL (DF 3)) PF) PF)) PF))) PF)
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,T,F,T,T] t234 = true := rfl
private def t235 : ShortTree := PF
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,T,F,T,T] t235 = true := rfl
private def t232 : ShortTree := SN (some h233) t234 t235
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,F,T,T] t232 = true := checkShortTree_node_of h233_ok t234_ok t235_ok
private def t226 : ShortTree := SN (some h227) t228 t232
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [F,T,T] t226 = true := checkShortTree_node_of h227_ok t228_ok t232_ok
private def t236 : ShortTree := PF
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,T,T] t236 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t236
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T,T] t224 = true := checkShortTree_node_of h225_ok t226_ok t236_ok
private def t191 : ShortTree := SN (some h192) t193 t224
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [T] t191 = true := checkShortTree_node_of h192_ok t193_ok t224_ok
private def t189 : ShortTree := SN none t190 t191
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_1412 2 F [] t189 = true := checkShortTree_node_of rfl t190_ok t191_ok
private theorem st_1412_ok : ∃ st mv, certSigmaS10Tbl.get 1412 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1412) (mv := MF 2 F (LD d181) t189) rfl (checkSigmaMove_freeze_of rfl d181_ok t189_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (HS (SW 2344 1 0 0 0 [1,0,0,4,3]))) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 1413 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (PL 0 0))) PF) PF)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 1414 sl5 = true := rfl

private def sl6 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 1416 sl6 = true := rfl

private def st_1418 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T] [F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1418 : SState := ⟨st_1418.frags, setBit4 st_1418.lmask 1⟩
private def d237_tl : List DesubTree := [(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]
private theorem d237_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1418 A0 0 T 7 d237_tl = true := rfl
private def d238 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0)])
private theorem d238_ok : checkDesubTree certSigmaS10Tbl lst_1418 (A0.setS 0 6) d238 = true := rfl
private def d237_l6 : List DesubTree := d238 :: d237_tl
private theorem d237_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1418 A0 0 T 6 d237_l6 = true := checkDesubChildren_cons_of d238_ok d237_tl_ok
private def d239 : DesubTree := (DL 0)
private theorem d239_ok : checkDesubTree certSigmaS10Tbl lst_1418 (A0.setS 0 5) d239 = true := rfl
private def d237_l5 : List DesubTree := d239 :: d237_l6
private theorem d237_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1418 A0 0 T 5 d237_l5 = true := checkDesubChildren_cons_of d239_ok d237_l6_ok
private def d240 : DesubTree := (DL 0)
private theorem d240_ok : checkDesubTree certSigmaS10Tbl lst_1418 (A0.setS 0 4) d240 = true := rfl
private def d237_l4 : List DesubTree := d240 :: d237_l5
private theorem d237_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1418 A0 0 T 4 d237_l4 = true := checkDesubChildren_cons_of d240_ok d237_l5_ok
private def d241 : DesubTree := (DL 0)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl lst_1418 (A0.setS 0 3) d241 = true := rfl
private def d237_l3 : List DesubTree := d241 :: d237_l4
private theorem d237_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1418 A0 0 T 3 d237_l3 = true := checkDesubChildren_cons_of d241_ok d237_l4_ok
private def d242 : DesubTree := (DL 0)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl lst_1418 (A0.setS 0 2) d242 = true := rfl
private def d237_l2 : List DesubTree := d242 :: d237_l3
private theorem d237_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1418 A0 0 T 2 d237_l2 = true := checkDesubChildren_cons_of d242_ok d237_l3_ok
private def d243 : DesubTree := (DL 0)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl lst_1418 (A0.setS 0 1) d243 = true := rfl
private def d237_l1 : List DesubTree := d243 :: d237_l2
private theorem d237_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1418 A0 0 T 1 d237_l1 = true := checkDesubChildren_cons_of d243_ok d237_l2_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl lst_1418 (A0.setS 0 0) d244 = true := rfl
private def d237_l0 : List DesubTree := d244 :: d237_l1
private theorem d237_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1418 A0 0 T 0 d237_l0 = true := checkDesubChildren_cons_of d244_ok d237_l1_ok
private def d237 : DesubTree := BS 0 d237_l0
private theorem d237_ok : checkDesubTree certSigmaS10Tbl lst_1418 A0 d237 = true := checkDesubTree_branchS_of rfl d237_l0_ok
private def t246 : ShortTree := (PR 5 1)
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [F] t246 = true := rfl
private def h248 : HereWit := (HS (SW 3684 0 2 0 0 [0,1,2,3,5,4,6,7]))
private theorem h248_ok : checkHereWit certSigmaS10Tbl st_1418 1 [T] h248 = true := rfl
private def h250 : HereWit := (DF 4)
private theorem h250_ok : checkHereWit certSigmaS10Tbl st_1418 1 [F,T] h250 = true := rfl
private def h252 : HereWit := (DF 2)
private theorem h252_ok : checkHereWit certSigmaS10Tbl st_1418 1 [F,F,T] h252 = true := rfl
private def t253 : ShortTree := PF
private theorem t253_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [F,F,F,T] t253 = true := rfl
private def h255 : HereWit := (DF 5)
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_1418 1 [T,F,F,T] h255 = true := rfl
private def t256 : ShortTree := (PR 5 1)
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [F,T,F,F,T] t256 = true := rfl
private def h258 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h258_ok : checkHereWit certSigmaS10Tbl st_1418 1 [T,T,F,F,T] h258 = true := rfl
private def t259 : ShortTree := (SN (some (DF 4)) (PR 6 1) (PR 5 1))
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [F,T,T,F,F,T] t259 = true := rfl
private def t260 : ShortTree := PF
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [T,T,T,F,F,T] t260 = true := rfl
private def t257 : ShortTree := SN (some h258) t259 t260
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [T,T,F,F,T] t257 = true := checkShortTree_node_of h258_ok t259_ok t260_ok
private def t254 : ShortTree := SN (some h255) t256 t257
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [T,F,F,T] t254 = true := checkShortTree_node_of h255_ok t256_ok t257_ok
private def t251 : ShortTree := SN (some h252) t253 t254
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [F,F,T] t251 = true := checkShortTree_node_of h252_ok t253_ok t254_ok
private def t261 : ShortTree := (PR 2 2)
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [T,F,T] t261 = true := rfl
private def t249 : ShortTree := SN (some h250) t251 t261
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [F,T] t249 = true := checkShortTree_node_of h250_ok t251_ok t261_ok
private def t262 : ShortTree := (PR 6 1)
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [T,T] t262 = true := rfl
private def t247 : ShortTree := SN (some h248) t249 t262
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [T] t247 = true := checkShortTree_node_of h248_ok t249_ok t262_ok
private def t245 : ShortTree := SN none t246 t247
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_1418 1 F [] t245 = true := checkShortTree_node_of rfl t246_ok t247_ok
private theorem st_1418_ok : ∃ st mv, certSigmaS10Tbl.get 1418 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1418) (mv := MF 1 F (LD d237) t245) rfl (checkSigmaMove_freeze_of rfl d237_ok t245_ok)

private def sl7 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (HS (SW 2345 1 0 0 0 [1,0,0,4,3]))) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 1419 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 5),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (PL 4 0) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 1420 sl8 = true := rfl

private def st_1421 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T] [F]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1421 : SState := ⟨st_1421.frags, setBit4 st_1421.lmask 1⟩
private def d263_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d263_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1421 A0 0 T 9 d263_tl = true := rfl
private def d264 : DesubTree := (BP 1 [(DG 2 1),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d264_ok : checkDesubTree certSigmaS10Tbl lst_1421 (A0.setS 0 8) d264 = true := rfl
private def d263_l8 : List DesubTree := d264 :: d263_tl
private theorem d263_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1421 A0 0 T 8 d263_l8 = true := checkDesubChildren_cons_of d264_ok d263_tl_ok
private def d265 : DesubTree := (DL 0)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl lst_1421 (A0.setS 0 7) d265 = true := rfl
private def d263_l7 : List DesubTree := d265 :: d263_l8
private theorem d263_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1421 A0 0 T 7 d263_l7 = true := checkDesubChildren_cons_of d265_ok d263_l8_ok
private def d266 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0)]),(DG 2 1)])
private theorem d266_ok : checkDesubTree certSigmaS10Tbl lst_1421 (A0.setS 0 6) d266 = true := rfl
private def d263_l6 : List DesubTree := d266 :: d263_l7
private theorem d263_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1421 A0 0 T 6 d263_l6 = true := checkDesubChildren_cons_of d266_ok d263_l7_ok
private def d267 : DesubTree := (DL 0)
private theorem d267_ok : checkDesubTree certSigmaS10Tbl lst_1421 (A0.setS 0 5) d267 = true := rfl
private def d263_l5 : List DesubTree := d267 :: d263_l6
private theorem d263_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1421 A0 0 T 5 d263_l5 = true := checkDesubChildren_cons_of d267_ok d263_l6_ok
private def d268 : DesubTree := (DL 0)
private theorem d268_ok : checkDesubTree certSigmaS10Tbl lst_1421 (A0.setS 0 4) d268 = true := rfl
private def d263_l4 : List DesubTree := d268 :: d263_l5
private theorem d263_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1421 A0 0 T 4 d263_l4 = true := checkDesubChildren_cons_of d268_ok d263_l5_ok
private def d269 : DesubTree := (DL 0)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl lst_1421 (A0.setS 0 3) d269 = true := rfl
private def d263_l3 : List DesubTree := d269 :: d263_l4
private theorem d263_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1421 A0 0 T 3 d263_l3 = true := checkDesubChildren_cons_of d269_ok d263_l4_ok
private def d270 : DesubTree := (DL 0)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl lst_1421 (A0.setS 0 2) d270 = true := rfl
private def d263_l2 : List DesubTree := d270 :: d263_l3
private theorem d263_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1421 A0 0 T 2 d263_l2 = true := checkDesubChildren_cons_of d270_ok d263_l3_ok
private def d271 : DesubTree := (DL 0)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl lst_1421 (A0.setS 0 1) d271 = true := rfl
private def d263_l1 : List DesubTree := d271 :: d263_l2
private theorem d263_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1421 A0 0 T 1 d263_l1 = true := checkDesubChildren_cons_of d271_ok d263_l2_ok
private def d272 : DesubTree := (DL 0)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl lst_1421 (A0.setS 0 0) d272 = true := rfl
private def d263_l0 : List DesubTree := d272 :: d263_l1
private theorem d263_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1421 A0 0 T 0 d263_l0 = true := checkDesubChildren_cons_of d272_ok d263_l1_ok
private def d263 : DesubTree := BS 0 d263_l0
private theorem d263_ok : checkDesubTree certSigmaS10Tbl lst_1421 A0 d263 = true := checkDesubTree_branchS_of rfl d263_l0_ok
private def h275 : HereWit := (DF 2)
private theorem h275_ok : checkHereWit certSigmaS10Tbl st_1421 1 [F] h275 = true := rfl
private def t276 : ShortTree := (PR 2 2)
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [F,F] t276 = true := rfl
private def h278 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h278_ok : checkHereWit certSigmaS10Tbl st_1421 1 [T,F] h278 = true := rfl
private def h280 : HereWit := (DF 4)
private theorem h280_ok : checkHereWit certSigmaS10Tbl st_1421 1 [F,T,F] h280 = true := rfl
private def t281 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))) (SN (some (DF 4)) (PR 6 1) (PR 2 2)) PF)))
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [F,F,T,F] t281 = true := rfl
private def t282 : ShortTree := PF
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [T,F,T,F] t282 = true := rfl
private def t279 : ShortTree := SN (some h280) t281 t282
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [F,T,F] t279 = true := checkShortTree_node_of h280_ok t281_ok t282_ok
private def t283 : ShortTree := (PR 6 1)
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [T,T,F] t283 = true := rfl
private def t277 : ShortTree := SN (some h278) t279 t283
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [T,F] t277 = true := checkShortTree_node_of h278_ok t279_ok t283_ok
private def t274 : ShortTree := SN (some h275) t276 t277
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [F] t274 = true := checkShortTree_node_of h275_ok t276_ok t277_ok
private def h285 : HereWit := (HS (SW 3667 0 2 0 0 [0,4,1,2,3,6,5,8,7]))
private theorem h285_ok : checkHereWit certSigmaS10Tbl st_1421 1 [T] h285 = true := rfl
private def h287 : HereWit := (DF 4)
private theorem h287_ok : checkHereWit certSigmaS10Tbl st_1421 1 [F,T] h287 = true := rfl
private def h289 : HereWit := (DF 2)
private theorem h289_ok : checkHereWit certSigmaS10Tbl st_1421 1 [F,F,T] h289 = true := rfl
private def t290 : ShortTree := PF
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [F,F,F,T] t290 = true := rfl
private def h292 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h292_ok : checkHereWit certSigmaS10Tbl st_1421 1 [T,F,F,T] h292 = true := rfl
private def t293 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (PR 6 1) (SL (DF 4)))) PF) PF))) PF)
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [F,T,F,F,T] t293 = true := rfl
private def h295 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h295_ok : checkHereWit certSigmaS10Tbl st_1421 1 [T,T,F,F,T] h295 = true := rfl
private def h297 : HereWit := (DF 4)
private theorem h297_ok : checkHereWit certSigmaS10Tbl st_1421 1 [F,T,T,F,F,T] h297 = true := rfl
private def t298 : ShortTree := (PR 6 1)
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [F,F,T,T,F,F,T] t298 = true := rfl
private def t299 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [T,F,T,T,F,F,T] t299 = true := rfl
private def t296 : ShortTree := SN (some h297) t298 t299
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [F,T,T,F,F,T] t296 = true := checkShortTree_node_of h297_ok t298_ok t299_ok
private def t300 : ShortTree := PF
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [T,T,T,F,F,T] t300 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t300
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [T,T,F,F,T] t294 = true := checkShortTree_node_of h295_ok t296_ok t300_ok
private def t291 : ShortTree := SN (some h292) t293 t294
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [T,F,F,T] t291 = true := checkShortTree_node_of h292_ok t293_ok t294_ok
private def t288 : ShortTree := SN (some h289) t290 t291
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [F,F,T] t288 = true := checkShortTree_node_of h289_ok t290_ok t291_ok
private def t301 : ShortTree := (PR 2 2)
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [T,F,T] t301 = true := rfl
private def t286 : ShortTree := SN (some h287) t288 t301
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [F,T] t286 = true := checkShortTree_node_of h287_ok t288_ok t301_ok
private def t302 : ShortTree := (PR 6 1)
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [T,T] t302 = true := rfl
private def t284 : ShortTree := SN (some h285) t286 t302
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [T] t284 = true := checkShortTree_node_of h285_ok t286_ok t302_ok
private def t273 : ShortTree := SN none t274 t284
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_1421 1 F [] t273 = true := checkShortTree_node_of rfl t274_ok t284_ok
private theorem st_1421_ok : ∃ st mv, certSigmaS10Tbl.get 1421 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1421) (mv := MF 1 F (LD d263) t273) rfl (checkSigmaMove_freeze_of rfl d263_ok t273_ok)

private def sl9 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 3)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF)))),
  (MF 1 T (LD (BS 1 [(DL 5),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (PL 4 0) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 1422 sl9 = true := rfl

private def st_1424 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1424 : SState := ⟨st_1424.frags, setBit4 st_1424.lmask 2⟩
private def d303_tl : List DesubTree := [(DL 0),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]
private theorem d303_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1424 A0 0 T 7 d303_tl = true := rfl
private def d304 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0)])
private theorem d304_ok : checkDesubTree certSigmaS10Tbl lst_1424 (A0.setS 0 6) d304 = true := rfl
private def d303_l6 : List DesubTree := d304 :: d303_tl
private theorem d303_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1424 A0 0 T 6 d303_l6 = true := checkDesubChildren_cons_of d304_ok d303_tl_ok
private def d305 : DesubTree := (DL 0)
private theorem d305_ok : checkDesubTree certSigmaS10Tbl lst_1424 (A0.setS 0 5) d305 = true := rfl
private def d303_l5 : List DesubTree := d305 :: d303_l6
private theorem d303_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1424 A0 0 T 5 d303_l5 = true := checkDesubChildren_cons_of d305_ok d303_l6_ok
private def d306 : DesubTree := (DL 0)
private theorem d306_ok : checkDesubTree certSigmaS10Tbl lst_1424 (A0.setS 0 4) d306 = true := rfl
private def d303_l4 : List DesubTree := d306 :: d303_l5
private theorem d303_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1424 A0 0 T 4 d303_l4 = true := checkDesubChildren_cons_of d306_ok d303_l5_ok
private def d307 : DesubTree := (DL 0)
private theorem d307_ok : checkDesubTree certSigmaS10Tbl lst_1424 (A0.setS 0 3) d307 = true := rfl
private def d303_l3 : List DesubTree := d307 :: d303_l4
private theorem d303_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1424 A0 0 T 3 d303_l3 = true := checkDesubChildren_cons_of d307_ok d303_l4_ok
private def d308 : DesubTree := (DL 0)
private theorem d308_ok : checkDesubTree certSigmaS10Tbl lst_1424 (A0.setS 0 2) d308 = true := rfl
private def d303_l2 : List DesubTree := d308 :: d303_l3
private theorem d303_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1424 A0 0 T 2 d303_l2 = true := checkDesubChildren_cons_of d308_ok d303_l3_ok
private def d309 : DesubTree := (DL 0)
private theorem d309_ok : checkDesubTree certSigmaS10Tbl lst_1424 (A0.setS 0 1) d309 = true := rfl
private def d303_l1 : List DesubTree := d309 :: d303_l2
private theorem d303_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1424 A0 0 T 1 d303_l1 = true := checkDesubChildren_cons_of d309_ok d303_l2_ok
private def d310 : DesubTree := (DL 0)
private theorem d310_ok : checkDesubTree certSigmaS10Tbl lst_1424 (A0.setS 0 0) d310 = true := rfl
private def d303_l0 : List DesubTree := d310 :: d303_l1
private theorem d303_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1424 A0 0 T 0 d303_l0 = true := checkDesubChildren_cons_of d310_ok d303_l1_ok
private def d303 : DesubTree := BS 0 d303_l0
private theorem d303_ok : checkDesubTree certSigmaS10Tbl lst_1424 A0 d303 = true := checkDesubTree_branchS_of rfl d303_l0_ok
private def h313 : HereWit := (HS (SW 3687 0 1 0 0 [0,1,3,2,4,7,5,6]))
private theorem h313_ok : checkHereWit certSigmaS10Tbl st_1424 2 [F] h313 = true := rfl
private def t314 : ShortTree := (PR 3 2)
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,F] t314 = true := rfl
private def h316 : HereWit := (DF 6)
private theorem h316_ok : checkHereWit certSigmaS10Tbl st_1424 2 [T,F] h316 = true := rfl
private def h318 : HereWit := (DF 3)
private theorem h318_ok : checkHereWit certSigmaS10Tbl st_1424 2 [F,T,F] h318 = true := rfl
private def h320 : HereWit := (DF 7)
private theorem h320_ok : checkHereWit certSigmaS10Tbl st_1424 2 [F,F,T,F] h320 = true := rfl
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,F,F,T,F] t321 = true := rfl
private def h323 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h323_ok : checkHereWit certSigmaS10Tbl st_1424 2 [T,F,F,T,F] h323 = true := rfl
private def t324 : ShortTree := (PR 3 2)
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,T,F,F,T,F] t324 = true := rfl
private def t325 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (PR 6 2) (PR 3 2)) PF)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,T,F,F,T,F] t325 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t325
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,F,F,T,F] t322 = true := checkShortTree_node_of h323_ok t324_ok t325_ok
private def t319 : ShortTree := SN (some h320) t321 t322
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,F,T,F] t319 = true := checkShortTree_node_of h320_ok t321_ok t322_ok
private def t326 : ShortTree := PF
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,F,T,F] t326 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t326
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,T,F] t317 = true := checkShortTree_node_of h318_ok t319_ok t326_ok
private def t327 : ShortTree := (PR 6 2)
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,T,F] t327 = true := rfl
private def t315 : ShortTree := SN (some h316) t317 t327
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,F] t315 = true := checkShortTree_node_of h316_ok t317_ok t327_ok
private def t312 : ShortTree := SN (some h313) t314 t315
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F] t312 = true := checkShortTree_node_of h313_ok t314_ok t315_ok
private def h329 : HereWit := (DF 6)
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_1424 2 [T] h329 = true := rfl
private def h331 : HereWit := (DF 3)
private theorem h331_ok : checkHereWit certSigmaS10Tbl st_1424 2 [F,T] h331 = true := rfl
private def h333 : HereWit := (DF 9)
private theorem h333_ok : checkHereWit certSigmaS10Tbl st_1424 2 [F,F,T] h333 = true := rfl
private def t334 : ShortTree := PF
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,F,F,T] t334 = true := rfl
private def h336 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h336_ok : checkHereWit certSigmaS10Tbl st_1424 2 [T,F,F,T] h336 = true := rfl
private def h338 : HereWit := (DF 3)
private theorem h338_ok : checkHereWit certSigmaS10Tbl st_1424 2 [F,T,F,F,T] h338 = true := rfl
private def h340 : HereWit := (DF 7)
private theorem h340_ok : checkHereWit certSigmaS10Tbl st_1424 2 [F,F,T,F,F,T] h340 = true := rfl
private def t341 : ShortTree := PF
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,F,F,T,F,F,T] t341 = true := rfl
private def h343 : HereWit := (DF 9)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_1424 2 [T,F,F,T,F,F,T] h343 = true := rfl
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,T,F,F,T,F,F,T] t344 = true := rfl
private def h346 : HereWit := (DF 3)
private theorem h346_ok : checkHereWit certSigmaS10Tbl st_1424 2 [T,T,F,F,T,F,F,T] h346 = true := rfl
private def h348 : HereWit := (DF 3)
private theorem h348_ok : checkHereWit certSigmaS10Tbl st_1424 2 [F,T,T,F,F,T,F,F,T] h348 = true := rfl
private def h350 : HereWit := (DF 9)
private theorem h350_ok : checkHereWit certSigmaS10Tbl st_1424 2 [F,F,T,T,F,F,T,F,F,T] h350 = true := rfl
private def t351 : ShortTree := PF
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,F,F,T,T,F,F,T,F,F,T] t351 = true := rfl
private def h353 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 3 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h353_ok : checkHereWit certSigmaS10Tbl st_1424 2 [T,F,F,T,T,F,F,T,F,F,T] h353 = true := rfl
private def t354 : ShortTree := (PR 6 2)
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,T,F,F,T,T,F,F,T,F,F,T] t354 = true := rfl
private def t355 : ShortTree := (SL (DF 3))
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,T,F,F,T,T,F,F,T,F,F,T] t355 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t355
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,F,F,T,T,F,F,T,F,F,T] t352 = true := checkShortTree_node_of h353_ok t354_ok t355_ok
private def t349 : ShortTree := SN (some h350) t351 t352
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,F,T,T,F,F,T,F,F,T] t349 = true := checkShortTree_node_of h350_ok t351_ok t352_ok
private def t356 : ShortTree := PF
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,F,T,T,F,F,T,F,F,T] t356 = true := rfl
private def t347 : ShortTree := SN (some h348) t349 t356
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,T,T,F,F,T,F,F,T] t347 = true := checkShortTree_node_of h348_ok t349_ok t356_ok
private def t357 : ShortTree := PF
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,T,T,F,F,T,F,F,T] t357 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t357
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,T,F,F,T,F,F,T] t345 = true := checkShortTree_node_of h346_ok t347_ok t357_ok
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,F,F,T,F,F,T] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t339 : ShortTree := SN (some h340) t341 t342
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,F,T,F,F,T] t339 = true := checkShortTree_node_of h340_ok t341_ok t342_ok
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,F,T,F,F,T] t358 = true := rfl
private def t337 : ShortTree := SN (some h338) t339 t358
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,T,F,F,T] t337 = true := checkShortTree_node_of h338_ok t339_ok t358_ok
private def t359 : ShortTree := (SN (some (DF 3)) (SN (some (DF 9)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) (PR 3 2))) PF) PF)) PF)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,T,F,F,T] t359 = true := rfl
private def t335 : ShortTree := SN (some h336) t337 t359
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,F,F,T] t335 = true := checkShortTree_node_of h336_ok t337_ok t359_ok
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,F,T] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def t360 : ShortTree := (PR 3 2)
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,F,T] t360 = true := rfl
private def t330 : ShortTree := SN (some h331) t332 t360
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [F,T] t330 = true := checkShortTree_node_of h331_ok t332_ok t360_ok
private def t361 : ShortTree := (PR 6 2)
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T,T] t361 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t361
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [T] t328 = true := checkShortTree_node_of h329_ok t330_ok t361_ok
private def t311 : ShortTree := SN none t312 t328
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_1424 2 F [] t311 = true := checkShortTree_node_of rfl t312_ok t328_ok
private theorem st_1424_ok : ∃ st mv, certSigmaS10Tbl.get 1424 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1424) (mv := MF 2 F (LD d303) t311) rfl (checkSigmaMove_freeze_of rfl d303_ok t311_ok)

private def st_1425 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] [])] 0)
private def h364 : HereWit := (HS (SW 2347 1 0 0 0 [1,2,0,4,3]))
private theorem h364_ok : checkHereWit certSigmaS10Tbl st_1425 0 [F] h364 = true := rfl
private def h366 : HereWit := (DF 0)
private theorem h366_ok : checkHereWit certSigmaS10Tbl st_1425 0 [F,F] h366 = true := rfl
private def t367 : ShortTree := PF
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_1425 0 T [F,F,F] t367 = true := rfl
private def h369 : HereWit := (DF 2)
private theorem h369_ok : checkHereWit certSigmaS10Tbl st_1425 0 [F,F,T] h369 = true := rfl
private def t370 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 3)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_1425 0 T [F,F,T,F] t370 = true := rfl
private def t371 : ShortTree := (SN (some (DF 1)) (SN (some (DF 3)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_1425 0 T [F,F,T,T] t371 = true := rfl
private def t368 : ShortTree := SN (some h369) t370 t371
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_1425 0 T [F,F,T] t368 = true := checkShortTree_node_of h369_ok t370_ok t371_ok
private def t365 : ShortTree := SN (some h366) t367 t368
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_1425 0 T [F,F] t365 = true := checkShortTree_node_of h366_ok t367_ok t368_ok
private def t372 : ShortTree := (PL 1 0)
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_1425 0 T [F,T] t372 = true := rfl
private def t363 : ShortTree := SN (some h364) t365 t372
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_1425 0 T [F] t363 = true := checkShortTree_node_of h364_ok t365_ok t372_ok
private def t373 : ShortTree := (PL 1 0)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_1425 0 T [T] t373 = true := rfl
private def t362 : ShortTree := SN none t363 t373
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_1425 0 T [] t362 = true := checkShortTree_node_of rfl t363_ok t373_ok
private theorem st_1425_ok : ∃ st mv, certSigmaS10Tbl.get 1425 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1425) (mv := MF 0 T (LS (SW 2346 0 1 0 0 [0,1,2,3,4,5,6,7])) t362) rfl (checkSigmaMove_freeze_of rfl rfl t362_ok)

private def sl10 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 1426 sl10 = true := rfl

private def st_1427 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T] [F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1427 : SState := ⟨st_1427.frags, setBit4 st_1427.lmask 1⟩
private def d374_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d374_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1427 A0 0 T 9 d374_tl = true := rfl
private def d375 : DesubTree := (BP 1 [(DG 2 1),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d375_ok : checkDesubTree certSigmaS10Tbl lst_1427 (A0.setS 0 8) d375 = true := rfl
private def d374_l8 : List DesubTree := d375 :: d374_tl
private theorem d374_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1427 A0 0 T 8 d374_l8 = true := checkDesubChildren_cons_of d375_ok d374_tl_ok
private def d376 : DesubTree := (DL 0)
private theorem d376_ok : checkDesubTree certSigmaS10Tbl lst_1427 (A0.setS 0 7) d376 = true := rfl
private def d374_l7 : List DesubTree := d376 :: d374_l8
private theorem d374_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1427 A0 0 T 7 d374_l7 = true := checkDesubChildren_cons_of d376_ok d374_l8_ok
private def d377 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0)]),(DG 2 1)])
private theorem d377_ok : checkDesubTree certSigmaS10Tbl lst_1427 (A0.setS 0 6) d377 = true := rfl
private def d374_l6 : List DesubTree := d377 :: d374_l7
private theorem d374_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1427 A0 0 T 6 d374_l6 = true := checkDesubChildren_cons_of d377_ok d374_l7_ok
private def d378 : DesubTree := (DL 0)
private theorem d378_ok : checkDesubTree certSigmaS10Tbl lst_1427 (A0.setS 0 5) d378 = true := rfl
private def d374_l5 : List DesubTree := d378 :: d374_l6
private theorem d374_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1427 A0 0 T 5 d374_l5 = true := checkDesubChildren_cons_of d378_ok d374_l6_ok
private def d379 : DesubTree := (DL 0)
private theorem d379_ok : checkDesubTree certSigmaS10Tbl lst_1427 (A0.setS 0 4) d379 = true := rfl
private def d374_l4 : List DesubTree := d379 :: d374_l5
private theorem d374_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1427 A0 0 T 4 d374_l4 = true := checkDesubChildren_cons_of d379_ok d374_l5_ok
private def d380 : DesubTree := (DL 0)
private theorem d380_ok : checkDesubTree certSigmaS10Tbl lst_1427 (A0.setS 0 3) d380 = true := rfl
private def d374_l3 : List DesubTree := d380 :: d374_l4
private theorem d374_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1427 A0 0 T 3 d374_l3 = true := checkDesubChildren_cons_of d380_ok d374_l4_ok
private def d381 : DesubTree := (DL 0)
private theorem d381_ok : checkDesubTree certSigmaS10Tbl lst_1427 (A0.setS 0 2) d381 = true := rfl
private def d374_l2 : List DesubTree := d381 :: d374_l3
private theorem d374_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1427 A0 0 T 2 d374_l2 = true := checkDesubChildren_cons_of d381_ok d374_l3_ok
private def d382 : DesubTree := (DL 0)
private theorem d382_ok : checkDesubTree certSigmaS10Tbl lst_1427 (A0.setS 0 1) d382 = true := rfl
private def d374_l1 : List DesubTree := d382 :: d374_l2
private theorem d374_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1427 A0 0 T 1 d374_l1 = true := checkDesubChildren_cons_of d382_ok d374_l2_ok
private def d383 : DesubTree := (DL 0)
private theorem d383_ok : checkDesubTree certSigmaS10Tbl lst_1427 (A0.setS 0 0) d383 = true := rfl
private def d374_l0 : List DesubTree := d383 :: d374_l1
private theorem d374_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1427 A0 0 T 0 d374_l0 = true := checkDesubChildren_cons_of d383_ok d374_l1_ok
private def d374 : DesubTree := BS 0 d374_l0
private theorem d374_ok : checkDesubTree certSigmaS10Tbl lst_1427 A0 d374 = true := checkDesubTree_branchS_of rfl d374_l0_ok
private def h386 : HereWit := (DF 2)
private theorem h386_ok : checkHereWit certSigmaS10Tbl st_1427 1 [F] h386 = true := rfl
private def t387 : ShortTree := (PR 2 2)
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [F,F] t387 = true := rfl
private def h389 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))
private theorem h389_ok : checkHereWit certSigmaS10Tbl st_1427 1 [T,F] h389 = true := rfl
private def h391 : HereWit := (DF 3)
private theorem h391_ok : checkHereWit certSigmaS10Tbl st_1427 1 [F,T,F] h391 = true := rfl
private def t392 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]))) (SN (some (DF 3)) (PR 5 1) (PR 2 2)) PF)))
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [F,F,T,F] t392 = true := rfl
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [T,F,T,F] t393 = true := rfl
private def t390 : ShortTree := SN (some h391) t392 t393
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [F,T,F] t390 = true := checkShortTree_node_of h391_ok t392_ok t393_ok
private def t394 : ShortTree := (PR 5 1)
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [T,T,F] t394 = true := rfl
private def t388 : ShortTree := SN (some h389) t390 t394
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [T,F] t388 = true := checkShortTree_node_of h389_ok t390_ok t394_ok
private def t385 : ShortTree := SN (some h386) t387 t388
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [F] t385 = true := checkShortTree_node_of h386_ok t387_ok t388_ok
private def h396 : HereWit := (HS (SW 3668 0 2 0 0 [0,3,1,2,5,4,6,8,7]))
private theorem h396_ok : checkHereWit certSigmaS10Tbl st_1427 1 [T] h396 = true := rfl
private def h398 : HereWit := (DF 3)
private theorem h398_ok : checkHereWit certSigmaS10Tbl st_1427 1 [F,T] h398 = true := rfl
private def h400 : HereWit := (DF 2)
private theorem h400_ok : checkHereWit certSigmaS10Tbl st_1427 1 [F,F,T] h400 = true := rfl
private def t401 : ShortTree := PF
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [F,F,F,T] t401 = true := rfl
private def h403 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 3)]))
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_1427 1 [T,F,F,T] h403 = true := rfl
private def t404 : ShortTree := (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 3)]))) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 5)) (PR 5 1) (SL (DF 3)))) PF) PF))) PF)
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [F,T,F,F,T] t404 = true := rfl
private def h406 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 3)]))
private theorem h406_ok : checkHereWit certSigmaS10Tbl st_1427 1 [T,T,F,F,T] h406 = true := rfl
private def h408 : HereWit := (DF 3)
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_1427 1 [F,T,T,F,F,T] h408 = true := rfl
private def t409 : ShortTree := (PR 5 1)
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [F,F,T,T,F,F,T] t409 = true := rfl
private def t410 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 3)]))) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 3),(DL 0),(DL 3),(DL 0),(DL 3)]))) (SN (some (DF 3)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [T,F,T,T,F,F,T] t410 = true := rfl
private def t407 : ShortTree := SN (some h408) t409 t410
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [F,T,T,F,F,T] t407 = true := checkShortTree_node_of h408_ok t409_ok t410_ok
private def t411 : ShortTree := PF
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [T,T,T,F,F,T] t411 = true := rfl
private def t405 : ShortTree := SN (some h406) t407 t411
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [T,T,F,F,T] t405 = true := checkShortTree_node_of h406_ok t407_ok t411_ok
private def t402 : ShortTree := SN (some h403) t404 t405
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [T,F,F,T] t402 = true := checkShortTree_node_of h403_ok t404_ok t405_ok
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [F,F,T] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t412 : ShortTree := (PR 2 2)
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [T,F,T] t412 = true := rfl
private def t397 : ShortTree := SN (some h398) t399 t412
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [F,T] t397 = true := checkShortTree_node_of h398_ok t399_ok t412_ok
private def t413 : ShortTree := (PR 5 1)
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [T,T] t413 = true := rfl
private def t395 : ShortTree := SN (some h396) t397 t413
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [T] t395 = true := checkShortTree_node_of h396_ok t397_ok t413_ok
private def t384 : ShortTree := SN none t385 t395
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_1427 1 F [] t384 = true := checkShortTree_node_of rfl t385_ok t395_ok
private theorem st_1427_ok : ∃ st mv, certSigmaS10Tbl.get 1427 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1427) (mv := MF 1 F (LD d374) t384) rfl (checkSigmaMove_freeze_of rfl d374_ok t384_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 3)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 1428 sl11 = true := rfl

private def st_1429 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] [])] 0)
private def lst_1429 : SState := ⟨st_1429.frags, setBit4 st_1429.lmask 1⟩
private def d414_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(BP 1 [(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(BP 1 [(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4)]
private theorem d414_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1429 A0 1 T 1 d414_tl = true := rfl
private def d415 : DesubTree := (BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 7 0),(DR 4)])
private theorem d415_ok : checkDesubTree certSigmaS10Tbl lst_1429 (A0.setS 1 0) d415 = true := rfl
private def d414_l0 : List DesubTree := d415 :: d414_tl
private theorem d414_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1429 A0 1 T 0 d414_l0 = true := checkDesubChildren_cons_of d415_ok d414_tl_ok
private def d414 : DesubTree := BS 1 d414_l0
private theorem d414_ok : checkDesubTree certSigmaS10Tbl lst_1429 A0 d414 = true := checkDesubTree_branchS_of rfl d414_l0_ok
private def t416 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 4)) (PL 4 0) (PL 7 1)) (PL 7 1))) (PL 7 1)) (PL 7 1))
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_1429 1 T [] t416 = true := rfl
private theorem st_1429_ok : ∃ st mv, certSigmaS10Tbl.get 1429 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1429) (mv := MF 1 T (LD d414) t416) rfl (checkSigmaMove_freeze_of rfl d414_ok t416_ok)

private def st_1430 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1430 : SState := ⟨st_1430.frags, setBit4 st_1430.lmask 2⟩
private def d417_tl : List DesubTree := [(DL 0),(BP 0 [(BS 2 [(DG 7 1),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DL 6),(DL 6)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(BS 2 [(DG 7 1),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DL 6),(DL 6)]),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])]
private theorem d417_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1430 A0 0 T 7 d417_tl = true := rfl
private def d418 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(BS 2 [(DG 7 1),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DL 6),(DL 6)]),(DG 1 0),(DR 0)])
private theorem d418_ok : checkDesubTree certSigmaS10Tbl lst_1430 (A0.setS 0 6) d418 = true := rfl
private def d417_l6 : List DesubTree := d418 :: d417_tl
private theorem d417_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1430 A0 0 T 6 d417_l6 = true := checkDesubChildren_cons_of d418_ok d417_tl_ok
private def d419 : DesubTree := (DL 0)
private theorem d419_ok : checkDesubTree certSigmaS10Tbl lst_1430 (A0.setS 0 5) d419 = true := rfl
private def d417_l5 : List DesubTree := d419 :: d417_l6
private theorem d417_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1430 A0 0 T 5 d417_l5 = true := checkDesubChildren_cons_of d419_ok d417_l6_ok
private def d420 : DesubTree := (DL 0)
private theorem d420_ok : checkDesubTree certSigmaS10Tbl lst_1430 (A0.setS 0 4) d420 = true := rfl
private def d417_l4 : List DesubTree := d420 :: d417_l5
private theorem d417_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1430 A0 0 T 4 d417_l4 = true := checkDesubChildren_cons_of d420_ok d417_l5_ok
private def d421 : DesubTree := (DL 0)
private theorem d421_ok : checkDesubTree certSigmaS10Tbl lst_1430 (A0.setS 0 3) d421 = true := rfl
private def d417_l3 : List DesubTree := d421 :: d417_l4
private theorem d417_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1430 A0 0 T 3 d417_l3 = true := checkDesubChildren_cons_of d421_ok d417_l4_ok
private def d422 : DesubTree := (DL 0)
private theorem d422_ok : checkDesubTree certSigmaS10Tbl lst_1430 (A0.setS 0 2) d422 = true := rfl
private def d417_l2 : List DesubTree := d422 :: d417_l3
private theorem d417_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1430 A0 0 T 2 d417_l2 = true := checkDesubChildren_cons_of d422_ok d417_l3_ok
private def d423 : DesubTree := (DL 0)
private theorem d423_ok : checkDesubTree certSigmaS10Tbl lst_1430 (A0.setS 0 1) d423 = true := rfl
private def d417_l1 : List DesubTree := d423 :: d417_l2
private theorem d417_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1430 A0 0 T 1 d417_l1 = true := checkDesubChildren_cons_of d423_ok d417_l2_ok
private def d424 : DesubTree := (DL 0)
private theorem d424_ok : checkDesubTree certSigmaS10Tbl lst_1430 (A0.setS 0 0) d424 = true := rfl
private def d417_l0 : List DesubTree := d424 :: d417_l1
private theorem d417_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1430 A0 0 T 0 d417_l0 = true := checkDesubChildren_cons_of d424_ok d417_l1_ok
private def d417 : DesubTree := BS 0 d417_l0
private theorem d417_ok : checkDesubTree certSigmaS10Tbl lst_1430 A0 d417 = true := checkDesubTree_branchS_of rfl d417_l0_ok
private def t426 : ShortTree := (SN (some (HS (SW 3696 0 1 0 0 [0,6,1,2,3,7,4,5]))) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (HD (BP 0 [(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6),(DR 6),(DR 0)]))) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 6)) (PR 5 2) (PR 6 0)) PF))) PF) (PR 5 2)))
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [F] t426 = true := rfl
private def h428 : HereWit := (DF 5)
private theorem h428_ok : checkHereWit certSigmaS10Tbl st_1430 2 [T] h428 = true := rfl
private def h430 : HereWit := (DF 6)
private theorem h430_ok : checkHereWit certSigmaS10Tbl st_1430 2 [F,T] h430 = true := rfl
private def h432 : HereWit := (DF 9)
private theorem h432_ok : checkHereWit certSigmaS10Tbl st_1430 2 [F,F,T] h432 = true := rfl
private def t433 : ShortTree := PF
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [F,F,F,T] t433 = true := rfl
private def h435 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 0),(DL 6)]))
private theorem h435_ok : checkHereWit certSigmaS10Tbl st_1430 2 [T,F,F,T] h435 = true := rfl
private def t436 : ShortTree := (SN (some (DF 5)) (SN (some (DF 6)) PF (SN (some (DF 9)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 9)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 0),(DL 6)]))) (PR 5 2) (SL (DF 5)))) PF) PF))) PF)
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [F,T,F,F,T] t436 = true := rfl
private def t437 : ShortTree := (SN (some (DF 5)) (SN (some (DF 9)) (PR 5 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 9)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SL (DF 6)) PF) (PR 6 0))) PF) PF)) PF)
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [T,T,F,F,T] t437 = true := rfl
private def t434 : ShortTree := SN (some h435) t436 t437
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [T,F,F,T] t434 = true := checkShortTree_node_of h435_ok t436_ok t437_ok
private def t431 : ShortTree := SN (some h432) t433 t434
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [F,F,T] t431 = true := checkShortTree_node_of h432_ok t433_ok t434_ok
private def t438 : ShortTree := (PR 6 0)
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [T,F,T] t438 = true := rfl
private def t429 : ShortTree := SN (some h430) t431 t438
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [F,T] t429 = true := checkShortTree_node_of h430_ok t431_ok t438_ok
private def t439 : ShortTree := (PR 5 2)
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [T,T] t439 = true := rfl
private def t427 : ShortTree := SN (some h428) t429 t439
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [T] t427 = true := checkShortTree_node_of h428_ok t429_ok t439_ok
private def t425 : ShortTree := SN none t426 t427
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_1430 2 F [] t425 = true := checkShortTree_node_of rfl t426_ok t427_ok
private theorem st_1430_ok : ∃ st mv, certSigmaS10Tbl.get 1430 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1430) (mv := MF 2 F (LD d417) t425) rfl (checkSigmaMove_freeze_of rfl d417_ok t425_ok)

private def st_1431 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[F,T,T]] [T] [])] 0)
private def lst_1431 : SState := ⟨st_1431.frags, setBit4 st_1431.lmask 1⟩
private def d440_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(BP 1 [(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(BP 1 [(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4)]
private theorem d440_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1431 A0 1 T 1 d440_tl = true := rfl
private def d441 : DesubTree := (BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 7 0),(DR 4)])
private theorem d441_ok : checkDesubTree certSigmaS10Tbl lst_1431 (A0.setS 1 0) d441 = true := rfl
private def d440_l0 : List DesubTree := d441 :: d440_tl
private theorem d440_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1431 A0 1 T 0 d440_l0 = true := checkDesubChildren_cons_of d441_ok d440_tl_ok
private def d440 : DesubTree := BS 1 d440_l0
private theorem d440_ok : checkDesubTree certSigmaS10Tbl lst_1431 A0 d440 = true := checkDesubTree_branchS_of rfl d440_l0_ok
private def h444 : HereWit := (HS (SW 2347 0 0 0 0 [0,1,4,2,3]))
private theorem h444_ok : checkHereWit certSigmaS10Tbl st_1431 1 [F] h444 = true := rfl
private def h446 : HereWit := (DF 4)
private theorem h446_ok : checkHereWit certSigmaS10Tbl st_1431 1 [F,F] h446 = true := rfl
private def t447 : ShortTree := PF
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_1431 1 T [F,F,F] t447 = true := rfl
private def h449 : HereWit := (DF 6)
private theorem h449_ok : checkHereWit certSigmaS10Tbl st_1431 1 [F,F,T] h449 = true := rfl
private def t450 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 6)) (PL 7 1) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_1431 1 T [F,F,T,F] t450 = true := rfl
private def t451 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_1431 1 T [F,F,T,T] t451 = true := rfl
private def t448 : ShortTree := SN (some h449) t450 t451
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_1431 1 T [F,F,T] t448 = true := checkShortTree_node_of h449_ok t450_ok t451_ok
private def t445 : ShortTree := SN (some h446) t447 t448
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_1431 1 T [F,F] t445 = true := checkShortTree_node_of h446_ok t447_ok t448_ok
private def t452 : ShortTree := (PL 7 1)
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_1431 1 T [F,T] t452 = true := rfl
private def t443 : ShortTree := SN (some h444) t445 t452
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_1431 1 T [F] t443 = true := checkShortTree_node_of h444_ok t445_ok t452_ok
private def t453 : ShortTree := (PL 7 1)
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_1431 1 T [T] t453 = true := rfl
private def t442 : ShortTree := SN none t443 t453
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_1431 1 T [] t442 = true := checkShortTree_node_of rfl t443_ok t453_ok
private theorem st_1431_ok : ∃ st mv, certSigmaS10Tbl.get 1431 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1431) (mv := MF 1 T (LD d440) t442) rfl (checkSigmaMove_freeze_of rfl d440_ok t442_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 1432 sl12 = true := rfl

private def st_1433 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T] [F]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1433 : SState := ⟨st_1433.frags, setBit4 st_1433.lmask 2⟩
private def d454_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d454_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1433 A0 0 T 6 d454_tl = true := rfl
private def d455 : DesubTree := (DL 0)
private theorem d455_ok : checkDesubTree certSigmaS10Tbl lst_1433 (A0.setS 0 5) d455 = true := rfl
private def d454_l5 : List DesubTree := d455 :: d454_tl
private theorem d454_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1433 A0 0 T 5 d454_l5 = true := checkDesubChildren_cons_of d455_ok d454_tl_ok
private def d456 : DesubTree := (BP 0 [(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])
private theorem d456_ok : checkDesubTree certSigmaS10Tbl lst_1433 (A0.setS 0 4) d456 = true := rfl
private def d454_l4 : List DesubTree := d456 :: d454_l5
private theorem d454_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1433 A0 0 T 4 d454_l4 = true := checkDesubChildren_cons_of d456_ok d454_l5_ok
private def d457 : DesubTree := (DL 0)
private theorem d457_ok : checkDesubTree certSigmaS10Tbl lst_1433 (A0.setS 0 3) d457 = true := rfl
private def d454_l3 : List DesubTree := d457 :: d454_l4
private theorem d454_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1433 A0 0 T 3 d454_l3 = true := checkDesubChildren_cons_of d457_ok d454_l4_ok
private def d458 : DesubTree := (DL 0)
private theorem d458_ok : checkDesubTree certSigmaS10Tbl lst_1433 (A0.setS 0 2) d458 = true := rfl
private def d454_l2 : List DesubTree := d458 :: d454_l3
private theorem d454_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1433 A0 0 T 2 d454_l2 = true := checkDesubChildren_cons_of d458_ok d454_l3_ok
private def d459 : DesubTree := (DL 0)
private theorem d459_ok : checkDesubTree certSigmaS10Tbl lst_1433 (A0.setS 0 1) d459 = true := rfl
private def d454_l1 : List DesubTree := d459 :: d454_l2
private theorem d454_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1433 A0 0 T 1 d454_l1 = true := checkDesubChildren_cons_of d459_ok d454_l2_ok
private def d460 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)])
private theorem d460_ok : checkDesubTree certSigmaS10Tbl lst_1433 (A0.setS 0 0) d460 = true := rfl
private def d454_l0 : List DesubTree := d460 :: d454_l1
private theorem d454_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1433 A0 0 T 0 d454_l0 = true := checkDesubChildren_cons_of d460_ok d454_l1_ok
private def d454 : DesubTree := BS 0 d454_l0
private theorem d454_ok : checkDesubTree certSigmaS10Tbl lst_1433 A0 d454 = true := checkDesubTree_branchS_of rfl d454_l0_ok
private def h463 : HereWit := (HS (SW 3686 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h463_ok : checkHereWit certSigmaS10Tbl st_1433 2 [F] h463 = true := rfl
private def t464 : ShortTree := (PR 6 2)
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,F] t464 = true := rfl
private def h466 : HereWit := (DF 3)
private theorem h466_ok : checkHereWit certSigmaS10Tbl st_1433 2 [T,F] h466 = true := rfl
private def h468 : HereWit := (DF 3)
private theorem h468_ok : checkHereWit certSigmaS10Tbl st_1433 2 [F,T,F] h468 = true := rfl
private def h470 : HereWit := (DF 7)
private theorem h470_ok : checkHereWit certSigmaS10Tbl st_1433 2 [F,F,T,F] h470 = true := rfl
private def t471 : ShortTree := PF
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,F,F,T,F] t471 = true := rfl
private def h473_st : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F]] [F] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F])] 1)
private def d474_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d474_tl_ok : checkDesubChildren certSigmaS10Tbl h473_st A0 0 T 1 d474_tl = true := rfl
private def d475 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0)])
private theorem d475_ok : checkDesubTree certSigmaS10Tbl h473_st (A0.setS 0 0) d475 = true := rfl
private def d474_l0 : List DesubTree := d475 :: d474_tl
private theorem d474_l0_ok : checkDesubChildren certSigmaS10Tbl h473_st A0 0 T 0 d474_l0 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d474 : DesubTree := BS 0 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS10Tbl h473_st A0 d474 = true := checkDesubTree_branchS_of rfl d474_l0_ok
private def h473 : HereWit := HD d474
private theorem h473_ok : checkHereWit certSigmaS10Tbl st_1433 2 [T,F,F,T,F] h473 = true := checkHereWit_deadDesub_of (st' := h473_st) rfl d474_ok
private def t476 : ShortTree := (PR 6 2)
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,T,F,F,T,F] t476 = true := rfl
private def t477 : ShortTree := (SN (some (DF 3)) (SN (some (DF 6)) (PR 3 2) (PR 6 2)) PF)
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,T,F,F,T,F] t477 = true := rfl
private def t472 : ShortTree := SN (some h473) t476 t477
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,F,F,T,F] t472 = true := checkShortTree_node_of h473_ok t476_ok t477_ok
private def t469 : ShortTree := SN (some h470) t471 t472
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,F,T,F] t469 = true := checkShortTree_node_of h470_ok t471_ok t472_ok
private def t478 : ShortTree := PF
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,F,T,F] t478 = true := rfl
private def t467 : ShortTree := SN (some h468) t469 t478
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,T,F] t467 = true := checkShortTree_node_of h468_ok t469_ok t478_ok
private def t479 : ShortTree := (PR 3 2)
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,T,F] t479 = true := rfl
private def t465 : ShortTree := SN (some h466) t467 t479
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,F] t465 = true := checkShortTree_node_of h466_ok t467_ok t479_ok
private def t462 : ShortTree := SN (some h463) t464 t465
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F] t462 = true := checkShortTree_node_of h463_ok t464_ok t465_ok
private def h481 : HereWit := (DF 3)
private theorem h481_ok : checkHereWit certSigmaS10Tbl st_1433 2 [T] h481 = true := rfl
private def h483 : HereWit := (DF 6)
private theorem h483_ok : checkHereWit certSigmaS10Tbl st_1433 2 [F,T] h483 = true := rfl
private def h485 : HereWit := (DF 9)
private theorem h485_ok : checkHereWit certSigmaS10Tbl st_1433 2 [F,F,T] h485 = true := rfl
private def t486 : ShortTree := PF
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,F,F,T] t486 = true := rfl
private def h488_st : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F]] [F] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T])] 1)
private def d489_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d489_tl_ok : checkDesubChildren certSigmaS10Tbl h488_st A0 0 T 1 d489_tl = true := rfl
private def d490 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0)])
private theorem d490_ok : checkDesubTree certSigmaS10Tbl h488_st (A0.setS 0 0) d490 = true := rfl
private def d489_l0 : List DesubTree := d490 :: d489_tl
private theorem d489_l0_ok : checkDesubChildren certSigmaS10Tbl h488_st A0 0 T 0 d489_l0 = true := checkDesubChildren_cons_of d490_ok d489_tl_ok
private def d489 : DesubTree := BS 0 d489_l0
private theorem d489_ok : checkDesubTree certSigmaS10Tbl h488_st A0 d489 = true := checkDesubTree_branchS_of rfl d489_l0_ok
private def h488 : HereWit := HD d489
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_1433 2 [T,F,F,T] h488 = true := checkHereWit_deadDesub_of (st' := h488_st) rfl d489_ok
private def h492 : HereWit := (DF 3)
private theorem h492_ok : checkHereWit certSigmaS10Tbl st_1433 2 [F,T,F,F,T] h492 = true := rfl
private def h494 : HereWit := (DF 7)
private theorem h494_ok : checkHereWit certSigmaS10Tbl st_1433 2 [F,F,T,F,F,T] h494 = true := rfl
private def t495 : ShortTree := PF
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,F,F,T,F,F,T] t495 = true := rfl
private def h497 : HereWit := (DF 9)
private theorem h497_ok : checkHereWit certSigmaS10Tbl st_1433 2 [T,F,F,T,F,F,T] h497 = true := rfl
private def t498 : ShortTree := PF
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,T,F,F,T,F,F,T] t498 = true := rfl
private def h500 : HereWit := (DF 3)
private theorem h500_ok : checkHereWit certSigmaS10Tbl st_1433 2 [T,T,F,F,T,F,F,T] h500 = true := rfl
private def h502 : HereWit := (DF 3)
private theorem h502_ok : checkHereWit certSigmaS10Tbl st_1433 2 [F,T,T,F,F,T,F,F,T] h502 = true := rfl
private def h504 : HereWit := (DF 9)
private theorem h504_ok : checkHereWit certSigmaS10Tbl st_1433 2 [F,F,T,T,F,F,T,F,F,T] h504 = true := rfl
private def t505 : ShortTree := PF
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,F,F,T,T,F,F,T,F,F,T] t505 = true := rfl
private def h507_st : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def d508_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d508_tl_ok : checkDesubChildren certSigmaS10Tbl h507_st A0 0 T 1 d508_tl = true := rfl
private def d509 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0)])
private theorem d509_ok : checkDesubTree certSigmaS10Tbl h507_st (A0.setS 0 0) d509 = true := rfl
private def d508_l0 : List DesubTree := d509 :: d508_tl
private theorem d508_l0_ok : checkDesubChildren certSigmaS10Tbl h507_st A0 0 T 0 d508_l0 = true := checkDesubChildren_cons_of d509_ok d508_tl_ok
private def d508 : DesubTree := BS 0 d508_l0
private theorem d508_ok : checkDesubTree certSigmaS10Tbl h507_st A0 d508 = true := checkDesubTree_branchS_of rfl d508_l0_ok
private def h507 : HereWit := HD d508
private theorem h507_ok : checkHereWit certSigmaS10Tbl st_1433 2 [T,F,F,T,T,F,F,T,F,F,T] h507 = true := checkHereWit_deadDesub_of (st' := h507_st) rfl d508_ok
private def t510 : ShortTree := (PR 3 2)
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,T,F,F,T,T,F,F,T,F,F,T] t510 = true := rfl
private def t511 : ShortTree := (SL (DF 3))
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,T,F,F,T,T,F,F,T,F,F,T] t511 = true := rfl
private def t506 : ShortTree := SN (some h507) t510 t511
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,F,F,T,T,F,F,T,F,F,T] t506 = true := checkShortTree_node_of h507_ok t510_ok t511_ok
private def t503 : ShortTree := SN (some h504) t505 t506
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,F,T,T,F,F,T,F,F,T] t503 = true := checkShortTree_node_of h504_ok t505_ok t506_ok
private def t512 : ShortTree := PF
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,F,T,T,F,F,T,F,F,T] t512 = true := rfl
private def t501 : ShortTree := SN (some h502) t503 t512
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,T,T,F,F,T,F,F,T] t501 = true := checkShortTree_node_of h502_ok t503_ok t512_ok
private def t513 : ShortTree := PF
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,T,T,F,F,T,F,F,T] t513 = true := rfl
private def t499 : ShortTree := SN (some h500) t501 t513
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,T,F,F,T,F,F,T] t499 = true := checkShortTree_node_of h500_ok t501_ok t513_ok
private def t496 : ShortTree := SN (some h497) t498 t499
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,F,F,T,F,F,T] t496 = true := checkShortTree_node_of h497_ok t498_ok t499_ok
private def t493 : ShortTree := SN (some h494) t495 t496
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,F,T,F,F,T] t493 = true := checkShortTree_node_of h494_ok t495_ok t496_ok
private def t514 : ShortTree := PF
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,F,T,F,F,T] t514 = true := rfl
private def t491 : ShortTree := SN (some h492) t493 t514
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,T,F,F,T] t491 = true := checkShortTree_node_of h492_ok t493_ok t514_ok
private def t515 : ShortTree := (SN (some (DF 3)) (SN (some (DF 9)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 6)) (SN (some (DF 3)) (SL (DF 7)) PF) (PR 6 2))) PF) PF)) PF)
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,T,F,F,T] t515 = true := rfl
private def t487 : ShortTree := SN (some h488) t491 t515
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,F,F,T] t487 = true := checkShortTree_node_of h488_ok t491_ok t515_ok
private def t484 : ShortTree := SN (some h485) t486 t487
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,F,T] t484 = true := checkShortTree_node_of h485_ok t486_ok t487_ok
private def t516 : ShortTree := (PR 6 2)
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,F,T] t516 = true := rfl
private def t482 : ShortTree := SN (some h483) t484 t516
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [F,T] t482 = true := checkShortTree_node_of h483_ok t484_ok t516_ok
private def t517 : ShortTree := (PR 3 2)
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T,T] t517 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t517
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [T] t480 = true := checkShortTree_node_of h481_ok t482_ok t517_ok
private def t461 : ShortTree := SN none t462 t480
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_1433 2 F [] t461 = true := checkShortTree_node_of rfl t462_ok t480_ok
private theorem st_1433_ok : ∃ st mv, certSigmaS10Tbl.get 1433 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1433) (mv := MF 2 F (LD d454) t461) rfl (checkSigmaMove_freeze_of rfl d454_ok t461_ok)

private def st_1434 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1] [] [T,F,T] [T,F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] [])] 0)
private def t519 : ShortTree := (PL 5 0)
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [F] t519 = true := rfl
private def h521 : HereWit := (DF 5)
private theorem h521_ok : checkHereWit certSigmaS10Tbl st_1434 1 [T] h521 = true := rfl
private def h523 : HereWit := (DF 5)
private theorem h523_ok : checkHereWit certSigmaS10Tbl st_1434 1 [T,F] h523 = true := rfl
private def h525 : HereWit := (DF 3)
private theorem h525_ok : checkHereWit certSigmaS10Tbl st_1434 1 [T,F,F] h525 = true := rfl
private def t526 : ShortTree := PF
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [T,F,F,F] t526 = true := rfl
private def h528 : HereWit := (HS (SW 2349 0 0 0 0 [0,1,4,2,3]))
private theorem h528_ok : checkHereWit certSigmaS10Tbl st_1434 1 [T,F,F,T] h528 = true := rfl
private def t529 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (DF 5)) (SL (DF 5)) PF))) PF) PF)))
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [T,F,F,T,F] t529 = true := rfl
private def t530 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (HS (SW 2350 0 0 0 0 [0,1,4,2,3]))) (SL (DF 3)) (SL (DF 5)))) PF) PF)) PF) PF)
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [T,F,F,T,T] t530 = true := rfl
private def t527 : ShortTree := SN (some h528) t529 t530
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [T,F,F,T] t527 = true := checkShortTree_node_of h528_ok t529_ok t530_ok
private def t524 : ShortTree := SN (some h525) t526 t527
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [T,F,F] t524 = true := checkShortTree_node_of h525_ok t526_ok t527_ok
private def t531 : ShortTree := (PL 3 1)
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [T,F,T] t531 = true := rfl
private def t522 : ShortTree := SN (some h523) t524 t531
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [T,F] t522 = true := checkShortTree_node_of h523_ok t524_ok t531_ok
private def t532 : ShortTree := (PL 3 1)
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [T,T] t532 = true := rfl
private def t520 : ShortTree := SN (some h521) t522 t532
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [T] t520 = true := checkShortTree_node_of h521_ok t522_ok t532_ok
private def t518 : ShortTree := SN none t519 t520
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_1434 1 T [] t518 = true := checkShortTree_node_of rfl t519_ok t520_ok
private theorem st_1434_ok : ∃ st mv, certSigmaS10Tbl.get 1434 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1434) (mv := MF 1 T (LS (SW 2348 1 0 0 0 [4,5,7,6,0,1,3,2])) t518) rfl (checkSigmaMove_freeze_of rfl rfl t518_ok)

private def sl13 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 2 1)) (PR 1 0))),
  (MF 1 T (LD (BS 1 [(DL 5),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (PL 4 0) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 1435 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 5),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (PL 4 0) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 1437 sl14 = true := rfl

private def st_1438 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 1)
private def lst_1438 : SState := ⟨st_1438.frags, setBit4 st_1438.lmask 2⟩
private def d533_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d533_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1438 A0 0 T 6 d533_tl = true := rfl
private def d534 : DesubTree := (DL 0)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl lst_1438 (A0.setS 0 5) d534 = true := rfl
private def d533_l5 : List DesubTree := d534 :: d533_tl
private theorem d533_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1438 A0 0 T 5 d533_l5 = true := checkDesubChildren_cons_of d534_ok d533_tl_ok
private def d535 : DesubTree := (BP 0 [(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])
private theorem d535_ok : checkDesubTree certSigmaS10Tbl lst_1438 (A0.setS 0 4) d535 = true := rfl
private def d533_l4 : List DesubTree := d535 :: d533_l5
private theorem d533_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1438 A0 0 T 4 d533_l4 = true := checkDesubChildren_cons_of d535_ok d533_l5_ok
private def d536 : DesubTree := (DL 0)
private theorem d536_ok : checkDesubTree certSigmaS10Tbl lst_1438 (A0.setS 0 3) d536 = true := rfl
private def d533_l3 : List DesubTree := d536 :: d533_l4
private theorem d533_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1438 A0 0 T 3 d533_l3 = true := checkDesubChildren_cons_of d536_ok d533_l4_ok
private def d537 : DesubTree := (DL 0)
private theorem d537_ok : checkDesubTree certSigmaS10Tbl lst_1438 (A0.setS 0 2) d537 = true := rfl
private def d533_l2 : List DesubTree := d537 :: d533_l3
private theorem d533_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1438 A0 0 T 2 d533_l2 = true := checkDesubChildren_cons_of d537_ok d533_l3_ok
private def d538 : DesubTree := (DL 0)
private theorem d538_ok : checkDesubTree certSigmaS10Tbl lst_1438 (A0.setS 0 1) d538 = true := rfl
private def d533_l1 : List DesubTree := d538 :: d533_l2
private theorem d533_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1438 A0 0 T 1 d533_l1 = true := checkDesubChildren_cons_of d538_ok d533_l2_ok
private def d539 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)])
private theorem d539_ok : checkDesubTree certSigmaS10Tbl lst_1438 (A0.setS 0 0) d539 = true := rfl
private def d533_l0 : List DesubTree := d539 :: d533_l1
private theorem d533_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1438 A0 0 T 0 d533_l0 = true := checkDesubChildren_cons_of d539_ok d533_l1_ok
private def d533 : DesubTree := BS 0 d533_l0
private theorem d533_ok : checkDesubTree certSigmaS10Tbl lst_1438 A0 d533 = true := checkDesubTree_branchS_of rfl d533_l0_ok
private def h542 : HereWit := (HS (SW 3688 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h542_ok : checkHereWit certSigmaS10Tbl st_1438 2 [F] h542 = true := rfl
private def t543 : ShortTree := (PR 7 0)
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,F] t543 = true := rfl
private def h545 : HereWit := (DF 3)
private theorem h545_ok : checkHereWit certSigmaS10Tbl st_1438 2 [T,F] h545 = true := rfl
private def h547 : HereWit := (DF 3)
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_1438 2 [F,T,F] h547 = true := rfl
private def h549 : HereWit := (DF 7)
private theorem h549_ok : checkHereWit certSigmaS10Tbl st_1438 2 [F,F,T,F] h549 = true := rfl
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,F,F,T,F] t550 = true := rfl
private def h552_st : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F])] 1)
private def d553_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d553_tl_ok : checkDesubChildren certSigmaS10Tbl h552_st A0 0 T 1 d553_tl = true := rfl
private def d554 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0)])
private theorem d554_ok : checkDesubTree certSigmaS10Tbl h552_st (A0.setS 0 0) d554 = true := rfl
private def d553_l0 : List DesubTree := d554 :: d553_tl
private theorem d553_l0_ok : checkDesubChildren certSigmaS10Tbl h552_st A0 0 T 0 d553_l0 = true := checkDesubChildren_cons_of d554_ok d553_tl_ok
private def d553 : DesubTree := BS 0 d553_l0
private theorem d553_ok : checkDesubTree certSigmaS10Tbl h552_st A0 d553 = true := checkDesubTree_branchS_of rfl d553_l0_ok
private def h552 : HereWit := HD d553
private theorem h552_ok : checkHereWit certSigmaS10Tbl st_1438 2 [T,F,F,T,F] h552 = true := checkHereWit_deadDesub_of (st' := h552_st) rfl d553_ok
private def t555 : ShortTree := (PR 7 0)
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,T,F,F,T,F] t555 = true := rfl
private def t556 : ShortTree := (SN (some (DF 3)) (SN (some (DF 7)) (PR 3 2) (PR 7 0)) PF)
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,T,F,F,T,F] t556 = true := rfl
private def t551 : ShortTree := SN (some h552) t555 t556
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,F,F,T,F] t551 = true := checkShortTree_node_of h552_ok t555_ok t556_ok
private def t548 : ShortTree := SN (some h549) t550 t551
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,F,T,F] t548 = true := checkShortTree_node_of h549_ok t550_ok t551_ok
private def t557 : ShortTree := PF
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,F,T,F] t557 = true := rfl
private def t546 : ShortTree := SN (some h547) t548 t557
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,T,F] t546 = true := checkShortTree_node_of h547_ok t548_ok t557_ok
private def t558 : ShortTree := (PR 3 2)
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,T,F] t558 = true := rfl
private def t544 : ShortTree := SN (some h545) t546 t558
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,F] t544 = true := checkShortTree_node_of h545_ok t546_ok t558_ok
private def t541 : ShortTree := SN (some h542) t543 t544
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F] t541 = true := checkShortTree_node_of h542_ok t543_ok t544_ok
private def h560 : HereWit := (DF 3)
private theorem h560_ok : checkHereWit certSigmaS10Tbl st_1438 2 [T] h560 = true := rfl
private def h562 : HereWit := (DF 7)
private theorem h562_ok : checkHereWit certSigmaS10Tbl st_1438 2 [F,T] h562 = true := rfl
private def h564 : HereWit := (DF 9)
private theorem h564_ok : checkHereWit certSigmaS10Tbl st_1438 2 [F,F,T] h564 = true := rfl
private def t565 : ShortTree := PF
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,F,F,T] t565 = true := rfl
private def h567_st : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T]] [T] []),(SF [1] [] [T,T,F,F,T,T] [T,T,F,F,T])] 1)
private def d568_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d568_tl_ok : checkDesubChildren certSigmaS10Tbl h567_st A0 0 T 1 d568_tl = true := rfl
private def d569 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0)])
private theorem d569_ok : checkDesubTree certSigmaS10Tbl h567_st (A0.setS 0 0) d569 = true := rfl
private def d568_l0 : List DesubTree := d569 :: d568_tl
private theorem d568_l0_ok : checkDesubChildren certSigmaS10Tbl h567_st A0 0 T 0 d568_l0 = true := checkDesubChildren_cons_of d569_ok d568_tl_ok
private def d568 : DesubTree := BS 0 d568_l0
private theorem d568_ok : checkDesubTree certSigmaS10Tbl h567_st A0 d568 = true := checkDesubTree_branchS_of rfl d568_l0_ok
private def h567 : HereWit := HD d568
private theorem h567_ok : checkHereWit certSigmaS10Tbl st_1438 2 [T,F,F,T] h567 = true := checkHereWit_deadDesub_of (st' := h567_st) rfl d568_ok
private def h571 : HereWit := (DF 3)
private theorem h571_ok : checkHereWit certSigmaS10Tbl st_1438 2 [F,T,F,F,T] h571 = true := rfl
private def h573 : HereWit := (DF 7)
private theorem h573_ok : checkHereWit certSigmaS10Tbl st_1438 2 [F,F,T,F,F,T] h573 = true := rfl
private def t574 : ShortTree := PF
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,F,F,T,F,F,T] t574 = true := rfl
private def h576 : HereWit := (DF 9)
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_1438 2 [T,F,F,T,F,F,T] h576 = true := rfl
private def t577 : ShortTree := PF
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,T,F,F,T,F,F,T] t577 = true := rfl
private def h579 : HereWit := (DF 3)
private theorem h579_ok : checkHereWit certSigmaS10Tbl st_1438 2 [T,T,F,F,T,F,F,T] h579 = true := rfl
private def h581 : HereWit := (DF 3)
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_1438 2 [F,T,T,F,F,T,F,F,T] h581 = true := rfl
private def h583 : HereWit := (DF 9)
private theorem h583_ok : checkHereWit certSigmaS10Tbl st_1438 2 [F,F,T,T,F,F,T,F,F,T] h583 = true := rfl
private def t584 : ShortTree := PF
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,F,F,T,T,F,F,T,F,F,T] t584 = true := rfl
private def h586_st : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def d587_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d587_tl_ok : checkDesubChildren certSigmaS10Tbl h586_st A0 0 T 1 d587_tl = true := rfl
private def d588 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DR 0)])
private theorem d588_ok : checkDesubTree certSigmaS10Tbl h586_st (A0.setS 0 0) d588 = true := rfl
private def d587_l0 : List DesubTree := d588 :: d587_tl
private theorem d587_l0_ok : checkDesubChildren certSigmaS10Tbl h586_st A0 0 T 0 d587_l0 = true := checkDesubChildren_cons_of d588_ok d587_tl_ok
private def d587 : DesubTree := BS 0 d587_l0
private theorem d587_ok : checkDesubTree certSigmaS10Tbl h586_st A0 d587 = true := checkDesubTree_branchS_of rfl d587_l0_ok
private def h586 : HereWit := HD d587
private theorem h586_ok : checkHereWit certSigmaS10Tbl st_1438 2 [T,F,F,T,T,F,F,T,F,F,T] h586 = true := checkHereWit_deadDesub_of (st' := h586_st) rfl d587_ok
private def t589 : ShortTree := (PR 3 2)
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,T,F,F,T,T,F,F,T,F,F,T] t589 = true := rfl
private def t590 : ShortTree := (SL (DF 3))
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,T,F,F,T,T,F,F,T,F,F,T] t590 = true := rfl
private def t585 : ShortTree := SN (some h586) t589 t590
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,F,F,T,T,F,F,T,F,F,T] t585 = true := checkShortTree_node_of h586_ok t589_ok t590_ok
private def t582 : ShortTree := SN (some h583) t584 t585
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,F,T,T,F,F,T,F,F,T] t582 = true := checkShortTree_node_of h583_ok t584_ok t585_ok
private def t591 : ShortTree := PF
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,F,T,T,F,F,T,F,F,T] t591 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t591
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,T,T,F,F,T,F,F,T] t580 = true := checkShortTree_node_of h581_ok t582_ok t591_ok
private def t592 : ShortTree := PF
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,T,T,F,F,T,F,F,T] t592 = true := rfl
private def t578 : ShortTree := SN (some h579) t580 t592
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,T,F,F,T,F,F,T] t578 = true := checkShortTree_node_of h579_ok t580_ok t592_ok
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,F,F,T,F,F,T] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def t572 : ShortTree := SN (some h573) t574 t575
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,F,T,F,F,T] t572 = true := checkShortTree_node_of h573_ok t574_ok t575_ok
private def t593 : ShortTree := PF
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,F,T,F,F,T] t593 = true := rfl
private def t570 : ShortTree := SN (some h571) t572 t593
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,T,F,F,T] t570 = true := checkShortTree_node_of h571_ok t572_ok t593_ok
private def t594 : ShortTree := (SN (some (DF 3)) (SN (some (DF 9)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 3)) (SL (DF 7)) PF) (PR 7 0))) PF) PF)) PF)
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,T,F,F,T] t594 = true := rfl
private def t566 : ShortTree := SN (some h567) t570 t594
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,F,F,T] t566 = true := checkShortTree_node_of h567_ok t570_ok t594_ok
private def t563 : ShortTree := SN (some h564) t565 t566
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,F,T] t563 = true := checkShortTree_node_of h564_ok t565_ok t566_ok
private def t595 : ShortTree := (PR 7 0)
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,F,T] t595 = true := rfl
private def t561 : ShortTree := SN (some h562) t563 t595
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [F,T] t561 = true := checkShortTree_node_of h562_ok t563_ok t595_ok
private def t596 : ShortTree := (PR 3 2)
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T,T] t596 = true := rfl
private def t559 : ShortTree := SN (some h560) t561 t596
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [T] t559 = true := checkShortTree_node_of h560_ok t561_ok t596_ok
private def t540 : ShortTree := SN none t541 t559
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_1438 2 F [] t540 = true := checkShortTree_node_of rfl t541_ok t559_ok
private theorem st_1438_ok : ∃ st mv, certSigmaS10Tbl.get 1438 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1438) (mv := MF 2 F (LD d533) t540) rfl (checkSigmaMove_freeze_of rfl d533_ok t540_ok)

private def sl15 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 5),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(BP 1 [(DR 5),(DR 5),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 5),(DR 5),(DR 4)]),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 5)) (PR 4 0) (PR 5 0)) (PR 7 1))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (PR 1 0))) PF) (PR 1 0))) (PR 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 1439 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 1441 sl16 = true := rfl

private def st_1443 : SState := (SS [(SF [0] [] [F,F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,F,T] [F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,F,T] [F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,F,T]] [T] [])] 1)
private def t597 : ShortTree := (SN none (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (PR 4 0)) PF))) (PR 4 0)) (PR 2 2)))
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_1443 1 F [] t597 = true := rfl
private theorem st_1443_ok : ∃ st mv, certSigmaS10Tbl.get 1443 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1443) (mv := MF 1 F (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t597) rfl (checkSigmaMove_freeze_of rfl rfl t597_ok)

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 1444 sl17 = true := rfl

private def st_1445 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F] [T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1445 : SState := ⟨st_1445.frags, setBit4 st_1445.lmask 2⟩
private def d598_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d598_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1445 A0 0 T 6 d598_tl = true := rfl
private def d599 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d599_ok : checkDesubTree certSigmaS10Tbl lst_1445 (A0.setS 0 5) d599 = true := rfl
private def d598_l5 : List DesubTree := d599 :: d598_tl
private theorem d598_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1445 A0 0 T 5 d598_l5 = true := checkDesubChildren_cons_of d599_ok d598_tl_ok
private def d600 : DesubTree := (DL 0)
private theorem d600_ok : checkDesubTree certSigmaS10Tbl lst_1445 (A0.setS 0 4) d600 = true := rfl
private def d598_l4 : List DesubTree := d600 :: d598_l5
private theorem d598_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1445 A0 0 T 4 d598_l4 = true := checkDesubChildren_cons_of d600_ok d598_l5_ok
private def d601 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d601_ok : checkDesubTree certSigmaS10Tbl lst_1445 (A0.setS 0 3) d601 = true := rfl
private def d598_l3 : List DesubTree := d601 :: d598_l4
private theorem d598_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1445 A0 0 T 3 d598_l3 = true := checkDesubChildren_cons_of d601_ok d598_l4_ok
private def d602 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d602_ok : checkDesubTree certSigmaS10Tbl lst_1445 (A0.setS 0 2) d602 = true := rfl
private def d598_l2 : List DesubTree := d602 :: d598_l3
private theorem d598_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1445 A0 0 T 2 d598_l2 = true := checkDesubChildren_cons_of d602_ok d598_l3_ok
private def d603 : DesubTree := (DL 0)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl lst_1445 (A0.setS 0 1) d603 = true := rfl
private def d598_l1 : List DesubTree := d603 :: d598_l2
private theorem d598_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1445 A0 0 T 1 d598_l1 = true := checkDesubChildren_cons_of d603_ok d598_l2_ok
private def d604 : DesubTree := (DL 0)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl lst_1445 (A0.setS 0 0) d604 = true := rfl
private def d598_l0 : List DesubTree := d604 :: d598_l1
private theorem d598_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1445 A0 0 T 0 d598_l0 = true := checkDesubChildren_cons_of d604_ok d598_l1_ok
private def d598 : DesubTree := BS 0 d598_l0
private theorem d598_ok : checkDesubTree certSigmaS10Tbl lst_1445 A0 d598 = true := checkDesubTree_branchS_of rfl d598_l0_ok
private def t606 : ShortTree := (SN (some (DF 3)) (PR 3 2) (PR 9 1))
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [F] t606 = true := rfl
private def h608 : HereWit := (DF 9)
private theorem h608_ok : checkHereWit certSigmaS10Tbl st_1445 2 [T] h608 = true := rfl
private def h610_st : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T])] 1)
private def d611_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d611_tl_ok : checkDesubChildren certSigmaS10Tbl h610_st A0 0 T 2 d611_tl = true := rfl
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl h610_st (A0.setS 0 1) d612 = true := rfl
private def d611_l1 : List DesubTree := d612 :: d611_tl
private theorem d611_l1_ok : checkDesubChildren certSigmaS10Tbl h610_st A0 0 T 1 d611_l1 = true := checkDesubChildren_cons_of d612_ok d611_tl_ok
private def d613 : DesubTree := (DL 0)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl h610_st (A0.setS 0 0) d613 = true := rfl
private def d611_l0 : List DesubTree := d613 :: d611_l1
private theorem d611_l0_ok : checkDesubChildren certSigmaS10Tbl h610_st A0 0 T 0 d611_l0 = true := checkDesubChildren_cons_of d613_ok d611_l1_ok
private def d611 : DesubTree := BS 0 d611_l0
private theorem d611_ok : checkDesubTree certSigmaS10Tbl h610_st A0 d611 = true := checkDesubTree_branchS_of rfl d611_l0_ok
private def h610 : HereWit := HD d611
private theorem h610_ok : checkHereWit certSigmaS10Tbl st_1445 2 [F,T] h610 = true := checkHereWit_deadDesub_of (st' := h610_st) rfl d611_ok
private def h615 : HereWit := (DF 3)
private theorem h615_ok : checkHereWit certSigmaS10Tbl st_1445 2 [F,F,T] h615 = true := rfl
private def t616 : ShortTree := PF
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [F,F,F,T] t616 = true := rfl
private def h618 : HereWit := (DF 7)
private theorem h618_ok : checkHereWit certSigmaS10Tbl st_1445 2 [T,F,F,T] h618 = true := rfl
private def h620_st : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T])] 1)
private def d621_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 3 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d621_tl_ok : checkDesubChildren certSigmaS10Tbl h620_st A0 0 T 2 d621_tl = true := rfl
private def d622 : DesubTree := (DL 0)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl h620_st (A0.setS 0 1) d622 = true := rfl
private def d621_l1 : List DesubTree := d622 :: d621_tl
private theorem d621_l1_ok : checkDesubChildren certSigmaS10Tbl h620_st A0 0 T 1 d621_l1 = true := checkDesubChildren_cons_of d622_ok d621_tl_ok
private def d623 : DesubTree := (DL 0)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl h620_st (A0.setS 0 0) d623 = true := rfl
private def d621_l0 : List DesubTree := d623 :: d621_l1
private theorem d621_l0_ok : checkDesubChildren certSigmaS10Tbl h620_st A0 0 T 0 d621_l0 = true := checkDesubChildren_cons_of d623_ok d621_l1_ok
private def d621 : DesubTree := BS 0 d621_l0
private theorem d621_ok : checkDesubTree certSigmaS10Tbl h620_st A0 d621 = true := checkDesubTree_branchS_of rfl d621_l0_ok
private def h620 : HereWit := HD d621
private theorem h620_ok : checkHereWit certSigmaS10Tbl st_1445 2 [F,T,F,F,T] h620 = true := checkHereWit_deadDesub_of (st' := h620_st) rfl d621_ok
private def t624 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SL (DF 9)))) PF) PF)))
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [F,F,T,F,F,T] t624 = true := rfl
private def t625 : ShortTree := PF
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [T,F,T,F,F,T] t625 = true := rfl
private def t619 : ShortTree := SN (some h620) t624 t625
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [F,T,F,F,T] t619 = true := checkShortTree_node_of h620_ok t624_ok t625_ok
private def t626 : ShortTree := (SN (some (DF 9)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SL (DF 3)) PF) (PR 3 2))) PF) PF)) PF)
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [T,T,F,F,T] t626 = true := rfl
private def t617 : ShortTree := SN (some h618) t619 t626
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [T,F,F,T] t617 = true := checkShortTree_node_of h618_ok t619_ok t626_ok
private def t614 : ShortTree := SN (some h615) t616 t617
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [F,F,T] t614 = true := checkShortTree_node_of h615_ok t616_ok t617_ok
private def t627 : ShortTree := (PR 3 2)
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [T,F,T] t627 = true := rfl
private def t609 : ShortTree := SN (some h610) t614 t627
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [F,T] t609 = true := checkShortTree_node_of h610_ok t614_ok t627_ok
private def t628 : ShortTree := (PR 7 0)
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [T,T] t628 = true := rfl
private def t607 : ShortTree := SN (some h608) t609 t628
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [T] t607 = true := checkShortTree_node_of h608_ok t609_ok t628_ok
private def t605 : ShortTree := SN none t606 t607
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_1445 2 F [] t605 = true := checkShortTree_node_of rfl t606_ok t607_ok
private theorem st_1445_ok : ∃ st mv, certSigmaS10Tbl.get 1445 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1445) (mv := MF 2 F (LD d598) t605) rfl (checkSigmaMove_freeze_of rfl d598_ok t605_ok)

private def sl18 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 1 0))))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 1446 sl18 = true := rfl

private def st_1448 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T] [T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1448 : SState := ⟨st_1448.frags, setBit4 st_1448.lmask 1⟩
private def d629_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d629_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1448 A0 0 T 6 d629_tl = true := rfl
private def d630 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d630_ok : checkDesubTree certSigmaS10Tbl lst_1448 (A0.setS 0 5) d630 = true := rfl
private def d629_l5 : List DesubTree := d630 :: d629_tl
private theorem d629_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1448 A0 0 T 5 d629_l5 = true := checkDesubChildren_cons_of d630_ok d629_tl_ok
private def d631 : DesubTree := (DL 0)
private theorem d631_ok : checkDesubTree certSigmaS10Tbl lst_1448 (A0.setS 0 4) d631 = true := rfl
private def d629_l4 : List DesubTree := d631 :: d629_l5
private theorem d629_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1448 A0 0 T 4 d629_l4 = true := checkDesubChildren_cons_of d631_ok d629_l5_ok
private def d632 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d632_ok : checkDesubTree certSigmaS10Tbl lst_1448 (A0.setS 0 3) d632 = true := rfl
private def d629_l3 : List DesubTree := d632 :: d629_l4
private theorem d629_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1448 A0 0 T 3 d629_l3 = true := checkDesubChildren_cons_of d632_ok d629_l4_ok
private def d633 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DG 2 0)]),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d633_ok : checkDesubTree certSigmaS10Tbl lst_1448 (A0.setS 0 2) d633 = true := rfl
private def d629_l2 : List DesubTree := d633 :: d629_l3
private theorem d629_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1448 A0 0 T 2 d629_l2 = true := checkDesubChildren_cons_of d633_ok d629_l3_ok
private def d634 : DesubTree := (DL 0)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl lst_1448 (A0.setS 0 1) d634 = true := rfl
private def d629_l1 : List DesubTree := d634 :: d629_l2
private theorem d629_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1448 A0 0 T 1 d629_l1 = true := checkDesubChildren_cons_of d634_ok d629_l2_ok
private def d635 : DesubTree := (DL 0)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl lst_1448 (A0.setS 0 0) d635 = true := rfl
private def d629_l0 : List DesubTree := d635 :: d629_l1
private theorem d629_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1448 A0 0 T 0 d629_l0 = true := checkDesubChildren_cons_of d635_ok d629_l1_ok
private def d629 : DesubTree := BS 0 d629_l0
private theorem d629_ok : checkDesubTree certSigmaS10Tbl lst_1448 A0 d629 = true := checkDesubTree_branchS_of rfl d629_l0_ok
private def t637 : ShortTree := (SN (some (DF 2)) (PR 2 2) (PR 5 1))
private theorem t637_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [F] t637 = true := rfl
private def h639 : HereWit := (DF 5)
private theorem h639_ok : checkHereWit certSigmaS10Tbl st_1448 1 [T] h639 = true := rfl
private def h641_st : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [2] [] [F,F,T,T] [F,F,T]),(SF [2] [] [T,T] [T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,T]] [T] [])] 1)
private def d642_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d642_tl_ok : checkDesubChildren certSigmaS10Tbl h641_st A0 0 T 2 d642_tl = true := rfl
private def d643 : DesubTree := (DL 0)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl h641_st (A0.setS 0 1) d643 = true := rfl
private def d642_l1 : List DesubTree := d643 :: d642_tl
private theorem d642_l1_ok : checkDesubChildren certSigmaS10Tbl h641_st A0 0 T 1 d642_l1 = true := checkDesubChildren_cons_of d643_ok d642_tl_ok
private def d644 : DesubTree := (DL 0)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl h641_st (A0.setS 0 0) d644 = true := rfl
private def d642_l0 : List DesubTree := d644 :: d642_l1
private theorem d642_l0_ok : checkDesubChildren certSigmaS10Tbl h641_st A0 0 T 0 d642_l0 = true := checkDesubChildren_cons_of d644_ok d642_l1_ok
private def d642 : DesubTree := BS 0 d642_l0
private theorem d642_ok : checkDesubTree certSigmaS10Tbl h641_st A0 d642 = true := checkDesubTree_branchS_of rfl d642_l0_ok
private def h641 : HereWit := HD d642
private theorem h641_ok : checkHereWit certSigmaS10Tbl st_1448 1 [F,T] h641 = true := checkHereWit_deadDesub_of (st' := h641_st) rfl d642_ok
private def h646 : HereWit := (DF 2)
private theorem h646_ok : checkHereWit certSigmaS10Tbl st_1448 1 [F,F,T] h646 = true := rfl
private def t647 : ShortTree := PF
private theorem t647_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [F,F,F,T] t647 = true := rfl
private def h649 : HereWit := (DF 4)
private theorem h649_ok : checkHereWit certSigmaS10Tbl st_1448 1 [T,F,F,T] h649 = true := rfl
private def h651_st : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T] [F,F,T,F,F,T]),(SF [2] [] [T,T] [T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,T]] [T] [])] 1)
private def d652_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d652_tl_ok : checkDesubChildren certSigmaS10Tbl h651_st A0 0 T 2 d652_tl = true := rfl
private def d653 : DesubTree := (DL 0)
private theorem d653_ok : checkDesubTree certSigmaS10Tbl h651_st (A0.setS 0 1) d653 = true := rfl
private def d652_l1 : List DesubTree := d653 :: d652_tl
private theorem d652_l1_ok : checkDesubChildren certSigmaS10Tbl h651_st A0 0 T 1 d652_l1 = true := checkDesubChildren_cons_of d653_ok d652_tl_ok
private def d654 : DesubTree := (DL 0)
private theorem d654_ok : checkDesubTree certSigmaS10Tbl h651_st (A0.setS 0 0) d654 = true := rfl
private def d652_l0 : List DesubTree := d654 :: d652_l1
private theorem d652_l0_ok : checkDesubChildren certSigmaS10Tbl h651_st A0 0 T 0 d652_l0 = true := checkDesubChildren_cons_of d654_ok d652_l1_ok
private def d652 : DesubTree := BS 0 d652_l0
private theorem d652_ok : checkDesubTree certSigmaS10Tbl h651_st A0 d652 = true := checkDesubTree_branchS_of rfl d652_l0_ok
private def h651 : HereWit := HD d652
private theorem h651_ok : checkHereWit certSigmaS10Tbl st_1448 1 [F,T,F,F,T] h651 = true := checkHereWit_deadDesub_of (st' := h651_st) rfl d652_ok
private def t655 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 5)))) PF) PF)))
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [F,F,T,F,F,T] t655 = true := rfl
private def t656 : ShortTree := PF
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [T,F,T,F,F,T] t656 = true := rfl
private def t650 : ShortTree := SN (some h651) t655 t656
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [F,T,F,F,T] t650 = true := checkShortTree_node_of h651_ok t655_ok t656_ok
private def t657 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [T,T,F,F,T] t657 = true := rfl
private def t648 : ShortTree := SN (some h649) t650 t657
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [T,F,F,T] t648 = true := checkShortTree_node_of h649_ok t650_ok t657_ok
private def t645 : ShortTree := SN (some h646) t647 t648
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [F,F,T] t645 = true := checkShortTree_node_of h646_ok t647_ok t648_ok
private def t658 : ShortTree := (PR 2 2)
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [T,F,T] t658 = true := rfl
private def t640 : ShortTree := SN (some h641) t645 t658
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [F,T] t640 = true := checkShortTree_node_of h641_ok t645_ok t658_ok
private def t659 : ShortTree := (PR 4 0)
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [T,T] t659 = true := rfl
private def t638 : ShortTree := SN (some h639) t640 t659
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [T] t638 = true := checkShortTree_node_of h639_ok t640_ok t659_ok
private def t636 : ShortTree := SN none t637 t638
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_1448 1 F [] t636 = true := checkShortTree_node_of rfl t637_ok t638_ok
private theorem st_1448_ok : ∃ st mv, certSigmaS10Tbl.get 1448 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1448) (mv := MF 1 F (LD d629) t636) rfl (checkSigmaMove_freeze_of rfl d629_ok t636_ok)

private def sl19 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (PR 0 0) (PR 1 0))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 1449 sl19 = true := rfl

private def st_1451 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F] [T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1451 : SState := ⟨st_1451.frags, setBit4 st_1451.lmask 2⟩
private def d660_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d660_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1451 A0 0 T 1 d660_tl = true := rfl
private def d661 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 2 [(DL 6),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DL 6),(DL 6),(DL 6),(DG 7 1),(DL 6)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d661_ok : checkDesubTree certSigmaS10Tbl lst_1451 (A0.setS 0 0) d661 = true := rfl
private def d660_l0 : List DesubTree := d661 :: d660_tl
private theorem d660_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1451 A0 0 T 0 d660_l0 = true := checkDesubChildren_cons_of d661_ok d660_tl_ok
private def d660 : DesubTree := BS 0 d660_l0
private theorem d660_ok : checkDesubTree certSigmaS10Tbl lst_1451 A0 d660 = true := checkDesubTree_branchS_of rfl d660_l0_ok
private def t663 : ShortTree := (SN (some (DF 5)) (PR 5 2) (PR 9 1))
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [F] t663 = true := rfl
private def h665 : HereWit := (DF 9)
private theorem h665_ok : checkHereWit certSigmaS10Tbl st_1451 2 [T] h665 = true := rfl
private def h667 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h667_ok : checkHereWit certSigmaS10Tbl st_1451 2 [F,T] h667 = true := rfl
private def h669 : HereWit := (DF 5)
private theorem h669_ok : checkHereWit certSigmaS10Tbl st_1451 2 [F,F,T] h669 = true := rfl
private def t670 : ShortTree := PF
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [F,F,F,T] t670 = true := rfl
private def h672 : HereWit := (DF 6)
private theorem h672_ok : checkHereWit certSigmaS10Tbl st_1451 2 [T,F,F,T] h672 = true := rfl
private def t673 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SL (DF 9)))) PF) PF))) PF)
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [F,T,F,F,T] t673 = true := rfl
private def t674 : ShortTree := (SN (some (DF 9)) (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SL (DF 5)) PF) (PR 5 2))) PF) PF)) PF)
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [T,T,F,F,T] t674 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t674
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [T,F,F,T] t671 = true := checkShortTree_node_of h672_ok t673_ok t674_ok
private def t668 : ShortTree := SN (some h669) t670 t671
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [F,F,T] t668 = true := checkShortTree_node_of h669_ok t670_ok t671_ok
private def t675 : ShortTree := (PR 5 2)
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [T,F,T] t675 = true := rfl
private def t666 : ShortTree := SN (some h667) t668 t675
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [F,T] t666 = true := checkShortTree_node_of h667_ok t668_ok t675_ok
private def t676 : ShortTree := (PR 6 0)
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [T,T] t676 = true := rfl
private def t664 : ShortTree := SN (some h665) t666 t676
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [T] t664 = true := checkShortTree_node_of h665_ok t666_ok t676_ok
private def t662 : ShortTree := SN none t663 t664
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_1451 2 F [] t662 = true := checkShortTree_node_of rfl t663_ok t664_ok
private theorem st_1451_ok : ∃ st mv, certSigmaS10Tbl.get 1451 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1451) (mv := MF 2 F (LD d660) t662) rfl (checkSigmaMove_freeze_of rfl d660_ok t662_ok)

private def st_1452 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [0,0] [[T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] [])] 0)
private def lst_1452 : SState := ⟨st_1452.frags, setBit4 st_1452.lmask 1⟩
private def d677_tl : List DesubTree := [(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 7 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 7 0),(DR 4),(DR 4),(DG 7 0)]),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 7 0),(DR 4),(DR 4),(DG 7 0)]),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 7 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4)]
private theorem d677_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1452 A0 1 T 2 d677_tl = true := rfl
private def d678 : DesubTree := (DL 4)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl lst_1452 (A0.setS 1 1) d678 = true := rfl
private def d677_l1 : List DesubTree := d678 :: d677_tl
private theorem d677_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1452 A0 1 T 1 d677_l1 = true := checkDesubChildren_cons_of d678_ok d677_tl_ok
private def d679 : DesubTree := (DL 4)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl lst_1452 (A0.setS 1 0) d679 = true := rfl
private def d677_l0 : List DesubTree := d679 :: d677_l1
private theorem d677_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1452 A0 1 T 0 d677_l0 = true := checkDesubChildren_cons_of d679_ok d677_l1_ok
private def d677 : DesubTree := BS 1 d677_l0
private theorem d677_ok : checkDesubTree certSigmaS10Tbl lst_1452 A0 d677 = true := checkDesubTree_branchS_of rfl d677_l0_ok
private def t680 : ShortTree := (SN none (PL 7 1) (SN (some (DF 6)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 4 0) (PL 7 1)) (PL 7 1))) PF) PF)))
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_1452 1 T [] t680 = true := rfl
private theorem st_1452_ok : ∃ st mv, certSigmaS10Tbl.get 1452 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1452) (mv := MF 1 T (LD d677) t680) rfl (checkSigmaMove_freeze_of rfl d677_ok t680_ok)

private def st_1453 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F] [T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1453 : SState := ⟨st_1453.frags, setBit4 st_1453.lmask 1⟩
private def d681_tl : List DesubTree := [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d681_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1453 A0 0 T 1 d681_tl = true := rfl
private def d682_tl : List DesubTree := [(DG 2 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 2 1),(DG 2 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 3),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d682_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1453 (A0.setS 0 0) 1 F 4 d682_tl = true := rfl
private def d683 : DesubTree := (DG 2 1)
private theorem d683_ok : checkDesubTree certSigmaS10Tbl lst_1453 ((A0.setS 0 0).setP 1 3) d683 = true := rfl
private def d682_l3 : List DesubTree := d683 :: d682_tl
private theorem d682_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1453 (A0.setS 0 0) 1 F 3 d682_l3 = true := checkDesubChildren_cons_of d683_ok d682_tl_ok
private def d684 : DesubTree := (DG 2 1)
private theorem d684_ok : checkDesubTree certSigmaS10Tbl lst_1453 ((A0.setS 0 0).setP 1 2) d684 = true := rfl
private def d682_l2 : List DesubTree := d684 :: d682_l3
private theorem d682_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1453 (A0.setS 0 0) 1 F 2 d682_l2 = true := checkDesubChildren_cons_of d684_ok d682_l3_ok
private def d685 : DesubTree := (DG 2 1)
private theorem d685_ok : checkDesubTree certSigmaS10Tbl lst_1453 ((A0.setS 0 0).setP 1 1) d685 = true := rfl
private def d682_l1 : List DesubTree := d685 :: d682_l2
private theorem d682_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1453 (A0.setS 0 0) 1 F 1 d682_l1 = true := checkDesubChildren_cons_of d685_ok d682_l2_ok
private def d686 : DesubTree := (DG 2 1)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl lst_1453 ((A0.setS 0 0).setP 1 0) d686 = true := rfl
private def d682_l0 : List DesubTree := d686 :: d682_l1
private theorem d682_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1453 (A0.setS 0 0) 1 F 0 d682_l0 = true := checkDesubChildren_cons_of d686_ok d682_l1_ok
private def d682 : DesubTree := BP 1 d682_l0
private theorem d682_ok : checkDesubTree certSigmaS10Tbl lst_1453 (A0.setS 0 0) d682 = true := checkDesubTree_branchP_of rfl d682_l0_ok
private def d681_l0 : List DesubTree := d682 :: d681_tl
private theorem d681_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1453 A0 0 T 0 d681_l0 = true := checkDesubChildren_cons_of d682_ok d681_tl_ok
private def d681 : DesubTree := BS 0 d681_l0
private theorem d681_ok : checkDesubTree certSigmaS10Tbl lst_1453 A0 d681 = true := checkDesubTree_branchS_of rfl d681_l0_ok
private def t688 : ShortTree := (SN (some (DF 3)) (PR 5 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 3),(DL 3),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (PR 5 1) (SN (some (DF 2)) (SN (some (DF 3)) (PR 2 2) (PR 5 1)) PF))) PF) (PR 2 2)))
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F] t688 = true := rfl
private def h690 : HereWit := (DF 2)
private theorem h690_ok : checkHereWit certSigmaS10Tbl st_1453 1 [T] h690 = true := rfl
private def h692 : HereWit := (DF 3)
private theorem h692_ok : checkHereWit certSigmaS10Tbl st_1453 1 [F,T] h692 = true := rfl
private def h694 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_1453 1 [F,F,T] h694 = true := rfl
private def t695 : ShortTree := PF
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,F,F,T] t695 = true := rfl
private def h697 : HereWit := (DF 3)
private theorem h697_ok : checkHereWit certSigmaS10Tbl st_1453 1 [T,F,F,T] h697 = true := rfl
private def h699 : HereWit := (DF 2)
private theorem h699_ok : checkHereWit certSigmaS10Tbl st_1453 1 [F,T,F,F,T] h699 = true := rfl
private def h701 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h701_ok : checkHereWit certSigmaS10Tbl st_1453 1 [F,F,T,F,F,T] h701 = true := rfl
private def t702 : ShortTree := PF
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,F,F,T,F,F,T] t702 = true := rfl
private def t703 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BS 0 [(DL 3),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 3)) (PR 2 2) (SL (DF 2)))) PF) PF))
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,F,F,T,F,F,T] t703 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t703
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,F,T,F,F,T] t700 = true := checkShortTree_node_of h701_ok t702_ok t703_ok
private def t704 : ShortTree := PF
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,F,T,F,F,T] t704 = true := rfl
private def t698 : ShortTree := SN (some h699) t700 t704
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,T,F,F,T] t698 = true := checkShortTree_node_of h699_ok t700_ok t704_ok
private def h706 : HereWit := (DF 2)
private theorem h706_ok : checkHereWit certSigmaS10Tbl st_1453 1 [T,T,F,F,T] h706 = true := rfl
private def h708 : HereWit := (DF 3)
private theorem h708_ok : checkHereWit certSigmaS10Tbl st_1453 1 [F,T,T,F,F,T] h708 = true := rfl
private def t709 : ShortTree := (PR 2 2)
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,F,T,T,F,F,T] t709 = true := rfl
private def h711 : HereWit := (DF 2)
private theorem h711_ok : checkHereWit certSigmaS10Tbl st_1453 1 [T,F,T,T,F,F,T] h711 = true := rfl
private def h713 : HereWit := (DF 2)
private theorem h713_ok : checkHereWit certSigmaS10Tbl st_1453 1 [F,T,F,T,T,F,F,T] h713 = true := rfl
private def h715 : HereWit := (HD (BS 0 [(DL 3),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h715_ok : checkHereWit certSigmaS10Tbl st_1453 1 [F,F,T,F,T,T,F,F,T] h715 = true := rfl
private def t716 : ShortTree := PF
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,F,F,T,F,T,T,F,F,T] t716 = true := rfl
private def t717 : ShortTree := (SN (some (DF 3)) (SN (some (DF 2)) (SL (HD (BS 0 [(DL 3),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF) (PR 5 1))
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,F,F,T,F,T,T,F,F,T] t717 = true := rfl
private def t714 : ShortTree := SN (some h715) t716 t717
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,F,T,F,T,T,F,F,T] t714 = true := checkShortTree_node_of h715_ok t716_ok t717_ok
private def t718 : ShortTree := PF
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,F,T,F,T,T,F,F,T] t718 = true := rfl
private def t712 : ShortTree := SN (some h713) t714 t718
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,T,F,T,T,F,F,T] t712 = true := checkShortTree_node_of h713_ok t714_ok t718_ok
private def t719 : ShortTree := PF
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,T,F,T,T,F,F,T] t719 = true := rfl
private def t710 : ShortTree := SN (some h711) t712 t719
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,F,T,T,F,F,T] t710 = true := checkShortTree_node_of h711_ok t712_ok t719_ok
private def t707 : ShortTree := SN (some h708) t709 t710
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,T,T,F,F,T] t707 = true := checkShortTree_node_of h708_ok t709_ok t710_ok
private def t720 : ShortTree := PF
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,T,T,F,F,T] t720 = true := rfl
private def t705 : ShortTree := SN (some h706) t707 t720
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,T,F,F,T] t705 = true := checkShortTree_node_of h706_ok t707_ok t720_ok
private def t696 : ShortTree := SN (some h697) t698 t705
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,F,F,T] t696 = true := checkShortTree_node_of h697_ok t698_ok t705_ok
private def t693 : ShortTree := SN (some h694) t695 t696
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,F,T] t693 = true := checkShortTree_node_of h694_ok t695_ok t696_ok
private def t721 : ShortTree := (PR 5 1)
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,F,T] t721 = true := rfl
private def t691 : ShortTree := SN (some h692) t693 t721
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [F,T] t691 = true := checkShortTree_node_of h692_ok t693_ok t721_ok
private def t722 : ShortTree := (PR 2 2)
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T,T] t722 = true := rfl
private def t689 : ShortTree := SN (some h690) t691 t722
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [T] t689 = true := checkShortTree_node_of h690_ok t691_ok t722_ok
private def t687 : ShortTree := SN none t688 t689
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_1453 1 F [] t687 = true := checkShortTree_node_of rfl t688_ok t689_ok
private theorem st_1453_ok : ∃ st mv, certSigmaS10Tbl.get 1453 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1453) (mv := MF 1 F (LD d681) t687) rfl (checkSigmaMove_freeze_of rfl d681_ok t687_ok)

private def sl20 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 5 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 1454 sl20 = true := rfl

private def st_1455 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F] [T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 1)
private def lst_1455 : SState := ⟨st_1455.frags, setBit4 st_1455.lmask 2⟩
private def d723_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d723_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1455 A0 0 T 1 d723_tl = true := rfl
private def d724 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d724_ok : checkDesubTree certSigmaS10Tbl lst_1455 (A0.setS 0 0) d724 = true := rfl
private def d723_l0 : List DesubTree := d724 :: d723_tl
private theorem d723_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1455 A0 0 T 0 d723_l0 = true := checkDesubChildren_cons_of d724_ok d723_tl_ok
private def d723 : DesubTree := BS 0 d723_l0
private theorem d723_ok : checkDesubTree certSigmaS10Tbl lst_1455 A0 d723 = true := checkDesubTree_branchS_of rfl d723_l0_ok
private def t726 : ShortTree := (SN (some (DF 6)) (PR 6 2) (PR 9 1))
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [F] t726 = true := rfl
private def h728 : HereWit := (DF 9)
private theorem h728_ok : checkHereWit certSigmaS10Tbl st_1455 2 [T] h728 = true := rfl
private def h730 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h730_ok : checkHereWit certSigmaS10Tbl st_1455 2 [F,T] h730 = true := rfl
private def h732 : HereWit := (DF 3)
private theorem h732_ok : checkHereWit certSigmaS10Tbl st_1455 2 [F,F,T] h732 = true := rfl
private def t733 : ShortTree := PF
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [F,F,F,T] t733 = true := rfl
private def h735 : HereWit := (DF 7)
private theorem h735_ok : checkHereWit certSigmaS10Tbl st_1455 2 [T,F,F,T] h735 = true := rfl
private def h737 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h737_ok : checkHereWit certSigmaS10Tbl st_1455 2 [F,T,F,F,T] h737 = true := rfl
private def t738 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SL (DF 9)))) PF) PF)))
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [F,F,T,F,F,T] t738 = true := rfl
private def t739 : ShortTree := PF
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [T,F,T,F,F,T] t739 = true := rfl
private def t736 : ShortTree := SN (some h737) t738 t739
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [F,T,F,F,T] t736 = true := checkShortTree_node_of h737_ok t738_ok t739_ok
private def t740 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SL (DF 3)) PF) (PR 6 2))) PF) PF)) PF)
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [T,T,F,F,T] t740 = true := rfl
private def t734 : ShortTree := SN (some h735) t736 t740
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [T,F,F,T] t734 = true := checkShortTree_node_of h735_ok t736_ok t740_ok
private def t731 : ShortTree := SN (some h732) t733 t734
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [F,F,T] t731 = true := checkShortTree_node_of h732_ok t733_ok t734_ok
private def t741 : ShortTree := (PR 6 2)
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [T,F,T] t741 = true := rfl
private def t729 : ShortTree := SN (some h730) t731 t741
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [F,T] t729 = true := checkShortTree_node_of h730_ok t731_ok t741_ok
private def t742 : ShortTree := (PR 3 2)
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [T,T] t742 = true := rfl
private def t727 : ShortTree := SN (some h728) t729 t742
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [T] t727 = true := checkShortTree_node_of h728_ok t729_ok t742_ok
private def t725 : ShortTree := SN none t726 t727
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_1455 2 F [] t725 = true := checkShortTree_node_of rfl t726_ok t727_ok
private theorem st_1455_ok : ∃ st mv, certSigmaS10Tbl.get 1455 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1455) (mv := MF 2 F (LD d723) t725) rfl (checkSigmaMove_freeze_of rfl d723_ok t725_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 1456 sl21 = true := rfl

private def st_1457 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T] [T]),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 1)
private def lst_1457 : SState := ⟨st_1457.frags, setBit4 st_1457.lmask 2⟩
private def d743_tl : List DesubTree := [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d743_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1457 A0 0 T 1 d743_tl = true := rfl
private def d744_tl : List DesubTree := [(DG 3 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 3 1),(DG 3 1),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])]
private theorem d744_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1457 (A0.setS 0 0) 2 F 4 d744_tl = true := rfl
private def d745 : DesubTree := (DG 3 1)
private theorem d745_ok : checkDesubTree certSigmaS10Tbl lst_1457 ((A0.setS 0 0).setP 2 3) d745 = true := rfl
private def d744_l3 : List DesubTree := d745 :: d744_tl
private theorem d744_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1457 (A0.setS 0 0) 2 F 3 d744_l3 = true := checkDesubChildren_cons_of d745_ok d744_tl_ok
private def d746 : DesubTree := (DG 3 1)
private theorem d746_ok : checkDesubTree certSigmaS10Tbl lst_1457 ((A0.setS 0 0).setP 2 2) d746 = true := rfl
private def d744_l2 : List DesubTree := d746 :: d744_l3
private theorem d744_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1457 (A0.setS 0 0) 2 F 2 d744_l2 = true := checkDesubChildren_cons_of d746_ok d744_l3_ok
private def d747 : DesubTree := (DG 3 1)
private theorem d747_ok : checkDesubTree certSigmaS10Tbl lst_1457 ((A0.setS 0 0).setP 2 1) d747 = true := rfl
private def d744_l1 : List DesubTree := d747 :: d744_l2
private theorem d744_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1457 (A0.setS 0 0) 2 F 1 d744_l1 = true := checkDesubChildren_cons_of d747_ok d744_l2_ok
private def d748 : DesubTree := (DG 3 1)
private theorem d748_ok : checkDesubTree certSigmaS10Tbl lst_1457 ((A0.setS 0 0).setP 2 0) d748 = true := rfl
private def d744_l0 : List DesubTree := d748 :: d744_l1
private theorem d744_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1457 (A0.setS 0 0) 2 F 0 d744_l0 = true := checkDesubChildren_cons_of d748_ok d744_l1_ok
private def d744 : DesubTree := BP 2 d744_l0
private theorem d744_ok : checkDesubTree certSigmaS10Tbl lst_1457 (A0.setS 0 0) d744 = true := checkDesubTree_branchP_of rfl d744_l0_ok
private def d743_l0 : List DesubTree := d744 :: d743_tl
private theorem d743_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1457 A0 0 T 0 d743_l0 = true := checkDesubChildren_cons_of d744_ok d743_tl_ok
private def d743 : DesubTree := BS 0 d743_l0
private theorem d743_ok : checkDesubTree certSigmaS10Tbl lst_1457 A0 d743 = true := checkDesubTree_branchS_of rfl d743_l0_ok
private def t750 : ShortTree := (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 6)) (PR 3 2) (PR 6 2)) PF))) PF) (PR 3 2)))
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F] t750 = true := rfl
private def h752 : HereWit := (DF 3)
private theorem h752_ok : checkHereWit certSigmaS10Tbl st_1457 2 [T] h752 = true := rfl
private def h754 : HereWit := (DF 6)
private theorem h754_ok : checkHereWit certSigmaS10Tbl st_1457 2 [F,T] h754 = true := rfl
private def h756 : HereWit := (HD (BS 0 [(DL 7),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h756_ok : checkHereWit certSigmaS10Tbl st_1457 2 [F,F,T] h756 = true := rfl
private def t757 : ShortTree := PF
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,F,F,T] t757 = true := rfl
private def h759 : HereWit := (DF 7)
private theorem h759_ok : checkHereWit certSigmaS10Tbl st_1457 2 [T,F,F,T] h759 = true := rfl
private def h761 : HereWit := (DF 3)
private theorem h761_ok : checkHereWit certSigmaS10Tbl st_1457 2 [F,T,F,F,T] h761 = true := rfl
private def h763 : HereWit := (HD (BS 0 [(DL 7),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h763_ok : checkHereWit certSigmaS10Tbl st_1457 2 [F,F,T,F,F,T] h763 = true := rfl
private def t764 : ShortTree := PF
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,F,F,T,F,F,T] t764 = true := rfl
private def t765 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BS 0 [(DL 7),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 3 2) (SL (DF 3)))) PF) PF))
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,F,F,T,F,F,T] t765 = true := rfl
private def t762 : ShortTree := SN (some h763) t764 t765
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,F,T,F,F,T] t762 = true := checkShortTree_node_of h763_ok t764_ok t765_ok
private def t766 : ShortTree := PF
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,F,T,F,F,T] t766 = true := rfl
private def t760 : ShortTree := SN (some h761) t762 t766
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,T,F,F,T] t760 = true := checkShortTree_node_of h761_ok t762_ok t766_ok
private def h768 : HereWit := (DF 3)
private theorem h768_ok : checkHereWit certSigmaS10Tbl st_1457 2 [T,T,F,F,T] h768 = true := rfl
private def h770 : HereWit := (DF 7)
private theorem h770_ok : checkHereWit certSigmaS10Tbl st_1457 2 [F,T,T,F,F,T] h770 = true := rfl
private def t771 : ShortTree := (PR 3 2)
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,F,T,T,F,F,T] t771 = true := rfl
private def h773 : HereWit := (DF 3)
private theorem h773_ok : checkHereWit certSigmaS10Tbl st_1457 2 [T,F,T,T,F,F,T] h773 = true := rfl
private def h775 : HereWit := (DF 3)
private theorem h775_ok : checkHereWit certSigmaS10Tbl st_1457 2 [F,T,F,T,T,F,F,T] h775 = true := rfl
private def h777 : HereWit := (HD (BS 0 [(DL 7),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h777_ok : checkHereWit certSigmaS10Tbl st_1457 2 [F,F,T,F,T,T,F,F,T] h777 = true := rfl
private def t778 : ShortTree := PF
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,F,F,T,F,T,T,F,F,T] t778 = true := rfl
private def t779 : ShortTree := (SN (some (DF 6)) (SN (some (DF 3)) (SL (HD (BS 0 [(DL 7),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF) (PR 6 2))
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,F,F,T,F,T,T,F,F,T] t779 = true := rfl
private def t776 : ShortTree := SN (some h777) t778 t779
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,F,T,F,T,T,F,F,T] t776 = true := checkShortTree_node_of h777_ok t778_ok t779_ok
private def t780 : ShortTree := PF
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,F,T,F,T,T,F,F,T] t780 = true := rfl
private def t774 : ShortTree := SN (some h775) t776 t780
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,T,F,T,T,F,F,T] t774 = true := checkShortTree_node_of h775_ok t776_ok t780_ok
private def t781 : ShortTree := PF
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,T,F,T,T,F,F,T] t781 = true := rfl
private def t772 : ShortTree := SN (some h773) t774 t781
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,F,T,T,F,F,T] t772 = true := checkShortTree_node_of h773_ok t774_ok t781_ok
private def t769 : ShortTree := SN (some h770) t771 t772
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,T,T,F,F,T] t769 = true := checkShortTree_node_of h770_ok t771_ok t772_ok
private def t782 : ShortTree := PF
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,T,T,F,F,T] t782 = true := rfl
private def t767 : ShortTree := SN (some h768) t769 t782
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,T,F,F,T] t767 = true := checkShortTree_node_of h768_ok t769_ok t782_ok
private def t758 : ShortTree := SN (some h759) t760 t767
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,F,F,T] t758 = true := checkShortTree_node_of h759_ok t760_ok t767_ok
private def t755 : ShortTree := SN (some h756) t757 t758
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,F,T] t755 = true := checkShortTree_node_of h756_ok t757_ok t758_ok
private def t783 : ShortTree := (PR 6 2)
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,F,T] t783 = true := rfl
private def t753 : ShortTree := SN (some h754) t755 t783
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [F,T] t753 = true := checkShortTree_node_of h754_ok t755_ok t783_ok
private def t784 : ShortTree := (PR 3 2)
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T,T] t784 = true := rfl
private def t751 : ShortTree := SN (some h752) t753 t784
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [T] t751 = true := checkShortTree_node_of h752_ok t753_ok t784_ok
private def t749 : ShortTree := SN none t750 t751
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_1457 2 F [] t749 = true := checkShortTree_node_of rfl t750_ok t751_ok
private theorem st_1457_ok : ∃ st mv, certSigmaS10Tbl.get 1457 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1457) (mv := MF 2 F (LD d743) t749) rfl (checkSigmaMove_freeze_of rfl d743_ok t749_ok)

private def sl22 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 5 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 1458 sl22 = true := rfl

private def st_1459 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T] [T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 1)
private def lst_1459 : SState := ⟨st_1459.frags, setBit4 st_1459.lmask 2⟩
private def d785_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d785_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1459 A0 0 T 1 d785_tl = true := rfl
private def d786 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d786_ok : checkDesubTree certSigmaS10Tbl lst_1459 (A0.setS 0 0) d786 = true := rfl
private def d785_l0 : List DesubTree := d786 :: d785_tl
private theorem d785_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1459 A0 0 T 0 d785_l0 = true := checkDesubChildren_cons_of d786_ok d785_tl_ok
private def d785 : DesubTree := BS 0 d785_l0
private theorem d785_ok : checkDesubTree certSigmaS10Tbl lst_1459 A0 d785 = true := checkDesubTree_branchS_of rfl d785_l0_ok
private def h789 : HereWit := (DF 7)
private theorem h789_ok : checkHereWit certSigmaS10Tbl st_1459 2 [F] h789 = true := rfl
private def t790 : ShortTree := (PR 6 2)
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_1459 2 F [F,F] t790 = true := rfl
private def h792 : HereWit := (DF 3)
private theorem h792_ok : checkHereWit certSigmaS10Tbl st_1459 2 [T,F] h792 = true := rfl
private def h794 : HereWit := (DF 3)
private theorem h794_ok : checkHereWit certSigmaS10Tbl st_1459 2 [F,T,F] h794 = true := rfl
private def t795 : ShortTree := (SN (some (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) PF (SN (some (DF 7)) (PR 6 2) (SN (some (DF 3)) (SN (some (DF 6)) (PR 3 2) (PR 6 2)) PF)))
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_1459 2 F [F,F,T,F] t795 = true := rfl
private def t796 : ShortTree := PF
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_1459 2 F [T,F,T,F] t796 = true := rfl
private def t793 : ShortTree := SN (some h794) t795 t796
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_1459 2 F [F,T,F] t793 = true := checkShortTree_node_of h794_ok t795_ok t796_ok
private def t797 : ShortTree := (PR 3 2)
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_1459 2 F [T,T,F] t797 = true := rfl
private def t791 : ShortTree := SN (some h792) t793 t797
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_1459 2 F [T,F] t791 = true := checkShortTree_node_of h792_ok t793_ok t797_ok
private def t788 : ShortTree := SN (some h789) t790 t791
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_1459 2 F [F] t788 = true := checkShortTree_node_of h789_ok t790_ok t791_ok
private def t798 : ShortTree := (PR 9 1)
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_1459 2 F [T] t798 = true := rfl
private def t787 : ShortTree := SN none t788 t798
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_1459 2 F [] t787 = true := checkShortTree_node_of rfl t788_ok t798_ok
private theorem st_1459_ok : ∃ st mv, certSigmaS10Tbl.get 1459 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1459) (mv := MF 2 F (LD d785) t787) rfl (checkSigmaMove_freeze_of rfl d785_ok t787_ok)

private def sl23 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 5 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 1460 sl23 = true := rfl

private def st_1461 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T] [T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 1)
private def lst_1461 : SState := ⟨st_1461.frags, setBit4 st_1461.lmask 2⟩
private def d799_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d799_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1461 A0 0 T 1 d799_tl = true := rfl
private def d800 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d800_ok : checkDesubTree certSigmaS10Tbl lst_1461 (A0.setS 0 0) d800 = true := rfl
private def d799_l0 : List DesubTree := d800 :: d799_tl
private theorem d799_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1461 A0 0 T 0 d799_l0 = true := checkDesubChildren_cons_of d800_ok d799_tl_ok
private def d799 : DesubTree := BS 0 d799_l0
private theorem d799_ok : checkDesubTree certSigmaS10Tbl lst_1461 A0 d799 = true := checkDesubTree_branchS_of rfl d799_l0_ok
private def h803 : HereWit := (DF 7)
private theorem h803_ok : checkHereWit certSigmaS10Tbl st_1461 2 [F] h803 = true := rfl
private def h805 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h805_ok : checkHereWit certSigmaS10Tbl st_1461 2 [F,F] h805 = true := rfl
private def t806 : ShortTree := PF
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F,F,F] t806 = true := rfl
private def h808 : HereWit := (DF 9)
private theorem h808_ok : checkHereWit certSigmaS10Tbl st_1461 2 [F,F,T] h808 = true := rfl
private def h810 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h810_ok : checkHereWit certSigmaS10Tbl st_1461 2 [F,F,T,F] h810 = true := rfl
private def h812 : HereWit := (HD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 3 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 3 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h812_ok : checkHereWit certSigmaS10Tbl st_1461 2 [F,F,T,F,F] h812 = true := rfl
private def t813 : ShortTree := PF
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F,F,T,F,F,F] t813 = true := rfl
private def t814 : ShortTree := (SN (some (DF 9)) (SN (some (DF 9)) PF (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (DF 9))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF)) PF) PF))
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F,F,T,F,F,T] t814 = true := rfl
private def t811 : ShortTree := SN (some h812) t813 t814
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F,F,T,F,F] t811 = true := checkShortTree_node_of h812_ok t813_ok t814_ok
private def t815 : ShortTree := (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 9)) (PL 7 0) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 9)) PF) PF))) PF) PF))
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F,F,T,F,T] t815 = true := rfl
private def t809 : ShortTree := SN (some h810) t811 t815
private theorem t809_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F,F,T,F] t809 = true := checkShortTree_node_of h810_ok t811_ok t815_ok
private def t816 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 9)) (SN (some (DF 9)) PF (SL (DF 9))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F,F,T,T] t816 = true := rfl
private def t807 : ShortTree := SN (some h808) t809 t816
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F,F,T] t807 = true := checkShortTree_node_of h808_ok t809_ok t816_ok
private def t804 : ShortTree := SN (some h805) t806 t807
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F,F] t804 = true := checkShortTree_node_of h805_ok t806_ok t807_ok
private def t817 : ShortTree := (PL 7 0)
private theorem t817_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F,T] t817 = true := rfl
private def t802 : ShortTree := SN (some h803) t804 t817
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [F] t802 = true := checkShortTree_node_of h803_ok t804_ok t817_ok
private def t818 : ShortTree := (PL 7 0)
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [T] t818 = true := rfl
private def t801 : ShortTree := SN none t802 t818
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_1461 2 T [] t801 = true := checkShortTree_node_of rfl t802_ok t818_ok
private theorem st_1461_ok : ∃ st mv, certSigmaS10Tbl.get 1461 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1461) (mv := MF 2 T (LD d799) t801) rfl (checkSigmaMove_freeze_of rfl d799_ok t801_ok)

private def sl24 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(BP 1 [(DR 4),(DR 4),(DR 4),(DG 7 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DG 7 0)]),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (PR 7 1) (PR 4 0)) PF))) (PR 4 0)) (PR 7 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 1462 sl24 = true := rfl

private def sl25 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (PR 4 0) (PR 7 1)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 1464 sl25 = true := rfl

private def st_1465 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F] [F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F]] [] [F])] 1)
private def lst_1465 : SState := ⟨st_1465.frags, setBit4 st_1465.lmask 2⟩
private def d819_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]
private theorem d819_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1465 A0 0 F 1 d819_tl = true := rfl
private def d820 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d820_ok : checkDesubTree certSigmaS10Tbl lst_1465 (A0.setP 0 0) d820 = true := rfl
private def d819_l0 : List DesubTree := d820 :: d819_tl
private theorem d819_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1465 A0 0 F 0 d819_l0 = true := checkDesubChildren_cons_of d820_ok d819_tl_ok
private def d819 : DesubTree := BP 0 d819_l0
private theorem d819_ok : checkDesubTree certSigmaS10Tbl lst_1465 A0 d819 = true := checkDesubTree_branchP_of rfl d819_l0_ok
private def t822 : ShortTree := (PR 7 0)
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F] t822 = true := rfl
private def h824 : HereWit := (HS (SW 3747 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h824_ok : checkHereWit certSigmaS10Tbl st_1465 2 [T] h824 = true := rfl
private def h826 : HereWit := (DF 9)
private theorem h826_ok : checkHereWit certSigmaS10Tbl st_1465 2 [F,T] h826 = true := rfl
private def h828 : HereWit := (DF 3)
private theorem h828_ok : checkHereWit certSigmaS10Tbl st_1465 2 [F,F,T] h828 = true := rfl
private def t829 : ShortTree := PF
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,F,F,T] t829 = true := rfl
private def h831 : HereWit := (DF 7)
private theorem h831_ok : checkHereWit certSigmaS10Tbl st_1465 2 [T,F,F,T] h831 = true := rfl
private def t832 : ShortTree := (PR 7 0)
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,T,F,F,T] t832 = true := rfl
private def h834 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h834_ok : checkHereWit certSigmaS10Tbl st_1465 2 [T,T,F,F,T] h834 = true := rfl
private def h836 : HereWit := (DF 9)
private theorem h836_ok : checkHereWit certSigmaS10Tbl st_1465 2 [F,T,T,F,F,T] h836 = true := rfl
private def h838 : HereWit := (DF 3)
private theorem h838_ok : checkHereWit certSigmaS10Tbl st_1465 2 [F,F,T,T,F,F,T] h838 = true := rfl
private def t839 : ShortTree := PF
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,F,F,T,T,F,F,T] t839 = true := rfl
private def h841 : HereWit := (DF 9)
private theorem h841_ok : checkHereWit certSigmaS10Tbl st_1465 2 [T,F,F,T,T,F,F,T] h841 = true := rfl
private def t842 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 9)))) PF)
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,T,F,F,T,T,F,F,T] t842 = true := rfl
private def t843 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 9)) PF)) PF)
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,T,F,F,T,T,F,F,T] t843 = true := rfl
private def t840 : ShortTree := SN (some h841) t842 t843
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,F,F,T,T,F,F,T] t840 = true := checkShortTree_node_of h841_ok t842_ok t843_ok
private def t837 : ShortTree := SN (some h838) t839 t840
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,F,T,T,F,F,T] t837 = true := checkShortTree_node_of h838_ok t839_ok t840_ok
private def t844 : ShortTree := (PR 7 0)
private theorem t844_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,F,T,T,F,F,T] t844 = true := rfl
private def t835 : ShortTree := SN (some h836) t837 t844
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,T,T,F,F,T] t835 = true := checkShortTree_node_of h836_ok t837_ok t844_ok
private def t845 : ShortTree := PF
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,T,T,F,F,T] t845 = true := rfl
private def t833 : ShortTree := SN (some h834) t835 t845
private theorem t833_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,T,F,F,T] t833 = true := checkShortTree_node_of h834_ok t835_ok t845_ok
private def t830 : ShortTree := SN (some h831) t832 t833
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,F,F,T] t830 = true := checkShortTree_node_of h831_ok t832_ok t833_ok
private def t827 : ShortTree := SN (some h828) t829 t830
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,F,T] t827 = true := checkShortTree_node_of h828_ok t829_ok t830_ok
private def t846 : ShortTree := (PR 3 2)
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,F,T] t846 = true := rfl
private def t825 : ShortTree := SN (some h826) t827 t846
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,T] t825 = true := checkShortTree_node_of h826_ok t827_ok t846_ok
private def h848 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h848_ok : checkHereWit certSigmaS10Tbl st_1465 2 [T,T] h848 = true := rfl
private def h850 : HereWit := (DF 9)
private theorem h850_ok : checkHereWit certSigmaS10Tbl st_1465 2 [F,T,T] h850 = true := rfl
private def h852 : HereWit := (DF 3)
private theorem h852_ok : checkHereWit certSigmaS10Tbl st_1465 2 [F,F,T,T] h852 = true := rfl
private def t853 : ShortTree := PF
private theorem t853_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,F,F,T,T] t853 = true := rfl
private def h855 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h855_ok : checkHereWit certSigmaS10Tbl st_1465 2 [T,F,F,T,T] h855 = true := rfl
private def t856 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 3))) PF) PF))) PF)
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,T,F,F,T,T] t856 = true := rfl
private def h858 : HereWit := (DF 9)
private theorem h858_ok : checkHereWit certSigmaS10Tbl st_1465 2 [T,T,F,F,T,T] h858 = true := rfl
private def h860 : HereWit := (DF 3)
private theorem h860_ok : checkHereWit certSigmaS10Tbl st_1465 2 [F,T,T,F,F,T,T] h860 = true := rfl
private def t861 : ShortTree := PF
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,F,T,T,F,F,T,T] t861 = true := rfl
private def h863 : HereWit := (DF 9)
private theorem h863_ok : checkHereWit certSigmaS10Tbl st_1465 2 [T,F,T,T,F,F,T,T] h863 = true := rfl
private def h865 : HereWit := (DF 9)
private theorem h865_ok : checkHereWit certSigmaS10Tbl st_1465 2 [F,T,F,T,T,F,F,T,T] h865 = true := rfl
private def t866 : ShortTree := (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 9)) (SL (DF 9))))
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,F,T,F,T,T,F,F,T,T] t866 = true := rfl
private def t867 : ShortTree := PF
private theorem t867_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,F,T,F,T,T,F,F,T,T] t867 = true := rfl
private def t864 : ShortTree := SN (some h865) t866 t867
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,T,F,T,T,F,F,T,T] t864 = true := checkShortTree_node_of h865_ok t866_ok t867_ok
private def t868 : ShortTree := PF
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,T,F,T,T,F,F,T,T] t868 = true := rfl
private def t862 : ShortTree := SN (some h863) t864 t868
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,F,T,T,F,F,T,T] t862 = true := checkShortTree_node_of h863_ok t864_ok t868_ok
private def t859 : ShortTree := SN (some h860) t861 t862
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,T,T,F,F,T,T] t859 = true := checkShortTree_node_of h860_ok t861_ok t862_ok
private def t869 : ShortTree := PF
private theorem t869_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,T,T,F,F,T,T] t869 = true := rfl
private def t857 : ShortTree := SN (some h858) t859 t869
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,T,F,F,T,T] t857 = true := checkShortTree_node_of h858_ok t859_ok t869_ok
private def t854 : ShortTree := SN (some h855) t856 t857
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,F,F,T,T] t854 = true := checkShortTree_node_of h855_ok t856_ok t857_ok
private def t851 : ShortTree := SN (some h852) t853 t854
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,F,T,T] t851 = true := checkShortTree_node_of h852_ok t853_ok t854_ok
private def h871 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h871_ok : checkHereWit certSigmaS10Tbl st_1465 2 [T,F,T,T] h871 = true := rfl
private def t872 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 9)) PF))) PF) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SL (DF 3)) PF) PF)) PF))) PF)
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,T,F,T,T] t872 = true := rfl
private def t873 : ShortTree := PF
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,T,F,T,T] t873 = true := rfl
private def t870 : ShortTree := SN (some h871) t872 t873
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,F,T,T] t870 = true := checkShortTree_node_of h871_ok t872_ok t873_ok
private def t849 : ShortTree := SN (some h850) t851 t870
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [F,T,T] t849 = true := checkShortTree_node_of h850_ok t851_ok t870_ok
private def t874 : ShortTree := PF
private theorem t874_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,T,T] t874 = true := rfl
private def t847 : ShortTree := SN (some h848) t849 t874
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T,T] t847 = true := checkShortTree_node_of h848_ok t849_ok t874_ok
private def t823 : ShortTree := SN (some h824) t825 t847
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [T] t823 = true := checkShortTree_node_of h824_ok t825_ok t847_ok
private def t821 : ShortTree := SN none t822 t823
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_1465 2 F [] t821 = true := checkShortTree_node_of rfl t822_ok t823_ok
private theorem st_1465_ok : ∃ st mv, certSigmaS10Tbl.get 1465 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1465) (mv := MF 2 F (LD d819) t821) rfl (checkSigmaMove_freeze_of rfl d819_ok t821_ok)

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 1 0))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 1466 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 1469 sl27 = true := rfl

private def st_1473 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def lst_1473 : SState := ⟨st_1473.frags, setBit4 st_1473.lmask 1⟩
private def d875_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]
private theorem d875_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1473 A0 0 F 1 d875_tl = true := rfl
private def d876 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d876_ok : checkDesubTree certSigmaS10Tbl lst_1473 (A0.setP 0 0) d876 = true := rfl
private def d875_l0 : List DesubTree := d876 :: d875_tl
private theorem d875_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1473 A0 0 F 0 d875_l0 = true := checkDesubChildren_cons_of d876_ok d875_tl_ok
private def d875 : DesubTree := BP 0 d875_l0
private theorem d875_ok : checkDesubTree certSigmaS10Tbl lst_1473 A0 d875 = true := checkDesubTree_branchP_of rfl d875_l0_ok
private def t878 : ShortTree := (PL 5 1)
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [F] t878 = true := rfl
private def h880 : HereWit := (HS (SW 3748 0 2 0 0 [0,1,2,3,5,4,6,7]))
private theorem h880_ok : checkHereWit certSigmaS10Tbl st_1473 1 [T] h880 = true := rfl
private def h882 : HereWit := (DF 4)
private theorem h882_ok : checkHereWit certSigmaS10Tbl st_1473 1 [T,F] h882 = true := rfl
private def h884 : HereWit := (DF 2)
private theorem h884_ok : checkHereWit certSigmaS10Tbl st_1473 1 [T,F,F] h884 = true := rfl
private def t885 : ShortTree := PF
private theorem t885_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,F] t885 = true := rfl
private def h887 : HereWit := (DF 4)
private theorem h887_ok : checkHereWit certSigmaS10Tbl st_1473 1 [T,F,F,T] h887 = true := rfl
private def h889 : HereWit := (DF 2)
private theorem h889_ok : checkHereWit certSigmaS10Tbl st_1473 1 [T,F,F,T,F] h889 = true := rfl
private def t890 : ShortTree := (PL 2 1)
private theorem t890_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,F,F] t890 = true := rfl
private def h892 : HereWit := (DF 2)
private theorem h892_ok : checkHereWit certSigmaS10Tbl st_1473 1 [T,F,F,T,F,T] h892 = true := rfl
private def t893 : ShortTree := PF
private theorem t893_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,F,T,F] t893 = true := rfl
private def h895 : HereWit := (DF 5)
private theorem h895_ok : checkHereWit certSigmaS10Tbl st_1473 1 [T,F,F,T,F,T,T] h895 = true := rfl
private def h897 : HereWit := (DF 4)
private theorem h897_ok : checkHereWit certSigmaS10Tbl st_1473 1 [T,F,F,T,F,T,T,F] h897 = true := rfl
private def t898 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 6 2) (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))) (SL (DF 4)) PF)))
private theorem t898_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,F,T,T,F,F] t898 = true := rfl
private def t899 : ShortTree := PF
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,F,T,T,F,T] t899 = true := rfl
private def t896 : ShortTree := SN (some h897) t898 t899
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,F,T,T,F] t896 = true := checkShortTree_node_of h897_ok t898_ok t899_ok
private def t900 : ShortTree := PF
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,F,T,T,T] t900 = true := rfl
private def t894 : ShortTree := SN (some h895) t896 t900
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,F,T,T] t894 = true := checkShortTree_node_of h895_ok t896_ok t900_ok
private def t891 : ShortTree := SN (some h892) t893 t894
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,F,T] t891 = true := checkShortTree_node_of h892_ok t893_ok t894_ok
private def t888 : ShortTree := SN (some h889) t890 t891
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,F] t888 = true := checkShortTree_node_of h889_ok t890_ok t891_ok
private def h902 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)]))
private theorem h902_ok : checkHereWit certSigmaS10Tbl st_1473 1 [T,F,F,T,T] h902 = true := rfl
private def t903 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF)
private theorem t903_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,T,F] t903 = true := rfl
private def t904 : ShortTree := PF
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,T,T] t904 = true := rfl
private def t901 : ShortTree := SN (some h902) t903 t904
private theorem t901_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T,T] t901 = true := checkShortTree_node_of h902_ok t903_ok t904_ok
private def t886 : ShortTree := SN (some h887) t888 t901
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F,T] t886 = true := checkShortTree_node_of h887_ok t888_ok t901_ok
private def t883 : ShortTree := SN (some h884) t885 t886
private theorem t883_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,F] t883 = true := checkShortTree_node_of h884_ok t885_ok t886_ok
private def t905 : ShortTree := (PL 6 2)
private theorem t905_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F,T] t905 = true := rfl
private def t881 : ShortTree := SN (some h882) t883 t905
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,F] t881 = true := checkShortTree_node_of h882_ok t883_ok t905_ok
private def t906 : ShortTree := (PL 6 2)
private theorem t906_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T,T] t906 = true := rfl
private def t879 : ShortTree := SN (some h880) t881 t906
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [T] t879 = true := checkShortTree_node_of h880_ok t881_ok t906_ok
private def t877 : ShortTree := SN none t878 t879
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_1473 1 T [] t877 = true := checkShortTree_node_of rfl t878_ok t879_ok
private theorem st_1473_ok : ∃ st mv, certSigmaS10Tbl.get 1473 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1473) (mv := MF 1 T (LD d875) t877) rfl (checkSigmaMove_freeze_of rfl d875_ok t877_ok)

private def sl28 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PL 2 1) (PL 1 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 1474 sl28 = true := rfl

private def st_1477 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1477 : SState := ⟨st_1477.frags, setBit4 st_1477.lmask 1⟩
private def d907_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d907_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1477 A0 0 F 1 d907_tl = true := rfl
private def d908_tl : List DesubTree := [(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d908_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1477 (A0.setP 0 0) 1 T 4 d908_tl = true := rfl
private def d909 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d909_ok : checkDesubTree certSigmaS10Tbl lst_1477 ((A0.setP 0 0).setS 1 3) d909 = true := rfl
private def d908_l3 : List DesubTree := d909 :: d908_tl
private theorem d908_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1477 (A0.setP 0 0) 1 T 3 d908_l3 = true := checkDesubChildren_cons_of d909_ok d908_tl_ok
private def d910 : DesubTree := (DG 2 0)
private theorem d910_ok : checkDesubTree certSigmaS10Tbl lst_1477 ((A0.setP 0 0).setS 1 2) d910 = true := rfl
private def d908_l2 : List DesubTree := d910 :: d908_l3
private theorem d908_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1477 (A0.setP 0 0) 1 T 2 d908_l2 = true := checkDesubChildren_cons_of d910_ok d908_l3_ok
private def d911 : DesubTree := (DG 2 0)
private theorem d911_ok : checkDesubTree certSigmaS10Tbl lst_1477 ((A0.setP 0 0).setS 1 1) d911 = true := rfl
private def d908_l1 : List DesubTree := d911 :: d908_l2
private theorem d908_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1477 (A0.setP 0 0) 1 T 1 d908_l1 = true := checkDesubChildren_cons_of d911_ok d908_l2_ok
private def d912 : DesubTree := (DG 2 0)
private theorem d912_ok : checkDesubTree certSigmaS10Tbl lst_1477 ((A0.setP 0 0).setS 1 0) d912 = true := rfl
private def d908_l0 : List DesubTree := d912 :: d908_l1
private theorem d908_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1477 (A0.setP 0 0) 1 T 0 d908_l0 = true := checkDesubChildren_cons_of d912_ok d908_l1_ok
private def d908 : DesubTree := BS 1 d908_l0
private theorem d908_ok : checkDesubTree certSigmaS10Tbl lst_1477 (A0.setP 0 0) d908 = true := checkDesubTree_branchS_of rfl d908_l0_ok
private def d907_l0 : List DesubTree := d908 :: d907_tl
private theorem d907_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1477 A0 0 F 0 d907_l0 = true := checkDesubChildren_cons_of d908_ok d907_tl_ok
private def d907 : DesubTree := BP 0 d907_l0
private theorem d907_ok : checkDesubTree certSigmaS10Tbl lst_1477 A0 d907 = true := checkDesubTree_branchP_of rfl d907_l0_ok
private def h915 : HereWit := (DF 2)
private theorem h915_ok : checkHereWit certSigmaS10Tbl st_1477 1 [F] h915 = true := rfl
private def t916 : ShortTree := (PL 2 1)
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [F,F] t916 = true := rfl
private def h918 : HereWit := (DF 6)
private theorem h918_ok : checkHereWit certSigmaS10Tbl st_1477 1 [F,T] h918 = true := rfl
private def t919 : ShortTree := (PL 6 2)
private theorem t919_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [F,T,F] t919 = true := rfl
private def h921 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0)]))
private theorem h921_ok : checkHereWit certSigmaS10Tbl st_1477 1 [F,T,T] h921 = true := rfl
private def t922 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0)]))) (SN (some (DF 4)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF)
private theorem t922_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [F,T,T,F] t922 = true := rfl
private def t923 : ShortTree := PF
private theorem t923_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [F,T,T,T] t923 = true := rfl
private def t920 : ShortTree := SN (some h921) t922 t923
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [F,T,T] t920 = true := checkShortTree_node_of h921_ok t922_ok t923_ok
private def t917 : ShortTree := SN (some h918) t919 t920
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [F,T] t917 = true := checkShortTree_node_of h918_ok t919_ok t920_ok
private def t914 : ShortTree := SN (some h915) t916 t917
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [F] t914 = true := checkShortTree_node_of h915_ok t916_ok t917_ok
private def h925 : HereWit := (HS (SW 3756 0 2 0 0 [0,4,1,2,3,6,5,8,7]))
private theorem h925_ok : checkHereWit certSigmaS10Tbl st_1477 1 [T] h925 = true := rfl
private def h927 : HereWit := (DF 4)
private theorem h927_ok : checkHereWit certSigmaS10Tbl st_1477 1 [T,F] h927 = true := rfl
private def h929 : HereWit := (DF 2)
private theorem h929_ok : checkHereWit certSigmaS10Tbl st_1477 1 [T,F,F] h929 = true := rfl
private def t930 : ShortTree := PF
private theorem t930_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F,F,F] t930 = true := rfl
private def h932 : HereWit := (DF 4)
private theorem h932_ok : checkHereWit certSigmaS10Tbl st_1477 1 [T,F,F,T] h932 = true := rfl
private def h934 : HereWit := (DF 2)
private theorem h934_ok : checkHereWit certSigmaS10Tbl st_1477 1 [T,F,F,T,F] h934 = true := rfl
private def t935 : ShortTree := (PL 2 1)
private theorem t935_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F,F,T,F,F] t935 = true := rfl
private def t936 : ShortTree := (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 6 2) (SN (some (HD (BP 0 [(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0)]))) (SL (DF 4)) PF))) PF) PF))
private theorem t936_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F,F,T,F,T] t936 = true := rfl
private def t933 : ShortTree := SN (some h934) t935 t936
private theorem t933_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F,F,T,F] t933 = true := checkShortTree_node_of h934_ok t935_ok t936_ok
private def h938 : HereWit := (HD (BP 0 [(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0)]))
private theorem h938_ok : checkHereWit certSigmaS10Tbl st_1477 1 [T,F,F,T,T] h938 = true := rfl
private def t939 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(DR 4),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 4),(DR 0),(DR 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF)
private theorem t939_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F,F,T,T,F] t939 = true := rfl
private def t940 : ShortTree := PF
private theorem t940_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F,F,T,T,T] t940 = true := rfl
private def t937 : ShortTree := SN (some h938) t939 t940
private theorem t937_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F,F,T,T] t937 = true := checkShortTree_node_of h938_ok t939_ok t940_ok
private def t931 : ShortTree := SN (some h932) t933 t937
private theorem t931_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F,F,T] t931 = true := checkShortTree_node_of h932_ok t933_ok t937_ok
private def t928 : ShortTree := SN (some h929) t930 t931
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F,F] t928 = true := checkShortTree_node_of h929_ok t930_ok t931_ok
private def t941 : ShortTree := (PL 6 2)
private theorem t941_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F,T] t941 = true := rfl
private def t926 : ShortTree := SN (some h927) t928 t941
private theorem t926_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,F] t926 = true := checkShortTree_node_of h927_ok t928_ok t941_ok
private def t942 : ShortTree := (PL 6 2)
private theorem t942_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T,T] t942 = true := rfl
private def t924 : ShortTree := SN (some h925) t926 t942
private theorem t924_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [T] t924 = true := checkShortTree_node_of h925_ok t926_ok t942_ok
private def t913 : ShortTree := SN none t914 t924
private theorem t913_ok : checkShortTree certSigmaS10Tbl st_1477 1 T [] t913 = true := checkShortTree_node_of rfl t914_ok t924_ok
private theorem st_1477_ok : ∃ st mv, certSigmaS10Tbl.get 1477 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1477) (mv := MF 1 T (LD d907) t913) rfl (checkSigmaMove_freeze_of rfl d907_ok t913_ok)

private def sl29 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 1478 sl29 = true := rfl

private def st_1481 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [F] [F,F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F]] [] [F])] 1)
private def lst_1481 : SState := ⟨st_1481.frags, setBit4 st_1481.lmask 2⟩
private def d943_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 2 [(DL 6),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DG 7 1)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 7 0),(DL 0),(DG 7 0),(DG 7 0),(DL 0),(DG 7 0),(DG 7 0),(DG 7 0)]),(DR 6),(DR 6)]
private theorem d943_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1481 A0 2 F 1 d943_tl = true := rfl
private def d944_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DG 7 1)]),(DR 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DG 7 1)])]),(DG 7 0),(DL 0),(DG 7 0),(DG 7 0),(DG 7 0)]
private theorem d944_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1481 (A0.setP 2 0) 0 T 4 d944_tl = true := rfl
private def d945 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DG 7 1)]),(DR 0),(DR 0),(BS 2 [(DL 6),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DL 6),(DG 7 1),(DG 7 1),(DG 7 1)])])
private theorem d945_ok : checkDesubTree certSigmaS10Tbl lst_1481 ((A0.setP 2 0).setS 0 3) d945 = true := rfl
private def d944_l3 : List DesubTree := d945 :: d944_tl
private theorem d944_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1481 (A0.setP 2 0) 0 T 3 d944_l3 = true := checkDesubChildren_cons_of d945_ok d944_tl_ok
private def d946 : DesubTree := (DG 7 0)
private theorem d946_ok : checkDesubTree certSigmaS10Tbl lst_1481 ((A0.setP 2 0).setS 0 2) d946 = true := rfl
private def d944_l2 : List DesubTree := d946 :: d944_l3
private theorem d944_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1481 (A0.setP 2 0) 0 T 2 d944_l2 = true := checkDesubChildren_cons_of d946_ok d944_l3_ok
private def d947 : DesubTree := (DL 0)
private theorem d947_ok : checkDesubTree certSigmaS10Tbl lst_1481 ((A0.setP 2 0).setS 0 1) d947 = true := rfl
private def d944_l1 : List DesubTree := d947 :: d944_l2
private theorem d944_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1481 (A0.setP 2 0) 0 T 1 d944_l1 = true := checkDesubChildren_cons_of d947_ok d944_l2_ok
private def d948 : DesubTree := (DL 0)
private theorem d948_ok : checkDesubTree certSigmaS10Tbl lst_1481 ((A0.setP 2 0).setS 0 0) d948 = true := rfl
private def d944_l0 : List DesubTree := d948 :: d944_l1
private theorem d944_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1481 (A0.setP 2 0) 0 T 0 d944_l0 = true := checkDesubChildren_cons_of d948_ok d944_l1_ok
private def d944 : DesubTree := BS 0 d944_l0
private theorem d944_ok : checkDesubTree certSigmaS10Tbl lst_1481 (A0.setP 2 0) d944 = true := checkDesubTree_branchS_of rfl d944_l0_ok
private def d943_l0 : List DesubTree := d944 :: d943_tl
private theorem d943_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1481 A0 2 F 0 d943_l0 = true := checkDesubChildren_cons_of d944_ok d943_tl_ok
private def d943 : DesubTree := BP 2 d943_l0
private theorem d943_ok : checkDesubTree certSigmaS10Tbl lst_1481 A0 d943 = true := checkDesubTree_branchP_of rfl d943_l0_ok
private def t950 : ShortTree := (PL 9 1)
private theorem t950_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [F] t950 = true := rfl
private def h952 : HereWit := (HS (SW 2351 0 1 0 0 [0,6,1,2,3,7,4,5]))
private theorem h952_ok : checkHereWit certSigmaS10Tbl st_1481 2 [T] h952 = true := rfl
private def h954 : HereWit := (DF 6)
private theorem h954_ok : checkHereWit certSigmaS10Tbl st_1481 2 [T,F] h954 = true := rfl
private def h956 : HereWit := (DF 5)
private theorem h956_ok : checkHereWit certSigmaS10Tbl st_1481 2 [T,F,F] h956 = true := rfl
private def t957 : ShortTree := PF
private theorem t957_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [T,F,F,F] t957 = true := rfl
private def h959 : HereWit := (DF 6)
private theorem h959_ok : checkHereWit certSigmaS10Tbl st_1481 2 [T,F,F,T] h959 = true := rfl
private def t960 : ShortTree := (SN (some (DF 6)) (PL 6 0) (SN (some (DF 5)) PF (SN (some (DF 9)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 1) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6)]))) (SL (DF 6)) PF))) PF) PF)))
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [T,F,F,T,F] t960 = true := rfl
private def t961 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(DR 0),(DR 6),(DR 0),(DR 0),(DR 6)]))) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 9)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SL (DF 5)) (PL 6 0))) PF) PF)) PF) PF)
private theorem t961_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [T,F,F,T,T] t961 = true := rfl
private def t958 : ShortTree := SN (some h959) t960 t961
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [T,F,F,T] t958 = true := checkShortTree_node_of h959_ok t960_ok t961_ok
private def t955 : ShortTree := SN (some h956) t957 t958
private theorem t955_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [T,F,F] t955 = true := checkShortTree_node_of h956_ok t957_ok t958_ok
private def t962 : ShortTree := (PL 5 1)
private theorem t962_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [T,F,T] t962 = true := rfl
private def t953 : ShortTree := SN (some h954) t955 t962
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [T,F] t953 = true := checkShortTree_node_of h954_ok t955_ok t962_ok
private def t963 : ShortTree := (PL 5 1)
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [T,T] t963 = true := rfl
private def t951 : ShortTree := SN (some h952) t953 t963
private theorem t951_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [T] t951 = true := checkShortTree_node_of h952_ok t953_ok t963_ok
private def t949 : ShortTree := SN none t950 t951
private theorem t949_ok : checkShortTree certSigmaS10Tbl st_1481 2 T [] t949 = true := checkShortTree_node_of rfl t950_ok t951_ok
private theorem st_1481_ok : ∃ st mv, certSigmaS10Tbl.get 1481 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1481) (mv := MF 2 T (LD d943) t949) rfl (checkSigmaMove_freeze_of rfl d943_ok t949_ok)

private def st_1482 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [F] [T,F]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T])] 0)
private def t964 : ShortTree := (SN none (PL 1 1) (SN (some (HS (SW 2352 1 0 0 0 [1,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 1)) (PL 2 1))) (PL 2 1)) (PL 2 1)))
private theorem t964_ok : checkShortTree certSigmaS10Tbl st_1482 0 T [] t964 = true := rfl
private theorem st_1482_ok : ∃ st mv, certSigmaS10Tbl.get 1482 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1482) (mv := MF 0 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) t964) rfl (checkSigmaMove_freeze_of rfl rfl t964_ok)

private def sl30 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 1483 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 1484 sl31 = true := rfl

theorem sigmaS10P15_ok :
    ∀ i, 1394 ≤ i → i < 1485 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1437
  · 
    by_cases h1 : i < 1418
    · 
      by_cases h2 : i < 1403
      · 
        by_cases h3 : i < 1399
        · 
          by_cases h4 : i < 1397
          · 
            by_cases h5 : i < 1395
            · exact (by omega : 1394 = i) ▸ st_1394_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1397; omega)
          · 
            by_cases h6 : i < 1398
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1398; omega)
            · exact (by omega : 1398 = i) ▸ st_1398_ok
        · 
          by_cases h7 : i < 1401
          · 
            by_cases h8 : i < 1400
            · exact (by omega : 1399 = i) ▸ st_1399_ok
            · exact (by omega : 1400 = i) ▸ st_1400_ok
          · 
            by_cases h9 : i < 1402
            · exact (by omega : 1401 = i) ▸ st_1401_ok
            · exact (by omega : 1402 = i) ▸ st_1402_ok
      · 
        by_cases h10 : i < 1409
        · 
          by_cases h11 : i < 1405
          · 
            by_cases h12 : i < 1404
            · exact (by omega : 1403 = i) ▸ st_1403_ok
            · exact (by omega : 1404 = i) ▸ st_1404_ok
          · 
            by_cases h13 : i < 1408
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1408; omega)
            · exact (by omega : 1408 = i) ▸ st_1408_ok
        · 
          by_cases h14 : i < 1413
          · 
            by_cases h15 : i < 1412
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1412; omega)
            · exact (by omega : 1412 = i) ▸ st_1412_ok
          · 
            by_cases h16 : i < 1414
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1414; omega)
            · 
              by_cases h17 : i < 1416
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1416; omega)
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1418; omega)
    · 
      by_cases h18 : i < 1427
      · 
        by_cases h19 : i < 1422
        · 
          by_cases h20 : i < 1420
          · 
            by_cases h21 : i < 1419
            · exact (by omega : 1418 = i) ▸ st_1418_ok
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1420; omega)
          · 
            by_cases h22 : i < 1421
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1421; omega)
            · exact (by omega : 1421 = i) ▸ st_1421_ok
        · 
          by_cases h23 : i < 1425
          · 
            by_cases h24 : i < 1424
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1424; omega)
            · exact (by omega : 1424 = i) ▸ st_1424_ok
          · 
            by_cases h25 : i < 1426
            · exact (by omega : 1425 = i) ▸ st_1425_ok
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1427; omega)
      · 
        by_cases h26 : i < 1431
        · 
          by_cases h27 : i < 1429
          · 
            by_cases h28 : i < 1428
            · exact (by omega : 1427 = i) ▸ st_1427_ok
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1429; omega)
          · 
            by_cases h29 : i < 1430
            · exact (by omega : 1429 = i) ▸ st_1429_ok
            · exact (by omega : 1430 = i) ▸ st_1430_ok
        · 
          by_cases h30 : i < 1433
          · 
            by_cases h31 : i < 1432
            · exact (by omega : 1431 = i) ▸ st_1431_ok
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1433; omega)
          · 
            by_cases h32 : i < 1434
            · exact (by omega : 1433 = i) ▸ st_1433_ok
            · 
              by_cases h33 : i < 1435
              · exact (by omega : 1434 = i) ▸ st_1434_ok
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1437; omega)
  · 
    by_cases h34 : i < 1458
    · 
      by_cases h35 : i < 1448
      · 
        by_cases h36 : i < 1443
        · 
          by_cases h37 : i < 1439
          · 
            by_cases h38 : i < 1438
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1438; omega)
            · exact (by omega : 1438 = i) ▸ st_1438_ok
          · 
            by_cases h39 : i < 1441
            · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1441; omega)
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1443; omega)
        · 
          by_cases h40 : i < 1445
          · 
            by_cases h41 : i < 1444
            · exact (by omega : 1443 = i) ▸ st_1443_ok
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1445; omega)
          · 
            by_cases h42 : i < 1446
            · exact (by omega : 1445 = i) ▸ st_1445_ok
            · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1448; omega)
      · 
        by_cases h43 : i < 1453
        · 
          by_cases h44 : i < 1451
          · 
            by_cases h45 : i < 1449
            · exact (by omega : 1448 = i) ▸ st_1448_ok
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1451; omega)
          · 
            by_cases h46 : i < 1452
            · exact (by omega : 1451 = i) ▸ st_1451_ok
            · exact (by omega : 1452 = i) ▸ st_1452_ok
        · 
          by_cases h47 : i < 1455
          · 
            by_cases h48 : i < 1454
            · exact (by omega : 1453 = i) ▸ st_1453_ok
            · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1455; omega)
          · 
            by_cases h49 : i < 1456
            · exact (by omega : 1455 = i) ▸ st_1455_ok
            · 
              by_cases h50 : i < 1457
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1457; omega)
              · exact (by omega : 1457 = i) ▸ st_1457_ok
    · 
      by_cases h51 : i < 1469
      · 
        by_cases h52 : i < 1462
        · 
          by_cases h53 : i < 1460
          · 
            by_cases h54 : i < 1459
            · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1459; omega)
            · exact (by omega : 1459 = i) ▸ st_1459_ok
          · 
            by_cases h55 : i < 1461
            · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1461; omega)
            · exact (by omega : 1461 = i) ▸ st_1461_ok
        · 
          by_cases h56 : i < 1465
          · 
            by_cases h57 : i < 1464
            · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1464; omega)
            · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1465; omega)
          · 
            by_cases h58 : i < 1466
            · exact (by omega : 1465 = i) ▸ st_1465_ok
            · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1469; omega)
      · 
        by_cases h59 : i < 1478
        · 
          by_cases h60 : i < 1474
          · 
            by_cases h61 : i < 1473
            · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1473; omega)
            · exact (by omega : 1473 = i) ▸ st_1473_ok
          · 
            by_cases h62 : i < 1477
            · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1477; omega)
            · exact (by omega : 1477 = i) ▸ st_1477_ok
        · 
          by_cases h63 : i < 1482
          · 
            by_cases h64 : i < 1481
            · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 1481; omega)
            · exact (by omega : 1481 = i) ▸ st_1481_ok
          · 
            by_cases h65 : i < 1483
            · exact (by omega : 1482 = i) ▸ st_1482_ok
            · 
              by_cases h66 : i < 1484
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 1484; omega)
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 1485; omega)

end SigmaS10P15

end XYXAvoid
