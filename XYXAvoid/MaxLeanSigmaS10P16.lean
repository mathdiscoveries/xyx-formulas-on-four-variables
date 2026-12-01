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
# Pure-Kernel `W_sigma` Verification Part 16 for `S10` (states 1485..1548)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P16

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

private def st_1485 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1485 : SState := ⟨st_1485.frags, setBit4 st_1485.lmask 1⟩
private def d0_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1485 A0 0 F 1 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DG 2 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 1 [(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1485 (A0.setP 0 0) 1 T 4 d1_tl = true := rfl
private def d2 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(BP 1 [(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])
private theorem d2_ok : checkDesubTree certSigmaS10Tbl lst_1485 ((A0.setP 0 0).setS 1 3) d2 = true := rfl
private def d1_l3 : List DesubTree := d2 :: d1_tl
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1485 (A0.setP 0 0) 1 T 3 d1_l3 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DG 2 0)
private theorem d3_ok : checkDesubTree certSigmaS10Tbl lst_1485 ((A0.setP 0 0).setS 1 2) d3 = true := rfl
private def d1_l2 : List DesubTree := d3 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1485 (A0.setP 0 0) 1 T 2 d1_l2 = true := checkDesubChildren_cons_of d3_ok d1_l3_ok
private def d4 : DesubTree := (DG 2 0)
private theorem d4_ok : checkDesubTree certSigmaS10Tbl lst_1485 ((A0.setP 0 0).setS 1 1) d4 = true := rfl
private def d1_l1 : List DesubTree := d4 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1485 (A0.setP 0 0) 1 T 1 d1_l1 = true := checkDesubChildren_cons_of d4_ok d1_l2_ok
private def d5 : DesubTree := (DG 2 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl lst_1485 ((A0.setP 0 0).setS 1 0) d5 = true := rfl
private def d1_l0 : List DesubTree := d5 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1485 (A0.setP 0 0) 1 T 0 d1_l0 = true := checkDesubChildren_cons_of d5_ok d1_l1_ok
private def d1 : DesubTree := BS 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl lst_1485 (A0.setP 0 0) d1 = true := checkDesubTree_branchS_of rfl d1_l0_ok
private def d0_l0 : List DesubTree := d1 :: d0_tl
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1485 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl lst_1485 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private def h8 : HereWit := (DF 2)
private theorem h8_ok : checkHereWit certSigmaS10Tbl st_1485 1 [F] h8 = true := rfl
private def t9 : ShortTree := (PL 2 1)
private theorem t9_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [F,F] t9 = true := rfl
private def h11 : HereWit := (DF 5)
private theorem h11_ok : checkHereWit certSigmaS10Tbl st_1485 1 [F,T] h11 = true := rfl
private def t12 : ShortTree := (PL 5 2)
private theorem t12_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [F,T,F] t12 = true := rfl
private def h14 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 0)]))
private theorem h14_ok : checkHereWit certSigmaS10Tbl st_1485 1 [F,T,T] h14 = true := rfl
private def t15 : ShortTree := (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 0)]))) (SN (some (DF 3)) (PL 5 2) (PL 2 1)) (PL 2 1))) PF)
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [F,T,T,F] t15 = true := rfl
private def t16 : ShortTree := PF
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [F,T,T,T] t16 = true := rfl
private def t13 : ShortTree := SN (some h14) t15 t16
private theorem t13_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [F,T,T] t13 = true := checkShortTree_node_of h14_ok t15_ok t16_ok
private def t10 : ShortTree := SN (some h11) t12 t13
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [F,T] t10 = true := checkShortTree_node_of h11_ok t12_ok t13_ok
private def t7 : ShortTree := SN (some h8) t9 t10
private theorem t7_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [F] t7 = true := checkShortTree_node_of h8_ok t9_ok t10_ok
private def h18 : HereWit := (HS (SW 3757 0 2 0 0 [0,3,1,2,5,4,6,8,7]))
private theorem h18_ok : checkHereWit certSigmaS10Tbl st_1485 1 [T] h18 = true := rfl
private def h20 : HereWit := (DF 3)
private theorem h20_ok : checkHereWit certSigmaS10Tbl st_1485 1 [T,F] h20 = true := rfl
private def h22 : HereWit := (DF 2)
private theorem h22_ok : checkHereWit certSigmaS10Tbl st_1485 1 [T,F,F] h22 = true := rfl
private def t23 : ShortTree := PF
private theorem t23_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F,F,F] t23 = true := rfl
private def h25 : HereWit := (DF 3)
private theorem h25_ok : checkHereWit certSigmaS10Tbl st_1485 1 [T,F,F,T] h25 = true := rfl
private def h27 : HereWit := (DF 2)
private theorem h27_ok : checkHereWit certSigmaS10Tbl st_1485 1 [T,F,F,T,F] h27 = true := rfl
private def t28 : ShortTree := (PL 2 1)
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F,F,T,F,F] t28 = true := rfl
private def t29 : ShortTree := (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(DR 3),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 0)]))) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PL 5 2) (SN (some (HD (BP 0 [(DR 3),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 0)]))) (SL (DF 3)) PF))) PF) PF))
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F,F,T,F,T] t29 = true := rfl
private def t26 : ShortTree := SN (some h27) t28 t29
private theorem t26_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F,F,T,F] t26 = true := checkShortTree_node_of h27_ok t28_ok t29_ok
private def h31 : HereWit := (HD (BP 0 [(DR 3),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 0)]))
private theorem h31_ok : checkHereWit certSigmaS10Tbl st_1485 1 [T,F,F,T,T] h31 = true := rfl
private def t32 : ShortTree := (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(DR 3),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 3),(DR 0),(DR 0)]))) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF)
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F,F,T,T,F] t32 = true := rfl
private def t33 : ShortTree := PF
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F,F,T,T,T] t33 = true := rfl
private def t30 : ShortTree := SN (some h31) t32 t33
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F,F,T,T] t30 = true := checkShortTree_node_of h31_ok t32_ok t33_ok
private def t24 : ShortTree := SN (some h25) t26 t30
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F,F,T] t24 = true := checkShortTree_node_of h25_ok t26_ok t30_ok
private def t21 : ShortTree := SN (some h22) t23 t24
private theorem t21_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F,F] t21 = true := checkShortTree_node_of h22_ok t23_ok t24_ok
private def t34 : ShortTree := (PL 5 2)
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F,T] t34 = true := rfl
private def t19 : ShortTree := SN (some h20) t21 t34
private theorem t19_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,F] t19 = true := checkShortTree_node_of h20_ok t21_ok t34_ok
private def t35 : ShortTree := (PL 5 2)
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T,T] t35 = true := rfl
private def t17 : ShortTree := SN (some h18) t19 t35
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [T] t17 = true := checkShortTree_node_of h18_ok t19_ok t35_ok
private def t6 : ShortTree := SN none t7 t17
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_1485 1 T [] t6 = true := checkShortTree_node_of rfl t7_ok t17_ok
private theorem st_1485_ok : ∃ st mv, certSigmaS10Tbl.get 1485 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1485) (mv := MF 1 T (LD d0) t6) rfl (checkSigmaMove_freeze_of rfl d0_ok t6_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 1486 sl0 = true := rfl

private def st_1489 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F] [F,F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def lst_1489 : SState := ⟨st_1489.frags, setBit4 st_1489.lmask 1⟩
private def d36_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 2 1),(DL 0),(DG 2 1),(DG 2 1),(DL 0),(DG 2 1),(DG 2 1),(DG 2 1)]),(DR 4),(DR 4)]
private theorem d36_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1489 A0 1 F 1 d36_tl = true := rfl
private def d37_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 2 1),(DL 0),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d37_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1489 (A0.setP 1 0) 0 T 4 d37_tl = true := rfl
private def d38 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d38_ok : checkDesubTree certSigmaS10Tbl lst_1489 ((A0.setP 1 0).setS 0 3) d38 = true := rfl
private def d37_l3 : List DesubTree := d38 :: d37_tl
private theorem d37_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1489 (A0.setP 1 0) 0 T 3 d37_l3 = true := checkDesubChildren_cons_of d38_ok d37_tl_ok
private def d39 : DesubTree := (DG 2 1)
private theorem d39_ok : checkDesubTree certSigmaS10Tbl lst_1489 ((A0.setP 1 0).setS 0 2) d39 = true := rfl
private def d37_l2 : List DesubTree := d39 :: d37_l3
private theorem d37_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1489 (A0.setP 1 0) 0 T 2 d37_l2 = true := checkDesubChildren_cons_of d39_ok d37_l3_ok
private def d40 : DesubTree := (DL 0)
private theorem d40_ok : checkDesubTree certSigmaS10Tbl lst_1489 ((A0.setP 1 0).setS 0 1) d40 = true := rfl
private def d37_l1 : List DesubTree := d40 :: d37_l2
private theorem d37_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1489 (A0.setP 1 0) 0 T 1 d37_l1 = true := checkDesubChildren_cons_of d40_ok d37_l2_ok
private def d41 : DesubTree := (DL 0)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl lst_1489 ((A0.setP 1 0).setS 0 0) d41 = true := rfl
private def d37_l0 : List DesubTree := d41 :: d37_l1
private theorem d37_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1489 (A0.setP 1 0) 0 T 0 d37_l0 = true := checkDesubChildren_cons_of d41_ok d37_l1_ok
private def d37 : DesubTree := BS 0 d37_l0
private theorem d37_ok : checkDesubTree certSigmaS10Tbl lst_1489 (A0.setP 1 0) d37 = true := checkDesubTree_branchS_of rfl d37_l0_ok
private def d36_l0 : List DesubTree := d37 :: d36_tl
private theorem d36_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1489 A0 1 F 0 d36_l0 = true := checkDesubChildren_cons_of d37_ok d36_tl_ok
private def d36 : DesubTree := BP 1 d36_l0
private theorem d36_ok : checkDesubTree certSigmaS10Tbl lst_1489 A0 d36 = true := checkDesubTree_branchP_of rfl d36_l0_ok
private def t43 : ShortTree := (PL 5 1)
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [F] t43 = true := rfl
private def h45 : HereWit := (HS (SW 3749 2 0 0 0 [5,4,7,6,0,3,1,2]))
private theorem h45_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T] h45 = true := rfl
private def h47 : HereWit := (DF 4)
private theorem h47_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F] h47 = true := rfl
private def h49 : HereWit := (DF 2)
private theorem h49_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F,F] h49 = true := rfl
private def t50 : ShortTree := PF
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,F] t50 = true := rfl
private def h52 : HereWit := (DF 4)
private theorem h52_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F,F,T] h52 = true := rfl
private def h54 : HereWit := (DF 4)
private theorem h54_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F,F,T,F] h54 = true := rfl
private def t55 : ShortTree := (PL 4 0)
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,F] t55 = true := rfl
private def h57 : HereWit := (DF 2)
private theorem h57_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F,F,T,F,T] h57 = true := rfl
private def t58 : ShortTree := PF
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,F] t58 = true := rfl
private def h60 : HereWit := (DF 5)
private theorem h60_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F,F,T,F,T,T] h60 = true := rfl
private def h62 : HereWit := (DF 4)
private theorem h62_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F,F,T,F,T,T,F] h62 = true := rfl
private def h64 : HereWit := (DF 2)
private theorem h64_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F,F,T,F,T,T,F,F] h64 = true := rfl
private def t65 : ShortTree := PF
private theorem t65_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T,F,F,F] t65 = true := rfl
private def h67 : HereWit := (DF 2)
private theorem h67_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F,F,T,F,T,T,F,F,T] h67 = true := rfl
private def t68 : ShortTree := (PL 2 1)
private theorem t68_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T,F,F,T,F] t68 = true := rfl
private def h70_st : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [T])] 1)
private def d71_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d71_tl_ok : checkDesubChildren certSigmaS10Tbl h70_st A0 0 F 3 d71_tl = true := rfl
private def d72 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d72_ok : checkDesubTree certSigmaS10Tbl h70_st (A0.setP 0 2) d72 = true := rfl
private def d71_l2 : List DesubTree := d72 :: d71_tl
private theorem d71_l2_ok : checkDesubChildren certSigmaS10Tbl h70_st A0 0 F 2 d71_l2 = true := checkDesubChildren_cons_of d72_ok d71_tl_ok
private def d73 : DesubTree := (DR 0)
private theorem d73_ok : checkDesubTree certSigmaS10Tbl h70_st (A0.setP 0 1) d73 = true := rfl
private def d71_l1 : List DesubTree := d73 :: d71_l2
private theorem d71_l1_ok : checkDesubChildren certSigmaS10Tbl h70_st A0 0 F 1 d71_l1 = true := checkDesubChildren_cons_of d73_ok d71_l2_ok
private def d74 : DesubTree := (DR 0)
private theorem d74_ok : checkDesubTree certSigmaS10Tbl h70_st (A0.setP 0 0) d74 = true := rfl
private def d71_l0 : List DesubTree := d74 :: d71_l1
private theorem d71_l0_ok : checkDesubChildren certSigmaS10Tbl h70_st A0 0 F 0 d71_l0 = true := checkDesubChildren_cons_of d74_ok d71_l1_ok
private def d71 : DesubTree := BP 0 d71_l0
private theorem d71_ok : checkDesubTree certSigmaS10Tbl h70_st A0 d71 = true := checkDesubTree_branchP_of rfl d71_l0_ok
private def h70 : HereWit := HD d71
private theorem h70_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F,F,T,F,T,T,F,F,T,T] h70 = true := checkHereWit_deadDesub_of (st' := h70_st) rfl d71_ok
private def t75 : ShortTree := (SL (DF 4))
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T,F,F,T,T,F] t75 = true := rfl
private def t76 : ShortTree := PF
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T,F,F,T,T,T] t76 = true := rfl
private def t69 : ShortTree := SN (some h70) t75 t76
private theorem t69_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T,F,F,T,T] t69 = true := checkShortTree_node_of h70_ok t75_ok t76_ok
private def t66 : ShortTree := SN (some h67) t68 t69
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T,F,F,T] t66 = true := checkShortTree_node_of h67_ok t68_ok t69_ok
private def t63 : ShortTree := SN (some h64) t65 t66
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T,F,F] t63 = true := checkShortTree_node_of h64_ok t65_ok t66_ok
private def t77 : ShortTree := PF
private theorem t77_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T,F,T] t77 = true := rfl
private def t61 : ShortTree := SN (some h62) t63 t77
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T,F] t61 = true := checkShortTree_node_of h62_ok t63_ok t77_ok
private def t78 : ShortTree := PF
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T,T] t78 = true := rfl
private def t59 : ShortTree := SN (some h60) t61 t78
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T,T] t59 = true := checkShortTree_node_of h60_ok t61_ok t78_ok
private def t56 : ShortTree := SN (some h57) t58 t59
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F,T] t56 = true := checkShortTree_node_of h57_ok t58_ok t59_ok
private def t53 : ShortTree := SN (some h54) t55 t56
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,F] t53 = true := checkShortTree_node_of h54_ok t55_ok t56_ok
private def h80_st : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F] [T,T,F,F,T,T,F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F]] [] [T])] 1)
private def d81_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d81_tl_ok : checkDesubChildren certSigmaS10Tbl h80_st A0 0 F 3 d81_tl = true := rfl
private def d82 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d82_ok : checkDesubTree certSigmaS10Tbl h80_st (A0.setP 0 2) d82 = true := rfl
private def d81_l2 : List DesubTree := d82 :: d81_tl
private theorem d81_l2_ok : checkDesubChildren certSigmaS10Tbl h80_st A0 0 F 2 d81_l2 = true := checkDesubChildren_cons_of d82_ok d81_tl_ok
private def d83 : DesubTree := (DR 0)
private theorem d83_ok : checkDesubTree certSigmaS10Tbl h80_st (A0.setP 0 1) d83 = true := rfl
private def d81_l1 : List DesubTree := d83 :: d81_l2
private theorem d81_l1_ok : checkDesubChildren certSigmaS10Tbl h80_st A0 0 F 1 d81_l1 = true := checkDesubChildren_cons_of d83_ok d81_l2_ok
private def d84 : DesubTree := (DR 0)
private theorem d84_ok : checkDesubTree certSigmaS10Tbl h80_st (A0.setP 0 0) d84 = true := rfl
private def d81_l0 : List DesubTree := d84 :: d81_l1
private theorem d81_l0_ok : checkDesubChildren certSigmaS10Tbl h80_st A0 0 F 0 d81_l0 = true := checkDesubChildren_cons_of d84_ok d81_l1_ok
private def d81 : DesubTree := BP 0 d81_l0
private theorem d81_ok : checkDesubTree certSigmaS10Tbl h80_st A0 d81 = true := checkDesubTree_branchP_of rfl d81_l0_ok
private def h80 : HereWit := HD d81
private theorem h80_ok : checkHereWit certSigmaS10Tbl st_1489 1 [T,F,F,T,T] h80 = true := checkHereWit_deadDesub_of (st' := h80_st) rfl d81_ok
private def t85 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF)) PF)
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,T,F] t85 = true := rfl
private def t86 : ShortTree := PF
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,T,T] t86 = true := rfl
private def t79 : ShortTree := SN (some h80) t85 t86
private theorem t79_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T,T] t79 = true := checkShortTree_node_of h80_ok t85_ok t86_ok
private def t51 : ShortTree := SN (some h52) t53 t79
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F,T] t51 = true := checkShortTree_node_of h52_ok t53_ok t79_ok
private def t48 : ShortTree := SN (some h49) t50 t51
private theorem t48_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,F] t48 = true := checkShortTree_node_of h49_ok t50_ok t51_ok
private def t87 : ShortTree := (PL 2 1)
private theorem t87_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F,T] t87 = true := rfl
private def t46 : ShortTree := SN (some h47) t48 t87
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,F] t46 = true := checkShortTree_node_of h47_ok t48_ok t87_ok
private def t88 : ShortTree := (PL 2 1)
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T,T] t88 = true := rfl
private def t44 : ShortTree := SN (some h45) t46 t88
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [T] t44 = true := checkShortTree_node_of h45_ok t46_ok t88_ok
private def t42 : ShortTree := SN none t43 t44
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_1489 1 T [] t42 = true := checkShortTree_node_of rfl t43_ok t44_ok
private theorem st_1489_ok : ∃ st mv, certSigmaS10Tbl.get 1489 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1489) (mv := MF 1 T (LD d36) t42) rfl (checkSigmaMove_freeze_of rfl d36_ok t42_ok)

private def st_1490 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [F] [T,F]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T])] 0)
private def t90 : ShortTree := (PL 7 1)
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [F] t90 = true := rfl
private def h92 : HereWit := (DF 5)
private theorem h92_ok : checkHereWit certSigmaS10Tbl st_1490 1 [T] h92 = true := rfl
private def h94 : HereWit := (DF 4)
private theorem h94_ok : checkHereWit certSigmaS10Tbl st_1490 1 [T,F] h94 = true := rfl
private def h96 : HereWit := (HS (SW 2354 0 0 0 0 [0,1,4,2,3]))
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_1490 1 [T,F,F] h96 = true := rfl
private def t97 : ShortTree := PF
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [T,F,F,F] t97 = true := rfl
private def h99 : HereWit := (DF 5)
private theorem h99_ok : checkHereWit certSigmaS10Tbl st_1490 1 [T,F,F,T] h99 = true := rfl
private def t100 : ShortTree := (SN (some (DF 4)) (PL 3 1) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [T,F,F,T,F] t100 = true := rfl
private def t101 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2355 0 0 0 0 [0,1,4,2,3]))) PF (SN (some (DF 3)) (SL (DF 4)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [T,F,F,T,T] t101 = true := rfl
private def t98 : ShortTree := SN (some h99) t100 t101
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [T,F,F,T] t98 = true := checkShortTree_node_of h99_ok t100_ok t101_ok
private def t95 : ShortTree := SN (some h96) t97 t98
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [T,F,F] t95 = true := checkShortTree_node_of h96_ok t97_ok t98_ok
private def t102 : ShortTree := (PL 5 0)
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [T,F,T] t102 = true := rfl
private def t93 : ShortTree := SN (some h94) t95 t102
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [T,F] t93 = true := checkShortTree_node_of h94_ok t95_ok t102_ok
private def t103 : ShortTree := (PL 5 0)
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [T,T] t103 = true := rfl
private def t91 : ShortTree := SN (some h92) t93 t103
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [T] t91 = true := checkShortTree_node_of h92_ok t93_ok t103_ok
private def t89 : ShortTree := SN none t90 t91
private theorem t89_ok : checkShortTree certSigmaS10Tbl st_1490 1 T [] t89 = true := checkShortTree_node_of rfl t90_ok t91_ok
private theorem st_1490_ok : ∃ st mv, certSigmaS10Tbl.get 1490 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1490) (mv := MF 1 T (LS (SW 2353 1 0 0 0 [4,5,7,6,0,1,3,2])) t89) rfl (checkSigmaMove_freeze_of rfl rfl t89_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 2 1) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 1491 sl1 = true := rfl

private def st_1493 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1493 : SState := ⟨st_1493.frags, setBit4 st_1493.lmask 2⟩
private def d104_tl : List DesubTree := [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d104_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1493 A0 0 F 6 d104_tl = true := rfl
private def d105 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d105_ok : checkDesubTree certSigmaS10Tbl lst_1493 (A0.setP 0 5) d105 = true := rfl
private def d104_l5 : List DesubTree := d105 :: d104_tl
private theorem d104_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1493 A0 0 F 5 d104_l5 = true := checkDesubChildren_cons_of d105_ok d104_tl_ok
private def d106 : DesubTree := (DR 0)
private theorem d106_ok : checkDesubTree certSigmaS10Tbl lst_1493 (A0.setP 0 4) d106 = true := rfl
private def d104_l4 : List DesubTree := d106 :: d104_l5
private theorem d104_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1493 A0 0 F 4 d104_l4 = true := checkDesubChildren_cons_of d106_ok d104_l5_ok
private def d107 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d107_ok : checkDesubTree certSigmaS10Tbl lst_1493 (A0.setP 0 3) d107 = true := rfl
private def d104_l3 : List DesubTree := d107 :: d104_l4
private theorem d104_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1493 A0 0 F 3 d104_l3 = true := checkDesubChildren_cons_of d107_ok d104_l4_ok
private def d108 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0)])
private theorem d108_ok : checkDesubTree certSigmaS10Tbl lst_1493 (A0.setP 0 2) d108 = true := rfl
private def d104_l2 : List DesubTree := d108 :: d104_l3
private theorem d104_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1493 A0 0 F 2 d104_l2 = true := checkDesubChildren_cons_of d108_ok d104_l3_ok
private def d109 : DesubTree := (DR 0)
private theorem d109_ok : checkDesubTree certSigmaS10Tbl lst_1493 (A0.setP 0 1) d109 = true := rfl
private def d104_l1 : List DesubTree := d109 :: d104_l2
private theorem d104_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1493 A0 0 F 1 d104_l1 = true := checkDesubChildren_cons_of d109_ok d104_l2_ok
private def d110 : DesubTree := (DR 0)
private theorem d110_ok : checkDesubTree certSigmaS10Tbl lst_1493 (A0.setP 0 0) d110 = true := rfl
private def d104_l0 : List DesubTree := d110 :: d104_l1
private theorem d104_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1493 A0 0 F 0 d104_l0 = true := checkDesubChildren_cons_of d110_ok d104_l1_ok
private def d104 : DesubTree := BP 0 d104_l0
private theorem d104_ok : checkDesubTree certSigmaS10Tbl lst_1493 A0 d104 = true := checkDesubTree_branchP_of rfl d104_l0_ok
private def h113 : HereWit := (HS (SW 3745 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h113_ok : checkHereWit certSigmaS10Tbl st_1493 2 [F] h113 = true := rfl
private def t114 : ShortTree := (PL 6 1)
private theorem t114_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F,F] t114 = true := rfl
private def h116_st : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T,T]] [] [F]),(SF [1] [] [F,T,T] [F,F,T,T])] 1)
private def d117_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d117_tl_ok : checkDesubChildren certSigmaS10Tbl h116_st A0 0 F 3 d117_tl = true := rfl
private def d118 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)])
private theorem d118_ok : checkDesubTree certSigmaS10Tbl h116_st (A0.setP 0 2) d118 = true := rfl
private def d117_l2 : List DesubTree := d118 :: d117_tl
private theorem d117_l2_ok : checkDesubChildren certSigmaS10Tbl h116_st A0 0 F 2 d117_l2 = true := checkDesubChildren_cons_of d118_ok d117_tl_ok
private def d119 : DesubTree := (DR 0)
private theorem d119_ok : checkDesubTree certSigmaS10Tbl h116_st (A0.setP 0 1) d119 = true := rfl
private def d117_l1 : List DesubTree := d119 :: d117_l2
private theorem d117_l1_ok : checkDesubChildren certSigmaS10Tbl h116_st A0 0 F 1 d117_l1 = true := checkDesubChildren_cons_of d119_ok d117_l2_ok
private def d120 : DesubTree := (DR 0)
private theorem d120_ok : checkDesubTree certSigmaS10Tbl h116_st (A0.setP 0 0) d120 = true := rfl
private def d117_l0 : List DesubTree := d120 :: d117_l1
private theorem d117_l0_ok : checkDesubChildren certSigmaS10Tbl h116_st A0 0 F 0 d117_l0 = true := checkDesubChildren_cons_of d120_ok d117_l1_ok
private def d117 : DesubTree := BP 0 d117_l0
private theorem d117_ok : checkDesubTree certSigmaS10Tbl h116_st A0 d117 = true := checkDesubTree_branchP_of rfl d117_l0_ok
private def h116 : HereWit := HD d117
private theorem h116_ok : checkHereWit certSigmaS10Tbl st_1493 2 [F,T] h116 = true := checkHereWit_deadDesub_of (st' := h116_st) rfl d117_ok
private def t121 : ShortTree := (PL 3 1)
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F,T,F] t121 = true := rfl
private def h123 : HereWit := (DF 3)
private theorem h123_ok : checkHereWit certSigmaS10Tbl st_1493 2 [F,T,T] h123 = true := rfl
private def h125 : HereWit := (DF 3)
private theorem h125_ok : checkHereWit certSigmaS10Tbl st_1493 2 [F,T,T,F] h125 = true := rfl
private def h127_st : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T]] [] [F]),(SF [1] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T])] 1)
private def d128_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d128_tl_ok : checkDesubChildren certSigmaS10Tbl h127_st A0 0 F 3 d128_tl = true := rfl
private def d129 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)])
private theorem d129_ok : checkDesubTree certSigmaS10Tbl h127_st (A0.setP 0 2) d129 = true := rfl
private def d128_l2 : List DesubTree := d129 :: d128_tl
private theorem d128_l2_ok : checkDesubChildren certSigmaS10Tbl h127_st A0 0 F 2 d128_l2 = true := checkDesubChildren_cons_of d129_ok d128_tl_ok
private def d130 : DesubTree := (DR 0)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl h127_st (A0.setP 0 1) d130 = true := rfl
private def d128_l1 : List DesubTree := d130 :: d128_l2
private theorem d128_l1_ok : checkDesubChildren certSigmaS10Tbl h127_st A0 0 F 1 d128_l1 = true := checkDesubChildren_cons_of d130_ok d128_l2_ok
private def d131 : DesubTree := (DR 0)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl h127_st (A0.setP 0 0) d131 = true := rfl
private def d128_l0 : List DesubTree := d131 :: d128_l1
private theorem d128_l0_ok : checkDesubChildren certSigmaS10Tbl h127_st A0 0 F 0 d128_l0 = true := checkDesubChildren_cons_of d131_ok d128_l1_ok
private def d128 : DesubTree := BP 0 d128_l0
private theorem d128_ok : checkDesubTree certSigmaS10Tbl h127_st A0 d128 = true := checkDesubTree_branchP_of rfl d128_l0_ok
private def h127 : HereWit := HD d128
private theorem h127_ok : checkHereWit certSigmaS10Tbl st_1493 2 [F,T,T,F,F] h127 = true := checkHereWit_deadDesub_of (st' := h127_st) rfl d128_ok
private def t132 : ShortTree := PF
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F,T,T,F,F,F] t132 = true := rfl
private def t133 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (PL 3 1) (PL 6 1)) (PL 6 1))
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F,T,T,F,F,T] t133 = true := rfl
private def t126 : ShortTree := SN (some h127) t132 t133
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F,T,T,F,F] t126 = true := checkShortTree_node_of h127_ok t132_ok t133_ok
private def t134 : ShortTree := PF
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F,T,T,F,T] t134 = true := rfl
private def t124 : ShortTree := SN (some h125) t126 t134
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F,T,T,F] t124 = true := checkShortTree_node_of h125_ok t126_ok t134_ok
private def t135 : ShortTree := PF
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F,T,T,T] t135 = true := rfl
private def t122 : ShortTree := SN (some h123) t124 t135
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F,T,T] t122 = true := checkShortTree_node_of h123_ok t124_ok t135_ok
private def t115 : ShortTree := SN (some h116) t121 t122
private theorem t115_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F,T] t115 = true := checkShortTree_node_of h116_ok t121_ok t122_ok
private def t112 : ShortTree := SN (some h113) t114 t115
private theorem t112_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [F] t112 = true := checkShortTree_node_of h113_ok t114_ok t115_ok
private def t136 : ShortTree := (SN (some (DF 3)) (PL 9 1) (PL 3 1))
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [T] t136 = true := rfl
private def t111 : ShortTree := SN none t112 t136
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_1493 2 T [] t111 = true := checkShortTree_node_of rfl t112_ok t136_ok
private theorem st_1493_ok : ∃ st mv, certSigmaS10Tbl.get 1493 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1493) (mv := MF 2 T (LD d104) t111) rfl (checkSigmaMove_freeze_of rfl d104_ok t111_ok)

private def st_1494 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [F] [T,F]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F]] [] [T])] 0)
private def t137 : ShortTree := (SN none (SN (some (DF 5)) (PL 3 1) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 2356 0 0 0 0 [0,1,4,2,3]))) PF (SN (some (DF 3)) (SN (some (DF 3)) (PL 5 0) (PL 3 1)) (PL 3 1))) PF) PF))) (SN (some (DF 5)) (PL 7 1) (PL 5 0)))
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_1494 1 T [] t137 = true := rfl
private theorem st_1494_ok : ∃ st mv, certSigmaS10Tbl.get 1494 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1494) (mv := MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 5),(DL 5),(DL 4),(DL 5),(BP 1 [(DR 4),(DR 4),(DG 7 0),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 5)]),(DL 4),(DL 5),(DL 5),(DL 5)])) t137) rfl (checkSigmaMove_freeze_of rfl rfl t137_ok)

private def sl2 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 2 1)) (PL 2 1)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 1495 sl2 = true := rfl

private def st_1497 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F] [T,F]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1497 : SState := ⟨st_1497.frags, setBit4 st_1497.lmask 2⟩
private def d138_tl : List DesubTree := [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d138_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1497 A0 0 F 6 d138_tl = true := rfl
private def d139 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d139_ok : checkDesubTree certSigmaS10Tbl lst_1497 (A0.setP 0 5) d139 = true := rfl
private def d138_l5 : List DesubTree := d139 :: d138_tl
private theorem d138_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1497 A0 0 F 5 d138_l5 = true := checkDesubChildren_cons_of d139_ok d138_tl_ok
private def d140 : DesubTree := (DR 0)
private theorem d140_ok : checkDesubTree certSigmaS10Tbl lst_1497 (A0.setP 0 4) d140 = true := rfl
private def d138_l4 : List DesubTree := d140 :: d138_l5
private theorem d138_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1497 A0 0 F 4 d138_l4 = true := checkDesubChildren_cons_of d140_ok d138_l5_ok
private def d141 : DesubTree := (BS 0 [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d141_ok : checkDesubTree certSigmaS10Tbl lst_1497 (A0.setP 0 3) d141 = true := rfl
private def d138_l3 : List DesubTree := d141 :: d138_l4
private theorem d138_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1497 A0 0 F 3 d138_l3 = true := checkDesubChildren_cons_of d141_ok d138_l4_ok
private def d142 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0)])
private theorem d142_ok : checkDesubTree certSigmaS10Tbl lst_1497 (A0.setP 0 2) d142 = true := rfl
private def d138_l2 : List DesubTree := d142 :: d138_l3
private theorem d138_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1497 A0 0 F 2 d138_l2 = true := checkDesubChildren_cons_of d142_ok d138_l3_ok
private def d143 : DesubTree := (DR 0)
private theorem d143_ok : checkDesubTree certSigmaS10Tbl lst_1497 (A0.setP 0 1) d143 = true := rfl
private def d138_l1 : List DesubTree := d143 :: d138_l2
private theorem d138_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1497 A0 0 F 1 d138_l1 = true := checkDesubChildren_cons_of d143_ok d138_l2_ok
private def d144 : DesubTree := (DR 0)
private theorem d144_ok : checkDesubTree certSigmaS10Tbl lst_1497 (A0.setP 0 0) d144 = true := rfl
private def d138_l0 : List DesubTree := d144 :: d138_l1
private theorem d138_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1497 A0 0 F 0 d138_l0 = true := checkDesubChildren_cons_of d144_ok d138_l1_ok
private def d138 : DesubTree := BP 0 d138_l0
private theorem d138_ok : checkDesubTree certSigmaS10Tbl lst_1497 A0 d138 = true := checkDesubTree_branchP_of rfl d138_l0_ok
private def h147 : HereWit := (HS (SW 3746 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h147_ok : checkHereWit certSigmaS10Tbl st_1497 2 [F] h147 = true := rfl
private def t148 : ShortTree := (PL 7 0)
private theorem t148_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F,F] t148 = true := rfl
private def h150_st : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T]] [] [T]),(SF [1] [] [F,T,T] [T,F,T,T])] 1)
private def d151_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d151_tl_ok : checkDesubChildren certSigmaS10Tbl h150_st A0 0 F 3 d151_tl = true := rfl
private def d152 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)])
private theorem d152_ok : checkDesubTree certSigmaS10Tbl h150_st (A0.setP 0 2) d152 = true := rfl
private def d151_l2 : List DesubTree := d152 :: d151_tl
private theorem d151_l2_ok : checkDesubChildren certSigmaS10Tbl h150_st A0 0 F 2 d151_l2 = true := checkDesubChildren_cons_of d152_ok d151_tl_ok
private def d153 : DesubTree := (DR 0)
private theorem d153_ok : checkDesubTree certSigmaS10Tbl h150_st (A0.setP 0 1) d153 = true := rfl
private def d151_l1 : List DesubTree := d153 :: d151_l2
private theorem d151_l1_ok : checkDesubChildren certSigmaS10Tbl h150_st A0 0 F 1 d151_l1 = true := checkDesubChildren_cons_of d153_ok d151_l2_ok
private def d154 : DesubTree := (DR 0)
private theorem d154_ok : checkDesubTree certSigmaS10Tbl h150_st (A0.setP 0 0) d154 = true := rfl
private def d151_l0 : List DesubTree := d154 :: d151_l1
private theorem d151_l0_ok : checkDesubChildren certSigmaS10Tbl h150_st A0 0 F 0 d151_l0 = true := checkDesubChildren_cons_of d154_ok d151_l1_ok
private def d151 : DesubTree := BP 0 d151_l0
private theorem d151_ok : checkDesubTree certSigmaS10Tbl h150_st A0 d151 = true := checkDesubTree_branchP_of rfl d151_l0_ok
private def h150 : HereWit := HD d151
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_1497 2 [F,T] h150 = true := checkHereWit_deadDesub_of (st' := h150_st) rfl d151_ok
private def t155 : ShortTree := (PL 3 1)
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F,T,F] t155 = true := rfl
private def h157 : HereWit := (DF 3)
private theorem h157_ok : checkHereWit certSigmaS10Tbl st_1497 2 [F,T,T] h157 = true := rfl
private def h159 : HereWit := (DF 3)
private theorem h159_ok : checkHereWit certSigmaS10Tbl st_1497 2 [F,T,T,F] h159 = true := rfl
private def h161_st : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T])] 1)
private def d162_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d162_tl_ok : checkDesubChildren certSigmaS10Tbl h161_st A0 0 F 3 d162_tl = true := rfl
private def d163 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 3 0),(DG 1 0)])
private theorem d163_ok : checkDesubTree certSigmaS10Tbl h161_st (A0.setP 0 2) d163 = true := rfl
private def d162_l2 : List DesubTree := d163 :: d162_tl
private theorem d162_l2_ok : checkDesubChildren certSigmaS10Tbl h161_st A0 0 F 2 d162_l2 = true := checkDesubChildren_cons_of d163_ok d162_tl_ok
private def d164 : DesubTree := (DR 0)
private theorem d164_ok : checkDesubTree certSigmaS10Tbl h161_st (A0.setP 0 1) d164 = true := rfl
private def d162_l1 : List DesubTree := d164 :: d162_l2
private theorem d162_l1_ok : checkDesubChildren certSigmaS10Tbl h161_st A0 0 F 1 d162_l1 = true := checkDesubChildren_cons_of d164_ok d162_l2_ok
private def d165 : DesubTree := (DR 0)
private theorem d165_ok : checkDesubTree certSigmaS10Tbl h161_st (A0.setP 0 0) d165 = true := rfl
private def d162_l0 : List DesubTree := d165 :: d162_l1
private theorem d162_l0_ok : checkDesubChildren certSigmaS10Tbl h161_st A0 0 F 0 d162_l0 = true := checkDesubChildren_cons_of d165_ok d162_l1_ok
private def d162 : DesubTree := BP 0 d162_l0
private theorem d162_ok : checkDesubTree certSigmaS10Tbl h161_st A0 d162 = true := checkDesubTree_branchP_of rfl d162_l0_ok
private def h161 : HereWit := HD d162
private theorem h161_ok : checkHereWit certSigmaS10Tbl st_1497 2 [F,T,T,F,F] h161 = true := checkHereWit_deadDesub_of (st' := h161_st) rfl d162_ok
private def t166 : ShortTree := PF
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F,T,T,F,F,F] t166 = true := rfl
private def t167 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PL 3 1) (PL 7 0)) (PL 7 0))
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F,T,T,F,F,T] t167 = true := rfl
private def t160 : ShortTree := SN (some h161) t166 t167
private theorem t160_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F,T,T,F,F] t160 = true := checkShortTree_node_of h161_ok t166_ok t167_ok
private def t168 : ShortTree := PF
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F,T,T,F,T] t168 = true := rfl
private def t158 : ShortTree := SN (some h159) t160 t168
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F,T,T,F] t158 = true := checkShortTree_node_of h159_ok t160_ok t168_ok
private def t169 : ShortTree := PF
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F,T,T,T] t169 = true := rfl
private def t156 : ShortTree := SN (some h157) t158 t169
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F,T,T] t156 = true := checkShortTree_node_of h157_ok t158_ok t169_ok
private def t149 : ShortTree := SN (some h150) t155 t156
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F,T] t149 = true := checkShortTree_node_of h150_ok t155_ok t156_ok
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [F] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t170 : ShortTree := (SN (some (DF 3)) (PL 9 1) (PL 3 1))
private theorem t170_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [T] t170 = true := rfl
private def t145 : ShortTree := SN none t146 t170
private theorem t145_ok : checkShortTree certSigmaS10Tbl st_1497 2 T [] t145 = true := checkShortTree_node_of rfl t146_ok t170_ok
private theorem st_1497_ok : ∃ st mv, certSigmaS10Tbl.get 1497 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1497) (mv := MF 2 T (LD d138) t145) rfl (checkSigmaMove_freeze_of rfl d138_ok t145_ok)

private def st_1498 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T]] [] [T])] 0)
private def t171 : ShortTree := (SN none (SN (some (DF 1)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2357 1 0 0 0 [1,0,0,4,3]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 2 1) (PL 1 0)))
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_1498 0 T [] t171 = true := rfl
private theorem st_1498_ok : ∃ st mv, certSigmaS10Tbl.get 1498 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1498) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) t171) rfl (checkSigmaMove_freeze_of rfl rfl t171_ok)

private def sl3 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 1)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 1 0) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 2 1) (PL 1 0))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 1499 sl3 = true := rfl

private def st_1501 : SState := (SS [(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F] [T,F,F]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F]] [] [T])] 1)
private def lst_1501 : SState := ⟨st_1501.frags, setBit4 st_1501.lmask 2⟩
private def d172_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])]
private theorem d172_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1501 A0 0 T 9 d172_tl = true := rfl
private def d173 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])])
private theorem d173_ok : checkDesubTree certSigmaS10Tbl lst_1501 (A0.setS 0 8) d173 = true := rfl
private def d172_l8 : List DesubTree := d173 :: d172_tl
private theorem d172_l8_ok : checkDesubChildren certSigmaS10Tbl lst_1501 A0 0 T 8 d172_l8 = true := checkDesubChildren_cons_of d173_ok d172_tl_ok
private def d174 : DesubTree := (DL 0)
private theorem d174_ok : checkDesubTree certSigmaS10Tbl lst_1501 (A0.setS 0 7) d174 = true := rfl
private def d172_l7 : List DesubTree := d174 :: d172_l8
private theorem d172_l7_ok : checkDesubChildren certSigmaS10Tbl lst_1501 A0 0 T 7 d172_l7 = true := checkDesubChildren_cons_of d174_ok d172_l8_ok
private def d175 : DesubTree := (BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d175_ok : checkDesubTree certSigmaS10Tbl lst_1501 (A0.setS 0 6) d175 = true := rfl
private def d172_l6 : List DesubTree := d175 :: d172_l7
private theorem d172_l6_ok : checkDesubChildren certSigmaS10Tbl lst_1501 A0 0 T 6 d172_l6 = true := checkDesubChildren_cons_of d175_ok d172_l7_ok
private def d176 : DesubTree := (DL 0)
private theorem d176_ok : checkDesubTree certSigmaS10Tbl lst_1501 (A0.setS 0 5) d176 = true := rfl
private def d172_l5 : List DesubTree := d176 :: d172_l6
private theorem d172_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1501 A0 0 T 5 d172_l5 = true := checkDesubChildren_cons_of d176_ok d172_l6_ok
private def d177 : DesubTree := (DL 0)
private theorem d177_ok : checkDesubTree certSigmaS10Tbl lst_1501 (A0.setS 0 4) d177 = true := rfl
private def d172_l4 : List DesubTree := d177 :: d172_l5
private theorem d172_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1501 A0 0 T 4 d172_l4 = true := checkDesubChildren_cons_of d177_ok d172_l5_ok
private def d178 : DesubTree := (DL 0)
private theorem d178_ok : checkDesubTree certSigmaS10Tbl lst_1501 (A0.setS 0 3) d178 = true := rfl
private def d172_l3 : List DesubTree := d178 :: d172_l4
private theorem d172_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1501 A0 0 T 3 d172_l3 = true := checkDesubChildren_cons_of d178_ok d172_l4_ok
private def d179 : DesubTree := (DL 0)
private theorem d179_ok : checkDesubTree certSigmaS10Tbl lst_1501 (A0.setS 0 2) d179 = true := rfl
private def d172_l2 : List DesubTree := d179 :: d172_l3
private theorem d172_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1501 A0 0 T 2 d172_l2 = true := checkDesubChildren_cons_of d179_ok d172_l3_ok
private def d180 : DesubTree := (DL 0)
private theorem d180_ok : checkDesubTree certSigmaS10Tbl lst_1501 (A0.setS 0 1) d180 = true := rfl
private def d172_l1 : List DesubTree := d180 :: d172_l2
private theorem d172_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1501 A0 0 T 1 d172_l1 = true := checkDesubChildren_cons_of d180_ok d172_l2_ok
private def d181 : DesubTree := (DL 0)
private theorem d181_ok : checkDesubTree certSigmaS10Tbl lst_1501 (A0.setS 0 0) d181 = true := rfl
private def d172_l0 : List DesubTree := d181 :: d172_l1
private theorem d172_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1501 A0 0 T 0 d172_l0 = true := checkDesubChildren_cons_of d181_ok d172_l1_ok
private def d172 : DesubTree := BS 0 d172_l0
private theorem d172_ok : checkDesubTree certSigmaS10Tbl lst_1501 A0 d172 = true := checkDesubTree_branchS_of rfl d172_l0_ok
private def t183 : ShortTree := (PL 7 0)
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [F] t183 = true := rfl
private def h185 : HereWit := (DF 3)
private theorem h185_ok : checkHereWit certSigmaS10Tbl st_1501 2 [T] h185 = true := rfl
private def h187 : HereWit := (DF 3)
private theorem h187_ok : checkHereWit certSigmaS10Tbl st_1501 2 [T,F] h187 = true := rfl
private def h189 : HereWit := (DF 7)
private theorem h189_ok : checkHereWit certSigmaS10Tbl st_1501 2 [T,F,F] h189 = true := rfl
private def t190 : ShortTree := PF
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,F] t190 = true := rfl
private def h192 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h192_ok : checkHereWit certSigmaS10Tbl st_1501 2 [T,F,F,T] h192 = true := rfl
private def h194 : HereWit := (DF 7)
private theorem h194_ok : checkHereWit certSigmaS10Tbl st_1501 2 [T,F,F,T,F] h194 = true := rfl
private def t195 : ShortTree := (PL 7 0)
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,F] t195 = true := rfl
private def h197 : HereWit := (DF 9)
private theorem h197_ok : checkHereWit certSigmaS10Tbl st_1501 2 [T,F,F,T,F,T] h197 = true := rfl
private def t198 : ShortTree := PF
private theorem t198_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T,F] t198 = true := rfl
private def h200 : HereWit := (DF 3)
private theorem h200_ok : checkHereWit certSigmaS10Tbl st_1501 2 [T,F,F,T,F,T,T] h200 = true := rfl
private def h202 : HereWit := (DF 3)
private theorem h202_ok : checkHereWit certSigmaS10Tbl st_1501 2 [T,F,F,T,F,T,T,F] h202 = true := rfl
private def h204 : HereWit := (DF 7)
private theorem h204_ok : checkHereWit certSigmaS10Tbl st_1501 2 [T,F,F,T,F,T,T,F,F] h204 = true := rfl
private def t205 : ShortTree := PF
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T,T,F,F,F] t205 = true := rfl
private def h207 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DG 3 0)])]))
private theorem h207_ok : checkHereWit certSigmaS10Tbl st_1501 2 [T,F,F,T,F,T,T,F,F,T] h207 = true := rfl
private def t208 : ShortTree := (PL 3 1)
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T,T,F,F,T,F] t208 = true := rfl
private def t209 : ShortTree := (SN (some (DF 3)) (SL (DF 3)) PF)
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T,T,F,F,T,T] t209 = true := rfl
private def t206 : ShortTree := SN (some h207) t208 t209
private theorem t206_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T,T,F,F,T] t206 = true := checkShortTree_node_of h207_ok t208_ok t209_ok
private def t203 : ShortTree := SN (some h204) t205 t206
private theorem t203_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T,T,F,F] t203 = true := checkShortTree_node_of h204_ok t205_ok t206_ok
private def t210 : ShortTree := PF
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T,T,F,T] t210 = true := rfl
private def t201 : ShortTree := SN (some h202) t203 t210
private theorem t201_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T,T,F] t201 = true := checkShortTree_node_of h202_ok t203_ok t210_ok
private def t211 : ShortTree := PF
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T,T,T] t211 = true := rfl
private def t199 : ShortTree := SN (some h200) t201 t211
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T,T] t199 = true := checkShortTree_node_of h200_ok t201_ok t211_ok
private def t196 : ShortTree := SN (some h197) t198 t199
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F,T] t196 = true := checkShortTree_node_of h197_ok t198_ok t199_ok
private def t193 : ShortTree := SN (some h194) t195 t196
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,F] t193 = true := checkShortTree_node_of h194_ok t195_ok t196_ok
private def t212 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) (SL (DF 7)) (PL 7 0))) PF) PF)) PF) PF)
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T,T] t212 = true := rfl
private def t191 : ShortTree := SN (some h192) t193 t212
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F,T] t191 = true := checkShortTree_node_of h192_ok t193_ok t212_ok
private def t188 : ShortTree := SN (some h189) t190 t191
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,F] t188 = true := checkShortTree_node_of h189_ok t190_ok t191_ok
private def t213 : ShortTree := (PL 3 1)
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F,T] t213 = true := rfl
private def t186 : ShortTree := SN (some h187) t188 t213
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,F] t186 = true := checkShortTree_node_of h187_ok t188_ok t213_ok
private def t214 : ShortTree := (PL 3 1)
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T,T] t214 = true := rfl
private def t184 : ShortTree := SN (some h185) t186 t214
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [T] t184 = true := checkShortTree_node_of h185_ok t186_ok t214_ok
private def t182 : ShortTree := SN none t183 t184
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_1501 2 T [] t182 = true := checkShortTree_node_of rfl t183_ok t184_ok
private theorem st_1501_ok : ∃ st mv, certSigmaS10Tbl.get 1501 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1501) (mv := MF 2 T (LD d172) t182) rfl (checkSigmaMove_freeze_of rfl d172_ok t182_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 1502 sl4 = true := rfl

private def st_1504 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T] [F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1504 : SState := ⟨st_1504.frags, setBit4 st_1504.lmask 2⟩
private def d215_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]
private theorem d215_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1504 A0 0 F 4 d215_tl = true := rfl
private def d216 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DG 3 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d216_ok : checkDesubTree certSigmaS10Tbl lst_1504 (A0.setP 0 3) d216 = true := rfl
private def d215_l3 : List DesubTree := d216 :: d215_tl
private theorem d215_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1504 A0 0 F 3 d215_l3 = true := checkDesubChildren_cons_of d216_ok d215_tl_ok
private def d217 : DesubTree := (DR 0)
private theorem d217_ok : checkDesubTree certSigmaS10Tbl lst_1504 (A0.setP 0 2) d217 = true := rfl
private def d215_l2 : List DesubTree := d217 :: d215_l3
private theorem d215_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1504 A0 0 F 2 d215_l2 = true := checkDesubChildren_cons_of d217_ok d215_l3_ok
private def d218 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)])
private theorem d218_ok : checkDesubTree certSigmaS10Tbl lst_1504 (A0.setP 0 1) d218 = true := rfl
private def d215_l1 : List DesubTree := d218 :: d215_l2
private theorem d215_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1504 A0 0 F 1 d215_l1 = true := checkDesubChildren_cons_of d218_ok d215_l2_ok
private def d219 : DesubTree := (DR 0)
private theorem d219_ok : checkDesubTree certSigmaS10Tbl lst_1504 (A0.setP 0 0) d219 = true := rfl
private def d215_l0 : List DesubTree := d219 :: d215_l1
private theorem d215_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1504 A0 0 F 0 d215_l0 = true := checkDesubChildren_cons_of d219_ok d215_l1_ok
private def d215 : DesubTree := BP 0 d215_l0
private theorem d215_ok : checkDesubTree certSigmaS10Tbl lst_1504 A0 d215 = true := checkDesubTree_branchP_of rfl d215_l0_ok
private def h222 : HereWit := (DF 3)
private theorem h222_ok : checkHereWit certSigmaS10Tbl st_1504 2 [F] h222 = true := rfl
private def t223 : ShortTree := (PL 3 1)
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [F,F] t223 = true := rfl
private def h225 : HereWit := (DF 7)
private theorem h225_ok : checkHereWit certSigmaS10Tbl st_1504 2 [F,T] h225 = true := rfl
private def t226 : ShortTree := (PL 7 0)
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [F,T,F] t226 = true := rfl
private def h228 : HereWit := (DF 7)
private theorem h228_ok : checkHereWit certSigmaS10Tbl st_1504 2 [F,T,T] h228 = true := rfl
private def h230_st : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F])] 1)
private def d231 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d231_ok : checkDesubTree certSigmaS10Tbl h230_st A0 d231 = true := rfl
private def h230 : HereWit := HD d231
private theorem h230_ok : checkHereWit certSigmaS10Tbl st_1504 2 [F,T,T,F] h230 = true := checkHereWit_deadDesub_of (st' := h230_st) rfl d231_ok
private def t232 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (PL 7 0) (PL 3 1)) (PL 3 1)))
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [F,T,T,F,F] t232 = true := rfl
private def t233 : ShortTree := PF
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [F,T,T,F,T] t233 = true := rfl
private def t229 : ShortTree := SN (some h230) t232 t233
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [F,T,T,F] t229 = true := checkShortTree_node_of h230_ok t232_ok t233_ok
private def t234 : ShortTree := PF
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [F,T,T,T] t234 = true := rfl
private def t227 : ShortTree := SN (some h228) t229 t234
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [F,T,T] t227 = true := checkShortTree_node_of h228_ok t229_ok t234_ok
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [F,T] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t221 : ShortTree := SN (some h222) t223 t224
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [F] t221 = true := checkShortTree_node_of h222_ok t223_ok t224_ok
private def h236 : HereWit := (DF 7)
private theorem h236_ok : checkHereWit certSigmaS10Tbl st_1504 2 [T] h236 = true := rfl
private def h238_st : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F])] 1)
private def d239 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d239_ok : checkDesubTree certSigmaS10Tbl h238_st A0 d239 = true := rfl
private def h238 : HereWit := HD d239
private theorem h238_ok : checkHereWit certSigmaS10Tbl st_1504 2 [T,F] h238 = true := checkHereWit_deadDesub_of (st' := h238_st) rfl d239_ok
private def h241 : HereWit := (DF 3)
private theorem h241_ok : checkHereWit certSigmaS10Tbl st_1504 2 [T,F,F] h241 = true := rfl
private def t242 : ShortTree := PF
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [T,F,F,F] t242 = true := rfl
private def h244_st : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F]] [] [F]),(SF [1] [] [T,F,F,T,F] [F,T,F,F,T,F])] 1)
private def d245 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d245_ok : checkDesubTree certSigmaS10Tbl h244_st A0 d245 = true := rfl
private def h244 : HereWit := HD d245
private theorem h244_ok : checkHereWit certSigmaS10Tbl st_1504 2 [T,F,F,T] h244 = true := checkHereWit_deadDesub_of (st' := h244_st) rfl d245_ok
private def t246 : ShortTree := (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SL (DF 9)) PF))) PF) PF)))
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [T,F,F,T,F] t246 = true := rfl
private def t247 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 3)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [T,F,F,T,T] t247 = true := rfl
private def t243 : ShortTree := SN (some h244) t246 t247
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [T,F,F,T] t243 = true := checkShortTree_node_of h244_ok t246_ok t247_ok
private def t240 : ShortTree := SN (some h241) t242 t243
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [T,F,F] t240 = true := checkShortTree_node_of h241_ok t242_ok t243_ok
private def t248 : ShortTree := (PL 7 0)
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [T,F,T] t248 = true := rfl
private def t237 : ShortTree := SN (some h238) t240 t248
private theorem t237_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [T,F] t237 = true := checkShortTree_node_of h238_ok t240_ok t248_ok
private def t249 : ShortTree := (PL 7 0)
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [T,T] t249 = true := rfl
private def t235 : ShortTree := SN (some h236) t237 t249
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [T] t235 = true := checkShortTree_node_of h236_ok t237_ok t249_ok
private def t220 : ShortTree := SN none t221 t235
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_1504 2 T [] t220 = true := checkShortTree_node_of rfl t221_ok t235_ok
private theorem st_1504_ok : ∃ st mv, certSigmaS10Tbl.get 1504 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1504) (mv := MF 2 T (LD d215) t220) rfl (checkSigmaMove_freeze_of rfl d215_ok t220_ok)

private def sl5 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 4),(DL 4),(DL 5),(DL 4),(BP 1 [(DR 4),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 4),(DG 7 0),(DR 4)]),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (PL 5 0) (SN (some (DF 4)) (SN (some (DF 5)) (PL 7 1) (PL 4 0)) (PL 4 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 1505 sl5 = true := rfl

private def sl6 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (PL 7 1) (SN (some (DF 4)) (PL 5 0) (PL 4 0))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 1507 sl6 = true := rfl

private def st_1508 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T] [T,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def lst_1508 : SState := ⟨st_1508.frags, setBit4 st_1508.lmask 1⟩
private def d250_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]
private theorem d250_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1508 A0 0 F 4 d250_tl = true := rfl
private def d251 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DG 2 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d251_ok : checkDesubTree certSigmaS10Tbl lst_1508 (A0.setP 0 3) d251 = true := rfl
private def d250_l3 : List DesubTree := d251 :: d250_tl
private theorem d250_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1508 A0 0 F 3 d250_l3 = true := checkDesubChildren_cons_of d251_ok d250_tl_ok
private def d252 : DesubTree := (DR 0)
private theorem d252_ok : checkDesubTree certSigmaS10Tbl lst_1508 (A0.setP 0 2) d252 = true := rfl
private def d250_l2 : List DesubTree := d252 :: d250_l3
private theorem d250_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1508 A0 0 F 2 d250_l2 = true := checkDesubChildren_cons_of d252_ok d250_l3_ok
private def d253 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])
private theorem d253_ok : checkDesubTree certSigmaS10Tbl lst_1508 (A0.setP 0 1) d253 = true := rfl
private def d250_l1 : List DesubTree := d253 :: d250_l2
private theorem d250_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1508 A0 0 F 1 d250_l1 = true := checkDesubChildren_cons_of d253_ok d250_l2_ok
private def d254 : DesubTree := (DR 0)
private theorem d254_ok : checkDesubTree certSigmaS10Tbl lst_1508 (A0.setP 0 0) d254 = true := rfl
private def d250_l0 : List DesubTree := d254 :: d250_l1
private theorem d250_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1508 A0 0 F 0 d250_l0 = true := checkDesubChildren_cons_of d254_ok d250_l1_ok
private def d250 : DesubTree := BP 0 d250_l0
private theorem d250_ok : checkDesubTree certSigmaS10Tbl lst_1508 A0 d250 = true := checkDesubTree_branchP_of rfl d250_l0_ok
private def h257 : HereWit := (DF 2)
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_1508 1 [F] h257 = true := rfl
private def t258 : ShortTree := (PL 2 1)
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [F,F] t258 = true := rfl
private def h260 : HereWit := (DF 4)
private theorem h260_ok : checkHereWit certSigmaS10Tbl st_1508 1 [F,T] h260 = true := rfl
private def t261 : ShortTree := (PL 4 0)
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [F,T,F] t261 = true := rfl
private def h263 : HereWit := (DF 4)
private theorem h263_ok : checkHereWit certSigmaS10Tbl st_1508 1 [F,T,T] h263 = true := rfl
private def h265_st : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [2] [] [T] [T,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F]] [] [T])] 1)
private def d266 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d266_ok : checkDesubTree certSigmaS10Tbl h265_st A0 d266 = true := rfl
private def h265 : HereWit := HD d266
private theorem h265_ok : checkHereWit certSigmaS10Tbl st_1508 1 [F,T,T,F] h265 = true := checkHereWit_deadDesub_of (st' := h265_st) rfl d266_ok
private def t267 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 5)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1)))
private theorem t267_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [F,T,T,F,F] t267 = true := rfl
private def t268 : ShortTree := PF
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [F,T,T,F,T] t268 = true := rfl
private def t264 : ShortTree := SN (some h265) t267 t268
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [F,T,T,F] t264 = true := checkShortTree_node_of h265_ok t267_ok t268_ok
private def t269 : ShortTree := PF
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [F,T,T,T] t269 = true := rfl
private def t262 : ShortTree := SN (some h263) t264 t269
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [F,T,T] t262 = true := checkShortTree_node_of h263_ok t264_ok t269_ok
private def t259 : ShortTree := SN (some h260) t261 t262
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [F,T] t259 = true := checkShortTree_node_of h260_ok t261_ok t262_ok
private def t256 : ShortTree := SN (some h257) t258 t259
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [F] t256 = true := checkShortTree_node_of h257_ok t258_ok t259_ok
private def h271 : HereWit := (DF 4)
private theorem h271_ok : checkHereWit certSigmaS10Tbl st_1508 1 [T] h271 = true := rfl
private def h273_st : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [2] [] [T,F,F] [T,T,F,F]),(SF [2] [] [T] [T,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F]] [] [T])] 1)
private def d274 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d274_ok : checkDesubTree certSigmaS10Tbl h273_st A0 d274 = true := rfl
private def h273 : HereWit := HD d274
private theorem h273_ok : checkHereWit certSigmaS10Tbl st_1508 1 [T,F] h273 = true := checkHereWit_deadDesub_of (st' := h273_st) rfl d274_ok
private def h276 : HereWit := (DF 2)
private theorem h276_ok : checkHereWit certSigmaS10Tbl st_1508 1 [T,F,F] h276 = true := rfl
private def t277 : ShortTree := PF
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [T,F,F,F] t277 = true := rfl
private def h279_st : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [2] [] [T] [T,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F]] [] [T])] 1)
private def d280 : DesubTree := (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])
private theorem d280_ok : checkDesubTree certSigmaS10Tbl h279_st A0 d280 = true := rfl
private def h279 : HereWit := HD d280
private theorem h279_ok : checkHereWit certSigmaS10Tbl st_1508 1 [T,F,F,T] h279 = true := checkHereWit_deadDesub_of (st' := h279_st) rfl d280_ok
private def t281 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 5)) PF))) PF) PF)))
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [T,F,F,T,F] t281 = true := rfl
private def t282 : ShortTree := (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [T,F,F,T,T] t282 = true := rfl
private def t278 : ShortTree := SN (some h279) t281 t282
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [T,F,F,T] t278 = true := checkShortTree_node_of h279_ok t281_ok t282_ok
private def t275 : ShortTree := SN (some h276) t277 t278
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [T,F,F] t275 = true := checkShortTree_node_of h276_ok t277_ok t278_ok
private def t283 : ShortTree := (PL 4 0)
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [T,F,T] t283 = true := rfl
private def t272 : ShortTree := SN (some h273) t275 t283
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [T,F] t272 = true := checkShortTree_node_of h273_ok t275_ok t283_ok
private def t284 : ShortTree := (PL 4 0)
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [T,T] t284 = true := rfl
private def t270 : ShortTree := SN (some h271) t272 t284
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [T] t270 = true := checkShortTree_node_of h271_ok t272_ok t284_ok
private def t255 : ShortTree := SN none t256 t270
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_1508 1 T [] t255 = true := checkShortTree_node_of rfl t256_ok t270_ok
private theorem st_1508_ok : ∃ st mv, certSigmaS10Tbl.get 1508 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1508) (mv := MF 1 T (LD d250) t255) rfl (checkSigmaMove_freeze_of rfl d250_ok t255_ok)

private def sl7 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 5),(DL 4),(DL 5)])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 7 1) (PL 5 0)) (PL 5 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 1509 sl7 = true := rfl

private def st_1510 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0] [] [T,F,F] [F,T,F,F]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T] [T,T]),(SF [1] [] [T,F,F] [T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F]] [] [T])] 0)
private def h287 : HereWit := (DF 1)
private theorem h287_ok : checkHereWit certSigmaS10Tbl st_1510 0 [F] h287 = true := rfl
private def t288 : ShortTree := (PR 0 0)
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_1510 0 F [F,F] t288 = true := rfl
private def h290 : HereWit := (DF 1)
private theorem h290_ok : checkHereWit certSigmaS10Tbl st_1510 0 [T,F] h290 = true := rfl
private def t291 : ShortTree := (PR 1 0)
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_1510 0 F [F,T,F] t291 = true := rfl
private def t292 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 2))) PF) PF)) PF))) (PR 1 0)) PF)
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_1510 0 F [T,T,F] t292 = true := rfl
private def t289 : ShortTree := SN (some h290) t291 t292
private theorem t289_ok : checkShortTree certSigmaS10Tbl st_1510 0 F [T,F] t289 = true := checkShortTree_node_of h290_ok t291_ok t292_ok
private def t286 : ShortTree := SN (some h287) t288 t289
private theorem t286_ok : checkShortTree certSigmaS10Tbl st_1510 0 F [F] t286 = true := checkShortTree_node_of h287_ok t288_ok t289_ok
private def t293 : ShortTree := (PR 1 0)
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_1510 0 F [T] t293 = true := rfl
private def t285 : ShortTree := SN none t286 t293
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_1510 0 F [] t285 = true := checkShortTree_node_of rfl t286_ok t293_ok
private theorem st_1510_ok : ∃ st mv, certSigmaS10Tbl.get 1510 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1510) (mv := MF 0 F (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) t285) rfl (checkSigmaMove_freeze_of rfl rfl t285_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 2358 1 0 0 0 [0,1,2,3,4]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (SN (some (DF 0)) (PL 1 0) (PL 0 0))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 1511 sl8 = true := rfl

private def st_1512 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T] [F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1512 : SState := ⟨st_1512.frags, setBit4 st_1512.lmask 2⟩
private def d294_tl : List DesubTree := [(DR 0),(BS 0 [(BP 2 [(DR 6),(DG 7 0),(DR 6),(DG 7 0),(DR 6),(DR 6),(DR 6),(DG 7 0),(DR 6)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d294_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1512 A0 0 F 3 d294_tl = true := rfl
private def d295 : DesubTree := (BS 0 [(DG 1 0),(BP 2 [(DR 6),(DG 7 0),(DR 6),(DG 7 0),(DR 6),(DR 6),(DR 6),(DG 7 0),(DR 6)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d295_ok : checkDesubTree certSigmaS10Tbl lst_1512 (A0.setP 0 2) d295 = true := rfl
private def d294_l2 : List DesubTree := d295 :: d294_tl
private theorem d294_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1512 A0 0 F 2 d294_l2 = true := checkDesubChildren_cons_of d295_ok d294_tl_ok
private def d296 : DesubTree := (DR 0)
private theorem d296_ok : checkDesubTree certSigmaS10Tbl lst_1512 (A0.setP 0 1) d296 = true := rfl
private def d294_l1 : List DesubTree := d296 :: d294_l2
private theorem d294_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1512 A0 0 F 1 d294_l1 = true := checkDesubChildren_cons_of d296_ok d294_l2_ok
private def d297 : DesubTree := (DR 0)
private theorem d297_ok : checkDesubTree certSigmaS10Tbl lst_1512 (A0.setP 0 0) d297 = true := rfl
private def d294_l0 : List DesubTree := d297 :: d294_l1
private theorem d294_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1512 A0 0 F 0 d294_l0 = true := checkDesubChildren_cons_of d297_ok d294_l1_ok
private def d294 : DesubTree := BP 0 d294_l0
private theorem d294_ok : checkDesubTree certSigmaS10Tbl lst_1512 A0 d294 = true := checkDesubTree_branchP_of rfl d294_l0_ok
private def t299 : ShortTree := (SN (some (DF 5)) (PL 5 1) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 6),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 5)) PF (SN (some (DF 9)) (SN (some (DF 6)) (PL 6 0) (PL 5 1)) (PL 5 1))) PF) PF)))
private theorem t299_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [F] t299 = true := rfl
private def h301 : HereWit := (DF 6)
private theorem h301_ok : checkHereWit certSigmaS10Tbl st_1512 2 [T] h301 = true := rfl
private def h303 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h303_ok : checkHereWit certSigmaS10Tbl st_1512 2 [T,F] h303 = true := rfl
private def h305 : HereWit := (DF 5)
private theorem h305_ok : checkHereWit certSigmaS10Tbl st_1512 2 [T,F,F] h305 = true := rfl
private def t306 : ShortTree := PF
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [T,F,F,F] t306 = true := rfl
private def h308 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 0),(DL 0)]))
private theorem h308_ok : checkHereWit certSigmaS10Tbl st_1512 2 [T,F,F,T] h308 = true := rfl
private def t309 : ShortTree := (SN (some (DF 5)) (PL 5 1) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SL (DF 9)) PF))) PF) PF)))
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [T,F,F,T,F] t309 = true := rfl
private def t310 : ShortTree := (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 9)) (SL (DF 5)) (PL 5 1))) PF) PF)) PF) PF)
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [T,F,F,T,T] t310 = true := rfl
private def t307 : ShortTree := SN (some h308) t309 t310
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [T,F,F,T] t307 = true := checkShortTree_node_of h308_ok t309_ok t310_ok
private def t304 : ShortTree := SN (some h305) t306 t307
private theorem t304_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [T,F,F] t304 = true := checkShortTree_node_of h305_ok t306_ok t307_ok
private def t311 : ShortTree := (PL 6 0)
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [T,F,T] t311 = true := rfl
private def t302 : ShortTree := SN (some h303) t304 t311
private theorem t302_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [T,F] t302 = true := checkShortTree_node_of h303_ok t304_ok t311_ok
private def t312 : ShortTree := (PL 6 0)
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [T,T] t312 = true := rfl
private def t300 : ShortTree := SN (some h301) t302 t312
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [T] t300 = true := checkShortTree_node_of h301_ok t302_ok t312_ok
private def t298 : ShortTree := SN none t299 t300
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_1512 2 T [] t298 = true := checkShortTree_node_of rfl t299_ok t300_ok
private theorem st_1512_ok : ∃ st mv, certSigmaS10Tbl.get 1512 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1512) (mv := MF 2 T (LD d294) t298) rfl (checkSigmaMove_freeze_of rfl d294_ok t298_ok)

private def st_1513 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T] [T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [2] [] [T] [F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1513 : SState := ⟨st_1513.frags, setBit4 st_1513.lmask 1⟩
private def d313_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DR 3)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d313_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1513 A0 0 F 3 d313_tl = true := rfl
private def d314_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d314_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1513 (A0.setP 0 2) 1 T 5 d314_tl = true := rfl
private def d315 : DesubTree := (BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 3),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d315_ok : checkDesubTree certSigmaS10Tbl lst_1513 ((A0.setP 0 2).setS 1 4) d315 = true := rfl
private def d314_l4 : List DesubTree := d315 :: d314_tl
private theorem d314_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1513 (A0.setP 0 2) 1 T 4 d314_l4 = true := checkDesubChildren_cons_of d315_ok d314_tl_ok
private def d316 : DesubTree := (DG 2 0)
private theorem d316_ok : checkDesubTree certSigmaS10Tbl lst_1513 ((A0.setP 0 2).setS 1 3) d316 = true := rfl
private def d314_l3 : List DesubTree := d316 :: d314_l4
private theorem d314_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1513 (A0.setP 0 2) 1 T 3 d314_l3 = true := checkDesubChildren_cons_of d316_ok d314_l4_ok
private def d317 : DesubTree := (DG 2 0)
private theorem d317_ok : checkDesubTree certSigmaS10Tbl lst_1513 ((A0.setP 0 2).setS 1 2) d317 = true := rfl
private def d314_l2 : List DesubTree := d317 :: d314_l3
private theorem d314_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1513 (A0.setP 0 2) 1 T 2 d314_l2 = true := checkDesubChildren_cons_of d317_ok d314_l3_ok
private def d318 : DesubTree := (DG 2 0)
private theorem d318_ok : checkDesubTree certSigmaS10Tbl lst_1513 ((A0.setP 0 2).setS 1 1) d318 = true := rfl
private def d314_l1 : List DesubTree := d318 :: d314_l2
private theorem d314_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1513 (A0.setP 0 2) 1 T 1 d314_l1 = true := checkDesubChildren_cons_of d318_ok d314_l2_ok
private def d319 : DesubTree := (DG 2 0)
private theorem d319_ok : checkDesubTree certSigmaS10Tbl lst_1513 ((A0.setP 0 2).setS 1 0) d319 = true := rfl
private def d314_l0 : List DesubTree := d319 :: d314_l1
private theorem d314_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1513 (A0.setP 0 2) 1 T 0 d314_l0 = true := checkDesubChildren_cons_of d319_ok d314_l1_ok
private def d314 : DesubTree := BS 1 d314_l0
private theorem d314_ok : checkDesubTree certSigmaS10Tbl lst_1513 (A0.setP 0 2) d314 = true := checkDesubTree_branchS_of rfl d314_l0_ok
private def d313_l2 : List DesubTree := d314 :: d313_tl
private theorem d313_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1513 A0 0 F 2 d313_l2 = true := checkDesubChildren_cons_of d314_ok d313_tl_ok
private def d320 : DesubTree := (DR 0)
private theorem d320_ok : checkDesubTree certSigmaS10Tbl lst_1513 (A0.setP 0 1) d320 = true := rfl
private def d313_l1 : List DesubTree := d320 :: d313_l2
private theorem d313_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1513 A0 0 F 1 d313_l1 = true := checkDesubChildren_cons_of d320_ok d313_l2_ok
private def d321 : DesubTree := (DR 0)
private theorem d321_ok : checkDesubTree certSigmaS10Tbl lst_1513 (A0.setP 0 0) d321 = true := rfl
private def d313_l0 : List DesubTree := d321 :: d313_l1
private theorem d313_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1513 A0 0 F 0 d313_l0 = true := checkDesubChildren_cons_of d321_ok d313_l1_ok
private def d313 : DesubTree := BP 0 d313_l0
private theorem d313_ok : checkDesubTree certSigmaS10Tbl lst_1513 A0 d313 = true := checkDesubTree_branchP_of rfl d313_l0_ok
private def h324 : HereWit := (HS (SW 3790 2 0 0 0 [4,5,7,8,6,3,0,2,1]))
private theorem h324_ok : checkHereWit certSigmaS10Tbl st_1513 1 [F] h324 = true := rfl
private def t325 : ShortTree := (PL 5 2)
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [F,F] t325 = true := rfl
private def t326 : ShortTree := (SN (some (DF 3)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 3),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 3)) (SN (some (DF 5)) (PL 2 1) (PL 5 2)) (PL 5 2))) PF) PF))
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [F,T] t326 = true := rfl
private def t323 : ShortTree := SN (some h324) t325 t326
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [F] t323 = true := checkShortTree_node_of h324_ok t325_ok t326_ok
private def h328 : HereWit := (DF 2)
private theorem h328_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T] h328 = true := rfl
private def h330 : HereWit := (DF 2)
private theorem h330_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T,F] h330 = true := rfl
private def h332 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h332_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T,F,F] h332 = true := rfl
private def t333 : ShortTree := PF
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,F] t333 = true := rfl
private def h335 : HereWit := (DF 3)
private theorem h335_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T,F,F,T] h335 = true := rfl
private def h337 : HereWit := (HD (BS 0 [(DL 3),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 3),(DL 0),(DL 0),(DL 0)]))
private theorem h337_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T,F,F,T,F] h337 = true := rfl
private def t338 : ShortTree := (PL 5 2)
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,F,F] t338 = true := rfl
private def t339 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 3),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 3)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF))
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,F,T] t339 = true := rfl
private def t336 : ShortTree := SN (some h337) t338 t339
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,F] t336 = true := checkShortTree_node_of h337_ok t338_ok t339_ok
private def h341 : HereWit := (DF 2)
private theorem h341_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T,F,F,T,T] h341 = true := rfl
private def h343 : HereWit := (DF 2)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T,F,F,T,T,F] h343 = true := rfl
private def h345 : HereWit := (DF 3)
private theorem h345_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T,F,F,T,T,F,F] h345 = true := rfl
private def t346 : ShortTree := PF
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F,F,F] t346 = true := rfl
private def h348 : HereWit := (DF 2)
private theorem h348_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T,F,F,T,T,F,F,T] h348 = true := rfl
private def h350 : HereWit := (DF 2)
private theorem h350_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T,F,F,T,T,F,F,T,F] h350 = true := rfl
private def h352 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 3),(DR 0),(BS 0 [(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h352_ok : checkHereWit certSigmaS10Tbl st_1513 1 [T,F,F,T,T,F,F,T,F,F] h352 = true := rfl
private def t353 : ShortTree := PF
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F,F,T,F,F,F] t353 = true := rfl
private def t354 : ShortTree := (SN (some (DF 3)) (SL (HD (BS 0 [(DL 3),(DL 3),(DL 0),(DL 0),(DL 3),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 3),(DL 0),(DL 0),(DL 0)]))) (PL 5 2))
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F,F,T,F,F,T] t354 = true := rfl
private def t351 : ShortTree := SN (some h352) t353 t354
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F,F,T,F,F] t351 = true := checkShortTree_node_of h352_ok t353_ok t354_ok
private def t355 : ShortTree := PF
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F,F,T,F,T] t355 = true := rfl
private def t349 : ShortTree := SN (some h350) t351 t355
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F,F,T,F] t349 = true := checkShortTree_node_of h350_ok t351_ok t355_ok
private def t356 : ShortTree := PF
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F,F,T,T] t356 = true := rfl
private def t347 : ShortTree := SN (some h348) t349 t356
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F,F,T] t347 = true := checkShortTree_node_of h348_ok t349_ok t356_ok
private def t344 : ShortTree := SN (some h345) t346 t347
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F,F] t344 = true := checkShortTree_node_of h345_ok t346_ok t347_ok
private def t357 : ShortTree := PF
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F,T] t357 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t357
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,F] t342 = true := checkShortTree_node_of h343_ok t344_ok t357_ok
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T,T] t358 = true := rfl
private def t340 : ShortTree := SN (some h341) t342 t358
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T,T] t340 = true := checkShortTree_node_of h341_ok t342_ok t358_ok
private def t334 : ShortTree := SN (some h335) t336 t340
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F,T] t334 = true := checkShortTree_node_of h335_ok t336_ok t340_ok
private def t331 : ShortTree := SN (some h332) t333 t334
private theorem t331_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,F] t331 = true := checkShortTree_node_of h332_ok t333_ok t334_ok
private def t359 : ShortTree := (PL 2 1)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F,T] t359 = true := rfl
private def t329 : ShortTree := SN (some h330) t331 t359
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,F] t329 = true := checkShortTree_node_of h330_ok t331_ok t359_ok
private def t360 : ShortTree := (PL 2 1)
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T,T] t360 = true := rfl
private def t327 : ShortTree := SN (some h328) t329 t360
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [T] t327 = true := checkShortTree_node_of h328_ok t329_ok t360_ok
private def t322 : ShortTree := SN none t323 t327
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_1513 1 T [] t322 = true := checkShortTree_node_of rfl t323_ok t327_ok
private theorem st_1513_ok : ∃ st mv, certSigmaS10Tbl.get 1513 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1513) (mv := MF 1 T (LD d313) t322) rfl (checkSigmaMove_freeze_of rfl d313_ok t322_ok)

private def st_1514 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T] [F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 1)
private def lst_1514 : SState := ⟨st_1514.frags, setBit4 st_1514.lmask 2⟩
private def d361_tl : List DesubTree := [(DR 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d361_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1514 A0 0 F 3 d361_tl = true := rfl
private def d362 : DesubTree := (BS 0 [(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d362_ok : checkDesubTree certSigmaS10Tbl lst_1514 (A0.setP 0 2) d362 = true := rfl
private def d361_l2 : List DesubTree := d362 :: d361_tl
private theorem d361_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1514 A0 0 F 2 d361_l2 = true := checkDesubChildren_cons_of d362_ok d361_tl_ok
private def d363 : DesubTree := (DR 0)
private theorem d363_ok : checkDesubTree certSigmaS10Tbl lst_1514 (A0.setP 0 1) d363 = true := rfl
private def d361_l1 : List DesubTree := d363 :: d361_l2
private theorem d361_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1514 A0 0 F 1 d361_l1 = true := checkDesubChildren_cons_of d363_ok d361_l2_ok
private def d364 : DesubTree := (DR 0)
private theorem d364_ok : checkDesubTree certSigmaS10Tbl lst_1514 (A0.setP 0 0) d364 = true := rfl
private def d361_l0 : List DesubTree := d364 :: d361_l1
private theorem d361_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1514 A0 0 F 0 d361_l0 = true := checkDesubChildren_cons_of d364_ok d361_l1_ok
private def d361 : DesubTree := BP 0 d361_l0
private theorem d361_ok : checkDesubTree certSigmaS10Tbl lst_1514 A0 d361 = true := checkDesubTree_branchP_of rfl d361_l0_ok
private def h367 : HereWit := (DF 6)
private theorem h367_ok : checkHereWit certSigmaS10Tbl st_1514 2 [F] h367 = true := rfl
private def t368 : ShortTree := (PL 6 1)
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [F,F] t368 = true := rfl
private def h370 : HereWit := (DF 3)
private theorem h370_ok : checkHereWit certSigmaS10Tbl st_1514 2 [F,T] h370 = true := rfl
private def t371 : ShortTree := (PL 3 1)
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [F,T,F] t371 = true := rfl
private def h373 : HereWit := (DF 7)
private theorem h373_ok : checkHereWit certSigmaS10Tbl st_1514 2 [F,T,T] h373 = true := rfl
private def h375 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h375_ok : checkHereWit certSigmaS10Tbl st_1514 2 [F,T,T,F] h375 = true := rfl
private def t376 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) (PL 3 1) (PL 6 1)) (PL 6 1)))
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [F,T,T,F,F] t376 = true := rfl
private def t377 : ShortTree := PF
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [F,T,T,F,T] t377 = true := rfl
private def t374 : ShortTree := SN (some h375) t376 t377
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [F,T,T,F] t374 = true := checkShortTree_node_of h375_ok t376_ok t377_ok
private def t378 : ShortTree := PF
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [F,T,T,T] t378 = true := rfl
private def t372 : ShortTree := SN (some h373) t374 t378
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [F,T,T] t372 = true := checkShortTree_node_of h373_ok t374_ok t378_ok
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [F,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [F] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def h380 : HereWit := (DF 7)
private theorem h380_ok : checkHereWit certSigmaS10Tbl st_1514 2 [T] h380 = true := rfl
private def h382 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h382_ok : checkHereWit certSigmaS10Tbl st_1514 2 [T,F] h382 = true := rfl
private def h384 : HereWit := (DF 3)
private theorem h384_ok : checkHereWit certSigmaS10Tbl st_1514 2 [T,F,F] h384 = true := rfl
private def t385 : ShortTree := PF
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [T,F,F,F] t385 = true := rfl
private def h387 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h387_ok : checkHereWit certSigmaS10Tbl st_1514 2 [T,F,F,T] h387 = true := rfl
private def t388 : ShortTree := (SN (some (DF 6)) (PL 6 1) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SL (DF 9)) PF))) PF) PF)))
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [T,F,F,T,F] t388 = true := rfl
private def t389 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 3)) (PL 6 1))) PF) PF)) PF) PF)
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [T,F,F,T,T] t389 = true := rfl
private def t386 : ShortTree := SN (some h387) t388 t389
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [T,F,F,T] t386 = true := checkShortTree_node_of h387_ok t388_ok t389_ok
private def t383 : ShortTree := SN (some h384) t385 t386
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [T,F,F] t383 = true := checkShortTree_node_of h384_ok t385_ok t386_ok
private def t390 : ShortTree := (PL 3 1)
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [T,F,T] t390 = true := rfl
private def t381 : ShortTree := SN (some h382) t383 t390
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [T,F] t381 = true := checkShortTree_node_of h382_ok t383_ok t390_ok
private def t391 : ShortTree := (PL 3 1)
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [T,T] t391 = true := rfl
private def t379 : ShortTree := SN (some h380) t381 t391
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [T] t379 = true := checkShortTree_node_of h380_ok t381_ok t391_ok
private def t365 : ShortTree := SN none t366 t379
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_1514 2 T [] t365 = true := checkShortTree_node_of rfl t366_ok t379_ok
private theorem st_1514_ok : ∃ st mv, certSigmaS10Tbl.get 1514 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1514) (mv := MF 2 T (LD d361) t365) rfl (checkSigmaMove_freeze_of rfl d361_ok t365_ok)

private def st_1515 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T] [T,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 1)
private def lst_1515 : SState := ⟨st_1515.frags, setBit4 st_1515.lmask 2⟩
private def d392_tl : List DesubTree := [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d392_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1515 A0 0 F 3 d392_tl = true := rfl
private def d393_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BS 0 [(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d393_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1515 (A0.setP 0 2) 2 T 5 d393_tl = true := rfl
private def d394 : DesubTree := (BS 0 [(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d394_ok : checkDesubTree certSigmaS10Tbl lst_1515 ((A0.setP 0 2).setS 2 4) d394 = true := rfl
private def d393_l4 : List DesubTree := d394 :: d393_tl
private theorem d393_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1515 (A0.setP 0 2) 2 T 4 d393_l4 = true := checkDesubChildren_cons_of d394_ok d393_tl_ok
private def d395 : DesubTree := (DG 3 0)
private theorem d395_ok : checkDesubTree certSigmaS10Tbl lst_1515 ((A0.setP 0 2).setS 2 3) d395 = true := rfl
private def d393_l3 : List DesubTree := d395 :: d393_l4
private theorem d393_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1515 (A0.setP 0 2) 2 T 3 d393_l3 = true := checkDesubChildren_cons_of d395_ok d393_l4_ok
private def d396 : DesubTree := (DG 3 0)
private theorem d396_ok : checkDesubTree certSigmaS10Tbl lst_1515 ((A0.setP 0 2).setS 2 2) d396 = true := rfl
private def d393_l2 : List DesubTree := d396 :: d393_l3
private theorem d393_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1515 (A0.setP 0 2) 2 T 2 d393_l2 = true := checkDesubChildren_cons_of d396_ok d393_l3_ok
private def d397 : DesubTree := (DG 3 0)
private theorem d397_ok : checkDesubTree certSigmaS10Tbl lst_1515 ((A0.setP 0 2).setS 2 1) d397 = true := rfl
private def d393_l1 : List DesubTree := d397 :: d393_l2
private theorem d393_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1515 (A0.setP 0 2) 2 T 1 d393_l1 = true := checkDesubChildren_cons_of d397_ok d393_l2_ok
private def d398 : DesubTree := (DG 3 0)
private theorem d398_ok : checkDesubTree certSigmaS10Tbl lst_1515 ((A0.setP 0 2).setS 2 0) d398 = true := rfl
private def d393_l0 : List DesubTree := d398 :: d393_l1
private theorem d393_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1515 (A0.setP 0 2) 2 T 0 d393_l0 = true := checkDesubChildren_cons_of d398_ok d393_l1_ok
private def d393 : DesubTree := BS 2 d393_l0
private theorem d393_ok : checkDesubTree certSigmaS10Tbl lst_1515 (A0.setP 0 2) d393 = true := checkDesubTree_branchS_of rfl d393_l0_ok
private def d392_l2 : List DesubTree := d393 :: d392_tl
private theorem d392_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1515 A0 0 F 2 d392_l2 = true := checkDesubChildren_cons_of d393_ok d392_tl_ok
private def d399 : DesubTree := (DR 0)
private theorem d399_ok : checkDesubTree certSigmaS10Tbl lst_1515 (A0.setP 0 1) d399 = true := rfl
private def d392_l1 : List DesubTree := d399 :: d392_l2
private theorem d392_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1515 A0 0 F 1 d392_l1 = true := checkDesubChildren_cons_of d399_ok d392_l2_ok
private def d400 : DesubTree := (DR 0)
private theorem d400_ok : checkDesubTree certSigmaS10Tbl lst_1515 (A0.setP 0 0) d400 = true := rfl
private def d392_l0 : List DesubTree := d400 :: d392_l1
private theorem d392_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1515 A0 0 F 0 d392_l0 = true := checkDesubChildren_cons_of d400_ok d392_l1_ok
private def d392 : DesubTree := BP 0 d392_l0
private theorem d392_ok : checkDesubTree certSigmaS10Tbl lst_1515 A0 d392 = true := checkDesubTree_branchP_of rfl d392_l0_ok
private def h403 : HereWit := (HS (SW 3791 1 0 0 0 [8,4,6,5,7,0,2,3,1]))
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_1515 2 [F] h403 = true := rfl
private def t404 : ShortTree := (PL 6 1)
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [F,F] t404 = true := rfl
private def t405 : ShortTree := (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 6)) (SN (some (DF 6)) (PL 3 1) (PL 6 1)) (PL 6 1))) PF) PF))
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [F,T] t405 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t405
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [F] t402 = true := checkShortTree_node_of h403_ok t404_ok t405_ok
private def h407 : HereWit := (DF 3)
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T] h407 = true := rfl
private def h409 : HereWit := (DF 3)
private theorem h409_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T,F] h409 = true := rfl
private def h411 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h411_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T,F,F] h411 = true := rfl
private def t412 : ShortTree := PF
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,F] t412 = true := rfl
private def h414 : HereWit := (DF 7)
private theorem h414_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T,F,F,T] h414 = true := rfl
private def h416 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h416_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T,F,F,T,F] h416 = true := rfl
private def t417 : ShortTree := (PL 6 1)
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,F,F] t417 = true := rfl
private def t418 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF))
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,F,T] t418 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t418
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,F] t415 = true := checkShortTree_node_of h416_ok t417_ok t418_ok
private def h420 : HereWit := (DF 3)
private theorem h420_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T,F,F,T,T] h420 = true := rfl
private def h422 : HereWit := (DF 3)
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T,F,F,T,T,F] h422 = true := rfl
private def h424 : HereWit := (DF 7)
private theorem h424_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T,F,F,T,T,F,F] h424 = true := rfl
private def t425 : ShortTree := PF
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F,F,F] t425 = true := rfl
private def h427 : HereWit := (DF 3)
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T,F,F,T,T,F,F,T] h427 = true := rfl
private def h429 : HereWit := (DF 3)
private theorem h429_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T,F,F,T,T,F,F,T,F] h429 = true := rfl
private def h431 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 7),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h431_ok : checkHereWit certSigmaS10Tbl st_1515 2 [T,F,F,T,T,F,F,T,F,F] h431 = true := rfl
private def t432 : ShortTree := PF
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F,F,T,F,F,F] t432 = true := rfl
private def t433 : ShortTree := (SN (some (DF 6)) (SL (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 7),(DL 0),(DL 0),(DL 0)]))) (PL 6 1))
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F,F,T,F,F,T] t433 = true := rfl
private def t430 : ShortTree := SN (some h431) t432 t433
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F,F,T,F,F] t430 = true := checkShortTree_node_of h431_ok t432_ok t433_ok
private def t434 : ShortTree := PF
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F,F,T,F,T] t434 = true := rfl
private def t428 : ShortTree := SN (some h429) t430 t434
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F,F,T,F] t428 = true := checkShortTree_node_of h429_ok t430_ok t434_ok
private def t435 : ShortTree := PF
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F,F,T,T] t435 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t435
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F,F,T] t426 = true := checkShortTree_node_of h427_ok t428_ok t435_ok
private def t423 : ShortTree := SN (some h424) t425 t426
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F,F] t423 = true := checkShortTree_node_of h424_ok t425_ok t426_ok
private def t436 : ShortTree := PF
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F,T] t436 = true := rfl
private def t421 : ShortTree := SN (some h422) t423 t436
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,F] t421 = true := checkShortTree_node_of h422_ok t423_ok t436_ok
private def t437 : ShortTree := PF
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T,T] t437 = true := rfl
private def t419 : ShortTree := SN (some h420) t421 t437
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T,T] t419 = true := checkShortTree_node_of h420_ok t421_ok t437_ok
private def t413 : ShortTree := SN (some h414) t415 t419
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F,T] t413 = true := checkShortTree_node_of h414_ok t415_ok t419_ok
private def t410 : ShortTree := SN (some h411) t412 t413
private theorem t410_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,F] t410 = true := checkShortTree_node_of h411_ok t412_ok t413_ok
private def t438 : ShortTree := (PL 3 1)
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F,T] t438 = true := rfl
private def t408 : ShortTree := SN (some h409) t410 t438
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,F] t408 = true := checkShortTree_node_of h409_ok t410_ok t438_ok
private def t439 : ShortTree := (PL 3 1)
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T,T] t439 = true := rfl
private def t406 : ShortTree := SN (some h407) t408 t439
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [T] t406 = true := checkShortTree_node_of h407_ok t408_ok t439_ok
private def t401 : ShortTree := SN none t402 t406
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_1515 2 T [] t401 = true := checkShortTree_node_of rfl t402_ok t406_ok
private theorem st_1515_ok : ∃ st mv, certSigmaS10Tbl.get 1515 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1515) (mv := MF 2 T (LD d392) t401) rfl (checkSigmaMove_freeze_of rfl d392_ok t401_ok)

private def st_1516 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T] [T,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 1)
private def lst_1516 : SState := ⟨st_1516.frags, setBit4 st_1516.lmask 2⟩
private def d440_tl : List DesubTree := [(DR 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d440_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1516 A0 0 F 3 d440_tl = true := rfl
private def d441 : DesubTree := (BS 0 [(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d441_ok : checkDesubTree certSigmaS10Tbl lst_1516 (A0.setP 0 2) d441 = true := rfl
private def d440_l2 : List DesubTree := d441 :: d440_tl
private theorem d440_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1516 A0 0 F 2 d440_l2 = true := checkDesubChildren_cons_of d441_ok d440_tl_ok
private def d442 : DesubTree := (DR 0)
private theorem d442_ok : checkDesubTree certSigmaS10Tbl lst_1516 (A0.setP 0 1) d442 = true := rfl
private def d440_l1 : List DesubTree := d442 :: d440_l2
private theorem d440_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1516 A0 0 F 1 d440_l1 = true := checkDesubChildren_cons_of d442_ok d440_l2_ok
private def d443 : DesubTree := (DR 0)
private theorem d443_ok : checkDesubTree certSigmaS10Tbl lst_1516 (A0.setP 0 0) d443 = true := rfl
private def d440_l0 : List DesubTree := d443 :: d440_l1
private theorem d440_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1516 A0 0 F 0 d440_l0 = true := checkDesubChildren_cons_of d443_ok d440_l1_ok
private def d440 : DesubTree := BP 0 d440_l0
private theorem d440_ok : checkDesubTree certSigmaS10Tbl lst_1516 A0 d440 = true := checkDesubTree_branchP_of rfl d440_l0_ok
private def t444 : ShortTree := (SN none (SN (some (DF 9)) (PL 6 1) (PL 9 1)) (PL 9 1))
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_1516 2 T [] t444 = true := rfl
private theorem st_1516_ok : ∃ st mv, certSigmaS10Tbl.get 1516 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1516) (mv := MF 2 T (LD d440) t444) rfl (checkSigmaMove_freeze_of rfl d440_ok t444_ok)

private def st_1517 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T] [T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 1)
private def lst_1517 : SState := ⟨st_1517.frags, setBit4 st_1517.lmask 2⟩
private def d445_tl : List DesubTree := [(DR 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DR 7)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1517 A0 0 F 3 d445_tl = true := rfl
private def d446 : DesubTree := (BS 0 [(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d446_ok : checkDesubTree certSigmaS10Tbl lst_1517 (A0.setP 0 2) d446 = true := rfl
private def d445_l2 : List DesubTree := d446 :: d445_tl
private theorem d445_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1517 A0 0 F 2 d445_l2 = true := checkDesubChildren_cons_of d446_ok d445_tl_ok
private def d447 : DesubTree := (DR 0)
private theorem d447_ok : checkDesubTree certSigmaS10Tbl lst_1517 (A0.setP 0 1) d447 = true := rfl
private def d445_l1 : List DesubTree := d447 :: d445_l2
private theorem d445_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1517 A0 0 F 1 d445_l1 = true := checkDesubChildren_cons_of d447_ok d445_l2_ok
private def d448 : DesubTree := (DR 0)
private theorem d448_ok : checkDesubTree certSigmaS10Tbl lst_1517 (A0.setP 0 0) d448 = true := rfl
private def d445_l0 : List DesubTree := d448 :: d445_l1
private theorem d445_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1517 A0 0 F 0 d445_l0 = true := checkDesubChildren_cons_of d448_ok d445_l1_ok
private def d445 : DesubTree := BP 0 d445_l0
private theorem d445_ok : checkDesubTree certSigmaS10Tbl lst_1517 A0 d445 = true := checkDesubTree_branchP_of rfl d445_l0_ok
private def h451 : HereWit := (DF 9)
private theorem h451_ok : checkHereWit certSigmaS10Tbl st_1517 2 [F] h451 = true := rfl
private def h453 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h453_ok : checkHereWit certSigmaS10Tbl st_1517 2 [F,F] h453 = true := rfl
private def t454 : ShortTree := PF
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F,F,F] t454 = true := rfl
private def h456 : HereWit := (DF 7)
private theorem h456_ok : checkHereWit certSigmaS10Tbl st_1517 2 [F,F,T] h456 = true := rfl
private def h458 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h458_ok : checkHereWit certSigmaS10Tbl st_1517 2 [F,F,T,F] h458 = true := rfl
private def h460 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h460_ok : checkHereWit certSigmaS10Tbl st_1517 2 [F,F,T,F,F] h460 = true := rfl
private def t461 : ShortTree := PF
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F,F,T,F,F,F] t461 = true := rfl
private def t462 : ShortTree := (SN (some (DF 7)) (SN (some (DF 9)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SL (DF 7))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF)) PF) PF))
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F,F,T,F,F,T] t462 = true := rfl
private def t459 : ShortTree := SN (some h460) t461 t462
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F,F,T,F,F] t459 = true := checkShortTree_node_of h460_ok t461_ok t462_ok
private def t463 : ShortTree := (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (PL 9 1) (SN (some (DF 3)) (SN (some (DF 3)) (SL (DF 7)) PF) PF))) PF) PF))
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F,F,T,F,T] t463 = true := rfl
private def t457 : ShortTree := SN (some h458) t459 t463
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F,F,T,F] t457 = true := checkShortTree_node_of h458_ok t459_ok t463_ok
private def t464 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 7)) (SN (some (DF 9)) PF (SL (DF 7))) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)) PF) PF)
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F,F,T,T] t464 = true := rfl
private def t455 : ShortTree := SN (some h456) t457 t464
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F,F,T] t455 = true := checkShortTree_node_of h456_ok t457_ok t464_ok
private def t452 : ShortTree := SN (some h453) t454 t455
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F,F] t452 = true := checkShortTree_node_of h453_ok t454_ok t455_ok
private def t465 : ShortTree := (PL 9 1)
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F,T] t465 = true := rfl
private def t450 : ShortTree := SN (some h451) t452 t465
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [F] t450 = true := checkShortTree_node_of h451_ok t452_ok t465_ok
private def t466 : ShortTree := (PL 9 1)
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [T] t466 = true := rfl
private def t449 : ShortTree := SN none t450 t466
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_1517 2 T [] t449 = true := checkShortTree_node_of rfl t450_ok t466_ok
private theorem st_1517_ok : ∃ st mv, certSigmaS10Tbl.get 1517 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1517) (mv := MF 2 T (LD d445) t449) rfl (checkSigmaMove_freeze_of rfl d445_ok t449_ok)

private def sl9 : List SigmaMove := [
  (MF 1 F (LD (BP 1 [(DR 4),(DR 4),(DR 4),(DR 5),(DR 4),(DR 5),(DR 4),(DR 4),(DR 5)])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 7)) (PR 4 0) (SN (some (DF 3)) (SN (some (DF 4)) (PR 5 0) (PR 4 0)) PF))) (PR 4 0)) (PR 5 0))),
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 5),(DR 4),(DR 4),(DR 5)])) (SN none (PL 4 0) (PL 7 1))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 1518 sl9 = true := rfl

private def st_1521 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[F],[F]] [F] [])] 3)
private def h469 : HereWit := (DF 1)
private theorem h469_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F] h469 = true := rfl
private def t470 : ShortTree := (PR 1 2)
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F] t470 = true := rfl
private def h472_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,T,F,F] [F,T,F]),(SF [3] [] [F,T,F,F] [F,T,F]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,T,F,F]] [F] [])] 3)
private def d473_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d473_tl_ok : checkDesubChildren certSigmaS10Tbl h472_st A0 0 T 9 d473_tl = true := rfl
private def d474 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d474_ok : checkDesubTree certSigmaS10Tbl h472_st (A0.setS 0 8) d474 = true := rfl
private def d473_l8 : List DesubTree := d474 :: d473_tl
private theorem d473_l8_ok : checkDesubChildren certSigmaS10Tbl h472_st A0 0 T 8 d473_l8 = true := checkDesubChildren_cons_of d474_ok d473_tl_ok
private def d475 : DesubTree := (DL 0)
private theorem d475_ok : checkDesubTree certSigmaS10Tbl h472_st (A0.setS 0 7) d475 = true := rfl
private def d473_l7 : List DesubTree := d475 :: d473_l8
private theorem d473_l7_ok : checkDesubChildren certSigmaS10Tbl h472_st A0 0 T 7 d473_l7 = true := checkDesubChildren_cons_of d475_ok d473_l8_ok
private def d476 : DesubTree := (DL 6)
private theorem d476_ok : checkDesubTree certSigmaS10Tbl h472_st (A0.setS 0 6) d476 = true := rfl
private def d473_l6 : List DesubTree := d476 :: d473_l7
private theorem d473_l6_ok : checkDesubChildren certSigmaS10Tbl h472_st A0 0 T 6 d473_l6 = true := checkDesubChildren_cons_of d476_ok d473_l7_ok
private def d477 : DesubTree := (DL 6)
private theorem d477_ok : checkDesubTree certSigmaS10Tbl h472_st (A0.setS 0 5) d477 = true := rfl
private def d473_l5 : List DesubTree := d477 :: d473_l6
private theorem d473_l5_ok : checkDesubChildren certSigmaS10Tbl h472_st A0 0 T 5 d473_l5 = true := checkDesubChildren_cons_of d477_ok d473_l6_ok
private def d478 : DesubTree := (DL 0)
private theorem d478_ok : checkDesubTree certSigmaS10Tbl h472_st (A0.setS 0 4) d478 = true := rfl
private def d473_l4 : List DesubTree := d478 :: d473_l5
private theorem d473_l4_ok : checkDesubChildren certSigmaS10Tbl h472_st A0 0 T 4 d473_l4 = true := checkDesubChildren_cons_of d478_ok d473_l5_ok
private def d479 : DesubTree := (DL 6)
private theorem d479_ok : checkDesubTree certSigmaS10Tbl h472_st (A0.setS 0 3) d479 = true := rfl
private def d473_l3 : List DesubTree := d479 :: d473_l4
private theorem d473_l3_ok : checkDesubChildren certSigmaS10Tbl h472_st A0 0 T 3 d473_l3 = true := checkDesubChildren_cons_of d479_ok d473_l4_ok
private def d480 : DesubTree := (DL 6)
private theorem d480_ok : checkDesubTree certSigmaS10Tbl h472_st (A0.setS 0 2) d480 = true := rfl
private def d473_l2 : List DesubTree := d480 :: d473_l3
private theorem d473_l2_ok : checkDesubChildren certSigmaS10Tbl h472_st A0 0 T 2 d473_l2 = true := checkDesubChildren_cons_of d480_ok d473_l3_ok
private def d481 : DesubTree := (DL 0)
private theorem d481_ok : checkDesubTree certSigmaS10Tbl h472_st (A0.setS 0 1) d481 = true := rfl
private def d473_l1 : List DesubTree := d481 :: d473_l2
private theorem d473_l1_ok : checkDesubChildren certSigmaS10Tbl h472_st A0 0 T 1 d473_l1 = true := checkDesubChildren_cons_of d481_ok d473_l2_ok
private def d482 : DesubTree := (DL 0)
private theorem d482_ok : checkDesubTree certSigmaS10Tbl h472_st (A0.setS 0 0) d482 = true := rfl
private def d473_l0 : List DesubTree := d482 :: d473_l1
private theorem d473_l0_ok : checkDesubChildren certSigmaS10Tbl h472_st A0 0 T 0 d473_l0 = true := checkDesubChildren_cons_of d482_ok d473_l1_ok
private def d473 : DesubTree := BS 0 d473_l0
private theorem d473_ok : checkDesubTree certSigmaS10Tbl h472_st A0 d473 = true := checkDesubTree_branchS_of rfl d473_l0_ok
private def h472 : HereWit := HD d473
private theorem h472_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F] h472 = true := checkHereWit_deadDesub_of (st' := h472_st) rfl d473_ok
private def h484_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [3] [] [F,F,T,F,F] [F,F,T,F]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,F,T,F,F]] [F] [])] 3)
private def d485_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d485_tl_ok : checkDesubChildren certSigmaS10Tbl h484_st A0 0 T 9 d485_tl = true := rfl
private def d486 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d486_ok : checkDesubTree certSigmaS10Tbl h484_st (A0.setS 0 8) d486 = true := rfl
private def d485_l8 : List DesubTree := d486 :: d485_tl
private theorem d485_l8_ok : checkDesubChildren certSigmaS10Tbl h484_st A0 0 T 8 d485_l8 = true := checkDesubChildren_cons_of d486_ok d485_tl_ok
private def d487 : DesubTree := (DL 0)
private theorem d487_ok : checkDesubTree certSigmaS10Tbl h484_st (A0.setS 0 7) d487 = true := rfl
private def d485_l7 : List DesubTree := d487 :: d485_l8
private theorem d485_l7_ok : checkDesubChildren certSigmaS10Tbl h484_st A0 0 T 7 d485_l7 = true := checkDesubChildren_cons_of d487_ok d485_l8_ok
private def d488 : DesubTree := (DL 6)
private theorem d488_ok : checkDesubTree certSigmaS10Tbl h484_st (A0.setS 0 6) d488 = true := rfl
private def d485_l6 : List DesubTree := d488 :: d485_l7
private theorem d485_l6_ok : checkDesubChildren certSigmaS10Tbl h484_st A0 0 T 6 d485_l6 = true := checkDesubChildren_cons_of d488_ok d485_l7_ok
private def d489 : DesubTree := (DL 6)
private theorem d489_ok : checkDesubTree certSigmaS10Tbl h484_st (A0.setS 0 5) d489 = true := rfl
private def d485_l5 : List DesubTree := d489 :: d485_l6
private theorem d485_l5_ok : checkDesubChildren certSigmaS10Tbl h484_st A0 0 T 5 d485_l5 = true := checkDesubChildren_cons_of d489_ok d485_l6_ok
private def d490 : DesubTree := (DL 0)
private theorem d490_ok : checkDesubTree certSigmaS10Tbl h484_st (A0.setS 0 4) d490 = true := rfl
private def d485_l4 : List DesubTree := d490 :: d485_l5
private theorem d485_l4_ok : checkDesubChildren certSigmaS10Tbl h484_st A0 0 T 4 d485_l4 = true := checkDesubChildren_cons_of d490_ok d485_l5_ok
private def d491 : DesubTree := (DL 6)
private theorem d491_ok : checkDesubTree certSigmaS10Tbl h484_st (A0.setS 0 3) d491 = true := rfl
private def d485_l3 : List DesubTree := d491 :: d485_l4
private theorem d485_l3_ok : checkDesubChildren certSigmaS10Tbl h484_st A0 0 T 3 d485_l3 = true := checkDesubChildren_cons_of d491_ok d485_l4_ok
private def d492 : DesubTree := (DL 6)
private theorem d492_ok : checkDesubTree certSigmaS10Tbl h484_st (A0.setS 0 2) d492 = true := rfl
private def d485_l2 : List DesubTree := d492 :: d485_l3
private theorem d485_l2_ok : checkDesubChildren certSigmaS10Tbl h484_st A0 0 T 2 d485_l2 = true := checkDesubChildren_cons_of d492_ok d485_l3_ok
private def d493 : DesubTree := (DL 0)
private theorem d493_ok : checkDesubTree certSigmaS10Tbl h484_st (A0.setS 0 1) d493 = true := rfl
private def d485_l1 : List DesubTree := d493 :: d485_l2
private theorem d485_l1_ok : checkDesubChildren certSigmaS10Tbl h484_st A0 0 T 1 d485_l1 = true := checkDesubChildren_cons_of d493_ok d485_l2_ok
private def d494 : DesubTree := (DL 0)
private theorem d494_ok : checkDesubTree certSigmaS10Tbl h484_st (A0.setS 0 0) d494 = true := rfl
private def d485_l0 : List DesubTree := d494 :: d485_l1
private theorem d485_l0_ok : checkDesubChildren certSigmaS10Tbl h484_st A0 0 T 0 d485_l0 = true := checkDesubChildren_cons_of d494_ok d485_l1_ok
private def d485 : DesubTree := BS 0 d485_l0
private theorem d485_ok : checkDesubTree certSigmaS10Tbl h484_st A0 d485 = true := checkDesubTree_branchS_of rfl d485_l0_ok
private def h484 : HereWit := HD d485
private theorem h484_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F] h484 = true := checkHereWit_deadDesub_of (st' := h484_st) rfl d485_ok
private def h496 : HereWit := (DF 1)
private theorem h496_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,F] h496 = true := rfl
private def t497 : ShortTree := PF
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,F] t497 = true := rfl
private def h499 : HereWit := (DF 1)
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,F] h499 = true := rfl
private def t500 : ShortTree := (PR 1 2)
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,F] t500 = true := rfl
private def h502 : HereWit := (HS (SW 2360 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h502_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,F] h502 = true := rfl
private def h504_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [3] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d505_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d505_tl_ok : checkDesubChildren certSigmaS10Tbl h504_st A0 0 F 1 d505_tl = true := rfl
private def d506_tl : List DesubTree := [(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d506_tl_ok : checkDesubChildren certSigmaS10Tbl h504_st (A0.setP 0 0) 1 T 4 d506_tl = true := rfl
private def d507 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d507_ok : checkDesubTree certSigmaS10Tbl h504_st ((A0.setP 0 0).setS 1 3) d507 = true := rfl
private def d506_l3 : List DesubTree := d507 :: d506_tl
private theorem d506_l3_ok : checkDesubChildren certSigmaS10Tbl h504_st (A0.setP 0 0) 1 T 3 d506_l3 = true := checkDesubChildren_cons_of d507_ok d506_tl_ok
private def d508 : DesubTree := (DG 0 0)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl h504_st ((A0.setP 0 0).setS 1 2) d508 = true := rfl
private def d506_l2 : List DesubTree := d508 :: d506_l3
private theorem d506_l2_ok : checkDesubChildren certSigmaS10Tbl h504_st (A0.setP 0 0) 1 T 2 d506_l2 = true := checkDesubChildren_cons_of d508_ok d506_l3_ok
private def d509 : DesubTree := (DG 0 0)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl h504_st ((A0.setP 0 0).setS 1 1) d509 = true := rfl
private def d506_l1 : List DesubTree := d509 :: d506_l2
private theorem d506_l1_ok : checkDesubChildren certSigmaS10Tbl h504_st (A0.setP 0 0) 1 T 1 d506_l1 = true := checkDesubChildren_cons_of d509_ok d506_l2_ok
private def d510 : DesubTree := (DG 0 0)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl h504_st ((A0.setP 0 0).setS 1 0) d510 = true := rfl
private def d506_l0 : List DesubTree := d510 :: d506_l1
private theorem d506_l0_ok : checkDesubChildren certSigmaS10Tbl h504_st (A0.setP 0 0) 1 T 0 d506_l0 = true := checkDesubChildren_cons_of d510_ok d506_l1_ok
private def d506 : DesubTree := BS 1 d506_l0
private theorem d506_ok : checkDesubTree certSigmaS10Tbl h504_st (A0.setP 0 0) d506 = true := checkDesubTree_branchS_of rfl d506_l0_ok
private def d505_l0 : List DesubTree := d506 :: d505_tl
private theorem d505_l0_ok : checkDesubChildren certSigmaS10Tbl h504_st A0 0 F 0 d505_l0 = true := checkDesubChildren_cons_of d506_ok d505_tl_ok
private def d505 : DesubTree := BP 0 d505_l0
private theorem d505_ok : checkDesubTree certSigmaS10Tbl h504_st A0 d505 = true := checkDesubTree_branchP_of rfl d505_l0_ok
private def h504 : HereWit := HD d505
private theorem h504_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F,F,T,F] h504 = true := checkHereWit_deadDesub_of (st' := h504_st) rfl d505_ok
private def h512 : HereWit := (DF 1)
private theorem h512_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,T,F,F,T,F] h512 = true := rfl
private def t513 : ShortTree := PF
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,T,F,F,T,F] t513 = true := rfl
private def h515 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6)]))
private theorem h515_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,T,F,F,T,F] h515 = true := rfl
private def h517 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6)]))
private theorem h517_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,F,T,T,F,F,T,F] h517 = true := rfl
private def t518 : ShortTree := (SN (some (DF 1)) PF (SL (DF 1)))
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,F,T,T,F,F,T,F] t518 = true := rfl
private def t519 : ShortTree := PF
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,F,T,T,F,F,T,F] t519 = true := rfl
private def t516 : ShortTree := SN (some h517) t518 t519
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,T,F,F,T,F] t516 = true := checkShortTree_node_of h517_ok t518_ok t519_ok
private def h521_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [3] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d522_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d522_tl_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 F 4 d522_tl = true := rfl
private def d523 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0)])
private theorem d523_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setP 0 3) d523 = true := rfl
private def d522_l3 : List DesubTree := d523 :: d522_tl
private theorem d522_l3_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 F 3 d522_l3 = true := checkDesubChildren_cons_of d523_ok d522_tl_ok
private def d524 : DesubTree := (DR 6)
private theorem d524_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setP 0 2) d524 = true := rfl
private def d522_l2 : List DesubTree := d524 :: d522_l3
private theorem d522_l2_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 F 2 d522_l2 = true := checkDesubChildren_cons_of d524_ok d522_l3_ok
private def d525 : DesubTree := (DR 6)
private theorem d525_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setP 0 1) d525 = true := rfl
private def d522_l1 : List DesubTree := d525 :: d522_l2
private theorem d522_l1_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 F 1 d522_l1 = true := checkDesubChildren_cons_of d525_ok d522_l2_ok
private def d526 : DesubTree := (DR 6)
private theorem d526_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setP 0 0) d526 = true := rfl
private def d522_l0 : List DesubTree := d526 :: d522_l1
private theorem d522_l0_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 F 0 d522_l0 = true := checkDesubChildren_cons_of d526_ok d522_l1_ok
private def d522 : DesubTree := BP 0 d522_l0
private theorem d522_ok : checkDesubTree certSigmaS10Tbl h521_st A0 d522 = true := checkDesubTree_branchP_of rfl d522_l0_ok
private def h521 : HereWit := HD d522
private theorem h521_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,T,F,F,T,F] h521 = true := checkHereWit_deadDesub_of (st' := h521_st) rfl d522_ok
private def t527 : ShortTree := (SN (some (DF 1)) PF (SL (HS (SW 2361 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))))
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,T,F,F,T,F] t527 = true := rfl
private def t528 : ShortTree := PF
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,T,F,F,T,F] t528 = true := rfl
private def t520 : ShortTree := SN (some h521) t527 t528
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,T,F,F,T,F] t520 = true := checkShortTree_node_of h521_ok t527_ok t528_ok
private def t514 : ShortTree := SN (some h515) t516 t520
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,T,F,F,T,F] t514 = true := checkShortTree_node_of h515_ok t516_ok t520_ok
private def t511 : ShortTree := SN (some h512) t513 t514
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F,F,T,F] t511 = true := checkShortTree_node_of h512_ok t513_ok t514_ok
private def t529 : ShortTree := (PR 1 2)
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F,F,T,F] t529 = true := rfl
private def t503 : ShortTree := SN (some h504) t511 t529
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,F] t503 = true := checkShortTree_node_of h504_ok t511_ok t529_ok
private def t530 : ShortTree := PF
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,F] t530 = true := rfl
private def t501 : ShortTree := SN (some h502) t503 t530
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,F] t501 = true := checkShortTree_node_of h502_ok t503_ok t530_ok
private def t498 : ShortTree := SN (some h499) t500 t501
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,F] t498 = true := checkShortTree_node_of h499_ok t500_ok t501_ok
private def t495 : ShortTree := SN (some h496) t497 t498
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F] t495 = true := checkShortTree_node_of h496_ok t497_ok t498_ok
private def t531 : ShortTree := PF
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F] t531 = true := rfl
private def t483 : ShortTree := SN (some h484) t495 t531
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F] t483 = true := checkShortTree_node_of h484_ok t495_ok t531_ok
private def h533_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,T,T,F,F] [F,T,T,F]),(SF [3] [] [F,T,T,F,F] [F,T,T,F]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,T,T,F,F]] [F] [])] 3)
private def d534_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d534_tl_ok : checkDesubChildren certSigmaS10Tbl h533_st A0 0 F 4 d534_tl = true := rfl
private def d535 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0)])
private theorem d535_ok : checkDesubTree certSigmaS10Tbl h533_st (A0.setP 0 3) d535 = true := rfl
private def d534_l3 : List DesubTree := d535 :: d534_tl
private theorem d534_l3_ok : checkDesubChildren certSigmaS10Tbl h533_st A0 0 F 3 d534_l3 = true := checkDesubChildren_cons_of d535_ok d534_tl_ok
private def d536 : DesubTree := (DR 6)
private theorem d536_ok : checkDesubTree certSigmaS10Tbl h533_st (A0.setP 0 2) d536 = true := rfl
private def d534_l2 : List DesubTree := d536 :: d534_l3
private theorem d534_l2_ok : checkDesubChildren certSigmaS10Tbl h533_st A0 0 F 2 d534_l2 = true := checkDesubChildren_cons_of d536_ok d534_l3_ok
private def d537_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d537_tl_ok : checkDesubChildren certSigmaS10Tbl h533_st (A0.setP 0 1) 1 T 6 d537_tl = true := rfl
private def d538 : DesubTree := (DG 0 0)
private theorem d538_ok : checkDesubTree certSigmaS10Tbl h533_st ((A0.setP 0 1).setS 1 5) d538 = true := rfl
private def d537_l5 : List DesubTree := d538 :: d537_tl
private theorem d537_l5_ok : checkDesubChildren certSigmaS10Tbl h533_st (A0.setP 0 1) 1 T 5 d537_l5 = true := checkDesubChildren_cons_of d538_ok d537_tl_ok
private def d539 : DesubTree := (DG 0 0)
private theorem d539_ok : checkDesubTree certSigmaS10Tbl h533_st ((A0.setP 0 1).setS 1 4) d539 = true := rfl
private def d537_l4 : List DesubTree := d539 :: d537_l5
private theorem d537_l4_ok : checkDesubChildren certSigmaS10Tbl h533_st (A0.setP 0 1) 1 T 4 d537_l4 = true := checkDesubChildren_cons_of d539_ok d537_l5_ok
private def d540 : DesubTree := (DG 0 0)
private theorem d540_ok : checkDesubTree certSigmaS10Tbl h533_st ((A0.setP 0 1).setS 1 3) d540 = true := rfl
private def d537_l3 : List DesubTree := d540 :: d537_l4
private theorem d537_l3_ok : checkDesubChildren certSigmaS10Tbl h533_st (A0.setP 0 1) 1 T 3 d537_l3 = true := checkDesubChildren_cons_of d540_ok d537_l4_ok
private def d541 : DesubTree := (DG 0 0)
private theorem d541_ok : checkDesubTree certSigmaS10Tbl h533_st ((A0.setP 0 1).setS 1 2) d541 = true := rfl
private def d537_l2 : List DesubTree := d541 :: d537_l3
private theorem d537_l2_ok : checkDesubChildren certSigmaS10Tbl h533_st (A0.setP 0 1) 1 T 2 d537_l2 = true := checkDesubChildren_cons_of d541_ok d537_l3_ok
private def d542 : DesubTree := (DG 0 0)
private theorem d542_ok : checkDesubTree certSigmaS10Tbl h533_st ((A0.setP 0 1).setS 1 1) d542 = true := rfl
private def d537_l1 : List DesubTree := d542 :: d537_l2
private theorem d537_l1_ok : checkDesubChildren certSigmaS10Tbl h533_st (A0.setP 0 1) 1 T 1 d537_l1 = true := checkDesubChildren_cons_of d542_ok d537_l2_ok
private def d543 : DesubTree := (DG 0 0)
private theorem d543_ok : checkDesubTree certSigmaS10Tbl h533_st ((A0.setP 0 1).setS 1 0) d543 = true := rfl
private def d537_l0 : List DesubTree := d543 :: d537_l1
private theorem d537_l0_ok : checkDesubChildren certSigmaS10Tbl h533_st (A0.setP 0 1) 1 T 0 d537_l0 = true := checkDesubChildren_cons_of d543_ok d537_l1_ok
private def d537 : DesubTree := BS 1 d537_l0
private theorem d537_ok : checkDesubTree certSigmaS10Tbl h533_st (A0.setP 0 1) d537 = true := checkDesubTree_branchS_of rfl d537_l0_ok
private def d534_l1 : List DesubTree := d537 :: d534_l2
private theorem d534_l1_ok : checkDesubChildren certSigmaS10Tbl h533_st A0 0 F 1 d534_l1 = true := checkDesubChildren_cons_of d537_ok d534_l2_ok
private def d544 : DesubTree := (DR 6)
private theorem d544_ok : checkDesubTree certSigmaS10Tbl h533_st (A0.setP 0 0) d544 = true := rfl
private def d534_l0 : List DesubTree := d544 :: d534_l1
private theorem d534_l0_ok : checkDesubChildren certSigmaS10Tbl h533_st A0 0 F 0 d534_l0 = true := checkDesubChildren_cons_of d544_ok d534_l1_ok
private def d534 : DesubTree := BP 0 d534_l0
private theorem d534_ok : checkDesubTree certSigmaS10Tbl h533_st A0 d534 = true := checkDesubTree_branchP_of rfl d534_l0_ok
private def h533 : HereWit := HD d534
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F] h533 = true := checkHereWit_deadDesub_of (st' := h533_st) rfl d534_ok
private def h546 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h546_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F] h546 = true := rfl
private def h548 : HereWit := (DF 1)
private theorem h548_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,T,F] h548 = true := rfl
private def t549 : ShortTree := PF
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,T,F] t549 = true := rfl
private def h551 : HereWit := (HS (SW 2362 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h551_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,T,F] h551 = true := rfl
private def h553 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h553_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,F,T,T,F] h553 = true := rfl
private def h555 : HereWit := (DF 1)
private theorem h555_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,F,F,T,T,F] h555 = true := rfl
private def t556 : ShortTree := PF
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,F,F,T,T,F] t556 = true := rfl
private def h558 : HereWit := (DF 1)
private theorem h558_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,F,F,T,T,F] h558 = true := rfl
private def t559 : ShortTree := PF
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,F,F,T,T,F] t559 = true := rfl
private def h561 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h561_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,F,F,T,T,F] h561 = true := rfl
private def h563 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h563_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F,F,T,F,F,T,T,F] h563 = true := rfl
private def t564 : ShortTree := (SL (DF 1))
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F,F,T,F,F,T,T,F] t564 = true := rfl
private def t565 : ShortTree := PF
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F,F,T,F,F,T,T,F] t565 = true := rfl
private def t562 : ShortTree := SN (some h563) t564 t565
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,F,F,T,T,F] t562 = true := checkShortTree_node_of h563_ok t564_ok t565_ok
private def t566 : ShortTree := PF
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,F,F,T,T,F] t566 = true := rfl
private def t560 : ShortTree := SN (some h561) t562 t566
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,F,F,T,T,F] t560 = true := checkShortTree_node_of h561_ok t562_ok t566_ok
private def t557 : ShortTree := SN (some h558) t559 t560
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,F,F,T,T,F] t557 = true := checkShortTree_node_of h558_ok t559_ok t560_ok
private def t554 : ShortTree := SN (some h555) t556 t557
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,F,T,T,F] t554 = true := checkShortTree_node_of h555_ok t556_ok t557_ok
private def t567 : ShortTree := PF
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,F,T,T,F] t567 = true := rfl
private def t552 : ShortTree := SN (some h553) t554 t567
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,T,F] t552 = true := checkShortTree_node_of h553_ok t554_ok t567_ok
private def h569 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h569_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,T,F] h569 = true := rfl
private def h571 : HereWit := (DF 1)
private theorem h571_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F,F,T,T,F] h571 = true := rfl
private def t572 : ShortTree := PF
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F,F,T,T,F] t572 = true := rfl
private def h574 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h574_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,T,T,F,F,T,T,F] h574 = true := rfl
private def h576 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,T,T,F,F,T,T,F] h576 = true := rfl
private def t577 : ShortTree := (SN (some (DF 1)) PF (SL (HS (SW 2363 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))))
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,T,T,F,F,T,T,F] t577 = true := rfl
private def t578 : ShortTree := PF
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,T,T,F,F,T,T,F] t578 = true := rfl
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,T,T,F,F,T,T,F] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def t579 : ShortTree := PF
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,T,T,F,F,T,T,F] t579 = true := rfl
private def t573 : ShortTree := SN (some h574) t575 t579
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F,F,T,T,F] t573 = true := checkShortTree_node_of h574_ok t575_ok t579_ok
private def t570 : ShortTree := SN (some h571) t572 t573
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,T,F] t570 = true := checkShortTree_node_of h571_ok t572_ok t573_ok
private def t580 : ShortTree := PF
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,T,F] t580 = true := rfl
private def t568 : ShortTree := SN (some h569) t570 t580
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,T,F] t568 = true := checkShortTree_node_of h569_ok t570_ok t580_ok
private def t550 : ShortTree := SN (some h551) t552 t568
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,T,F] t550 = true := checkShortTree_node_of h551_ok t552_ok t568_ok
private def t547 : ShortTree := SN (some h548) t549 t550
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F] t547 = true := checkShortTree_node_of h548_ok t549_ok t550_ok
private def h582 : HereWit := (HS (SW 2364 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h582_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,T,T,F] h582 = true := rfl
private def h584_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [3] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d585_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS10Tbl h584_st A0 0 F 1 d585_tl = true := rfl
private def d586_tl : List DesubTree := [(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d586_tl_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 0 0) 1 T 4 d586_tl = true := rfl
private def d587 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d587_ok : checkDesubTree certSigmaS10Tbl h584_st ((A0.setP 0 0).setS 1 3) d587 = true := rfl
private def d586_l3 : List DesubTree := d587 :: d586_tl
private theorem d586_l3_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 0 0) 1 T 3 d586_l3 = true := checkDesubChildren_cons_of d587_ok d586_tl_ok
private def d588 : DesubTree := (DG 0 0)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl h584_st ((A0.setP 0 0).setS 1 2) d588 = true := rfl
private def d586_l2 : List DesubTree := d588 :: d586_l3
private theorem d586_l2_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 0 0) 1 T 2 d586_l2 = true := checkDesubChildren_cons_of d588_ok d586_l3_ok
private def d589 : DesubTree := (DG 0 0)
private theorem d589_ok : checkDesubTree certSigmaS10Tbl h584_st ((A0.setP 0 0).setS 1 1) d589 = true := rfl
private def d586_l1 : List DesubTree := d589 :: d586_l2
private theorem d586_l1_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 0 0) 1 T 1 d586_l1 = true := checkDesubChildren_cons_of d589_ok d586_l2_ok
private def d590 : DesubTree := (DG 0 0)
private theorem d590_ok : checkDesubTree certSigmaS10Tbl h584_st ((A0.setP 0 0).setS 1 0) d590 = true := rfl
private def d586_l0 : List DesubTree := d590 :: d586_l1
private theorem d586_l0_ok : checkDesubChildren certSigmaS10Tbl h584_st (A0.setP 0 0) 1 T 0 d586_l0 = true := checkDesubChildren_cons_of d590_ok d586_l1_ok
private def d586 : DesubTree := BS 1 d586_l0
private theorem d586_ok : checkDesubTree certSigmaS10Tbl h584_st (A0.setP 0 0) d586 = true := checkDesubTree_branchS_of rfl d586_l0_ok
private def d585_l0 : List DesubTree := d586 :: d585_tl
private theorem d585_l0_ok : checkDesubChildren certSigmaS10Tbl h584_st A0 0 F 0 d585_l0 = true := checkDesubChildren_cons_of d586_ok d585_tl_ok
private def d585 : DesubTree := BP 0 d585_l0
private theorem d585_ok : checkDesubTree certSigmaS10Tbl h584_st A0 d585 = true := checkDesubTree_branchP_of rfl d585_l0_ok
private def h584 : HereWit := HD d585
private theorem h584_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,T,T,F] h584 = true := checkHereWit_deadDesub_of (st' := h584_st) rfl d585_ok
private def h592 : HereWit := (DF 1)
private theorem h592_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,F,T,T,F] h592 = true := rfl
private def t593 : ShortTree := PF
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,F,T,T,F] t593 = true := rfl
private def h595_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [3] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d596_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]
private theorem d596_tl_ok : checkDesubChildren certSigmaS10Tbl h595_st A0 0 F 4 d596_tl = true := rfl
private def d597 : DesubTree := (DR 6)
private theorem d597_ok : checkDesubTree certSigmaS10Tbl h595_st (A0.setP 0 3) d597 = true := rfl
private def d596_l3 : List DesubTree := d597 :: d596_tl
private theorem d596_l3_ok : checkDesubChildren certSigmaS10Tbl h595_st A0 0 F 3 d596_l3 = true := checkDesubChildren_cons_of d597_ok d596_tl_ok
private def d598 : DesubTree := (DR 6)
private theorem d598_ok : checkDesubTree certSigmaS10Tbl h595_st (A0.setP 0 2) d598 = true := rfl
private def d596_l2 : List DesubTree := d598 :: d596_l3
private theorem d596_l2_ok : checkDesubChildren certSigmaS10Tbl h595_st A0 0 F 2 d596_l2 = true := checkDesubChildren_cons_of d598_ok d596_l3_ok
private def d599 : DesubTree := (DR 6)
private theorem d599_ok : checkDesubTree certSigmaS10Tbl h595_st (A0.setP 0 1) d599 = true := rfl
private def d596_l1 : List DesubTree := d599 :: d596_l2
private theorem d596_l1_ok : checkDesubChildren certSigmaS10Tbl h595_st A0 0 F 1 d596_l1 = true := checkDesubChildren_cons_of d599_ok d596_l2_ok
private def d600 : DesubTree := (DR 6)
private theorem d600_ok : checkDesubTree certSigmaS10Tbl h595_st (A0.setP 0 0) d600 = true := rfl
private def d596_l0 : List DesubTree := d600 :: d596_l1
private theorem d596_l0_ok : checkDesubChildren certSigmaS10Tbl h595_st A0 0 F 0 d596_l0 = true := checkDesubChildren_cons_of d600_ok d596_l1_ok
private def d596 : DesubTree := BP 0 d596_l0
private theorem d596_ok : checkDesubTree certSigmaS10Tbl h595_st A0 d596 = true := checkDesubTree_branchP_of rfl d596_l0_ok
private def h595 : HereWit := HD d596
private theorem h595_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,F,T,T,F] h595 = true := checkHereWit_deadDesub_of (st' := h595_st) rfl d596_ok
private def h602_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [3] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d603_tl : List DesubTree := [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d603_tl_ok : checkDesubChildren certSigmaS10Tbl h602_st A0 0 F 4 d603_tl = true := rfl
private def d604 : DesubTree := (DR 6)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl h602_st (A0.setP 0 3) d604 = true := rfl
private def d603_l3 : List DesubTree := d604 :: d603_tl
private theorem d603_l3_ok : checkDesubChildren certSigmaS10Tbl h602_st A0 0 F 3 d603_l3 = true := checkDesubChildren_cons_of d604_ok d603_tl_ok
private def d605 : DesubTree := (DR 6)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl h602_st (A0.setP 0 2) d605 = true := rfl
private def d603_l2 : List DesubTree := d605 :: d603_l3
private theorem d603_l2_ok : checkDesubChildren certSigmaS10Tbl h602_st A0 0 F 2 d603_l2 = true := checkDesubChildren_cons_of d605_ok d603_l3_ok
private def d606 : DesubTree := (DR 6)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl h602_st (A0.setP 0 1) d606 = true := rfl
private def d603_l1 : List DesubTree := d606 :: d603_l2
private theorem d603_l1_ok : checkDesubChildren certSigmaS10Tbl h602_st A0 0 F 1 d603_l1 = true := checkDesubChildren_cons_of d606_ok d603_l2_ok
private def d607 : DesubTree := (DR 6)
private theorem d607_ok : checkDesubTree certSigmaS10Tbl h602_st (A0.setP 0 0) d607 = true := rfl
private def d603_l0 : List DesubTree := d607 :: d603_l1
private theorem d603_l0_ok : checkDesubChildren certSigmaS10Tbl h602_st A0 0 F 0 d603_l0 = true := checkDesubChildren_cons_of d607_ok d603_l1_ok
private def d603 : DesubTree := BP 0 d603_l0
private theorem d603_ok : checkDesubTree certSigmaS10Tbl h602_st A0 d603 = true := checkDesubTree_branchP_of rfl d603_l0_ok
private def h602 : HereWit := HD d603
private theorem h602_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,F,T,F,T,T,F] h602 = true := checkHereWit_deadDesub_of (st' := h602_st) rfl d603_ok
private def t608 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (HS (SW 2365 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))))
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,F,T,F,T,T,F] t608 = true := rfl
private def t609 : ShortTree := PF
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,F,T,F,T,T,F] t609 = true := rfl
private def t601 : ShortTree := SN (some h602) t608 t609
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,F,T,T,F] t601 = true := checkShortTree_node_of h602_ok t608_ok t609_ok
private def h611 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h611_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,F,T,T,F] h611 = true := rfl
private def h613 : HereWit := (DF 1)
private theorem h613_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F,F,T,F,T,T,F] h613 = true := rfl
private def t614 : ShortTree := PF
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F,F,T,F,T,T,F] t614 = true := rfl
private def h616 : HereWit := (HS (SW 2366 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h616_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,T,T,F,F,T,F,T,T,F] h616 = true := rfl
private def t617 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])))
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,T,T,F,F,T,F,T,T,F] t617 = true := rfl
private def t618 : ShortTree := PF
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,T,T,F,F,T,F,T,T,F] t618 = true := rfl
private def t615 : ShortTree := SN (some h616) t617 t618
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F,F,T,F,T,T,F] t615 = true := checkShortTree_node_of h616_ok t617_ok t618_ok
private def t612 : ShortTree := SN (some h613) t614 t615
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,F,T,T,F] t612 = true := checkShortTree_node_of h613_ok t614_ok t615_ok
private def t619 : ShortTree := PF
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,F,T,T,F] t619 = true := rfl
private def t610 : ShortTree := SN (some h611) t612 t619
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,F,T,T,F] t610 = true := checkShortTree_node_of h611_ok t612_ok t619_ok
private def t594 : ShortTree := SN (some h595) t601 t610
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,F,T,T,F] t594 = true := checkShortTree_node_of h595_ok t601_ok t610_ok
private def t591 : ShortTree := SN (some h592) t593 t594
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,T,T,F] t591 = true := checkShortTree_node_of h592_ok t593_ok t594_ok
private def t620 : ShortTree := PF
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,T,T,F] t620 = true := rfl
private def t583 : ShortTree := SN (some h584) t591 t620
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,T,T,F] t583 = true := checkShortTree_node_of h584_ok t591_ok t620_ok
private def t621 : ShortTree := PF
private theorem t621_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,T,T,F] t621 = true := rfl
private def t581 : ShortTree := SN (some h582) t583 t621
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F] t581 = true := checkShortTree_node_of h582_ok t583_ok t621_ok
private def t545 : ShortTree := SN (some h546) t547 t581
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F] t545 = true := checkShortTree_node_of h546_ok t547_ok t581_ok
private def t622 : ShortTree := PF
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F] t622 = true := rfl
private def t532 : ShortTree := SN (some h533) t545 t622
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F] t532 = true := checkShortTree_node_of h533_ok t545_ok t622_ok
private def t471 : ShortTree := SN (some h472) t483 t532
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F] t471 = true := checkShortTree_node_of h472_ok t483_ok t532_ok
private def t468 : ShortTree := SN (some h469) t470 t471
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F] t468 = true := checkShortTree_node_of h469_ok t470_ok t471_ok
private def h624 : HereWit := (HS (SW 3622 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))
private theorem h624_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T] h624 = true := rfl
private def h626_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,F,T,F] [F,F,T]),(SF [3] [] [F,F,T,F] [F,F,T]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,F,T,F]] [F] [])] 3)
private def d627_tl : List DesubTree := [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d627_tl_ok : checkDesubChildren certSigmaS10Tbl h626_st A0 0 F 4 d627_tl = true := rfl
private def d628 : DesubTree := (DR 6)
private theorem d628_ok : checkDesubTree certSigmaS10Tbl h626_st (A0.setP 0 3) d628 = true := rfl
private def d627_l3 : List DesubTree := d628 :: d627_tl
private theorem d627_l3_ok : checkDesubChildren certSigmaS10Tbl h626_st A0 0 F 3 d627_l3 = true := checkDesubChildren_cons_of d628_ok d627_tl_ok
private def d629 : DesubTree := (DR 6)
private theorem d629_ok : checkDesubTree certSigmaS10Tbl h626_st (A0.setP 0 2) d629 = true := rfl
private def d627_l2 : List DesubTree := d629 :: d627_l3
private theorem d627_l2_ok : checkDesubChildren certSigmaS10Tbl h626_st A0 0 F 2 d627_l2 = true := checkDesubChildren_cons_of d629_ok d627_l3_ok
private def d630 : DesubTree := (DR 6)
private theorem d630_ok : checkDesubTree certSigmaS10Tbl h626_st (A0.setP 0 1) d630 = true := rfl
private def d627_l1 : List DesubTree := d630 :: d627_l2
private theorem d627_l1_ok : checkDesubChildren certSigmaS10Tbl h626_st A0 0 F 1 d627_l1 = true := checkDesubChildren_cons_of d630_ok d627_l2_ok
private def d631_tl : List DesubTree := [(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d631_tl_ok : checkDesubChildren certSigmaS10Tbl h626_st (A0.setP 0 0) 1 T 4 d631_tl = true := rfl
private def d632 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)])
private theorem d632_ok : checkDesubTree certSigmaS10Tbl h626_st ((A0.setP 0 0).setS 1 3) d632 = true := rfl
private def d631_l3 : List DesubTree := d632 :: d631_tl
private theorem d631_l3_ok : checkDesubChildren certSigmaS10Tbl h626_st (A0.setP 0 0) 1 T 3 d631_l3 = true := checkDesubChildren_cons_of d632_ok d631_tl_ok
private def d633 : DesubTree := (DG 0 0)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl h626_st ((A0.setP 0 0).setS 1 2) d633 = true := rfl
private def d631_l2 : List DesubTree := d633 :: d631_l3
private theorem d631_l2_ok : checkDesubChildren certSigmaS10Tbl h626_st (A0.setP 0 0) 1 T 2 d631_l2 = true := checkDesubChildren_cons_of d633_ok d631_l3_ok
private def d634 : DesubTree := (DG 0 0)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl h626_st ((A0.setP 0 0).setS 1 1) d634 = true := rfl
private def d631_l1 : List DesubTree := d634 :: d631_l2
private theorem d631_l1_ok : checkDesubChildren certSigmaS10Tbl h626_st (A0.setP 0 0) 1 T 1 d631_l1 = true := checkDesubChildren_cons_of d634_ok d631_l2_ok
private def d635 : DesubTree := (DG 0 0)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl h626_st ((A0.setP 0 0).setS 1 0) d635 = true := rfl
private def d631_l0 : List DesubTree := d635 :: d631_l1
private theorem d631_l0_ok : checkDesubChildren certSigmaS10Tbl h626_st (A0.setP 0 0) 1 T 0 d631_l0 = true := checkDesubChildren_cons_of d635_ok d631_l1_ok
private def d631 : DesubTree := BS 1 d631_l0
private theorem d631_ok : checkDesubTree certSigmaS10Tbl h626_st (A0.setP 0 0) d631 = true := checkDesubTree_branchS_of rfl d631_l0_ok
private def d627_l0 : List DesubTree := d631 :: d627_l1
private theorem d627_l0_ok : checkDesubChildren certSigmaS10Tbl h626_st A0 0 F 0 d627_l0 = true := checkDesubChildren_cons_of d631_ok d627_l1_ok
private def d627 : DesubTree := BP 0 d627_l0
private theorem d627_ok : checkDesubTree certSigmaS10Tbl h626_st A0 d627 = true := checkDesubTree_branchP_of rfl d627_l0_ok
private def h626 : HereWit := HD d627
private theorem h626_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T] h626 = true := checkHereWit_deadDesub_of (st' := h626_st) rfl d627_ok
private def h637 : HereWit := (DF 1)
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T] h637 = true := rfl
private def t638 : ShortTree := PF
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T] t638 = true := rfl
private def h640 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h640_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T] h640 = true := rfl
private def h642 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h642_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,F,T] h642 = true := rfl
private def h644 : HereWit := (DF 1)
private theorem h644_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,F,F,T] h644 = true := rfl
private def t645 : ShortTree := PF
private theorem t645_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,F,F,T] t645 = true := rfl
private def h647 : HereWit := (DF 1)
private theorem h647_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,F,F,T] h647 = true := rfl
private def t648 : ShortTree := PF
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,F,F,T] t648 = true := rfl
private def h650 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h650_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,F,F,T] h650 = true := rfl
private def h652 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h652_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F,F,T,F,F,T] h652 = true := rfl
private def h654 : HereWit := (DF 1)
private theorem h654_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,T,F,F,T,F,F,T] h654 = true := rfl
private def t655 : ShortTree := PF
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,T,F,F,T,F,F,T] t655 = true := rfl
private def h657 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h657_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,T,F,F,T,F,F,T] h657 = true := rfl
private def t658 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)])))
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,T,F,F,T,F,F,T] t658 = true := rfl
private def t659 : ShortTree := (SL (HS (SW 2367 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,T,F,F,T,F,F,T] t659 = true := rfl
private def t656 : ShortTree := SN (some h657) t658 t659
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,T,F,F,T,F,F,T] t656 = true := checkShortTree_node_of h657_ok t658_ok t659_ok
private def t653 : ShortTree := SN (some h654) t655 t656
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F,F,T,F,F,T] t653 = true := checkShortTree_node_of h654_ok t655_ok t656_ok
private def t660 : ShortTree := PF
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F,F,T,F,F,T] t660 = true := rfl
private def t651 : ShortTree := SN (some h652) t653 t660
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,F,F,T] t651 = true := checkShortTree_node_of h652_ok t653_ok t660_ok
private def t661 : ShortTree := PF
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,F,F,T] t661 = true := rfl
private def t649 : ShortTree := SN (some h650) t651 t661
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,F,F,T] t649 = true := checkShortTree_node_of h650_ok t651_ok t661_ok
private def t646 : ShortTree := SN (some h647) t648 t649
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,F,F,T] t646 = true := checkShortTree_node_of h647_ok t648_ok t649_ok
private def t643 : ShortTree := SN (some h644) t645 t646
private theorem t643_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,F,T] t643 = true := checkShortTree_node_of h644_ok t645_ok t646_ok
private def t662 : ShortTree := PF
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,F,T] t662 = true := rfl
private def t641 : ShortTree := SN (some h642) t643 t662
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T] t641 = true := checkShortTree_node_of h642_ok t643_ok t662_ok
private def h664 : HereWit := (HS (SW 2368 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h664_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T] h664 = true := rfl
private def h666 : HereWit := (HS (SW 2369 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h666_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F,F,T] h666 = true := rfl
private def h668 : HereWit := (DF 1)
private theorem h668_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,T,F,F,T] h668 = true := rfl
private def t669 : ShortTree := PF
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,T,F,F,T] t669 = true := rfl
private def h671 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h671_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,T,F,F,T] h671 = true := rfl
private def h673 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h673_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,F,T,T,F,F,T] h673 = true := rfl
private def h675 : HereWit := (DF 1)
private theorem h675_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,F,F,T,T,F,F,T] h675 = true := rfl
private def t676 : ShortTree := PF
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,F,F,T,T,F,F,T] t676 = true := rfl
private def h678 : HereWit := (DF 1)
private theorem h678_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,F,F,T,T,F,F,T] h678 = true := rfl
private def t679 : ShortTree := PF
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,F,F,T,T,F,F,T] t679 = true := rfl
private def t680 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(DL 6),(BP 1 [(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)])))
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,F,F,T,T,F,F,T] t680 = true := rfl
private def t677 : ShortTree := SN (some h678) t679 t680
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,F,F,T,T,F,F,T] t677 = true := checkShortTree_node_of h678_ok t679_ok t680_ok
private def t674 : ShortTree := SN (some h675) t676 t677
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,F,T,T,F,F,T] t674 = true := checkShortTree_node_of h675_ok t676_ok t677_ok
private def t681 : ShortTree := PF
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,F,T,T,F,F,T] t681 = true := rfl
private def t672 : ShortTree := SN (some h673) t674 t681
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,T,F,F,T] t672 = true := checkShortTree_node_of h673_ok t674_ok t681_ok
private def h683_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [3] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d684_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d684_tl_ok : checkDesubChildren certSigmaS10Tbl h683_st A0 0 F 4 d684_tl = true := rfl
private def d685 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)])
private theorem d685_ok : checkDesubTree certSigmaS10Tbl h683_st (A0.setP 0 3) d685 = true := rfl
private def d684_l3 : List DesubTree := d685 :: d684_tl
private theorem d684_l3_ok : checkDesubChildren certSigmaS10Tbl h683_st A0 0 F 3 d684_l3 = true := checkDesubChildren_cons_of d685_ok d684_tl_ok
private def d686 : DesubTree := (DR 6)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl h683_st (A0.setP 0 2) d686 = true := rfl
private def d684_l2 : List DesubTree := d686 :: d684_l3
private theorem d684_l2_ok : checkDesubChildren certSigmaS10Tbl h683_st A0 0 F 2 d684_l2 = true := checkDesubChildren_cons_of d686_ok d684_l3_ok
private def d687 : DesubTree := (DR 6)
private theorem d687_ok : checkDesubTree certSigmaS10Tbl h683_st (A0.setP 0 1) d687 = true := rfl
private def d684_l1 : List DesubTree := d687 :: d684_l2
private theorem d684_l1_ok : checkDesubChildren certSigmaS10Tbl h683_st A0 0 F 1 d684_l1 = true := checkDesubChildren_cons_of d687_ok d684_l2_ok
private def d688 : DesubTree := (DR 6)
private theorem d688_ok : checkDesubTree certSigmaS10Tbl h683_st (A0.setP 0 0) d688 = true := rfl
private def d684_l0 : List DesubTree := d688 :: d684_l1
private theorem d684_l0_ok : checkDesubChildren certSigmaS10Tbl h683_st A0 0 F 0 d684_l0 = true := checkDesubChildren_cons_of d688_ok d684_l1_ok
private def d684 : DesubTree := BP 0 d684_l0
private theorem d684_ok : checkDesubTree certSigmaS10Tbl h683_st A0 d684 = true := checkDesubTree_branchP_of rfl d684_l0_ok
private def h683 : HereWit := HD d684
private theorem h683_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,T,F,F,T] h683 = true := checkHereWit_deadDesub_of (st' := h683_st) rfl d684_ok
private def h690 : HereWit := (DF 1)
private theorem h690_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F,F,T,T,F,F,T] h690 = true := rfl
private def t691 : ShortTree := PF
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F,F,T,T,F,F,T] t691 = true := rfl
private def h693_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [3] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d694_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d694_tl_ok : checkDesubChildren certSigmaS10Tbl h693_st A0 0 F 2 d694_tl = true := rfl
private def d695_tl : List DesubTree := [(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d695_tl_ok : checkDesubChildren certSigmaS10Tbl h693_st (A0.setP 0 1) 1 T 9 d695_tl = true := rfl
private def d696 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d696_ok : checkDesubTree certSigmaS10Tbl h693_st ((A0.setP 0 1).setS 1 8) d696 = true := rfl
private def d695_l8 : List DesubTree := d696 :: d695_tl
private theorem d695_l8_ok : checkDesubChildren certSigmaS10Tbl h693_st (A0.setP 0 1) 1 T 8 d695_l8 = true := checkDesubChildren_cons_of d696_ok d695_tl_ok
private def d697 : DesubTree := (DG 0 0)
private theorem d697_ok : checkDesubTree certSigmaS10Tbl h693_st ((A0.setP 0 1).setS 1 7) d697 = true := rfl
private def d695_l7 : List DesubTree := d697 :: d695_l8
private theorem d695_l7_ok : checkDesubChildren certSigmaS10Tbl h693_st (A0.setP 0 1) 1 T 7 d695_l7 = true := checkDesubChildren_cons_of d697_ok d695_l8_ok
private def d698 : DesubTree := (DG 0 0)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl h693_st ((A0.setP 0 1).setS 1 6) d698 = true := rfl
private def d695_l6 : List DesubTree := d698 :: d695_l7
private theorem d695_l6_ok : checkDesubChildren certSigmaS10Tbl h693_st (A0.setP 0 1) 1 T 6 d695_l6 = true := checkDesubChildren_cons_of d698_ok d695_l7_ok
private def d699 : DesubTree := (DG 0 0)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl h693_st ((A0.setP 0 1).setS 1 5) d699 = true := rfl
private def d695_l5 : List DesubTree := d699 :: d695_l6
private theorem d695_l5_ok : checkDesubChildren certSigmaS10Tbl h693_st (A0.setP 0 1) 1 T 5 d695_l5 = true := checkDesubChildren_cons_of d699_ok d695_l6_ok
private def d700 : DesubTree := (DG 0 0)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl h693_st ((A0.setP 0 1).setS 1 4) d700 = true := rfl
private def d695_l4 : List DesubTree := d700 :: d695_l5
private theorem d695_l4_ok : checkDesubChildren certSigmaS10Tbl h693_st (A0.setP 0 1) 1 T 4 d695_l4 = true := checkDesubChildren_cons_of d700_ok d695_l5_ok
private def d701 : DesubTree := (DG 0 0)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl h693_st ((A0.setP 0 1).setS 1 3) d701 = true := rfl
private def d695_l3 : List DesubTree := d701 :: d695_l4
private theorem d695_l3_ok : checkDesubChildren certSigmaS10Tbl h693_st (A0.setP 0 1) 1 T 3 d695_l3 = true := checkDesubChildren_cons_of d701_ok d695_l4_ok
private def d702 : DesubTree := (DG 0 0)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl h693_st ((A0.setP 0 1).setS 1 2) d702 = true := rfl
private def d695_l2 : List DesubTree := d702 :: d695_l3
private theorem d695_l2_ok : checkDesubChildren certSigmaS10Tbl h693_st (A0.setP 0 1) 1 T 2 d695_l2 = true := checkDesubChildren_cons_of d702_ok d695_l3_ok
private def d703 : DesubTree := (DG 0 0)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl h693_st ((A0.setP 0 1).setS 1 1) d703 = true := rfl
private def d695_l1 : List DesubTree := d703 :: d695_l2
private theorem d695_l1_ok : checkDesubChildren certSigmaS10Tbl h693_st (A0.setP 0 1) 1 T 1 d695_l1 = true := checkDesubChildren_cons_of d703_ok d695_l2_ok
private def d704 : DesubTree := (DG 0 0)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl h693_st ((A0.setP 0 1).setS 1 0) d704 = true := rfl
private def d695_l0 : List DesubTree := d704 :: d695_l1
private theorem d695_l0_ok : checkDesubChildren certSigmaS10Tbl h693_st (A0.setP 0 1) 1 T 0 d695_l0 = true := checkDesubChildren_cons_of d704_ok d695_l1_ok
private def d695 : DesubTree := BS 1 d695_l0
private theorem d695_ok : checkDesubTree certSigmaS10Tbl h693_st (A0.setP 0 1) d695 = true := checkDesubTree_branchS_of rfl d695_l0_ok
private def d694_l1 : List DesubTree := d695 :: d694_tl
private theorem d694_l1_ok : checkDesubChildren certSigmaS10Tbl h693_st A0 0 F 1 d694_l1 = true := checkDesubChildren_cons_of d695_ok d694_tl_ok
private def d705 : DesubTree := (DR 6)
private theorem d705_ok : checkDesubTree certSigmaS10Tbl h693_st (A0.setP 0 0) d705 = true := rfl
private def d694_l0 : List DesubTree := d705 :: d694_l1
private theorem d694_l0_ok : checkDesubChildren certSigmaS10Tbl h693_st A0 0 F 0 d694_l0 = true := checkDesubChildren_cons_of d705_ok d694_l1_ok
private def d694 : DesubTree := BP 0 d694_l0
private theorem d694_ok : checkDesubTree certSigmaS10Tbl h693_st A0 d694 = true := checkDesubTree_branchP_of rfl d694_l0_ok
private def h693 : HereWit := HD d694
private theorem h693_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,T,T,F,F,T,T,F,F,T] h693 = true := checkHereWit_deadDesub_of (st' := h693_st) rfl d694_ok
private def t706 : ShortTree := (SL (HS (SW 2370 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,T,T,F,F,T,T,F,F,T] t706 = true := rfl
private def t707 : ShortTree := PF
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,T,T,F,F,T,T,F,F,T] t707 = true := rfl
private def t692 : ShortTree := SN (some h693) t706 t707
private theorem t692_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F,F,T,T,F,F,T] t692 = true := checkShortTree_node_of h693_ok t706_ok t707_ok
private def t689 : ShortTree := SN (some h690) t691 t692
private theorem t689_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,T,F,F,T] t689 = true := checkShortTree_node_of h690_ok t691_ok t692_ok
private def t708 : ShortTree := PF
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,T,F,F,T] t708 = true := rfl
private def t682 : ShortTree := SN (some h683) t689 t708
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,T,F,F,T] t682 = true := checkShortTree_node_of h683_ok t689_ok t708_ok
private def t670 : ShortTree := SN (some h671) t672 t682
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,T,F,F,T] t670 = true := checkShortTree_node_of h671_ok t672_ok t682_ok
private def t667 : ShortTree := SN (some h668) t669 t670
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F,F,T] t667 = true := checkShortTree_node_of h668_ok t669_ok t670_ok
private def h710 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h710_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,T,T,F,F,T] h710 = true := rfl
private def h712 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h712_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,T,T,F,F,T] h712 = true := rfl
private def h714 : HereWit := (DF 1)
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,F,T,T,F,F,T] h714 = true := rfl
private def t715 : ShortTree := PF
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,F,T,T,F,F,T] t715 = true := rfl
private def h717 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h717_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,F,T,T,F,F,T] h717 = true := rfl
private def h719 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h719_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,F,T,F,T,T,F,F,T] h719 = true := rfl
private def t720 : ShortTree := (SL (DF 1))
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,F,T,F,T,T,F,F,T] t720 = true := rfl
private def t721 : ShortTree := PF
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,F,T,F,T,T,F,F,T] t721 = true := rfl
private def t718 : ShortTree := SN (some h719) t720 t721
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,F,T,T,F,F,T] t718 = true := checkShortTree_node_of h719_ok t720_ok t721_ok
private def t722 : ShortTree := (PR 1 2)
private theorem t722_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,F,T,T,F,F,T] t722 = true := rfl
private def t716 : ShortTree := SN (some h717) t718 t722
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,F,T,T,F,F,T] t716 = true := checkShortTree_node_of h717_ok t718_ok t722_ok
private def t713 : ShortTree := SN (some h714) t715 t716
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,T,T,F,F,T] t713 = true := checkShortTree_node_of h714_ok t715_ok t716_ok
private def t723 : ShortTree := PF
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,T,T,F,F,T] t723 = true := rfl
private def t711 : ShortTree := SN (some h712) t713 t723
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,T,T,F,F,T] t711 = true := checkShortTree_node_of h712_ok t713_ok t723_ok
private def t724 : ShortTree := PF
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,T,T,F,F,T] t724 = true := rfl
private def t709 : ShortTree := SN (some h710) t711 t724
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F,F,T] t709 = true := checkShortTree_node_of h710_ok t711_ok t724_ok
private def t665 : ShortTree := SN (some h666) t667 t709
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T] t665 = true := checkShortTree_node_of h666_ok t667_ok t709_ok
private def t725 : ShortTree := PF
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T] t725 = true := rfl
private def t663 : ShortTree := SN (some h664) t665 t725
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T] t663 = true := checkShortTree_node_of h664_ok t665_ok t725_ok
private def t639 : ShortTree := SN (some h640) t641 t663
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T] t639 = true := checkShortTree_node_of h640_ok t641_ok t663_ok
private def t636 : ShortTree := SN (some h637) t638 t639
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T] t636 = true := checkShortTree_node_of h637_ok t638_ok t639_ok
private def t726 : ShortTree := (PR 1 2)
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T] t726 = true := rfl
private def t625 : ShortTree := SN (some h626) t636 t726
private theorem t625_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T] t625 = true := checkShortTree_node_of h626_ok t636_ok t726_ok
private def h728_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,T,T,F] [F,T,T]),(SF [3] [] [F,T,T,F] [F,T,T]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,T,T,F]] [F] [])] 3)
private def d729_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d729_tl_ok : checkDesubChildren certSigmaS10Tbl h728_st A0 0 F 4 d729_tl = true := rfl
private def d730 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)])
private theorem d730_ok : checkDesubTree certSigmaS10Tbl h728_st (A0.setP 0 3) d730 = true := rfl
private def d729_l3 : List DesubTree := d730 :: d729_tl
private theorem d729_l3_ok : checkDesubChildren certSigmaS10Tbl h728_st A0 0 F 3 d729_l3 = true := checkDesubChildren_cons_of d730_ok d729_tl_ok
private def d731 : DesubTree := (DR 6)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl h728_st (A0.setP 0 2) d731 = true := rfl
private def d729_l2 : List DesubTree := d731 :: d729_l3
private theorem d729_l2_ok : checkDesubChildren certSigmaS10Tbl h728_st A0 0 F 2 d729_l2 = true := checkDesubChildren_cons_of d731_ok d729_l3_ok
private def d732_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d732_tl_ok : checkDesubChildren certSigmaS10Tbl h728_st (A0.setP 0 1) 1 T 6 d732_tl = true := rfl
private def d733 : DesubTree := (DG 0 0)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl h728_st ((A0.setP 0 1).setS 1 5) d733 = true := rfl
private def d732_l5 : List DesubTree := d733 :: d732_tl
private theorem d732_l5_ok : checkDesubChildren certSigmaS10Tbl h728_st (A0.setP 0 1) 1 T 5 d732_l5 = true := checkDesubChildren_cons_of d733_ok d732_tl_ok
private def d734 : DesubTree := (DG 0 0)
private theorem d734_ok : checkDesubTree certSigmaS10Tbl h728_st ((A0.setP 0 1).setS 1 4) d734 = true := rfl
private def d732_l4 : List DesubTree := d734 :: d732_l5
private theorem d732_l4_ok : checkDesubChildren certSigmaS10Tbl h728_st (A0.setP 0 1) 1 T 4 d732_l4 = true := checkDesubChildren_cons_of d734_ok d732_l5_ok
private def d735 : DesubTree := (DG 0 0)
private theorem d735_ok : checkDesubTree certSigmaS10Tbl h728_st ((A0.setP 0 1).setS 1 3) d735 = true := rfl
private def d732_l3 : List DesubTree := d735 :: d732_l4
private theorem d732_l3_ok : checkDesubChildren certSigmaS10Tbl h728_st (A0.setP 0 1) 1 T 3 d732_l3 = true := checkDesubChildren_cons_of d735_ok d732_l4_ok
private def d736 : DesubTree := (DG 0 0)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl h728_st ((A0.setP 0 1).setS 1 2) d736 = true := rfl
private def d732_l2 : List DesubTree := d736 :: d732_l3
private theorem d732_l2_ok : checkDesubChildren certSigmaS10Tbl h728_st (A0.setP 0 1) 1 T 2 d732_l2 = true := checkDesubChildren_cons_of d736_ok d732_l3_ok
private def d737 : DesubTree := (DG 0 0)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl h728_st ((A0.setP 0 1).setS 1 1) d737 = true := rfl
private def d732_l1 : List DesubTree := d737 :: d732_l2
private theorem d732_l1_ok : checkDesubChildren certSigmaS10Tbl h728_st (A0.setP 0 1) 1 T 1 d732_l1 = true := checkDesubChildren_cons_of d737_ok d732_l2_ok
private def d738 : DesubTree := (DG 0 0)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl h728_st ((A0.setP 0 1).setS 1 0) d738 = true := rfl
private def d732_l0 : List DesubTree := d738 :: d732_l1
private theorem d732_l0_ok : checkDesubChildren certSigmaS10Tbl h728_st (A0.setP 0 1) 1 T 0 d732_l0 = true := checkDesubChildren_cons_of d738_ok d732_l1_ok
private def d732 : DesubTree := BS 1 d732_l0
private theorem d732_ok : checkDesubTree certSigmaS10Tbl h728_st (A0.setP 0 1) d732 = true := checkDesubTree_branchS_of rfl d732_l0_ok
private def d729_l1 : List DesubTree := d732 :: d729_l2
private theorem d729_l1_ok : checkDesubChildren certSigmaS10Tbl h728_st A0 0 F 1 d729_l1 = true := checkDesubChildren_cons_of d732_ok d729_l2_ok
private def d739 : DesubTree := (DR 6)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl h728_st (A0.setP 0 0) d739 = true := rfl
private def d729_l0 : List DesubTree := d739 :: d729_l1
private theorem d729_l0_ok : checkDesubChildren certSigmaS10Tbl h728_st A0 0 F 0 d729_l0 = true := checkDesubChildren_cons_of d739_ok d729_l1_ok
private def d729 : DesubTree := BP 0 d729_l0
private theorem d729_ok : checkDesubTree certSigmaS10Tbl h728_st A0 d729 = true := checkDesubTree_branchP_of rfl d729_l0_ok
private def h728 : HereWit := HD d729
private theorem h728_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T] h728 = true := checkHereWit_deadDesub_of (st' := h728_st) rfl d729_ok
private def h741 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h741_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T] h741 = true := rfl
private def h743 : HereWit := (DF 1)
private theorem h743_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,T] h743 = true := rfl
private def t744 : ShortTree := PF
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,T] t744 = true := rfl
private def h746 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h746_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,T] h746 = true := rfl
private def h748 : HereWit := (HS (SW 2371 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h748_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,F,T,T] h748 = true := rfl
private def h750 : HereWit := (DF 1)
private theorem h750_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,F,F,T,T] h750 = true := rfl
private def t751 : ShortTree := PF
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,F,F,T,T] t751 = true := rfl
private def h753 : HereWit := (DF 1)
private theorem h753_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,F,F,T,T] h753 = true := rfl
private def t754 : ShortTree := PF
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,F,F,T,T] t754 = true := rfl
private def h756 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h756_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,F,F,T,T] h756 = true := rfl
private def h758 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h758_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F,F,T,F,F,T,T] h758 = true := rfl
private def t759 : ShortTree := (SN (some (DF 1)) PF (SL (DF 1)))
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F,F,T,F,F,T,T] t759 = true := rfl
private def t760 : ShortTree := PF
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F,F,T,F,F,T,T] t760 = true := rfl
private def t757 : ShortTree := SN (some h758) t759 t760
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,F,F,T,T] t757 = true := checkShortTree_node_of h758_ok t759_ok t760_ok
private def t761 : ShortTree := PF
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,F,F,T,T] t761 = true := rfl
private def t755 : ShortTree := SN (some h756) t757 t761
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,F,F,T,T] t755 = true := checkShortTree_node_of h756_ok t757_ok t761_ok
private def t752 : ShortTree := SN (some h753) t754 t755
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,F,F,T,T] t752 = true := checkShortTree_node_of h753_ok t754_ok t755_ok
private def t749 : ShortTree := SN (some h750) t751 t752
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,F,T,T] t749 = true := checkShortTree_node_of h750_ok t751_ok t752_ok
private def t762 : ShortTree := PF
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,F,T,T] t762 = true := rfl
private def t747 : ShortTree := SN (some h748) t749 t762
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,T] t747 = true := checkShortTree_node_of h748_ok t749_ok t762_ok
private def h764 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h764_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,T] h764 = true := rfl
private def h766 : HereWit := (DF 1)
private theorem h766_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F,F,T,T] h766 = true := rfl
private def t767 : ShortTree := PF
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F,F,T,T] t767 = true := rfl
private def h769 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h769_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,T,T,F,F,T,T] h769 = true := rfl
private def h771 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h771_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,T,T,F,F,T,T] h771 = true := rfl
private def h773 : HereWit := (DF 1)
private theorem h773_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,F,T,T,F,F,T,T] h773 = true := rfl
private def t774 : ShortTree := PF
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,F,T,T,F,F,T,T] t774 = true := rfl
private def h776 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h776_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,F,T,T,F,F,T,T] h776 = true := rfl
private def t777 : ShortTree := (SL (HS (SW 2372 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,F,T,T,F,F,T,T] t777 = true := rfl
private def t778 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)])))
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,F,T,T,F,F,T,T] t778 = true := rfl
private def t775 : ShortTree := SN (some h776) t777 t778
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,F,T,T,F,F,T,T] t775 = true := checkShortTree_node_of h776_ok t777_ok t778_ok
private def t772 : ShortTree := SN (some h773) t774 t775
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,T,T,F,F,T,T] t772 = true := checkShortTree_node_of h773_ok t774_ok t775_ok
private def t779 : ShortTree := PF
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,T,T,F,F,T,T] t779 = true := rfl
private def t770 : ShortTree := SN (some h771) t772 t779
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,T,T,F,F,T,T] t770 = true := checkShortTree_node_of h771_ok t772_ok t779_ok
private def t780 : ShortTree := PF
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,T,T,F,F,T,T] t780 = true := rfl
private def t768 : ShortTree := SN (some h769) t770 t780
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F,F,T,T] t768 = true := checkShortTree_node_of h769_ok t770_ok t780_ok
private def t765 : ShortTree := SN (some h766) t767 t768
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,T] t765 = true := checkShortTree_node_of h766_ok t767_ok t768_ok
private def t781 : ShortTree := PF
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,T] t781 = true := rfl
private def t763 : ShortTree := SN (some h764) t765 t781
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,T] t763 = true := checkShortTree_node_of h764_ok t765_ok t781_ok
private def t745 : ShortTree := SN (some h746) t747 t763
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,T] t745 = true := checkShortTree_node_of h746_ok t747_ok t763_ok
private def t742 : ShortTree := SN (some h743) t744 t745
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T] t742 = true := checkShortTree_node_of h743_ok t744_ok t745_ok
private def h783_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [3] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,T,F,T,T,F]] [F] [])] 3)
private def d784_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d784_tl_ok : checkDesubChildren certSigmaS10Tbl h783_st A0 0 F 2 d784_tl = true := rfl
private def d785_tl : List DesubTree := [(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d785_tl_ok : checkDesubChildren certSigmaS10Tbl h783_st (A0.setP 0 1) 1 T 9 d785_tl = true := rfl
private def d786 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d786_ok : checkDesubTree certSigmaS10Tbl h783_st ((A0.setP 0 1).setS 1 8) d786 = true := rfl
private def d785_l8 : List DesubTree := d786 :: d785_tl
private theorem d785_l8_ok : checkDesubChildren certSigmaS10Tbl h783_st (A0.setP 0 1) 1 T 8 d785_l8 = true := checkDesubChildren_cons_of d786_ok d785_tl_ok
private def d787 : DesubTree := (DG 0 0)
private theorem d787_ok : checkDesubTree certSigmaS10Tbl h783_st ((A0.setP 0 1).setS 1 7) d787 = true := rfl
private def d785_l7 : List DesubTree := d787 :: d785_l8
private theorem d785_l7_ok : checkDesubChildren certSigmaS10Tbl h783_st (A0.setP 0 1) 1 T 7 d785_l7 = true := checkDesubChildren_cons_of d787_ok d785_l8_ok
private def d788 : DesubTree := (DG 0 0)
private theorem d788_ok : checkDesubTree certSigmaS10Tbl h783_st ((A0.setP 0 1).setS 1 6) d788 = true := rfl
private def d785_l6 : List DesubTree := d788 :: d785_l7
private theorem d785_l6_ok : checkDesubChildren certSigmaS10Tbl h783_st (A0.setP 0 1) 1 T 6 d785_l6 = true := checkDesubChildren_cons_of d788_ok d785_l7_ok
private def d789 : DesubTree := (DG 0 0)
private theorem d789_ok : checkDesubTree certSigmaS10Tbl h783_st ((A0.setP 0 1).setS 1 5) d789 = true := rfl
private def d785_l5 : List DesubTree := d789 :: d785_l6
private theorem d785_l5_ok : checkDesubChildren certSigmaS10Tbl h783_st (A0.setP 0 1) 1 T 5 d785_l5 = true := checkDesubChildren_cons_of d789_ok d785_l6_ok
private def d790 : DesubTree := (DG 0 0)
private theorem d790_ok : checkDesubTree certSigmaS10Tbl h783_st ((A0.setP 0 1).setS 1 4) d790 = true := rfl
private def d785_l4 : List DesubTree := d790 :: d785_l5
private theorem d785_l4_ok : checkDesubChildren certSigmaS10Tbl h783_st (A0.setP 0 1) 1 T 4 d785_l4 = true := checkDesubChildren_cons_of d790_ok d785_l5_ok
private def d791 : DesubTree := (DG 0 0)
private theorem d791_ok : checkDesubTree certSigmaS10Tbl h783_st ((A0.setP 0 1).setS 1 3) d791 = true := rfl
private def d785_l3 : List DesubTree := d791 :: d785_l4
private theorem d785_l3_ok : checkDesubChildren certSigmaS10Tbl h783_st (A0.setP 0 1) 1 T 3 d785_l3 = true := checkDesubChildren_cons_of d791_ok d785_l4_ok
private def d792 : DesubTree := (DG 0 0)
private theorem d792_ok : checkDesubTree certSigmaS10Tbl h783_st ((A0.setP 0 1).setS 1 2) d792 = true := rfl
private def d785_l2 : List DesubTree := d792 :: d785_l3
private theorem d785_l2_ok : checkDesubChildren certSigmaS10Tbl h783_st (A0.setP 0 1) 1 T 2 d785_l2 = true := checkDesubChildren_cons_of d792_ok d785_l3_ok
private def d793 : DesubTree := (DG 0 0)
private theorem d793_ok : checkDesubTree certSigmaS10Tbl h783_st ((A0.setP 0 1).setS 1 1) d793 = true := rfl
private def d785_l1 : List DesubTree := d793 :: d785_l2
private theorem d785_l1_ok : checkDesubChildren certSigmaS10Tbl h783_st (A0.setP 0 1) 1 T 1 d785_l1 = true := checkDesubChildren_cons_of d793_ok d785_l2_ok
private def d794 : DesubTree := (DG 0 0)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl h783_st ((A0.setP 0 1).setS 1 0) d794 = true := rfl
private def d785_l0 : List DesubTree := d794 :: d785_l1
private theorem d785_l0_ok : checkDesubChildren certSigmaS10Tbl h783_st (A0.setP 0 1) 1 T 0 d785_l0 = true := checkDesubChildren_cons_of d794_ok d785_l1_ok
private def d785 : DesubTree := BS 1 d785_l0
private theorem d785_ok : checkDesubTree certSigmaS10Tbl h783_st (A0.setP 0 1) d785 = true := checkDesubTree_branchS_of rfl d785_l0_ok
private def d784_l1 : List DesubTree := d785 :: d784_tl
private theorem d784_l1_ok : checkDesubChildren certSigmaS10Tbl h783_st A0 0 F 1 d784_l1 = true := checkDesubChildren_cons_of d785_ok d784_tl_ok
private def d795 : DesubTree := (DR 6)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl h783_st (A0.setP 0 0) d795 = true := rfl
private def d784_l0 : List DesubTree := d795 :: d784_l1
private theorem d784_l0_ok : checkDesubChildren certSigmaS10Tbl h783_st A0 0 F 0 d784_l0 = true := checkDesubChildren_cons_of d795_ok d784_l1_ok
private def d784 : DesubTree := BP 0 d784_l0
private theorem d784_ok : checkDesubTree certSigmaS10Tbl h783_st A0 d784 = true := checkDesubTree_branchP_of rfl d784_l0_ok
private def h783 : HereWit := HD d784
private theorem h783_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,T,T] h783 = true := checkHereWit_deadDesub_of (st' := h783_st) rfl d784_ok
private def h797 : HereWit := (HS (SW 2373 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h797_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,T,T] h797 = true := rfl
private def h799 : HereWit := (DF 1)
private theorem h799_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,F,T,T] h799 = true := rfl
private def t800 : ShortTree := PF
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,F,T,T] t800 = true := rfl
private def h802_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [3] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d803_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]
private theorem d803_tl_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 F 4 d803_tl = true := rfl
private def d804 : DesubTree := (DR 6)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setP 0 3) d804 = true := rfl
private def d803_l3 : List DesubTree := d804 :: d803_tl
private theorem d803_l3_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 F 3 d803_l3 = true := checkDesubChildren_cons_of d804_ok d803_tl_ok
private def d805 : DesubTree := (DR 6)
private theorem d805_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setP 0 2) d805 = true := rfl
private def d803_l2 : List DesubTree := d805 :: d803_l3
private theorem d803_l2_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 F 2 d803_l2 = true := checkDesubChildren_cons_of d805_ok d803_l3_ok
private def d806 : DesubTree := (DR 6)
private theorem d806_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setP 0 1) d806 = true := rfl
private def d803_l1 : List DesubTree := d806 :: d803_l2
private theorem d803_l1_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 F 1 d803_l1 = true := checkDesubChildren_cons_of d806_ok d803_l2_ok
private def d807 : DesubTree := (DR 6)
private theorem d807_ok : checkDesubTree certSigmaS10Tbl h802_st (A0.setP 0 0) d807 = true := rfl
private def d803_l0 : List DesubTree := d807 :: d803_l1
private theorem d803_l0_ok : checkDesubChildren certSigmaS10Tbl h802_st A0 0 F 0 d803_l0 = true := checkDesubChildren_cons_of d807_ok d803_l1_ok
private def d803 : DesubTree := BP 0 d803_l0
private theorem d803_ok : checkDesubTree certSigmaS10Tbl h802_st A0 d803 = true := checkDesubTree_branchP_of rfl d803_l0_ok
private def h802 : HereWit := HD d803
private theorem h802_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,F,T,T] h802 = true := checkHereWit_deadDesub_of (st' := h802_st) rfl d803_ok
private def h809_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [3] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d810_tl : List DesubTree := [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d810_tl_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 0 F 4 d810_tl = true := rfl
private def d811 : DesubTree := (DR 6)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setP 0 3) d811 = true := rfl
private def d810_l3 : List DesubTree := d811 :: d810_tl
private theorem d810_l3_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 0 F 3 d810_l3 = true := checkDesubChildren_cons_of d811_ok d810_tl_ok
private def d812 : DesubTree := (DR 6)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setP 0 2) d812 = true := rfl
private def d810_l2 : List DesubTree := d812 :: d810_l3
private theorem d810_l2_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 0 F 2 d810_l2 = true := checkDesubChildren_cons_of d812_ok d810_l3_ok
private def d813 : DesubTree := (DR 6)
private theorem d813_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setP 0 1) d813 = true := rfl
private def d810_l1 : List DesubTree := d813 :: d810_l2
private theorem d810_l1_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 0 F 1 d810_l1 = true := checkDesubChildren_cons_of d813_ok d810_l2_ok
private def d814 : DesubTree := (DR 6)
private theorem d814_ok : checkDesubTree certSigmaS10Tbl h809_st (A0.setP 0 0) d814 = true := rfl
private def d810_l0 : List DesubTree := d814 :: d810_l1
private theorem d810_l0_ok : checkDesubChildren certSigmaS10Tbl h809_st A0 0 F 0 d810_l0 = true := checkDesubChildren_cons_of d814_ok d810_l1_ok
private def d810 : DesubTree := BP 0 d810_l0
private theorem d810_ok : checkDesubTree certSigmaS10Tbl h809_st A0 d810 = true := checkDesubTree_branchP_of rfl d810_l0_ok
private def h809 : HereWit := HD d810
private theorem h809_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,F,F,T,F,T,T] h809 = true := checkHereWit_deadDesub_of (st' := h809_st) rfl d810_ok
private def h816 : HereWit := (DF 1)
private theorem h816_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,F,T,F,F,T,F,T,T] h816 = true := rfl
private def t817 : ShortTree := PF
private theorem t817_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,F,T,F,F,T,F,T,T] t817 = true := rfl
private def h819 : HereWit := (DF 1)
private theorem h819_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,F,T,F,F,T,F,T,T] h819 = true := rfl
private def t820 : ShortTree := PF
private theorem t820_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,F,F,T,F,T,T] t820 = true := rfl
private def h822_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [3] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,3] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d823_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d823_tl_ok : checkDesubChildren certSigmaS10Tbl h822_st A0 0 F 2 d823_tl = true := rfl
private def d824_tl : List DesubTree := [(DG 0 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d824_tl_ok : checkDesubChildren certSigmaS10Tbl h822_st (A0.setP 0 1) 1 T 9 d824_tl = true := rfl
private def d825 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d825_ok : checkDesubTree certSigmaS10Tbl h822_st ((A0.setP 0 1).setS 1 8) d825 = true := rfl
private def d824_l8 : List DesubTree := d825 :: d824_tl
private theorem d824_l8_ok : checkDesubChildren certSigmaS10Tbl h822_st (A0.setP 0 1) 1 T 8 d824_l8 = true := checkDesubChildren_cons_of d825_ok d824_tl_ok
private def d826 : DesubTree := (DG 0 0)
private theorem d826_ok : checkDesubTree certSigmaS10Tbl h822_st ((A0.setP 0 1).setS 1 7) d826 = true := rfl
private def d824_l7 : List DesubTree := d826 :: d824_l8
private theorem d824_l7_ok : checkDesubChildren certSigmaS10Tbl h822_st (A0.setP 0 1) 1 T 7 d824_l7 = true := checkDesubChildren_cons_of d826_ok d824_l8_ok
private def d827 : DesubTree := (DG 0 0)
private theorem d827_ok : checkDesubTree certSigmaS10Tbl h822_st ((A0.setP 0 1).setS 1 6) d827 = true := rfl
private def d824_l6 : List DesubTree := d827 :: d824_l7
private theorem d824_l6_ok : checkDesubChildren certSigmaS10Tbl h822_st (A0.setP 0 1) 1 T 6 d824_l6 = true := checkDesubChildren_cons_of d827_ok d824_l7_ok
private def d828 : DesubTree := (DG 0 0)
private theorem d828_ok : checkDesubTree certSigmaS10Tbl h822_st ((A0.setP 0 1).setS 1 5) d828 = true := rfl
private def d824_l5 : List DesubTree := d828 :: d824_l6
private theorem d824_l5_ok : checkDesubChildren certSigmaS10Tbl h822_st (A0.setP 0 1) 1 T 5 d824_l5 = true := checkDesubChildren_cons_of d828_ok d824_l6_ok
private def d829 : DesubTree := (DG 0 0)
private theorem d829_ok : checkDesubTree certSigmaS10Tbl h822_st ((A0.setP 0 1).setS 1 4) d829 = true := rfl
private def d824_l4 : List DesubTree := d829 :: d824_l5
private theorem d824_l4_ok : checkDesubChildren certSigmaS10Tbl h822_st (A0.setP 0 1) 1 T 4 d824_l4 = true := checkDesubChildren_cons_of d829_ok d824_l5_ok
private def d830 : DesubTree := (DG 0 0)
private theorem d830_ok : checkDesubTree certSigmaS10Tbl h822_st ((A0.setP 0 1).setS 1 3) d830 = true := rfl
private def d824_l3 : List DesubTree := d830 :: d824_l4
private theorem d824_l3_ok : checkDesubChildren certSigmaS10Tbl h822_st (A0.setP 0 1) 1 T 3 d824_l3 = true := checkDesubChildren_cons_of d830_ok d824_l4_ok
private def d831 : DesubTree := (DG 0 0)
private theorem d831_ok : checkDesubTree certSigmaS10Tbl h822_st ((A0.setP 0 1).setS 1 2) d831 = true := rfl
private def d824_l2 : List DesubTree := d831 :: d824_l3
private theorem d824_l2_ok : checkDesubChildren certSigmaS10Tbl h822_st (A0.setP 0 1) 1 T 2 d824_l2 = true := checkDesubChildren_cons_of d831_ok d824_l3_ok
private def d832 : DesubTree := (DG 0 0)
private theorem d832_ok : checkDesubTree certSigmaS10Tbl h822_st ((A0.setP 0 1).setS 1 1) d832 = true := rfl
private def d824_l1 : List DesubTree := d832 :: d824_l2
private theorem d824_l1_ok : checkDesubChildren certSigmaS10Tbl h822_st (A0.setP 0 1) 1 T 1 d824_l1 = true := checkDesubChildren_cons_of d832_ok d824_l2_ok
private def d833 : DesubTree := (DG 0 0)
private theorem d833_ok : checkDesubTree certSigmaS10Tbl h822_st ((A0.setP 0 1).setS 1 0) d833 = true := rfl
private def d824_l0 : List DesubTree := d833 :: d824_l1
private theorem d824_l0_ok : checkDesubChildren certSigmaS10Tbl h822_st (A0.setP 0 1) 1 T 0 d824_l0 = true := checkDesubChildren_cons_of d833_ok d824_l1_ok
private def d824 : DesubTree := BS 1 d824_l0
private theorem d824_ok : checkDesubTree certSigmaS10Tbl h822_st (A0.setP 0 1) d824 = true := checkDesubTree_branchS_of rfl d824_l0_ok
private def d823_l1 : List DesubTree := d824 :: d823_tl
private theorem d823_l1_ok : checkDesubChildren certSigmaS10Tbl h822_st A0 0 F 1 d823_l1 = true := checkDesubChildren_cons_of d824_ok d823_tl_ok
private def d834 : DesubTree := (DR 6)
private theorem d834_ok : checkDesubTree certSigmaS10Tbl h822_st (A0.setP 0 0) d834 = true := rfl
private def d823_l0 : List DesubTree := d834 :: d823_l1
private theorem d823_l0_ok : checkDesubChildren certSigmaS10Tbl h822_st A0 0 F 0 d823_l0 = true := checkDesubChildren_cons_of d834_ok d823_l1_ok
private def d823 : DesubTree := BP 0 d823_l0
private theorem d823_ok : checkDesubTree certSigmaS10Tbl h822_st A0 d823 = true := checkDesubTree_branchP_of rfl d823_l0_ok
private def h822 : HereWit := HD d823
private theorem h822_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,F,F,T,F,T,T] h822 = true := checkHereWit_deadDesub_of (st' := h822_st) rfl d823_ok
private def t835 : ShortTree := (SL (HS (SW 2374 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,F,F,T,F,T,T] t835 = true := rfl
private def t836 : ShortTree := PF
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,F,F,T,F,T,T] t836 = true := rfl
private def t821 : ShortTree := SN (some h822) t835 t836
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,F,F,T,F,T,T] t821 = true := checkShortTree_node_of h822_ok t835_ok t836_ok
private def t818 : ShortTree := SN (some h819) t820 t821
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,F,F,T,F,T,T] t818 = true := checkShortTree_node_of h819_ok t820_ok t821_ok
private def t815 : ShortTree := SN (some h816) t817 t818
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,F,T,F,T,T] t815 = true := checkShortTree_node_of h816_ok t817_ok t818_ok
private def t837 : ShortTree := PF
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,F,T,F,T,T] t837 = true := rfl
private def t808 : ShortTree := SN (some h809) t815 t837
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,F,T,F,T,T] t808 = true := checkShortTree_node_of h809_ok t815_ok t837_ok
private def h839 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h839_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,T,F,F,T,F,T,T] h839 = true := rfl
private def h841 : HereWit := (DF 1)
private theorem h841_ok : checkHereWit certSigmaS10Tbl st_1521 2 [F,T,T,F,F,T,F,T,T] h841 = true := rfl
private def t842 : ShortTree := PF
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,T,F,F,T,F,T,T] t842 = true := rfl
private def h844 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h844_ok : checkHereWit certSigmaS10Tbl st_1521 2 [T,F,T,T,F,F,T,F,T,T] h844 = true := rfl
private def t845 : ShortTree := (SN (some (HS (SW 2375 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SL (DF 1)) PF)
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,T,T,F,F,T,F,T,T] t845 = true := rfl
private def t846 : ShortTree := PF
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,T,T,F,F,T,F,T,T] t846 = true := rfl
private def t843 : ShortTree := SN (some h844) t845 t846
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T,F,F,T,F,T,T] t843 = true := checkShortTree_node_of h844_ok t845_ok t846_ok
private def t840 : ShortTree := SN (some h841) t842 t843
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T,F,F,T,F,T,T] t840 = true := checkShortTree_node_of h841_ok t842_ok t843_ok
private def t847 : ShortTree := PF
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T,F,F,T,F,T,T] t847 = true := rfl
private def t838 : ShortTree := SN (some h839) t840 t847
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,F,T,F,T,T] t838 = true := checkShortTree_node_of h839_ok t840_ok t847_ok
private def t801 : ShortTree := SN (some h802) t808 t838
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,F,T,F,T,T] t801 = true := checkShortTree_node_of h802_ok t808_ok t838_ok
private def t798 : ShortTree := SN (some h799) t800 t801
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,F,T,F,T,T] t798 = true := checkShortTree_node_of h799_ok t800_ok t801_ok
private def t848 : ShortTree := PF
private theorem t848_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,F,T,T] t848 = true := rfl
private def t796 : ShortTree := SN (some h797) t798 t848
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,F,T,T] t796 = true := checkShortTree_node_of h797_ok t798_ok t848_ok
private def t849 : ShortTree := PF
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,F,T,T] t849 = true := rfl
private def t782 : ShortTree := SN (some h783) t796 t849
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,F,T,T] t782 = true := checkShortTree_node_of h783_ok t796_ok t849_ok
private def t740 : ShortTree := SN (some h741) t742 t782
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [F,T,T] t740 = true := checkShortTree_node_of h741_ok t742_ok t782_ok
private def t850 : ShortTree := PF
private theorem t850_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T,T] t850 = true := rfl
private def t727 : ShortTree := SN (some h728) t740 t850
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T,T] t727 = true := checkShortTree_node_of h728_ok t740_ok t850_ok
private def t623 : ShortTree := SN (some h624) t625 t727
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [T] t623 = true := checkShortTree_node_of h624_ok t625_ok t727_ok
private def t467 : ShortTree := SN none t468 t623
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_1521 2 F [] t467 = true := checkShortTree_node_of rfl t468_ok t623_ok
private theorem st_1521_ok : ∃ st mv, certSigmaS10Tbl.get 1521 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1521) (mv := MF 2 F (LS (SW 2359 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t467) rfl (checkSigmaMove_freeze_of rfl rfl t467_ok)

private def st_1522 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F]),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F] [F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F]] [F] [])] 1)
private def lst_1522 : SState := ⟨st_1522.frags, setBit4 st_1522.lmask 2⟩
private def d851_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)])]
private theorem d851_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1522 A0 0 T 6 d851_tl = true := rfl
private def d852 : DesubTree := (DL 0)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl lst_1522 (A0.setS 0 5) d852 = true := rfl
private def d851_l5 : List DesubTree := d852 :: d851_tl
private theorem d851_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1522 A0 0 T 5 d851_l5 = true := checkDesubChildren_cons_of d852_ok d851_tl_ok
private def d853 : DesubTree := (DL 0)
private theorem d853_ok : checkDesubTree certSigmaS10Tbl lst_1522 (A0.setS 0 4) d853 = true := rfl
private def d851_l4 : List DesubTree := d853 :: d851_l5
private theorem d851_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1522 A0 0 T 4 d851_l4 = true := checkDesubChildren_cons_of d853_ok d851_l5_ok
private def d854 : DesubTree := (DL 0)
private theorem d854_ok : checkDesubTree certSigmaS10Tbl lst_1522 (A0.setS 0 3) d854 = true := rfl
private def d851_l3 : List DesubTree := d854 :: d851_l4
private theorem d851_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1522 A0 0 T 3 d851_l3 = true := checkDesubChildren_cons_of d854_ok d851_l4_ok
private def d855 : DesubTree := (DL 0)
private theorem d855_ok : checkDesubTree certSigmaS10Tbl lst_1522 (A0.setS 0 2) d855 = true := rfl
private def d851_l2 : List DesubTree := d855 :: d851_l3
private theorem d851_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1522 A0 0 T 2 d851_l2 = true := checkDesubChildren_cons_of d855_ok d851_l3_ok
private def d856 : DesubTree := (DL 0)
private theorem d856_ok : checkDesubTree certSigmaS10Tbl lst_1522 (A0.setS 0 1) d856 = true := rfl
private def d851_l1 : List DesubTree := d856 :: d851_l2
private theorem d851_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1522 A0 0 T 1 d851_l1 = true := checkDesubChildren_cons_of d856_ok d851_l2_ok
private def d857 : DesubTree := (DL 0)
private theorem d857_ok : checkDesubTree certSigmaS10Tbl lst_1522 (A0.setS 0 0) d857 = true := rfl
private def d851_l0 : List DesubTree := d857 :: d851_l1
private theorem d851_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1522 A0 0 T 0 d851_l0 = true := checkDesubChildren_cons_of d857_ok d851_l1_ok
private def d851 : DesubTree := BS 0 d851_l0
private theorem d851_ok : checkDesubTree certSigmaS10Tbl lst_1522 A0 d851 = true := checkDesubTree_branchS_of rfl d851_l0_ok
private def h860 : HereWit := (DF 3)
private theorem h860_ok : checkHereWit certSigmaS10Tbl st_1522 2 [F] h860 = true := rfl
private def t861 : ShortTree := (PR 3 2)
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [F,F] t861 = true := rfl
private def h863 : HereWit := (DF 7)
private theorem h863_ok : checkHereWit certSigmaS10Tbl st_1522 2 [T,F] h863 = true := rfl
private def t864 : ShortTree := (PR 9 1)
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [F,T,F] t864 = true := rfl
private def h866 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)])]))
private theorem h866_ok : checkHereWit certSigmaS10Tbl st_1522 2 [T,T,F] h866 = true := rfl
private def h868 : HereWit := (DF 7)
private theorem h868_ok : checkHereWit certSigmaS10Tbl st_1522 2 [F,T,T,F] h868 = true := rfl
private def h870 : HereWit := (DF 3)
private theorem h870_ok : checkHereWit certSigmaS10Tbl st_1522 2 [F,F,T,T,F] h870 = true := rfl
private def t871 : ShortTree := PF
private theorem t871_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [F,F,F,T,T,F] t871 = true := rfl
private def h873 : HereWit := (DF 7)
private theorem h873_ok : checkHereWit certSigmaS10Tbl st_1522 2 [T,F,F,T,T,F] h873 = true := rfl
private def t874 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) PF)
private theorem t874_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [F,T,F,F,T,T,F] t874 = true := rfl
private def h876 : HereWit := (DF 7)
private theorem h876_ok : checkHereWit certSigmaS10Tbl st_1522 2 [T,T,F,F,T,T,F] h876 = true := rfl
private def h878 : HereWit := (DF 3)
private theorem h878_ok : checkHereWit certSigmaS10Tbl st_1522 2 [F,T,T,F,F,T,T,F] h878 = true := rfl
private def t879 : ShortTree := PF
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [F,F,T,T,F,F,T,T,F] t879 = true := rfl
private def t880 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0)])]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)
private theorem t880_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [T,F,T,T,F,F,T,T,F] t880 = true := rfl
private def t877 : ShortTree := SN (some h878) t879 t880
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [F,T,T,F,F,T,T,F] t877 = true := checkShortTree_node_of h878_ok t879_ok t880_ok
private def t881 : ShortTree := PF
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [T,T,T,F,F,T,T,F] t881 = true := rfl
private def t875 : ShortTree := SN (some h876) t877 t881
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [T,T,F,F,T,T,F] t875 = true := checkShortTree_node_of h876_ok t877_ok t881_ok
private def t872 : ShortTree := SN (some h873) t874 t875
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [T,F,F,T,T,F] t872 = true := checkShortTree_node_of h873_ok t874_ok t875_ok
private def t869 : ShortTree := SN (some h870) t871 t872
private theorem t869_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [F,F,T,T,F] t869 = true := checkShortTree_node_of h870_ok t871_ok t872_ok
private def t882 : ShortTree := (PR 9 1)
private theorem t882_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [T,F,T,T,F] t882 = true := rfl
private def t867 : ShortTree := SN (some h868) t869 t882
private theorem t867_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [F,T,T,F] t867 = true := checkShortTree_node_of h868_ok t869_ok t882_ok
private def t883 : ShortTree := PF
private theorem t883_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [T,T,T,F] t883 = true := rfl
private def t865 : ShortTree := SN (some h866) t867 t883
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [T,T,F] t865 = true := checkShortTree_node_of h866_ok t867_ok t883_ok
private def t862 : ShortTree := SN (some h863) t864 t865
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [T,F] t862 = true := checkShortTree_node_of h863_ok t864_ok t865_ok
private def t859 : ShortTree := SN (some h860) t861 t862
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [F] t859 = true := checkShortTree_node_of h860_ok t861_ok t862_ok
private def t884 : ShortTree := (PR 7 0)
private theorem t884_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [T] t884 = true := rfl
private def t858 : ShortTree := SN none t859 t884
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_1522 2 F [] t858 = true := checkShortTree_node_of rfl t859_ok t884_ok
private theorem st_1522_ok : ∃ st mv, certSigmaS10Tbl.get 1522 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1522) (mv := MF 2 F (LD d851) t858) rfl (checkSigmaMove_freeze_of rfl d851_ok t858_ok)

private def sl10 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 2 1)) PF))) (PR 0 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 1523 sl10 = true := rfl

private def st_1525 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F] [F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F]] [F] [])] 1)
private def lst_1525 : SState := ⟨st_1525.frags, setBit4 st_1525.lmask 2⟩
private def d885_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)])]
private theorem d885_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1525 A0 0 T 6 d885_tl = true := rfl
private def d886 : DesubTree := (DL 0)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl lst_1525 (A0.setS 0 5) d886 = true := rfl
private def d885_l5 : List DesubTree := d886 :: d885_tl
private theorem d885_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1525 A0 0 T 5 d885_l5 = true := checkDesubChildren_cons_of d886_ok d885_tl_ok
private def d887 : DesubTree := (DL 0)
private theorem d887_ok : checkDesubTree certSigmaS10Tbl lst_1525 (A0.setS 0 4) d887 = true := rfl
private def d885_l4 : List DesubTree := d887 :: d885_l5
private theorem d885_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1525 A0 0 T 4 d885_l4 = true := checkDesubChildren_cons_of d887_ok d885_l5_ok
private def d888 : DesubTree := (DL 0)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl lst_1525 (A0.setS 0 3) d888 = true := rfl
private def d885_l3 : List DesubTree := d888 :: d885_l4
private theorem d885_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1525 A0 0 T 3 d885_l3 = true := checkDesubChildren_cons_of d888_ok d885_l4_ok
private def d889 : DesubTree := (DL 0)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl lst_1525 (A0.setS 0 2) d889 = true := rfl
private def d885_l2 : List DesubTree := d889 :: d885_l3
private theorem d885_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1525 A0 0 T 2 d885_l2 = true := checkDesubChildren_cons_of d889_ok d885_l3_ok
private def d890 : DesubTree := (DL 0)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl lst_1525 (A0.setS 0 1) d890 = true := rfl
private def d885_l1 : List DesubTree := d890 :: d885_l2
private theorem d885_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1525 A0 0 T 1 d885_l1 = true := checkDesubChildren_cons_of d890_ok d885_l2_ok
private def d891 : DesubTree := (DL 0)
private theorem d891_ok : checkDesubTree certSigmaS10Tbl lst_1525 (A0.setS 0 0) d891 = true := rfl
private def d885_l0 : List DesubTree := d891 :: d885_l1
private theorem d885_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1525 A0 0 T 0 d885_l0 = true := checkDesubChildren_cons_of d891_ok d885_l1_ok
private def d885 : DesubTree := BS 0 d885_l0
private theorem d885_ok : checkDesubTree certSigmaS10Tbl lst_1525 A0 d885 = true := checkDesubTree_branchS_of rfl d885_l0_ok
private def t893 : ShortTree := (PR 7 0)
private theorem t893_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [F] t893 = true := rfl
private def h895 : HereWit := (DF 7)
private theorem h895_ok : checkHereWit certSigmaS10Tbl st_1525 2 [T] h895 = true := rfl
private def t896 : ShortTree := (PR 9 1)
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [F,T] t896 = true := rfl
private def h898 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)])]))
private theorem h898_ok : checkHereWit certSigmaS10Tbl st_1525 2 [T,T] h898 = true := rfl
private def h900 : HereWit := (DF 7)
private theorem h900_ok : checkHereWit certSigmaS10Tbl st_1525 2 [F,T,T] h900 = true := rfl
private def h902 : HereWit := (DF 3)
private theorem h902_ok : checkHereWit certSigmaS10Tbl st_1525 2 [F,F,T,T] h902 = true := rfl
private def t903 : ShortTree := PF
private theorem t903_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [F,F,F,T,T] t903 = true := rfl
private def h905 : HereWit := (DF 7)
private theorem h905_ok : checkHereWit certSigmaS10Tbl st_1525 2 [T,F,F,T,T] h905 = true := rfl
private def t906 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) PF))) PF)
private theorem t906_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [F,T,F,F,T,T] t906 = true := rfl
private def h908 : HereWit := (DF 7)
private theorem h908_ok : checkHereWit certSigmaS10Tbl st_1525 2 [T,T,F,F,T,T] h908 = true := rfl
private def h910 : HereWit := (DF 3)
private theorem h910_ok : checkHereWit certSigmaS10Tbl st_1525 2 [F,T,T,F,F,T,T] h910 = true := rfl
private def t911 : ShortTree := PF
private theorem t911_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [F,F,T,T,F,F,T,T] t911 = true := rfl
private def h913 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)])]))
private theorem h913_ok : checkHereWit certSigmaS10Tbl st_1525 2 [T,F,T,T,F,F,T,T] h913 = true := rfl
private def t914 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) (SL (DF 7)))) PF)
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [F,T,F,T,T,F,F,T,T] t914 = true := rfl
private def t915 : ShortTree := PF
private theorem t915_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [T,T,F,T,T,F,F,T,T] t915 = true := rfl
private def t912 : ShortTree := SN (some h913) t914 t915
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [T,F,T,T,F,F,T,T] t912 = true := checkShortTree_node_of h913_ok t914_ok t915_ok
private def t909 : ShortTree := SN (some h910) t911 t912
private theorem t909_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [F,T,T,F,F,T,T] t909 = true := checkShortTree_node_of h910_ok t911_ok t912_ok
private def t916 : ShortTree := PF
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [T,T,T,F,F,T,T] t916 = true := rfl
private def t907 : ShortTree := SN (some h908) t909 t916
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [T,T,F,F,T,T] t907 = true := checkShortTree_node_of h908_ok t909_ok t916_ok
private def t904 : ShortTree := SN (some h905) t906 t907
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [T,F,F,T,T] t904 = true := checkShortTree_node_of h905_ok t906_ok t907_ok
private def t901 : ShortTree := SN (some h902) t903 t904
private theorem t901_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [F,F,T,T] t901 = true := checkShortTree_node_of h902_ok t903_ok t904_ok
private def t917 : ShortTree := (PR 9 1)
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [T,F,T,T] t917 = true := rfl
private def t899 : ShortTree := SN (some h900) t901 t917
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [F,T,T] t899 = true := checkShortTree_node_of h900_ok t901_ok t917_ok
private def t918 : ShortTree := PF
private theorem t918_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [T,T,T] t918 = true := rfl
private def t897 : ShortTree := SN (some h898) t899 t918
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [T,T] t897 = true := checkShortTree_node_of h898_ok t899_ok t918_ok
private def t894 : ShortTree := SN (some h895) t896 t897
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [T] t894 = true := checkShortTree_node_of h895_ok t896_ok t897_ok
private def t892 : ShortTree := SN none t893 t894
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_1525 2 F [] t892 = true := checkShortTree_node_of rfl t893_ok t894_ok
private theorem st_1525_ok : ∃ st mv, certSigmaS10Tbl.get 1525 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1525) (mv := MF 2 F (LD d885) t892) rfl (checkSigmaMove_freeze_of rfl d885_ok t892_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 1526 sl11 = true := rfl

private def st_1528 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F]] [F] [])] 1)
private def h921 : HereWit := (DF 3)
private theorem h921_ok : checkHereWit certSigmaS10Tbl st_1528 2 [F] h921 = true := rfl
private def t922 : ShortTree := (PR 3 2)
private theorem t922_ok : checkShortTree certSigmaS10Tbl st_1528 2 F [F,F] t922 = true := rfl
private def h924 : HereWit := (DF 7)
private theorem h924_ok : checkHereWit certSigmaS10Tbl st_1528 2 [T,F] h924 = true := rfl
private def t925 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF))) (PR 3 2)) PF))) PF)
private theorem t925_ok : checkShortTree certSigmaS10Tbl st_1528 2 F [F,T,F] t925 = true := rfl
private def t926 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2377 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2378 0 1 0 0 [0,3,1,2,7,4,5,6]))) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t926_ok : checkShortTree certSigmaS10Tbl st_1528 2 F [T,T,F] t926 = true := rfl
private def t923 : ShortTree := SN (some h924) t925 t926
private theorem t923_ok : checkShortTree certSigmaS10Tbl st_1528 2 F [T,F] t923 = true := checkShortTree_node_of h924_ok t925_ok t926_ok
private def t920 : ShortTree := SN (some h921) t922 t923
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_1528 2 F [F] t920 = true := checkShortTree_node_of h921_ok t922_ok t923_ok
private def t927 : ShortTree := (PR 9 1)
private theorem t927_ok : checkShortTree certSigmaS10Tbl st_1528 2 F [T] t927 = true := rfl
private def t919 : ShortTree := SN none t920 t927
private theorem t919_ok : checkShortTree certSigmaS10Tbl st_1528 2 F [] t919 = true := checkShortTree_node_of rfl t920_ok t927_ok
private theorem st_1528_ok : ∃ st mv, certSigmaS10Tbl.get 1528 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1528) (mv := MF 2 F (LS (SW 2376 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) t919) rfl (checkSigmaMove_freeze_of rfl rfl t919_ok)

private def st_1529 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 0)
private def h930 : HereWit := (DF 3)
private theorem h930_ok : checkHereWit certSigmaS10Tbl st_1529 1 [F] h930 = true := rfl
private def t931 : ShortTree := (PR 3 2)
private theorem t931_ok : checkShortTree certSigmaS10Tbl st_1529 1 F [F,F] t931 = true := rfl
private def h933 : HereWit := (DF 4)
private theorem h933_ok : checkHereWit certSigmaS10Tbl st_1529 1 [T,F] h933 = true := rfl
private def t934 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 7))) PF))) (PR 3 2)) PF))) PF)
private theorem t934_ok : checkShortTree certSigmaS10Tbl st_1529 1 F [F,T,F] t934 = true := rfl
private def t935 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t935_ok : checkShortTree certSigmaS10Tbl st_1529 1 F [T,T,F] t935 = true := rfl
private def t932 : ShortTree := SN (some h933) t934 t935
private theorem t932_ok : checkShortTree certSigmaS10Tbl st_1529 1 F [T,F] t932 = true := checkShortTree_node_of h933_ok t934_ok t935_ok
private def t929 : ShortTree := SN (some h930) t931 t932
private theorem t929_ok : checkShortTree certSigmaS10Tbl st_1529 1 F [F] t929 = true := checkShortTree_node_of h930_ok t931_ok t932_ok
private def t936 : ShortTree := (PR 4 0)
private theorem t936_ok : checkShortTree certSigmaS10Tbl st_1529 1 F [T] t936 = true := rfl
private def t928 : ShortTree := SN none t929 t936
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_1529 1 F [] t928 = true := checkShortTree_node_of rfl t929_ok t936_ok
private theorem st_1529_ok : ∃ st mv, certSigmaS10Tbl.get 1529 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1529) (mv := MF 1 F (LS (SW 2379 1 0 0 0 [4,5,7,6,0,1,3,2])) t928) rfl (checkSigmaMove_freeze_of rfl rfl t928_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LS (SW 2380 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 1530 sl12 = true := rfl

private def st_1531 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F]] [F] [])] 1)
private def t938 : ShortTree := (PL 7 0)
private theorem t938_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [F] t938 = true := rfl
private def h940 : HereWit := (DF 7)
private theorem h940_ok : checkHereWit certSigmaS10Tbl st_1531 2 [T] h940 = true := rfl
private def h942 : HereWit := (DF 7)
private theorem h942_ok : checkHereWit certSigmaS10Tbl st_1531 2 [T,F] h942 = true := rfl
private def t943 : ShortTree := (PL 7 0)
private theorem t943_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,F] t943 = true := rfl
private def h945 : HereWit := (DF 3)
private theorem h945_ok : checkHereWit certSigmaS10Tbl st_1531 2 [T,F,T] h945 = true := rfl
private def t946 : ShortTree := PF
private theorem t946_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T,F] t946 = true := rfl
private def h948 : HereWit := (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h948_ok : checkHereWit certSigmaS10Tbl st_1531 2 [T,F,T,T] h948 = true := rfl
private def h950 : HereWit := (DF 7)
private theorem h950_ok : checkHereWit certSigmaS10Tbl st_1531 2 [T,F,T,T,F] h950 = true := rfl
private def h952 : HereWit := (DF 3)
private theorem h952_ok : checkHereWit certSigmaS10Tbl st_1531 2 [T,F,T,T,F,F] h952 = true := rfl
private def t953 : ShortTree := PF
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T,T,F,F,F] t953 = true := rfl
private def h955 : HereWit := (DF 7)
private theorem h955_ok : checkHereWit certSigmaS10Tbl st_1531 2 [T,F,T,T,F,F,T] h955 = true := rfl
private def t956 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 7)) (SL (DF 3)) PF) PF)))
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T,T,F,F,T,F] t956 = true := rfl
private def t957 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 7)) PF)) PF) PF)
private theorem t957_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T,T,F,F,T,T] t957 = true := rfl
private def t954 : ShortTree := SN (some h955) t956 t957
private theorem t954_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T,T,F,F,T] t954 = true := checkShortTree_node_of h955_ok t956_ok t957_ok
private def t951 : ShortTree := SN (some h952) t953 t954
private theorem t951_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T,T,F,F] t951 = true := checkShortTree_node_of h952_ok t953_ok t954_ok
private def t958 : ShortTree := PF
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T,T,F,T] t958 = true := rfl
private def t949 : ShortTree := SN (some h950) t951 t958
private theorem t949_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T,T,F] t949 = true := checkShortTree_node_of h950_ok t951_ok t958_ok
private def t959 : ShortTree := PF
private theorem t959_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T,T,T] t959 = true := rfl
private def t947 : ShortTree := SN (some h948) t949 t959
private theorem t947_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T,T] t947 = true := checkShortTree_node_of h948_ok t949_ok t959_ok
private def t944 : ShortTree := SN (some h945) t946 t947
private theorem t944_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F,T] t944 = true := checkShortTree_node_of h945_ok t946_ok t947_ok
private def t941 : ShortTree := SN (some h942) t943 t944
private theorem t941_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,F] t941 = true := checkShortTree_node_of h942_ok t943_ok t944_ok
private def t960 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF) PF)
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T,T] t960 = true := rfl
private def t939 : ShortTree := SN (some h940) t941 t960
private theorem t939_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [T] t939 = true := checkShortTree_node_of h940_ok t941_ok t960_ok
private def t937 : ShortTree := SN none t938 t939
private theorem t937_ok : checkShortTree certSigmaS10Tbl st_1531 2 T [] t937 = true := checkShortTree_node_of rfl t938_ok t939_ok
private theorem st_1531_ok : ∃ st mv, certSigmaS10Tbl.get 1531 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1531) (mv := MF 2 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t937) rfl (checkSigmaMove_freeze_of rfl rfl t937_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 1532 sl13 = true := rfl

private def st_1534 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F]] [F] [])] 1)
private def t961 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0)))
private theorem t961_ok : checkShortTree certSigmaS10Tbl st_1534 1 T [] t961 = true := rfl
private theorem st_1534_ok : ∃ st mv, certSigmaS10Tbl.get 1534 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1534) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0)])) t961) rfl (checkSigmaMove_freeze_of rfl rfl t961_ok)

private def st_1535 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F]] [F] [])] 1)
private def t962 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0)))
private theorem t962_ok : checkShortTree certSigmaS10Tbl st_1535 1 T [] t962 = true := rfl
private theorem st_1535_ok : ∃ st mv, certSigmaS10Tbl.get 1535 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1535) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0)])) t962) rfl (checkSigmaMove_freeze_of rfl rfl t962_ok)

private def st_1536 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 1)
private def t964 : ShortTree := (PR 4 0)
private theorem t964_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [F] t964 = true := rfl
private def h966 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))
private theorem h966_ok : checkHereWit certSigmaS10Tbl st_1536 1 [T] h966 = true := rfl
private def h968 : HereWit := (DF 4)
private theorem h968_ok : checkHereWit certSigmaS10Tbl st_1536 1 [F,T] h968 = true := rfl
private def h970 : HereWit := (DF 2)
private theorem h970_ok : checkHereWit certSigmaS10Tbl st_1536 1 [F,F,T] h970 = true := rfl
private def t971 : ShortTree := PF
private theorem t971_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [F,F,F,T] t971 = true := rfl
private def h973 : HereWit := (DF 4)
private theorem h973_ok : checkHereWit certSigmaS10Tbl st_1536 1 [T,F,F,T] h973 = true := rfl
private def t974 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t974_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [F,T,F,F,T] t974 = true := rfl
private def t975 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t975_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [T,T,F,F,T] t975 = true := rfl
private def t972 : ShortTree := SN (some h973) t974 t975
private theorem t972_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [T,F,F,T] t972 = true := checkShortTree_node_of h973_ok t974_ok t975_ok
private def t969 : ShortTree := SN (some h970) t971 t972
private theorem t969_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [F,F,T] t969 = true := checkShortTree_node_of h970_ok t971_ok t972_ok
private def t976 : ShortTree := (PR 2 2)
private theorem t976_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [T,F,T] t976 = true := rfl
private def t967 : ShortTree := SN (some h968) t969 t976
private theorem t967_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [F,T] t967 = true := checkShortTree_node_of h968_ok t969_ok t976_ok
private def t977 : ShortTree := (PR 4 0)
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [T,T] t977 = true := rfl
private def t965 : ShortTree := SN (some h966) t967 t977
private theorem t965_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [T] t965 = true := checkShortTree_node_of h966_ok t967_ok t977_ok
private def t963 : ShortTree := SN none t964 t965
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_1536 1 F [] t963 = true := checkShortTree_node_of rfl t964_ok t965_ok
private theorem st_1536_ok : ∃ st mv, certSigmaS10Tbl.get 1536 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1536) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t963) rfl (checkSigmaMove_freeze_of rfl rfl t963_ok)

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 2 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 1537 sl14 = true := rfl

private def st_1539 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 1)
private def h980 : HereWit := (DF 2)
private theorem h980_ok : checkHereWit certSigmaS10Tbl st_1539 1 [F] h980 = true := rfl
private def t981 : ShortTree := (PR 2 2)
private theorem t981_ok : checkShortTree certSigmaS10Tbl st_1539 1 F [F,F] t981 = true := rfl
private def h983 : HereWit := (DF 4)
private theorem h983_ok : checkHereWit certSigmaS10Tbl st_1539 1 [T,F] h983 = true := rfl
private def t984 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF)
private theorem t984_ok : checkShortTree certSigmaS10Tbl st_1539 1 F [F,T,F] t984 = true := rfl
private def t985 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 2382 0 2 0 0 [4,0,2,1,3,5,6,7,8]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 2383 0 2 0 0 [0,4,1,2,3,6,5,8,7]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t985_ok : checkShortTree certSigmaS10Tbl st_1539 1 F [T,T,F] t985 = true := rfl
private def t982 : ShortTree := SN (some h983) t984 t985
private theorem t982_ok : checkShortTree certSigmaS10Tbl st_1539 1 F [T,F] t982 = true := checkShortTree_node_of h983_ok t984_ok t985_ok
private def t979 : ShortTree := SN (some h980) t981 t982
private theorem t979_ok : checkShortTree certSigmaS10Tbl st_1539 1 F [F] t979 = true := checkShortTree_node_of h980_ok t981_ok t982_ok
private def t986 : ShortTree := (PR 4 0)
private theorem t986_ok : checkShortTree certSigmaS10Tbl st_1539 1 F [T] t986 = true := rfl
private def t978 : ShortTree := SN none t979 t986
private theorem t978_ok : checkShortTree certSigmaS10Tbl st_1539 1 F [] t978 = true := checkShortTree_node_of rfl t979_ok t986_ok
private theorem st_1539_ok : ∃ st mv, certSigmaS10Tbl.get 1539 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1539) (mv := MF 1 F (LS (SW 2381 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t978) rfl (checkSigmaMove_freeze_of rfl rfl t978_ok)

private def st_1540 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 0)
private def h989 : HereWit := (DF 0)
private theorem h989_ok : checkHereWit certSigmaS10Tbl st_1540 0 [F] h989 = true := rfl
private def t990 : ShortTree := (PR 0 0)
private theorem t990_ok : checkShortTree certSigmaS10Tbl st_1540 0 F [F,F] t990 = true := rfl
private def h992 : HereWit := (DF 0)
private theorem h992_ok : checkHereWit certSigmaS10Tbl st_1540 0 [T,F] h992 = true := rfl
private def t993 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t993_ok : checkShortTree certSigmaS10Tbl st_1540 0 F [F,T,F] t993 = true := rfl
private def t994 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 2385 1 0 0 0 [1,2,0,4,3]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t994_ok : checkShortTree certSigmaS10Tbl st_1540 0 F [T,T,F] t994 = true := rfl
private def t991 : ShortTree := SN (some h992) t993 t994
private theorem t991_ok : checkShortTree certSigmaS10Tbl st_1540 0 F [T,F] t991 = true := checkShortTree_node_of h992_ok t993_ok t994_ok
private def t988 : ShortTree := SN (some h989) t990 t991
private theorem t988_ok : checkShortTree certSigmaS10Tbl st_1540 0 F [F] t988 = true := checkShortTree_node_of h989_ok t990_ok t991_ok
private def t995 : ShortTree := (PR 0 0)
private theorem t995_ok : checkShortTree certSigmaS10Tbl st_1540 0 F [T] t995 = true := rfl
private def t987 : ShortTree := SN none t988 t995
private theorem t987_ok : checkShortTree certSigmaS10Tbl st_1540 0 F [] t987 = true := checkShortTree_node_of rfl t988_ok t995_ok
private theorem st_1540_ok : ∃ st mv, certSigmaS10Tbl.get 1540 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1540) (mv := MF 0 F (LS (SW 2384 0 1 0 0 [0,1,2,3,4,5,6,7])) t987) rfl (checkSigmaMove_freeze_of rfl rfl t987_ok)

private def st_1541 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 0)
private def h998 : HereWit := (DF 0)
private theorem h998_ok : checkHereWit certSigmaS10Tbl st_1541 0 [F] h998 = true := rfl
private def t999 : ShortTree := (PR 0 0)
private theorem t999_ok : checkShortTree certSigmaS10Tbl st_1541 0 F [F,F] t999 = true := rfl
private def h1001 : HereWit := (DF 0)
private theorem h1001_ok : checkHereWit certSigmaS10Tbl st_1541 0 [T,F] h1001 = true := rfl
private def t1002 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t1002_ok : checkShortTree certSigmaS10Tbl st_1541 0 F [F,T,F] t1002 = true := rfl
private def t1003 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 2387 1 0 0 0 [0,1,2,3,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t1003_ok : checkShortTree certSigmaS10Tbl st_1541 0 F [T,T,F] t1003 = true := rfl
private def t1000 : ShortTree := SN (some h1001) t1002 t1003
private theorem t1000_ok : checkShortTree certSigmaS10Tbl st_1541 0 F [T,F] t1000 = true := checkShortTree_node_of h1001_ok t1002_ok t1003_ok
private def t997 : ShortTree := SN (some h998) t999 t1000
private theorem t997_ok : checkShortTree certSigmaS10Tbl st_1541 0 F [F] t997 = true := checkShortTree_node_of h998_ok t999_ok t1000_ok
private def t1004 : ShortTree := (PR 0 0)
private theorem t1004_ok : checkShortTree certSigmaS10Tbl st_1541 0 F [T] t1004 = true := rfl
private def t996 : ShortTree := SN none t997 t1004
private theorem t996_ok : checkShortTree certSigmaS10Tbl st_1541 0 F [] t996 = true := checkShortTree_node_of rfl t997_ok t1004_ok
private theorem st_1541_ok : ∃ st mv, certSigmaS10Tbl.get 1541 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1541) (mv := MF 0 F (LS (SW 2386 0 1 0 0 [0,1,2,3,4,5,6,7])) t996) rfl (checkSigmaMove_freeze_of rfl rfl t996_ok)

private def st_1542 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F] [F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F]] [F] [])] 1)
private def lst_1542 : SState := ⟨st_1542.frags, setBit4 st_1542.lmask 2⟩
private def d1005_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1005_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1542 A0 0 F 4 d1005_tl = true := rfl
private def d1006_tl : List DesubTree := [(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(BP 2 [(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d1006_tl_ok : checkDesubChildren certSigmaS10Tbl lst_1542 (A0.setP 0 3) 0 T 6 d1006_tl = true := rfl
private def d1007 : DesubTree := (DL 0)
private theorem d1007_ok : checkDesubTree certSigmaS10Tbl lst_1542 ((A0.setP 0 3).setS 0 5) d1007 = true := rfl
private def d1006_l5 : List DesubTree := d1007 :: d1006_tl
private theorem d1006_l5_ok : checkDesubChildren certSigmaS10Tbl lst_1542 (A0.setP 0 3) 0 T 5 d1006_l5 = true := checkDesubChildren_cons_of d1007_ok d1006_tl_ok
private def d1008 : DesubTree := (DL 0)
private theorem d1008_ok : checkDesubTree certSigmaS10Tbl lst_1542 ((A0.setP 0 3).setS 0 4) d1008 = true := rfl
private def d1006_l4 : List DesubTree := d1008 :: d1006_l5
private theorem d1006_l4_ok : checkDesubChildren certSigmaS10Tbl lst_1542 (A0.setP 0 3) 0 T 4 d1006_l4 = true := checkDesubChildren_cons_of d1008_ok d1006_l5_ok
private def d1009 : DesubTree := (DL 0)
private theorem d1009_ok : checkDesubTree certSigmaS10Tbl lst_1542 ((A0.setP 0 3).setS 0 3) d1009 = true := rfl
private def d1006_l3 : List DesubTree := d1009 :: d1006_l4
private theorem d1006_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1542 (A0.setP 0 3) 0 T 3 d1006_l3 = true := checkDesubChildren_cons_of d1009_ok d1006_l4_ok
private def d1010 : DesubTree := (DL 0)
private theorem d1010_ok : checkDesubTree certSigmaS10Tbl lst_1542 ((A0.setP 0 3).setS 0 2) d1010 = true := rfl
private def d1006_l2 : List DesubTree := d1010 :: d1006_l3
private theorem d1006_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1542 (A0.setP 0 3) 0 T 2 d1006_l2 = true := checkDesubChildren_cons_of d1010_ok d1006_l3_ok
private def d1011 : DesubTree := (DL 0)
private theorem d1011_ok : checkDesubTree certSigmaS10Tbl lst_1542 ((A0.setP 0 3).setS 0 1) d1011 = true := rfl
private def d1006_l1 : List DesubTree := d1011 :: d1006_l2
private theorem d1006_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1542 (A0.setP 0 3) 0 T 1 d1006_l1 = true := checkDesubChildren_cons_of d1011_ok d1006_l2_ok
private def d1012 : DesubTree := (DL 0)
private theorem d1012_ok : checkDesubTree certSigmaS10Tbl lst_1542 ((A0.setP 0 3).setS 0 0) d1012 = true := rfl
private def d1006_l0 : List DesubTree := d1012 :: d1006_l1
private theorem d1006_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1542 (A0.setP 0 3) 0 T 0 d1006_l0 = true := checkDesubChildren_cons_of d1012_ok d1006_l1_ok
private def d1006 : DesubTree := BS 0 d1006_l0
private theorem d1006_ok : checkDesubTree certSigmaS10Tbl lst_1542 (A0.setP 0 3) d1006 = true := checkDesubTree_branchS_of rfl d1006_l0_ok
private def d1005_l3 : List DesubTree := d1006 :: d1005_tl
private theorem d1005_l3_ok : checkDesubChildren certSigmaS10Tbl lst_1542 A0 0 F 3 d1005_l3 = true := checkDesubChildren_cons_of d1006_ok d1005_tl_ok
private def d1013 : DesubTree := (DR 0)
private theorem d1013_ok : checkDesubTree certSigmaS10Tbl lst_1542 (A0.setP 0 2) d1013 = true := rfl
private def d1005_l2 : List DesubTree := d1013 :: d1005_l3
private theorem d1005_l2_ok : checkDesubChildren certSigmaS10Tbl lst_1542 A0 0 F 2 d1005_l2 = true := checkDesubChildren_cons_of d1013_ok d1005_l3_ok
private def d1014 : DesubTree := (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1)]),(DL 0),(DG 1 0),(DL 0),(DG 1 0)])
private theorem d1014_ok : checkDesubTree certSigmaS10Tbl lst_1542 (A0.setP 0 1) d1014 = true := rfl
private def d1005_l1 : List DesubTree := d1014 :: d1005_l2
private theorem d1005_l1_ok : checkDesubChildren certSigmaS10Tbl lst_1542 A0 0 F 1 d1005_l1 = true := checkDesubChildren_cons_of d1014_ok d1005_l2_ok
private def d1015 : DesubTree := (DR 0)
private theorem d1015_ok : checkDesubTree certSigmaS10Tbl lst_1542 (A0.setP 0 0) d1015 = true := rfl
private def d1005_l0 : List DesubTree := d1015 :: d1005_l1
private theorem d1005_l0_ok : checkDesubChildren certSigmaS10Tbl lst_1542 A0 0 F 0 d1005_l0 = true := checkDesubChildren_cons_of d1015_ok d1005_l1_ok
private def d1005 : DesubTree := BP 0 d1005_l0
private theorem d1005_ok : checkDesubTree certSigmaS10Tbl lst_1542 A0 d1005 = true := checkDesubTree_branchP_of rfl d1005_l0_ok
private def t1017 : ShortTree := (PL 7 0)
private theorem t1017_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [F] t1017 = true := rfl
private def h1019 : HereWit := (HS (SW 3820 1 0 0 0 [7,4,6,5,0,2,3,1]))
private theorem h1019_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T] h1019 = true := rfl
private def h1021 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1021_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T,F] h1021 = true := rfl
private def h1023 : HereWit := (DF 3)
private theorem h1023_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T,F,F] h1023 = true := rfl
private def t1024 : ShortTree := PF
private theorem t1024_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,F,F,F] t1024 = true := rfl
private def h1026 : HereWit := (DF 9)
private theorem h1026_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T,F,F,T] h1026 = true := rfl
private def t1027 : ShortTree := (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (DF 3))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)))
private theorem t1027_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,F,F,T,F] t1027 = true := rfl
private def t1028 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SL (DF 3)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t1028_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,F,F,T,T] t1028 = true := rfl
private def t1025 : ShortTree := SN (some h1026) t1027 t1028
private theorem t1025_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,F,F,T] t1025 = true := checkShortTree_node_of h1026_ok t1027_ok t1028_ok
private def t1022 : ShortTree := SN (some h1023) t1024 t1025
private theorem t1022_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,F,F] t1022 = true := checkShortTree_node_of h1023_ok t1024_ok t1025_ok
private def t1029 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 9)) PF)) PF) PF))) PF) PF))
private theorem t1029_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,F,T] t1029 = true := rfl
private def t1020 : ShortTree := SN (some h1021) t1022 t1029
private theorem t1020_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,F] t1020 = true := checkShortTree_node_of h1021_ok t1022_ok t1029_ok
private def h1031 : HereWit := (DF 7)
private theorem h1031_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T,T] h1031 = true := rfl
private def h1033 : HereWit := (DF 7)
private theorem h1033_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T,T,F] h1033 = true := rfl
private def h1035 : HereWit := (DF 3)
private theorem h1035_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T,T,F,F] h1035 = true := rfl
private def t1036 : ShortTree := PF
private theorem t1036_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F,F] t1036 = true := rfl
private def h1038 : HereWit := (DF 7)
private theorem h1038_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T,T,F,F,T] h1038 = true := rfl
private def h1040 : HereWit := (DF 9)
private theorem h1040_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T,T,F,F,T,F] h1040 = true := rfl
private def h1042 : HereWit := (DF 3)
private theorem h1042_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T,T,F,F,T,F,F] h1042 = true := rfl
private def t1043 : ShortTree := PF
private theorem t1043_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F,T,F,F,F] t1043 = true := rfl
private def h1045 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h1045_ok : checkHereWit certSigmaS10Tbl st_1542 2 [T,T,F,F,T,F,F,T] h1045 = true := rfl
private def t1046 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 9)) PF)))
private theorem t1046_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F,T,F,F,T,F] t1046 = true := rfl
private def t1047 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)
private theorem t1047_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F,T,F,F,T,T] t1047 = true := rfl
private def t1044 : ShortTree := SN (some h1045) t1046 t1047
private theorem t1044_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F,T,F,F,T] t1044 = true := checkShortTree_node_of h1045_ok t1046_ok t1047_ok
private def t1041 : ShortTree := SN (some h1042) t1043 t1044
private theorem t1041_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F,T,F,F] t1041 = true := checkShortTree_node_of h1042_ok t1043_ok t1044_ok
private def t1048 : ShortTree := (PL 7 0)
private theorem t1048_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F,T,F,T] t1048 = true := rfl
private def t1039 : ShortTree := SN (some h1040) t1041 t1048
private theorem t1039_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F,T,F] t1039 = true := checkShortTree_node_of h1040_ok t1041_ok t1048_ok
private def t1049 : ShortTree := (PL 7 0)
private theorem t1049_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F,T,T] t1049 = true := rfl
private def t1037 : ShortTree := SN (some h1038) t1039 t1049
private theorem t1037_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F,T] t1037 = true := checkShortTree_node_of h1038_ok t1039_ok t1049_ok
private def t1034 : ShortTree := SN (some h1035) t1036 t1037
private theorem t1034_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,F] t1034 = true := checkShortTree_node_of h1035_ok t1036_ok t1037_ok
private def t1050 : ShortTree := PF
private theorem t1050_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F,T] t1050 = true := rfl
private def t1032 : ShortTree := SN (some h1033) t1034 t1050
private theorem t1032_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,F] t1032 = true := checkShortTree_node_of h1033_ok t1034_ok t1050_ok
private def t1051 : ShortTree := PF
private theorem t1051_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T,T] t1051 = true := rfl
private def t1030 : ShortTree := SN (some h1031) t1032 t1051
private theorem t1030_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T,T] t1030 = true := checkShortTree_node_of h1031_ok t1032_ok t1051_ok
private def t1018 : ShortTree := SN (some h1019) t1020 t1030
private theorem t1018_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [T] t1018 = true := checkShortTree_node_of h1019_ok t1020_ok t1030_ok
private def t1016 : ShortTree := SN none t1017 t1018
private theorem t1016_ok : checkShortTree certSigmaS10Tbl st_1542 2 T [] t1016 = true := checkShortTree_node_of rfl t1017_ok t1018_ok
private theorem st_1542_ok : ∃ st mv, certSigmaS10Tbl.get 1542 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1542) (mv := MF 2 T (LD d1005) t1016) rfl (checkSigmaMove_freeze_of rfl d1005_ok t1016_ok)

private def sl15 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 1543 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 1544 sl16 = true := rfl

private def st_1545 : SState := (SS [(SF [0] [] [F,F,T,T,F,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F] [F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F]] [F] [])] 1)
private def t1053 : ShortTree := (PL 7 0)
private theorem t1053_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [F] t1053 = true := rfl
private def h1055 : HereWit := (HS (SW 3821 1 0 0 0 [4,7,6,5,0,2,1,3]))
private theorem h1055_ok : checkHereWit certSigmaS10Tbl st_1545 2 [T] h1055 = true := rfl
private def h1057 : HereWit := (DF 7)
private theorem h1057_ok : checkHereWit certSigmaS10Tbl st_1545 2 [T,F] h1057 = true := rfl
private def h1059 : HereWit := (DF 3)
private theorem h1059_ok : checkHereWit certSigmaS10Tbl st_1545 2 [T,F,F] h1059 = true := rfl
private def t1060 : ShortTree := PF
private theorem t1060_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [T,F,F,F] t1060 = true := rfl
private def h1062 : HereWit := (DF 7)
private theorem h1062_ok : checkHereWit certSigmaS10Tbl st_1545 2 [T,F,F,T] h1062 = true := rfl
private def t1063 : ShortTree := (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) (SN (some (DF 7)) (SL (DF 7)) PF))) PF) PF)))
private theorem t1063_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [T,F,F,T,F] t1063 = true := rfl
private def t1064 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t1064_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [T,F,F,T,T] t1064 = true := rfl
private def t1061 : ShortTree := SN (some h1062) t1063 t1064
private theorem t1061_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [T,F,F,T] t1061 = true := checkShortTree_node_of h1062_ok t1063_ok t1064_ok
private def t1058 : ShortTree := SN (some h1059) t1060 t1061
private theorem t1058_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [T,F,F] t1058 = true := checkShortTree_node_of h1059_ok t1060_ok t1061_ok
private def t1065 : ShortTree := (PL 7 0)
private theorem t1065_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [T,F,T] t1065 = true := rfl
private def t1056 : ShortTree := SN (some h1057) t1058 t1065
private theorem t1056_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [T,F] t1056 = true := checkShortTree_node_of h1057_ok t1058_ok t1065_ok
private def t1066 : ShortTree := (PL 7 0)
private theorem t1066_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [T,T] t1066 = true := rfl
private def t1054 : ShortTree := SN (some h1055) t1056 t1066
private theorem t1054_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [T] t1054 = true := checkShortTree_node_of h1055_ok t1056_ok t1066_ok
private def t1052 : ShortTree := SN none t1053 t1054
private theorem t1052_ok : checkShortTree certSigmaS10Tbl st_1545 2 T [] t1052 = true := checkShortTree_node_of rfl t1053_ok t1054_ok
private theorem st_1545_ok : ∃ st mv, certSigmaS10Tbl.get 1545 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1545) (mv := MF 2 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 7),(DG 3 0),(DL 7),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t1052) rfl (checkSigmaMove_freeze_of rfl rfl t1052_ok)

private def sl17 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PR 4 0) (PR 7 1))),
  (MF 1 T (LS (SW 2388 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 1546 sl17 = true := rfl

private def st_1548 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F]] [F] [])] 1)
private def t1067 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t1067_ok : checkShortTree certSigmaS10Tbl st_1548 1 T [] t1067 = true := rfl
private theorem st_1548_ok : ∃ st mv, certSigmaS10Tbl.get 1548 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1548) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t1067) rfl (checkSigmaMove_freeze_of rfl rfl t1067_ok)

theorem sigmaS10P16_ok :
    ∀ i, 1485 ≤ i → i < 1549 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1517
  · 
    by_cases h1 : i < 1502
    · 
      by_cases h2 : i < 1494
      · 
        by_cases h3 : i < 1490
        · 
          by_cases h4 : i < 1486
          · exact (by omega : 1485 = i) ▸ st_1485_ok
          · 
            by_cases h5 : i < 1489
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1489; omega)
            · exact (by omega : 1489 = i) ▸ st_1489_ok
        · 
          by_cases h6 : i < 1491
          · exact (by omega : 1490 = i) ▸ st_1490_ok
          · 
            by_cases h7 : i < 1493
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1493; omega)
            · exact (by omega : 1493 = i) ▸ st_1493_ok
      · 
        by_cases h8 : i < 1498
        · 
          by_cases h9 : i < 1495
          · exact (by omega : 1494 = i) ▸ st_1494_ok
          · 
            by_cases h10 : i < 1497
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1497; omega)
            · exact (by omega : 1497 = i) ▸ st_1497_ok
        · 
          by_cases h11 : i < 1499
          · exact (by omega : 1498 = i) ▸ st_1498_ok
          · 
            by_cases h12 : i < 1501
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1501; omega)
            · exact (by omega : 1501 = i) ▸ st_1501_ok
    · 
      by_cases h13 : i < 1510
      · 
        by_cases h14 : i < 1507
        · 
          by_cases h15 : i < 1504
          · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1504; omega)
          · 
            by_cases h16 : i < 1505
            · exact (by omega : 1504 = i) ▸ st_1504_ok
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1507; omega)
        · 
          by_cases h17 : i < 1508
          · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1508; omega)
          · 
            by_cases h18 : i < 1509
            · exact (by omega : 1508 = i) ▸ st_1508_ok
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1510; omega)
      · 
        by_cases h19 : i < 1513
        · 
          by_cases h20 : i < 1511
          · exact (by omega : 1510 = i) ▸ st_1510_ok
          · 
            by_cases h21 : i < 1512
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1512; omega)
            · exact (by omega : 1512 = i) ▸ st_1512_ok
        · 
          by_cases h22 : i < 1515
          · 
            by_cases h23 : i < 1514
            · exact (by omega : 1513 = i) ▸ st_1513_ok
            · exact (by omega : 1514 = i) ▸ st_1514_ok
          · 
            by_cases h24 : i < 1516
            · exact (by omega : 1515 = i) ▸ st_1515_ok
            · exact (by omega : 1516 = i) ▸ st_1516_ok
  · 
    by_cases h25 : i < 1534
    · 
      by_cases h26 : i < 1526
      · 
        by_cases h27 : i < 1522
        · 
          by_cases h28 : i < 1518
          · exact (by omega : 1517 = i) ▸ st_1517_ok
          · 
            by_cases h29 : i < 1521
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1521; omega)
            · exact (by omega : 1521 = i) ▸ st_1521_ok
        · 
          by_cases h30 : i < 1523
          · exact (by omega : 1522 = i) ▸ st_1522_ok
          · 
            by_cases h31 : i < 1525
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1525; omega)
            · exact (by omega : 1525 = i) ▸ st_1525_ok
      · 
        by_cases h32 : i < 1530
        · 
          by_cases h33 : i < 1528
          · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1528; omega)
          · 
            by_cases h34 : i < 1529
            · exact (by omega : 1528 = i) ▸ st_1528_ok
            · exact (by omega : 1529 = i) ▸ st_1529_ok
        · 
          by_cases h35 : i < 1531
          · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1531; omega)
          · 
            by_cases h36 : i < 1532
            · exact (by omega : 1531 = i) ▸ st_1531_ok
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1534; omega)
    · 
      by_cases h37 : i < 1541
      · 
        by_cases h38 : i < 1537
        · 
          by_cases h39 : i < 1535
          · exact (by omega : 1534 = i) ▸ st_1534_ok
          · 
            by_cases h40 : i < 1536
            · exact (by omega : 1535 = i) ▸ st_1535_ok
            · exact (by omega : 1536 = i) ▸ st_1536_ok
        · 
          by_cases h41 : i < 1539
          · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1539; omega)
          · 
            by_cases h42 : i < 1540
            · exact (by omega : 1539 = i) ▸ st_1539_ok
            · exact (by omega : 1540 = i) ▸ st_1540_ok
      · 
        by_cases h43 : i < 1544
        · 
          by_cases h44 : i < 1542
          · exact (by omega : 1541 = i) ▸ st_1541_ok
          · 
            by_cases h45 : i < 1543
            · exact (by omega : 1542 = i) ▸ st_1542_ok
            · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1544; omega)
        · 
          by_cases h46 : i < 1546
          · 
            by_cases h47 : i < 1545
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1545; omega)
            · exact (by omega : 1545 = i) ▸ st_1545_ok
          · 
            by_cases h48 : i < 1548
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1548; omega)
            · exact (by omega : 1548 = i) ▸ st_1548_ok

end SigmaS10P16

end XYXAvoid
