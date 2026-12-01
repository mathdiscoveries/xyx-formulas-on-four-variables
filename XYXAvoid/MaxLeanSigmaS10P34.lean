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
# Pure-Kernel `W_sigma` Verification Part 34 for `S10` (states 3005..3122)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P34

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

private def st_3005 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d0_tl : List DesubTree := [(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 10 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl st_3005 (A0.setS 0 9) 1 F 4 d1_tl = true := rfl
private def d2_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d2_tl_ok : checkDesubChildren certSigmaS10Tbl st_3005 ((A0.setS 0 9).setP 1 3) 2 T 0 d2_tl = true := rfl
private def d2 : DesubTree := BS 2 d2_tl
private theorem d2_ok : checkDesubTree certSigmaS10Tbl st_3005 ((A0.setS 0 9).setP 1 3) d2 = true := checkDesubTree_branchS_of rfl d2_tl_ok
private def d1_l3 : List DesubTree := d2 :: d1_tl
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl st_3005 (A0.setS 0 9) 1 F 3 d1_l3 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DG 2 1)
private theorem d3_ok : checkDesubTree certSigmaS10Tbl st_3005 ((A0.setS 0 9).setP 1 2) d3 = true := rfl
private def d1_l2 : List DesubTree := d3 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl st_3005 (A0.setS 0 9) 1 F 2 d1_l2 = true := checkDesubChildren_cons_of d3_ok d1_l3_ok
private def d4 : DesubTree := (DG 2 1)
private theorem d4_ok : checkDesubTree certSigmaS10Tbl st_3005 ((A0.setS 0 9).setP 1 1) d4 = true := rfl
private def d1_l1 : List DesubTree := d4 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl st_3005 (A0.setS 0 9) 1 F 1 d1_l1 = true := checkDesubChildren_cons_of d4_ok d1_l2_ok
private def d5 : DesubTree := (DG 2 1)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl st_3005 ((A0.setS 0 9).setP 1 0) d5 = true := rfl
private def d1_l0 : List DesubTree := d5 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl st_3005 (A0.setS 0 9) 1 F 0 d1_l0 = true := checkDesubChildren_cons_of d5_ok d1_l1_ok
private def d1 : DesubTree := BP 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl st_3005 (A0.setS 0 9) d1 = true := checkDesubTree_branchP_of rfl d1_l0_ok
private def d0_l9 : List DesubTree := d1 :: d0_tl
private theorem d0_l9_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 9 d0_l9 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d6 : DesubTree := (DL 0)
private theorem d6_ok : checkDesubTree certSigmaS10Tbl st_3005 (A0.setS 0 8) d6 = true := rfl
private def d0_l8 : List DesubTree := d6 :: d0_l9
private theorem d0_l8_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 8 d0_l8 = true := checkDesubChildren_cons_of d6_ok d0_l9_ok
private def d7 : DesubTree := (DL 0)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl st_3005 (A0.setS 0 7) d7 = true := rfl
private def d0_l7 : List DesubTree := d7 :: d0_l8
private theorem d0_l7_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 7 d0_l7 = true := checkDesubChildren_cons_of d7_ok d0_l8_ok
private def d8 : DesubTree := (DL 0)
private theorem d8_ok : checkDesubTree certSigmaS10Tbl st_3005 (A0.setS 0 6) d8 = true := rfl
private def d0_l6 : List DesubTree := d8 :: d0_l7
private theorem d0_l6_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 6 d0_l6 = true := checkDesubChildren_cons_of d8_ok d0_l7_ok
private def d9 : DesubTree := (DL 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl st_3005 (A0.setS 0 5) d9 = true := rfl
private def d0_l5 : List DesubTree := d9 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 5 d0_l5 = true := checkDesubChildren_cons_of d9_ok d0_l6_ok
private def d10 : DesubTree := (DL 0)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl st_3005 (A0.setS 0 4) d10 = true := rfl
private def d0_l4 : List DesubTree := d10 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 4 d0_l4 = true := checkDesubChildren_cons_of d10_ok d0_l5_ok
private def d11 : DesubTree := (DL 0)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl st_3005 (A0.setS 0 3) d11 = true := rfl
private def d0_l3 : List DesubTree := d11 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 3 d0_l3 = true := checkDesubChildren_cons_of d11_ok d0_l4_ok
private def d12 : DesubTree := (DL 0)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl st_3005 (A0.setS 0 2) d12 = true := rfl
private def d0_l2 : List DesubTree := d12 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 2 d0_l2 = true := checkDesubChildren_cons_of d12_ok d0_l3_ok
private def d13 : DesubTree := (DL 0)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl st_3005 (A0.setS 0 1) d13 = true := rfl
private def d0_l1 : List DesubTree := d13 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d13_ok d0_l2_ok
private def d14 : DesubTree := (DL 0)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl st_3005 (A0.setS 0 0) d14 = true := rfl
private def d0_l0 : List DesubTree := d14 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl st_3005 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d14_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl st_3005 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private theorem st_3005_ok : ∃ st mv, certSigmaS10Tbl.get 3005 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3005) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_3006 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d15_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 750 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d15_tl_ok : checkDesubChildren certSigmaS10Tbl st_3006 A0 0 T 0 d15_tl = true := rfl
private def d15 : DesubTree := BS 0 d15_tl
private theorem d15_ok : checkDesubTree certSigmaS10Tbl st_3006 A0 d15 = true := checkDesubTree_branchS_of rfl d15_tl_ok
private theorem st_3006_ok : ∃ st mv, certSigmaS10Tbl.get 3006 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3006) (mv := MD d15) rfl (checkSigmaMove_desub_of rfl d15_ok)

private def st_3007 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d16_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3650 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d16_tl_ok : checkDesubChildren certSigmaS10Tbl st_3007 A0 0 T 0 d16_tl = true := rfl
private def d16 : DesubTree := BS 0 d16_tl
private theorem d16_ok : checkDesubTree certSigmaS10Tbl st_3007 A0 d16 = true := checkDesubTree_branchS_of rfl d16_tl_ok
private theorem st_3007_ok : ∃ st mv, certSigmaS10Tbl.get 3007 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3007) (mv := MD d16) rfl (checkSigmaMove_desub_of rfl d16_ok)

private def st_3008 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d17_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 754 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d17_tl_ok : checkDesubChildren certSigmaS10Tbl st_3008 A0 0 T 0 d17_tl = true := rfl
private def d17 : DesubTree := BS 0 d17_tl
private theorem d17_ok : checkDesubTree certSigmaS10Tbl st_3008 A0 d17 = true := checkDesubTree_branchS_of rfl d17_tl_ok
private theorem st_3008_ok : ∃ st mv, certSigmaS10Tbl.get 3008 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3008) (mv := MD d17) rfl (checkSigmaMove_desub_of rfl d17_ok)

private def sl0 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3656 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 3009 sl0 = true := rfl

private def st_3010 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d18_tl : List DesubTree := [(DL 0)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 10 d18_tl = true := rfl
private def d19_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS10Tbl st_3010 (A0.setS 0 9) 1 F 4 d19_tl = true := rfl
private def d20_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d20_tl_ok : checkDesubChildren certSigmaS10Tbl st_3010 ((A0.setS 0 9).setP 1 3) 2 T 0 d20_tl = true := rfl
private def d20 : DesubTree := BS 2 d20_tl
private theorem d20_ok : checkDesubTree certSigmaS10Tbl st_3010 ((A0.setS 0 9).setP 1 3) d20 = true := checkDesubTree_branchS_of rfl d20_tl_ok
private def d19_l3 : List DesubTree := d20 :: d19_tl
private theorem d19_l3_ok : checkDesubChildren certSigmaS10Tbl st_3010 (A0.setS 0 9) 1 F 3 d19_l3 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DG 2 1)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl st_3010 ((A0.setS 0 9).setP 1 2) d21 = true := rfl
private def d19_l2 : List DesubTree := d21 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS10Tbl st_3010 (A0.setS 0 9) 1 F 2 d19_l2 = true := checkDesubChildren_cons_of d21_ok d19_l3_ok
private def d22 : DesubTree := (DG 2 1)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl st_3010 ((A0.setS 0 9).setP 1 1) d22 = true := rfl
private def d19_l1 : List DesubTree := d22 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS10Tbl st_3010 (A0.setS 0 9) 1 F 1 d19_l1 = true := checkDesubChildren_cons_of d22_ok d19_l2_ok
private def d23 : DesubTree := (DG 2 1)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl st_3010 ((A0.setS 0 9).setP 1 0) d23 = true := rfl
private def d19_l0 : List DesubTree := d23 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS10Tbl st_3010 (A0.setS 0 9) 1 F 0 d19_l0 = true := checkDesubChildren_cons_of d23_ok d19_l1_ok
private def d19 : DesubTree := BP 1 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS10Tbl st_3010 (A0.setS 0 9) d19 = true := checkDesubTree_branchP_of rfl d19_l0_ok
private def d18_l9 : List DesubTree := d19 :: d18_tl
private theorem d18_l9_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 9 d18_l9 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d24 : DesubTree := (DL 0)
private theorem d24_ok : checkDesubTree certSigmaS10Tbl st_3010 (A0.setS 0 8) d24 = true := rfl
private def d18_l8 : List DesubTree := d24 :: d18_l9
private theorem d18_l8_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 8 d18_l8 = true := checkDesubChildren_cons_of d24_ok d18_l9_ok
private def d25 : DesubTree := (DL 0)
private theorem d25_ok : checkDesubTree certSigmaS10Tbl st_3010 (A0.setS 0 7) d25 = true := rfl
private def d18_l7 : List DesubTree := d25 :: d18_l8
private theorem d18_l7_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 7 d18_l7 = true := checkDesubChildren_cons_of d25_ok d18_l8_ok
private def d26 : DesubTree := (DL 0)
private theorem d26_ok : checkDesubTree certSigmaS10Tbl st_3010 (A0.setS 0 6) d26 = true := rfl
private def d18_l6 : List DesubTree := d26 :: d18_l7
private theorem d18_l6_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 6 d18_l6 = true := checkDesubChildren_cons_of d26_ok d18_l7_ok
private def d27 : DesubTree := (DL 0)
private theorem d27_ok : checkDesubTree certSigmaS10Tbl st_3010 (A0.setS 0 5) d27 = true := rfl
private def d18_l5 : List DesubTree := d27 :: d18_l6
private theorem d18_l5_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 5 d18_l5 = true := checkDesubChildren_cons_of d27_ok d18_l6_ok
private def d28 : DesubTree := (DL 0)
private theorem d28_ok : checkDesubTree certSigmaS10Tbl st_3010 (A0.setS 0 4) d28 = true := rfl
private def d18_l4 : List DesubTree := d28 :: d18_l5
private theorem d18_l4_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 4 d18_l4 = true := checkDesubChildren_cons_of d28_ok d18_l5_ok
private def d29 : DesubTree := (DL 0)
private theorem d29_ok : checkDesubTree certSigmaS10Tbl st_3010 (A0.setS 0 3) d29 = true := rfl
private def d18_l3 : List DesubTree := d29 :: d18_l4
private theorem d18_l3_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 3 d18_l3 = true := checkDesubChildren_cons_of d29_ok d18_l4_ok
private def d30 : DesubTree := (DL 0)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl st_3010 (A0.setS 0 2) d30 = true := rfl
private def d18_l2 : List DesubTree := d30 :: d18_l3
private theorem d18_l2_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 2 d18_l2 = true := checkDesubChildren_cons_of d30_ok d18_l3_ok
private def d31 : DesubTree := (DL 0)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl st_3010 (A0.setS 0 1) d31 = true := rfl
private def d18_l1 : List DesubTree := d31 :: d18_l2
private theorem d18_l1_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 1 d18_l1 = true := checkDesubChildren_cons_of d31_ok d18_l2_ok
private def d32 : DesubTree := (DL 0)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl st_3010 (A0.setS 0 0) d32 = true := rfl
private def d18_l0 : List DesubTree := d32 :: d18_l1
private theorem d18_l0_ok : checkDesubChildren certSigmaS10Tbl st_3010 A0 0 T 0 d18_l0 = true := checkDesubChildren_cons_of d32_ok d18_l1_ok
private def d18 : DesubTree := BS 0 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS10Tbl st_3010 A0 d18 = true := checkDesubTree_branchS_of rfl d18_l0_ok
private theorem st_3010_ok : ∃ st mv, certSigmaS10Tbl.get 3010 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3010) (mv := MD d18) rfl (checkSigmaMove_desub_of rfl d18_ok)

private def st_3011 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d33_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d33_tl_ok : checkDesubChildren certSigmaS10Tbl st_3011 A0 0 T 0 d33_tl = true := rfl
private def d33 : DesubTree := BS 0 d33_tl
private theorem d33_ok : checkDesubTree certSigmaS10Tbl st_3011 A0 d33 = true := checkDesubTree_branchS_of rfl d33_tl_ok
private theorem st_3011_ok : ∃ st mv, certSigmaS10Tbl.get 3011 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3011) (mv := MD d33) rfl (checkSigmaMove_desub_of rfl d33_ok)

private def st_3012 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d34_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3678 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d34_tl_ok : checkDesubChildren certSigmaS10Tbl st_3012 A0 0 T 0 d34_tl = true := rfl
private def d34 : DesubTree := BS 0 d34_tl
private theorem d34_ok : checkDesubTree certSigmaS10Tbl st_3012 A0 d34 = true := checkDesubTree_branchS_of rfl d34_tl_ok
private theorem st_3012_ok : ∃ st mv, certSigmaS10Tbl.get 3012 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3012) (mv := MD d34) rfl (checkSigmaMove_desub_of rfl d34_ok)

private def st_3013 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d35_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3690 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d35_tl_ok : checkDesubChildren certSigmaS10Tbl st_3013 A0 0 T 0 d35_tl = true := rfl
private def d35 : DesubTree := BS 0 d35_tl
private theorem d35_ok : checkDesubTree certSigmaS10Tbl st_3013 A0 d35 = true := checkDesubTree_branchS_of rfl d35_tl_ok
private theorem st_3013_ok : ∃ st mv, certSigmaS10Tbl.get 3013 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3013) (mv := MD d35) rfl (checkSigmaMove_desub_of rfl d35_ok)

private def sl1 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3682 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 3014 sl1 = true := rfl

private def st_3015 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d36_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3672 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d36_tl_ok : checkDesubChildren certSigmaS10Tbl st_3015 A0 0 T 0 d36_tl = true := rfl
private def d36 : DesubTree := BS 0 d36_tl
private theorem d36_ok : checkDesubTree certSigmaS10Tbl st_3015 A0 d36 = true := checkDesubTree_branchS_of rfl d36_tl_ok
private theorem st_3015_ok : ∃ st mv, certSigmaS10Tbl.get 3015 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3015) (mv := MD d36) rfl (checkSigmaMove_desub_of rfl d36_ok)

private def sl2 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 2347 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 3016 sl2 = true := rfl

private def st_3017 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d37_tl : List DesubTree := [(DL 0)]
private theorem d37_tl_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 10 d37_tl = true := rfl
private def d38_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d38_tl_ok : checkDesubChildren certSigmaS10Tbl st_3017 (A0.setS 0 9) 1 F 4 d38_tl = true := rfl
private def d39_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 704 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d39_tl_ok : checkDesubChildren certSigmaS10Tbl st_3017 ((A0.setS 0 9).setP 1 3) 2 T 0 d39_tl = true := rfl
private def d39 : DesubTree := BS 2 d39_tl
private theorem d39_ok : checkDesubTree certSigmaS10Tbl st_3017 ((A0.setS 0 9).setP 1 3) d39 = true := checkDesubTree_branchS_of rfl d39_tl_ok
private def d38_l3 : List DesubTree := d39 :: d38_tl
private theorem d38_l3_ok : checkDesubChildren certSigmaS10Tbl st_3017 (A0.setS 0 9) 1 F 3 d38_l3 = true := checkDesubChildren_cons_of d39_ok d38_tl_ok
private def d40 : DesubTree := (DG 2 1)
private theorem d40_ok : checkDesubTree certSigmaS10Tbl st_3017 ((A0.setS 0 9).setP 1 2) d40 = true := rfl
private def d38_l2 : List DesubTree := d40 :: d38_l3
private theorem d38_l2_ok : checkDesubChildren certSigmaS10Tbl st_3017 (A0.setS 0 9) 1 F 2 d38_l2 = true := checkDesubChildren_cons_of d40_ok d38_l3_ok
private def d41 : DesubTree := (DG 2 1)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl st_3017 ((A0.setS 0 9).setP 1 1) d41 = true := rfl
private def d38_l1 : List DesubTree := d41 :: d38_l2
private theorem d38_l1_ok : checkDesubChildren certSigmaS10Tbl st_3017 (A0.setS 0 9) 1 F 1 d38_l1 = true := checkDesubChildren_cons_of d41_ok d38_l2_ok
private def d42 : DesubTree := (DG 2 1)
private theorem d42_ok : checkDesubTree certSigmaS10Tbl st_3017 ((A0.setS 0 9).setP 1 0) d42 = true := rfl
private def d38_l0 : List DesubTree := d42 :: d38_l1
private theorem d38_l0_ok : checkDesubChildren certSigmaS10Tbl st_3017 (A0.setS 0 9) 1 F 0 d38_l0 = true := checkDesubChildren_cons_of d42_ok d38_l1_ok
private def d38 : DesubTree := BP 1 d38_l0
private theorem d38_ok : checkDesubTree certSigmaS10Tbl st_3017 (A0.setS 0 9) d38 = true := checkDesubTree_branchP_of rfl d38_l0_ok
private def d37_l9 : List DesubTree := d38 :: d37_tl
private theorem d37_l9_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 9 d37_l9 = true := checkDesubChildren_cons_of d38_ok d37_tl_ok
private def d43 : DesubTree := (DL 0)
private theorem d43_ok : checkDesubTree certSigmaS10Tbl st_3017 (A0.setS 0 8) d43 = true := rfl
private def d37_l8 : List DesubTree := d43 :: d37_l9
private theorem d37_l8_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 8 d37_l8 = true := checkDesubChildren_cons_of d43_ok d37_l9_ok
private def d44 : DesubTree := (DL 0)
private theorem d44_ok : checkDesubTree certSigmaS10Tbl st_3017 (A0.setS 0 7) d44 = true := rfl
private def d37_l7 : List DesubTree := d44 :: d37_l8
private theorem d37_l7_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 7 d37_l7 = true := checkDesubChildren_cons_of d44_ok d37_l8_ok
private def d45 : DesubTree := (DL 0)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl st_3017 (A0.setS 0 6) d45 = true := rfl
private def d37_l6 : List DesubTree := d45 :: d37_l7
private theorem d37_l6_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 6 d37_l6 = true := checkDesubChildren_cons_of d45_ok d37_l7_ok
private def d46 : DesubTree := (DL 0)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl st_3017 (A0.setS 0 5) d46 = true := rfl
private def d37_l5 : List DesubTree := d46 :: d37_l6
private theorem d37_l5_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 5 d37_l5 = true := checkDesubChildren_cons_of d46_ok d37_l6_ok
private def d47 : DesubTree := (DL 0)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl st_3017 (A0.setS 0 4) d47 = true := rfl
private def d37_l4 : List DesubTree := d47 :: d37_l5
private theorem d37_l4_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 4 d37_l4 = true := checkDesubChildren_cons_of d47_ok d37_l5_ok
private def d48 : DesubTree := (DL 0)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl st_3017 (A0.setS 0 3) d48 = true := rfl
private def d37_l3 : List DesubTree := d48 :: d37_l4
private theorem d37_l3_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 3 d37_l3 = true := checkDesubChildren_cons_of d48_ok d37_l4_ok
private def d49 : DesubTree := (DL 0)
private theorem d49_ok : checkDesubTree certSigmaS10Tbl st_3017 (A0.setS 0 2) d49 = true := rfl
private def d37_l2 : List DesubTree := d49 :: d37_l3
private theorem d37_l2_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 2 d37_l2 = true := checkDesubChildren_cons_of d49_ok d37_l3_ok
private def d50 : DesubTree := (DL 0)
private theorem d50_ok : checkDesubTree certSigmaS10Tbl st_3017 (A0.setS 0 1) d50 = true := rfl
private def d37_l1 : List DesubTree := d50 :: d37_l2
private theorem d37_l1_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 1 d37_l1 = true := checkDesubChildren_cons_of d50_ok d37_l2_ok
private def d51 : DesubTree := (DL 0)
private theorem d51_ok : checkDesubTree certSigmaS10Tbl st_3017 (A0.setS 0 0) d51 = true := rfl
private def d37_l0 : List DesubTree := d51 :: d37_l1
private theorem d37_l0_ok : checkDesubChildren certSigmaS10Tbl st_3017 A0 0 T 0 d37_l0 = true := checkDesubChildren_cons_of d51_ok d37_l1_ok
private def d37 : DesubTree := BS 0 d37_l0
private theorem d37_ok : checkDesubTree certSigmaS10Tbl st_3017 A0 d37 = true := checkDesubTree_branchS_of rfl d37_l0_ok
private theorem st_3017_ok : ∃ st mv, certSigmaS10Tbl.get 3017 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3017) (mv := MD d37) rfl (checkSigmaMove_desub_of rfl d37_ok)

private def st_3018 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d52_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DL 4),(BP 1 [(DR 4),(DR 5),(DR 4),(DN (SW 751 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d52_tl_ok : checkDesubChildren certSigmaS10Tbl st_3018 A0 0 T 0 d52_tl = true := rfl
private def d52 : DesubTree := BS 0 d52_tl
private theorem d52_ok : checkDesubTree certSigmaS10Tbl st_3018 A0 d52 = true := checkDesubTree_branchS_of rfl d52_tl_ok
private theorem st_3018_ok : ∃ st mv, certSigmaS10Tbl.get 3018 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3018) (mv := MD d52) rfl (checkSigmaMove_desub_of rfl d52_ok)

private def st_3019 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d53_tl : List DesubTree := [(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d53_tl_ok : checkDesubChildren certSigmaS10Tbl st_3019 A0 1 T 0 d53_tl = true := rfl
private def d53 : DesubTree := BS 1 d53_tl
private theorem d53_ok : checkDesubTree certSigmaS10Tbl st_3019 A0 d53 = true := checkDesubTree_branchS_of rfl d53_tl_ok
private theorem st_3019_ok : ∃ st mv, certSigmaS10Tbl.get 3019 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3019) (mv := MD d53) rfl (checkSigmaMove_desub_of rfl d53_ok)

private def st_3020 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d54_tl : List DesubTree := [(DL 0)]
private theorem d54_tl_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 10 d54_tl = true := rfl
private def d55_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d55_tl_ok : checkDesubChildren certSigmaS10Tbl st_3020 (A0.setS 0 9) 1 F 4 d55_tl = true := rfl
private def d56_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 913 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d56_tl_ok : checkDesubChildren certSigmaS10Tbl st_3020 ((A0.setS 0 9).setP 1 3) 2 T 0 d56_tl = true := rfl
private def d56 : DesubTree := BS 2 d56_tl
private theorem d56_ok : checkDesubTree certSigmaS10Tbl st_3020 ((A0.setS 0 9).setP 1 3) d56 = true := checkDesubTree_branchS_of rfl d56_tl_ok
private def d55_l3 : List DesubTree := d56 :: d55_tl
private theorem d55_l3_ok : checkDesubChildren certSigmaS10Tbl st_3020 (A0.setS 0 9) 1 F 3 d55_l3 = true := checkDesubChildren_cons_of d56_ok d55_tl_ok
private def d57 : DesubTree := (DG 2 1)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl st_3020 ((A0.setS 0 9).setP 1 2) d57 = true := rfl
private def d55_l2 : List DesubTree := d57 :: d55_l3
private theorem d55_l2_ok : checkDesubChildren certSigmaS10Tbl st_3020 (A0.setS 0 9) 1 F 2 d55_l2 = true := checkDesubChildren_cons_of d57_ok d55_l3_ok
private def d58 : DesubTree := (DG 2 1)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl st_3020 ((A0.setS 0 9).setP 1 1) d58 = true := rfl
private def d55_l1 : List DesubTree := d58 :: d55_l2
private theorem d55_l1_ok : checkDesubChildren certSigmaS10Tbl st_3020 (A0.setS 0 9) 1 F 1 d55_l1 = true := checkDesubChildren_cons_of d58_ok d55_l2_ok
private def d59 : DesubTree := (DG 2 1)
private theorem d59_ok : checkDesubTree certSigmaS10Tbl st_3020 ((A0.setS 0 9).setP 1 0) d59 = true := rfl
private def d55_l0 : List DesubTree := d59 :: d55_l1
private theorem d55_l0_ok : checkDesubChildren certSigmaS10Tbl st_3020 (A0.setS 0 9) 1 F 0 d55_l0 = true := checkDesubChildren_cons_of d59_ok d55_l1_ok
private def d55 : DesubTree := BP 1 d55_l0
private theorem d55_ok : checkDesubTree certSigmaS10Tbl st_3020 (A0.setS 0 9) d55 = true := checkDesubTree_branchP_of rfl d55_l0_ok
private def d54_l9 : List DesubTree := d55 :: d54_tl
private theorem d54_l9_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 9 d54_l9 = true := checkDesubChildren_cons_of d55_ok d54_tl_ok
private def d60 : DesubTree := (DL 0)
private theorem d60_ok : checkDesubTree certSigmaS10Tbl st_3020 (A0.setS 0 8) d60 = true := rfl
private def d54_l8 : List DesubTree := d60 :: d54_l9
private theorem d54_l8_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 8 d54_l8 = true := checkDesubChildren_cons_of d60_ok d54_l9_ok
private def d61 : DesubTree := (DL 0)
private theorem d61_ok : checkDesubTree certSigmaS10Tbl st_3020 (A0.setS 0 7) d61 = true := rfl
private def d54_l7 : List DesubTree := d61 :: d54_l8
private theorem d54_l7_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 7 d54_l7 = true := checkDesubChildren_cons_of d61_ok d54_l8_ok
private def d62 : DesubTree := (DL 0)
private theorem d62_ok : checkDesubTree certSigmaS10Tbl st_3020 (A0.setS 0 6) d62 = true := rfl
private def d54_l6 : List DesubTree := d62 :: d54_l7
private theorem d54_l6_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 6 d54_l6 = true := checkDesubChildren_cons_of d62_ok d54_l7_ok
private def d63 : DesubTree := (DL 0)
private theorem d63_ok : checkDesubTree certSigmaS10Tbl st_3020 (A0.setS 0 5) d63 = true := rfl
private def d54_l5 : List DesubTree := d63 :: d54_l6
private theorem d54_l5_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 5 d54_l5 = true := checkDesubChildren_cons_of d63_ok d54_l6_ok
private def d64 : DesubTree := (DL 0)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl st_3020 (A0.setS 0 4) d64 = true := rfl
private def d54_l4 : List DesubTree := d64 :: d54_l5
private theorem d54_l4_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 4 d54_l4 = true := checkDesubChildren_cons_of d64_ok d54_l5_ok
private def d65 : DesubTree := (DL 0)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl st_3020 (A0.setS 0 3) d65 = true := rfl
private def d54_l3 : List DesubTree := d65 :: d54_l4
private theorem d54_l3_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 3 d54_l3 = true := checkDesubChildren_cons_of d65_ok d54_l4_ok
private def d66 : DesubTree := (DL 0)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl st_3020 (A0.setS 0 2) d66 = true := rfl
private def d54_l2 : List DesubTree := d66 :: d54_l3
private theorem d54_l2_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 2 d54_l2 = true := checkDesubChildren_cons_of d66_ok d54_l3_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl st_3020 (A0.setS 0 1) d67 = true := rfl
private def d54_l1 : List DesubTree := d67 :: d54_l2
private theorem d54_l1_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 1 d54_l1 = true := checkDesubChildren_cons_of d67_ok d54_l2_ok
private def d68 : DesubTree := (DL 0)
private theorem d68_ok : checkDesubTree certSigmaS10Tbl st_3020 (A0.setS 0 0) d68 = true := rfl
private def d54_l0 : List DesubTree := d68 :: d54_l1
private theorem d54_l0_ok : checkDesubChildren certSigmaS10Tbl st_3020 A0 0 T 0 d54_l0 = true := checkDesubChildren_cons_of d68_ok d54_l1_ok
private def d54 : DesubTree := BS 0 d54_l0
private theorem d54_ok : checkDesubTree certSigmaS10Tbl st_3020 A0 d54 = true := checkDesubTree_branchS_of rfl d54_l0_ok
private theorem st_3020_ok : ∃ st mv, certSigmaS10Tbl.get 3020 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3020) (mv := MD d54) rfl (checkSigmaMove_desub_of rfl d54_ok)

private def st_3021 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d69_tl : List DesubTree := [(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 3638 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d69_tl_ok : checkDesubChildren certSigmaS10Tbl st_3021 A0 1 T 0 d69_tl = true := rfl
private def d69 : DesubTree := BS 1 d69_tl
private theorem d69_ok : checkDesubTree certSigmaS10Tbl st_3021 A0 d69 = true := checkDesubTree_branchS_of rfl d69_tl_ok
private theorem st_3021_ok : ∃ st mv, certSigmaS10Tbl.get 3021 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3021) (mv := MD d69) rfl (checkSigmaMove_desub_of rfl d69_ok)

private def sl3 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 2341 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 3022 sl3 = true := rfl

private def st_3023 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d70_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3633 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d70_tl_ok : checkDesubChildren certSigmaS10Tbl st_3023 A0 0 T 0 d70_tl = true := rfl
private def d70 : DesubTree := BS 0 d70_tl
private theorem d70_ok : checkDesubTree certSigmaS10Tbl st_3023 A0 d70 = true := checkDesubTree_branchS_of rfl d70_tl_ok
private theorem st_3023_ok : ∃ st mv, certSigmaS10Tbl.get 3023 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3023) (mv := MD d70) rfl (checkSigmaMove_desub_of rfl d70_ok)

private def sl4 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3694 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 3024 sl4 = true := rfl

private def st_3025 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 15)
private def d71_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 6),(DL 6),(DL 6)]
private theorem d71_tl_ok : checkDesubChildren certSigmaS10Tbl st_3025 A0 2 T 6 d71_tl = true := rfl
private def d72 : DesubTree := (DL 6)
private theorem d72_ok : checkDesubTree certSigmaS10Tbl st_3025 (A0.setS 2 5) d72 = true := rfl
private def d71_l5 : List DesubTree := d72 :: d71_tl
private theorem d71_l5_ok : checkDesubChildren certSigmaS10Tbl st_3025 A0 2 T 5 d71_l5 = true := checkDesubChildren_cons_of d72_ok d71_tl_ok
private def d73 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d73_ok : checkDesubTree certSigmaS10Tbl st_3025 (A0.setS 2 4) d73 = true := rfl
private def d71_l4 : List DesubTree := d73 :: d71_l5
private theorem d71_l4_ok : checkDesubChildren certSigmaS10Tbl st_3025 A0 2 T 4 d71_l4 = true := checkDesubChildren_cons_of d73_ok d71_l5_ok
private def d74 : DesubTree := (DL 6)
private theorem d74_ok : checkDesubTree certSigmaS10Tbl st_3025 (A0.setS 2 3) d74 = true := rfl
private def d71_l3 : List DesubTree := d74 :: d71_l4
private theorem d71_l3_ok : checkDesubChildren certSigmaS10Tbl st_3025 A0 2 T 3 d71_l3 = true := checkDesubChildren_cons_of d74_ok d71_l4_ok
private def d75 : DesubTree := (DL 6)
private theorem d75_ok : checkDesubTree certSigmaS10Tbl st_3025 (A0.setS 2 2) d75 = true := rfl
private def d71_l2 : List DesubTree := d75 :: d71_l3
private theorem d71_l2_ok : checkDesubChildren certSigmaS10Tbl st_3025 A0 2 T 2 d71_l2 = true := checkDesubChildren_cons_of d75_ok d71_l3_ok
private def d76_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d76_tl_ok : checkDesubChildren certSigmaS10Tbl st_3025 (A0.setS 2 1) 0 F 4 d76_tl = true := rfl
private def d77_tl : List DesubTree := [(DG 0 0)]
private theorem d77_tl_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 10 d77_tl = true := rfl
private def d78_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d78_tl_ok : checkDesubChildren certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 9) 3 F 4 d78_tl = true := rfl
private def d79_tl : List DesubTree := [(DG 2 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DN (SW 664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d79_tl_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 3 3) 3 T 0 d79_tl = true := rfl
private def d79 : DesubTree := BS 3 d79_tl
private theorem d79_ok : checkDesubTree certSigmaS10Tbl st_3025 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 3 3) d79 = true := checkDesubTree_branchS_of rfl d79_tl_ok
private def d78_l3 : List DesubTree := d79 :: d78_tl
private theorem d78_l3_ok : checkDesubChildren certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 9) 3 F 3 d78_l3 = true := checkDesubChildren_cons_of d79_ok d78_tl_ok
private def d80 : DesubTree := (DG 5 1)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl st_3025 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 3 2) d80 = true := rfl
private def d78_l2 : List DesubTree := d80 :: d78_l3
private theorem d78_l2_ok : checkDesubChildren certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 9) 3 F 2 d78_l2 = true := checkDesubChildren_cons_of d80_ok d78_l3_ok
private def d81 : DesubTree := (DG 5 1)
private theorem d81_ok : checkDesubTree certSigmaS10Tbl st_3025 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 3 1) d81 = true := rfl
private def d78_l1 : List DesubTree := d81 :: d78_l2
private theorem d78_l1_ok : checkDesubChildren certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 9) 3 F 1 d78_l1 = true := checkDesubChildren_cons_of d81_ok d78_l2_ok
private def d82 : DesubTree := (DG 5 1)
private theorem d82_ok : checkDesubTree certSigmaS10Tbl st_3025 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 3 0) d82 = true := rfl
private def d78_l0 : List DesubTree := d82 :: d78_l1
private theorem d78_l0_ok : checkDesubChildren certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 9) 3 F 0 d78_l0 = true := checkDesubChildren_cons_of d82_ok d78_l1_ok
private def d78 : DesubTree := BP 3 d78_l0
private theorem d78_ok : checkDesubTree certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 9) d78 = true := checkDesubTree_branchP_of rfl d78_l0_ok
private def d77_l9 : List DesubTree := d78 :: d77_tl
private theorem d77_l9_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 9 d77_l9 = true := checkDesubChildren_cons_of d78_ok d77_tl_ok
private def d83 : DesubTree := (DG 0 0)
private theorem d83_ok : checkDesubTree certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 8) d83 = true := rfl
private def d77_l8 : List DesubTree := d83 :: d77_l9
private theorem d77_l8_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 8 d77_l8 = true := checkDesubChildren_cons_of d83_ok d77_l9_ok
private def d84 : DesubTree := (DG 0 0)
private theorem d84_ok : checkDesubTree certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 7) d84 = true := rfl
private def d77_l7 : List DesubTree := d84 :: d77_l8
private theorem d77_l7_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 7 d77_l7 = true := checkDesubChildren_cons_of d84_ok d77_l8_ok
private def d85 : DesubTree := (DG 0 0)
private theorem d85_ok : checkDesubTree certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 6) d85 = true := rfl
private def d77_l6 : List DesubTree := d85 :: d77_l7
private theorem d77_l6_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 6 d77_l6 = true := checkDesubChildren_cons_of d85_ok d77_l7_ok
private def d86 : DesubTree := (DG 0 0)
private theorem d86_ok : checkDesubTree certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 5) d86 = true := rfl
private def d77_l5 : List DesubTree := d86 :: d77_l6
private theorem d77_l5_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 5 d77_l5 = true := checkDesubChildren_cons_of d86_ok d77_l6_ok
private def d87 : DesubTree := (DG 0 0)
private theorem d87_ok : checkDesubTree certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 4) d87 = true := rfl
private def d77_l4 : List DesubTree := d87 :: d77_l5
private theorem d77_l4_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 4 d77_l4 = true := checkDesubChildren_cons_of d87_ok d77_l5_ok
private def d88 : DesubTree := (DG 0 0)
private theorem d88_ok : checkDesubTree certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 3) d88 = true := rfl
private def d77_l3 : List DesubTree := d88 :: d77_l4
private theorem d77_l3_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 3 d77_l3 = true := checkDesubChildren_cons_of d88_ok d77_l4_ok
private def d89 : DesubTree := (DG 0 0)
private theorem d89_ok : checkDesubTree certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 2) d89 = true := rfl
private def d77_l2 : List DesubTree := d89 :: d77_l3
private theorem d77_l2_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 2 d77_l2 = true := checkDesubChildren_cons_of d89_ok d77_l3_ok
private def d90 : DesubTree := (DG 0 0)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 1) d90 = true := rfl
private def d77_l1 : List DesubTree := d90 :: d77_l2
private theorem d77_l1_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 1 d77_l1 = true := checkDesubChildren_cons_of d90_ok d77_l2_ok
private def d91 : DesubTree := (DG 0 0)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl st_3025 (((A0.setS 2 1).setP 0 3).setS 1 0) d91 = true := rfl
private def d77_l0 : List DesubTree := d91 :: d77_l1
private theorem d77_l0_ok : checkDesubChildren certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) 1 T 0 d77_l0 = true := checkDesubChildren_cons_of d91_ok d77_l1_ok
private def d77 : DesubTree := BS 1 d77_l0
private theorem d77_ok : checkDesubTree certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 3) d77 = true := checkDesubTree_branchS_of rfl d77_l0_ok
private def d76_l3 : List DesubTree := d77 :: d76_tl
private theorem d76_l3_ok : checkDesubChildren certSigmaS10Tbl st_3025 (A0.setS 2 1) 0 F 3 d76_l3 = true := checkDesubChildren_cons_of d77_ok d76_tl_ok
private def d92 : DesubTree := (DG 1 0)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 2) d92 = true := rfl
private def d76_l2 : List DesubTree := d92 :: d76_l3
private theorem d76_l2_ok : checkDesubChildren certSigmaS10Tbl st_3025 (A0.setS 2 1) 0 F 2 d76_l2 = true := checkDesubChildren_cons_of d92_ok d76_l3_ok
private def d93 : DesubTree := (DG 1 0)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 1) d93 = true := rfl
private def d76_l1 : List DesubTree := d93 :: d76_l2
private theorem d76_l1_ok : checkDesubChildren certSigmaS10Tbl st_3025 (A0.setS 2 1) 0 F 1 d76_l1 = true := checkDesubChildren_cons_of d93_ok d76_l2_ok
private def d94 : DesubTree := (DG 1 0)
private theorem d94_ok : checkDesubTree certSigmaS10Tbl st_3025 ((A0.setS 2 1).setP 0 0) d94 = true := rfl
private def d76_l0 : List DesubTree := d94 :: d76_l1
private theorem d76_l0_ok : checkDesubChildren certSigmaS10Tbl st_3025 (A0.setS 2 1) 0 F 0 d76_l0 = true := checkDesubChildren_cons_of d94_ok d76_l1_ok
private def d76 : DesubTree := BP 0 d76_l0
private theorem d76_ok : checkDesubTree certSigmaS10Tbl st_3025 (A0.setS 2 1) d76 = true := checkDesubTree_branchP_of rfl d76_l0_ok
private def d71_l1 : List DesubTree := d76 :: d71_l2
private theorem d71_l1_ok : checkDesubChildren certSigmaS10Tbl st_3025 A0 2 T 1 d71_l1 = true := checkDesubChildren_cons_of d76_ok d71_l2_ok
private def d95 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d95_ok : checkDesubTree certSigmaS10Tbl st_3025 (A0.setS 2 0) d95 = true := rfl
private def d71_l0 : List DesubTree := d95 :: d71_l1
private theorem d71_l0_ok : checkDesubChildren certSigmaS10Tbl st_3025 A0 2 T 0 d71_l0 = true := checkDesubChildren_cons_of d95_ok d71_l1_ok
private def d71 : DesubTree := BS 2 d71_l0
private theorem d71_ok : checkDesubTree certSigmaS10Tbl st_3025 A0 d71 = true := checkDesubTree_branchS_of rfl d71_l0_ok
private theorem st_3025_ok : ∃ st mv, certSigmaS10Tbl.get 3025 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3025) (mv := MD d71) rfl (checkSigmaMove_desub_of rfl d71_ok)

private def st_3026 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d96_tl : List DesubTree := [(DL 0)]
private theorem d96_tl_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 10 d96_tl = true := rfl
private def d97_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d97_tl_ok : checkDesubChildren certSigmaS10Tbl st_3026 (A0.setS 0 9) 1 F 4 d97_tl = true := rfl
private def d98_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3658 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d98_tl_ok : checkDesubChildren certSigmaS10Tbl st_3026 ((A0.setS 0 9).setP 1 3) 2 T 0 d98_tl = true := rfl
private def d98 : DesubTree := BS 2 d98_tl
private theorem d98_ok : checkDesubTree certSigmaS10Tbl st_3026 ((A0.setS 0 9).setP 1 3) d98 = true := checkDesubTree_branchS_of rfl d98_tl_ok
private def d97_l3 : List DesubTree := d98 :: d97_tl
private theorem d97_l3_ok : checkDesubChildren certSigmaS10Tbl st_3026 (A0.setS 0 9) 1 F 3 d97_l3 = true := checkDesubChildren_cons_of d98_ok d97_tl_ok
private def d99 : DesubTree := (DG 2 1)
private theorem d99_ok : checkDesubTree certSigmaS10Tbl st_3026 ((A0.setS 0 9).setP 1 2) d99 = true := rfl
private def d97_l2 : List DesubTree := d99 :: d97_l3
private theorem d97_l2_ok : checkDesubChildren certSigmaS10Tbl st_3026 (A0.setS 0 9) 1 F 2 d97_l2 = true := checkDesubChildren_cons_of d99_ok d97_l3_ok
private def d100 : DesubTree := (DG 2 1)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl st_3026 ((A0.setS 0 9).setP 1 1) d100 = true := rfl
private def d97_l1 : List DesubTree := d100 :: d97_l2
private theorem d97_l1_ok : checkDesubChildren certSigmaS10Tbl st_3026 (A0.setS 0 9) 1 F 1 d97_l1 = true := checkDesubChildren_cons_of d100_ok d97_l2_ok
private def d101 : DesubTree := (DG 2 1)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl st_3026 ((A0.setS 0 9).setP 1 0) d101 = true := rfl
private def d97_l0 : List DesubTree := d101 :: d97_l1
private theorem d97_l0_ok : checkDesubChildren certSigmaS10Tbl st_3026 (A0.setS 0 9) 1 F 0 d97_l0 = true := checkDesubChildren_cons_of d101_ok d97_l1_ok
private def d97 : DesubTree := BP 1 d97_l0
private theorem d97_ok : checkDesubTree certSigmaS10Tbl st_3026 (A0.setS 0 9) d97 = true := checkDesubTree_branchP_of rfl d97_l0_ok
private def d96_l9 : List DesubTree := d97 :: d96_tl
private theorem d96_l9_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 9 d96_l9 = true := checkDesubChildren_cons_of d97_ok d96_tl_ok
private def d102 : DesubTree := (DL 0)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl st_3026 (A0.setS 0 8) d102 = true := rfl
private def d96_l8 : List DesubTree := d102 :: d96_l9
private theorem d96_l8_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 8 d96_l8 = true := checkDesubChildren_cons_of d102_ok d96_l9_ok
private def d103 : DesubTree := (DL 0)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl st_3026 (A0.setS 0 7) d103 = true := rfl
private def d96_l7 : List DesubTree := d103 :: d96_l8
private theorem d96_l7_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 7 d96_l7 = true := checkDesubChildren_cons_of d103_ok d96_l8_ok
private def d104 : DesubTree := (DL 0)
private theorem d104_ok : checkDesubTree certSigmaS10Tbl st_3026 (A0.setS 0 6) d104 = true := rfl
private def d96_l6 : List DesubTree := d104 :: d96_l7
private theorem d96_l6_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 6 d96_l6 = true := checkDesubChildren_cons_of d104_ok d96_l7_ok
private def d105 : DesubTree := (DL 0)
private theorem d105_ok : checkDesubTree certSigmaS10Tbl st_3026 (A0.setS 0 5) d105 = true := rfl
private def d96_l5 : List DesubTree := d105 :: d96_l6
private theorem d96_l5_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 5 d96_l5 = true := checkDesubChildren_cons_of d105_ok d96_l6_ok
private def d106 : DesubTree := (DL 0)
private theorem d106_ok : checkDesubTree certSigmaS10Tbl st_3026 (A0.setS 0 4) d106 = true := rfl
private def d96_l4 : List DesubTree := d106 :: d96_l5
private theorem d96_l4_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 4 d96_l4 = true := checkDesubChildren_cons_of d106_ok d96_l5_ok
private def d107 : DesubTree := (DL 0)
private theorem d107_ok : checkDesubTree certSigmaS10Tbl st_3026 (A0.setS 0 3) d107 = true := rfl
private def d96_l3 : List DesubTree := d107 :: d96_l4
private theorem d96_l3_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 3 d96_l3 = true := checkDesubChildren_cons_of d107_ok d96_l4_ok
private def d108 : DesubTree := (DL 0)
private theorem d108_ok : checkDesubTree certSigmaS10Tbl st_3026 (A0.setS 0 2) d108 = true := rfl
private def d96_l2 : List DesubTree := d108 :: d96_l3
private theorem d96_l2_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 2 d96_l2 = true := checkDesubChildren_cons_of d108_ok d96_l3_ok
private def d109 : DesubTree := (DL 0)
private theorem d109_ok : checkDesubTree certSigmaS10Tbl st_3026 (A0.setS 0 1) d109 = true := rfl
private def d96_l1 : List DesubTree := d109 :: d96_l2
private theorem d96_l1_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 1 d96_l1 = true := checkDesubChildren_cons_of d109_ok d96_l2_ok
private def d110 : DesubTree := (DL 0)
private theorem d110_ok : checkDesubTree certSigmaS10Tbl st_3026 (A0.setS 0 0) d110 = true := rfl
private def d96_l0 : List DesubTree := d110 :: d96_l1
private theorem d96_l0_ok : checkDesubChildren certSigmaS10Tbl st_3026 A0 0 T 0 d96_l0 = true := checkDesubChildren_cons_of d110_ok d96_l1_ok
private def d96 : DesubTree := BS 0 d96_l0
private theorem d96_ok : checkDesubTree certSigmaS10Tbl st_3026 A0 d96 = true := checkDesubTree_branchS_of rfl d96_l0_ok
private theorem st_3026_ok : ∃ st mv, certSigmaS10Tbl.get 3026 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3026) (mv := MD d96) rfl (checkSigmaMove_desub_of rfl d96_ok)

private def st_3027 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d111_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1425 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d111_tl_ok : checkDesubChildren certSigmaS10Tbl st_3027 A0 0 T 0 d111_tl = true := rfl
private def d111 : DesubTree := BS 0 d111_tl
private theorem d111_ok : checkDesubTree certSigmaS10Tbl st_3027 A0 d111 = true := checkDesubTree_branchS_of rfl d111_tl_ok
private theorem st_3027_ok : ∃ st mv, certSigmaS10Tbl.get 3027 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3027) (mv := MD d111) rfl (checkSigmaMove_desub_of rfl d111_ok)

private def st_3028 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d112_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d112_tl_ok : checkDesubChildren certSigmaS10Tbl st_3028 A0 1 T 2 d112_tl = true := rfl
private def d113_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d113_tl_ok : checkDesubChildren certSigmaS10Tbl st_3028 (A0.setS 1 1) 0 F 4 d113_tl = true := rfl
private def d114_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(BS 2 [(DG 3 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d114_tl_ok : checkDesubChildren certSigmaS10Tbl st_3028 ((A0.setS 1 1).setP 0 3) 2 F 0 d114_tl = true := rfl
private def d114 : DesubTree := BP 2 d114_tl
private theorem d114_ok : checkDesubTree certSigmaS10Tbl st_3028 ((A0.setS 1 1).setP 0 3) d114 = true := checkDesubTree_branchP_of rfl d114_tl_ok
private def d113_l3 : List DesubTree := d114 :: d113_tl
private theorem d113_l3_ok : checkDesubChildren certSigmaS10Tbl st_3028 (A0.setS 1 1) 0 F 3 d113_l3 = true := checkDesubChildren_cons_of d114_ok d113_tl_ok
private def d115 : DesubTree := (DR 0)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl st_3028 ((A0.setS 1 1).setP 0 2) d115 = true := rfl
private def d113_l2 : List DesubTree := d115 :: d113_l3
private theorem d113_l2_ok : checkDesubChildren certSigmaS10Tbl st_3028 (A0.setS 1 1) 0 F 2 d113_l2 = true := checkDesubChildren_cons_of d115_ok d113_l3_ok
private def d116 : DesubTree := (DG 2 0)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl st_3028 ((A0.setS 1 1).setP 0 1) d116 = true := rfl
private def d113_l1 : List DesubTree := d116 :: d113_l2
private theorem d113_l1_ok : checkDesubChildren certSigmaS10Tbl st_3028 (A0.setS 1 1) 0 F 1 d113_l1 = true := checkDesubChildren_cons_of d116_ok d113_l2_ok
private def d117 : DesubTree := (DR 0)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl st_3028 ((A0.setS 1 1).setP 0 0) d117 = true := rfl
private def d113_l0 : List DesubTree := d117 :: d113_l1
private theorem d113_l0_ok : checkDesubChildren certSigmaS10Tbl st_3028 (A0.setS 1 1) 0 F 0 d113_l0 = true := checkDesubChildren_cons_of d117_ok d113_l1_ok
private def d113 : DesubTree := BP 0 d113_l0
private theorem d113_ok : checkDesubTree certSigmaS10Tbl st_3028 (A0.setS 1 1) d113 = true := checkDesubTree_branchP_of rfl d113_l0_ok
private def d112_l1 : List DesubTree := d113 :: d112_tl
private theorem d112_l1_ok : checkDesubChildren certSigmaS10Tbl st_3028 A0 1 T 1 d112_l1 = true := checkDesubChildren_cons_of d113_ok d112_tl_ok
private def d118 : DesubTree := (DL 4)
private theorem d118_ok : checkDesubTree certSigmaS10Tbl st_3028 (A0.setS 1 0) d118 = true := rfl
private def d112_l0 : List DesubTree := d118 :: d112_l1
private theorem d112_l0_ok : checkDesubChildren certSigmaS10Tbl st_3028 A0 1 T 0 d112_l0 = true := checkDesubChildren_cons_of d118_ok d112_l1_ok
private def d112 : DesubTree := BS 1 d112_l0
private theorem d112_ok : checkDesubTree certSigmaS10Tbl st_3028 A0 d112 = true := checkDesubTree_branchS_of rfl d112_l0_ok
private theorem st_3028_ok : ∃ st mv, certSigmaS10Tbl.get 3028 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3028) (mv := MD d112) rfl (checkSigmaMove_desub_of rfl d112_ok)

private def st_3029 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d119_tl : List DesubTree := [(DL 0)]
private theorem d119_tl_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 10 d119_tl = true := rfl
private def d120_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d120_tl_ok : checkDesubChildren certSigmaS10Tbl st_3029 (A0.setS 0 9) 1 F 4 d120_tl = true := rfl
private def d121_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 702 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d121_tl_ok : checkDesubChildren certSigmaS10Tbl st_3029 ((A0.setS 0 9).setP 1 3) 2 T 0 d121_tl = true := rfl
private def d121 : DesubTree := BS 2 d121_tl
private theorem d121_ok : checkDesubTree certSigmaS10Tbl st_3029 ((A0.setS 0 9).setP 1 3) d121 = true := checkDesubTree_branchS_of rfl d121_tl_ok
private def d120_l3 : List DesubTree := d121 :: d120_tl
private theorem d120_l3_ok : checkDesubChildren certSigmaS10Tbl st_3029 (A0.setS 0 9) 1 F 3 d120_l3 = true := checkDesubChildren_cons_of d121_ok d120_tl_ok
private def d122 : DesubTree := (DG 2 1)
private theorem d122_ok : checkDesubTree certSigmaS10Tbl st_3029 ((A0.setS 0 9).setP 1 2) d122 = true := rfl
private def d120_l2 : List DesubTree := d122 :: d120_l3
private theorem d120_l2_ok : checkDesubChildren certSigmaS10Tbl st_3029 (A0.setS 0 9) 1 F 2 d120_l2 = true := checkDesubChildren_cons_of d122_ok d120_l3_ok
private def d123 : DesubTree := (DG 2 1)
private theorem d123_ok : checkDesubTree certSigmaS10Tbl st_3029 ((A0.setS 0 9).setP 1 1) d123 = true := rfl
private def d120_l1 : List DesubTree := d123 :: d120_l2
private theorem d120_l1_ok : checkDesubChildren certSigmaS10Tbl st_3029 (A0.setS 0 9) 1 F 1 d120_l1 = true := checkDesubChildren_cons_of d123_ok d120_l2_ok
private def d124 : DesubTree := (DG 2 1)
private theorem d124_ok : checkDesubTree certSigmaS10Tbl st_3029 ((A0.setS 0 9).setP 1 0) d124 = true := rfl
private def d120_l0 : List DesubTree := d124 :: d120_l1
private theorem d120_l0_ok : checkDesubChildren certSigmaS10Tbl st_3029 (A0.setS 0 9) 1 F 0 d120_l0 = true := checkDesubChildren_cons_of d124_ok d120_l1_ok
private def d120 : DesubTree := BP 1 d120_l0
private theorem d120_ok : checkDesubTree certSigmaS10Tbl st_3029 (A0.setS 0 9) d120 = true := checkDesubTree_branchP_of rfl d120_l0_ok
private def d119_l9 : List DesubTree := d120 :: d119_tl
private theorem d119_l9_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 9 d119_l9 = true := checkDesubChildren_cons_of d120_ok d119_tl_ok
private def d125 : DesubTree := (DL 0)
private theorem d125_ok : checkDesubTree certSigmaS10Tbl st_3029 (A0.setS 0 8) d125 = true := rfl
private def d119_l8 : List DesubTree := d125 :: d119_l9
private theorem d119_l8_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 8 d119_l8 = true := checkDesubChildren_cons_of d125_ok d119_l9_ok
private def d126 : DesubTree := (DL 0)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl st_3029 (A0.setS 0 7) d126 = true := rfl
private def d119_l7 : List DesubTree := d126 :: d119_l8
private theorem d119_l7_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 7 d119_l7 = true := checkDesubChildren_cons_of d126_ok d119_l8_ok
private def d127 : DesubTree := (DL 0)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl st_3029 (A0.setS 0 6) d127 = true := rfl
private def d119_l6 : List DesubTree := d127 :: d119_l7
private theorem d119_l6_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 6 d119_l6 = true := checkDesubChildren_cons_of d127_ok d119_l7_ok
private def d128 : DesubTree := (DL 0)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl st_3029 (A0.setS 0 5) d128 = true := rfl
private def d119_l5 : List DesubTree := d128 :: d119_l6
private theorem d119_l5_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 5 d119_l5 = true := checkDesubChildren_cons_of d128_ok d119_l6_ok
private def d129 : DesubTree := (DL 0)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl st_3029 (A0.setS 0 4) d129 = true := rfl
private def d119_l4 : List DesubTree := d129 :: d119_l5
private theorem d119_l4_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 4 d119_l4 = true := checkDesubChildren_cons_of d129_ok d119_l5_ok
private def d130 : DesubTree := (DL 0)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl st_3029 (A0.setS 0 3) d130 = true := rfl
private def d119_l3 : List DesubTree := d130 :: d119_l4
private theorem d119_l3_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 3 d119_l3 = true := checkDesubChildren_cons_of d130_ok d119_l4_ok
private def d131 : DesubTree := (DL 0)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl st_3029 (A0.setS 0 2) d131 = true := rfl
private def d119_l2 : List DesubTree := d131 :: d119_l3
private theorem d119_l2_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 2 d119_l2 = true := checkDesubChildren_cons_of d131_ok d119_l3_ok
private def d132 : DesubTree := (DL 0)
private theorem d132_ok : checkDesubTree certSigmaS10Tbl st_3029 (A0.setS 0 1) d132 = true := rfl
private def d119_l1 : List DesubTree := d132 :: d119_l2
private theorem d119_l1_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 1 d119_l1 = true := checkDesubChildren_cons_of d132_ok d119_l2_ok
private def d133 : DesubTree := (DL 0)
private theorem d133_ok : checkDesubTree certSigmaS10Tbl st_3029 (A0.setS 0 0) d133 = true := rfl
private def d119_l0 : List DesubTree := d133 :: d119_l1
private theorem d119_l0_ok : checkDesubChildren certSigmaS10Tbl st_3029 A0 0 T 0 d119_l0 = true := checkDesubChildren_cons_of d133_ok d119_l1_ok
private def d119 : DesubTree := BS 0 d119_l0
private theorem d119_ok : checkDesubTree certSigmaS10Tbl st_3029 A0 d119 = true := checkDesubTree_branchS_of rfl d119_l0_ok
private theorem st_3029_ok : ∃ st mv, certSigmaS10Tbl.get 3029 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3029) (mv := MD d119) rfl (checkSigmaMove_desub_of rfl d119_ok)

private def st_3030 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d134_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 747 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d134_tl_ok : checkDesubChildren certSigmaS10Tbl st_3030 A0 1 T 0 d134_tl = true := rfl
private def d134 : DesubTree := BS 1 d134_tl
private theorem d134_ok : checkDesubTree certSigmaS10Tbl st_3030 A0 d134 = true := checkDesubTree_branchS_of rfl d134_tl_ok
private theorem st_3030_ok : ∃ st mv, certSigmaS10Tbl.get 3030 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3030) (mv := MD d134) rfl (checkSigmaMove_desub_of rfl d134_ok)

private def st_3031 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d135_tl : List DesubTree := [(DL 0)]
private theorem d135_tl_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 10 d135_tl = true := rfl
private def d136_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d136_tl_ok : checkDesubChildren certSigmaS10Tbl st_3031 (A0.setS 0 9) 1 F 4 d136_tl = true := rfl
private def d137_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 926 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d137_tl_ok : checkDesubChildren certSigmaS10Tbl st_3031 ((A0.setS 0 9).setP 1 3) 2 T 0 d137_tl = true := rfl
private def d137 : DesubTree := BS 2 d137_tl
private theorem d137_ok : checkDesubTree certSigmaS10Tbl st_3031 ((A0.setS 0 9).setP 1 3) d137 = true := checkDesubTree_branchS_of rfl d137_tl_ok
private def d136_l3 : List DesubTree := d137 :: d136_tl
private theorem d136_l3_ok : checkDesubChildren certSigmaS10Tbl st_3031 (A0.setS 0 9) 1 F 3 d136_l3 = true := checkDesubChildren_cons_of d137_ok d136_tl_ok
private def d138 : DesubTree := (DG 2 1)
private theorem d138_ok : checkDesubTree certSigmaS10Tbl st_3031 ((A0.setS 0 9).setP 1 2) d138 = true := rfl
private def d136_l2 : List DesubTree := d138 :: d136_l3
private theorem d136_l2_ok : checkDesubChildren certSigmaS10Tbl st_3031 (A0.setS 0 9) 1 F 2 d136_l2 = true := checkDesubChildren_cons_of d138_ok d136_l3_ok
private def d139 : DesubTree := (DG 2 1)
private theorem d139_ok : checkDesubTree certSigmaS10Tbl st_3031 ((A0.setS 0 9).setP 1 1) d139 = true := rfl
private def d136_l1 : List DesubTree := d139 :: d136_l2
private theorem d136_l1_ok : checkDesubChildren certSigmaS10Tbl st_3031 (A0.setS 0 9) 1 F 1 d136_l1 = true := checkDesubChildren_cons_of d139_ok d136_l2_ok
private def d140 : DesubTree := (DG 2 1)
private theorem d140_ok : checkDesubTree certSigmaS10Tbl st_3031 ((A0.setS 0 9).setP 1 0) d140 = true := rfl
private def d136_l0 : List DesubTree := d140 :: d136_l1
private theorem d136_l0_ok : checkDesubChildren certSigmaS10Tbl st_3031 (A0.setS 0 9) 1 F 0 d136_l0 = true := checkDesubChildren_cons_of d140_ok d136_l1_ok
private def d136 : DesubTree := BP 1 d136_l0
private theorem d136_ok : checkDesubTree certSigmaS10Tbl st_3031 (A0.setS 0 9) d136 = true := checkDesubTree_branchP_of rfl d136_l0_ok
private def d135_l9 : List DesubTree := d136 :: d135_tl
private theorem d135_l9_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 9 d135_l9 = true := checkDesubChildren_cons_of d136_ok d135_tl_ok
private def d141 : DesubTree := (DL 0)
private theorem d141_ok : checkDesubTree certSigmaS10Tbl st_3031 (A0.setS 0 8) d141 = true := rfl
private def d135_l8 : List DesubTree := d141 :: d135_l9
private theorem d135_l8_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 8 d135_l8 = true := checkDesubChildren_cons_of d141_ok d135_l9_ok
private def d142 : DesubTree := (DL 0)
private theorem d142_ok : checkDesubTree certSigmaS10Tbl st_3031 (A0.setS 0 7) d142 = true := rfl
private def d135_l7 : List DesubTree := d142 :: d135_l8
private theorem d135_l7_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 7 d135_l7 = true := checkDesubChildren_cons_of d142_ok d135_l8_ok
private def d143 : DesubTree := (DL 0)
private theorem d143_ok : checkDesubTree certSigmaS10Tbl st_3031 (A0.setS 0 6) d143 = true := rfl
private def d135_l6 : List DesubTree := d143 :: d135_l7
private theorem d135_l6_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 6 d135_l6 = true := checkDesubChildren_cons_of d143_ok d135_l7_ok
private def d144 : DesubTree := (DL 0)
private theorem d144_ok : checkDesubTree certSigmaS10Tbl st_3031 (A0.setS 0 5) d144 = true := rfl
private def d135_l5 : List DesubTree := d144 :: d135_l6
private theorem d135_l5_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 5 d135_l5 = true := checkDesubChildren_cons_of d144_ok d135_l6_ok
private def d145 : DesubTree := (DL 0)
private theorem d145_ok : checkDesubTree certSigmaS10Tbl st_3031 (A0.setS 0 4) d145 = true := rfl
private def d135_l4 : List DesubTree := d145 :: d135_l5
private theorem d135_l4_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 4 d135_l4 = true := checkDesubChildren_cons_of d145_ok d135_l5_ok
private def d146 : DesubTree := (DL 0)
private theorem d146_ok : checkDesubTree certSigmaS10Tbl st_3031 (A0.setS 0 3) d146 = true := rfl
private def d135_l3 : List DesubTree := d146 :: d135_l4
private theorem d135_l3_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 3 d135_l3 = true := checkDesubChildren_cons_of d146_ok d135_l4_ok
private def d147 : DesubTree := (DL 0)
private theorem d147_ok : checkDesubTree certSigmaS10Tbl st_3031 (A0.setS 0 2) d147 = true := rfl
private def d135_l2 : List DesubTree := d147 :: d135_l3
private theorem d135_l2_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 2 d135_l2 = true := checkDesubChildren_cons_of d147_ok d135_l3_ok
private def d148 : DesubTree := (DL 0)
private theorem d148_ok : checkDesubTree certSigmaS10Tbl st_3031 (A0.setS 0 1) d148 = true := rfl
private def d135_l1 : List DesubTree := d148 :: d135_l2
private theorem d135_l1_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 1 d135_l1 = true := checkDesubChildren_cons_of d148_ok d135_l2_ok
private def d149 : DesubTree := (DL 0)
private theorem d149_ok : checkDesubTree certSigmaS10Tbl st_3031 (A0.setS 0 0) d149 = true := rfl
private def d135_l0 : List DesubTree := d149 :: d135_l1
private theorem d135_l0_ok : checkDesubChildren certSigmaS10Tbl st_3031 A0 0 T 0 d135_l0 = true := checkDesubChildren_cons_of d149_ok d135_l1_ok
private def d135 : DesubTree := BS 0 d135_l0
private theorem d135_ok : checkDesubTree certSigmaS10Tbl st_3031 A0 d135 = true := checkDesubTree_branchS_of rfl d135_l0_ok
private theorem st_3031_ok : ∃ st mv, certSigmaS10Tbl.get 3031 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3031) (mv := MD d135) rfl (checkSigmaMove_desub_of rfl d135_ok)

private def st_3032 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d150_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3687 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d150_tl_ok : checkDesubChildren certSigmaS10Tbl st_3032 A0 1 T 0 d150_tl = true := rfl
private def d150 : DesubTree := BS 1 d150_tl
private theorem d150_ok : checkDesubTree certSigmaS10Tbl st_3032 A0 d150 = true := checkDesubTree_branchS_of rfl d150_tl_ok
private theorem st_3032_ok : ∃ st mv, certSigmaS10Tbl.get 3032 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3032) (mv := MD d150) rfl (checkSigmaMove_desub_of rfl d150_ok)

private def st_3033 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d151_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3664 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d151_tl_ok : checkDesubChildren certSigmaS10Tbl st_3033 A0 0 T 0 d151_tl = true := rfl
private def d151 : DesubTree := BS 0 d151_tl
private theorem d151_ok : checkDesubTree certSigmaS10Tbl st_3033 A0 d151 = true := checkDesubTree_branchS_of rfl d151_tl_ok
private theorem st_3033_ok : ∃ st mv, certSigmaS10Tbl.get 3033 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3033) (mv := MD d151) rfl (checkSigmaMove_desub_of rfl d151_ok)

private def st_3034 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] [])] 15)
private def d152_tl : List DesubTree := [(DL 5),(DL 5),(DL 5)]
private theorem d152_tl_ok : checkDesubChildren certSigmaS10Tbl st_3034 A0 2 T 8 d152_tl = true := rfl
private def d153_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d153_tl_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 7) 0 F 3 d153_tl = true := rfl
private def d154_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DG 3 0),(DG 3 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d154_tl_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 7).setP 0 2) 3 T 5 d154_tl = true := rfl
private def d155 : DesubTree := (BP 1 [(DG 3 0),(DG 3 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d155_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 7).setP 0 2).setS 3 4) d155 = true := rfl
private def d154_l4 : List DesubTree := d155 :: d154_tl
private theorem d154_l4_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 7).setP 0 2) 3 T 4 d154_l4 = true := checkDesubChildren_cons_of d155_ok d154_tl_ok
private def d156 : DesubTree := (DG 2 0)
private theorem d156_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 7).setP 0 2).setS 3 3) d156 = true := rfl
private def d154_l3 : List DesubTree := d156 :: d154_l4
private theorem d154_l3_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 7).setP 0 2) 3 T 3 d154_l3 = true := checkDesubChildren_cons_of d156_ok d154_l4_ok
private def d157 : DesubTree := (DG 2 0)
private theorem d157_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 7).setP 0 2).setS 3 2) d157 = true := rfl
private def d154_l2 : List DesubTree := d157 :: d154_l3
private theorem d154_l2_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 7).setP 0 2) 3 T 2 d154_l2 = true := checkDesubChildren_cons_of d157_ok d154_l3_ok
private def d158 : DesubTree := (DG 2 0)
private theorem d158_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 7).setP 0 2).setS 3 1) d158 = true := rfl
private def d154_l1 : List DesubTree := d158 :: d154_l2
private theorem d154_l1_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 7).setP 0 2) 3 T 1 d154_l1 = true := checkDesubChildren_cons_of d158_ok d154_l2_ok
private def d159 : DesubTree := (DG 2 0)
private theorem d159_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 7).setP 0 2).setS 3 0) d159 = true := rfl
private def d154_l0 : List DesubTree := d159 :: d154_l1
private theorem d154_l0_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 7).setP 0 2) 3 T 0 d154_l0 = true := checkDesubChildren_cons_of d159_ok d154_l1_ok
private def d154 : DesubTree := BS 3 d154_l0
private theorem d154_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 7).setP 0 2) d154 = true := checkDesubTree_branchS_of rfl d154_l0_ok
private def d153_l2 : List DesubTree := d154 :: d153_tl
private theorem d153_l2_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 7) 0 F 2 d153_l2 = true := checkDesubChildren_cons_of d154_ok d153_tl_ok
private def d160 : DesubTree := (DG 1 0)
private theorem d160_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 7).setP 0 1) d160 = true := rfl
private def d153_l1 : List DesubTree := d160 :: d153_l2
private theorem d153_l1_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 7) 0 F 1 d153_l1 = true := checkDesubChildren_cons_of d160_ok d153_l2_ok
private def d161 : DesubTree := (DG 1 0)
private theorem d161_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 7).setP 0 0) d161 = true := rfl
private def d153_l0 : List DesubTree := d161 :: d153_l1
private theorem d153_l0_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 7) 0 F 0 d153_l0 = true := checkDesubChildren_cons_of d161_ok d153_l1_ok
private def d153 : DesubTree := BP 0 d153_l0
private theorem d153_ok : checkDesubTree certSigmaS10Tbl st_3034 (A0.setS 2 7) d153 = true := checkDesubTree_branchP_of rfl d153_l0_ok
private def d152_l7 : List DesubTree := d153 :: d152_tl
private theorem d152_l7_ok : checkDesubChildren certSigmaS10Tbl st_3034 A0 2 T 7 d152_l7 = true := checkDesubChildren_cons_of d153_ok d152_tl_ok
private def d162 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d162_ok : checkDesubTree certSigmaS10Tbl st_3034 (A0.setS 2 6) d162 = true := rfl
private def d152_l6 : List DesubTree := d162 :: d152_l7
private theorem d152_l6_ok : checkDesubChildren certSigmaS10Tbl st_3034 A0 2 T 6 d152_l6 = true := checkDesubChildren_cons_of d162_ok d152_l7_ok
private def d163 : DesubTree := (DL 5)
private theorem d163_ok : checkDesubTree certSigmaS10Tbl st_3034 (A0.setS 2 5) d163 = true := rfl
private def d152_l5 : List DesubTree := d163 :: d152_l6
private theorem d152_l5_ok : checkDesubChildren certSigmaS10Tbl st_3034 A0 2 T 5 d152_l5 = true := checkDesubChildren_cons_of d163_ok d152_l6_ok
private def d164_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d164_tl_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 4) 0 F 3 d164_tl = true := rfl
private def d165_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DG 3 0),(DG 3 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d165_tl_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 4).setP 0 2) 3 T 5 d165_tl = true := rfl
private def d166 : DesubTree := (BP 1 [(DG 3 0),(DG 3 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d166_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 4).setP 0 2).setS 3 4) d166 = true := rfl
private def d165_l4 : List DesubTree := d166 :: d165_tl
private theorem d165_l4_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 4).setP 0 2) 3 T 4 d165_l4 = true := checkDesubChildren_cons_of d166_ok d165_tl_ok
private def d167 : DesubTree := (DG 2 0)
private theorem d167_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 4).setP 0 2).setS 3 3) d167 = true := rfl
private def d165_l3 : List DesubTree := d167 :: d165_l4
private theorem d165_l3_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 4).setP 0 2) 3 T 3 d165_l3 = true := checkDesubChildren_cons_of d167_ok d165_l4_ok
private def d168 : DesubTree := (DG 2 0)
private theorem d168_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 4).setP 0 2).setS 3 2) d168 = true := rfl
private def d165_l2 : List DesubTree := d168 :: d165_l3
private theorem d165_l2_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 4).setP 0 2) 3 T 2 d165_l2 = true := checkDesubChildren_cons_of d168_ok d165_l3_ok
private def d169 : DesubTree := (DG 2 0)
private theorem d169_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 4).setP 0 2).setS 3 1) d169 = true := rfl
private def d165_l1 : List DesubTree := d169 :: d165_l2
private theorem d165_l1_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 4).setP 0 2) 3 T 1 d165_l1 = true := checkDesubChildren_cons_of d169_ok d165_l2_ok
private def d170 : DesubTree := (DG 2 0)
private theorem d170_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 4).setP 0 2).setS 3 0) d170 = true := rfl
private def d165_l0 : List DesubTree := d170 :: d165_l1
private theorem d165_l0_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 4).setP 0 2) 3 T 0 d165_l0 = true := checkDesubChildren_cons_of d170_ok d165_l1_ok
private def d165 : DesubTree := BS 3 d165_l0
private theorem d165_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 4).setP 0 2) d165 = true := checkDesubTree_branchS_of rfl d165_l0_ok
private def d164_l2 : List DesubTree := d165 :: d164_tl
private theorem d164_l2_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 4) 0 F 2 d164_l2 = true := checkDesubChildren_cons_of d165_ok d164_tl_ok
private def d171 : DesubTree := (DG 1 0)
private theorem d171_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 4).setP 0 1) d171 = true := rfl
private def d164_l1 : List DesubTree := d171 :: d164_l2
private theorem d164_l1_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 4) 0 F 1 d164_l1 = true := checkDesubChildren_cons_of d171_ok d164_l2_ok
private def d172 : DesubTree := (DG 1 0)
private theorem d172_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 4).setP 0 0) d172 = true := rfl
private def d164_l0 : List DesubTree := d172 :: d164_l1
private theorem d164_l0_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 4) 0 F 0 d164_l0 = true := checkDesubChildren_cons_of d172_ok d164_l1_ok
private def d164 : DesubTree := BP 0 d164_l0
private theorem d164_ok : checkDesubTree certSigmaS10Tbl st_3034 (A0.setS 2 4) d164 = true := checkDesubTree_branchP_of rfl d164_l0_ok
private def d152_l4 : List DesubTree := d164 :: d152_l5
private theorem d152_l4_ok : checkDesubChildren certSigmaS10Tbl st_3034 A0 2 T 4 d152_l4 = true := checkDesubChildren_cons_of d164_ok d152_l5_ok
private def d173 : DesubTree := (DL 5)
private theorem d173_ok : checkDesubTree certSigmaS10Tbl st_3034 (A0.setS 2 3) d173 = true := rfl
private def d152_l3 : List DesubTree := d173 :: d152_l4
private theorem d152_l3_ok : checkDesubChildren certSigmaS10Tbl st_3034 A0 2 T 3 d152_l3 = true := checkDesubChildren_cons_of d173_ok d152_l4_ok
private def d174 : DesubTree := (DL 5)
private theorem d174_ok : checkDesubTree certSigmaS10Tbl st_3034 (A0.setS 2 2) d174 = true := rfl
private def d152_l2 : List DesubTree := d174 :: d152_l3
private theorem d152_l2_ok : checkDesubChildren certSigmaS10Tbl st_3034 A0 2 T 2 d152_l2 = true := checkDesubChildren_cons_of d174_ok d152_l3_ok
private def d175_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d175_tl_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 1) 0 F 4 d175_tl = true := rfl
private def d176_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d176_tl_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 1).setP 0 3) 3 T 2 d176_tl = true := rfl
private def d177_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d177_tl_ok : checkDesubChildren certSigmaS10Tbl st_3034 (((A0.setS 2 1).setP 0 3).setS 3 1) 1 F 4 d177_tl = true := rfl
private def d178_tl : List DesubTree := [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 665 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]
private theorem d178_tl_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((((A0.setS 2 1).setP 0 3).setS 3 1).setP 1 3) 0 T 0 d178_tl = true := rfl
private def d178 : DesubTree := BS 0 d178_tl
private theorem d178_ok : checkDesubTree certSigmaS10Tbl st_3034 ((((A0.setS 2 1).setP 0 3).setS 3 1).setP 1 3) d178 = true := checkDesubTree_branchS_of rfl d178_tl_ok
private def d177_l3 : List DesubTree := d178 :: d177_tl
private theorem d177_l3_ok : checkDesubChildren certSigmaS10Tbl st_3034 (((A0.setS 2 1).setP 0 3).setS 3 1) 1 F 3 d177_l3 = true := checkDesubChildren_cons_of d178_ok d177_tl_ok
private def d179 : DesubTree := (DG 3 0)
private theorem d179_ok : checkDesubTree certSigmaS10Tbl st_3034 ((((A0.setS 2 1).setP 0 3).setS 3 1).setP 1 2) d179 = true := rfl
private def d177_l2 : List DesubTree := d179 :: d177_l3
private theorem d177_l2_ok : checkDesubChildren certSigmaS10Tbl st_3034 (((A0.setS 2 1).setP 0 3).setS 3 1) 1 F 2 d177_l2 = true := checkDesubChildren_cons_of d179_ok d177_l3_ok
private def d180 : DesubTree := (DG 3 0)
private theorem d180_ok : checkDesubTree certSigmaS10Tbl st_3034 ((((A0.setS 2 1).setP 0 3).setS 3 1).setP 1 1) d180 = true := rfl
private def d177_l1 : List DesubTree := d180 :: d177_l2
private theorem d177_l1_ok : checkDesubChildren certSigmaS10Tbl st_3034 (((A0.setS 2 1).setP 0 3).setS 3 1) 1 F 1 d177_l1 = true := checkDesubChildren_cons_of d180_ok d177_l2_ok
private def d181 : DesubTree := (DG 3 0)
private theorem d181_ok : checkDesubTree certSigmaS10Tbl st_3034 ((((A0.setS 2 1).setP 0 3).setS 3 1).setP 1 0) d181 = true := rfl
private def d177_l0 : List DesubTree := d181 :: d177_l1
private theorem d177_l0_ok : checkDesubChildren certSigmaS10Tbl st_3034 (((A0.setS 2 1).setP 0 3).setS 3 1) 1 F 0 d177_l0 = true := checkDesubChildren_cons_of d181_ok d177_l1_ok
private def d177 : DesubTree := BP 1 d177_l0
private theorem d177_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 1).setP 0 3).setS 3 1) d177 = true := checkDesubTree_branchP_of rfl d177_l0_ok
private def d176_l1 : List DesubTree := d177 :: d176_tl
private theorem d176_l1_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 1).setP 0 3) 3 T 1 d176_l1 = true := checkDesubChildren_cons_of d177_ok d176_tl_ok
private def d182 : DesubTree := (DG 2 0)
private theorem d182_ok : checkDesubTree certSigmaS10Tbl st_3034 (((A0.setS 2 1).setP 0 3).setS 3 0) d182 = true := rfl
private def d176_l0 : List DesubTree := d182 :: d176_l1
private theorem d176_l0_ok : checkDesubChildren certSigmaS10Tbl st_3034 ((A0.setS 2 1).setP 0 3) 3 T 0 d176_l0 = true := checkDesubChildren_cons_of d182_ok d176_l1_ok
private def d176 : DesubTree := BS 3 d176_l0
private theorem d176_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 1).setP 0 3) d176 = true := checkDesubTree_branchS_of rfl d176_l0_ok
private def d175_l3 : List DesubTree := d176 :: d175_tl
private theorem d175_l3_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 1) 0 F 3 d175_l3 = true := checkDesubChildren_cons_of d176_ok d175_tl_ok
private def d183 : DesubTree := (DG 1 0)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 1).setP 0 2) d183 = true := rfl
private def d175_l2 : List DesubTree := d183 :: d175_l3
private theorem d175_l2_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 1) 0 F 2 d175_l2 = true := checkDesubChildren_cons_of d183_ok d175_l3_ok
private def d184 : DesubTree := (DG 1 0)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 1).setP 0 1) d184 = true := rfl
private def d175_l1 : List DesubTree := d184 :: d175_l2
private theorem d175_l1_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 1) 0 F 1 d175_l1 = true := checkDesubChildren_cons_of d184_ok d175_l2_ok
private def d185 : DesubTree := (DG 1 0)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 1).setP 0 0) d185 = true := rfl
private def d175_l0 : List DesubTree := d185 :: d175_l1
private theorem d175_l0_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 1) 0 F 0 d175_l0 = true := checkDesubChildren_cons_of d185_ok d175_l1_ok
private def d175 : DesubTree := BP 0 d175_l0
private theorem d175_ok : checkDesubTree certSigmaS10Tbl st_3034 (A0.setS 2 1) d175 = true := checkDesubTree_branchP_of rfl d175_l0_ok
private def d152_l1 : List DesubTree := d175 :: d152_l2
private theorem d152_l1_ok : checkDesubChildren certSigmaS10Tbl st_3034 A0 2 T 1 d152_l1 = true := checkDesubChildren_cons_of d175_ok d152_l2_ok
private def d186_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BS 3 [(BP 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 3 0),(DG 3 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d186_tl_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 0) 0 F 6 d186_tl = true := rfl
private def d187 : DesubTree := (BS 3 [(BP 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 3 0),(DG 3 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d187_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 0).setP 0 5) d187 = true := rfl
private def d186_l5 : List DesubTree := d187 :: d186_tl
private theorem d186_l5_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 0) 0 F 5 d186_l5 = true := checkDesubChildren_cons_of d187_ok d186_tl_ok
private def d188 : DesubTree := (DG 1 0)
private theorem d188_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 0).setP 0 4) d188 = true := rfl
private def d186_l4 : List DesubTree := d188 :: d186_l5
private theorem d186_l4_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 0) 0 F 4 d186_l4 = true := checkDesubChildren_cons_of d188_ok d186_l5_ok
private def d189 : DesubTree := (DG 1 0)
private theorem d189_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 0).setP 0 3) d189 = true := rfl
private def d186_l3 : List DesubTree := d189 :: d186_l4
private theorem d186_l3_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 0) 0 F 3 d186_l3 = true := checkDesubChildren_cons_of d189_ok d186_l4_ok
private def d190 : DesubTree := (DG 1 0)
private theorem d190_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 0).setP 0 2) d190 = true := rfl
private def d186_l2 : List DesubTree := d190 :: d186_l3
private theorem d186_l2_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 0) 0 F 2 d186_l2 = true := checkDesubChildren_cons_of d190_ok d186_l3_ok
private def d191 : DesubTree := (DG 1 0)
private theorem d191_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 0).setP 0 1) d191 = true := rfl
private def d186_l1 : List DesubTree := d191 :: d186_l2
private theorem d186_l1_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 0) 0 F 1 d186_l1 = true := checkDesubChildren_cons_of d191_ok d186_l2_ok
private def d192 : DesubTree := (DG 1 0)
private theorem d192_ok : checkDesubTree certSigmaS10Tbl st_3034 ((A0.setS 2 0).setP 0 0) d192 = true := rfl
private def d186_l0 : List DesubTree := d192 :: d186_l1
private theorem d186_l0_ok : checkDesubChildren certSigmaS10Tbl st_3034 (A0.setS 2 0) 0 F 0 d186_l0 = true := checkDesubChildren_cons_of d192_ok d186_l1_ok
private def d186 : DesubTree := BP 0 d186_l0
private theorem d186_ok : checkDesubTree certSigmaS10Tbl st_3034 (A0.setS 2 0) d186 = true := checkDesubTree_branchP_of rfl d186_l0_ok
private def d152_l0 : List DesubTree := d186 :: d152_l1
private theorem d152_l0_ok : checkDesubChildren certSigmaS10Tbl st_3034 A0 2 T 0 d152_l0 = true := checkDesubChildren_cons_of d186_ok d152_l1_ok
private def d152 : DesubTree := BS 2 d152_l0
private theorem d152_ok : checkDesubTree certSigmaS10Tbl st_3034 A0 d152 = true := checkDesubTree_branchS_of rfl d152_l0_ok
private theorem st_3034_ok : ∃ st mv, certSigmaS10Tbl.get 3034 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3034) (mv := MD d152) rfl (checkSigmaMove_desub_of rfl d152_ok)

private def st_3035 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d193_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d193_tl_ok : checkDesubChildren certSigmaS10Tbl st_3035 A0 0 T 2 d193_tl = true := rfl
private def d194_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d194_tl_ok : checkDesubChildren certSigmaS10Tbl st_3035 (A0.setS 0 1) 1 F 4 d194_tl = true := rfl
private def d195_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3628 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d195_tl_ok : checkDesubChildren certSigmaS10Tbl st_3035 ((A0.setS 0 1).setP 1 3) 2 T 0 d195_tl = true := rfl
private def d195 : DesubTree := BS 2 d195_tl
private theorem d195_ok : checkDesubTree certSigmaS10Tbl st_3035 ((A0.setS 0 1).setP 1 3) d195 = true := checkDesubTree_branchS_of rfl d195_tl_ok
private def d194_l3 : List DesubTree := d195 :: d194_tl
private theorem d194_l3_ok : checkDesubChildren certSigmaS10Tbl st_3035 (A0.setS 0 1) 1 F 3 d194_l3 = true := checkDesubChildren_cons_of d195_ok d194_tl_ok
private def d196 : DesubTree := (DG 2 1)
private theorem d196_ok : checkDesubTree certSigmaS10Tbl st_3035 ((A0.setS 0 1).setP 1 2) d196 = true := rfl
private def d194_l2 : List DesubTree := d196 :: d194_l3
private theorem d194_l2_ok : checkDesubChildren certSigmaS10Tbl st_3035 (A0.setS 0 1) 1 F 2 d194_l2 = true := checkDesubChildren_cons_of d196_ok d194_l3_ok
private def d197 : DesubTree := (DG 2 1)
private theorem d197_ok : checkDesubTree certSigmaS10Tbl st_3035 ((A0.setS 0 1).setP 1 1) d197 = true := rfl
private def d194_l1 : List DesubTree := d197 :: d194_l2
private theorem d194_l1_ok : checkDesubChildren certSigmaS10Tbl st_3035 (A0.setS 0 1) 1 F 1 d194_l1 = true := checkDesubChildren_cons_of d197_ok d194_l2_ok
private def d198 : DesubTree := (DG 2 1)
private theorem d198_ok : checkDesubTree certSigmaS10Tbl st_3035 ((A0.setS 0 1).setP 1 0) d198 = true := rfl
private def d194_l0 : List DesubTree := d198 :: d194_l1
private theorem d194_l0_ok : checkDesubChildren certSigmaS10Tbl st_3035 (A0.setS 0 1) 1 F 0 d194_l0 = true := checkDesubChildren_cons_of d198_ok d194_l1_ok
private def d194 : DesubTree := BP 1 d194_l0
private theorem d194_ok : checkDesubTree certSigmaS10Tbl st_3035 (A0.setS 0 1) d194 = true := checkDesubTree_branchP_of rfl d194_l0_ok
private def d193_l1 : List DesubTree := d194 :: d193_tl
private theorem d193_l1_ok : checkDesubChildren certSigmaS10Tbl st_3035 A0 0 T 1 d193_l1 = true := checkDesubChildren_cons_of d194_ok d193_tl_ok
private def d199 : DesubTree := (DL 0)
private theorem d199_ok : checkDesubTree certSigmaS10Tbl st_3035 (A0.setS 0 0) d199 = true := rfl
private def d193_l0 : List DesubTree := d199 :: d193_l1
private theorem d193_l0_ok : checkDesubChildren certSigmaS10Tbl st_3035 A0 0 T 0 d193_l0 = true := checkDesubChildren_cons_of d199_ok d193_l1_ok
private def d193 : DesubTree := BS 0 d193_l0
private theorem d193_ok : checkDesubTree certSigmaS10Tbl st_3035 A0 d193 = true := checkDesubTree_branchS_of rfl d193_l0_ok
private theorem st_3035_ok : ∃ st mv, certSigmaS10Tbl.get 3035 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3035) (mv := MD d193) rfl (checkSigmaMove_desub_of rfl d193_ok)

private def st_3036 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d200_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d200_tl_ok : checkDesubChildren certSigmaS10Tbl st_3036 A0 0 T 2 d200_tl = true := rfl
private def d201_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d201_tl_ok : checkDesubChildren certSigmaS10Tbl st_3036 (A0.setS 0 1) 1 F 4 d201_tl = true := rfl
private def d202_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 692 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d202_tl_ok : checkDesubChildren certSigmaS10Tbl st_3036 ((A0.setS 0 1).setP 1 3) 2 T 0 d202_tl = true := rfl
private def d202 : DesubTree := BS 2 d202_tl
private theorem d202_ok : checkDesubTree certSigmaS10Tbl st_3036 ((A0.setS 0 1).setP 1 3) d202 = true := checkDesubTree_branchS_of rfl d202_tl_ok
private def d201_l3 : List DesubTree := d202 :: d201_tl
private theorem d201_l3_ok : checkDesubChildren certSigmaS10Tbl st_3036 (A0.setS 0 1) 1 F 3 d201_l3 = true := checkDesubChildren_cons_of d202_ok d201_tl_ok
private def d203 : DesubTree := (DG 2 1)
private theorem d203_ok : checkDesubTree certSigmaS10Tbl st_3036 ((A0.setS 0 1).setP 1 2) d203 = true := rfl
private def d201_l2 : List DesubTree := d203 :: d201_l3
private theorem d201_l2_ok : checkDesubChildren certSigmaS10Tbl st_3036 (A0.setS 0 1) 1 F 2 d201_l2 = true := checkDesubChildren_cons_of d203_ok d201_l3_ok
private def d204 : DesubTree := (DG 2 1)
private theorem d204_ok : checkDesubTree certSigmaS10Tbl st_3036 ((A0.setS 0 1).setP 1 1) d204 = true := rfl
private def d201_l1 : List DesubTree := d204 :: d201_l2
private theorem d201_l1_ok : checkDesubChildren certSigmaS10Tbl st_3036 (A0.setS 0 1) 1 F 1 d201_l1 = true := checkDesubChildren_cons_of d204_ok d201_l2_ok
private def d205 : DesubTree := (DG 2 1)
private theorem d205_ok : checkDesubTree certSigmaS10Tbl st_3036 ((A0.setS 0 1).setP 1 0) d205 = true := rfl
private def d201_l0 : List DesubTree := d205 :: d201_l1
private theorem d201_l0_ok : checkDesubChildren certSigmaS10Tbl st_3036 (A0.setS 0 1) 1 F 0 d201_l0 = true := checkDesubChildren_cons_of d205_ok d201_l1_ok
private def d201 : DesubTree := BP 1 d201_l0
private theorem d201_ok : checkDesubTree certSigmaS10Tbl st_3036 (A0.setS 0 1) d201 = true := checkDesubTree_branchP_of rfl d201_l0_ok
private def d200_l1 : List DesubTree := d201 :: d200_tl
private theorem d200_l1_ok : checkDesubChildren certSigmaS10Tbl st_3036 A0 0 T 1 d200_l1 = true := checkDesubChildren_cons_of d201_ok d200_tl_ok
private def d206 : DesubTree := (DL 0)
private theorem d206_ok : checkDesubTree certSigmaS10Tbl st_3036 (A0.setS 0 0) d206 = true := rfl
private def d200_l0 : List DesubTree := d206 :: d200_l1
private theorem d200_l0_ok : checkDesubChildren certSigmaS10Tbl st_3036 A0 0 T 0 d200_l0 = true := checkDesubChildren_cons_of d206_ok d200_l1_ok
private def d200 : DesubTree := BS 0 d200_l0
private theorem d200_ok : checkDesubTree certSigmaS10Tbl st_3036 A0 d200 = true := checkDesubTree_branchS_of rfl d200_l0_ok
private theorem st_3036_ok : ∃ st mv, certSigmaS10Tbl.get 3036 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3036) (mv := MD d200) rfl (checkSigmaMove_desub_of rfl d200_ok)

private def st_3037 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d207_tl : List DesubTree := [(DL 0)]
private theorem d207_tl_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 10 d207_tl = true := rfl
private def d208_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d208_tl_ok : checkDesubChildren certSigmaS10Tbl st_3037 (A0.setS 0 9) 1 F 4 d208_tl = true := rfl
private def d209_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 3),(BS 2 [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3660 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d209_tl_ok : checkDesubChildren certSigmaS10Tbl st_3037 ((A0.setS 0 9).setP 1 3) 2 F 0 d209_tl = true := rfl
private def d209 : DesubTree := BP 2 d209_tl
private theorem d209_ok : checkDesubTree certSigmaS10Tbl st_3037 ((A0.setS 0 9).setP 1 3) d209 = true := checkDesubTree_branchP_of rfl d209_tl_ok
private def d208_l3 : List DesubTree := d209 :: d208_tl
private theorem d208_l3_ok : checkDesubChildren certSigmaS10Tbl st_3037 (A0.setS 0 9) 1 F 3 d208_l3 = true := checkDesubChildren_cons_of d209_ok d208_tl_ok
private def d210 : DesubTree := (DG 1 1)
private theorem d210_ok : checkDesubTree certSigmaS10Tbl st_3037 ((A0.setS 0 9).setP 1 2) d210 = true := rfl
private def d208_l2 : List DesubTree := d210 :: d208_l3
private theorem d208_l2_ok : checkDesubChildren certSigmaS10Tbl st_3037 (A0.setS 0 9) 1 F 2 d208_l2 = true := checkDesubChildren_cons_of d210_ok d208_l3_ok
private def d211 : DesubTree := (DG 1 1)
private theorem d211_ok : checkDesubTree certSigmaS10Tbl st_3037 ((A0.setS 0 9).setP 1 1) d211 = true := rfl
private def d208_l1 : List DesubTree := d211 :: d208_l2
private theorem d208_l1_ok : checkDesubChildren certSigmaS10Tbl st_3037 (A0.setS 0 9) 1 F 1 d208_l1 = true := checkDesubChildren_cons_of d211_ok d208_l2_ok
private def d212 : DesubTree := (DG 1 1)
private theorem d212_ok : checkDesubTree certSigmaS10Tbl st_3037 ((A0.setS 0 9).setP 1 0) d212 = true := rfl
private def d208_l0 : List DesubTree := d212 :: d208_l1
private theorem d208_l0_ok : checkDesubChildren certSigmaS10Tbl st_3037 (A0.setS 0 9) 1 F 0 d208_l0 = true := checkDesubChildren_cons_of d212_ok d208_l1_ok
private def d208 : DesubTree := BP 1 d208_l0
private theorem d208_ok : checkDesubTree certSigmaS10Tbl st_3037 (A0.setS 0 9) d208 = true := checkDesubTree_branchP_of rfl d208_l0_ok
private def d207_l9 : List DesubTree := d208 :: d207_tl
private theorem d207_l9_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 9 d207_l9 = true := checkDesubChildren_cons_of d208_ok d207_tl_ok
private def d213 : DesubTree := (DL 0)
private theorem d213_ok : checkDesubTree certSigmaS10Tbl st_3037 (A0.setS 0 8) d213 = true := rfl
private def d207_l8 : List DesubTree := d213 :: d207_l9
private theorem d207_l8_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 8 d207_l8 = true := checkDesubChildren_cons_of d213_ok d207_l9_ok
private def d214 : DesubTree := (DL 0)
private theorem d214_ok : checkDesubTree certSigmaS10Tbl st_3037 (A0.setS 0 7) d214 = true := rfl
private def d207_l7 : List DesubTree := d214 :: d207_l8
private theorem d207_l7_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 7 d207_l7 = true := checkDesubChildren_cons_of d214_ok d207_l8_ok
private def d215 : DesubTree := (DL 0)
private theorem d215_ok : checkDesubTree certSigmaS10Tbl st_3037 (A0.setS 0 6) d215 = true := rfl
private def d207_l6 : List DesubTree := d215 :: d207_l7
private theorem d207_l6_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 6 d207_l6 = true := checkDesubChildren_cons_of d215_ok d207_l7_ok
private def d216 : DesubTree := (DL 0)
private theorem d216_ok : checkDesubTree certSigmaS10Tbl st_3037 (A0.setS 0 5) d216 = true := rfl
private def d207_l5 : List DesubTree := d216 :: d207_l6
private theorem d207_l5_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 5 d207_l5 = true := checkDesubChildren_cons_of d216_ok d207_l6_ok
private def d217 : DesubTree := (DL 0)
private theorem d217_ok : checkDesubTree certSigmaS10Tbl st_3037 (A0.setS 0 4) d217 = true := rfl
private def d207_l4 : List DesubTree := d217 :: d207_l5
private theorem d207_l4_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 4 d207_l4 = true := checkDesubChildren_cons_of d217_ok d207_l5_ok
private def d218 : DesubTree := (DL 0)
private theorem d218_ok : checkDesubTree certSigmaS10Tbl st_3037 (A0.setS 0 3) d218 = true := rfl
private def d207_l3 : List DesubTree := d218 :: d207_l4
private theorem d207_l3_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 3 d207_l3 = true := checkDesubChildren_cons_of d218_ok d207_l4_ok
private def d219 : DesubTree := (DL 0)
private theorem d219_ok : checkDesubTree certSigmaS10Tbl st_3037 (A0.setS 0 2) d219 = true := rfl
private def d207_l2 : List DesubTree := d219 :: d207_l3
private theorem d207_l2_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 2 d207_l2 = true := checkDesubChildren_cons_of d219_ok d207_l3_ok
private def d220 : DesubTree := (DL 0)
private theorem d220_ok : checkDesubTree certSigmaS10Tbl st_3037 (A0.setS 0 1) d220 = true := rfl
private def d207_l1 : List DesubTree := d220 :: d207_l2
private theorem d207_l1_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 1 d207_l1 = true := checkDesubChildren_cons_of d220_ok d207_l2_ok
private def d221 : DesubTree := (DL 0)
private theorem d221_ok : checkDesubTree certSigmaS10Tbl st_3037 (A0.setS 0 0) d221 = true := rfl
private def d207_l0 : List DesubTree := d221 :: d207_l1
private theorem d207_l0_ok : checkDesubChildren certSigmaS10Tbl st_3037 A0 0 T 0 d207_l0 = true := checkDesubChildren_cons_of d221_ok d207_l1_ok
private def d207 : DesubTree := BS 0 d207_l0
private theorem d207_ok : checkDesubTree certSigmaS10Tbl st_3037 A0 d207 = true := checkDesubTree_branchS_of rfl d207_l0_ok
private theorem st_3037_ok : ∃ st mv, certSigmaS10Tbl.get 3037 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3037) (mv := MD d207) rfl (checkSigmaMove_desub_of rfl d207_ok)

private def st_3038 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d222_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1326 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d222_tl_ok : checkDesubChildren certSigmaS10Tbl st_3038 A0 0 T 0 d222_tl = true := rfl
private def d222 : DesubTree := BS 0 d222_tl
private theorem d222_ok : checkDesubTree certSigmaS10Tbl st_3038 A0 d222 = true := checkDesubTree_branchS_of rfl d222_tl_ok
private theorem st_3038_ok : ∃ st mv, certSigmaS10Tbl.get 3038 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3038) (mv := MD d222) rfl (checkSigmaMove_desub_of rfl d222_ok)

private def st_3039 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d223_tl : List DesubTree := [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]
private theorem d223_tl_ok : checkDesubChildren certSigmaS10Tbl st_3039 A0 1 T 2 d223_tl = true := rfl
private def d224_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d224_tl_ok : checkDesubChildren certSigmaS10Tbl st_3039 (A0.setS 1 1) 0 F 4 d224_tl = true := rfl
private def d225_tl : List DesubTree := [(DG 2 0),(BP 1 [(DR 3),(DG 5 0),(DR 3),(BP 2 [(DG 6 1),(DG 6 1),(DG 6 1),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 1),(DL 0),(DG 1 1),(DL 0),(DL 0),(DL 0),(DN (SW 743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DL 0)]),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d225_tl_ok : checkDesubChildren certSigmaS10Tbl st_3039 ((A0.setS 1 1).setP 0 3) 2 T 0 d225_tl = true := rfl
private def d225 : DesubTree := BS 2 d225_tl
private theorem d225_ok : checkDesubTree certSigmaS10Tbl st_3039 ((A0.setS 1 1).setP 0 3) d225 = true := checkDesubTree_branchS_of rfl d225_tl_ok
private def d224_l3 : List DesubTree := d225 :: d224_tl
private theorem d224_l3_ok : checkDesubChildren certSigmaS10Tbl st_3039 (A0.setS 1 1) 0 F 3 d224_l3 = true := checkDesubChildren_cons_of d225_ok d224_tl_ok
private def d226 : DesubTree := (DR 0)
private theorem d226_ok : checkDesubTree certSigmaS10Tbl st_3039 ((A0.setS 1 1).setP 0 2) d226 = true := rfl
private def d224_l2 : List DesubTree := d226 :: d224_l3
private theorem d224_l2_ok : checkDesubChildren certSigmaS10Tbl st_3039 (A0.setS 1 1) 0 F 2 d224_l2 = true := checkDesubChildren_cons_of d226_ok d224_l3_ok
private def d227 : DesubTree := (DG 1 0)
private theorem d227_ok : checkDesubTree certSigmaS10Tbl st_3039 ((A0.setS 1 1).setP 0 1) d227 = true := rfl
private def d224_l1 : List DesubTree := d227 :: d224_l2
private theorem d224_l1_ok : checkDesubChildren certSigmaS10Tbl st_3039 (A0.setS 1 1) 0 F 1 d224_l1 = true := checkDesubChildren_cons_of d227_ok d224_l2_ok
private def d228 : DesubTree := (DR 0)
private theorem d228_ok : checkDesubTree certSigmaS10Tbl st_3039 ((A0.setS 1 1).setP 0 0) d228 = true := rfl
private def d224_l0 : List DesubTree := d228 :: d224_l1
private theorem d224_l0_ok : checkDesubChildren certSigmaS10Tbl st_3039 (A0.setS 1 1) 0 F 0 d224_l0 = true := checkDesubChildren_cons_of d228_ok d224_l1_ok
private def d224 : DesubTree := BP 0 d224_l0
private theorem d224_ok : checkDesubTree certSigmaS10Tbl st_3039 (A0.setS 1 1) d224 = true := checkDesubTree_branchP_of rfl d224_l0_ok
private def d223_l1 : List DesubTree := d224 :: d223_tl
private theorem d223_l1_ok : checkDesubChildren certSigmaS10Tbl st_3039 A0 1 T 1 d223_l1 = true := checkDesubChildren_cons_of d224_ok d223_tl_ok
private def d229 : DesubTree := (DL 3)
private theorem d229_ok : checkDesubTree certSigmaS10Tbl st_3039 (A0.setS 1 0) d229 = true := rfl
private def d223_l0 : List DesubTree := d229 :: d223_l1
private theorem d223_l0_ok : checkDesubChildren certSigmaS10Tbl st_3039 A0 1 T 0 d223_l0 = true := checkDesubChildren_cons_of d229_ok d223_l1_ok
private def d223 : DesubTree := BS 1 d223_l0
private theorem d223_ok : checkDesubTree certSigmaS10Tbl st_3039 A0 d223 = true := checkDesubTree_branchS_of rfl d223_l0_ok
private theorem st_3039_ok : ∃ st mv, certSigmaS10Tbl.get 3039 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3039) (mv := MD d223) rfl (checkSigmaMove_desub_of rfl d223_ok)

private def st_3040 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d230_tl : List DesubTree := [(DL 0)]
private theorem d230_tl_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 10 d230_tl = true := rfl
private def d231_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d231_tl_ok : checkDesubChildren certSigmaS10Tbl st_3040 (A0.setS 0 9) 2 F 4 d231_tl = true := rfl
private def d232_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d232_tl_ok : checkDesubChildren certSigmaS10Tbl st_3040 ((A0.setS 0 9).setP 2 3) 1 T 0 d232_tl = true := rfl
private def d232 : DesubTree := BS 1 d232_tl
private theorem d232_ok : checkDesubTree certSigmaS10Tbl st_3040 ((A0.setS 0 9).setP 2 3) d232 = true := checkDesubTree_branchS_of rfl d232_tl_ok
private def d231_l3 : List DesubTree := d232 :: d231_tl
private theorem d231_l3_ok : checkDesubChildren certSigmaS10Tbl st_3040 (A0.setS 0 9) 2 F 3 d231_l3 = true := checkDesubChildren_cons_of d232_ok d231_tl_ok
private def d233 : DesubTree := (DG 3 1)
private theorem d233_ok : checkDesubTree certSigmaS10Tbl st_3040 ((A0.setS 0 9).setP 2 2) d233 = true := rfl
private def d231_l2 : List DesubTree := d233 :: d231_l3
private theorem d231_l2_ok : checkDesubChildren certSigmaS10Tbl st_3040 (A0.setS 0 9) 2 F 2 d231_l2 = true := checkDesubChildren_cons_of d233_ok d231_l3_ok
private def d234 : DesubTree := (DG 3 1)
private theorem d234_ok : checkDesubTree certSigmaS10Tbl st_3040 ((A0.setS 0 9).setP 2 1) d234 = true := rfl
private def d231_l1 : List DesubTree := d234 :: d231_l2
private theorem d231_l1_ok : checkDesubChildren certSigmaS10Tbl st_3040 (A0.setS 0 9) 2 F 1 d231_l1 = true := checkDesubChildren_cons_of d234_ok d231_l2_ok
private def d235 : DesubTree := (DG 3 1)
private theorem d235_ok : checkDesubTree certSigmaS10Tbl st_3040 ((A0.setS 0 9).setP 2 0) d235 = true := rfl
private def d231_l0 : List DesubTree := d235 :: d231_l1
private theorem d231_l0_ok : checkDesubChildren certSigmaS10Tbl st_3040 (A0.setS 0 9) 2 F 0 d231_l0 = true := checkDesubChildren_cons_of d235_ok d231_l1_ok
private def d231 : DesubTree := BP 2 d231_l0
private theorem d231_ok : checkDesubTree certSigmaS10Tbl st_3040 (A0.setS 0 9) d231 = true := checkDesubTree_branchP_of rfl d231_l0_ok
private def d230_l9 : List DesubTree := d231 :: d230_tl
private theorem d230_l9_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 9 d230_l9 = true := checkDesubChildren_cons_of d231_ok d230_tl_ok
private def d236 : DesubTree := (DL 0)
private theorem d236_ok : checkDesubTree certSigmaS10Tbl st_3040 (A0.setS 0 8) d236 = true := rfl
private def d230_l8 : List DesubTree := d236 :: d230_l9
private theorem d230_l8_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 8 d230_l8 = true := checkDesubChildren_cons_of d236_ok d230_l9_ok
private def d237 : DesubTree := (DL 0)
private theorem d237_ok : checkDesubTree certSigmaS10Tbl st_3040 (A0.setS 0 7) d237 = true := rfl
private def d230_l7 : List DesubTree := d237 :: d230_l8
private theorem d230_l7_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 7 d230_l7 = true := checkDesubChildren_cons_of d237_ok d230_l8_ok
private def d238 : DesubTree := (DL 0)
private theorem d238_ok : checkDesubTree certSigmaS10Tbl st_3040 (A0.setS 0 6) d238 = true := rfl
private def d230_l6 : List DesubTree := d238 :: d230_l7
private theorem d230_l6_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 6 d230_l6 = true := checkDesubChildren_cons_of d238_ok d230_l7_ok
private def d239 : DesubTree := (DL 0)
private theorem d239_ok : checkDesubTree certSigmaS10Tbl st_3040 (A0.setS 0 5) d239 = true := rfl
private def d230_l5 : List DesubTree := d239 :: d230_l6
private theorem d230_l5_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 5 d230_l5 = true := checkDesubChildren_cons_of d239_ok d230_l6_ok
private def d240 : DesubTree := (DL 0)
private theorem d240_ok : checkDesubTree certSigmaS10Tbl st_3040 (A0.setS 0 4) d240 = true := rfl
private def d230_l4 : List DesubTree := d240 :: d230_l5
private theorem d230_l4_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 4 d230_l4 = true := checkDesubChildren_cons_of d240_ok d230_l5_ok
private def d241 : DesubTree := (DL 0)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl st_3040 (A0.setS 0 3) d241 = true := rfl
private def d230_l3 : List DesubTree := d241 :: d230_l4
private theorem d230_l3_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 3 d230_l3 = true := checkDesubChildren_cons_of d241_ok d230_l4_ok
private def d242 : DesubTree := (DL 0)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl st_3040 (A0.setS 0 2) d242 = true := rfl
private def d230_l2 : List DesubTree := d242 :: d230_l3
private theorem d230_l2_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 2 d230_l2 = true := checkDesubChildren_cons_of d242_ok d230_l3_ok
private def d243 : DesubTree := (DL 0)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl st_3040 (A0.setS 0 1) d243 = true := rfl
private def d230_l1 : List DesubTree := d243 :: d230_l2
private theorem d230_l1_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 1 d230_l1 = true := checkDesubChildren_cons_of d243_ok d230_l2_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl st_3040 (A0.setS 0 0) d244 = true := rfl
private def d230_l0 : List DesubTree := d244 :: d230_l1
private theorem d230_l0_ok : checkDesubChildren certSigmaS10Tbl st_3040 A0 0 T 0 d230_l0 = true := checkDesubChildren_cons_of d244_ok d230_l1_ok
private def d230 : DesubTree := BS 0 d230_l0
private theorem d230_ok : checkDesubTree certSigmaS10Tbl st_3040 A0 d230 = true := checkDesubTree_branchS_of rfl d230_l0_ok
private theorem st_3040_ok : ∃ st mv, certSigmaS10Tbl.get 3040 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3040) (mv := MD d230) rfl (checkSigmaMove_desub_of rfl d230_ok)

private def st_3041 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d245_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DN (SW 696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d245_tl_ok : checkDesubChildren certSigmaS10Tbl st_3041 A0 0 T 0 d245_tl = true := rfl
private def d245 : DesubTree := BS 0 d245_tl
private theorem d245_ok : checkDesubTree certSigmaS10Tbl st_3041 A0 d245 = true := checkDesubTree_branchS_of rfl d245_tl_ok
private theorem st_3041_ok : ∃ st mv, certSigmaS10Tbl.get 3041 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3041) (mv := MD d245) rfl (checkSigmaMove_desub_of rfl d245_ok)

private def st_3042 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d246_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d246_tl_ok : checkDesubChildren certSigmaS10Tbl st_3042 A0 0 T 0 d246_tl = true := rfl
private def d246 : DesubTree := BS 0 d246_tl
private theorem d246_ok : checkDesubTree certSigmaS10Tbl st_3042 A0 d246 = true := checkDesubTree_branchS_of rfl d246_tl_ok
private theorem st_3042_ok : ∃ st mv, certSigmaS10Tbl.get 3042 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3042) (mv := MD d246) rfl (checkSigmaMove_desub_of rfl d246_ok)

private def st_3043 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d247_tl : List DesubTree := [(DL 0)]
private theorem d247_tl_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 10 d247_tl = true := rfl
private def d248_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d248_tl_ok : checkDesubChildren certSigmaS10Tbl st_3043 (A0.setS 0 9) 2 F 4 d248_tl = true := rfl
private def d249_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3642 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d249_tl_ok : checkDesubChildren certSigmaS10Tbl st_3043 ((A0.setS 0 9).setP 2 3) 1 T 0 d249_tl = true := rfl
private def d249 : DesubTree := BS 1 d249_tl
private theorem d249_ok : checkDesubTree certSigmaS10Tbl st_3043 ((A0.setS 0 9).setP 2 3) d249 = true := checkDesubTree_branchS_of rfl d249_tl_ok
private def d248_l3 : List DesubTree := d249 :: d248_tl
private theorem d248_l3_ok : checkDesubChildren certSigmaS10Tbl st_3043 (A0.setS 0 9) 2 F 3 d248_l3 = true := checkDesubChildren_cons_of d249_ok d248_tl_ok
private def d250 : DesubTree := (DG 3 1)
private theorem d250_ok : checkDesubTree certSigmaS10Tbl st_3043 ((A0.setS 0 9).setP 2 2) d250 = true := rfl
private def d248_l2 : List DesubTree := d250 :: d248_l3
private theorem d248_l2_ok : checkDesubChildren certSigmaS10Tbl st_3043 (A0.setS 0 9) 2 F 2 d248_l2 = true := checkDesubChildren_cons_of d250_ok d248_l3_ok
private def d251 : DesubTree := (DG 3 1)
private theorem d251_ok : checkDesubTree certSigmaS10Tbl st_3043 ((A0.setS 0 9).setP 2 1) d251 = true := rfl
private def d248_l1 : List DesubTree := d251 :: d248_l2
private theorem d248_l1_ok : checkDesubChildren certSigmaS10Tbl st_3043 (A0.setS 0 9) 2 F 1 d248_l1 = true := checkDesubChildren_cons_of d251_ok d248_l2_ok
private def d252 : DesubTree := (DG 3 1)
private theorem d252_ok : checkDesubTree certSigmaS10Tbl st_3043 ((A0.setS 0 9).setP 2 0) d252 = true := rfl
private def d248_l0 : List DesubTree := d252 :: d248_l1
private theorem d248_l0_ok : checkDesubChildren certSigmaS10Tbl st_3043 (A0.setS 0 9) 2 F 0 d248_l0 = true := checkDesubChildren_cons_of d252_ok d248_l1_ok
private def d248 : DesubTree := BP 2 d248_l0
private theorem d248_ok : checkDesubTree certSigmaS10Tbl st_3043 (A0.setS 0 9) d248 = true := checkDesubTree_branchP_of rfl d248_l0_ok
private def d247_l9 : List DesubTree := d248 :: d247_tl
private theorem d247_l9_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 9 d247_l9 = true := checkDesubChildren_cons_of d248_ok d247_tl_ok
private def d253 : DesubTree := (DL 0)
private theorem d253_ok : checkDesubTree certSigmaS10Tbl st_3043 (A0.setS 0 8) d253 = true := rfl
private def d247_l8 : List DesubTree := d253 :: d247_l9
private theorem d247_l8_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 8 d247_l8 = true := checkDesubChildren_cons_of d253_ok d247_l9_ok
private def d254 : DesubTree := (DL 0)
private theorem d254_ok : checkDesubTree certSigmaS10Tbl st_3043 (A0.setS 0 7) d254 = true := rfl
private def d247_l7 : List DesubTree := d254 :: d247_l8
private theorem d247_l7_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 7 d247_l7 = true := checkDesubChildren_cons_of d254_ok d247_l8_ok
private def d255 : DesubTree := (DL 0)
private theorem d255_ok : checkDesubTree certSigmaS10Tbl st_3043 (A0.setS 0 6) d255 = true := rfl
private def d247_l6 : List DesubTree := d255 :: d247_l7
private theorem d247_l6_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 6 d247_l6 = true := checkDesubChildren_cons_of d255_ok d247_l7_ok
private def d256 : DesubTree := (DL 0)
private theorem d256_ok : checkDesubTree certSigmaS10Tbl st_3043 (A0.setS 0 5) d256 = true := rfl
private def d247_l5 : List DesubTree := d256 :: d247_l6
private theorem d247_l5_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 5 d247_l5 = true := checkDesubChildren_cons_of d256_ok d247_l6_ok
private def d257 : DesubTree := (DL 0)
private theorem d257_ok : checkDesubTree certSigmaS10Tbl st_3043 (A0.setS 0 4) d257 = true := rfl
private def d247_l4 : List DesubTree := d257 :: d247_l5
private theorem d247_l4_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 4 d247_l4 = true := checkDesubChildren_cons_of d257_ok d247_l5_ok
private def d258 : DesubTree := (DL 0)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl st_3043 (A0.setS 0 3) d258 = true := rfl
private def d247_l3 : List DesubTree := d258 :: d247_l4
private theorem d247_l3_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 3 d247_l3 = true := checkDesubChildren_cons_of d258_ok d247_l4_ok
private def d259 : DesubTree := (DL 0)
private theorem d259_ok : checkDesubTree certSigmaS10Tbl st_3043 (A0.setS 0 2) d259 = true := rfl
private def d247_l2 : List DesubTree := d259 :: d247_l3
private theorem d247_l2_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 2 d247_l2 = true := checkDesubChildren_cons_of d259_ok d247_l3_ok
private def d260 : DesubTree := (DL 0)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl st_3043 (A0.setS 0 1) d260 = true := rfl
private def d247_l1 : List DesubTree := d260 :: d247_l2
private theorem d247_l1_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 1 d247_l1 = true := checkDesubChildren_cons_of d260_ok d247_l2_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl st_3043 (A0.setS 0 0) d261 = true := rfl
private def d247_l0 : List DesubTree := d261 :: d247_l1
private theorem d247_l0_ok : checkDesubChildren certSigmaS10Tbl st_3043 A0 0 T 0 d247_l0 = true := checkDesubChildren_cons_of d261_ok d247_l1_ok
private def d247 : DesubTree := BS 0 d247_l0
private theorem d247_ok : checkDesubTree certSigmaS10Tbl st_3043 A0 d247 = true := checkDesubTree_branchS_of rfl d247_l0_ok
private theorem st_3043_ok : ∃ st mv, certSigmaS10Tbl.get 3043 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3043) (mv := MD d247) rfl (checkSigmaMove_desub_of rfl d247_ok)

private def st_3044 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d262_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DN (SW 3639 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d262_tl_ok : checkDesubChildren certSigmaS10Tbl st_3044 A0 0 T 0 d262_tl = true := rfl
private def d262 : DesubTree := BS 0 d262_tl
private theorem d262_ok : checkDesubTree certSigmaS10Tbl st_3044 A0 d262 = true := checkDesubTree_branchS_of rfl d262_tl_ok
private theorem st_3044_ok : ∃ st mv, certSigmaS10Tbl.get 3044 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3044) (mv := MD d262) rfl (checkSigmaMove_desub_of rfl d262_ok)

private def st_3045 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d263_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3634 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d263_tl_ok : checkDesubChildren certSigmaS10Tbl st_3045 A0 0 T 0 d263_tl = true := rfl
private def d263 : DesubTree := BS 0 d263_tl
private theorem d263_ok : checkDesubTree certSigmaS10Tbl st_3045 A0 d263 = true := checkDesubTree_branchS_of rfl d263_tl_ok
private theorem st_3045_ok : ∃ st mv, certSigmaS10Tbl.get 3045 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3045) (mv := MD d263) rfl (checkSigmaMove_desub_of rfl d263_ok)

private def st_3046 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d264_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3686 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d264_tl_ok : checkDesubChildren certSigmaS10Tbl st_3046 A0 0 T 0 d264_tl = true := rfl
private def d264 : DesubTree := BS 0 d264_tl
private theorem d264_ok : checkDesubTree certSigmaS10Tbl st_3046 A0 d264 = true := checkDesubTree_branchS_of rfl d264_tl_ok
private theorem st_3046_ok : ∃ st mv, certSigmaS10Tbl.get 3046 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3046) (mv := MD d264) rfl (checkSigmaMove_desub_of rfl d264_ok)

private def sl5 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3670 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 3047 sl5 = true := rfl

private def st_3048 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d265_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3663 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d265_tl_ok : checkDesubChildren certSigmaS10Tbl st_3048 A0 0 T 0 d265_tl = true := rfl
private def d265 : DesubTree := BS 0 d265_tl
private theorem d265_ok : checkDesubTree certSigmaS10Tbl st_3048 A0 d265 = true := checkDesubTree_branchS_of rfl d265_tl_ok
private theorem st_3048_ok : ∃ st mv, certSigmaS10Tbl.get 3048 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3048) (mv := MD d265) rfl (checkSigmaMove_desub_of rfl d265_ok)

private def st_3049 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 7)
private def d266_tl : List DesubTree := [(DL 0)]
private theorem d266_tl_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 10 d266_tl = true := rfl
private def d267_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d267_tl_ok : checkDesubChildren certSigmaS10Tbl st_3049 (A0.setS 0 9) 2 F 4 d267_tl = true := rfl
private def d268_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 762 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d268_tl_ok : checkDesubChildren certSigmaS10Tbl st_3049 ((A0.setS 0 9).setP 2 3) 1 T 0 d268_tl = true := rfl
private def d268 : DesubTree := BS 1 d268_tl
private theorem d268_ok : checkDesubTree certSigmaS10Tbl st_3049 ((A0.setS 0 9).setP 2 3) d268 = true := checkDesubTree_branchS_of rfl d268_tl_ok
private def d267_l3 : List DesubTree := d268 :: d267_tl
private theorem d267_l3_ok : checkDesubChildren certSigmaS10Tbl st_3049 (A0.setS 0 9) 2 F 3 d267_l3 = true := checkDesubChildren_cons_of d268_ok d267_tl_ok
private def d269 : DesubTree := (DG 3 1)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl st_3049 ((A0.setS 0 9).setP 2 2) d269 = true := rfl
private def d267_l2 : List DesubTree := d269 :: d267_l3
private theorem d267_l2_ok : checkDesubChildren certSigmaS10Tbl st_3049 (A0.setS 0 9) 2 F 2 d267_l2 = true := checkDesubChildren_cons_of d269_ok d267_l3_ok
private def d270 : DesubTree := (DG 3 1)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl st_3049 ((A0.setS 0 9).setP 2 1) d270 = true := rfl
private def d267_l1 : List DesubTree := d270 :: d267_l2
private theorem d267_l1_ok : checkDesubChildren certSigmaS10Tbl st_3049 (A0.setS 0 9) 2 F 1 d267_l1 = true := checkDesubChildren_cons_of d270_ok d267_l2_ok
private def d271 : DesubTree := (DG 3 1)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl st_3049 ((A0.setS 0 9).setP 2 0) d271 = true := rfl
private def d267_l0 : List DesubTree := d271 :: d267_l1
private theorem d267_l0_ok : checkDesubChildren certSigmaS10Tbl st_3049 (A0.setS 0 9) 2 F 0 d267_l0 = true := checkDesubChildren_cons_of d271_ok d267_l1_ok
private def d267 : DesubTree := BP 2 d267_l0
private theorem d267_ok : checkDesubTree certSigmaS10Tbl st_3049 (A0.setS 0 9) d267 = true := checkDesubTree_branchP_of rfl d267_l0_ok
private def d266_l9 : List DesubTree := d267 :: d266_tl
private theorem d266_l9_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 9 d266_l9 = true := checkDesubChildren_cons_of d267_ok d266_tl_ok
private def d272 : DesubTree := (DL 0)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl st_3049 (A0.setS 0 8) d272 = true := rfl
private def d266_l8 : List DesubTree := d272 :: d266_l9
private theorem d266_l8_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 8 d266_l8 = true := checkDesubChildren_cons_of d272_ok d266_l9_ok
private def d273 : DesubTree := (DL 0)
private theorem d273_ok : checkDesubTree certSigmaS10Tbl st_3049 (A0.setS 0 7) d273 = true := rfl
private def d266_l7 : List DesubTree := d273 :: d266_l8
private theorem d266_l7_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 7 d266_l7 = true := checkDesubChildren_cons_of d273_ok d266_l8_ok
private def d274 : DesubTree := (DL 0)
private theorem d274_ok : checkDesubTree certSigmaS10Tbl st_3049 (A0.setS 0 6) d274 = true := rfl
private def d266_l6 : List DesubTree := d274 :: d266_l7
private theorem d266_l6_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 6 d266_l6 = true := checkDesubChildren_cons_of d274_ok d266_l7_ok
private def d275 : DesubTree := (DL 0)
private theorem d275_ok : checkDesubTree certSigmaS10Tbl st_3049 (A0.setS 0 5) d275 = true := rfl
private def d266_l5 : List DesubTree := d275 :: d266_l6
private theorem d266_l5_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 5 d266_l5 = true := checkDesubChildren_cons_of d275_ok d266_l6_ok
private def d276 : DesubTree := (DL 0)
private theorem d276_ok : checkDesubTree certSigmaS10Tbl st_3049 (A0.setS 0 4) d276 = true := rfl
private def d266_l4 : List DesubTree := d276 :: d266_l5
private theorem d266_l4_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 4 d266_l4 = true := checkDesubChildren_cons_of d276_ok d266_l5_ok
private def d277 : DesubTree := (DL 0)
private theorem d277_ok : checkDesubTree certSigmaS10Tbl st_3049 (A0.setS 0 3) d277 = true := rfl
private def d266_l3 : List DesubTree := d277 :: d266_l4
private theorem d266_l3_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 3 d266_l3 = true := checkDesubChildren_cons_of d277_ok d266_l4_ok
private def d278 : DesubTree := (DL 0)
private theorem d278_ok : checkDesubTree certSigmaS10Tbl st_3049 (A0.setS 0 2) d278 = true := rfl
private def d266_l2 : List DesubTree := d278 :: d266_l3
private theorem d266_l2_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 2 d266_l2 = true := checkDesubChildren_cons_of d278_ok d266_l3_ok
private def d279 : DesubTree := (DL 0)
private theorem d279_ok : checkDesubTree certSigmaS10Tbl st_3049 (A0.setS 0 1) d279 = true := rfl
private def d266_l1 : List DesubTree := d279 :: d266_l2
private theorem d266_l1_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 1 d266_l1 = true := checkDesubChildren_cons_of d279_ok d266_l2_ok
private def d280 : DesubTree := (DL 0)
private theorem d280_ok : checkDesubTree certSigmaS10Tbl st_3049 (A0.setS 0 0) d280 = true := rfl
private def d266_l0 : List DesubTree := d280 :: d266_l1
private theorem d266_l0_ok : checkDesubChildren certSigmaS10Tbl st_3049 A0 0 T 0 d266_l0 = true := checkDesubChildren_cons_of d280_ok d266_l1_ok
private def d266 : DesubTree := BS 0 d266_l0
private theorem d266_ok : checkDesubTree certSigmaS10Tbl st_3049 A0 d266 = true := checkDesubTree_branchS_of rfl d266_l0_ok
private theorem st_3049_ok : ∃ st mv, certSigmaS10Tbl.get 3049 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3049) (mv := MD d266) rfl (checkSigmaMove_desub_of rfl d266_ok)

private def st_3050 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d281_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 771 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d281_tl_ok : checkDesubChildren certSigmaS10Tbl st_3050 A0 0 T 0 d281_tl = true := rfl
private def d281 : DesubTree := BS 0 d281_tl
private theorem d281_ok : checkDesubTree certSigmaS10Tbl st_3050 A0 d281 = true := checkDesubTree_branchS_of rfl d281_tl_ok
private theorem st_3050_ok : ∃ st mv, certSigmaS10Tbl.get 3050 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3050) (mv := MD d281) rfl (checkSigmaMove_desub_of rfl d281_ok)

private def st_3051 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] [])] 3)
private def d282_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 755 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d282_tl_ok : checkDesubChildren certSigmaS10Tbl st_3051 A0 0 T 0 d282_tl = true := rfl
private def d282 : DesubTree := BS 0 d282_tl
private theorem d282_ok : checkDesubTree certSigmaS10Tbl st_3051 A0 d282 = true := checkDesubTree_branchS_of rfl d282_tl_ok
private theorem st_3051_ok : ∃ st mv, certSigmaS10Tbl.get 3051 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3051) (mv := MD d282) rfl (checkSigmaMove_desub_of rfl d282_ok)

private def st_3052 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 7)
private def d283_tl : List DesubTree := [(DL 0)]
private theorem d283_tl_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 10 d283_tl = true := rfl
private def d284_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d284_tl_ok : checkDesubChildren certSigmaS10Tbl st_3052 (A0.setS 0 9) 2 F 4 d284_tl = true := rfl
private def d285_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 939 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d285_tl_ok : checkDesubChildren certSigmaS10Tbl st_3052 ((A0.setS 0 9).setP 2 3) 1 T 0 d285_tl = true := rfl
private def d285 : DesubTree := BS 1 d285_tl
private theorem d285_ok : checkDesubTree certSigmaS10Tbl st_3052 ((A0.setS 0 9).setP 2 3) d285 = true := checkDesubTree_branchS_of rfl d285_tl_ok
private def d284_l3 : List DesubTree := d285 :: d284_tl
private theorem d284_l3_ok : checkDesubChildren certSigmaS10Tbl st_3052 (A0.setS 0 9) 2 F 3 d284_l3 = true := checkDesubChildren_cons_of d285_ok d284_tl_ok
private def d286 : DesubTree := (DG 3 1)
private theorem d286_ok : checkDesubTree certSigmaS10Tbl st_3052 ((A0.setS 0 9).setP 2 2) d286 = true := rfl
private def d284_l2 : List DesubTree := d286 :: d284_l3
private theorem d284_l2_ok : checkDesubChildren certSigmaS10Tbl st_3052 (A0.setS 0 9) 2 F 2 d284_l2 = true := checkDesubChildren_cons_of d286_ok d284_l3_ok
private def d287 : DesubTree := (DG 3 1)
private theorem d287_ok : checkDesubTree certSigmaS10Tbl st_3052 ((A0.setS 0 9).setP 2 1) d287 = true := rfl
private def d284_l1 : List DesubTree := d287 :: d284_l2
private theorem d284_l1_ok : checkDesubChildren certSigmaS10Tbl st_3052 (A0.setS 0 9) 2 F 1 d284_l1 = true := checkDesubChildren_cons_of d287_ok d284_l2_ok
private def d288 : DesubTree := (DG 3 1)
private theorem d288_ok : checkDesubTree certSigmaS10Tbl st_3052 ((A0.setS 0 9).setP 2 0) d288 = true := rfl
private def d284_l0 : List DesubTree := d288 :: d284_l1
private theorem d284_l0_ok : checkDesubChildren certSigmaS10Tbl st_3052 (A0.setS 0 9) 2 F 0 d284_l0 = true := checkDesubChildren_cons_of d288_ok d284_l1_ok
private def d284 : DesubTree := BP 2 d284_l0
private theorem d284_ok : checkDesubTree certSigmaS10Tbl st_3052 (A0.setS 0 9) d284 = true := checkDesubTree_branchP_of rfl d284_l0_ok
private def d283_l9 : List DesubTree := d284 :: d283_tl
private theorem d283_l9_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 9 d283_l9 = true := checkDesubChildren_cons_of d284_ok d283_tl_ok
private def d289 : DesubTree := (DL 0)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl st_3052 (A0.setS 0 8) d289 = true := rfl
private def d283_l8 : List DesubTree := d289 :: d283_l9
private theorem d283_l8_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 8 d283_l8 = true := checkDesubChildren_cons_of d289_ok d283_l9_ok
private def d290 : DesubTree := (DL 0)
private theorem d290_ok : checkDesubTree certSigmaS10Tbl st_3052 (A0.setS 0 7) d290 = true := rfl
private def d283_l7 : List DesubTree := d290 :: d283_l8
private theorem d283_l7_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 7 d283_l7 = true := checkDesubChildren_cons_of d290_ok d283_l8_ok
private def d291 : DesubTree := (DL 0)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl st_3052 (A0.setS 0 6) d291 = true := rfl
private def d283_l6 : List DesubTree := d291 :: d283_l7
private theorem d283_l6_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 6 d283_l6 = true := checkDesubChildren_cons_of d291_ok d283_l7_ok
private def d292 : DesubTree := (DL 0)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl st_3052 (A0.setS 0 5) d292 = true := rfl
private def d283_l5 : List DesubTree := d292 :: d283_l6
private theorem d283_l5_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 5 d283_l5 = true := checkDesubChildren_cons_of d292_ok d283_l6_ok
private def d293 : DesubTree := (DL 0)
private theorem d293_ok : checkDesubTree certSigmaS10Tbl st_3052 (A0.setS 0 4) d293 = true := rfl
private def d283_l4 : List DesubTree := d293 :: d283_l5
private theorem d283_l4_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 4 d283_l4 = true := checkDesubChildren_cons_of d293_ok d283_l5_ok
private def d294 : DesubTree := (DL 0)
private theorem d294_ok : checkDesubTree certSigmaS10Tbl st_3052 (A0.setS 0 3) d294 = true := rfl
private def d283_l3 : List DesubTree := d294 :: d283_l4
private theorem d283_l3_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 3 d283_l3 = true := checkDesubChildren_cons_of d294_ok d283_l4_ok
private def d295 : DesubTree := (DL 0)
private theorem d295_ok : checkDesubTree certSigmaS10Tbl st_3052 (A0.setS 0 2) d295 = true := rfl
private def d283_l2 : List DesubTree := d295 :: d283_l3
private theorem d283_l2_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 2 d283_l2 = true := checkDesubChildren_cons_of d295_ok d283_l3_ok
private def d296 : DesubTree := (DL 0)
private theorem d296_ok : checkDesubTree certSigmaS10Tbl st_3052 (A0.setS 0 1) d296 = true := rfl
private def d283_l1 : List DesubTree := d296 :: d283_l2
private theorem d283_l1_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 1 d283_l1 = true := checkDesubChildren_cons_of d296_ok d283_l2_ok
private def d297 : DesubTree := (DL 0)
private theorem d297_ok : checkDesubTree certSigmaS10Tbl st_3052 (A0.setS 0 0) d297 = true := rfl
private def d283_l0 : List DesubTree := d297 :: d283_l1
private theorem d283_l0_ok : checkDesubChildren certSigmaS10Tbl st_3052 A0 0 T 0 d283_l0 = true := checkDesubChildren_cons_of d297_ok d283_l1_ok
private def d283 : DesubTree := BS 0 d283_l0
private theorem d283_ok : checkDesubTree certSigmaS10Tbl st_3052 A0 d283 = true := checkDesubTree_branchS_of rfl d283_l0_ok
private theorem st_3052_ok : ∃ st mv, certSigmaS10Tbl.get 3052 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3052) (mv := MD d283) rfl (checkSigmaMove_desub_of rfl d283_ok)

private def st_3053 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d298_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3712 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d298_tl_ok : checkDesubChildren certSigmaS10Tbl st_3053 A0 0 T 0 d298_tl = true := rfl
private def d298 : DesubTree := BS 0 d298_tl
private theorem d298_ok : checkDesubTree certSigmaS10Tbl st_3053 A0 d298 = true := checkDesubTree_branchS_of rfl d298_tl_ok
private theorem st_3053_ok : ∃ st mv, certSigmaS10Tbl.get 3053 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3053) (mv := MD d298) rfl (checkSigmaMove_desub_of rfl d298_ok)

private def st_3054 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d299_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3708 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d299_tl_ok : checkDesubChildren certSigmaS10Tbl st_3054 A0 0 T 0 d299_tl = true := rfl
private def d299 : DesubTree := BS 0 d299_tl
private theorem d299_ok : checkDesubTree certSigmaS10Tbl st_3054 A0 d299 = true := checkDesubTree_branchS_of rfl d299_tl_ok
private theorem st_3054_ok : ∃ st mv, certSigmaS10Tbl.get 3054 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3054) (mv := MD d299) rfl (checkSigmaMove_desub_of rfl d299_ok)

private def st_3055 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] [])] 3)
private def d300_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1434 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d300_tl_ok : checkDesubChildren certSigmaS10Tbl st_3055 A0 0 T 0 d300_tl = true := rfl
private def d300 : DesubTree := BS 0 d300_tl
private theorem d300_ok : checkDesubTree certSigmaS10Tbl st_3055 A0 d300 = true := checkDesubTree_branchS_of rfl d300_tl_ok
private theorem st_3055_ok : ∃ st mv, certSigmaS10Tbl.get 3055 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3055) (mv := MD d300) rfl (checkSigmaMove_desub_of rfl d300_ok)

private def sl6 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 2342 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 3056 sl6 = true := rfl

private def st_3057 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d301_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3679 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d301_tl_ok : checkDesubChildren certSigmaS10Tbl st_3057 A0 0 T 0 d301_tl = true := rfl
private def d301 : DesubTree := BS 0 d301_tl
private theorem d301_ok : checkDesubTree certSigmaS10Tbl st_3057 A0 d301 = true := checkDesubTree_branchS_of rfl d301_tl_ok
private theorem st_3057_ok : ∃ st mv, certSigmaS10Tbl.get 3057 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3057) (mv := MD d301) rfl (checkSigmaMove_desub_of rfl d301_ok)

private def st_3058 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d302_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1339 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d302_tl_ok : checkDesubChildren certSigmaS10Tbl st_3058 A0 0 T 0 d302_tl = true := rfl
private def d302 : DesubTree := BS 0 d302_tl
private theorem d302_ok : checkDesubTree certSigmaS10Tbl st_3058 A0 d302 = true := checkDesubTree_branchS_of rfl d302_tl_ok
private theorem st_3058_ok : ∃ st mv, certSigmaS10Tbl.get 3058 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3058) (mv := MD d302) rfl (checkSigmaMove_desub_of rfl d302_ok)

private def sl7 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3713 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)])),
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3697 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 3059 sl7 = true := rfl

private def st_3061 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 15)
private def d303_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d303_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 A0 0 T 8 d303_tl = true := rfl
private def d304_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d304_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 7) 1 F 3 d304_tl = true := rfl
private def d305_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d305_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 2) 3 T 8 d305_tl = true := rfl
private def d306_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d306_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 7) 2 F 3 d306_tl = true := rfl
private def d307_tl : List DesubTree := [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d307_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 2 T 5 d307_tl = true := rfl
private def d308 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d308_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 2 4) d308 = true := rfl
private def d307_l4 : List DesubTree := d308 :: d307_tl
private theorem d307_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 2 T 4 d307_l4 = true := checkDesubChildren_cons_of d308_ok d307_tl_ok
private def d309 : DesubTree := (DG 4 0)
private theorem d309_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 2 3) d309 = true := rfl
private def d307_l3 : List DesubTree := d309 :: d307_l4
private theorem d307_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 2 T 3 d307_l3 = true := checkDesubChildren_cons_of d309_ok d307_l4_ok
private def d310 : DesubTree := (DG 4 0)
private theorem d310_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 2 2) d310 = true := rfl
private def d307_l2 : List DesubTree := d310 :: d307_l3
private theorem d307_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 2 T 2 d307_l2 = true := checkDesubChildren_cons_of d310_ok d307_l3_ok
private def d311 : DesubTree := (DG 4 0)
private theorem d311_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 2 1) d311 = true := rfl
private def d307_l1 : List DesubTree := d311 :: d307_l2
private theorem d307_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 2 T 1 d307_l1 = true := checkDesubChildren_cons_of d311_ok d307_l2_ok
private def d312 : DesubTree := (DG 4 0)
private theorem d312_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 2 0) d312 = true := rfl
private def d307_l0 : List DesubTree := d312 :: d307_l1
private theorem d307_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 2 T 0 d307_l0 = true := checkDesubChildren_cons_of d312_ok d307_l1_ok
private def d307 : DesubTree := BS 2 d307_l0
private theorem d307_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) d307 = true := checkDesubTree_branchS_of rfl d307_l0_ok
private def d306_l2 : List DesubTree := d307 :: d306_tl
private theorem d306_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 7) 2 F 2 d306_l2 = true := checkDesubChildren_cons_of d307_ok d306_tl_ok
private def d313 : DesubTree := (DG 1 1)
private theorem d313_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 1) d313 = true := rfl
private def d306_l1 : List DesubTree := d313 :: d306_l2
private theorem d306_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 7) 2 F 1 d306_l1 = true := checkDesubChildren_cons_of d313_ok d306_l2_ok
private def d314 : DesubTree := (DG 1 1)
private theorem d314_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 0) d314 = true := rfl
private def d306_l0 : List DesubTree := d314 :: d306_l1
private theorem d306_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 7) 2 F 0 d306_l0 = true := checkDesubChildren_cons_of d314_ok d306_l1_ok
private def d306 : DesubTree := BP 2 d306_l0
private theorem d306_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 7) d306 = true := checkDesubTree_branchP_of rfl d306_l0_ok
private def d305_l7 : List DesubTree := d306 :: d305_tl
private theorem d305_l7_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 2) 3 T 7 d305_l7 = true := checkDesubChildren_cons_of d306_ok d305_tl_ok
private def d315 : DesubTree := (DG 5 0)
private theorem d315_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 6) d315 = true := rfl
private def d305_l6 : List DesubTree := d315 :: d305_l7
private theorem d305_l6_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 2) 3 T 6 d305_l6 = true := checkDesubChildren_cons_of d315_ok d305_l7_ok
private def d316 : DesubTree := (DG 5 0)
private theorem d316_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 5) d316 = true := rfl
private def d305_l5 : List DesubTree := d316 :: d305_l6
private theorem d305_l5_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 2) 3 T 5 d305_l5 = true := checkDesubChildren_cons_of d316_ok d305_l6_ok
private def d317_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d317_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 4) 2 F 3 d317_tl = true := rfl
private def d318_tl : List DesubTree := [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d318_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 2 T 5 d318_tl = true := rfl
private def d319 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d319_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 2 4) d319 = true := rfl
private def d318_l4 : List DesubTree := d319 :: d318_tl
private theorem d318_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 2 T 4 d318_l4 = true := checkDesubChildren_cons_of d319_ok d318_tl_ok
private def d320 : DesubTree := (DG 4 0)
private theorem d320_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 2 3) d320 = true := rfl
private def d318_l3 : List DesubTree := d320 :: d318_l4
private theorem d318_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 2 T 3 d318_l3 = true := checkDesubChildren_cons_of d320_ok d318_l4_ok
private def d321 : DesubTree := (DG 4 0)
private theorem d321_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 2 2) d321 = true := rfl
private def d318_l2 : List DesubTree := d321 :: d318_l3
private theorem d318_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 2 T 2 d318_l2 = true := checkDesubChildren_cons_of d321_ok d318_l3_ok
private def d322 : DesubTree := (DG 4 0)
private theorem d322_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 2 1) d322 = true := rfl
private def d318_l1 : List DesubTree := d322 :: d318_l2
private theorem d318_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 2 T 1 d318_l1 = true := checkDesubChildren_cons_of d322_ok d318_l2_ok
private def d323 : DesubTree := (DG 4 0)
private theorem d323_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 2 0) d323 = true := rfl
private def d318_l0 : List DesubTree := d323 :: d318_l1
private theorem d318_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 2 T 0 d318_l0 = true := checkDesubChildren_cons_of d323_ok d318_l1_ok
private def d318 : DesubTree := BS 2 d318_l0
private theorem d318_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) d318 = true := checkDesubTree_branchS_of rfl d318_l0_ok
private def d317_l2 : List DesubTree := d318 :: d317_tl
private theorem d317_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 4) 2 F 2 d317_l2 = true := checkDesubChildren_cons_of d318_ok d317_tl_ok
private def d324 : DesubTree := (DG 1 1)
private theorem d324_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 1) d324 = true := rfl
private def d317_l1 : List DesubTree := d324 :: d317_l2
private theorem d317_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 4) 2 F 1 d317_l1 = true := checkDesubChildren_cons_of d324_ok d317_l2_ok
private def d325 : DesubTree := (DG 1 1)
private theorem d325_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 0) d325 = true := rfl
private def d317_l0 : List DesubTree := d325 :: d317_l1
private theorem d317_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 4) 2 F 0 d317_l0 = true := checkDesubChildren_cons_of d325_ok d317_l1_ok
private def d317 : DesubTree := BP 2 d317_l0
private theorem d317_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 4) d317 = true := checkDesubTree_branchP_of rfl d317_l0_ok
private def d305_l4 : List DesubTree := d317 :: d305_l5
private theorem d305_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 2) 3 T 4 d305_l4 = true := checkDesubChildren_cons_of d317_ok d305_l5_ok
private def d326 : DesubTree := (DG 5 0)
private theorem d326_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 3) d326 = true := rfl
private def d305_l3 : List DesubTree := d326 :: d305_l4
private theorem d305_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 2) 3 T 3 d305_l3 = true := checkDesubChildren_cons_of d326_ok d305_l4_ok
private def d327 : DesubTree := (DG 5 0)
private theorem d327_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 2) d327 = true := rfl
private def d305_l2 : List DesubTree := d327 :: d305_l3
private theorem d305_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 2) 3 T 2 d305_l2 = true := checkDesubChildren_cons_of d327_ok d305_l3_ok
private def d328 : DesubTree := (DG 5 0)
private theorem d328_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 1) d328 = true := rfl
private def d305_l1 : List DesubTree := d328 :: d305_l2
private theorem d305_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 2) 3 T 1 d305_l1 = true := checkDesubChildren_cons_of d328_ok d305_l2_ok
private def d329 : DesubTree := (DG 5 0)
private theorem d329_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 7).setP 1 2).setS 3 0) d329 = true := rfl
private def d305_l0 : List DesubTree := d329 :: d305_l1
private theorem d305_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 2) 3 T 0 d305_l0 = true := checkDesubChildren_cons_of d329_ok d305_l1_ok
private def d305 : DesubTree := BS 3 d305_l0
private theorem d305_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 2) d305 = true := checkDesubTree_branchS_of rfl d305_l0_ok
private def d304_l2 : List DesubTree := d305 :: d304_tl
private theorem d304_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 7) 1 F 2 d304_l2 = true := checkDesubChildren_cons_of d305_ok d304_tl_ok
private def d330 : DesubTree := (DG 0 1)
private theorem d330_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 1) d330 = true := rfl
private def d304_l1 : List DesubTree := d330 :: d304_l2
private theorem d304_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 7) 1 F 1 d304_l1 = true := checkDesubChildren_cons_of d330_ok d304_l2_ok
private def d331 : DesubTree := (DG 0 1)
private theorem d331_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 7).setP 1 0) d331 = true := rfl
private def d304_l0 : List DesubTree := d331 :: d304_l1
private theorem d304_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 7) 1 F 0 d304_l0 = true := checkDesubChildren_cons_of d331_ok d304_l1_ok
private def d304 : DesubTree := BP 1 d304_l0
private theorem d304_ok : checkDesubTree certSigmaS10Tbl st_3061 (A0.setS 0 7) d304 = true := checkDesubTree_branchP_of rfl d304_l0_ok
private def d303_l7 : List DesubTree := d304 :: d303_tl
private theorem d303_l7_ok : checkDesubChildren certSigmaS10Tbl st_3061 A0 0 T 7 d303_l7 = true := checkDesubChildren_cons_of d304_ok d303_tl_ok
private def d332_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d332_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 6) 1 F 5 d332_tl = true := rfl
private def d333_tl : List DesubTree := [(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d333_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 4) 3 T 6 d333_tl = true := rfl
private def d334 : DesubTree := (DG 5 0)
private theorem d334_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 6).setP 1 4).setS 3 5) d334 = true := rfl
private def d333_l5 : List DesubTree := d334 :: d333_tl
private theorem d333_l5_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 4) 3 T 5 d333_l5 = true := checkDesubChildren_cons_of d334_ok d333_tl_ok
private def d335 : DesubTree := (DG 5 0)
private theorem d335_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 6).setP 1 4).setS 3 4) d335 = true := rfl
private def d333_l4 : List DesubTree := d335 :: d333_l5
private theorem d333_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 4) 3 T 4 d333_l4 = true := checkDesubChildren_cons_of d335_ok d333_l5_ok
private def d336 : DesubTree := (DG 5 0)
private theorem d336_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 6).setP 1 4).setS 3 3) d336 = true := rfl
private def d333_l3 : List DesubTree := d336 :: d333_l4
private theorem d333_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 4) 3 T 3 d333_l3 = true := checkDesubChildren_cons_of d336_ok d333_l4_ok
private def d337 : DesubTree := (DG 5 0)
private theorem d337_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 6).setP 1 4).setS 3 2) d337 = true := rfl
private def d333_l2 : List DesubTree := d337 :: d333_l3
private theorem d333_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 4) 3 T 2 d333_l2 = true := checkDesubChildren_cons_of d337_ok d333_l3_ok
private def d338 : DesubTree := (DG 5 0)
private theorem d338_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 6).setP 1 4).setS 3 1) d338 = true := rfl
private def d333_l1 : List DesubTree := d338 :: d333_l2
private theorem d333_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 4) 3 T 1 d333_l1 = true := checkDesubChildren_cons_of d338_ok d333_l2_ok
private def d339 : DesubTree := (DG 5 0)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 6).setP 1 4).setS 3 0) d339 = true := rfl
private def d333_l0 : List DesubTree := d339 :: d333_l1
private theorem d333_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 4) 3 T 0 d333_l0 = true := checkDesubChildren_cons_of d339_ok d333_l1_ok
private def d333 : DesubTree := BS 3 d333_l0
private theorem d333_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 4) d333 = true := checkDesubTree_branchS_of rfl d333_l0_ok
private def d332_l4 : List DesubTree := d333 :: d332_tl
private theorem d332_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 6) 1 F 4 d332_l4 = true := checkDesubChildren_cons_of d333_ok d332_tl_ok
private def d340 : DesubTree := (DG 0 1)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 3) d340 = true := rfl
private def d332_l3 : List DesubTree := d340 :: d332_l4
private theorem d332_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 6) 1 F 3 d332_l3 = true := checkDesubChildren_cons_of d340_ok d332_l4_ok
private def d341 : DesubTree := (DG 0 1)
private theorem d341_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 2) d341 = true := rfl
private def d332_l2 : List DesubTree := d341 :: d332_l3
private theorem d332_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 6) 1 F 2 d332_l2 = true := checkDesubChildren_cons_of d341_ok d332_l3_ok
private def d342 : DesubTree := (DG 0 1)
private theorem d342_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 1) d342 = true := rfl
private def d332_l1 : List DesubTree := d342 :: d332_l2
private theorem d332_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 6) 1 F 1 d332_l1 = true := checkDesubChildren_cons_of d342_ok d332_l2_ok
private def d343 : DesubTree := (DG 0 1)
private theorem d343_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 6).setP 1 0) d343 = true := rfl
private def d332_l0 : List DesubTree := d343 :: d332_l1
private theorem d332_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 6) 1 F 0 d332_l0 = true := checkDesubChildren_cons_of d343_ok d332_l1_ok
private def d332 : DesubTree := BP 1 d332_l0
private theorem d332_ok : checkDesubTree certSigmaS10Tbl st_3061 (A0.setS 0 6) d332 = true := checkDesubTree_branchP_of rfl d332_l0_ok
private def d303_l6 : List DesubTree := d332 :: d303_l7
private theorem d303_l6_ok : checkDesubChildren certSigmaS10Tbl st_3061 A0 0 T 6 d303_l6 = true := checkDesubChildren_cons_of d332_ok d303_l7_ok
private def d344 : DesubTree := (DL 0)
private theorem d344_ok : checkDesubTree certSigmaS10Tbl st_3061 (A0.setS 0 5) d344 = true := rfl
private def d303_l5 : List DesubTree := d344 :: d303_l6
private theorem d303_l5_ok : checkDesubChildren certSigmaS10Tbl st_3061 A0 0 T 5 d303_l5 = true := checkDesubChildren_cons_of d344_ok d303_l6_ok
private def d345_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d345_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 4) 1 F 3 d345_tl = true := rfl
private def d346_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d346_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 2) 3 T 8 d346_tl = true := rfl
private def d347_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d347_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 7) 2 F 3 d347_tl = true := rfl
private def d348_tl : List DesubTree := [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d348_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 2 T 5 d348_tl = true := rfl
private def d349 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d349_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 2 4) d349 = true := rfl
private def d348_l4 : List DesubTree := d349 :: d348_tl
private theorem d348_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 2 T 4 d348_l4 = true := checkDesubChildren_cons_of d349_ok d348_tl_ok
private def d350 : DesubTree := (DG 4 0)
private theorem d350_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 2 3) d350 = true := rfl
private def d348_l3 : List DesubTree := d350 :: d348_l4
private theorem d348_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 2 T 3 d348_l3 = true := checkDesubChildren_cons_of d350_ok d348_l4_ok
private def d351 : DesubTree := (DG 4 0)
private theorem d351_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 2 2) d351 = true := rfl
private def d348_l2 : List DesubTree := d351 :: d348_l3
private theorem d348_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 2 T 2 d348_l2 = true := checkDesubChildren_cons_of d351_ok d348_l3_ok
private def d352 : DesubTree := (DG 4 0)
private theorem d352_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 2 1) d352 = true := rfl
private def d348_l1 : List DesubTree := d352 :: d348_l2
private theorem d348_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 2 T 1 d348_l1 = true := checkDesubChildren_cons_of d352_ok d348_l2_ok
private def d353 : DesubTree := (DG 4 0)
private theorem d353_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 2 0) d353 = true := rfl
private def d348_l0 : List DesubTree := d353 :: d348_l1
private theorem d348_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 2 T 0 d348_l0 = true := checkDesubChildren_cons_of d353_ok d348_l1_ok
private def d348 : DesubTree := BS 2 d348_l0
private theorem d348_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) d348 = true := checkDesubTree_branchS_of rfl d348_l0_ok
private def d347_l2 : List DesubTree := d348 :: d347_tl
private theorem d347_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 7) 2 F 2 d347_l2 = true := checkDesubChildren_cons_of d348_ok d347_tl_ok
private def d354 : DesubTree := (DG 1 1)
private theorem d354_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 1) d354 = true := rfl
private def d347_l1 : List DesubTree := d354 :: d347_l2
private theorem d347_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 7) 2 F 1 d347_l1 = true := checkDesubChildren_cons_of d354_ok d347_l2_ok
private def d355 : DesubTree := (DG 1 1)
private theorem d355_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 0) d355 = true := rfl
private def d347_l0 : List DesubTree := d355 :: d347_l1
private theorem d347_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 7) 2 F 0 d347_l0 = true := checkDesubChildren_cons_of d355_ok d347_l1_ok
private def d347 : DesubTree := BP 2 d347_l0
private theorem d347_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 7) d347 = true := checkDesubTree_branchP_of rfl d347_l0_ok
private def d346_l7 : List DesubTree := d347 :: d346_tl
private theorem d346_l7_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 2) 3 T 7 d346_l7 = true := checkDesubChildren_cons_of d347_ok d346_tl_ok
private def d356 : DesubTree := (DG 5 0)
private theorem d356_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 6) d356 = true := rfl
private def d346_l6 : List DesubTree := d356 :: d346_l7
private theorem d346_l6_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 2) 3 T 6 d346_l6 = true := checkDesubChildren_cons_of d356_ok d346_l7_ok
private def d357 : DesubTree := (DG 5 0)
private theorem d357_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 5) d357 = true := rfl
private def d346_l5 : List DesubTree := d357 :: d346_l6
private theorem d346_l5_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 2) 3 T 5 d346_l5 = true := checkDesubChildren_cons_of d357_ok d346_l6_ok
private def d358_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d358_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 4) 2 F 3 d358_tl = true := rfl
private def d359_tl : List DesubTree := [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d359_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 2 T 5 d359_tl = true := rfl
private def d360 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d360_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 2 4) d360 = true := rfl
private def d359_l4 : List DesubTree := d360 :: d359_tl
private theorem d359_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 2 T 4 d359_l4 = true := checkDesubChildren_cons_of d360_ok d359_tl_ok
private def d361 : DesubTree := (DG 4 0)
private theorem d361_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 2 3) d361 = true := rfl
private def d359_l3 : List DesubTree := d361 :: d359_l4
private theorem d359_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 2 T 3 d359_l3 = true := checkDesubChildren_cons_of d361_ok d359_l4_ok
private def d362 : DesubTree := (DG 4 0)
private theorem d362_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 2 2) d362 = true := rfl
private def d359_l2 : List DesubTree := d362 :: d359_l3
private theorem d359_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 2 T 2 d359_l2 = true := checkDesubChildren_cons_of d362_ok d359_l3_ok
private def d363 : DesubTree := (DG 4 0)
private theorem d363_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 2 1) d363 = true := rfl
private def d359_l1 : List DesubTree := d363 :: d359_l2
private theorem d359_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 2 T 1 d359_l1 = true := checkDesubChildren_cons_of d363_ok d359_l2_ok
private def d364 : DesubTree := (DG 4 0)
private theorem d364_ok : checkDesubTree certSigmaS10Tbl st_3061 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 2 0) d364 = true := rfl
private def d359_l0 : List DesubTree := d364 :: d359_l1
private theorem d359_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 2 T 0 d359_l0 = true := checkDesubChildren_cons_of d364_ok d359_l1_ok
private def d359 : DesubTree := BS 2 d359_l0
private theorem d359_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) d359 = true := checkDesubTree_branchS_of rfl d359_l0_ok
private def d358_l2 : List DesubTree := d359 :: d358_tl
private theorem d358_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 4) 2 F 2 d358_l2 = true := checkDesubChildren_cons_of d359_ok d358_tl_ok
private def d365 : DesubTree := (DG 1 1)
private theorem d365_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 1) d365 = true := rfl
private def d358_l1 : List DesubTree := d365 :: d358_l2
private theorem d358_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 4) 2 F 1 d358_l1 = true := checkDesubChildren_cons_of d365_ok d358_l2_ok
private def d366 : DesubTree := (DG 1 1)
private theorem d366_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 0) d366 = true := rfl
private def d358_l0 : List DesubTree := d366 :: d358_l1
private theorem d358_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 4) 2 F 0 d358_l0 = true := checkDesubChildren_cons_of d366_ok d358_l1_ok
private def d358 : DesubTree := BP 2 d358_l0
private theorem d358_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 4) d358 = true := checkDesubTree_branchP_of rfl d358_l0_ok
private def d346_l4 : List DesubTree := d358 :: d346_l5
private theorem d346_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 2) 3 T 4 d346_l4 = true := checkDesubChildren_cons_of d358_ok d346_l5_ok
private def d367 : DesubTree := (DG 5 0)
private theorem d367_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 3) d367 = true := rfl
private def d346_l3 : List DesubTree := d367 :: d346_l4
private theorem d346_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 2) 3 T 3 d346_l3 = true := checkDesubChildren_cons_of d367_ok d346_l4_ok
private def d368 : DesubTree := (DG 5 0)
private theorem d368_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 2) d368 = true := rfl
private def d346_l2 : List DesubTree := d368 :: d346_l3
private theorem d346_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 2) 3 T 2 d346_l2 = true := checkDesubChildren_cons_of d368_ok d346_l3_ok
private def d369 : DesubTree := (DG 5 0)
private theorem d369_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 1) d369 = true := rfl
private def d346_l1 : List DesubTree := d369 :: d346_l2
private theorem d346_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 2) 3 T 1 d346_l1 = true := checkDesubChildren_cons_of d369_ok d346_l2_ok
private def d370 : DesubTree := (DG 5 0)
private theorem d370_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 4).setP 1 2).setS 3 0) d370 = true := rfl
private def d346_l0 : List DesubTree := d370 :: d346_l1
private theorem d346_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 2) 3 T 0 d346_l0 = true := checkDesubChildren_cons_of d370_ok d346_l1_ok
private def d346 : DesubTree := BS 3 d346_l0
private theorem d346_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 2) d346 = true := checkDesubTree_branchS_of rfl d346_l0_ok
private def d345_l2 : List DesubTree := d346 :: d345_tl
private theorem d345_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 4) 1 F 2 d345_l2 = true := checkDesubChildren_cons_of d346_ok d345_tl_ok
private def d371 : DesubTree := (DG 0 1)
private theorem d371_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 1) d371 = true := rfl
private def d345_l1 : List DesubTree := d371 :: d345_l2
private theorem d345_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 4) 1 F 1 d345_l1 = true := checkDesubChildren_cons_of d371_ok d345_l2_ok
private def d372 : DesubTree := (DG 0 1)
private theorem d372_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 4).setP 1 0) d372 = true := rfl
private def d345_l0 : List DesubTree := d372 :: d345_l1
private theorem d345_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 4) 1 F 0 d345_l0 = true := checkDesubChildren_cons_of d372_ok d345_l1_ok
private def d345 : DesubTree := BP 1 d345_l0
private theorem d345_ok : checkDesubTree certSigmaS10Tbl st_3061 (A0.setS 0 4) d345 = true := checkDesubTree_branchP_of rfl d345_l0_ok
private def d303_l4 : List DesubTree := d345 :: d303_l5
private theorem d303_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 A0 0 T 4 d303_l4 = true := checkDesubChildren_cons_of d345_ok d303_l5_ok
private def d373 : DesubTree := (DL 0)
private theorem d373_ok : checkDesubTree certSigmaS10Tbl st_3061 (A0.setS 0 3) d373 = true := rfl
private def d303_l3 : List DesubTree := d373 :: d303_l4
private theorem d303_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 A0 0 T 3 d303_l3 = true := checkDesubChildren_cons_of d373_ok d303_l4_ok
private def d374 : DesubTree := (DL 0)
private theorem d374_ok : checkDesubTree certSigmaS10Tbl st_3061 (A0.setS 0 2) d374 = true := rfl
private def d303_l2 : List DesubTree := d374 :: d303_l3
private theorem d303_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 A0 0 T 2 d303_l2 = true := checkDesubChildren_cons_of d374_ok d303_l3_ok
private def d375_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d375_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 1) 1 F 4 d375_tl = true := rfl
private def d376_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d376_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 1).setP 1 3) 3 T 2 d376_tl = true := rfl
private def d377_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d377_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 1).setP 1 3).setS 3 1) 2 F 4 d377_tl = true := rfl
private def d378_tl : List DesubTree := [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d378_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((((A0.setS 0 1).setP 1 3).setS 3 1).setP 2 3) 2 T 0 d378_tl = true := rfl
private def d378 : DesubTree := BS 2 d378_tl
private theorem d378_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 1).setP 1 3).setS 3 1).setP 2 3) d378 = true := checkDesubTree_branchS_of rfl d378_tl_ok
private def d377_l3 : List DesubTree := d378 :: d377_tl
private theorem d377_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 1).setP 1 3).setS 3 1) 2 F 3 d377_l3 = true := checkDesubChildren_cons_of d378_ok d377_tl_ok
private def d379 : DesubTree := (DG 1 1)
private theorem d379_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 1).setP 1 3).setS 3 1).setP 2 2) d379 = true := rfl
private def d377_l2 : List DesubTree := d379 :: d377_l3
private theorem d377_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 1).setP 1 3).setS 3 1) 2 F 2 d377_l2 = true := checkDesubChildren_cons_of d379_ok d377_l3_ok
private def d380 : DesubTree := (DG 1 1)
private theorem d380_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 1).setP 1 3).setS 3 1).setP 2 1) d380 = true := rfl
private def d377_l1 : List DesubTree := d380 :: d377_l2
private theorem d377_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 1).setP 1 3).setS 3 1) 2 F 1 d377_l1 = true := checkDesubChildren_cons_of d380_ok d377_l2_ok
private def d381 : DesubTree := (DG 1 1)
private theorem d381_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 1).setP 1 3).setS 3 1).setP 2 0) d381 = true := rfl
private def d377_l0 : List DesubTree := d381 :: d377_l1
private theorem d377_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 1).setP 1 3).setS 3 1) 2 F 0 d377_l0 = true := checkDesubChildren_cons_of d381_ok d377_l1_ok
private def d377 : DesubTree := BP 2 d377_l0
private theorem d377_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 1).setP 1 3).setS 3 1) d377 = true := checkDesubTree_branchP_of rfl d377_l0_ok
private def d376_l1 : List DesubTree := d377 :: d376_tl
private theorem d376_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 1).setP 1 3) 3 T 1 d376_l1 = true := checkDesubChildren_cons_of d377_ok d376_tl_ok
private def d382 : DesubTree := (DG 5 0)
private theorem d382_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 1).setP 1 3).setS 3 0) d382 = true := rfl
private def d376_l0 : List DesubTree := d382 :: d376_l1
private theorem d376_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 1).setP 1 3) 3 T 0 d376_l0 = true := checkDesubChildren_cons_of d382_ok d376_l1_ok
private def d376 : DesubTree := BS 3 d376_l0
private theorem d376_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 1).setP 1 3) d376 = true := checkDesubTree_branchS_of rfl d376_l0_ok
private def d375_l3 : List DesubTree := d376 :: d375_tl
private theorem d375_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 1) 1 F 3 d375_l3 = true := checkDesubChildren_cons_of d376_ok d375_tl_ok
private def d383 : DesubTree := (DG 0 1)
private theorem d383_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 1).setP 1 2) d383 = true := rfl
private def d375_l2 : List DesubTree := d383 :: d375_l3
private theorem d375_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 1) 1 F 2 d375_l2 = true := checkDesubChildren_cons_of d383_ok d375_l3_ok
private def d384 : DesubTree := (DG 0 1)
private theorem d384_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 1).setP 1 1) d384 = true := rfl
private def d375_l1 : List DesubTree := d384 :: d375_l2
private theorem d375_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 1) 1 F 1 d375_l1 = true := checkDesubChildren_cons_of d384_ok d375_l2_ok
private def d385 : DesubTree := (DG 0 1)
private theorem d385_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 1).setP 1 0) d385 = true := rfl
private def d375_l0 : List DesubTree := d385 :: d375_l1
private theorem d375_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 1) 1 F 0 d375_l0 = true := checkDesubChildren_cons_of d385_ok d375_l1_ok
private def d375 : DesubTree := BP 1 d375_l0
private theorem d375_ok : checkDesubTree certSigmaS10Tbl st_3061 (A0.setS 0 1) d375 = true := checkDesubTree_branchP_of rfl d375_l0_ok
private def d303_l1 : List DesubTree := d375 :: d303_l2
private theorem d303_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 A0 0 T 1 d303_l1 = true := checkDesubChildren_cons_of d375_ok d303_l2_ok
private def d386_tl : List DesubTree := []
private theorem d386_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 0) 1 F 9 d386_tl = true := rfl
private def d387_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d387_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 8) 3 T 1 d387_tl = true := rfl
private def d388_tl : List DesubTree := [(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d388_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 6 d388_tl = true := rfl
private def d389 : DesubTree := (BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d389_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5) d389 = true := rfl
private def d388_l5 : List DesubTree := d389 :: d388_tl
private theorem d388_l5_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 5 d388_l5 = true := checkDesubChildren_cons_of d389_ok d388_tl_ok
private def d390 : DesubTree := (DG 1 1)
private theorem d390_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 4) d390 = true := rfl
private def d388_l4 : List DesubTree := d390 :: d388_l5
private theorem d388_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 4 d388_l4 = true := checkDesubChildren_cons_of d390_ok d388_l5_ok
private def d391 : DesubTree := (DG 1 1)
private theorem d391_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 3) d391 = true := rfl
private def d388_l3 : List DesubTree := d391 :: d388_l4
private theorem d388_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 3 d388_l3 = true := checkDesubChildren_cons_of d391_ok d388_l4_ok
private def d392 : DesubTree := (DG 1 1)
private theorem d392_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 2) d392 = true := rfl
private def d388_l2 : List DesubTree := d392 :: d388_l3
private theorem d388_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 2 d388_l2 = true := checkDesubChildren_cons_of d392_ok d388_l3_ok
private def d393 : DesubTree := (DG 1 1)
private theorem d393_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 1) d393 = true := rfl
private def d388_l1 : List DesubTree := d393 :: d388_l2
private theorem d388_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 1 d388_l1 = true := checkDesubChildren_cons_of d393_ok d388_l2_ok
private def d394 : DesubTree := (DG 1 1)
private theorem d394_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 0) d394 = true := rfl
private def d388_l0 : List DesubTree := d394 :: d388_l1
private theorem d388_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 0 d388_l0 = true := checkDesubChildren_cons_of d394_ok d388_l1_ok
private def d388 : DesubTree := BP 2 d388_l0
private theorem d388_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 8).setS 3 0) d388 = true := checkDesubTree_branchP_of rfl d388_l0_ok
private def d387_l0 : List DesubTree := d388 :: d387_tl
private theorem d387_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 8) 3 T 0 d387_l0 = true := checkDesubChildren_cons_of d388_ok d387_tl_ok
private def d387 : DesubTree := BS 3 d387_l0
private theorem d387_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 8) d387 = true := checkDesubTree_branchS_of rfl d387_l0_ok
private def d386_l8 : List DesubTree := d387 :: d386_tl
private theorem d386_l8_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 0) 1 F 8 d386_l8 = true := checkDesubChildren_cons_of d387_ok d386_tl_ok
private def d395 : DesubTree := (DG 0 1)
private theorem d395_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 7) d395 = true := rfl
private def d386_l7 : List DesubTree := d395 :: d386_l8
private theorem d386_l7_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 0) 1 F 7 d386_l7 = true := checkDesubChildren_cons_of d395_ok d386_l8_ok
private def d396 : DesubTree := (DG 0 1)
private theorem d396_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 6) d396 = true := rfl
private def d386_l6 : List DesubTree := d396 :: d386_l7
private theorem d386_l6_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 0) 1 F 6 d386_l6 = true := checkDesubChildren_cons_of d396_ok d386_l7_ok
private def d397_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d397_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 5) 3 T 1 d397_tl = true := rfl
private def d398_tl : List DesubTree := [(DG 1 1),(DG 1 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d398_tl_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 6 d398_tl = true := rfl
private def d399 : DesubTree := (BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d399_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5) d399 = true := rfl
private def d398_l5 : List DesubTree := d399 :: d398_tl
private theorem d398_l5_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 5 d398_l5 = true := checkDesubChildren_cons_of d399_ok d398_tl_ok
private def d400 : DesubTree := (DG 1 1)
private theorem d400_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 4) d400 = true := rfl
private def d398_l4 : List DesubTree := d400 :: d398_l5
private theorem d398_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 4 d398_l4 = true := checkDesubChildren_cons_of d400_ok d398_l5_ok
private def d401 : DesubTree := (DG 1 1)
private theorem d401_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 3) d401 = true := rfl
private def d398_l3 : List DesubTree := d401 :: d398_l4
private theorem d398_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 3 d398_l3 = true := checkDesubChildren_cons_of d401_ok d398_l4_ok
private def d402 : DesubTree := (DG 1 1)
private theorem d402_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 2) d402 = true := rfl
private def d398_l2 : List DesubTree := d402 :: d398_l3
private theorem d398_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 2 d398_l2 = true := checkDesubChildren_cons_of d402_ok d398_l3_ok
private def d403 : DesubTree := (DG 1 1)
private theorem d403_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 1) d403 = true := rfl
private def d398_l1 : List DesubTree := d403 :: d398_l2
private theorem d398_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 1 d398_l1 = true := checkDesubChildren_cons_of d403_ok d398_l2_ok
private def d404 : DesubTree := (DG 1 1)
private theorem d404_ok : checkDesubTree certSigmaS10Tbl st_3061 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 0) d404 = true := rfl
private def d398_l0 : List DesubTree := d404 :: d398_l1
private theorem d398_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 0 d398_l0 = true := checkDesubChildren_cons_of d404_ok d398_l1_ok
private def d398 : DesubTree := BP 2 d398_l0
private theorem d398_ok : checkDesubTree certSigmaS10Tbl st_3061 (((A0.setS 0 0).setP 1 5).setS 3 0) d398 = true := checkDesubTree_branchP_of rfl d398_l0_ok
private def d397_l0 : List DesubTree := d398 :: d397_tl
private theorem d397_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 5) 3 T 0 d397_l0 = true := checkDesubChildren_cons_of d398_ok d397_tl_ok
private def d397 : DesubTree := BS 3 d397_l0
private theorem d397_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 5) d397 = true := checkDesubTree_branchS_of rfl d397_l0_ok
private def d386_l5 : List DesubTree := d397 :: d386_l6
private theorem d386_l5_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 0) 1 F 5 d386_l5 = true := checkDesubChildren_cons_of d397_ok d386_l6_ok
private def d405 : DesubTree := (DG 0 1)
private theorem d405_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 4) d405 = true := rfl
private def d386_l4 : List DesubTree := d405 :: d386_l5
private theorem d386_l4_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 0) 1 F 4 d386_l4 = true := checkDesubChildren_cons_of d405_ok d386_l5_ok
private def d406 : DesubTree := (DG 0 1)
private theorem d406_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 3) d406 = true := rfl
private def d386_l3 : List DesubTree := d406 :: d386_l4
private theorem d386_l3_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 0) 1 F 3 d386_l3 = true := checkDesubChildren_cons_of d406_ok d386_l4_ok
private def d407 : DesubTree := (DG 0 1)
private theorem d407_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 2) d407 = true := rfl
private def d386_l2 : List DesubTree := d407 :: d386_l3
private theorem d386_l2_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 0) 1 F 2 d386_l2 = true := checkDesubChildren_cons_of d407_ok d386_l3_ok
private def d408 : DesubTree := (DG 0 1)
private theorem d408_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 1) d408 = true := rfl
private def d386_l1 : List DesubTree := d408 :: d386_l2
private theorem d386_l1_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 0) 1 F 1 d386_l1 = true := checkDesubChildren_cons_of d408_ok d386_l2_ok
private def d409 : DesubTree := (DG 0 1)
private theorem d409_ok : checkDesubTree certSigmaS10Tbl st_3061 ((A0.setS 0 0).setP 1 0) d409 = true := rfl
private def d386_l0 : List DesubTree := d409 :: d386_l1
private theorem d386_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 (A0.setS 0 0) 1 F 0 d386_l0 = true := checkDesubChildren_cons_of d409_ok d386_l1_ok
private def d386 : DesubTree := BP 1 d386_l0
private theorem d386_ok : checkDesubTree certSigmaS10Tbl st_3061 (A0.setS 0 0) d386 = true := checkDesubTree_branchP_of rfl d386_l0_ok
private def d303_l0 : List DesubTree := d386 :: d303_l1
private theorem d303_l0_ok : checkDesubChildren certSigmaS10Tbl st_3061 A0 0 T 0 d303_l0 = true := checkDesubChildren_cons_of d386_ok d303_l1_ok
private def d303 : DesubTree := BS 0 d303_l0
private theorem d303_ok : checkDesubTree certSigmaS10Tbl st_3061 A0 d303 = true := checkDesubTree_branchS_of rfl d303_l0_ok
private theorem st_3061_ok : ∃ st mv, certSigmaS10Tbl.get 3061 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3061) (mv := MD d303) rfl (checkSigmaMove_desub_of rfl d303_ok)

private def st_3062 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d410_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d410_tl_ok : checkDesubChildren certSigmaS10Tbl st_3062 A0 0 T 2 d410_tl = true := rfl
private def d411_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d411_tl_ok : checkDesubChildren certSigmaS10Tbl st_3062 (A0.setS 0 1) 1 F 4 d411_tl = true := rfl
private def d412_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3661 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d412_tl_ok : checkDesubChildren certSigmaS10Tbl st_3062 ((A0.setS 0 1).setP 1 3) 2 T 0 d412_tl = true := rfl
private def d412 : DesubTree := BS 2 d412_tl
private theorem d412_ok : checkDesubTree certSigmaS10Tbl st_3062 ((A0.setS 0 1).setP 1 3) d412 = true := checkDesubTree_branchS_of rfl d412_tl_ok
private def d411_l3 : List DesubTree := d412 :: d411_tl
private theorem d411_l3_ok : checkDesubChildren certSigmaS10Tbl st_3062 (A0.setS 0 1) 1 F 3 d411_l3 = true := checkDesubChildren_cons_of d412_ok d411_tl_ok
private def d413 : DesubTree := (DG 2 1)
private theorem d413_ok : checkDesubTree certSigmaS10Tbl st_3062 ((A0.setS 0 1).setP 1 2) d413 = true := rfl
private def d411_l2 : List DesubTree := d413 :: d411_l3
private theorem d411_l2_ok : checkDesubChildren certSigmaS10Tbl st_3062 (A0.setS 0 1) 1 F 2 d411_l2 = true := checkDesubChildren_cons_of d413_ok d411_l3_ok
private def d414 : DesubTree := (DG 2 1)
private theorem d414_ok : checkDesubTree certSigmaS10Tbl st_3062 ((A0.setS 0 1).setP 1 1) d414 = true := rfl
private def d411_l1 : List DesubTree := d414 :: d411_l2
private theorem d411_l1_ok : checkDesubChildren certSigmaS10Tbl st_3062 (A0.setS 0 1) 1 F 1 d411_l1 = true := checkDesubChildren_cons_of d414_ok d411_l2_ok
private def d415 : DesubTree := (DG 2 1)
private theorem d415_ok : checkDesubTree certSigmaS10Tbl st_3062 ((A0.setS 0 1).setP 1 0) d415 = true := rfl
private def d411_l0 : List DesubTree := d415 :: d411_l1
private theorem d411_l0_ok : checkDesubChildren certSigmaS10Tbl st_3062 (A0.setS 0 1) 1 F 0 d411_l0 = true := checkDesubChildren_cons_of d415_ok d411_l1_ok
private def d411 : DesubTree := BP 1 d411_l0
private theorem d411_ok : checkDesubTree certSigmaS10Tbl st_3062 (A0.setS 0 1) d411 = true := checkDesubTree_branchP_of rfl d411_l0_ok
private def d410_l1 : List DesubTree := d411 :: d410_tl
private theorem d410_l1_ok : checkDesubChildren certSigmaS10Tbl st_3062 A0 0 T 1 d410_l1 = true := checkDesubChildren_cons_of d411_ok d410_tl_ok
private def d416 : DesubTree := (DL 0)
private theorem d416_ok : checkDesubTree certSigmaS10Tbl st_3062 (A0.setS 0 0) d416 = true := rfl
private def d410_l0 : List DesubTree := d416 :: d410_l1
private theorem d410_l0_ok : checkDesubChildren certSigmaS10Tbl st_3062 A0 0 T 0 d410_l0 = true := checkDesubChildren_cons_of d416_ok d410_l1_ok
private def d410 : DesubTree := BS 0 d410_l0
private theorem d410_ok : checkDesubTree certSigmaS10Tbl st_3062 A0 d410 = true := checkDesubTree_branchS_of rfl d410_l0_ok
private theorem st_3062_ok : ∃ st mv, certSigmaS10Tbl.get 3062 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3062) (mv := MD d410) rfl (checkSigmaMove_desub_of rfl d410_ok)

private def st_3063 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d417_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d417_tl_ok : checkDesubChildren certSigmaS10Tbl st_3063 A0 0 T 2 d417_tl = true := rfl
private def d418_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d418_tl_ok : checkDesubChildren certSigmaS10Tbl st_3063 (A0.setS 0 1) 1 F 4 d418_tl = true := rfl
private def d419_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d419_tl_ok : checkDesubChildren certSigmaS10Tbl st_3063 ((A0.setS 0 1).setP 1 3) 2 T 0 d419_tl = true := rfl
private def d419 : DesubTree := BS 2 d419_tl
private theorem d419_ok : checkDesubTree certSigmaS10Tbl st_3063 ((A0.setS 0 1).setP 1 3) d419 = true := checkDesubTree_branchS_of rfl d419_tl_ok
private def d418_l3 : List DesubTree := d419 :: d418_tl
private theorem d418_l3_ok : checkDesubChildren certSigmaS10Tbl st_3063 (A0.setS 0 1) 1 F 3 d418_l3 = true := checkDesubChildren_cons_of d419_ok d418_tl_ok
private def d420 : DesubTree := (DG 2 1)
private theorem d420_ok : checkDesubTree certSigmaS10Tbl st_3063 ((A0.setS 0 1).setP 1 2) d420 = true := rfl
private def d418_l2 : List DesubTree := d420 :: d418_l3
private theorem d418_l2_ok : checkDesubChildren certSigmaS10Tbl st_3063 (A0.setS 0 1) 1 F 2 d418_l2 = true := checkDesubChildren_cons_of d420_ok d418_l3_ok
private def d421 : DesubTree := (DG 2 1)
private theorem d421_ok : checkDesubTree certSigmaS10Tbl st_3063 ((A0.setS 0 1).setP 1 1) d421 = true := rfl
private def d418_l1 : List DesubTree := d421 :: d418_l2
private theorem d418_l1_ok : checkDesubChildren certSigmaS10Tbl st_3063 (A0.setS 0 1) 1 F 1 d418_l1 = true := checkDesubChildren_cons_of d421_ok d418_l2_ok
private def d422 : DesubTree := (DG 2 1)
private theorem d422_ok : checkDesubTree certSigmaS10Tbl st_3063 ((A0.setS 0 1).setP 1 0) d422 = true := rfl
private def d418_l0 : List DesubTree := d422 :: d418_l1
private theorem d418_l0_ok : checkDesubChildren certSigmaS10Tbl st_3063 (A0.setS 0 1) 1 F 0 d418_l0 = true := checkDesubChildren_cons_of d422_ok d418_l1_ok
private def d418 : DesubTree := BP 1 d418_l0
private theorem d418_ok : checkDesubTree certSigmaS10Tbl st_3063 (A0.setS 0 1) d418 = true := checkDesubTree_branchP_of rfl d418_l0_ok
private def d417_l1 : List DesubTree := d418 :: d417_tl
private theorem d417_l1_ok : checkDesubChildren certSigmaS10Tbl st_3063 A0 0 T 1 d417_l1 = true := checkDesubChildren_cons_of d418_ok d417_tl_ok
private def d423 : DesubTree := (DL 0)
private theorem d423_ok : checkDesubTree certSigmaS10Tbl st_3063 (A0.setS 0 0) d423 = true := rfl
private def d417_l0 : List DesubTree := d423 :: d417_l1
private theorem d417_l0_ok : checkDesubChildren certSigmaS10Tbl st_3063 A0 0 T 0 d417_l0 = true := checkDesubChildren_cons_of d423_ok d417_l1_ok
private def d417 : DesubTree := BS 0 d417_l0
private theorem d417_ok : checkDesubTree certSigmaS10Tbl st_3063 A0 d417 = true := checkDesubTree_branchS_of rfl d417_l0_ok
private theorem st_3063_ok : ∃ st mv, certSigmaS10Tbl.get 3063 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3063) (mv := MD d417) rfl (checkSigmaMove_desub_of rfl d417_ok)

private def st_3064 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d424_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d424_tl_ok : checkDesubChildren certSigmaS10Tbl st_3064 A0 0 T 2 d424_tl = true := rfl
private def d425_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d425_tl_ok : checkDesubChildren certSigmaS10Tbl st_3064 (A0.setS 0 1) 1 F 4 d425_tl = true := rfl
private def d426_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d426_tl_ok : checkDesubChildren certSigmaS10Tbl st_3064 ((A0.setS 0 1).setP 1 3) 2 T 0 d426_tl = true := rfl
private def d426 : DesubTree := BS 2 d426_tl
private theorem d426_ok : checkDesubTree certSigmaS10Tbl st_3064 ((A0.setS 0 1).setP 1 3) d426 = true := checkDesubTree_branchS_of rfl d426_tl_ok
private def d425_l3 : List DesubTree := d426 :: d425_tl
private theorem d425_l3_ok : checkDesubChildren certSigmaS10Tbl st_3064 (A0.setS 0 1) 1 F 3 d425_l3 = true := checkDesubChildren_cons_of d426_ok d425_tl_ok
private def d427 : DesubTree := (DG 2 1)
private theorem d427_ok : checkDesubTree certSigmaS10Tbl st_3064 ((A0.setS 0 1).setP 1 2) d427 = true := rfl
private def d425_l2 : List DesubTree := d427 :: d425_l3
private theorem d425_l2_ok : checkDesubChildren certSigmaS10Tbl st_3064 (A0.setS 0 1) 1 F 2 d425_l2 = true := checkDesubChildren_cons_of d427_ok d425_l3_ok
private def d428 : DesubTree := (DG 2 1)
private theorem d428_ok : checkDesubTree certSigmaS10Tbl st_3064 ((A0.setS 0 1).setP 1 1) d428 = true := rfl
private def d425_l1 : List DesubTree := d428 :: d425_l2
private theorem d425_l1_ok : checkDesubChildren certSigmaS10Tbl st_3064 (A0.setS 0 1) 1 F 1 d425_l1 = true := checkDesubChildren_cons_of d428_ok d425_l2_ok
private def d429 : DesubTree := (DG 2 1)
private theorem d429_ok : checkDesubTree certSigmaS10Tbl st_3064 ((A0.setS 0 1).setP 1 0) d429 = true := rfl
private def d425_l0 : List DesubTree := d429 :: d425_l1
private theorem d425_l0_ok : checkDesubChildren certSigmaS10Tbl st_3064 (A0.setS 0 1) 1 F 0 d425_l0 = true := checkDesubChildren_cons_of d429_ok d425_l1_ok
private def d425 : DesubTree := BP 1 d425_l0
private theorem d425_ok : checkDesubTree certSigmaS10Tbl st_3064 (A0.setS 0 1) d425 = true := checkDesubTree_branchP_of rfl d425_l0_ok
private def d424_l1 : List DesubTree := d425 :: d424_tl
private theorem d424_l1_ok : checkDesubChildren certSigmaS10Tbl st_3064 A0 0 T 1 d424_l1 = true := checkDesubChildren_cons_of d425_ok d424_tl_ok
private def d430 : DesubTree := (DL 0)
private theorem d430_ok : checkDesubTree certSigmaS10Tbl st_3064 (A0.setS 0 0) d430 = true := rfl
private def d424_l0 : List DesubTree := d430 :: d424_l1
private theorem d424_l0_ok : checkDesubChildren certSigmaS10Tbl st_3064 A0 0 T 0 d424_l0 = true := checkDesubChildren_cons_of d430_ok d424_l1_ok
private def d424 : DesubTree := BS 0 d424_l0
private theorem d424_ok : checkDesubTree certSigmaS10Tbl st_3064 A0 d424 = true := checkDesubTree_branchS_of rfl d424_l0_ok
private theorem st_3064_ok : ∃ st mv, certSigmaS10Tbl.get 3064 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3064) (mv := MD d424) rfl (checkSigmaMove_desub_of rfl d424_ok)

private def st_3065 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d431_tl : List DesubTree := [(DL 0)]
private theorem d431_tl_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 10 d431_tl = true := rfl
private def d432_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d432_tl_ok : checkDesubChildren certSigmaS10Tbl st_3065 (A0.setS 0 9) 2 F 4 d432_tl = true := rfl
private def d433_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d433_tl_ok : checkDesubChildren certSigmaS10Tbl st_3065 ((A0.setS 0 9).setP 2 3) 1 T 0 d433_tl = true := rfl
private def d433 : DesubTree := BS 1 d433_tl
private theorem d433_ok : checkDesubTree certSigmaS10Tbl st_3065 ((A0.setS 0 9).setP 2 3) d433 = true := checkDesubTree_branchS_of rfl d433_tl_ok
private def d432_l3 : List DesubTree := d433 :: d432_tl
private theorem d432_l3_ok : checkDesubChildren certSigmaS10Tbl st_3065 (A0.setS 0 9) 2 F 3 d432_l3 = true := checkDesubChildren_cons_of d433_ok d432_tl_ok
private def d434 : DesubTree := (DG 3 1)
private theorem d434_ok : checkDesubTree certSigmaS10Tbl st_3065 ((A0.setS 0 9).setP 2 2) d434 = true := rfl
private def d432_l2 : List DesubTree := d434 :: d432_l3
private theorem d432_l2_ok : checkDesubChildren certSigmaS10Tbl st_3065 (A0.setS 0 9) 2 F 2 d432_l2 = true := checkDesubChildren_cons_of d434_ok d432_l3_ok
private def d435 : DesubTree := (DG 3 1)
private theorem d435_ok : checkDesubTree certSigmaS10Tbl st_3065 ((A0.setS 0 9).setP 2 1) d435 = true := rfl
private def d432_l1 : List DesubTree := d435 :: d432_l2
private theorem d432_l1_ok : checkDesubChildren certSigmaS10Tbl st_3065 (A0.setS 0 9) 2 F 1 d432_l1 = true := checkDesubChildren_cons_of d435_ok d432_l2_ok
private def d436 : DesubTree := (DG 3 1)
private theorem d436_ok : checkDesubTree certSigmaS10Tbl st_3065 ((A0.setS 0 9).setP 2 0) d436 = true := rfl
private def d432_l0 : List DesubTree := d436 :: d432_l1
private theorem d432_l0_ok : checkDesubChildren certSigmaS10Tbl st_3065 (A0.setS 0 9) 2 F 0 d432_l0 = true := checkDesubChildren_cons_of d436_ok d432_l1_ok
private def d432 : DesubTree := BP 2 d432_l0
private theorem d432_ok : checkDesubTree certSigmaS10Tbl st_3065 (A0.setS 0 9) d432 = true := checkDesubTree_branchP_of rfl d432_l0_ok
private def d431_l9 : List DesubTree := d432 :: d431_tl
private theorem d431_l9_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 9 d431_l9 = true := checkDesubChildren_cons_of d432_ok d431_tl_ok
private def d437 : DesubTree := (DL 0)
private theorem d437_ok : checkDesubTree certSigmaS10Tbl st_3065 (A0.setS 0 8) d437 = true := rfl
private def d431_l8 : List DesubTree := d437 :: d431_l9
private theorem d431_l8_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 8 d431_l8 = true := checkDesubChildren_cons_of d437_ok d431_l9_ok
private def d438 : DesubTree := (DL 0)
private theorem d438_ok : checkDesubTree certSigmaS10Tbl st_3065 (A0.setS 0 7) d438 = true := rfl
private def d431_l7 : List DesubTree := d438 :: d431_l8
private theorem d431_l7_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 7 d431_l7 = true := checkDesubChildren_cons_of d438_ok d431_l8_ok
private def d439 : DesubTree := (DL 0)
private theorem d439_ok : checkDesubTree certSigmaS10Tbl st_3065 (A0.setS 0 6) d439 = true := rfl
private def d431_l6 : List DesubTree := d439 :: d431_l7
private theorem d431_l6_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 6 d431_l6 = true := checkDesubChildren_cons_of d439_ok d431_l7_ok
private def d440 : DesubTree := (DL 0)
private theorem d440_ok : checkDesubTree certSigmaS10Tbl st_3065 (A0.setS 0 5) d440 = true := rfl
private def d431_l5 : List DesubTree := d440 :: d431_l6
private theorem d431_l5_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 5 d431_l5 = true := checkDesubChildren_cons_of d440_ok d431_l6_ok
private def d441 : DesubTree := (DL 0)
private theorem d441_ok : checkDesubTree certSigmaS10Tbl st_3065 (A0.setS 0 4) d441 = true := rfl
private def d431_l4 : List DesubTree := d441 :: d431_l5
private theorem d431_l4_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 4 d431_l4 = true := checkDesubChildren_cons_of d441_ok d431_l5_ok
private def d442 : DesubTree := (DL 0)
private theorem d442_ok : checkDesubTree certSigmaS10Tbl st_3065 (A0.setS 0 3) d442 = true := rfl
private def d431_l3 : List DesubTree := d442 :: d431_l4
private theorem d431_l3_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 3 d431_l3 = true := checkDesubChildren_cons_of d442_ok d431_l4_ok
private def d443 : DesubTree := (DL 0)
private theorem d443_ok : checkDesubTree certSigmaS10Tbl st_3065 (A0.setS 0 2) d443 = true := rfl
private def d431_l2 : List DesubTree := d443 :: d431_l3
private theorem d431_l2_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 2 d431_l2 = true := checkDesubChildren_cons_of d443_ok d431_l3_ok
private def d444 : DesubTree := (DL 0)
private theorem d444_ok : checkDesubTree certSigmaS10Tbl st_3065 (A0.setS 0 1) d444 = true := rfl
private def d431_l1 : List DesubTree := d444 :: d431_l2
private theorem d431_l1_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 1 d431_l1 = true := checkDesubChildren_cons_of d444_ok d431_l2_ok
private def d445 : DesubTree := (DL 0)
private theorem d445_ok : checkDesubTree certSigmaS10Tbl st_3065 (A0.setS 0 0) d445 = true := rfl
private def d431_l0 : List DesubTree := d445 :: d431_l1
private theorem d431_l0_ok : checkDesubChildren certSigmaS10Tbl st_3065 A0 0 T 0 d431_l0 = true := checkDesubChildren_cons_of d445_ok d431_l1_ok
private def d431 : DesubTree := BS 0 d431_l0
private theorem d431_ok : checkDesubTree certSigmaS10Tbl st_3065 A0 d431 = true := checkDesubTree_branchS_of rfl d431_l0_ok
private theorem st_3065_ok : ∃ st mv, certSigmaS10Tbl.get 3065 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3065) (mv := MD d431) rfl (checkSigmaMove_desub_of rfl d431_ok)

private def st_3066 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d446_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 748 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d446_tl_ok : checkDesubChildren certSigmaS10Tbl st_3066 A0 0 T 0 d446_tl = true := rfl
private def d446 : DesubTree := BS 0 d446_tl
private theorem d446_ok : checkDesubTree certSigmaS10Tbl st_3066 A0 d446 = true := checkDesubTree_branchS_of rfl d446_tl_ok
private theorem st_3066_ok : ∃ st mv, certSigmaS10Tbl.get 3066 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3066) (mv := MD d446) rfl (checkSigmaMove_desub_of rfl d446_ok)

private def st_3067 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d447_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 758 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d447_tl_ok : checkDesubChildren certSigmaS10Tbl st_3067 A0 0 T 0 d447_tl = true := rfl
private def d447 : DesubTree := BS 0 d447_tl
private theorem d447_ok : checkDesubTree certSigmaS10Tbl st_3067 A0 d447 = true := checkDesubTree_branchS_of rfl d447_tl_ok
private theorem st_3067_ok : ∃ st mv, certSigmaS10Tbl.get 3067 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3067) (mv := MD d447) rfl (checkSigmaMove_desub_of rfl d447_ok)

private def st_3068 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d448_tl : List DesubTree := [(DL 0)]
private theorem d448_tl_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 10 d448_tl = true := rfl
private def d449_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d449_tl_ok : checkDesubChildren certSigmaS10Tbl st_3068 (A0.setS 0 9) 2 F 4 d449_tl = true := rfl
private def d450_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3643 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d450_tl_ok : checkDesubChildren certSigmaS10Tbl st_3068 ((A0.setS 0 9).setP 2 3) 1 T 0 d450_tl = true := rfl
private def d450 : DesubTree := BS 1 d450_tl
private theorem d450_ok : checkDesubTree certSigmaS10Tbl st_3068 ((A0.setS 0 9).setP 2 3) d450 = true := checkDesubTree_branchS_of rfl d450_tl_ok
private def d449_l3 : List DesubTree := d450 :: d449_tl
private theorem d449_l3_ok : checkDesubChildren certSigmaS10Tbl st_3068 (A0.setS 0 9) 2 F 3 d449_l3 = true := checkDesubChildren_cons_of d450_ok d449_tl_ok
private def d451 : DesubTree := (DG 3 1)
private theorem d451_ok : checkDesubTree certSigmaS10Tbl st_3068 ((A0.setS 0 9).setP 2 2) d451 = true := rfl
private def d449_l2 : List DesubTree := d451 :: d449_l3
private theorem d449_l2_ok : checkDesubChildren certSigmaS10Tbl st_3068 (A0.setS 0 9) 2 F 2 d449_l2 = true := checkDesubChildren_cons_of d451_ok d449_l3_ok
private def d452 : DesubTree := (DG 3 1)
private theorem d452_ok : checkDesubTree certSigmaS10Tbl st_3068 ((A0.setS 0 9).setP 2 1) d452 = true := rfl
private def d449_l1 : List DesubTree := d452 :: d449_l2
private theorem d449_l1_ok : checkDesubChildren certSigmaS10Tbl st_3068 (A0.setS 0 9) 2 F 1 d449_l1 = true := checkDesubChildren_cons_of d452_ok d449_l2_ok
private def d453 : DesubTree := (DG 3 1)
private theorem d453_ok : checkDesubTree certSigmaS10Tbl st_3068 ((A0.setS 0 9).setP 2 0) d453 = true := rfl
private def d449_l0 : List DesubTree := d453 :: d449_l1
private theorem d449_l0_ok : checkDesubChildren certSigmaS10Tbl st_3068 (A0.setS 0 9) 2 F 0 d449_l0 = true := checkDesubChildren_cons_of d453_ok d449_l1_ok
private def d449 : DesubTree := BP 2 d449_l0
private theorem d449_ok : checkDesubTree certSigmaS10Tbl st_3068 (A0.setS 0 9) d449 = true := checkDesubTree_branchP_of rfl d449_l0_ok
private def d448_l9 : List DesubTree := d449 :: d448_tl
private theorem d448_l9_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 9 d448_l9 = true := checkDesubChildren_cons_of d449_ok d448_tl_ok
private def d454 : DesubTree := (DL 0)
private theorem d454_ok : checkDesubTree certSigmaS10Tbl st_3068 (A0.setS 0 8) d454 = true := rfl
private def d448_l8 : List DesubTree := d454 :: d448_l9
private theorem d448_l8_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 8 d448_l8 = true := checkDesubChildren_cons_of d454_ok d448_l9_ok
private def d455 : DesubTree := (DL 0)
private theorem d455_ok : checkDesubTree certSigmaS10Tbl st_3068 (A0.setS 0 7) d455 = true := rfl
private def d448_l7 : List DesubTree := d455 :: d448_l8
private theorem d448_l7_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 7 d448_l7 = true := checkDesubChildren_cons_of d455_ok d448_l8_ok
private def d456 : DesubTree := (DL 0)
private theorem d456_ok : checkDesubTree certSigmaS10Tbl st_3068 (A0.setS 0 6) d456 = true := rfl
private def d448_l6 : List DesubTree := d456 :: d448_l7
private theorem d448_l6_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 6 d448_l6 = true := checkDesubChildren_cons_of d456_ok d448_l7_ok
private def d457 : DesubTree := (DL 0)
private theorem d457_ok : checkDesubTree certSigmaS10Tbl st_3068 (A0.setS 0 5) d457 = true := rfl
private def d448_l5 : List DesubTree := d457 :: d448_l6
private theorem d448_l5_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 5 d448_l5 = true := checkDesubChildren_cons_of d457_ok d448_l6_ok
private def d458 : DesubTree := (DL 0)
private theorem d458_ok : checkDesubTree certSigmaS10Tbl st_3068 (A0.setS 0 4) d458 = true := rfl
private def d448_l4 : List DesubTree := d458 :: d448_l5
private theorem d448_l4_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 4 d448_l4 = true := checkDesubChildren_cons_of d458_ok d448_l5_ok
private def d459 : DesubTree := (DL 0)
private theorem d459_ok : checkDesubTree certSigmaS10Tbl st_3068 (A0.setS 0 3) d459 = true := rfl
private def d448_l3 : List DesubTree := d459 :: d448_l4
private theorem d448_l3_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 3 d448_l3 = true := checkDesubChildren_cons_of d459_ok d448_l4_ok
private def d460 : DesubTree := (DL 0)
private theorem d460_ok : checkDesubTree certSigmaS10Tbl st_3068 (A0.setS 0 2) d460 = true := rfl
private def d448_l2 : List DesubTree := d460 :: d448_l3
private theorem d448_l2_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 2 d448_l2 = true := checkDesubChildren_cons_of d460_ok d448_l3_ok
private def d461 : DesubTree := (DL 0)
private theorem d461_ok : checkDesubTree certSigmaS10Tbl st_3068 (A0.setS 0 1) d461 = true := rfl
private def d448_l1 : List DesubTree := d461 :: d448_l2
private theorem d448_l1_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 1 d448_l1 = true := checkDesubChildren_cons_of d461_ok d448_l2_ok
private def d462 : DesubTree := (DL 0)
private theorem d462_ok : checkDesubTree certSigmaS10Tbl st_3068 (A0.setS 0 0) d462 = true := rfl
private def d448_l0 : List DesubTree := d462 :: d448_l1
private theorem d448_l0_ok : checkDesubChildren certSigmaS10Tbl st_3068 A0 0 T 0 d448_l0 = true := checkDesubChildren_cons_of d462_ok d448_l1_ok
private def d448 : DesubTree := BS 0 d448_l0
private theorem d448_ok : checkDesubTree certSigmaS10Tbl st_3068 A0 d448 = true := checkDesubTree_branchS_of rfl d448_l0_ok
private theorem st_3068_ok : ∃ st mv, certSigmaS10Tbl.get 3068 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3068) (mv := MD d448) rfl (checkSigmaMove_desub_of rfl d448_ok)

private def st_3069 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d463_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3688 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d463_tl_ok : checkDesubChildren certSigmaS10Tbl st_3069 A0 0 T 0 d463_tl = true := rfl
private def d463 : DesubTree := BS 0 d463_tl
private theorem d463_ok : checkDesubTree certSigmaS10Tbl st_3069 A0 d463 = true := checkDesubTree_branchS_of rfl d463_tl_ok
private theorem st_3069_ok : ∃ st mv, certSigmaS10Tbl.get 3069 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3069) (mv := MD d463) rfl (checkSigmaMove_desub_of rfl d463_ok)

private def st_3070 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d464_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d464_tl_ok : checkDesubChildren certSigmaS10Tbl st_3070 A0 0 T 0 d464_tl = true := rfl
private def d464 : DesubTree := BS 0 d464_tl
private theorem d464_ok : checkDesubTree certSigmaS10Tbl st_3070 A0 d464 = true := checkDesubTree_branchS_of rfl d464_tl_ok
private theorem st_3070_ok : ∃ st mv, certSigmaS10Tbl.get 3070 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3070) (mv := MD d464) rfl (checkSigmaMove_desub_of rfl d464_ok)

private def st_3071 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d465_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d465_tl_ok : checkDesubChildren certSigmaS10Tbl st_3071 A0 0 T 2 d465_tl = true := rfl
private def d466_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d466_tl_ok : checkDesubChildren certSigmaS10Tbl st_3071 (A0.setS 0 1) 1 F 4 d466_tl = true := rfl
private def d467_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 706 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d467_tl_ok : checkDesubChildren certSigmaS10Tbl st_3071 ((A0.setS 0 1).setP 1 3) 2 T 0 d467_tl = true := rfl
private def d467 : DesubTree := BS 2 d467_tl
private theorem d467_ok : checkDesubTree certSigmaS10Tbl st_3071 ((A0.setS 0 1).setP 1 3) d467 = true := checkDesubTree_branchS_of rfl d467_tl_ok
private def d466_l3 : List DesubTree := d467 :: d466_tl
private theorem d466_l3_ok : checkDesubChildren certSigmaS10Tbl st_3071 (A0.setS 0 1) 1 F 3 d466_l3 = true := checkDesubChildren_cons_of d467_ok d466_tl_ok
private def d468 : DesubTree := (DG 2 1)
private theorem d468_ok : checkDesubTree certSigmaS10Tbl st_3071 ((A0.setS 0 1).setP 1 2) d468 = true := rfl
private def d466_l2 : List DesubTree := d468 :: d466_l3
private theorem d466_l2_ok : checkDesubChildren certSigmaS10Tbl st_3071 (A0.setS 0 1) 1 F 2 d466_l2 = true := checkDesubChildren_cons_of d468_ok d466_l3_ok
private def d469 : DesubTree := (DG 2 1)
private theorem d469_ok : checkDesubTree certSigmaS10Tbl st_3071 ((A0.setS 0 1).setP 1 1) d469 = true := rfl
private def d466_l1 : List DesubTree := d469 :: d466_l2
private theorem d466_l1_ok : checkDesubChildren certSigmaS10Tbl st_3071 (A0.setS 0 1) 1 F 1 d466_l1 = true := checkDesubChildren_cons_of d469_ok d466_l2_ok
private def d470 : DesubTree := (DG 2 1)
private theorem d470_ok : checkDesubTree certSigmaS10Tbl st_3071 ((A0.setS 0 1).setP 1 0) d470 = true := rfl
private def d466_l0 : List DesubTree := d470 :: d466_l1
private theorem d466_l0_ok : checkDesubChildren certSigmaS10Tbl st_3071 (A0.setS 0 1) 1 F 0 d466_l0 = true := checkDesubChildren_cons_of d470_ok d466_l1_ok
private def d466 : DesubTree := BP 1 d466_l0
private theorem d466_ok : checkDesubTree certSigmaS10Tbl st_3071 (A0.setS 0 1) d466 = true := checkDesubTree_branchP_of rfl d466_l0_ok
private def d465_l1 : List DesubTree := d466 :: d465_tl
private theorem d465_l1_ok : checkDesubChildren certSigmaS10Tbl st_3071 A0 0 T 1 d465_l1 = true := checkDesubChildren_cons_of d466_ok d465_tl_ok
private def d471 : DesubTree := (DL 0)
private theorem d471_ok : checkDesubTree certSigmaS10Tbl st_3071 (A0.setS 0 0) d471 = true := rfl
private def d465_l0 : List DesubTree := d471 :: d465_l1
private theorem d465_l0_ok : checkDesubChildren certSigmaS10Tbl st_3071 A0 0 T 0 d465_l0 = true := checkDesubChildren_cons_of d471_ok d465_l1_ok
private def d465 : DesubTree := BS 0 d465_l0
private theorem d465_ok : checkDesubTree certSigmaS10Tbl st_3071 A0 d465 = true := checkDesubTree_branchS_of rfl d465_l0_ok
private theorem st_3071_ok : ∃ st mv, certSigmaS10Tbl.get 3071 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3071) (mv := MD d465) rfl (checkSigmaMove_desub_of rfl d465_ok)

private def st_3072 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d472_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 752 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d472_tl_ok : checkDesubChildren certSigmaS10Tbl st_3072 A0 0 T 0 d472_tl = true := rfl
private def d472 : DesubTree := BS 0 d472_tl
private theorem d472_ok : checkDesubTree certSigmaS10Tbl st_3072 A0 d472 = true := checkDesubTree_branchS_of rfl d472_tl_ok
private theorem st_3072_ok : ∃ st mv, certSigmaS10Tbl.get 3072 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3072) (mv := MD d472) rfl (checkSigmaMove_desub_of rfl d472_ok)

private def st_3073 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d473_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 759 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d473_tl_ok : checkDesubChildren certSigmaS10Tbl st_3073 A0 0 T 0 d473_tl = true := rfl
private def d473 : DesubTree := BS 0 d473_tl
private theorem d473_ok : checkDesubTree certSigmaS10Tbl st_3073 A0 d473 = true := checkDesubTree_branchS_of rfl d473_tl_ok
private theorem st_3073_ok : ∃ st mv, certSigmaS10Tbl.get 3073 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3073) (mv := MD d473) rfl (checkSigmaMove_desub_of rfl d473_ok)

private def st_3074 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d474_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d474_tl_ok : checkDesubChildren certSigmaS10Tbl st_3074 A0 0 T 2 d474_tl = true := rfl
private def d475_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d475_tl_ok : checkDesubChildren certSigmaS10Tbl st_3074 (A0.setS 0 1) 1 F 4 d475_tl = true := rfl
private def d476_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3645 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d476_tl_ok : checkDesubChildren certSigmaS10Tbl st_3074 ((A0.setS 0 1).setP 1 3) 2 T 0 d476_tl = true := rfl
private def d476 : DesubTree := BS 2 d476_tl
private theorem d476_ok : checkDesubTree certSigmaS10Tbl st_3074 ((A0.setS 0 1).setP 1 3) d476 = true := checkDesubTree_branchS_of rfl d476_tl_ok
private def d475_l3 : List DesubTree := d476 :: d475_tl
private theorem d475_l3_ok : checkDesubChildren certSigmaS10Tbl st_3074 (A0.setS 0 1) 1 F 3 d475_l3 = true := checkDesubChildren_cons_of d476_ok d475_tl_ok
private def d477 : DesubTree := (DG 2 1)
private theorem d477_ok : checkDesubTree certSigmaS10Tbl st_3074 ((A0.setS 0 1).setP 1 2) d477 = true := rfl
private def d475_l2 : List DesubTree := d477 :: d475_l3
private theorem d475_l2_ok : checkDesubChildren certSigmaS10Tbl st_3074 (A0.setS 0 1) 1 F 2 d475_l2 = true := checkDesubChildren_cons_of d477_ok d475_l3_ok
private def d478 : DesubTree := (DG 2 1)
private theorem d478_ok : checkDesubTree certSigmaS10Tbl st_3074 ((A0.setS 0 1).setP 1 1) d478 = true := rfl
private def d475_l1 : List DesubTree := d478 :: d475_l2
private theorem d475_l1_ok : checkDesubChildren certSigmaS10Tbl st_3074 (A0.setS 0 1) 1 F 1 d475_l1 = true := checkDesubChildren_cons_of d478_ok d475_l2_ok
private def d479 : DesubTree := (DG 2 1)
private theorem d479_ok : checkDesubTree certSigmaS10Tbl st_3074 ((A0.setS 0 1).setP 1 0) d479 = true := rfl
private def d475_l0 : List DesubTree := d479 :: d475_l1
private theorem d475_l0_ok : checkDesubChildren certSigmaS10Tbl st_3074 (A0.setS 0 1) 1 F 0 d475_l0 = true := checkDesubChildren_cons_of d479_ok d475_l1_ok
private def d475 : DesubTree := BP 1 d475_l0
private theorem d475_ok : checkDesubTree certSigmaS10Tbl st_3074 (A0.setS 0 1) d475 = true := checkDesubTree_branchP_of rfl d475_l0_ok
private def d474_l1 : List DesubTree := d475 :: d474_tl
private theorem d474_l1_ok : checkDesubChildren certSigmaS10Tbl st_3074 A0 0 T 1 d474_l1 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d480 : DesubTree := (DL 0)
private theorem d480_ok : checkDesubTree certSigmaS10Tbl st_3074 (A0.setS 0 0) d480 = true := rfl
private def d474_l0 : List DesubTree := d480 :: d474_l1
private theorem d474_l0_ok : checkDesubChildren certSigmaS10Tbl st_3074 A0 0 T 0 d474_l0 = true := checkDesubChildren_cons_of d480_ok d474_l1_ok
private def d474 : DesubTree := BS 0 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS10Tbl st_3074 A0 d474 = true := checkDesubTree_branchS_of rfl d474_l0_ok
private theorem st_3074_ok : ∃ st mv, certSigmaS10Tbl.get 3074 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3074) (mv := MD d474) rfl (checkSigmaMove_desub_of rfl d474_ok)

private def st_3075 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d481_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3692 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d481_tl_ok : checkDesubChildren certSigmaS10Tbl st_3075 A0 0 T 0 d481_tl = true := rfl
private def d481 : DesubTree := BS 0 d481_tl
private theorem d481_ok : checkDesubTree certSigmaS10Tbl st_3075 A0 d481 = true := checkDesubTree_branchS_of rfl d481_tl_ok
private theorem st_3075_ok : ∃ st mv, certSigmaS10Tbl.get 3075 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3075) (mv := MD d481) rfl (checkSigmaMove_desub_of rfl d481_ok)

private def st_3076 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d482_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3674 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d482_tl_ok : checkDesubChildren certSigmaS10Tbl st_3076 A0 0 T 0 d482_tl = true := rfl
private def d482 : DesubTree := BS 0 d482_tl
private theorem d482_ok : checkDesubTree certSigmaS10Tbl st_3076 A0 d482 = true := checkDesubTree_branchS_of rfl d482_tl_ok
private theorem st_3076_ok : ∃ st mv, certSigmaS10Tbl.get 3076 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3076) (mv := MD d482) rfl (checkSigmaMove_desub_of rfl d482_ok)

private def st_3077 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d483_tl : List DesubTree := [(DL 0)]
private theorem d483_tl_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 10 d483_tl = true := rfl
private def d484_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d484_tl_ok : checkDesubChildren certSigmaS10Tbl st_3077 (A0.setS 0 9) 1 F 4 d484_tl = true := rfl
private def d485_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d485_tl_ok : checkDesubChildren certSigmaS10Tbl st_3077 ((A0.setS 0 9).setP 1 3) 2 T 0 d485_tl = true := rfl
private def d485 : DesubTree := BS 2 d485_tl
private theorem d485_ok : checkDesubTree certSigmaS10Tbl st_3077 ((A0.setS 0 9).setP 1 3) d485 = true := checkDesubTree_branchS_of rfl d485_tl_ok
private def d484_l3 : List DesubTree := d485 :: d484_tl
private theorem d484_l3_ok : checkDesubChildren certSigmaS10Tbl st_3077 (A0.setS 0 9) 1 F 3 d484_l3 = true := checkDesubChildren_cons_of d485_ok d484_tl_ok
private def d486 : DesubTree := (DG 2 1)
private theorem d486_ok : checkDesubTree certSigmaS10Tbl st_3077 ((A0.setS 0 9).setP 1 2) d486 = true := rfl
private def d484_l2 : List DesubTree := d486 :: d484_l3
private theorem d484_l2_ok : checkDesubChildren certSigmaS10Tbl st_3077 (A0.setS 0 9) 1 F 2 d484_l2 = true := checkDesubChildren_cons_of d486_ok d484_l3_ok
private def d487 : DesubTree := (DG 2 1)
private theorem d487_ok : checkDesubTree certSigmaS10Tbl st_3077 ((A0.setS 0 9).setP 1 1) d487 = true := rfl
private def d484_l1 : List DesubTree := d487 :: d484_l2
private theorem d484_l1_ok : checkDesubChildren certSigmaS10Tbl st_3077 (A0.setS 0 9) 1 F 1 d484_l1 = true := checkDesubChildren_cons_of d487_ok d484_l2_ok
private def d488 : DesubTree := (DG 2 1)
private theorem d488_ok : checkDesubTree certSigmaS10Tbl st_3077 ((A0.setS 0 9).setP 1 0) d488 = true := rfl
private def d484_l0 : List DesubTree := d488 :: d484_l1
private theorem d484_l0_ok : checkDesubChildren certSigmaS10Tbl st_3077 (A0.setS 0 9) 1 F 0 d484_l0 = true := checkDesubChildren_cons_of d488_ok d484_l1_ok
private def d484 : DesubTree := BP 1 d484_l0
private theorem d484_ok : checkDesubTree certSigmaS10Tbl st_3077 (A0.setS 0 9) d484 = true := checkDesubTree_branchP_of rfl d484_l0_ok
private def d483_l9 : List DesubTree := d484 :: d483_tl
private theorem d483_l9_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 9 d483_l9 = true := checkDesubChildren_cons_of d484_ok d483_tl_ok
private def d489 : DesubTree := (DL 0)
private theorem d489_ok : checkDesubTree certSigmaS10Tbl st_3077 (A0.setS 0 8) d489 = true := rfl
private def d483_l8 : List DesubTree := d489 :: d483_l9
private theorem d483_l8_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 8 d483_l8 = true := checkDesubChildren_cons_of d489_ok d483_l9_ok
private def d490 : DesubTree := (DL 0)
private theorem d490_ok : checkDesubTree certSigmaS10Tbl st_3077 (A0.setS 0 7) d490 = true := rfl
private def d483_l7 : List DesubTree := d490 :: d483_l8
private theorem d483_l7_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 7 d483_l7 = true := checkDesubChildren_cons_of d490_ok d483_l8_ok
private def d491 : DesubTree := (DL 0)
private theorem d491_ok : checkDesubTree certSigmaS10Tbl st_3077 (A0.setS 0 6) d491 = true := rfl
private def d483_l6 : List DesubTree := d491 :: d483_l7
private theorem d483_l6_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 6 d483_l6 = true := checkDesubChildren_cons_of d491_ok d483_l7_ok
private def d492 : DesubTree := (DL 0)
private theorem d492_ok : checkDesubTree certSigmaS10Tbl st_3077 (A0.setS 0 5) d492 = true := rfl
private def d483_l5 : List DesubTree := d492 :: d483_l6
private theorem d483_l5_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 5 d483_l5 = true := checkDesubChildren_cons_of d492_ok d483_l6_ok
private def d493 : DesubTree := (DL 0)
private theorem d493_ok : checkDesubTree certSigmaS10Tbl st_3077 (A0.setS 0 4) d493 = true := rfl
private def d483_l4 : List DesubTree := d493 :: d483_l5
private theorem d483_l4_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 4 d483_l4 = true := checkDesubChildren_cons_of d493_ok d483_l5_ok
private def d494 : DesubTree := (DL 0)
private theorem d494_ok : checkDesubTree certSigmaS10Tbl st_3077 (A0.setS 0 3) d494 = true := rfl
private def d483_l3 : List DesubTree := d494 :: d483_l4
private theorem d483_l3_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 3 d483_l3 = true := checkDesubChildren_cons_of d494_ok d483_l4_ok
private def d495 : DesubTree := (DL 0)
private theorem d495_ok : checkDesubTree certSigmaS10Tbl st_3077 (A0.setS 0 2) d495 = true := rfl
private def d483_l2 : List DesubTree := d495 :: d483_l3
private theorem d483_l2_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 2 d483_l2 = true := checkDesubChildren_cons_of d495_ok d483_l3_ok
private def d496 : DesubTree := (DL 0)
private theorem d496_ok : checkDesubTree certSigmaS10Tbl st_3077 (A0.setS 0 1) d496 = true := rfl
private def d483_l1 : List DesubTree := d496 :: d483_l2
private theorem d483_l1_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 1 d483_l1 = true := checkDesubChildren_cons_of d496_ok d483_l2_ok
private def d497 : DesubTree := (DL 0)
private theorem d497_ok : checkDesubTree certSigmaS10Tbl st_3077 (A0.setS 0 0) d497 = true := rfl
private def d483_l0 : List DesubTree := d497 :: d483_l1
private theorem d483_l0_ok : checkDesubChildren certSigmaS10Tbl st_3077 A0 0 T 0 d483_l0 = true := checkDesubChildren_cons_of d497_ok d483_l1_ok
private def d483 : DesubTree := BS 0 d483_l0
private theorem d483_ok : checkDesubTree certSigmaS10Tbl st_3077 A0 d483 = true := checkDesubTree_branchS_of rfl d483_l0_ok
private theorem st_3077_ok : ∃ st mv, certSigmaS10Tbl.get 3077 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3077) (mv := MD d483) rfl (checkSigmaMove_desub_of rfl d483_ok)

private def st_3078 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d498_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 756 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d498_tl_ok : checkDesubChildren certSigmaS10Tbl st_3078 A0 0 T 0 d498_tl = true := rfl
private def d498 : DesubTree := BS 0 d498_tl
private theorem d498_ok : checkDesubTree certSigmaS10Tbl st_3078 A0 d498 = true := checkDesubTree_branchS_of rfl d498_tl_ok
private theorem st_3078_ok : ∃ st mv, certSigmaS10Tbl.get 3078 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3078) (mv := MD d498) rfl (checkSigmaMove_desub_of rfl d498_ok)

private def st_3079 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d499_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 760 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d499_tl_ok : checkDesubChildren certSigmaS10Tbl st_3079 A0 0 T 0 d499_tl = true := rfl
private def d499 : DesubTree := BS 0 d499_tl
private theorem d499_ok : checkDesubTree certSigmaS10Tbl st_3079 A0 d499 = true := checkDesubTree_branchS_of rfl d499_tl_ok
private theorem st_3079_ok : ∃ st mv, certSigmaS10Tbl.get 3079 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3079) (mv := MD d499) rfl (checkSigmaMove_desub_of rfl d499_ok)

private def st_3080 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d500_tl : List DesubTree := [(DL 0)]
private theorem d500_tl_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 10 d500_tl = true := rfl
private def d501_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d501_tl_ok : checkDesubChildren certSigmaS10Tbl st_3080 (A0.setS 0 9) 1 F 4 d501_tl = true := rfl
private def d502_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 952 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d502_tl_ok : checkDesubChildren certSigmaS10Tbl st_3080 ((A0.setS 0 9).setP 1 3) 2 T 0 d502_tl = true := rfl
private def d502 : DesubTree := BS 2 d502_tl
private theorem d502_ok : checkDesubTree certSigmaS10Tbl st_3080 ((A0.setS 0 9).setP 1 3) d502 = true := checkDesubTree_branchS_of rfl d502_tl_ok
private def d501_l3 : List DesubTree := d502 :: d501_tl
private theorem d501_l3_ok : checkDesubChildren certSigmaS10Tbl st_3080 (A0.setS 0 9) 1 F 3 d501_l3 = true := checkDesubChildren_cons_of d502_ok d501_tl_ok
private def d503 : DesubTree := (DG 2 1)
private theorem d503_ok : checkDesubTree certSigmaS10Tbl st_3080 ((A0.setS 0 9).setP 1 2) d503 = true := rfl
private def d501_l2 : List DesubTree := d503 :: d501_l3
private theorem d501_l2_ok : checkDesubChildren certSigmaS10Tbl st_3080 (A0.setS 0 9) 1 F 2 d501_l2 = true := checkDesubChildren_cons_of d503_ok d501_l3_ok
private def d504 : DesubTree := (DG 2 1)
private theorem d504_ok : checkDesubTree certSigmaS10Tbl st_3080 ((A0.setS 0 9).setP 1 1) d504 = true := rfl
private def d501_l1 : List DesubTree := d504 :: d501_l2
private theorem d501_l1_ok : checkDesubChildren certSigmaS10Tbl st_3080 (A0.setS 0 9) 1 F 1 d501_l1 = true := checkDesubChildren_cons_of d504_ok d501_l2_ok
private def d505 : DesubTree := (DG 2 1)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl st_3080 ((A0.setS 0 9).setP 1 0) d505 = true := rfl
private def d501_l0 : List DesubTree := d505 :: d501_l1
private theorem d501_l0_ok : checkDesubChildren certSigmaS10Tbl st_3080 (A0.setS 0 9) 1 F 0 d501_l0 = true := checkDesubChildren_cons_of d505_ok d501_l1_ok
private def d501 : DesubTree := BP 1 d501_l0
private theorem d501_ok : checkDesubTree certSigmaS10Tbl st_3080 (A0.setS 0 9) d501 = true := checkDesubTree_branchP_of rfl d501_l0_ok
private def d500_l9 : List DesubTree := d501 :: d500_tl
private theorem d500_l9_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 9 d500_l9 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d506 : DesubTree := (DL 0)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl st_3080 (A0.setS 0 8) d506 = true := rfl
private def d500_l8 : List DesubTree := d506 :: d500_l9
private theorem d500_l8_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 8 d500_l8 = true := checkDesubChildren_cons_of d506_ok d500_l9_ok
private def d507 : DesubTree := (DL 0)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl st_3080 (A0.setS 0 7) d507 = true := rfl
private def d500_l7 : List DesubTree := d507 :: d500_l8
private theorem d500_l7_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 7 d500_l7 = true := checkDesubChildren_cons_of d507_ok d500_l8_ok
private def d508 : DesubTree := (DL 0)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl st_3080 (A0.setS 0 6) d508 = true := rfl
private def d500_l6 : List DesubTree := d508 :: d500_l7
private theorem d500_l6_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 6 d500_l6 = true := checkDesubChildren_cons_of d508_ok d500_l7_ok
private def d509 : DesubTree := (DL 0)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl st_3080 (A0.setS 0 5) d509 = true := rfl
private def d500_l5 : List DesubTree := d509 :: d500_l6
private theorem d500_l5_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 5 d500_l5 = true := checkDesubChildren_cons_of d509_ok d500_l6_ok
private def d510 : DesubTree := (DL 0)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl st_3080 (A0.setS 0 4) d510 = true := rfl
private def d500_l4 : List DesubTree := d510 :: d500_l5
private theorem d500_l4_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 4 d500_l4 = true := checkDesubChildren_cons_of d510_ok d500_l5_ok
private def d511 : DesubTree := (DL 0)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl st_3080 (A0.setS 0 3) d511 = true := rfl
private def d500_l3 : List DesubTree := d511 :: d500_l4
private theorem d500_l3_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 3 d500_l3 = true := checkDesubChildren_cons_of d511_ok d500_l4_ok
private def d512 : DesubTree := (DL 0)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl st_3080 (A0.setS 0 2) d512 = true := rfl
private def d500_l2 : List DesubTree := d512 :: d500_l3
private theorem d500_l2_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 2 d500_l2 = true := checkDesubChildren_cons_of d512_ok d500_l3_ok
private def d513 : DesubTree := (DL 0)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl st_3080 (A0.setS 0 1) d513 = true := rfl
private def d500_l1 : List DesubTree := d513 :: d500_l2
private theorem d500_l1_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 1 d500_l1 = true := checkDesubChildren_cons_of d513_ok d500_l2_ok
private def d514 : DesubTree := (DL 0)
private theorem d514_ok : checkDesubTree certSigmaS10Tbl st_3080 (A0.setS 0 0) d514 = true := rfl
private def d500_l0 : List DesubTree := d514 :: d500_l1
private theorem d500_l0_ok : checkDesubChildren certSigmaS10Tbl st_3080 A0 0 T 0 d500_l0 = true := checkDesubChildren_cons_of d514_ok d500_l1_ok
private def d500 : DesubTree := BS 0 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS10Tbl st_3080 A0 d500 = true := checkDesubTree_branchS_of rfl d500_l0_ok
private theorem st_3080_ok : ∃ st mv, certSigmaS10Tbl.get 3080 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3080) (mv := MD d500) rfl (checkSigmaMove_desub_of rfl d500_ok)

private def st_3081 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d515_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1439 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d515_tl_ok : checkDesubChildren certSigmaS10Tbl st_3081 A0 0 T 0 d515_tl = true := rfl
private def d515 : DesubTree := BS 0 d515_tl
private theorem d515_ok : checkDesubTree certSigmaS10Tbl st_3081 A0 d515 = true := checkDesubTree_branchS_of rfl d515_tl_ok
private theorem st_3081_ok : ∃ st mv, certSigmaS10Tbl.get 3081 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3081) (mv := MD d515) rfl (checkSigmaMove_desub_of rfl d515_ok)

private def st_3082 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d516_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3680 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d516_tl_ok : checkDesubChildren certSigmaS10Tbl st_3082 A0 0 T 0 d516_tl = true := rfl
private def d516 : DesubTree := BS 0 d516_tl
private theorem d516_ok : checkDesubTree certSigmaS10Tbl st_3082 A0 d516 = true := checkDesubTree_branchS_of rfl d516_tl_ok
private theorem st_3082_ok : ∃ st mv, certSigmaS10Tbl.get 3082 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3082) (mv := MD d516) rfl (checkSigmaMove_desub_of rfl d516_ok)

private def st_3083 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d517_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3703 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d517_tl_ok : checkDesubChildren certSigmaS10Tbl st_3083 A0 0 T 0 d517_tl = true := rfl
private def d517 : DesubTree := BS 0 d517_tl
private theorem d517_ok : checkDesubTree certSigmaS10Tbl st_3083 A0 d517 = true := checkDesubTree_branchS_of rfl d517_tl_ok
private theorem st_3083_ok : ∃ st mv, certSigmaS10Tbl.get 3083 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3083) (mv := MD d517) rfl (checkSigmaMove_desub_of rfl d517_ok)

private def sl8 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3698 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 3084 sl8 = true := rfl

private def st_3085 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 15)
private def d518_tl : List DesubTree := [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 4),(DL 4),(DL 4)]
private theorem d518_tl_ok : checkDesubChildren certSigmaS10Tbl st_3085 A0 2 T 6 d518_tl = true := rfl
private def d519 : DesubTree := (DL 4)
private theorem d519_ok : checkDesubTree certSigmaS10Tbl st_3085 (A0.setS 2 5) d519 = true := rfl
private def d518_l5 : List DesubTree := d519 :: d518_tl
private theorem d518_l5_ok : checkDesubChildren certSigmaS10Tbl st_3085 A0 2 T 5 d518_l5 = true := checkDesubChildren_cons_of d519_ok d518_tl_ok
private def d520 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d520_ok : checkDesubTree certSigmaS10Tbl st_3085 (A0.setS 2 4) d520 = true := rfl
private def d518_l4 : List DesubTree := d520 :: d518_l5
private theorem d518_l4_ok : checkDesubChildren certSigmaS10Tbl st_3085 A0 2 T 4 d518_l4 = true := checkDesubChildren_cons_of d520_ok d518_l5_ok
private def d521 : DesubTree := (DL 4)
private theorem d521_ok : checkDesubTree certSigmaS10Tbl st_3085 (A0.setS 2 3) d521 = true := rfl
private def d518_l3 : List DesubTree := d521 :: d518_l4
private theorem d518_l3_ok : checkDesubChildren certSigmaS10Tbl st_3085 A0 2 T 3 d518_l3 = true := checkDesubChildren_cons_of d521_ok d518_l4_ok
private def d522 : DesubTree := (DL 4)
private theorem d522_ok : checkDesubTree certSigmaS10Tbl st_3085 (A0.setS 2 2) d522 = true := rfl
private def d518_l2 : List DesubTree := d522 :: d518_l3
private theorem d518_l2_ok : checkDesubChildren certSigmaS10Tbl st_3085 A0 2 T 2 d518_l2 = true := checkDesubChildren_cons_of d522_ok d518_l3_ok
private def d523_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d523_tl_ok : checkDesubChildren certSigmaS10Tbl st_3085 (A0.setS 2 1) 0 F 4 d523_tl = true := rfl
private def d524_tl : List DesubTree := [(DG 0 0)]
private theorem d524_tl_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 10 d524_tl = true := rfl
private def d525_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d525_tl_ok : checkDesubChildren certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 9) 3 F 4 d525_tl = true := rfl
private def d526_tl : List DesubTree := [(DG 7 1),(BP 1 [(DG 3 0),(DG 3 0),(DG 3 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DN (SW 667 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DL 7),(DL 7),(DG 7 1),(DL 7),(DG 7 1),(DG 7 1),(DL 7),(DL 7),(DL 7)]
private theorem d526_tl_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 3 3) 3 T 0 d526_tl = true := rfl
private def d526 : DesubTree := BS 3 d526_tl
private theorem d526_ok : checkDesubTree certSigmaS10Tbl st_3085 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 3 3) d526 = true := checkDesubTree_branchS_of rfl d526_tl_ok
private def d525_l3 : List DesubTree := d526 :: d525_tl
private theorem d525_l3_ok : checkDesubChildren certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 9) 3 F 3 d525_l3 = true := checkDesubChildren_cons_of d526_ok d525_tl_ok
private def d527 : DesubTree := (DG 3 1)
private theorem d527_ok : checkDesubTree certSigmaS10Tbl st_3085 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 3 2) d527 = true := rfl
private def d525_l2 : List DesubTree := d527 :: d525_l3
private theorem d525_l2_ok : checkDesubChildren certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 9) 3 F 2 d525_l2 = true := checkDesubChildren_cons_of d527_ok d525_l3_ok
private def d528 : DesubTree := (DG 3 1)
private theorem d528_ok : checkDesubTree certSigmaS10Tbl st_3085 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 3 1) d528 = true := rfl
private def d525_l1 : List DesubTree := d528 :: d525_l2
private theorem d525_l1_ok : checkDesubChildren certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 9) 3 F 1 d525_l1 = true := checkDesubChildren_cons_of d528_ok d525_l2_ok
private def d529 : DesubTree := (DG 3 1)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl st_3085 ((((A0.setS 2 1).setP 0 3).setS 1 9).setP 3 0) d529 = true := rfl
private def d525_l0 : List DesubTree := d529 :: d525_l1
private theorem d525_l0_ok : checkDesubChildren certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 9) 3 F 0 d525_l0 = true := checkDesubChildren_cons_of d529_ok d525_l1_ok
private def d525 : DesubTree := BP 3 d525_l0
private theorem d525_ok : checkDesubTree certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 9) d525 = true := checkDesubTree_branchP_of rfl d525_l0_ok
private def d524_l9 : List DesubTree := d525 :: d524_tl
private theorem d524_l9_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 9 d524_l9 = true := checkDesubChildren_cons_of d525_ok d524_tl_ok
private def d530 : DesubTree := (DG 0 0)
private theorem d530_ok : checkDesubTree certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 8) d530 = true := rfl
private def d524_l8 : List DesubTree := d530 :: d524_l9
private theorem d524_l8_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 8 d524_l8 = true := checkDesubChildren_cons_of d530_ok d524_l9_ok
private def d531 : DesubTree := (DG 0 0)
private theorem d531_ok : checkDesubTree certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 7) d531 = true := rfl
private def d524_l7 : List DesubTree := d531 :: d524_l8
private theorem d524_l7_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 7 d524_l7 = true := checkDesubChildren_cons_of d531_ok d524_l8_ok
private def d532 : DesubTree := (DG 0 0)
private theorem d532_ok : checkDesubTree certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 6) d532 = true := rfl
private def d524_l6 : List DesubTree := d532 :: d524_l7
private theorem d524_l6_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 6 d524_l6 = true := checkDesubChildren_cons_of d532_ok d524_l7_ok
private def d533 : DesubTree := (DG 0 0)
private theorem d533_ok : checkDesubTree certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 5) d533 = true := rfl
private def d524_l5 : List DesubTree := d533 :: d524_l6
private theorem d524_l5_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 5 d524_l5 = true := checkDesubChildren_cons_of d533_ok d524_l6_ok
private def d534 : DesubTree := (DG 0 0)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 4) d534 = true := rfl
private def d524_l4 : List DesubTree := d534 :: d524_l5
private theorem d524_l4_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 4 d524_l4 = true := checkDesubChildren_cons_of d534_ok d524_l5_ok
private def d535 : DesubTree := (DG 0 0)
private theorem d535_ok : checkDesubTree certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 3) d535 = true := rfl
private def d524_l3 : List DesubTree := d535 :: d524_l4
private theorem d524_l3_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 3 d524_l3 = true := checkDesubChildren_cons_of d535_ok d524_l4_ok
private def d536 : DesubTree := (DG 0 0)
private theorem d536_ok : checkDesubTree certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 2) d536 = true := rfl
private def d524_l2 : List DesubTree := d536 :: d524_l3
private theorem d524_l2_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 2 d524_l2 = true := checkDesubChildren_cons_of d536_ok d524_l3_ok
private def d537 : DesubTree := (DG 0 0)
private theorem d537_ok : checkDesubTree certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 1) d537 = true := rfl
private def d524_l1 : List DesubTree := d537 :: d524_l2
private theorem d524_l1_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 1 d524_l1 = true := checkDesubChildren_cons_of d537_ok d524_l2_ok
private def d538 : DesubTree := (DG 0 0)
private theorem d538_ok : checkDesubTree certSigmaS10Tbl st_3085 (((A0.setS 2 1).setP 0 3).setS 1 0) d538 = true := rfl
private def d524_l0 : List DesubTree := d538 :: d524_l1
private theorem d524_l0_ok : checkDesubChildren certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) 1 T 0 d524_l0 = true := checkDesubChildren_cons_of d538_ok d524_l1_ok
private def d524 : DesubTree := BS 1 d524_l0
private theorem d524_ok : checkDesubTree certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 3) d524 = true := checkDesubTree_branchS_of rfl d524_l0_ok
private def d523_l3 : List DesubTree := d524 :: d523_tl
private theorem d523_l3_ok : checkDesubChildren certSigmaS10Tbl st_3085 (A0.setS 2 1) 0 F 3 d523_l3 = true := checkDesubChildren_cons_of d524_ok d523_tl_ok
private def d539 : DesubTree := (DG 1 0)
private theorem d539_ok : checkDesubTree certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 2) d539 = true := rfl
private def d523_l2 : List DesubTree := d539 :: d523_l3
private theorem d523_l2_ok : checkDesubChildren certSigmaS10Tbl st_3085 (A0.setS 2 1) 0 F 2 d523_l2 = true := checkDesubChildren_cons_of d539_ok d523_l3_ok
private def d540 : DesubTree := (DG 1 0)
private theorem d540_ok : checkDesubTree certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 1) d540 = true := rfl
private def d523_l1 : List DesubTree := d540 :: d523_l2
private theorem d523_l1_ok : checkDesubChildren certSigmaS10Tbl st_3085 (A0.setS 2 1) 0 F 1 d523_l1 = true := checkDesubChildren_cons_of d540_ok d523_l2_ok
private def d541 : DesubTree := (DG 1 0)
private theorem d541_ok : checkDesubTree certSigmaS10Tbl st_3085 ((A0.setS 2 1).setP 0 0) d541 = true := rfl
private def d523_l0 : List DesubTree := d541 :: d523_l1
private theorem d523_l0_ok : checkDesubChildren certSigmaS10Tbl st_3085 (A0.setS 2 1) 0 F 0 d523_l0 = true := checkDesubChildren_cons_of d541_ok d523_l1_ok
private def d523 : DesubTree := BP 0 d523_l0
private theorem d523_ok : checkDesubTree certSigmaS10Tbl st_3085 (A0.setS 2 1) d523 = true := checkDesubTree_branchP_of rfl d523_l0_ok
private def d518_l1 : List DesubTree := d523 :: d518_l2
private theorem d518_l1_ok : checkDesubChildren certSigmaS10Tbl st_3085 A0 2 T 1 d518_l1 = true := checkDesubChildren_cons_of d523_ok d518_l2_ok
private def d542 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d542_ok : checkDesubTree certSigmaS10Tbl st_3085 (A0.setS 2 0) d542 = true := rfl
private def d518_l0 : List DesubTree := d542 :: d518_l1
private theorem d518_l0_ok : checkDesubChildren certSigmaS10Tbl st_3085 A0 2 T 0 d518_l0 = true := checkDesubChildren_cons_of d542_ok d518_l1_ok
private def d518 : DesubTree := BS 2 d518_l0
private theorem d518_ok : checkDesubTree certSigmaS10Tbl st_3085 A0 d518 = true := checkDesubTree_branchS_of rfl d518_l0_ok
private theorem st_3085_ok : ∃ st mv, certSigmaS10Tbl.get 3085 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3085) (mv := MD d518) rfl (checkSigmaMove_desub_of rfl d518_ok)

private def st_3086 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d543_tl : List DesubTree := [(DL 0)]
private theorem d543_tl_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 10 d543_tl = true := rfl
private def d544_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d544_tl_ok : checkDesubChildren certSigmaS10Tbl st_3086 (A0.setS 0 9) 1 F 4 d544_tl = true := rfl
private def d545_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 3627 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d545_tl_ok : checkDesubChildren certSigmaS10Tbl st_3086 ((A0.setS 0 9).setP 1 3) 2 T 0 d545_tl = true := rfl
private def d545 : DesubTree := BS 2 d545_tl
private theorem d545_ok : checkDesubTree certSigmaS10Tbl st_3086 ((A0.setS 0 9).setP 1 3) d545 = true := checkDesubTree_branchS_of rfl d545_tl_ok
private def d544_l3 : List DesubTree := d545 :: d544_tl
private theorem d544_l3_ok : checkDesubChildren certSigmaS10Tbl st_3086 (A0.setS 0 9) 1 F 3 d544_l3 = true := checkDesubChildren_cons_of d545_ok d544_tl_ok
private def d546 : DesubTree := (DG 2 1)
private theorem d546_ok : checkDesubTree certSigmaS10Tbl st_3086 ((A0.setS 0 9).setP 1 2) d546 = true := rfl
private def d544_l2 : List DesubTree := d546 :: d544_l3
private theorem d544_l2_ok : checkDesubChildren certSigmaS10Tbl st_3086 (A0.setS 0 9) 1 F 2 d544_l2 = true := checkDesubChildren_cons_of d546_ok d544_l3_ok
private def d547 : DesubTree := (DG 2 1)
private theorem d547_ok : checkDesubTree certSigmaS10Tbl st_3086 ((A0.setS 0 9).setP 1 1) d547 = true := rfl
private def d544_l1 : List DesubTree := d547 :: d544_l2
private theorem d544_l1_ok : checkDesubChildren certSigmaS10Tbl st_3086 (A0.setS 0 9) 1 F 1 d544_l1 = true := checkDesubChildren_cons_of d547_ok d544_l2_ok
private def d548 : DesubTree := (DG 2 1)
private theorem d548_ok : checkDesubTree certSigmaS10Tbl st_3086 ((A0.setS 0 9).setP 1 0) d548 = true := rfl
private def d544_l0 : List DesubTree := d548 :: d544_l1
private theorem d544_l0_ok : checkDesubChildren certSigmaS10Tbl st_3086 (A0.setS 0 9) 1 F 0 d544_l0 = true := checkDesubChildren_cons_of d548_ok d544_l1_ok
private def d544 : DesubTree := BP 1 d544_l0
private theorem d544_ok : checkDesubTree certSigmaS10Tbl st_3086 (A0.setS 0 9) d544 = true := checkDesubTree_branchP_of rfl d544_l0_ok
private def d543_l9 : List DesubTree := d544 :: d543_tl
private theorem d543_l9_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 9 d543_l9 = true := checkDesubChildren_cons_of d544_ok d543_tl_ok
private def d549 : DesubTree := (DL 0)
private theorem d549_ok : checkDesubTree certSigmaS10Tbl st_3086 (A0.setS 0 8) d549 = true := rfl
private def d543_l8 : List DesubTree := d549 :: d543_l9
private theorem d543_l8_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 8 d543_l8 = true := checkDesubChildren_cons_of d549_ok d543_l9_ok
private def d550 : DesubTree := (DL 0)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl st_3086 (A0.setS 0 7) d550 = true := rfl
private def d543_l7 : List DesubTree := d550 :: d543_l8
private theorem d543_l7_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 7 d543_l7 = true := checkDesubChildren_cons_of d550_ok d543_l8_ok
private def d551 : DesubTree := (DL 0)
private theorem d551_ok : checkDesubTree certSigmaS10Tbl st_3086 (A0.setS 0 6) d551 = true := rfl
private def d543_l6 : List DesubTree := d551 :: d543_l7
private theorem d543_l6_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 6 d543_l6 = true := checkDesubChildren_cons_of d551_ok d543_l7_ok
private def d552 : DesubTree := (DL 0)
private theorem d552_ok : checkDesubTree certSigmaS10Tbl st_3086 (A0.setS 0 5) d552 = true := rfl
private def d543_l5 : List DesubTree := d552 :: d543_l6
private theorem d543_l5_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 5 d543_l5 = true := checkDesubChildren_cons_of d552_ok d543_l6_ok
private def d553 : DesubTree := (DL 0)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl st_3086 (A0.setS 0 4) d553 = true := rfl
private def d543_l4 : List DesubTree := d553 :: d543_l5
private theorem d543_l4_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 4 d543_l4 = true := checkDesubChildren_cons_of d553_ok d543_l5_ok
private def d554 : DesubTree := (DL 0)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl st_3086 (A0.setS 0 3) d554 = true := rfl
private def d543_l3 : List DesubTree := d554 :: d543_l4
private theorem d543_l3_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 3 d543_l3 = true := checkDesubChildren_cons_of d554_ok d543_l4_ok
private def d555 : DesubTree := (DL 0)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl st_3086 (A0.setS 0 2) d555 = true := rfl
private def d543_l2 : List DesubTree := d555 :: d543_l3
private theorem d543_l2_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 2 d543_l2 = true := checkDesubChildren_cons_of d555_ok d543_l3_ok
private def d556 : DesubTree := (DL 0)
private theorem d556_ok : checkDesubTree certSigmaS10Tbl st_3086 (A0.setS 0 1) d556 = true := rfl
private def d543_l1 : List DesubTree := d556 :: d543_l2
private theorem d543_l1_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 1 d543_l1 = true := checkDesubChildren_cons_of d556_ok d543_l2_ok
private def d557 : DesubTree := (DL 0)
private theorem d557_ok : checkDesubTree certSigmaS10Tbl st_3086 (A0.setS 0 0) d557 = true := rfl
private def d543_l0 : List DesubTree := d557 :: d543_l1
private theorem d543_l0_ok : checkDesubChildren certSigmaS10Tbl st_3086 A0 0 T 0 d543_l0 = true := checkDesubChildren_cons_of d557_ok d543_l1_ok
private def d543 : DesubTree := BS 0 d543_l0
private theorem d543_ok : checkDesubTree certSigmaS10Tbl st_3086 A0 d543 = true := checkDesubTree_branchS_of rfl d543_l0_ok
private theorem st_3086_ok : ∃ st mv, certSigmaS10Tbl.get 3086 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3086) (mv := MD d543) rfl (checkSigmaMove_desub_of rfl d543_ok)

private def st_3087 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d558_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DN (SW 1323 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d558_tl_ok : checkDesubChildren certSigmaS10Tbl st_3087 A0 0 T 0 d558_tl = true := rfl
private def d558 : DesubTree := BS 0 d558_tl
private theorem d558_ok : checkDesubTree certSigmaS10Tbl st_3087 A0 d558 = true := checkDesubTree_branchS_of rfl d558_tl_ok
private theorem st_3087_ok : ∃ st mv, certSigmaS10Tbl.get 3087 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3087) (mv := MD d558) rfl (checkSigmaMove_desub_of rfl d558_ok)

private def st_3088 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d559_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d559_tl_ok : checkDesubChildren certSigmaS10Tbl st_3088 A0 2 T 2 d559_tl = true := rfl
private def d560_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d560_tl_ok : checkDesubChildren certSigmaS10Tbl st_3088 (A0.setS 2 1) 1 F 4 d560_tl = true := rfl
private def d561_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 691 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d561_tl_ok : checkDesubChildren certSigmaS10Tbl st_3088 ((A0.setS 2 1).setP 1 3) 0 T 0 d561_tl = true := rfl
private def d561 : DesubTree := BS 0 d561_tl
private theorem d561_ok : checkDesubTree certSigmaS10Tbl st_3088 ((A0.setS 2 1).setP 1 3) d561 = true := checkDesubTree_branchS_of rfl d561_tl_ok
private def d560_l3 : List DesubTree := d561 :: d560_tl
private theorem d560_l3_ok : checkDesubChildren certSigmaS10Tbl st_3088 (A0.setS 2 1) 1 F 3 d560_l3 = true := checkDesubChildren_cons_of d561_ok d560_tl_ok
private def d562 : DesubTree := (DG 5 0)
private theorem d562_ok : checkDesubTree certSigmaS10Tbl st_3088 ((A0.setS 2 1).setP 1 2) d562 = true := rfl
private def d560_l2 : List DesubTree := d562 :: d560_l3
private theorem d560_l2_ok : checkDesubChildren certSigmaS10Tbl st_3088 (A0.setS 2 1) 1 F 2 d560_l2 = true := checkDesubChildren_cons_of d562_ok d560_l3_ok
private def d563 : DesubTree := (DG 5 0)
private theorem d563_ok : checkDesubTree certSigmaS10Tbl st_3088 ((A0.setS 2 1).setP 1 1) d563 = true := rfl
private def d560_l1 : List DesubTree := d563 :: d560_l2
private theorem d560_l1_ok : checkDesubChildren certSigmaS10Tbl st_3088 (A0.setS 2 1) 1 F 1 d560_l1 = true := checkDesubChildren_cons_of d563_ok d560_l2_ok
private def d564 : DesubTree := (DG 5 0)
private theorem d564_ok : checkDesubTree certSigmaS10Tbl st_3088 ((A0.setS 2 1).setP 1 0) d564 = true := rfl
private def d560_l0 : List DesubTree := d564 :: d560_l1
private theorem d560_l0_ok : checkDesubChildren certSigmaS10Tbl st_3088 (A0.setS 2 1) 1 F 0 d560_l0 = true := checkDesubChildren_cons_of d564_ok d560_l1_ok
private def d560 : DesubTree := BP 1 d560_l0
private theorem d560_ok : checkDesubTree certSigmaS10Tbl st_3088 (A0.setS 2 1) d560 = true := checkDesubTree_branchP_of rfl d560_l0_ok
private def d559_l1 : List DesubTree := d560 :: d559_tl
private theorem d559_l1_ok : checkDesubChildren certSigmaS10Tbl st_3088 A0 2 T 1 d559_l1 = true := checkDesubChildren_cons_of d560_ok d559_tl_ok
private def d565 : DesubTree := (DL 6)
private theorem d565_ok : checkDesubTree certSigmaS10Tbl st_3088 (A0.setS 2 0) d565 = true := rfl
private def d559_l0 : List DesubTree := d565 :: d559_l1
private theorem d559_l0_ok : checkDesubChildren certSigmaS10Tbl st_3088 A0 2 T 0 d559_l0 = true := checkDesubChildren_cons_of d565_ok d559_l1_ok
private def d559 : DesubTree := BS 2 d559_l0
private theorem d559_ok : checkDesubTree certSigmaS10Tbl st_3088 A0 d559 = true := checkDesubTree_branchS_of rfl d559_l0_ok
private theorem st_3088_ok : ∃ st mv, certSigmaS10Tbl.get 3088 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3088) (mv := MD d559) rfl (checkSigmaMove_desub_of rfl d559_ok)

private def st_3089 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d566_tl : List DesubTree := [(DL 0)]
private theorem d566_tl_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 10 d566_tl = true := rfl
private def d567_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS10Tbl st_3089 (A0.setS 0 9) 1 F 4 d567_tl = true := rfl
private def d568_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 765 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d568_tl_ok : checkDesubChildren certSigmaS10Tbl st_3089 ((A0.setS 0 9).setP 1 3) 2 T 0 d568_tl = true := rfl
private def d568 : DesubTree := BS 2 d568_tl
private theorem d568_ok : checkDesubTree certSigmaS10Tbl st_3089 ((A0.setS 0 9).setP 1 3) d568 = true := checkDesubTree_branchS_of rfl d568_tl_ok
private def d567_l3 : List DesubTree := d568 :: d567_tl
private theorem d567_l3_ok : checkDesubChildren certSigmaS10Tbl st_3089 (A0.setS 0 9) 1 F 3 d567_l3 = true := checkDesubChildren_cons_of d568_ok d567_tl_ok
private def d569 : DesubTree := (DG 2 1)
private theorem d569_ok : checkDesubTree certSigmaS10Tbl st_3089 ((A0.setS 0 9).setP 1 2) d569 = true := rfl
private def d567_l2 : List DesubTree := d569 :: d567_l3
private theorem d567_l2_ok : checkDesubChildren certSigmaS10Tbl st_3089 (A0.setS 0 9) 1 F 2 d567_l2 = true := checkDesubChildren_cons_of d569_ok d567_l3_ok
private def d570 : DesubTree := (DG 2 1)
private theorem d570_ok : checkDesubTree certSigmaS10Tbl st_3089 ((A0.setS 0 9).setP 1 1) d570 = true := rfl
private def d567_l1 : List DesubTree := d570 :: d567_l2
private theorem d567_l1_ok : checkDesubChildren certSigmaS10Tbl st_3089 (A0.setS 0 9) 1 F 1 d567_l1 = true := checkDesubChildren_cons_of d570_ok d567_l2_ok
private def d571 : DesubTree := (DG 2 1)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl st_3089 ((A0.setS 0 9).setP 1 0) d571 = true := rfl
private def d567_l0 : List DesubTree := d571 :: d567_l1
private theorem d567_l0_ok : checkDesubChildren certSigmaS10Tbl st_3089 (A0.setS 0 9) 1 F 0 d567_l0 = true := checkDesubChildren_cons_of d571_ok d567_l1_ok
private def d567 : DesubTree := BP 1 d567_l0
private theorem d567_ok : checkDesubTree certSigmaS10Tbl st_3089 (A0.setS 0 9) d567 = true := checkDesubTree_branchP_of rfl d567_l0_ok
private def d566_l9 : List DesubTree := d567 :: d566_tl
private theorem d566_l9_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 9 d566_l9 = true := checkDesubChildren_cons_of d567_ok d566_tl_ok
private def d572 : DesubTree := (DL 0)
private theorem d572_ok : checkDesubTree certSigmaS10Tbl st_3089 (A0.setS 0 8) d572 = true := rfl
private def d566_l8 : List DesubTree := d572 :: d566_l9
private theorem d566_l8_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 8 d566_l8 = true := checkDesubChildren_cons_of d572_ok d566_l9_ok
private def d573 : DesubTree := (DL 0)
private theorem d573_ok : checkDesubTree certSigmaS10Tbl st_3089 (A0.setS 0 7) d573 = true := rfl
private def d566_l7 : List DesubTree := d573 :: d566_l8
private theorem d566_l7_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 7 d566_l7 = true := checkDesubChildren_cons_of d573_ok d566_l8_ok
private def d574 : DesubTree := (DL 0)
private theorem d574_ok : checkDesubTree certSigmaS10Tbl st_3089 (A0.setS 0 6) d574 = true := rfl
private def d566_l6 : List DesubTree := d574 :: d566_l7
private theorem d566_l6_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 6 d566_l6 = true := checkDesubChildren_cons_of d574_ok d566_l7_ok
private def d575 : DesubTree := (DL 0)
private theorem d575_ok : checkDesubTree certSigmaS10Tbl st_3089 (A0.setS 0 5) d575 = true := rfl
private def d566_l5 : List DesubTree := d575 :: d566_l6
private theorem d566_l5_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 5 d566_l5 = true := checkDesubChildren_cons_of d575_ok d566_l6_ok
private def d576 : DesubTree := (DL 0)
private theorem d576_ok : checkDesubTree certSigmaS10Tbl st_3089 (A0.setS 0 4) d576 = true := rfl
private def d566_l4 : List DesubTree := d576 :: d566_l5
private theorem d566_l4_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 4 d566_l4 = true := checkDesubChildren_cons_of d576_ok d566_l5_ok
private def d577 : DesubTree := (DL 0)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl st_3089 (A0.setS 0 3) d577 = true := rfl
private def d566_l3 : List DesubTree := d577 :: d566_l4
private theorem d566_l3_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 3 d566_l3 = true := checkDesubChildren_cons_of d577_ok d566_l4_ok
private def d578 : DesubTree := (DL 0)
private theorem d578_ok : checkDesubTree certSigmaS10Tbl st_3089 (A0.setS 0 2) d578 = true := rfl
private def d566_l2 : List DesubTree := d578 :: d566_l3
private theorem d566_l2_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 2 d566_l2 = true := checkDesubChildren_cons_of d578_ok d566_l3_ok
private def d579 : DesubTree := (DL 0)
private theorem d579_ok : checkDesubTree certSigmaS10Tbl st_3089 (A0.setS 0 1) d579 = true := rfl
private def d566_l1 : List DesubTree := d579 :: d566_l2
private theorem d566_l1_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 1 d566_l1 = true := checkDesubChildren_cons_of d579_ok d566_l2_ok
private def d580 : DesubTree := (DL 0)
private theorem d580_ok : checkDesubTree certSigmaS10Tbl st_3089 (A0.setS 0 0) d580 = true := rfl
private def d566_l0 : List DesubTree := d580 :: d566_l1
private theorem d566_l0_ok : checkDesubChildren certSigmaS10Tbl st_3089 A0 0 T 0 d566_l0 = true := checkDesubChildren_cons_of d580_ok d566_l1_ok
private def d566 : DesubTree := BS 0 d566_l0
private theorem d566_ok : checkDesubTree certSigmaS10Tbl st_3089 A0 d566 = true := checkDesubTree_branchS_of rfl d566_l0_ok
private theorem st_3089_ok : ∃ st mv, certSigmaS10Tbl.get 3089 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3089) (mv := MD d566) rfl (checkSigmaMove_desub_of rfl d566_ok)

private def st_3090 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d581_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DN (SW 3651 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d581_tl_ok : checkDesubChildren certSigmaS10Tbl st_3090 A0 0 T 0 d581_tl = true := rfl
private def d581 : DesubTree := BS 0 d581_tl
private theorem d581_ok : checkDesubTree certSigmaS10Tbl st_3090 A0 d581 = true := checkDesubTree_branchS_of rfl d581_tl_ok
private theorem st_3090_ok : ∃ st mv, certSigmaS10Tbl.get 3090 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3090) (mv := MD d581) rfl (checkSigmaMove_desub_of rfl d581_ok)

private def st_3091 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d582_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 770 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d582_tl_ok : checkDesubChildren certSigmaS10Tbl st_3091 A0 0 T 0 d582_tl = true := rfl
private def d582 : DesubTree := BS 0 d582_tl
private theorem d582_ok : checkDesubTree certSigmaS10Tbl st_3091 A0 d582 = true := checkDesubTree_branchS_of rfl d582_tl_ok
private theorem st_3091_ok : ∃ st mv, certSigmaS10Tbl.get 3091 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3091) (mv := MD d582) rfl (checkSigmaMove_desub_of rfl d582_ok)

private def sl9 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3654 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 3092 sl9 = true := rfl

private def st_3093 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d583_tl : List DesubTree := [(DL 0)]
private theorem d583_tl_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 10 d583_tl = true := rfl
private def d584_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d584_tl_ok : checkDesubChildren certSigmaS10Tbl st_3093 (A0.setS 0 9) 1 F 4 d584_tl = true := rfl
private def d585_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 965 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS10Tbl st_3093 ((A0.setS 0 9).setP 1 3) 2 T 0 d585_tl = true := rfl
private def d585 : DesubTree := BS 2 d585_tl
private theorem d585_ok : checkDesubTree certSigmaS10Tbl st_3093 ((A0.setS 0 9).setP 1 3) d585 = true := checkDesubTree_branchS_of rfl d585_tl_ok
private def d584_l3 : List DesubTree := d585 :: d584_tl
private theorem d584_l3_ok : checkDesubChildren certSigmaS10Tbl st_3093 (A0.setS 0 9) 1 F 3 d584_l3 = true := checkDesubChildren_cons_of d585_ok d584_tl_ok
private def d586 : DesubTree := (DG 2 1)
private theorem d586_ok : checkDesubTree certSigmaS10Tbl st_3093 ((A0.setS 0 9).setP 1 2) d586 = true := rfl
private def d584_l2 : List DesubTree := d586 :: d584_l3
private theorem d584_l2_ok : checkDesubChildren certSigmaS10Tbl st_3093 (A0.setS 0 9) 1 F 2 d584_l2 = true := checkDesubChildren_cons_of d586_ok d584_l3_ok
private def d587 : DesubTree := (DG 2 1)
private theorem d587_ok : checkDesubTree certSigmaS10Tbl st_3093 ((A0.setS 0 9).setP 1 1) d587 = true := rfl
private def d584_l1 : List DesubTree := d587 :: d584_l2
private theorem d584_l1_ok : checkDesubChildren certSigmaS10Tbl st_3093 (A0.setS 0 9) 1 F 1 d584_l1 = true := checkDesubChildren_cons_of d587_ok d584_l2_ok
private def d588 : DesubTree := (DG 2 1)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl st_3093 ((A0.setS 0 9).setP 1 0) d588 = true := rfl
private def d584_l0 : List DesubTree := d588 :: d584_l1
private theorem d584_l0_ok : checkDesubChildren certSigmaS10Tbl st_3093 (A0.setS 0 9) 1 F 0 d584_l0 = true := checkDesubChildren_cons_of d588_ok d584_l1_ok
private def d584 : DesubTree := BP 1 d584_l0
private theorem d584_ok : checkDesubTree certSigmaS10Tbl st_3093 (A0.setS 0 9) d584 = true := checkDesubTree_branchP_of rfl d584_l0_ok
private def d583_l9 : List DesubTree := d584 :: d583_tl
private theorem d583_l9_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 9 d583_l9 = true := checkDesubChildren_cons_of d584_ok d583_tl_ok
private def d589 : DesubTree := (DL 0)
private theorem d589_ok : checkDesubTree certSigmaS10Tbl st_3093 (A0.setS 0 8) d589 = true := rfl
private def d583_l8 : List DesubTree := d589 :: d583_l9
private theorem d583_l8_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 8 d583_l8 = true := checkDesubChildren_cons_of d589_ok d583_l9_ok
private def d590 : DesubTree := (DL 0)
private theorem d590_ok : checkDesubTree certSigmaS10Tbl st_3093 (A0.setS 0 7) d590 = true := rfl
private def d583_l7 : List DesubTree := d590 :: d583_l8
private theorem d583_l7_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 7 d583_l7 = true := checkDesubChildren_cons_of d590_ok d583_l8_ok
private def d591 : DesubTree := (DL 0)
private theorem d591_ok : checkDesubTree certSigmaS10Tbl st_3093 (A0.setS 0 6) d591 = true := rfl
private def d583_l6 : List DesubTree := d591 :: d583_l7
private theorem d583_l6_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 6 d583_l6 = true := checkDesubChildren_cons_of d591_ok d583_l7_ok
private def d592 : DesubTree := (DL 0)
private theorem d592_ok : checkDesubTree certSigmaS10Tbl st_3093 (A0.setS 0 5) d592 = true := rfl
private def d583_l5 : List DesubTree := d592 :: d583_l6
private theorem d583_l5_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 5 d583_l5 = true := checkDesubChildren_cons_of d592_ok d583_l6_ok
private def d593 : DesubTree := (DL 0)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl st_3093 (A0.setS 0 4) d593 = true := rfl
private def d583_l4 : List DesubTree := d593 :: d583_l5
private theorem d583_l4_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 4 d583_l4 = true := checkDesubChildren_cons_of d593_ok d583_l5_ok
private def d594 : DesubTree := (DL 0)
private theorem d594_ok : checkDesubTree certSigmaS10Tbl st_3093 (A0.setS 0 3) d594 = true := rfl
private def d583_l3 : List DesubTree := d594 :: d583_l4
private theorem d583_l3_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 3 d583_l3 = true := checkDesubChildren_cons_of d594_ok d583_l4_ok
private def d595 : DesubTree := (DL 0)
private theorem d595_ok : checkDesubTree certSigmaS10Tbl st_3093 (A0.setS 0 2) d595 = true := rfl
private def d583_l2 : List DesubTree := d595 :: d583_l3
private theorem d583_l2_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 2 d583_l2 = true := checkDesubChildren_cons_of d595_ok d583_l3_ok
private def d596 : DesubTree := (DL 0)
private theorem d596_ok : checkDesubTree certSigmaS10Tbl st_3093 (A0.setS 0 1) d596 = true := rfl
private def d583_l1 : List DesubTree := d596 :: d583_l2
private theorem d583_l1_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 1 d583_l1 = true := checkDesubChildren_cons_of d596_ok d583_l2_ok
private def d597 : DesubTree := (DL 0)
private theorem d597_ok : checkDesubTree certSigmaS10Tbl st_3093 (A0.setS 0 0) d597 = true := rfl
private def d583_l0 : List DesubTree := d597 :: d583_l1
private theorem d583_l0_ok : checkDesubChildren certSigmaS10Tbl st_3093 A0 0 T 0 d583_l0 = true := checkDesubChildren_cons_of d597_ok d583_l1_ok
private def d583 : DesubTree := BS 0 d583_l0
private theorem d583_ok : checkDesubTree certSigmaS10Tbl st_3093 A0 d583 = true := checkDesubTree_branchS_of rfl d583_l0_ok
private theorem st_3093_ok : ∃ st mv, certSigmaS10Tbl.get 3093 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3093) (mv := MD d583) rfl (checkSigmaMove_desub_of rfl d583_ok)

private def st_3094 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d598_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3711 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d598_tl_ok : checkDesubChildren certSigmaS10Tbl st_3094 A0 0 T 0 d598_tl = true := rfl
private def d598 : DesubTree := BS 0 d598_tl
private theorem d598_ok : checkDesubTree certSigmaS10Tbl st_3094 A0 d598 = true := checkDesubTree_branchS_of rfl d598_tl_ok
private theorem st_3094_ok : ∃ st mv, certSigmaS10Tbl.get 3094 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3094) (mv := MD d598) rfl (checkSigmaMove_desub_of rfl d598_ok)

private def st_3095 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d599_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d599_tl_ok : checkDesubChildren certSigmaS10Tbl st_3095 A0 0 T 0 d599_tl = true := rfl
private def d599 : DesubTree := BS 0 d599_tl
private theorem d599_ok : checkDesubTree certSigmaS10Tbl st_3095 A0 d599 = true := checkDesubTree_branchS_of rfl d599_tl_ok
private theorem st_3095_ok : ∃ st mv, certSigmaS10Tbl.get 3095 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3095) (mv := MD d599) rfl (checkSigmaMove_desub_of rfl d599_ok)

private def st_3096 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d600_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DL 4),(BP 1 [(DR 4),(DR 5),(DR 4),(DN (SW 3691 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d600_tl_ok : checkDesubChildren certSigmaS10Tbl st_3096 A0 0 T 0 d600_tl = true := rfl
private def d600 : DesubTree := BS 0 d600_tl
private theorem d600_ok : checkDesubTree certSigmaS10Tbl st_3096 A0 d600 = true := checkDesubTree_branchS_of rfl d600_tl_ok
private theorem st_3096_ok : ∃ st mv, certSigmaS10Tbl.get 3096 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3096) (mv := MD d600) rfl (checkSigmaMove_desub_of rfl d600_ok)

private def st_3097 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d601_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DN (SW 3673 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d601_tl_ok : checkDesubChildren certSigmaS10Tbl st_3097 A0 0 T 0 d601_tl = true := rfl
private def d601 : DesubTree := BS 0 d601_tl
private theorem d601_ok : checkDesubTree certSigmaS10Tbl st_3097 A0 d601 = true := checkDesubTree_branchS_of rfl d601_tl_ok
private theorem st_3097_ok : ∃ st mv, certSigmaS10Tbl.get 3097 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3097) (mv := MD d601) rfl (checkSigmaMove_desub_of rfl d601_ok)

private def st_3098 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 15)
private def d602_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d602_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 A0 0 T 8 d602_tl = true := rfl
private def d603_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d603_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 7) 1 F 3 d603_tl = true := rfl
private def d604_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d604_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 2) 2 T 8 d604_tl = true := rfl
private def d605_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d605_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 7) 3 F 3 d605_tl = true := rfl
private def d606_tl : List DesubTree := [(DL 7),(DG 8 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 7),(DL 7),(DL 7)]
private theorem d606_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2) 3 T 5 d606_tl = true := rfl
private def d607 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d607_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2).setS 3 4) d607 = true := rfl
private def d606_l4 : List DesubTree := d607 :: d606_tl
private theorem d606_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2) 3 T 4 d606_l4 = true := checkDesubChildren_cons_of d607_ok d606_tl_ok
private def d608 : DesubTree := (DL 7)
private theorem d608_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2).setS 3 3) d608 = true := rfl
private def d606_l3 : List DesubTree := d608 :: d606_l4
private theorem d606_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2) 3 T 3 d606_l3 = true := checkDesubChildren_cons_of d608_ok d606_l4_ok
private def d609 : DesubTree := (DL 7)
private theorem d609_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2).setS 3 2) d609 = true := rfl
private def d606_l2 : List DesubTree := d609 :: d606_l3
private theorem d606_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2) 3 T 2 d606_l2 = true := checkDesubChildren_cons_of d609_ok d606_l3_ok
private def d610 : DesubTree := (DG 8 1)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2).setS 3 1) d610 = true := rfl
private def d606_l1 : List DesubTree := d610 :: d606_l2
private theorem d606_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2) 3 T 1 d606_l1 = true := checkDesubChildren_cons_of d610_ok d606_l2_ok
private def d611 : DesubTree := (DG 8 1)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2).setS 3 0) d611 = true := rfl
private def d606_l0 : List DesubTree := d611 :: d606_l1
private theorem d606_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2) 3 T 0 d606_l0 = true := checkDesubChildren_cons_of d611_ok d606_l1_ok
private def d606 : DesubTree := BS 3 d606_l0
private theorem d606_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 2) d606 = true := checkDesubTree_branchS_of rfl d606_l0_ok
private def d605_l2 : List DesubTree := d606 :: d605_tl
private theorem d605_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 7) 3 F 2 d605_l2 = true := checkDesubChildren_cons_of d606_ok d605_tl_ok
private def d612 : DesubTree := (DG 2 1)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 1) d612 = true := rfl
private def d605_l1 : List DesubTree := d612 :: d605_l2
private theorem d605_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 7) 3 F 1 d605_l1 = true := checkDesubChildren_cons_of d612_ok d605_l2_ok
private def d613 : DesubTree := (DG 2 1)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 7).setP 3 0) d613 = true := rfl
private def d605_l0 : List DesubTree := d613 :: d605_l1
private theorem d605_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 7) 3 F 0 d605_l0 = true := checkDesubChildren_cons_of d613_ok d605_l1_ok
private def d605 : DesubTree := BP 3 d605_l0
private theorem d605_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 7) d605 = true := checkDesubTree_branchP_of rfl d605_l0_ok
private def d604_l7 : List DesubTree := d605 :: d604_tl
private theorem d604_l7_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 2) 2 T 7 d604_l7 = true := checkDesubChildren_cons_of d605_ok d604_tl_ok
private def d614 : DesubTree := (DG 4 0)
private theorem d614_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 6) d614 = true := rfl
private def d604_l6 : List DesubTree := d614 :: d604_l7
private theorem d604_l6_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 2) 2 T 6 d604_l6 = true := checkDesubChildren_cons_of d614_ok d604_l7_ok
private def d615 : DesubTree := (DG 4 0)
private theorem d615_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 5) d615 = true := rfl
private def d604_l5 : List DesubTree := d615 :: d604_l6
private theorem d604_l5_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 2) 2 T 5 d604_l5 = true := checkDesubChildren_cons_of d615_ok d604_l6_ok
private def d616_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d616_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 4) 3 F 3 d616_tl = true := rfl
private def d617_tl : List DesubTree := [(DL 7),(DG 8 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 7),(DL 7),(DL 7)]
private theorem d617_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2) 3 T 5 d617_tl = true := rfl
private def d618 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d618_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2).setS 3 4) d618 = true := rfl
private def d617_l4 : List DesubTree := d618 :: d617_tl
private theorem d617_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2) 3 T 4 d617_l4 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d619 : DesubTree := (DL 7)
private theorem d619_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2).setS 3 3) d619 = true := rfl
private def d617_l3 : List DesubTree := d619 :: d617_l4
private theorem d617_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2) 3 T 3 d617_l3 = true := checkDesubChildren_cons_of d619_ok d617_l4_ok
private def d620 : DesubTree := (DL 7)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2).setS 3 2) d620 = true := rfl
private def d617_l2 : List DesubTree := d620 :: d617_l3
private theorem d617_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2) 3 T 2 d617_l2 = true := checkDesubChildren_cons_of d620_ok d617_l3_ok
private def d621 : DesubTree := (DG 8 1)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2).setS 3 1) d621 = true := rfl
private def d617_l1 : List DesubTree := d621 :: d617_l2
private theorem d617_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2) 3 T 1 d617_l1 = true := checkDesubChildren_cons_of d621_ok d617_l2_ok
private def d622 : DesubTree := (DG 8 1)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2).setS 3 0) d622 = true := rfl
private def d617_l0 : List DesubTree := d622 :: d617_l1
private theorem d617_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2) 3 T 0 d617_l0 = true := checkDesubChildren_cons_of d622_ok d617_l1_ok
private def d617 : DesubTree := BS 3 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 2) d617 = true := checkDesubTree_branchS_of rfl d617_l0_ok
private def d616_l2 : List DesubTree := d617 :: d616_tl
private theorem d616_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 4) 3 F 2 d616_l2 = true := checkDesubChildren_cons_of d617_ok d616_tl_ok
private def d623 : DesubTree := (DG 2 1)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 1) d623 = true := rfl
private def d616_l1 : List DesubTree := d623 :: d616_l2
private theorem d616_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 4) 3 F 1 d616_l1 = true := checkDesubChildren_cons_of d623_ok d616_l2_ok
private def d624 : DesubTree := (DG 2 1)
private theorem d624_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 7).setP 1 2).setS 2 4).setP 3 0) d624 = true := rfl
private def d616_l0 : List DesubTree := d624 :: d616_l1
private theorem d616_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 4) 3 F 0 d616_l0 = true := checkDesubChildren_cons_of d624_ok d616_l1_ok
private def d616 : DesubTree := BP 3 d616_l0
private theorem d616_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 4) d616 = true := checkDesubTree_branchP_of rfl d616_l0_ok
private def d604_l4 : List DesubTree := d616 :: d604_l5
private theorem d604_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 2) 2 T 4 d604_l4 = true := checkDesubChildren_cons_of d616_ok d604_l5_ok
private def d625 : DesubTree := (DG 4 0)
private theorem d625_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 3) d625 = true := rfl
private def d604_l3 : List DesubTree := d625 :: d604_l4
private theorem d604_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 2) 2 T 3 d604_l3 = true := checkDesubChildren_cons_of d625_ok d604_l4_ok
private def d626 : DesubTree := (DG 4 0)
private theorem d626_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 2) d626 = true := rfl
private def d604_l2 : List DesubTree := d626 :: d604_l3
private theorem d604_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 2) 2 T 2 d604_l2 = true := checkDesubChildren_cons_of d626_ok d604_l3_ok
private def d627 : DesubTree := (DG 4 0)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 1) d627 = true := rfl
private def d604_l1 : List DesubTree := d627 :: d604_l2
private theorem d604_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 2) 2 T 1 d604_l1 = true := checkDesubChildren_cons_of d627_ok d604_l2_ok
private def d628 : DesubTree := (DG 4 0)
private theorem d628_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 7).setP 1 2).setS 2 0) d628 = true := rfl
private def d604_l0 : List DesubTree := d628 :: d604_l1
private theorem d604_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 2) 2 T 0 d604_l0 = true := checkDesubChildren_cons_of d628_ok d604_l1_ok
private def d604 : DesubTree := BS 2 d604_l0
private theorem d604_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 2) d604 = true := checkDesubTree_branchS_of rfl d604_l0_ok
private def d603_l2 : List DesubTree := d604 :: d603_tl
private theorem d603_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 7) 1 F 2 d603_l2 = true := checkDesubChildren_cons_of d604_ok d603_tl_ok
private def d629 : DesubTree := (DG 0 1)
private theorem d629_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 1) d629 = true := rfl
private def d603_l1 : List DesubTree := d629 :: d603_l2
private theorem d603_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 7) 1 F 1 d603_l1 = true := checkDesubChildren_cons_of d629_ok d603_l2_ok
private def d630 : DesubTree := (DG 0 1)
private theorem d630_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 7).setP 1 0) d630 = true := rfl
private def d603_l0 : List DesubTree := d630 :: d603_l1
private theorem d603_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 7) 1 F 0 d603_l0 = true := checkDesubChildren_cons_of d630_ok d603_l1_ok
private def d603 : DesubTree := BP 1 d603_l0
private theorem d603_ok : checkDesubTree certSigmaS10Tbl st_3098 (A0.setS 0 7) d603 = true := checkDesubTree_branchP_of rfl d603_l0_ok
private def d602_l7 : List DesubTree := d603 :: d602_tl
private theorem d602_l7_ok : checkDesubChildren certSigmaS10Tbl st_3098 A0 0 T 7 d602_l7 = true := checkDesubChildren_cons_of d603_ok d602_tl_ok
private def d631_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d631_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 6) 1 F 5 d631_tl = true := rfl
private def d632_tl : List DesubTree := [(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 3 [(DG 8 1),(DG 8 1),(DL 7),(DL 7),(DG 8 1),(DL 7),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 8 1),(DL 7),(DL 7),(DL 7)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d632_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 4) 2 T 6 d632_tl = true := rfl
private def d633 : DesubTree := (DG 4 0)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 6).setP 1 4).setS 2 5) d633 = true := rfl
private def d632_l5 : List DesubTree := d633 :: d632_tl
private theorem d632_l5_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 4) 2 T 5 d632_l5 = true := checkDesubChildren_cons_of d633_ok d632_tl_ok
private def d634 : DesubTree := (DG 4 0)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 6).setP 1 4).setS 2 4) d634 = true := rfl
private def d632_l4 : List DesubTree := d634 :: d632_l5
private theorem d632_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 4) 2 T 4 d632_l4 = true := checkDesubChildren_cons_of d634_ok d632_l5_ok
private def d635 : DesubTree := (DG 4 0)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 6).setP 1 4).setS 2 3) d635 = true := rfl
private def d632_l3 : List DesubTree := d635 :: d632_l4
private theorem d632_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 4) 2 T 3 d632_l3 = true := checkDesubChildren_cons_of d635_ok d632_l4_ok
private def d636 : DesubTree := (DG 4 0)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 6).setP 1 4).setS 2 2) d636 = true := rfl
private def d632_l2 : List DesubTree := d636 :: d632_l3
private theorem d632_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 4) 2 T 2 d632_l2 = true := checkDesubChildren_cons_of d636_ok d632_l3_ok
private def d637 : DesubTree := (DG 4 0)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 6).setP 1 4).setS 2 1) d637 = true := rfl
private def d632_l1 : List DesubTree := d637 :: d632_l2
private theorem d632_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 4) 2 T 1 d632_l1 = true := checkDesubChildren_cons_of d637_ok d632_l2_ok
private def d638 : DesubTree := (DG 4 0)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 6).setP 1 4).setS 2 0) d638 = true := rfl
private def d632_l0 : List DesubTree := d638 :: d632_l1
private theorem d632_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 4) 2 T 0 d632_l0 = true := checkDesubChildren_cons_of d638_ok d632_l1_ok
private def d632 : DesubTree := BS 2 d632_l0
private theorem d632_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 4) d632 = true := checkDesubTree_branchS_of rfl d632_l0_ok
private def d631_l4 : List DesubTree := d632 :: d631_tl
private theorem d631_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 6) 1 F 4 d631_l4 = true := checkDesubChildren_cons_of d632_ok d631_tl_ok
private def d639 : DesubTree := (DG 0 1)
private theorem d639_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 3) d639 = true := rfl
private def d631_l3 : List DesubTree := d639 :: d631_l4
private theorem d631_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 6) 1 F 3 d631_l3 = true := checkDesubChildren_cons_of d639_ok d631_l4_ok
private def d640 : DesubTree := (DG 0 1)
private theorem d640_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 2) d640 = true := rfl
private def d631_l2 : List DesubTree := d640 :: d631_l3
private theorem d631_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 6) 1 F 2 d631_l2 = true := checkDesubChildren_cons_of d640_ok d631_l3_ok
private def d641 : DesubTree := (DG 0 1)
private theorem d641_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 1) d641 = true := rfl
private def d631_l1 : List DesubTree := d641 :: d631_l2
private theorem d631_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 6) 1 F 1 d631_l1 = true := checkDesubChildren_cons_of d641_ok d631_l2_ok
private def d642 : DesubTree := (DG 0 1)
private theorem d642_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 6).setP 1 0) d642 = true := rfl
private def d631_l0 : List DesubTree := d642 :: d631_l1
private theorem d631_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 6) 1 F 0 d631_l0 = true := checkDesubChildren_cons_of d642_ok d631_l1_ok
private def d631 : DesubTree := BP 1 d631_l0
private theorem d631_ok : checkDesubTree certSigmaS10Tbl st_3098 (A0.setS 0 6) d631 = true := checkDesubTree_branchP_of rfl d631_l0_ok
private def d602_l6 : List DesubTree := d631 :: d602_l7
private theorem d602_l6_ok : checkDesubChildren certSigmaS10Tbl st_3098 A0 0 T 6 d602_l6 = true := checkDesubChildren_cons_of d631_ok d602_l7_ok
private def d643 : DesubTree := (DL 0)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl st_3098 (A0.setS 0 5) d643 = true := rfl
private def d602_l5 : List DesubTree := d643 :: d602_l6
private theorem d602_l5_ok : checkDesubChildren certSigmaS10Tbl st_3098 A0 0 T 5 d602_l5 = true := checkDesubChildren_cons_of d643_ok d602_l6_ok
private def d644_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d644_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 4) 1 F 3 d644_tl = true := rfl
private def d645_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d645_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 2) 2 T 8 d645_tl = true := rfl
private def d646_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d646_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 7) 3 F 3 d646_tl = true := rfl
private def d647_tl : List DesubTree := [(DL 7),(DG 8 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 7),(DL 7),(DL 7)]
private theorem d647_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2) 3 T 5 d647_tl = true := rfl
private def d648 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d648_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2).setS 3 4) d648 = true := rfl
private def d647_l4 : List DesubTree := d648 :: d647_tl
private theorem d647_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2) 3 T 4 d647_l4 = true := checkDesubChildren_cons_of d648_ok d647_tl_ok
private def d649 : DesubTree := (DL 7)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2).setS 3 3) d649 = true := rfl
private def d647_l3 : List DesubTree := d649 :: d647_l4
private theorem d647_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2) 3 T 3 d647_l3 = true := checkDesubChildren_cons_of d649_ok d647_l4_ok
private def d650 : DesubTree := (DL 7)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2).setS 3 2) d650 = true := rfl
private def d647_l2 : List DesubTree := d650 :: d647_l3
private theorem d647_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2) 3 T 2 d647_l2 = true := checkDesubChildren_cons_of d650_ok d647_l3_ok
private def d651 : DesubTree := (DG 8 1)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2).setS 3 1) d651 = true := rfl
private def d647_l1 : List DesubTree := d651 :: d647_l2
private theorem d647_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2) 3 T 1 d647_l1 = true := checkDesubChildren_cons_of d651_ok d647_l2_ok
private def d652 : DesubTree := (DG 8 1)
private theorem d652_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2).setS 3 0) d652 = true := rfl
private def d647_l0 : List DesubTree := d652 :: d647_l1
private theorem d647_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2) 3 T 0 d647_l0 = true := checkDesubChildren_cons_of d652_ok d647_l1_ok
private def d647 : DesubTree := BS 3 d647_l0
private theorem d647_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 2) d647 = true := checkDesubTree_branchS_of rfl d647_l0_ok
private def d646_l2 : List DesubTree := d647 :: d646_tl
private theorem d646_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 7) 3 F 2 d646_l2 = true := checkDesubChildren_cons_of d647_ok d646_tl_ok
private def d653 : DesubTree := (DG 2 1)
private theorem d653_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 1) d653 = true := rfl
private def d646_l1 : List DesubTree := d653 :: d646_l2
private theorem d646_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 7) 3 F 1 d646_l1 = true := checkDesubChildren_cons_of d653_ok d646_l2_ok
private def d654 : DesubTree := (DG 2 1)
private theorem d654_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 7).setP 3 0) d654 = true := rfl
private def d646_l0 : List DesubTree := d654 :: d646_l1
private theorem d646_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 7) 3 F 0 d646_l0 = true := checkDesubChildren_cons_of d654_ok d646_l1_ok
private def d646 : DesubTree := BP 3 d646_l0
private theorem d646_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 7) d646 = true := checkDesubTree_branchP_of rfl d646_l0_ok
private def d645_l7 : List DesubTree := d646 :: d645_tl
private theorem d645_l7_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 2) 2 T 7 d645_l7 = true := checkDesubChildren_cons_of d646_ok d645_tl_ok
private def d655 : DesubTree := (DG 4 0)
private theorem d655_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 6) d655 = true := rfl
private def d645_l6 : List DesubTree := d655 :: d645_l7
private theorem d645_l6_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 2) 2 T 6 d645_l6 = true := checkDesubChildren_cons_of d655_ok d645_l7_ok
private def d656 : DesubTree := (DG 4 0)
private theorem d656_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 5) d656 = true := rfl
private def d645_l5 : List DesubTree := d656 :: d645_l6
private theorem d645_l5_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 2) 2 T 5 d645_l5 = true := checkDesubChildren_cons_of d656_ok d645_l6_ok
private def d657_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d657_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 4) 3 F 3 d657_tl = true := rfl
private def d658_tl : List DesubTree := [(DL 7),(DG 8 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 7),(DL 7),(DL 7)]
private theorem d658_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2) 3 T 5 d658_tl = true := rfl
private def d659 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d659_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2).setS 3 4) d659 = true := rfl
private def d658_l4 : List DesubTree := d659 :: d658_tl
private theorem d658_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2) 3 T 4 d658_l4 = true := checkDesubChildren_cons_of d659_ok d658_tl_ok
private def d660 : DesubTree := (DL 7)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2).setS 3 3) d660 = true := rfl
private def d658_l3 : List DesubTree := d660 :: d658_l4
private theorem d658_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2) 3 T 3 d658_l3 = true := checkDesubChildren_cons_of d660_ok d658_l4_ok
private def d661 : DesubTree := (DL 7)
private theorem d661_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2).setS 3 2) d661 = true := rfl
private def d658_l2 : List DesubTree := d661 :: d658_l3
private theorem d658_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2) 3 T 2 d658_l2 = true := checkDesubChildren_cons_of d661_ok d658_l3_ok
private def d662 : DesubTree := (DG 8 1)
private theorem d662_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2).setS 3 1) d662 = true := rfl
private def d658_l1 : List DesubTree := d662 :: d658_l2
private theorem d658_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2) 3 T 1 d658_l1 = true := checkDesubChildren_cons_of d662_ok d658_l2_ok
private def d663 : DesubTree := (DG 8 1)
private theorem d663_ok : checkDesubTree certSigmaS10Tbl st_3098 (((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2).setS 3 0) d663 = true := rfl
private def d658_l0 : List DesubTree := d663 :: d658_l1
private theorem d658_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2) 3 T 0 d658_l0 = true := checkDesubChildren_cons_of d663_ok d658_l1_ok
private def d658 : DesubTree := BS 3 d658_l0
private theorem d658_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 2) d658 = true := checkDesubTree_branchS_of rfl d658_l0_ok
private def d657_l2 : List DesubTree := d658 :: d657_tl
private theorem d657_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 4) 3 F 2 d657_l2 = true := checkDesubChildren_cons_of d658_ok d657_tl_ok
private def d664 : DesubTree := (DG 2 1)
private theorem d664_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 1) d664 = true := rfl
private def d657_l1 : List DesubTree := d664 :: d657_l2
private theorem d657_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 4) 3 F 1 d657_l1 = true := checkDesubChildren_cons_of d664_ok d657_l2_ok
private def d665 : DesubTree := (DG 2 1)
private theorem d665_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 4).setP 1 2).setS 2 4).setP 3 0) d665 = true := rfl
private def d657_l0 : List DesubTree := d665 :: d657_l1
private theorem d657_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 4) 3 F 0 d657_l0 = true := checkDesubChildren_cons_of d665_ok d657_l1_ok
private def d657 : DesubTree := BP 3 d657_l0
private theorem d657_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 4) d657 = true := checkDesubTree_branchP_of rfl d657_l0_ok
private def d645_l4 : List DesubTree := d657 :: d645_l5
private theorem d645_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 2) 2 T 4 d645_l4 = true := checkDesubChildren_cons_of d657_ok d645_l5_ok
private def d666 : DesubTree := (DG 4 0)
private theorem d666_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 3) d666 = true := rfl
private def d645_l3 : List DesubTree := d666 :: d645_l4
private theorem d645_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 2) 2 T 3 d645_l3 = true := checkDesubChildren_cons_of d666_ok d645_l4_ok
private def d667 : DesubTree := (DG 4 0)
private theorem d667_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 2) d667 = true := rfl
private def d645_l2 : List DesubTree := d667 :: d645_l3
private theorem d645_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 2) 2 T 2 d645_l2 = true := checkDesubChildren_cons_of d667_ok d645_l3_ok
private def d668 : DesubTree := (DG 4 0)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 1) d668 = true := rfl
private def d645_l1 : List DesubTree := d668 :: d645_l2
private theorem d645_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 2) 2 T 1 d645_l1 = true := checkDesubChildren_cons_of d668_ok d645_l2_ok
private def d669 : DesubTree := (DG 4 0)
private theorem d669_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 4).setP 1 2).setS 2 0) d669 = true := rfl
private def d645_l0 : List DesubTree := d669 :: d645_l1
private theorem d645_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 2) 2 T 0 d645_l0 = true := checkDesubChildren_cons_of d669_ok d645_l1_ok
private def d645 : DesubTree := BS 2 d645_l0
private theorem d645_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 2) d645 = true := checkDesubTree_branchS_of rfl d645_l0_ok
private def d644_l2 : List DesubTree := d645 :: d644_tl
private theorem d644_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 4) 1 F 2 d644_l2 = true := checkDesubChildren_cons_of d645_ok d644_tl_ok
private def d670 : DesubTree := (DG 0 1)
private theorem d670_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 1) d670 = true := rfl
private def d644_l1 : List DesubTree := d670 :: d644_l2
private theorem d644_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 4) 1 F 1 d644_l1 = true := checkDesubChildren_cons_of d670_ok d644_l2_ok
private def d671 : DesubTree := (DG 0 1)
private theorem d671_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 4).setP 1 0) d671 = true := rfl
private def d644_l0 : List DesubTree := d671 :: d644_l1
private theorem d644_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 4) 1 F 0 d644_l0 = true := checkDesubChildren_cons_of d671_ok d644_l1_ok
private def d644 : DesubTree := BP 1 d644_l0
private theorem d644_ok : checkDesubTree certSigmaS10Tbl st_3098 (A0.setS 0 4) d644 = true := checkDesubTree_branchP_of rfl d644_l0_ok
private def d602_l4 : List DesubTree := d644 :: d602_l5
private theorem d602_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 A0 0 T 4 d602_l4 = true := checkDesubChildren_cons_of d644_ok d602_l5_ok
private def d672 : DesubTree := (DL 0)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl st_3098 (A0.setS 0 3) d672 = true := rfl
private def d602_l3 : List DesubTree := d672 :: d602_l4
private theorem d602_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 A0 0 T 3 d602_l3 = true := checkDesubChildren_cons_of d672_ok d602_l4_ok
private def d673 : DesubTree := (DL 0)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl st_3098 (A0.setS 0 2) d673 = true := rfl
private def d602_l2 : List DesubTree := d673 :: d602_l3
private theorem d602_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 A0 0 T 2 d602_l2 = true := checkDesubChildren_cons_of d673_ok d602_l3_ok
private def d674_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d674_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 1) 1 F 4 d674_tl = true := rfl
private def d675_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d675_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 1).setP 1 3) 2 T 2 d675_tl = true := rfl
private def d676_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d676_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 1).setP 1 3).setS 2 1) 3 F 4 d676_tl = true := rfl
private def d677_tl : List DesubTree := [(DG 8 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DN (SW 668 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 7),(DL 7),(DG 8 1),(DL 7),(DG 8 1),(DG 8 1),(DL 7),(DL 7),(DL 7)]
private theorem d677_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 3 3) 3 T 0 d677_tl = true := rfl
private def d677 : DesubTree := BS 3 d677_tl
private theorem d677_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 3 3) d677 = true := checkDesubTree_branchS_of rfl d677_tl_ok
private def d676_l3 : List DesubTree := d677 :: d676_tl
private theorem d676_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 1).setP 1 3).setS 2 1) 3 F 3 d676_l3 = true := checkDesubChildren_cons_of d677_ok d676_tl_ok
private def d678 : DesubTree := (DG 2 1)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 3 2) d678 = true := rfl
private def d676_l2 : List DesubTree := d678 :: d676_l3
private theorem d676_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 1).setP 1 3).setS 2 1) 3 F 2 d676_l2 = true := checkDesubChildren_cons_of d678_ok d676_l3_ok
private def d679 : DesubTree := (DG 2 1)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 3 1) d679 = true := rfl
private def d676_l1 : List DesubTree := d679 :: d676_l2
private theorem d676_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 1).setP 1 3).setS 2 1) 3 F 1 d676_l1 = true := checkDesubChildren_cons_of d679_ok d676_l2_ok
private def d680 : DesubTree := (DG 2 1)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 1).setP 1 3).setS 2 1).setP 3 0) d680 = true := rfl
private def d676_l0 : List DesubTree := d680 :: d676_l1
private theorem d676_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 1).setP 1 3).setS 2 1) 3 F 0 d676_l0 = true := checkDesubChildren_cons_of d680_ok d676_l1_ok
private def d676 : DesubTree := BP 3 d676_l0
private theorem d676_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 1).setP 1 3).setS 2 1) d676 = true := checkDesubTree_branchP_of rfl d676_l0_ok
private def d675_l1 : List DesubTree := d676 :: d675_tl
private theorem d675_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 1).setP 1 3) 2 T 1 d675_l1 = true := checkDesubChildren_cons_of d676_ok d675_tl_ok
private def d681 : DesubTree := (DG 4 0)
private theorem d681_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 1).setP 1 3).setS 2 0) d681 = true := rfl
private def d675_l0 : List DesubTree := d681 :: d675_l1
private theorem d675_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 1).setP 1 3) 2 T 0 d675_l0 = true := checkDesubChildren_cons_of d681_ok d675_l1_ok
private def d675 : DesubTree := BS 2 d675_l0
private theorem d675_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 1).setP 1 3) d675 = true := checkDesubTree_branchS_of rfl d675_l0_ok
private def d674_l3 : List DesubTree := d675 :: d674_tl
private theorem d674_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 1) 1 F 3 d674_l3 = true := checkDesubChildren_cons_of d675_ok d674_tl_ok
private def d682 : DesubTree := (DG 0 1)
private theorem d682_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 1).setP 1 2) d682 = true := rfl
private def d674_l2 : List DesubTree := d682 :: d674_l3
private theorem d674_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 1) 1 F 2 d674_l2 = true := checkDesubChildren_cons_of d682_ok d674_l3_ok
private def d683 : DesubTree := (DG 0 1)
private theorem d683_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 1).setP 1 1) d683 = true := rfl
private def d674_l1 : List DesubTree := d683 :: d674_l2
private theorem d674_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 1) 1 F 1 d674_l1 = true := checkDesubChildren_cons_of d683_ok d674_l2_ok
private def d684 : DesubTree := (DG 0 1)
private theorem d684_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 1).setP 1 0) d684 = true := rfl
private def d674_l0 : List DesubTree := d684 :: d674_l1
private theorem d674_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 1) 1 F 0 d674_l0 = true := checkDesubChildren_cons_of d684_ok d674_l1_ok
private def d674 : DesubTree := BP 1 d674_l0
private theorem d674_ok : checkDesubTree certSigmaS10Tbl st_3098 (A0.setS 0 1) d674 = true := checkDesubTree_branchP_of rfl d674_l0_ok
private def d602_l1 : List DesubTree := d674 :: d602_l2
private theorem d602_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 A0 0 T 1 d602_l1 = true := checkDesubChildren_cons_of d674_ok d602_l2_ok
private def d685_tl : List DesubTree := []
private theorem d685_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 0) 1 F 9 d685_tl = true := rfl
private def d686_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d686_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 8) 2 T 1 d686_tl = true := rfl
private def d687_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 3 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 8 1),(DL 7),(DL 7),(DG 8 1),(DL 7),(DG 8 1),(DG 8 1),(DL 7),(DL 7),(DL 7)])]
private theorem d687_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 8).setS 2 0) 3 F 6 d687_tl = true := rfl
private def d688 : DesubTree := (BS 3 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 8 1),(DL 7),(DL 7),(DG 8 1),(DL 7),(DG 8 1),(DG 8 1),(DL 7),(DL 7),(DL 7)])
private theorem d688_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 3 5) d688 = true := rfl
private def d687_l5 : List DesubTree := d688 :: d687_tl
private theorem d687_l5_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 8).setS 2 0) 3 F 5 d687_l5 = true := checkDesubChildren_cons_of d688_ok d687_tl_ok
private def d689 : DesubTree := (DG 2 1)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 3 4) d689 = true := rfl
private def d687_l4 : List DesubTree := d689 :: d687_l5
private theorem d687_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 8).setS 2 0) 3 F 4 d687_l4 = true := checkDesubChildren_cons_of d689_ok d687_l5_ok
private def d690 : DesubTree := (DG 2 1)
private theorem d690_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 3 3) d690 = true := rfl
private def d687_l3 : List DesubTree := d690 :: d687_l4
private theorem d687_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 8).setS 2 0) 3 F 3 d687_l3 = true := checkDesubChildren_cons_of d690_ok d687_l4_ok
private def d691 : DesubTree := (DG 2 1)
private theorem d691_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 3 2) d691 = true := rfl
private def d687_l2 : List DesubTree := d691 :: d687_l3
private theorem d687_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 8).setS 2 0) 3 F 2 d687_l2 = true := checkDesubChildren_cons_of d691_ok d687_l3_ok
private def d692 : DesubTree := (DG 2 1)
private theorem d692_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 3 1) d692 = true := rfl
private def d687_l1 : List DesubTree := d692 :: d687_l2
private theorem d687_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 8).setS 2 0) 3 F 1 d687_l1 = true := checkDesubChildren_cons_of d692_ok d687_l2_ok
private def d693 : DesubTree := (DG 2 1)
private theorem d693_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 3 0) d693 = true := rfl
private def d687_l0 : List DesubTree := d693 :: d687_l1
private theorem d687_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 8).setS 2 0) 3 F 0 d687_l0 = true := checkDesubChildren_cons_of d693_ok d687_l1_ok
private def d687 : DesubTree := BP 3 d687_l0
private theorem d687_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 8).setS 2 0) d687 = true := checkDesubTree_branchP_of rfl d687_l0_ok
private def d686_l0 : List DesubTree := d687 :: d686_tl
private theorem d686_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 8) 2 T 0 d686_l0 = true := checkDesubChildren_cons_of d687_ok d686_tl_ok
private def d686 : DesubTree := BS 2 d686_l0
private theorem d686_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 8) d686 = true := checkDesubTree_branchS_of rfl d686_l0_ok
private def d685_l8 : List DesubTree := d686 :: d685_tl
private theorem d685_l8_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 0) 1 F 8 d685_l8 = true := checkDesubChildren_cons_of d686_ok d685_tl_ok
private def d694 : DesubTree := (DG 0 1)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 7) d694 = true := rfl
private def d685_l7 : List DesubTree := d694 :: d685_l8
private theorem d685_l7_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 0) 1 F 7 d685_l7 = true := checkDesubChildren_cons_of d694_ok d685_l8_ok
private def d695 : DesubTree := (DG 0 1)
private theorem d695_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 6) d695 = true := rfl
private def d685_l6 : List DesubTree := d695 :: d685_l7
private theorem d685_l6_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 0) 1 F 6 d685_l6 = true := checkDesubChildren_cons_of d695_ok d685_l7_ok
private def d696_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d696_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 5) 2 T 1 d696_tl = true := rfl
private def d697_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 3 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 8 1),(DL 7),(DL 7),(DG 8 1),(DL 7),(DG 8 1),(DG 8 1),(DL 7),(DL 7),(DL 7)])]
private theorem d697_tl_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 5).setS 2 0) 3 F 6 d697_tl = true := rfl
private def d698 : DesubTree := (BS 3 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 8 1),(DL 7),(DL 7),(DG 8 1),(DL 7),(DG 8 1),(DG 8 1),(DL 7),(DL 7),(DL 7)])
private theorem d698_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 3 5) d698 = true := rfl
private def d697_l5 : List DesubTree := d698 :: d697_tl
private theorem d697_l5_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 5).setS 2 0) 3 F 5 d697_l5 = true := checkDesubChildren_cons_of d698_ok d697_tl_ok
private def d699 : DesubTree := (DG 2 1)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 3 4) d699 = true := rfl
private def d697_l4 : List DesubTree := d699 :: d697_l5
private theorem d697_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 5).setS 2 0) 3 F 4 d697_l4 = true := checkDesubChildren_cons_of d699_ok d697_l5_ok
private def d700 : DesubTree := (DG 2 1)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 3 3) d700 = true := rfl
private def d697_l3 : List DesubTree := d700 :: d697_l4
private theorem d697_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 5).setS 2 0) 3 F 3 d697_l3 = true := checkDesubChildren_cons_of d700_ok d697_l4_ok
private def d701 : DesubTree := (DG 2 1)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 3 2) d701 = true := rfl
private def d697_l2 : List DesubTree := d701 :: d697_l3
private theorem d697_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 5).setS 2 0) 3 F 2 d697_l2 = true := checkDesubChildren_cons_of d701_ok d697_l3_ok
private def d702 : DesubTree := (DG 2 1)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 3 1) d702 = true := rfl
private def d697_l1 : List DesubTree := d702 :: d697_l2
private theorem d697_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 5).setS 2 0) 3 F 1 d697_l1 = true := checkDesubChildren_cons_of d702_ok d697_l2_ok
private def d703 : DesubTree := (DG 2 1)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl st_3098 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 3 0) d703 = true := rfl
private def d697_l0 : List DesubTree := d703 :: d697_l1
private theorem d697_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 5).setS 2 0) 3 F 0 d697_l0 = true := checkDesubChildren_cons_of d703_ok d697_l1_ok
private def d697 : DesubTree := BP 3 d697_l0
private theorem d697_ok : checkDesubTree certSigmaS10Tbl st_3098 (((A0.setS 0 0).setP 1 5).setS 2 0) d697 = true := checkDesubTree_branchP_of rfl d697_l0_ok
private def d696_l0 : List DesubTree := d697 :: d696_tl
private theorem d696_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 5) 2 T 0 d696_l0 = true := checkDesubChildren_cons_of d697_ok d696_tl_ok
private def d696 : DesubTree := BS 2 d696_l0
private theorem d696_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 5) d696 = true := checkDesubTree_branchS_of rfl d696_l0_ok
private def d685_l5 : List DesubTree := d696 :: d685_l6
private theorem d685_l5_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 0) 1 F 5 d685_l5 = true := checkDesubChildren_cons_of d696_ok d685_l6_ok
private def d704 : DesubTree := (DG 0 1)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 4) d704 = true := rfl
private def d685_l4 : List DesubTree := d704 :: d685_l5
private theorem d685_l4_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 0) 1 F 4 d685_l4 = true := checkDesubChildren_cons_of d704_ok d685_l5_ok
private def d705 : DesubTree := (DG 0 1)
private theorem d705_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 3) d705 = true := rfl
private def d685_l3 : List DesubTree := d705 :: d685_l4
private theorem d685_l3_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 0) 1 F 3 d685_l3 = true := checkDesubChildren_cons_of d705_ok d685_l4_ok
private def d706 : DesubTree := (DG 0 1)
private theorem d706_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 2) d706 = true := rfl
private def d685_l2 : List DesubTree := d706 :: d685_l3
private theorem d685_l2_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 0) 1 F 2 d685_l2 = true := checkDesubChildren_cons_of d706_ok d685_l3_ok
private def d707 : DesubTree := (DG 0 1)
private theorem d707_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 1) d707 = true := rfl
private def d685_l1 : List DesubTree := d707 :: d685_l2
private theorem d685_l1_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 0) 1 F 1 d685_l1 = true := checkDesubChildren_cons_of d707_ok d685_l2_ok
private def d708 : DesubTree := (DG 0 1)
private theorem d708_ok : checkDesubTree certSigmaS10Tbl st_3098 ((A0.setS 0 0).setP 1 0) d708 = true := rfl
private def d685_l0 : List DesubTree := d708 :: d685_l1
private theorem d685_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 (A0.setS 0 0) 1 F 0 d685_l0 = true := checkDesubChildren_cons_of d708_ok d685_l1_ok
private def d685 : DesubTree := BP 1 d685_l0
private theorem d685_ok : checkDesubTree certSigmaS10Tbl st_3098 (A0.setS 0 0) d685 = true := checkDesubTree_branchP_of rfl d685_l0_ok
private def d602_l0 : List DesubTree := d685 :: d602_l1
private theorem d602_l0_ok : checkDesubChildren certSigmaS10Tbl st_3098 A0 0 T 0 d602_l0 = true := checkDesubChildren_cons_of d685_ok d602_l1_ok
private def d602 : DesubTree := BS 0 d602_l0
private theorem d602_ok : checkDesubTree certSigmaS10Tbl st_3098 A0 d602 = true := checkDesubTree_branchS_of rfl d602_l0_ok
private theorem st_3098_ok : ∃ st mv, certSigmaS10Tbl.get 3098 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3098) (mv := MD d602) rfl (checkSigmaMove_desub_of rfl d602_ok)

private def st_3099 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d709_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d709_tl_ok : checkDesubChildren certSigmaS10Tbl st_3099 A0 0 T 2 d709_tl = true := rfl
private def d710_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d710_tl_ok : checkDesubChildren certSigmaS10Tbl st_3099 (A0.setS 0 1) 2 F 4 d710_tl = true := rfl
private def d711_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3629 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d711_tl_ok : checkDesubChildren certSigmaS10Tbl st_3099 ((A0.setS 0 1).setP 2 3) 1 T 0 d711_tl = true := rfl
private def d711 : DesubTree := BS 1 d711_tl
private theorem d711_ok : checkDesubTree certSigmaS10Tbl st_3099 ((A0.setS 0 1).setP 2 3) d711 = true := checkDesubTree_branchS_of rfl d711_tl_ok
private def d710_l3 : List DesubTree := d711 :: d710_tl
private theorem d710_l3_ok : checkDesubChildren certSigmaS10Tbl st_3099 (A0.setS 0 1) 2 F 3 d710_l3 = true := checkDesubChildren_cons_of d711_ok d710_tl_ok
private def d712 : DesubTree := (DG 3 1)
private theorem d712_ok : checkDesubTree certSigmaS10Tbl st_3099 ((A0.setS 0 1).setP 2 2) d712 = true := rfl
private def d710_l2 : List DesubTree := d712 :: d710_l3
private theorem d710_l2_ok : checkDesubChildren certSigmaS10Tbl st_3099 (A0.setS 0 1) 2 F 2 d710_l2 = true := checkDesubChildren_cons_of d712_ok d710_l3_ok
private def d713 : DesubTree := (DG 3 1)
private theorem d713_ok : checkDesubTree certSigmaS10Tbl st_3099 ((A0.setS 0 1).setP 2 1) d713 = true := rfl
private def d710_l1 : List DesubTree := d713 :: d710_l2
private theorem d710_l1_ok : checkDesubChildren certSigmaS10Tbl st_3099 (A0.setS 0 1) 2 F 1 d710_l1 = true := checkDesubChildren_cons_of d713_ok d710_l2_ok
private def d714 : DesubTree := (DG 3 1)
private theorem d714_ok : checkDesubTree certSigmaS10Tbl st_3099 ((A0.setS 0 1).setP 2 0) d714 = true := rfl
private def d710_l0 : List DesubTree := d714 :: d710_l1
private theorem d710_l0_ok : checkDesubChildren certSigmaS10Tbl st_3099 (A0.setS 0 1) 2 F 0 d710_l0 = true := checkDesubChildren_cons_of d714_ok d710_l1_ok
private def d710 : DesubTree := BP 2 d710_l0
private theorem d710_ok : checkDesubTree certSigmaS10Tbl st_3099 (A0.setS 0 1) d710 = true := checkDesubTree_branchP_of rfl d710_l0_ok
private def d709_l1 : List DesubTree := d710 :: d709_tl
private theorem d709_l1_ok : checkDesubChildren certSigmaS10Tbl st_3099 A0 0 T 1 d709_l1 = true := checkDesubChildren_cons_of d710_ok d709_tl_ok
private def d715 : DesubTree := (DL 0)
private theorem d715_ok : checkDesubTree certSigmaS10Tbl st_3099 (A0.setS 0 0) d715 = true := rfl
private def d709_l0 : List DesubTree := d715 :: d709_l1
private theorem d709_l0_ok : checkDesubChildren certSigmaS10Tbl st_3099 A0 0 T 0 d709_l0 = true := checkDesubChildren_cons_of d715_ok d709_l1_ok
private def d709 : DesubTree := BS 0 d709_l0
private theorem d709_ok : checkDesubTree certSigmaS10Tbl st_3099 A0 d709 = true := checkDesubTree_branchS_of rfl d709_l0_ok
private theorem st_3099_ok : ∃ st mv, certSigmaS10Tbl.get 3099 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3099) (mv := MD d709) rfl (checkSigmaMove_desub_of rfl d709_ok)

private def st_3100 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d716_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d716_tl_ok : checkDesubChildren certSigmaS10Tbl st_3100 A0 0 T 2 d716_tl = true := rfl
private def d717_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d717_tl_ok : checkDesubChildren certSigmaS10Tbl st_3100 (A0.setS 0 1) 2 F 4 d717_tl = true := rfl
private def d718_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d718_tl_ok : checkDesubChildren certSigmaS10Tbl st_3100 ((A0.setS 0 1).setP 2 3) 1 T 0 d718_tl = true := rfl
private def d718 : DesubTree := BS 1 d718_tl
private theorem d718_ok : checkDesubTree certSigmaS10Tbl st_3100 ((A0.setS 0 1).setP 2 3) d718 = true := checkDesubTree_branchS_of rfl d718_tl_ok
private def d717_l3 : List DesubTree := d718 :: d717_tl
private theorem d717_l3_ok : checkDesubChildren certSigmaS10Tbl st_3100 (A0.setS 0 1) 2 F 3 d717_l3 = true := checkDesubChildren_cons_of d718_ok d717_tl_ok
private def d719 : DesubTree := (DG 3 1)
private theorem d719_ok : checkDesubTree certSigmaS10Tbl st_3100 ((A0.setS 0 1).setP 2 2) d719 = true := rfl
private def d717_l2 : List DesubTree := d719 :: d717_l3
private theorem d717_l2_ok : checkDesubChildren certSigmaS10Tbl st_3100 (A0.setS 0 1) 2 F 2 d717_l2 = true := checkDesubChildren_cons_of d719_ok d717_l3_ok
private def d720 : DesubTree := (DG 3 1)
private theorem d720_ok : checkDesubTree certSigmaS10Tbl st_3100 ((A0.setS 0 1).setP 2 1) d720 = true := rfl
private def d717_l1 : List DesubTree := d720 :: d717_l2
private theorem d717_l1_ok : checkDesubChildren certSigmaS10Tbl st_3100 (A0.setS 0 1) 2 F 1 d717_l1 = true := checkDesubChildren_cons_of d720_ok d717_l2_ok
private def d721 : DesubTree := (DG 3 1)
private theorem d721_ok : checkDesubTree certSigmaS10Tbl st_3100 ((A0.setS 0 1).setP 2 0) d721 = true := rfl
private def d717_l0 : List DesubTree := d721 :: d717_l1
private theorem d717_l0_ok : checkDesubChildren certSigmaS10Tbl st_3100 (A0.setS 0 1) 2 F 0 d717_l0 = true := checkDesubChildren_cons_of d721_ok d717_l1_ok
private def d717 : DesubTree := BP 2 d717_l0
private theorem d717_ok : checkDesubTree certSigmaS10Tbl st_3100 (A0.setS 0 1) d717 = true := checkDesubTree_branchP_of rfl d717_l0_ok
private def d716_l1 : List DesubTree := d717 :: d716_tl
private theorem d716_l1_ok : checkDesubChildren certSigmaS10Tbl st_3100 A0 0 T 1 d716_l1 = true := checkDesubChildren_cons_of d717_ok d716_tl_ok
private def d722 : DesubTree := (DL 0)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl st_3100 (A0.setS 0 0) d722 = true := rfl
private def d716_l0 : List DesubTree := d722 :: d716_l1
private theorem d716_l0_ok : checkDesubChildren certSigmaS10Tbl st_3100 A0 0 T 0 d716_l0 = true := checkDesubChildren_cons_of d722_ok d716_l1_ok
private def d716 : DesubTree := BS 0 d716_l0
private theorem d716_ok : checkDesubTree certSigmaS10Tbl st_3100 A0 d716 = true := checkDesubTree_branchS_of rfl d716_l0_ok
private theorem st_3100_ok : ∃ st mv, certSigmaS10Tbl.get 3100 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3100) (mv := MD d716) rfl (checkSigmaMove_desub_of rfl d716_ok)

private def st_3101 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d723_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d723_tl_ok : checkDesubChildren certSigmaS10Tbl st_3101 A0 0 T 2 d723_tl = true := rfl
private def d724_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d724_tl_ok : checkDesubChildren certSigmaS10Tbl st_3101 (A0.setS 0 1) 2 F 4 d724_tl = true := rfl
private def d725_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d725_tl_ok : checkDesubChildren certSigmaS10Tbl st_3101 ((A0.setS 0 1).setP 2 3) 1 T 0 d725_tl = true := rfl
private def d725 : DesubTree := BS 1 d725_tl
private theorem d725_ok : checkDesubTree certSigmaS10Tbl st_3101 ((A0.setS 0 1).setP 2 3) d725 = true := checkDesubTree_branchS_of rfl d725_tl_ok
private def d724_l3 : List DesubTree := d725 :: d724_tl
private theorem d724_l3_ok : checkDesubChildren certSigmaS10Tbl st_3101 (A0.setS 0 1) 2 F 3 d724_l3 = true := checkDesubChildren_cons_of d725_ok d724_tl_ok
private def d726 : DesubTree := (DG 3 1)
private theorem d726_ok : checkDesubTree certSigmaS10Tbl st_3101 ((A0.setS 0 1).setP 2 2) d726 = true := rfl
private def d724_l2 : List DesubTree := d726 :: d724_l3
private theorem d724_l2_ok : checkDesubChildren certSigmaS10Tbl st_3101 (A0.setS 0 1) 2 F 2 d724_l2 = true := checkDesubChildren_cons_of d726_ok d724_l3_ok
private def d727 : DesubTree := (DG 3 1)
private theorem d727_ok : checkDesubTree certSigmaS10Tbl st_3101 ((A0.setS 0 1).setP 2 1) d727 = true := rfl
private def d724_l1 : List DesubTree := d727 :: d724_l2
private theorem d724_l1_ok : checkDesubChildren certSigmaS10Tbl st_3101 (A0.setS 0 1) 2 F 1 d724_l1 = true := checkDesubChildren_cons_of d727_ok d724_l2_ok
private def d728 : DesubTree := (DG 3 1)
private theorem d728_ok : checkDesubTree certSigmaS10Tbl st_3101 ((A0.setS 0 1).setP 2 0) d728 = true := rfl
private def d724_l0 : List DesubTree := d728 :: d724_l1
private theorem d724_l0_ok : checkDesubChildren certSigmaS10Tbl st_3101 (A0.setS 0 1) 2 F 0 d724_l0 = true := checkDesubChildren_cons_of d728_ok d724_l1_ok
private def d724 : DesubTree := BP 2 d724_l0
private theorem d724_ok : checkDesubTree certSigmaS10Tbl st_3101 (A0.setS 0 1) d724 = true := checkDesubTree_branchP_of rfl d724_l0_ok
private def d723_l1 : List DesubTree := d724 :: d723_tl
private theorem d723_l1_ok : checkDesubChildren certSigmaS10Tbl st_3101 A0 0 T 1 d723_l1 = true := checkDesubChildren_cons_of d724_ok d723_tl_ok
private def d729 : DesubTree := (DL 0)
private theorem d729_ok : checkDesubTree certSigmaS10Tbl st_3101 (A0.setS 0 0) d729 = true := rfl
private def d723_l0 : List DesubTree := d729 :: d723_l1
private theorem d723_l0_ok : checkDesubChildren certSigmaS10Tbl st_3101 A0 0 T 0 d723_l0 = true := checkDesubChildren_cons_of d729_ok d723_l1_ok
private def d723 : DesubTree := BS 0 d723_l0
private theorem d723_ok : checkDesubTree certSigmaS10Tbl st_3101 A0 d723 = true := checkDesubTree_branchS_of rfl d723_l0_ok
private theorem st_3101_ok : ∃ st mv, certSigmaS10Tbl.get 3101 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3101) (mv := MD d723) rfl (checkSigmaMove_desub_of rfl d723_ok)

private def st_3102 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d730_tl : List DesubTree := [(DL 0)]
private theorem d730_tl_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 10 d730_tl = true := rfl
private def d731_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d731_tl_ok : checkDesubChildren certSigmaS10Tbl st_3102 (A0.setS 0 9) 1 F 4 d731_tl = true := rfl
private def d732_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 3),(BS 2 [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 767 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d732_tl_ok : checkDesubChildren certSigmaS10Tbl st_3102 ((A0.setS 0 9).setP 1 3) 2 F 0 d732_tl = true := rfl
private def d732 : DesubTree := BP 2 d732_tl
private theorem d732_ok : checkDesubTree certSigmaS10Tbl st_3102 ((A0.setS 0 9).setP 1 3) d732 = true := checkDesubTree_branchP_of rfl d732_tl_ok
private def d731_l3 : List DesubTree := d732 :: d731_tl
private theorem d731_l3_ok : checkDesubChildren certSigmaS10Tbl st_3102 (A0.setS 0 9) 1 F 3 d731_l3 = true := checkDesubChildren_cons_of d732_ok d731_tl_ok
private def d733 : DesubTree := (DG 1 1)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl st_3102 ((A0.setS 0 9).setP 1 2) d733 = true := rfl
private def d731_l2 : List DesubTree := d733 :: d731_l3
private theorem d731_l2_ok : checkDesubChildren certSigmaS10Tbl st_3102 (A0.setS 0 9) 1 F 2 d731_l2 = true := checkDesubChildren_cons_of d733_ok d731_l3_ok
private def d734 : DesubTree := (DG 1 1)
private theorem d734_ok : checkDesubTree certSigmaS10Tbl st_3102 ((A0.setS 0 9).setP 1 1) d734 = true := rfl
private def d731_l1 : List DesubTree := d734 :: d731_l2
private theorem d731_l1_ok : checkDesubChildren certSigmaS10Tbl st_3102 (A0.setS 0 9) 1 F 1 d731_l1 = true := checkDesubChildren_cons_of d734_ok d731_l2_ok
private def d735 : DesubTree := (DG 1 1)
private theorem d735_ok : checkDesubTree certSigmaS10Tbl st_3102 ((A0.setS 0 9).setP 1 0) d735 = true := rfl
private def d731_l0 : List DesubTree := d735 :: d731_l1
private theorem d731_l0_ok : checkDesubChildren certSigmaS10Tbl st_3102 (A0.setS 0 9) 1 F 0 d731_l0 = true := checkDesubChildren_cons_of d735_ok d731_l1_ok
private def d731 : DesubTree := BP 1 d731_l0
private theorem d731_ok : checkDesubTree certSigmaS10Tbl st_3102 (A0.setS 0 9) d731 = true := checkDesubTree_branchP_of rfl d731_l0_ok
private def d730_l9 : List DesubTree := d731 :: d730_tl
private theorem d730_l9_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 9 d730_l9 = true := checkDesubChildren_cons_of d731_ok d730_tl_ok
private def d736 : DesubTree := (DL 0)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl st_3102 (A0.setS 0 8) d736 = true := rfl
private def d730_l8 : List DesubTree := d736 :: d730_l9
private theorem d730_l8_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 8 d730_l8 = true := checkDesubChildren_cons_of d736_ok d730_l9_ok
private def d737 : DesubTree := (DL 0)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl st_3102 (A0.setS 0 7) d737 = true := rfl
private def d730_l7 : List DesubTree := d737 :: d730_l8
private theorem d730_l7_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 7 d730_l7 = true := checkDesubChildren_cons_of d737_ok d730_l8_ok
private def d738 : DesubTree := (DL 0)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl st_3102 (A0.setS 0 6) d738 = true := rfl
private def d730_l6 : List DesubTree := d738 :: d730_l7
private theorem d730_l6_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 6 d730_l6 = true := checkDesubChildren_cons_of d738_ok d730_l7_ok
private def d739 : DesubTree := (DL 0)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl st_3102 (A0.setS 0 5) d739 = true := rfl
private def d730_l5 : List DesubTree := d739 :: d730_l6
private theorem d730_l5_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 5 d730_l5 = true := checkDesubChildren_cons_of d739_ok d730_l6_ok
private def d740 : DesubTree := (DL 0)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl st_3102 (A0.setS 0 4) d740 = true := rfl
private def d730_l4 : List DesubTree := d740 :: d730_l5
private theorem d730_l4_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 4 d730_l4 = true := checkDesubChildren_cons_of d740_ok d730_l5_ok
private def d741 : DesubTree := (DL 0)
private theorem d741_ok : checkDesubTree certSigmaS10Tbl st_3102 (A0.setS 0 3) d741 = true := rfl
private def d730_l3 : List DesubTree := d741 :: d730_l4
private theorem d730_l3_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 3 d730_l3 = true := checkDesubChildren_cons_of d741_ok d730_l4_ok
private def d742 : DesubTree := (DL 0)
private theorem d742_ok : checkDesubTree certSigmaS10Tbl st_3102 (A0.setS 0 2) d742 = true := rfl
private def d730_l2 : List DesubTree := d742 :: d730_l3
private theorem d730_l2_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 2 d730_l2 = true := checkDesubChildren_cons_of d742_ok d730_l3_ok
private def d743 : DesubTree := (DL 0)
private theorem d743_ok : checkDesubTree certSigmaS10Tbl st_3102 (A0.setS 0 1) d743 = true := rfl
private def d730_l1 : List DesubTree := d743 :: d730_l2
private theorem d730_l1_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 1 d730_l1 = true := checkDesubChildren_cons_of d743_ok d730_l2_ok
private def d744 : DesubTree := (DL 0)
private theorem d744_ok : checkDesubTree certSigmaS10Tbl st_3102 (A0.setS 0 0) d744 = true := rfl
private def d730_l0 : List DesubTree := d744 :: d730_l1
private theorem d730_l0_ok : checkDesubChildren certSigmaS10Tbl st_3102 A0 0 T 0 d730_l0 = true := checkDesubChildren_cons_of d744_ok d730_l1_ok
private def d730 : DesubTree := BS 0 d730_l0
private theorem d730_ok : checkDesubTree certSigmaS10Tbl st_3102 A0 d730 = true := checkDesubTree_branchS_of rfl d730_l0_ok
private theorem st_3102_ok : ∃ st mv, certSigmaS10Tbl.get 3102 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3102) (mv := MD d730) rfl (checkSigmaMove_desub_of rfl d730_ok)

private def st_3103 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d745_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3652 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d745_tl_ok : checkDesubChildren certSigmaS10Tbl st_3103 A0 0 T 0 d745_tl = true := rfl
private def d745 : DesubTree := BS 0 d745_tl
private theorem d745_ok : checkDesubTree certSigmaS10Tbl st_3103 A0 d745 = true := checkDesubTree_branchS_of rfl d745_tl_ok
private theorem st_3103_ok : ∃ st mv, certSigmaS10Tbl.get 3103 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3103) (mv := MD d745) rfl (checkSigmaMove_desub_of rfl d745_ok)

private def st_3104 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d746_tl : List DesubTree := [(DL 0)]
private theorem d746_tl_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 10 d746_tl = true := rfl
private def d747_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d747_tl_ok : checkDesubChildren certSigmaS10Tbl st_3104 (A0.setS 0 9) 1 F 4 d747_tl = true := rfl
private def d748_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 3),(BS 2 [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3702 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d748_tl_ok : checkDesubChildren certSigmaS10Tbl st_3104 ((A0.setS 0 9).setP 1 3) 2 F 0 d748_tl = true := rfl
private def d748 : DesubTree := BP 2 d748_tl
private theorem d748_ok : checkDesubTree certSigmaS10Tbl st_3104 ((A0.setS 0 9).setP 1 3) d748 = true := checkDesubTree_branchP_of rfl d748_tl_ok
private def d747_l3 : List DesubTree := d748 :: d747_tl
private theorem d747_l3_ok : checkDesubChildren certSigmaS10Tbl st_3104 (A0.setS 0 9) 1 F 3 d747_l3 = true := checkDesubChildren_cons_of d748_ok d747_tl_ok
private def d749 : DesubTree := (DG 1 1)
private theorem d749_ok : checkDesubTree certSigmaS10Tbl st_3104 ((A0.setS 0 9).setP 1 2) d749 = true := rfl
private def d747_l2 : List DesubTree := d749 :: d747_l3
private theorem d747_l2_ok : checkDesubChildren certSigmaS10Tbl st_3104 (A0.setS 0 9) 1 F 2 d747_l2 = true := checkDesubChildren_cons_of d749_ok d747_l3_ok
private def d750 : DesubTree := (DG 1 1)
private theorem d750_ok : checkDesubTree certSigmaS10Tbl st_3104 ((A0.setS 0 9).setP 1 1) d750 = true := rfl
private def d747_l1 : List DesubTree := d750 :: d747_l2
private theorem d747_l1_ok : checkDesubChildren certSigmaS10Tbl st_3104 (A0.setS 0 9) 1 F 1 d747_l1 = true := checkDesubChildren_cons_of d750_ok d747_l2_ok
private def d751 : DesubTree := (DG 1 1)
private theorem d751_ok : checkDesubTree certSigmaS10Tbl st_3104 ((A0.setS 0 9).setP 1 0) d751 = true := rfl
private def d747_l0 : List DesubTree := d751 :: d747_l1
private theorem d747_l0_ok : checkDesubChildren certSigmaS10Tbl st_3104 (A0.setS 0 9) 1 F 0 d747_l0 = true := checkDesubChildren_cons_of d751_ok d747_l1_ok
private def d747 : DesubTree := BP 1 d747_l0
private theorem d747_ok : checkDesubTree certSigmaS10Tbl st_3104 (A0.setS 0 9) d747 = true := checkDesubTree_branchP_of rfl d747_l0_ok
private def d746_l9 : List DesubTree := d747 :: d746_tl
private theorem d746_l9_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 9 d746_l9 = true := checkDesubChildren_cons_of d747_ok d746_tl_ok
private def d752 : DesubTree := (DL 0)
private theorem d752_ok : checkDesubTree certSigmaS10Tbl st_3104 (A0.setS 0 8) d752 = true := rfl
private def d746_l8 : List DesubTree := d752 :: d746_l9
private theorem d746_l8_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 8 d746_l8 = true := checkDesubChildren_cons_of d752_ok d746_l9_ok
private def d753 : DesubTree := (DL 0)
private theorem d753_ok : checkDesubTree certSigmaS10Tbl st_3104 (A0.setS 0 7) d753 = true := rfl
private def d746_l7 : List DesubTree := d753 :: d746_l8
private theorem d746_l7_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 7 d746_l7 = true := checkDesubChildren_cons_of d753_ok d746_l8_ok
private def d754 : DesubTree := (DL 0)
private theorem d754_ok : checkDesubTree certSigmaS10Tbl st_3104 (A0.setS 0 6) d754 = true := rfl
private def d746_l6 : List DesubTree := d754 :: d746_l7
private theorem d746_l6_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 6 d746_l6 = true := checkDesubChildren_cons_of d754_ok d746_l7_ok
private def d755 : DesubTree := (DL 0)
private theorem d755_ok : checkDesubTree certSigmaS10Tbl st_3104 (A0.setS 0 5) d755 = true := rfl
private def d746_l5 : List DesubTree := d755 :: d746_l6
private theorem d746_l5_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 5 d746_l5 = true := checkDesubChildren_cons_of d755_ok d746_l6_ok
private def d756 : DesubTree := (DL 0)
private theorem d756_ok : checkDesubTree certSigmaS10Tbl st_3104 (A0.setS 0 4) d756 = true := rfl
private def d746_l4 : List DesubTree := d756 :: d746_l5
private theorem d746_l4_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 4 d746_l4 = true := checkDesubChildren_cons_of d756_ok d746_l5_ok
private def d757 : DesubTree := (DL 0)
private theorem d757_ok : checkDesubTree certSigmaS10Tbl st_3104 (A0.setS 0 3) d757 = true := rfl
private def d746_l3 : List DesubTree := d757 :: d746_l4
private theorem d746_l3_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 3 d746_l3 = true := checkDesubChildren_cons_of d757_ok d746_l4_ok
private def d758 : DesubTree := (DL 0)
private theorem d758_ok : checkDesubTree certSigmaS10Tbl st_3104 (A0.setS 0 2) d758 = true := rfl
private def d746_l2 : List DesubTree := d758 :: d746_l3
private theorem d746_l2_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 2 d746_l2 = true := checkDesubChildren_cons_of d758_ok d746_l3_ok
private def d759 : DesubTree := (DL 0)
private theorem d759_ok : checkDesubTree certSigmaS10Tbl st_3104 (A0.setS 0 1) d759 = true := rfl
private def d746_l1 : List DesubTree := d759 :: d746_l2
private theorem d746_l1_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 1 d746_l1 = true := checkDesubChildren_cons_of d759_ok d746_l2_ok
private def d760 : DesubTree := (DL 0)
private theorem d760_ok : checkDesubTree certSigmaS10Tbl st_3104 (A0.setS 0 0) d760 = true := rfl
private def d746_l0 : List DesubTree := d760 :: d746_l1
private theorem d746_l0_ok : checkDesubChildren certSigmaS10Tbl st_3104 A0 0 T 0 d746_l0 = true := checkDesubChildren_cons_of d760_ok d746_l1_ok
private def d746 : DesubTree := BS 0 d746_l0
private theorem d746_ok : checkDesubTree certSigmaS10Tbl st_3104 A0 d746 = true := checkDesubTree_branchS_of rfl d746_l0_ok
private theorem st_3104_ok : ∃ st mv, certSigmaS10Tbl.get 3104 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3104) (mv := MD d746) rfl (checkSigmaMove_desub_of rfl d746_ok)

private def st_3105 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d761_tl : List DesubTree := [(DL 0)]
private theorem d761_tl_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 10 d761_tl = true := rfl
private def d762_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d762_tl_ok : checkDesubChildren certSigmaS10Tbl st_3105 (A0.setS 0 9) 1 F 4 d762_tl = true := rfl
private def d763_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 705 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d763_tl_ok : checkDesubChildren certSigmaS10Tbl st_3105 ((A0.setS 0 9).setP 1 3) 2 T 0 d763_tl = true := rfl
private def d763 : DesubTree := BS 2 d763_tl
private theorem d763_ok : checkDesubTree certSigmaS10Tbl st_3105 ((A0.setS 0 9).setP 1 3) d763 = true := checkDesubTree_branchS_of rfl d763_tl_ok
private def d762_l3 : List DesubTree := d763 :: d762_tl
private theorem d762_l3_ok : checkDesubChildren certSigmaS10Tbl st_3105 (A0.setS 0 9) 1 F 3 d762_l3 = true := checkDesubChildren_cons_of d763_ok d762_tl_ok
private def d764 : DesubTree := (DG 2 1)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl st_3105 ((A0.setS 0 9).setP 1 2) d764 = true := rfl
private def d762_l2 : List DesubTree := d764 :: d762_l3
private theorem d762_l2_ok : checkDesubChildren certSigmaS10Tbl st_3105 (A0.setS 0 9) 1 F 2 d762_l2 = true := checkDesubChildren_cons_of d764_ok d762_l3_ok
private def d765 : DesubTree := (DG 2 1)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl st_3105 ((A0.setS 0 9).setP 1 1) d765 = true := rfl
private def d762_l1 : List DesubTree := d765 :: d762_l2
private theorem d762_l1_ok : checkDesubChildren certSigmaS10Tbl st_3105 (A0.setS 0 9) 1 F 1 d762_l1 = true := checkDesubChildren_cons_of d765_ok d762_l2_ok
private def d766 : DesubTree := (DG 2 1)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl st_3105 ((A0.setS 0 9).setP 1 0) d766 = true := rfl
private def d762_l0 : List DesubTree := d766 :: d762_l1
private theorem d762_l0_ok : checkDesubChildren certSigmaS10Tbl st_3105 (A0.setS 0 9) 1 F 0 d762_l0 = true := checkDesubChildren_cons_of d766_ok d762_l1_ok
private def d762 : DesubTree := BP 1 d762_l0
private theorem d762_ok : checkDesubTree certSigmaS10Tbl st_3105 (A0.setS 0 9) d762 = true := checkDesubTree_branchP_of rfl d762_l0_ok
private def d761_l9 : List DesubTree := d762 :: d761_tl
private theorem d761_l9_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 9 d761_l9 = true := checkDesubChildren_cons_of d762_ok d761_tl_ok
private def d767 : DesubTree := (DL 0)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl st_3105 (A0.setS 0 8) d767 = true := rfl
private def d761_l8 : List DesubTree := d767 :: d761_l9
private theorem d761_l8_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 8 d761_l8 = true := checkDesubChildren_cons_of d767_ok d761_l9_ok
private def d768 : DesubTree := (DL 0)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl st_3105 (A0.setS 0 7) d768 = true := rfl
private def d761_l7 : List DesubTree := d768 :: d761_l8
private theorem d761_l7_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 7 d761_l7 = true := checkDesubChildren_cons_of d768_ok d761_l8_ok
private def d769 : DesubTree := (DL 0)
private theorem d769_ok : checkDesubTree certSigmaS10Tbl st_3105 (A0.setS 0 6) d769 = true := rfl
private def d761_l6 : List DesubTree := d769 :: d761_l7
private theorem d761_l6_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 6 d761_l6 = true := checkDesubChildren_cons_of d769_ok d761_l7_ok
private def d770 : DesubTree := (DL 0)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl st_3105 (A0.setS 0 5) d770 = true := rfl
private def d761_l5 : List DesubTree := d770 :: d761_l6
private theorem d761_l5_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 5 d761_l5 = true := checkDesubChildren_cons_of d770_ok d761_l6_ok
private def d771 : DesubTree := (DL 0)
private theorem d771_ok : checkDesubTree certSigmaS10Tbl st_3105 (A0.setS 0 4) d771 = true := rfl
private def d761_l4 : List DesubTree := d771 :: d761_l5
private theorem d761_l4_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 4 d761_l4 = true := checkDesubChildren_cons_of d771_ok d761_l5_ok
private def d772 : DesubTree := (DL 0)
private theorem d772_ok : checkDesubTree certSigmaS10Tbl st_3105 (A0.setS 0 3) d772 = true := rfl
private def d761_l3 : List DesubTree := d772 :: d761_l4
private theorem d761_l3_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 3 d761_l3 = true := checkDesubChildren_cons_of d772_ok d761_l4_ok
private def d773 : DesubTree := (DL 0)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl st_3105 (A0.setS 0 2) d773 = true := rfl
private def d761_l2 : List DesubTree := d773 :: d761_l3
private theorem d761_l2_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 2 d761_l2 = true := checkDesubChildren_cons_of d773_ok d761_l3_ok
private def d774 : DesubTree := (DL 0)
private theorem d774_ok : checkDesubTree certSigmaS10Tbl st_3105 (A0.setS 0 1) d774 = true := rfl
private def d761_l1 : List DesubTree := d774 :: d761_l2
private theorem d761_l1_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 1 d761_l1 = true := checkDesubChildren_cons_of d774_ok d761_l2_ok
private def d775 : DesubTree := (DL 0)
private theorem d775_ok : checkDesubTree certSigmaS10Tbl st_3105 (A0.setS 0 0) d775 = true := rfl
private def d761_l0 : List DesubTree := d775 :: d761_l1
private theorem d761_l0_ok : checkDesubChildren certSigmaS10Tbl st_3105 A0 0 T 0 d761_l0 = true := checkDesubChildren_cons_of d775_ok d761_l1_ok
private def d761 : DesubTree := BS 0 d761_l0
private theorem d761_ok : checkDesubTree certSigmaS10Tbl st_3105 A0 d761 = true := checkDesubTree_branchS_of rfl d761_l0_ok
private theorem st_3105_ok : ∃ st mv, certSigmaS10Tbl.get 3105 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3105) (mv := MD d761) rfl (checkSigmaMove_desub_of rfl d761_ok)

private def st_3106 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d776_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DN (SW 697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d776_tl_ok : checkDesubChildren certSigmaS10Tbl st_3106 A0 0 T 0 d776_tl = true := rfl
private def d776 : DesubTree := BS 0 d776_tl
private theorem d776_ok : checkDesubTree certSigmaS10Tbl st_3106 A0 d776 = true := checkDesubTree_branchS_of rfl d776_tl_ok
private theorem st_3106_ok : ∃ st mv, certSigmaS10Tbl.get 3106 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3106) (mv := MD d776) rfl (checkSigmaMove_desub_of rfl d776_ok)

private def st_3107 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d777_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 699 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d777_tl_ok : checkDesubChildren certSigmaS10Tbl st_3107 A0 0 T 0 d777_tl = true := rfl
private def d777 : DesubTree := BS 0 d777_tl
private theorem d777_ok : checkDesubTree certSigmaS10Tbl st_3107 A0 d777 = true := checkDesubTree_branchS_of rfl d777_tl_ok
private theorem st_3107_ok : ∃ st mv, certSigmaS10Tbl.get 3107 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3107) (mv := MD d777) rfl (checkSigmaMove_desub_of rfl d777_ok)

private def st_3108 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d778_tl : List DesubTree := [(DL 0)]
private theorem d778_tl_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 10 d778_tl = true := rfl
private def d779_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d779_tl_ok : checkDesubChildren certSigmaS10Tbl st_3108 (A0.setS 0 9) 1 F 4 d779_tl = true := rfl
private def d780_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 3644 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d780_tl_ok : checkDesubChildren certSigmaS10Tbl st_3108 ((A0.setS 0 9).setP 1 3) 2 T 0 d780_tl = true := rfl
private def d780 : DesubTree := BS 2 d780_tl
private theorem d780_ok : checkDesubTree certSigmaS10Tbl st_3108 ((A0.setS 0 9).setP 1 3) d780 = true := checkDesubTree_branchS_of rfl d780_tl_ok
private def d779_l3 : List DesubTree := d780 :: d779_tl
private theorem d779_l3_ok : checkDesubChildren certSigmaS10Tbl st_3108 (A0.setS 0 9) 1 F 3 d779_l3 = true := checkDesubChildren_cons_of d780_ok d779_tl_ok
private def d781 : DesubTree := (DG 2 1)
private theorem d781_ok : checkDesubTree certSigmaS10Tbl st_3108 ((A0.setS 0 9).setP 1 2) d781 = true := rfl
private def d779_l2 : List DesubTree := d781 :: d779_l3
private theorem d779_l2_ok : checkDesubChildren certSigmaS10Tbl st_3108 (A0.setS 0 9) 1 F 2 d779_l2 = true := checkDesubChildren_cons_of d781_ok d779_l3_ok
private def d782 : DesubTree := (DG 2 1)
private theorem d782_ok : checkDesubTree certSigmaS10Tbl st_3108 ((A0.setS 0 9).setP 1 1) d782 = true := rfl
private def d779_l1 : List DesubTree := d782 :: d779_l2
private theorem d779_l1_ok : checkDesubChildren certSigmaS10Tbl st_3108 (A0.setS 0 9) 1 F 1 d779_l1 = true := checkDesubChildren_cons_of d782_ok d779_l2_ok
private def d783 : DesubTree := (DG 2 1)
private theorem d783_ok : checkDesubTree certSigmaS10Tbl st_3108 ((A0.setS 0 9).setP 1 0) d783 = true := rfl
private def d779_l0 : List DesubTree := d783 :: d779_l1
private theorem d779_l0_ok : checkDesubChildren certSigmaS10Tbl st_3108 (A0.setS 0 9) 1 F 0 d779_l0 = true := checkDesubChildren_cons_of d783_ok d779_l1_ok
private def d779 : DesubTree := BP 1 d779_l0
private theorem d779_ok : checkDesubTree certSigmaS10Tbl st_3108 (A0.setS 0 9) d779 = true := checkDesubTree_branchP_of rfl d779_l0_ok
private def d778_l9 : List DesubTree := d779 :: d778_tl
private theorem d778_l9_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 9 d778_l9 = true := checkDesubChildren_cons_of d779_ok d778_tl_ok
private def d784 : DesubTree := (DL 0)
private theorem d784_ok : checkDesubTree certSigmaS10Tbl st_3108 (A0.setS 0 8) d784 = true := rfl
private def d778_l8 : List DesubTree := d784 :: d778_l9
private theorem d778_l8_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 8 d778_l8 = true := checkDesubChildren_cons_of d784_ok d778_l9_ok
private def d785 : DesubTree := (DL 0)
private theorem d785_ok : checkDesubTree certSigmaS10Tbl st_3108 (A0.setS 0 7) d785 = true := rfl
private def d778_l7 : List DesubTree := d785 :: d778_l8
private theorem d778_l7_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 7 d778_l7 = true := checkDesubChildren_cons_of d785_ok d778_l8_ok
private def d786 : DesubTree := (DL 0)
private theorem d786_ok : checkDesubTree certSigmaS10Tbl st_3108 (A0.setS 0 6) d786 = true := rfl
private def d778_l6 : List DesubTree := d786 :: d778_l7
private theorem d778_l6_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 6 d778_l6 = true := checkDesubChildren_cons_of d786_ok d778_l7_ok
private def d787 : DesubTree := (DL 0)
private theorem d787_ok : checkDesubTree certSigmaS10Tbl st_3108 (A0.setS 0 5) d787 = true := rfl
private def d778_l5 : List DesubTree := d787 :: d778_l6
private theorem d778_l5_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 5 d778_l5 = true := checkDesubChildren_cons_of d787_ok d778_l6_ok
private def d788 : DesubTree := (DL 0)
private theorem d788_ok : checkDesubTree certSigmaS10Tbl st_3108 (A0.setS 0 4) d788 = true := rfl
private def d778_l4 : List DesubTree := d788 :: d778_l5
private theorem d778_l4_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 4 d778_l4 = true := checkDesubChildren_cons_of d788_ok d778_l5_ok
private def d789 : DesubTree := (DL 0)
private theorem d789_ok : checkDesubTree certSigmaS10Tbl st_3108 (A0.setS 0 3) d789 = true := rfl
private def d778_l3 : List DesubTree := d789 :: d778_l4
private theorem d778_l3_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 3 d778_l3 = true := checkDesubChildren_cons_of d789_ok d778_l4_ok
private def d790 : DesubTree := (DL 0)
private theorem d790_ok : checkDesubTree certSigmaS10Tbl st_3108 (A0.setS 0 2) d790 = true := rfl
private def d778_l2 : List DesubTree := d790 :: d778_l3
private theorem d778_l2_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 2 d778_l2 = true := checkDesubChildren_cons_of d790_ok d778_l3_ok
private def d791 : DesubTree := (DL 0)
private theorem d791_ok : checkDesubTree certSigmaS10Tbl st_3108 (A0.setS 0 1) d791 = true := rfl
private def d778_l1 : List DesubTree := d791 :: d778_l2
private theorem d778_l1_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 1 d778_l1 = true := checkDesubChildren_cons_of d791_ok d778_l2_ok
private def d792 : DesubTree := (DL 0)
private theorem d792_ok : checkDesubTree certSigmaS10Tbl st_3108 (A0.setS 0 0) d792 = true := rfl
private def d778_l0 : List DesubTree := d792 :: d778_l1
private theorem d778_l0_ok : checkDesubChildren certSigmaS10Tbl st_3108 A0 0 T 0 d778_l0 = true := checkDesubChildren_cons_of d792_ok d778_l1_ok
private def d778 : DesubTree := BS 0 d778_l0
private theorem d778_ok : checkDesubTree certSigmaS10Tbl st_3108 A0 d778 = true := checkDesubTree_branchS_of rfl d778_l0_ok
private theorem st_3108_ok : ∃ st mv, certSigmaS10Tbl.get 3108 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3108) (mv := MD d778) rfl (checkSigmaMove_desub_of rfl d778_ok)

private def st_3109 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d793_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DN (SW 3640 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d793_tl_ok : checkDesubChildren certSigmaS10Tbl st_3109 A0 0 T 0 d793_tl = true := rfl
private def d793 : DesubTree := BS 0 d793_tl
private theorem d793_ok : checkDesubTree certSigmaS10Tbl st_3109 A0 d793 = true := checkDesubTree_branchS_of rfl d793_tl_ok
private theorem st_3109_ok : ∃ st mv, certSigmaS10Tbl.get 3109 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3109) (mv := MD d793) rfl (checkSigmaMove_desub_of rfl d793_ok)

private def st_3110 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d794_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3635 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d794_tl_ok : checkDesubChildren certSigmaS10Tbl st_3110 A0 0 T 0 d794_tl = true := rfl
private def d794 : DesubTree := BS 0 d794_tl
private theorem d794_ok : checkDesubTree certSigmaS10Tbl st_3110 A0 d794 = true := checkDesubTree_branchS_of rfl d794_tl_ok
private theorem st_3110_ok : ∃ st mv, certSigmaS10Tbl.get 3110 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3110) (mv := MD d794) rfl (checkSigmaMove_desub_of rfl d794_ok)

private def st_3111 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d795_tl : List DesubTree := [(DL 0)]
private theorem d795_tl_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 10 d795_tl = true := rfl
private def d796_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d796_tl_ok : checkDesubChildren certSigmaS10Tbl st_3111 (A0.setS 0 9) 1 F 4 d796_tl = true := rfl
private def d797_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 766 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d797_tl_ok : checkDesubChildren certSigmaS10Tbl st_3111 ((A0.setS 0 9).setP 1 3) 2 T 0 d797_tl = true := rfl
private def d797 : DesubTree := BS 2 d797_tl
private theorem d797_ok : checkDesubTree certSigmaS10Tbl st_3111 ((A0.setS 0 9).setP 1 3) d797 = true := checkDesubTree_branchS_of rfl d797_tl_ok
private def d796_l3 : List DesubTree := d797 :: d796_tl
private theorem d796_l3_ok : checkDesubChildren certSigmaS10Tbl st_3111 (A0.setS 0 9) 1 F 3 d796_l3 = true := checkDesubChildren_cons_of d797_ok d796_tl_ok
private def d798 : DesubTree := (DG 2 1)
private theorem d798_ok : checkDesubTree certSigmaS10Tbl st_3111 ((A0.setS 0 9).setP 1 2) d798 = true := rfl
private def d796_l2 : List DesubTree := d798 :: d796_l3
private theorem d796_l2_ok : checkDesubChildren certSigmaS10Tbl st_3111 (A0.setS 0 9) 1 F 2 d796_l2 = true := checkDesubChildren_cons_of d798_ok d796_l3_ok
private def d799 : DesubTree := (DG 2 1)
private theorem d799_ok : checkDesubTree certSigmaS10Tbl st_3111 ((A0.setS 0 9).setP 1 1) d799 = true := rfl
private def d796_l1 : List DesubTree := d799 :: d796_l2
private theorem d796_l1_ok : checkDesubChildren certSigmaS10Tbl st_3111 (A0.setS 0 9) 1 F 1 d796_l1 = true := checkDesubChildren_cons_of d799_ok d796_l2_ok
private def d800 : DesubTree := (DG 2 1)
private theorem d800_ok : checkDesubTree certSigmaS10Tbl st_3111 ((A0.setS 0 9).setP 1 0) d800 = true := rfl
private def d796_l0 : List DesubTree := d800 :: d796_l1
private theorem d796_l0_ok : checkDesubChildren certSigmaS10Tbl st_3111 (A0.setS 0 9) 1 F 0 d796_l0 = true := checkDesubChildren_cons_of d800_ok d796_l1_ok
private def d796 : DesubTree := BP 1 d796_l0
private theorem d796_ok : checkDesubTree certSigmaS10Tbl st_3111 (A0.setS 0 9) d796 = true := checkDesubTree_branchP_of rfl d796_l0_ok
private def d795_l9 : List DesubTree := d796 :: d795_tl
private theorem d795_l9_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 9 d795_l9 = true := checkDesubChildren_cons_of d796_ok d795_tl_ok
private def d801 : DesubTree := (DL 0)
private theorem d801_ok : checkDesubTree certSigmaS10Tbl st_3111 (A0.setS 0 8) d801 = true := rfl
private def d795_l8 : List DesubTree := d801 :: d795_l9
private theorem d795_l8_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 8 d795_l8 = true := checkDesubChildren_cons_of d801_ok d795_l9_ok
private def d802 : DesubTree := (DL 0)
private theorem d802_ok : checkDesubTree certSigmaS10Tbl st_3111 (A0.setS 0 7) d802 = true := rfl
private def d795_l7 : List DesubTree := d802 :: d795_l8
private theorem d795_l7_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 7 d795_l7 = true := checkDesubChildren_cons_of d802_ok d795_l8_ok
private def d803 : DesubTree := (DL 0)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl st_3111 (A0.setS 0 6) d803 = true := rfl
private def d795_l6 : List DesubTree := d803 :: d795_l7
private theorem d795_l6_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 6 d795_l6 = true := checkDesubChildren_cons_of d803_ok d795_l7_ok
private def d804 : DesubTree := (DL 0)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl st_3111 (A0.setS 0 5) d804 = true := rfl
private def d795_l5 : List DesubTree := d804 :: d795_l6
private theorem d795_l5_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 5 d795_l5 = true := checkDesubChildren_cons_of d804_ok d795_l6_ok
private def d805 : DesubTree := (DL 0)
private theorem d805_ok : checkDesubTree certSigmaS10Tbl st_3111 (A0.setS 0 4) d805 = true := rfl
private def d795_l4 : List DesubTree := d805 :: d795_l5
private theorem d795_l4_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 4 d795_l4 = true := checkDesubChildren_cons_of d805_ok d795_l5_ok
private def d806 : DesubTree := (DL 0)
private theorem d806_ok : checkDesubTree certSigmaS10Tbl st_3111 (A0.setS 0 3) d806 = true := rfl
private def d795_l3 : List DesubTree := d806 :: d795_l4
private theorem d795_l3_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 3 d795_l3 = true := checkDesubChildren_cons_of d806_ok d795_l4_ok
private def d807 : DesubTree := (DL 0)
private theorem d807_ok : checkDesubTree certSigmaS10Tbl st_3111 (A0.setS 0 2) d807 = true := rfl
private def d795_l2 : List DesubTree := d807 :: d795_l3
private theorem d795_l2_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 2 d795_l2 = true := checkDesubChildren_cons_of d807_ok d795_l3_ok
private def d808 : DesubTree := (DL 0)
private theorem d808_ok : checkDesubTree certSigmaS10Tbl st_3111 (A0.setS 0 1) d808 = true := rfl
private def d795_l1 : List DesubTree := d808 :: d795_l2
private theorem d795_l1_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 1 d795_l1 = true := checkDesubChildren_cons_of d808_ok d795_l2_ok
private def d809 : DesubTree := (DL 0)
private theorem d809_ok : checkDesubTree certSigmaS10Tbl st_3111 (A0.setS 0 0) d809 = true := rfl
private def d795_l0 : List DesubTree := d809 :: d795_l1
private theorem d795_l0_ok : checkDesubChildren certSigmaS10Tbl st_3111 A0 0 T 0 d795_l0 = true := checkDesubChildren_cons_of d809_ok d795_l1_ok
private def d795 : DesubTree := BS 0 d795_l0
private theorem d795_ok : checkDesubTree certSigmaS10Tbl st_3111 A0 d795 = true := checkDesubTree_branchS_of rfl d795_l0_ok
private theorem st_3111_ok : ∃ st mv, certSigmaS10Tbl.get 3111 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3111) (mv := MD d795) rfl (checkSigmaMove_desub_of rfl d795_ok)

private def st_3112 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d810_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 772 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d810_tl_ok : checkDesubChildren certSigmaS10Tbl st_3112 A0 0 T 0 d810_tl = true := rfl
private def d810 : DesubTree := BS 0 d810_tl
private theorem d810_ok : checkDesubTree certSigmaS10Tbl st_3112 A0 d810 = true := checkDesubTree_branchS_of rfl d810_tl_ok
private theorem st_3112_ok : ∃ st mv, certSigmaS10Tbl.get 3112 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3112) (mv := MD d810) rfl (checkSigmaMove_desub_of rfl d810_ok)

private def st_3113 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d811_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d811_tl_ok : checkDesubChildren certSigmaS10Tbl st_3113 A0 0 T 0 d811_tl = true := rfl
private def d811 : DesubTree := BS 0 d811_tl
private theorem d811_ok : checkDesubTree certSigmaS10Tbl st_3113 A0 d811 = true := checkDesubTree_branchS_of rfl d811_tl_ok
private theorem st_3113_ok : ∃ st mv, certSigmaS10Tbl.get 3113 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3113) (mv := MD d811) rfl (checkSigmaMove_desub_of rfl d811_ok)

private def st_3114 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d812_tl : List DesubTree := [(DL 0)]
private theorem d812_tl_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 10 d812_tl = true := rfl
private def d813_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d813_tl_ok : checkDesubChildren certSigmaS10Tbl st_3114 (A0.setS 0 9) 1 F 4 d813_tl = true := rfl
private def d814_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 978 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d814_tl_ok : checkDesubChildren certSigmaS10Tbl st_3114 ((A0.setS 0 9).setP 1 3) 2 T 0 d814_tl = true := rfl
private def d814 : DesubTree := BS 2 d814_tl
private theorem d814_ok : checkDesubTree certSigmaS10Tbl st_3114 ((A0.setS 0 9).setP 1 3) d814 = true := checkDesubTree_branchS_of rfl d814_tl_ok
private def d813_l3 : List DesubTree := d814 :: d813_tl
private theorem d813_l3_ok : checkDesubChildren certSigmaS10Tbl st_3114 (A0.setS 0 9) 1 F 3 d813_l3 = true := checkDesubChildren_cons_of d814_ok d813_tl_ok
private def d815 : DesubTree := (DG 2 1)
private theorem d815_ok : checkDesubTree certSigmaS10Tbl st_3114 ((A0.setS 0 9).setP 1 2) d815 = true := rfl
private def d813_l2 : List DesubTree := d815 :: d813_l3
private theorem d813_l2_ok : checkDesubChildren certSigmaS10Tbl st_3114 (A0.setS 0 9) 1 F 2 d813_l2 = true := checkDesubChildren_cons_of d815_ok d813_l3_ok
private def d816 : DesubTree := (DG 2 1)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl st_3114 ((A0.setS 0 9).setP 1 1) d816 = true := rfl
private def d813_l1 : List DesubTree := d816 :: d813_l2
private theorem d813_l1_ok : checkDesubChildren certSigmaS10Tbl st_3114 (A0.setS 0 9) 1 F 1 d813_l1 = true := checkDesubChildren_cons_of d816_ok d813_l2_ok
private def d817 : DesubTree := (DG 2 1)
private theorem d817_ok : checkDesubTree certSigmaS10Tbl st_3114 ((A0.setS 0 9).setP 1 0) d817 = true := rfl
private def d813_l0 : List DesubTree := d817 :: d813_l1
private theorem d813_l0_ok : checkDesubChildren certSigmaS10Tbl st_3114 (A0.setS 0 9) 1 F 0 d813_l0 = true := checkDesubChildren_cons_of d817_ok d813_l1_ok
private def d813 : DesubTree := BP 1 d813_l0
private theorem d813_ok : checkDesubTree certSigmaS10Tbl st_3114 (A0.setS 0 9) d813 = true := checkDesubTree_branchP_of rfl d813_l0_ok
private def d812_l9 : List DesubTree := d813 :: d812_tl
private theorem d812_l9_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 9 d812_l9 = true := checkDesubChildren_cons_of d813_ok d812_tl_ok
private def d818 : DesubTree := (DL 0)
private theorem d818_ok : checkDesubTree certSigmaS10Tbl st_3114 (A0.setS 0 8) d818 = true := rfl
private def d812_l8 : List DesubTree := d818 :: d812_l9
private theorem d812_l8_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 8 d812_l8 = true := checkDesubChildren_cons_of d818_ok d812_l9_ok
private def d819 : DesubTree := (DL 0)
private theorem d819_ok : checkDesubTree certSigmaS10Tbl st_3114 (A0.setS 0 7) d819 = true := rfl
private def d812_l7 : List DesubTree := d819 :: d812_l8
private theorem d812_l7_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 7 d812_l7 = true := checkDesubChildren_cons_of d819_ok d812_l8_ok
private def d820 : DesubTree := (DL 0)
private theorem d820_ok : checkDesubTree certSigmaS10Tbl st_3114 (A0.setS 0 6) d820 = true := rfl
private def d812_l6 : List DesubTree := d820 :: d812_l7
private theorem d812_l6_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 6 d812_l6 = true := checkDesubChildren_cons_of d820_ok d812_l7_ok
private def d821 : DesubTree := (DL 0)
private theorem d821_ok : checkDesubTree certSigmaS10Tbl st_3114 (A0.setS 0 5) d821 = true := rfl
private def d812_l5 : List DesubTree := d821 :: d812_l6
private theorem d812_l5_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 5 d812_l5 = true := checkDesubChildren_cons_of d821_ok d812_l6_ok
private def d822 : DesubTree := (DL 0)
private theorem d822_ok : checkDesubTree certSigmaS10Tbl st_3114 (A0.setS 0 4) d822 = true := rfl
private def d812_l4 : List DesubTree := d822 :: d812_l5
private theorem d812_l4_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 4 d812_l4 = true := checkDesubChildren_cons_of d822_ok d812_l5_ok
private def d823 : DesubTree := (DL 0)
private theorem d823_ok : checkDesubTree certSigmaS10Tbl st_3114 (A0.setS 0 3) d823 = true := rfl
private def d812_l3 : List DesubTree := d823 :: d812_l4
private theorem d812_l3_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 3 d812_l3 = true := checkDesubChildren_cons_of d823_ok d812_l4_ok
private def d824 : DesubTree := (DL 0)
private theorem d824_ok : checkDesubTree certSigmaS10Tbl st_3114 (A0.setS 0 2) d824 = true := rfl
private def d812_l2 : List DesubTree := d824 :: d812_l3
private theorem d812_l2_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 2 d812_l2 = true := checkDesubChildren_cons_of d824_ok d812_l3_ok
private def d825 : DesubTree := (DL 0)
private theorem d825_ok : checkDesubTree certSigmaS10Tbl st_3114 (A0.setS 0 1) d825 = true := rfl
private def d812_l1 : List DesubTree := d825 :: d812_l2
private theorem d812_l1_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 1 d812_l1 = true := checkDesubChildren_cons_of d825_ok d812_l2_ok
private def d826 : DesubTree := (DL 0)
private theorem d826_ok : checkDesubTree certSigmaS10Tbl st_3114 (A0.setS 0 0) d826 = true := rfl
private def d812_l0 : List DesubTree := d826 :: d812_l1
private theorem d812_l0_ok : checkDesubChildren certSigmaS10Tbl st_3114 A0 0 T 0 d812_l0 = true := checkDesubChildren_cons_of d826_ok d812_l1_ok
private def d812 : DesubTree := BS 0 d812_l0
private theorem d812_ok : checkDesubTree certSigmaS10Tbl st_3114 A0 d812 = true := checkDesubTree_branchS_of rfl d812_l0_ok
private theorem st_3114_ok : ∃ st mv, certSigmaS10Tbl.get 3114 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3114) (mv := MD d812) rfl (checkSigmaMove_desub_of rfl d812_ok)

private def st_3115 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d827_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1329 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d827_tl_ok : checkDesubChildren certSigmaS10Tbl st_3115 A0 0 T 0 d827_tl = true := rfl
private def d827 : DesubTree := BS 0 d827_tl
private theorem d827_ok : checkDesubTree certSigmaS10Tbl st_3115 A0 d827 = true := checkDesubTree_branchS_of rfl d827_tl_ok
private theorem st_3115_ok : ∃ st mv, certSigmaS10Tbl.get 3115 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3115) (mv := MD d827) rfl (checkSigmaMove_desub_of rfl d827_ok)

private def st_3116 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 3)
private def d828_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3709 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d828_tl_ok : checkDesubChildren certSigmaS10Tbl st_3116 A0 0 T 0 d828_tl = true := rfl
private def d828 : DesubTree := BS 0 d828_tl
private theorem d828_ok : checkDesubTree certSigmaS10Tbl st_3116 A0 d828 = true := checkDesubTree_branchS_of rfl d828_tl_ok
private theorem st_3116_ok : ∃ st mv, certSigmaS10Tbl.get 3116 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3116) (mv := MD d828) rfl (checkSigmaMove_desub_of rfl d828_ok)

private def st_3117 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d829_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DN (SW 3704 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d829_tl_ok : checkDesubChildren certSigmaS10Tbl st_3117 A0 0 T 0 d829_tl = true := rfl
private def d829 : DesubTree := BS 0 d829_tl
private theorem d829_ok : checkDesubTree certSigmaS10Tbl st_3117 A0 d829 = true := checkDesubTree_branchS_of rfl d829_tl_ok
private theorem st_3117_ok : ∃ st mv, certSigmaS10Tbl.get 3117 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3117) (mv := MD d829) rfl (checkSigmaMove_desub_of rfl d829_ok)

private def sl10 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3714 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 3118 sl10 = true := rfl

private def st_3119 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 15)
private def d830_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d830_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 A0 0 T 8 d830_tl = true := rfl
private def d831_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d831_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 7) 1 F 3 d831_tl = true := rfl
private def d832_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d832_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 2) 3 T 8 d832_tl = true := rfl
private def d833_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d833_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 7) 2 F 3 d833_tl = true := rfl
private def d834_tl : List DesubTree := [(DL 3),(DL 3),(DL 3)]
private theorem d834_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 1 T 8 d834_tl = true := rfl
private def d835_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d835_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 7) 0 F 3 d835_tl = true := rfl
private def d836 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 668 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d836_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 7).setP 0 2) d836 = true := rfl
private def d835_l2 : List DesubTree := d836 :: d835_tl
private theorem d835_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 7) 0 F 2 d835_l2 = true := checkDesubChildren_cons_of d836_ok d835_tl_ok
private def d837 : DesubTree := (DG 0 0)
private theorem d837_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 7).setP 0 1) d837 = true := rfl
private def d835_l1 : List DesubTree := d837 :: d835_l2
private theorem d835_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 7) 0 F 1 d835_l1 = true := checkDesubChildren_cons_of d837_ok d835_l2_ok
private def d838 : DesubTree := (DG 0 0)
private theorem d838_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 7).setP 0 0) d838 = true := rfl
private def d835_l0 : List DesubTree := d838 :: d835_l1
private theorem d835_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 7) 0 F 0 d835_l0 = true := checkDesubChildren_cons_of d838_ok d835_l1_ok
private def d835 : DesubTree := BP 0 d835_l0
private theorem d835_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 7) d835 = true := checkDesubTree_branchP_of rfl d835_l0_ok
private def d834_l7 : List DesubTree := d835 :: d834_tl
private theorem d834_l7_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 1 T 7 d834_l7 = true := checkDesubChildren_cons_of d835_ok d834_tl_ok
private def d839 : DesubTree := (DG 4 1)
private theorem d839_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 6) d839 = true := rfl
private def d834_l6 : List DesubTree := d839 :: d834_l7
private theorem d834_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 1 T 6 d834_l6 = true := checkDesubChildren_cons_of d839_ok d834_l7_ok
private def d840 : DesubTree := (DL 3)
private theorem d840_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 5) d840 = true := rfl
private def d834_l5 : List DesubTree := d840 :: d834_l6
private theorem d834_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 1 T 5 d834_l5 = true := checkDesubChildren_cons_of d840_ok d834_l6_ok
private def d841_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d841_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 4) 0 F 3 d841_tl = true := rfl
private def d842 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 665 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d842_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 4).setP 0 2) d842 = true := rfl
private def d841_l2 : List DesubTree := d842 :: d841_tl
private theorem d841_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 4) 0 F 2 d841_l2 = true := checkDesubChildren_cons_of d842_ok d841_tl_ok
private def d843 : DesubTree := (DG 0 0)
private theorem d843_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 4).setP 0 1) d843 = true := rfl
private def d841_l1 : List DesubTree := d843 :: d841_l2
private theorem d841_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 4) 0 F 1 d841_l1 = true := checkDesubChildren_cons_of d843_ok d841_l2_ok
private def d844 : DesubTree := (DG 0 0)
private theorem d844_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 4).setP 0 0) d844 = true := rfl
private def d841_l0 : List DesubTree := d844 :: d841_l1
private theorem d841_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 4) 0 F 0 d841_l0 = true := checkDesubChildren_cons_of d844_ok d841_l1_ok
private def d841 : DesubTree := BP 0 d841_l0
private theorem d841_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 4) d841 = true := checkDesubTree_branchP_of rfl d841_l0_ok
private def d834_l4 : List DesubTree := d841 :: d834_l5
private theorem d834_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 1 T 4 d834_l4 = true := checkDesubChildren_cons_of d841_ok d834_l5_ok
private def d845 : DesubTree := (DL 3)
private theorem d845_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 3) d845 = true := rfl
private def d834_l3 : List DesubTree := d845 :: d834_l4
private theorem d834_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 1 T 3 d834_l3 = true := checkDesubChildren_cons_of d845_ok d834_l4_ok
private def d846 : DesubTree := (DL 3)
private theorem d846_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 2) d846 = true := rfl
private def d834_l2 : List DesubTree := d846 :: d834_l3
private theorem d834_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 1 T 2 d834_l2 = true := checkDesubChildren_cons_of d846_ok d834_l3_ok
private def d847 : DesubTree := (DG 4 1)
private theorem d847_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 1) d847 = true := rfl
private def d834_l1 : List DesubTree := d847 :: d834_l2
private theorem d834_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 1 T 1 d834_l1 = true := checkDesubChildren_cons_of d847_ok d834_l2_ok
private def d848 : DesubTree := (DG 4 1)
private theorem d848_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2).setS 1 0) d848 = true := rfl
private def d834_l0 : List DesubTree := d848 :: d834_l1
private theorem d834_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) 1 T 0 d834_l0 = true := checkDesubChildren_cons_of d848_ok d834_l1_ok
private def d834 : DesubTree := BS 1 d834_l0
private theorem d834_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 2) d834 = true := checkDesubTree_branchS_of rfl d834_l0_ok
private def d833_l2 : List DesubTree := d834 :: d833_tl
private theorem d833_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 7) 2 F 2 d833_l2 = true := checkDesubChildren_cons_of d834_ok d833_tl_ok
private def d849 : DesubTree := (DG 1 1)
private theorem d849_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 1) d849 = true := rfl
private def d833_l1 : List DesubTree := d849 :: d833_l2
private theorem d833_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 7) 2 F 1 d833_l1 = true := checkDesubChildren_cons_of d849_ok d833_l2_ok
private def d850 : DesubTree := (DG 1 1)
private theorem d850_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 7).setP 2 0) d850 = true := rfl
private def d833_l0 : List DesubTree := d850 :: d833_l1
private theorem d833_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 7) 2 F 0 d833_l0 = true := checkDesubChildren_cons_of d850_ok d833_l1_ok
private def d833 : DesubTree := BP 2 d833_l0
private theorem d833_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 7) d833 = true := checkDesubTree_branchP_of rfl d833_l0_ok
private def d832_l7 : List DesubTree := d833 :: d832_tl
private theorem d832_l7_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 2) 3 T 7 d832_l7 = true := checkDesubChildren_cons_of d833_ok d832_tl_ok
private def d851 : DesubTree := (DG 5 0)
private theorem d851_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 6) d851 = true := rfl
private def d832_l6 : List DesubTree := d851 :: d832_l7
private theorem d832_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 2) 3 T 6 d832_l6 = true := checkDesubChildren_cons_of d851_ok d832_l7_ok
private def d852 : DesubTree := (DG 5 0)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 5) d852 = true := rfl
private def d832_l5 : List DesubTree := d852 :: d832_l6
private theorem d832_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 2) 3 T 5 d832_l5 = true := checkDesubChildren_cons_of d852_ok d832_l6_ok
private def d853_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d853_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 4) 2 F 3 d853_tl = true := rfl
private def d854_tl : List DesubTree := [(DL 3),(DL 3),(DL 3)]
private theorem d854_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 1 T 8 d854_tl = true := rfl
private def d855_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d855_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 7) 0 F 3 d855_tl = true := rfl
private def d856 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 667 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 668 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d856_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 7).setP 0 2) d856 = true := rfl
private def d855_l2 : List DesubTree := d856 :: d855_tl
private theorem d855_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 7) 0 F 2 d855_l2 = true := checkDesubChildren_cons_of d856_ok d855_tl_ok
private def d857 : DesubTree := (DG 0 0)
private theorem d857_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 7).setP 0 1) d857 = true := rfl
private def d855_l1 : List DesubTree := d857 :: d855_l2
private theorem d855_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 7) 0 F 1 d855_l1 = true := checkDesubChildren_cons_of d857_ok d855_l2_ok
private def d858 : DesubTree := (DG 0 0)
private theorem d858_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 7).setP 0 0) d858 = true := rfl
private def d855_l0 : List DesubTree := d858 :: d855_l1
private theorem d855_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 7) 0 F 0 d855_l0 = true := checkDesubChildren_cons_of d858_ok d855_l1_ok
private def d855 : DesubTree := BP 0 d855_l0
private theorem d855_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 7) d855 = true := checkDesubTree_branchP_of rfl d855_l0_ok
private def d854_l7 : List DesubTree := d855 :: d854_tl
private theorem d854_l7_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 1 T 7 d854_l7 = true := checkDesubChildren_cons_of d855_ok d854_tl_ok
private def d859 : DesubTree := (DG 4 1)
private theorem d859_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 6) d859 = true := rfl
private def d854_l6 : List DesubTree := d859 :: d854_l7
private theorem d854_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 1 T 6 d854_l6 = true := checkDesubChildren_cons_of d859_ok d854_l7_ok
private def d860 : DesubTree := (DL 3)
private theorem d860_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 5) d860 = true := rfl
private def d854_l5 : List DesubTree := d860 :: d854_l6
private theorem d854_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 1 T 5 d854_l5 = true := checkDesubChildren_cons_of d860_ok d854_l6_ok
private def d861_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d861_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 4) 0 F 3 d861_tl = true := rfl
private def d862 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 662 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 663 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d862_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 4).setP 0 2) d862 = true := rfl
private def d861_l2 : List DesubTree := d862 :: d861_tl
private theorem d861_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 4) 0 F 2 d861_l2 = true := checkDesubChildren_cons_of d862_ok d861_tl_ok
private def d863 : DesubTree := (DG 0 0)
private theorem d863_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 4).setP 0 1) d863 = true := rfl
private def d861_l1 : List DesubTree := d863 :: d861_l2
private theorem d861_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 4) 0 F 1 d861_l1 = true := checkDesubChildren_cons_of d863_ok d861_l2_ok
private def d864 : DesubTree := (DG 0 0)
private theorem d864_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 4).setP 0 0) d864 = true := rfl
private def d861_l0 : List DesubTree := d864 :: d861_l1
private theorem d861_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 4) 0 F 0 d861_l0 = true := checkDesubChildren_cons_of d864_ok d861_l1_ok
private def d861 : DesubTree := BP 0 d861_l0
private theorem d861_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 4) d861 = true := checkDesubTree_branchP_of rfl d861_l0_ok
private def d854_l4 : List DesubTree := d861 :: d854_l5
private theorem d854_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 1 T 4 d854_l4 = true := checkDesubChildren_cons_of d861_ok d854_l5_ok
private def d865 : DesubTree := (DL 3)
private theorem d865_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 3) d865 = true := rfl
private def d854_l3 : List DesubTree := d865 :: d854_l4
private theorem d854_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 1 T 3 d854_l3 = true := checkDesubChildren_cons_of d865_ok d854_l4_ok
private def d866 : DesubTree := (DL 3)
private theorem d866_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 2) d866 = true := rfl
private def d854_l2 : List DesubTree := d866 :: d854_l3
private theorem d854_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 1 T 2 d854_l2 = true := checkDesubChildren_cons_of d866_ok d854_l3_ok
private def d867 : DesubTree := (DG 4 1)
private theorem d867_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 1) d867 = true := rfl
private def d854_l1 : List DesubTree := d867 :: d854_l2
private theorem d854_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 1 T 1 d854_l1 = true := checkDesubChildren_cons_of d867_ok d854_l2_ok
private def d868 : DesubTree := (DG 4 1)
private theorem d868_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2).setS 1 0) d868 = true := rfl
private def d854_l0 : List DesubTree := d868 :: d854_l1
private theorem d854_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) 1 T 0 d854_l0 = true := checkDesubChildren_cons_of d868_ok d854_l1_ok
private def d854 : DesubTree := BS 1 d854_l0
private theorem d854_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 2) d854 = true := checkDesubTree_branchS_of rfl d854_l0_ok
private def d853_l2 : List DesubTree := d854 :: d853_tl
private theorem d853_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 4) 2 F 2 d853_l2 = true := checkDesubChildren_cons_of d854_ok d853_tl_ok
private def d869 : DesubTree := (DG 1 1)
private theorem d869_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 1) d869 = true := rfl
private def d853_l1 : List DesubTree := d869 :: d853_l2
private theorem d853_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 4) 2 F 1 d853_l1 = true := checkDesubChildren_cons_of d869_ok d853_l2_ok
private def d870 : DesubTree := (DG 1 1)
private theorem d870_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 7).setP 1 2).setS 3 4).setP 2 0) d870 = true := rfl
private def d853_l0 : List DesubTree := d870 :: d853_l1
private theorem d853_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 4) 2 F 0 d853_l0 = true := checkDesubChildren_cons_of d870_ok d853_l1_ok
private def d853 : DesubTree := BP 2 d853_l0
private theorem d853_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 4) d853 = true := checkDesubTree_branchP_of rfl d853_l0_ok
private def d832_l4 : List DesubTree := d853 :: d832_l5
private theorem d832_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 2) 3 T 4 d832_l4 = true := checkDesubChildren_cons_of d853_ok d832_l5_ok
private def d871 : DesubTree := (DG 5 0)
private theorem d871_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 3) d871 = true := rfl
private def d832_l3 : List DesubTree := d871 :: d832_l4
private theorem d832_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 2) 3 T 3 d832_l3 = true := checkDesubChildren_cons_of d871_ok d832_l4_ok
private def d872 : DesubTree := (DG 5 0)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 2) d872 = true := rfl
private def d832_l2 : List DesubTree := d872 :: d832_l3
private theorem d832_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 2) 3 T 2 d832_l2 = true := checkDesubChildren_cons_of d872_ok d832_l3_ok
private def d873 : DesubTree := (DG 5 0)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 1) d873 = true := rfl
private def d832_l1 : List DesubTree := d873 :: d832_l2
private theorem d832_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 2) 3 T 1 d832_l1 = true := checkDesubChildren_cons_of d873_ok d832_l2_ok
private def d874 : DesubTree := (DG 5 0)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 7).setP 1 2).setS 3 0) d874 = true := rfl
private def d832_l0 : List DesubTree := d874 :: d832_l1
private theorem d832_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 2) 3 T 0 d832_l0 = true := checkDesubChildren_cons_of d874_ok d832_l1_ok
private def d832 : DesubTree := BS 3 d832_l0
private theorem d832_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 2) d832 = true := checkDesubTree_branchS_of rfl d832_l0_ok
private def d831_l2 : List DesubTree := d832 :: d831_tl
private theorem d831_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 7) 1 F 2 d831_l2 = true := checkDesubChildren_cons_of d832_ok d831_tl_ok
private def d875 : DesubTree := (DG 0 1)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 1) d875 = true := rfl
private def d831_l1 : List DesubTree := d875 :: d831_l2
private theorem d831_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 7) 1 F 1 d831_l1 = true := checkDesubChildren_cons_of d875_ok d831_l2_ok
private def d876 : DesubTree := (DG 0 1)
private theorem d876_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 7).setP 1 0) d876 = true := rfl
private def d831_l0 : List DesubTree := d876 :: d831_l1
private theorem d831_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 7) 1 F 0 d831_l0 = true := checkDesubChildren_cons_of d876_ok d831_l1_ok
private def d831 : DesubTree := BP 1 d831_l0
private theorem d831_ok : checkDesubTree certSigmaS10Tbl st_3119 (A0.setS 0 7) d831 = true := checkDesubTree_branchP_of rfl d831_l0_ok
private def d830_l7 : List DesubTree := d831 :: d830_tl
private theorem d830_l7_ok : checkDesubChildren certSigmaS10Tbl st_3119 A0 0 T 7 d830_l7 = true := checkDesubChildren_cons_of d831_ok d830_tl_ok
private def d877_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d877_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 6) 1 F 5 d877_tl = true := rfl
private def d878_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d878_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 4) 3 T 7 d878_tl = true := rfl
private def d879_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d879_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 6) 2 F 5 d879_tl = true := rfl
private def d880_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DG 4 1),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 1),(DL 3),(DL 3),(DL 3)]
private theorem d880_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 6).setP 1 4).setS 3 6).setP 2 4) 1 T 0 d880_tl = true := rfl
private def d880 : DesubTree := BS 1 d880_tl
private theorem d880_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 6).setP 1 4).setS 3 6).setP 2 4) d880 = true := checkDesubTree_branchS_of rfl d880_tl_ok
private def d879_l4 : List DesubTree := d880 :: d879_tl
private theorem d879_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 6) 2 F 4 d879_l4 = true := checkDesubChildren_cons_of d880_ok d879_tl_ok
private def d881 : DesubTree := (DG 1 1)
private theorem d881_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 6).setP 1 4).setS 3 6).setP 2 3) d881 = true := rfl
private def d879_l3 : List DesubTree := d881 :: d879_l4
private theorem d879_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 6) 2 F 3 d879_l3 = true := checkDesubChildren_cons_of d881_ok d879_l4_ok
private def d882 : DesubTree := (DG 1 1)
private theorem d882_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 6).setP 1 4).setS 3 6).setP 2 2) d882 = true := rfl
private def d879_l2 : List DesubTree := d882 :: d879_l3
private theorem d879_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 6) 2 F 2 d879_l2 = true := checkDesubChildren_cons_of d882_ok d879_l3_ok
private def d883 : DesubTree := (DG 1 1)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 6).setP 1 4).setS 3 6).setP 2 1) d883 = true := rfl
private def d879_l1 : List DesubTree := d883 :: d879_l2
private theorem d879_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 6) 2 F 1 d879_l1 = true := checkDesubChildren_cons_of d883_ok d879_l2_ok
private def d884 : DesubTree := (DG 1 1)
private theorem d884_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 6).setP 1 4).setS 3 6).setP 2 0) d884 = true := rfl
private def d879_l0 : List DesubTree := d884 :: d879_l1
private theorem d879_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 6) 2 F 0 d879_l0 = true := checkDesubChildren_cons_of d884_ok d879_l1_ok
private def d879 : DesubTree := BP 2 d879_l0
private theorem d879_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 6) d879 = true := checkDesubTree_branchP_of rfl d879_l0_ok
private def d878_l6 : List DesubTree := d879 :: d878_tl
private theorem d878_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 4) 3 T 6 d878_l6 = true := checkDesubChildren_cons_of d879_ok d878_tl_ok
private def d885 : DesubTree := (DG 5 0)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 5) d885 = true := rfl
private def d878_l5 : List DesubTree := d885 :: d878_l6
private theorem d878_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 4) 3 T 5 d878_l5 = true := checkDesubChildren_cons_of d885_ok d878_l6_ok
private def d886 : DesubTree := (DG 5 0)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 4) d886 = true := rfl
private def d878_l4 : List DesubTree := d886 :: d878_l5
private theorem d878_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 4) 3 T 4 d878_l4 = true := checkDesubChildren_cons_of d886_ok d878_l5_ok
private def d887 : DesubTree := (DG 5 0)
private theorem d887_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 3) d887 = true := rfl
private def d878_l3 : List DesubTree := d887 :: d878_l4
private theorem d878_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 4) 3 T 3 d878_l3 = true := checkDesubChildren_cons_of d887_ok d878_l4_ok
private def d888 : DesubTree := (DG 5 0)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 2) d888 = true := rfl
private def d878_l2 : List DesubTree := d888 :: d878_l3
private theorem d878_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 4) 3 T 2 d878_l2 = true := checkDesubChildren_cons_of d888_ok d878_l3_ok
private def d889 : DesubTree := (DG 5 0)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 1) d889 = true := rfl
private def d878_l1 : List DesubTree := d889 :: d878_l2
private theorem d878_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 4) 3 T 1 d878_l1 = true := checkDesubChildren_cons_of d889_ok d878_l2_ok
private def d890 : DesubTree := (DG 5 0)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 6).setP 1 4).setS 3 0) d890 = true := rfl
private def d878_l0 : List DesubTree := d890 :: d878_l1
private theorem d878_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 4) 3 T 0 d878_l0 = true := checkDesubChildren_cons_of d890_ok d878_l1_ok
private def d878 : DesubTree := BS 3 d878_l0
private theorem d878_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 4) d878 = true := checkDesubTree_branchS_of rfl d878_l0_ok
private def d877_l4 : List DesubTree := d878 :: d877_tl
private theorem d877_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 6) 1 F 4 d877_l4 = true := checkDesubChildren_cons_of d878_ok d877_tl_ok
private def d891 : DesubTree := (DG 0 1)
private theorem d891_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 3) d891 = true := rfl
private def d877_l3 : List DesubTree := d891 :: d877_l4
private theorem d877_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 6) 1 F 3 d877_l3 = true := checkDesubChildren_cons_of d891_ok d877_l4_ok
private def d892 : DesubTree := (DG 0 1)
private theorem d892_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 2) d892 = true := rfl
private def d877_l2 : List DesubTree := d892 :: d877_l3
private theorem d877_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 6) 1 F 2 d877_l2 = true := checkDesubChildren_cons_of d892_ok d877_l3_ok
private def d893 : DesubTree := (DG 0 1)
private theorem d893_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 1) d893 = true := rfl
private def d877_l1 : List DesubTree := d893 :: d877_l2
private theorem d877_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 6) 1 F 1 d877_l1 = true := checkDesubChildren_cons_of d893_ok d877_l2_ok
private def d894 : DesubTree := (DG 0 1)
private theorem d894_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 6).setP 1 0) d894 = true := rfl
private def d877_l0 : List DesubTree := d894 :: d877_l1
private theorem d877_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 6) 1 F 0 d877_l0 = true := checkDesubChildren_cons_of d894_ok d877_l1_ok
private def d877 : DesubTree := BP 1 d877_l0
private theorem d877_ok : checkDesubTree certSigmaS10Tbl st_3119 (A0.setS 0 6) d877 = true := checkDesubTree_branchP_of rfl d877_l0_ok
private def d830_l6 : List DesubTree := d877 :: d830_l7
private theorem d830_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 A0 0 T 6 d830_l6 = true := checkDesubChildren_cons_of d877_ok d830_l7_ok
private def d895 : DesubTree := (DL 0)
private theorem d895_ok : checkDesubTree certSigmaS10Tbl st_3119 (A0.setS 0 5) d895 = true := rfl
private def d830_l5 : List DesubTree := d895 :: d830_l6
private theorem d830_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 A0 0 T 5 d830_l5 = true := checkDesubChildren_cons_of d895_ok d830_l6_ok
private def d896_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d896_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 4) 1 F 3 d896_tl = true := rfl
private def d897_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d897_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 2) 3 T 8 d897_tl = true := rfl
private def d898_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d898_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 7) 2 F 3 d898_tl = true := rfl
private def d899_tl : List DesubTree := [(DL 3),(DL 3),(DL 3)]
private theorem d899_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 1 T 8 d899_tl = true := rfl
private def d900_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d900_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 7) 0 F 3 d900_tl = true := rfl
private def d901 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 663 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 666 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d901_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 7).setP 0 2) d901 = true := rfl
private def d900_l2 : List DesubTree := d901 :: d900_tl
private theorem d900_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 7) 0 F 2 d900_l2 = true := checkDesubChildren_cons_of d901_ok d900_tl_ok
private def d902 : DesubTree := (DG 0 0)
private theorem d902_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 7).setP 0 1) d902 = true := rfl
private def d900_l1 : List DesubTree := d902 :: d900_l2
private theorem d900_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 7) 0 F 1 d900_l1 = true := checkDesubChildren_cons_of d902_ok d900_l2_ok
private def d903 : DesubTree := (DG 0 0)
private theorem d903_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 7).setP 0 0) d903 = true := rfl
private def d900_l0 : List DesubTree := d903 :: d900_l1
private theorem d900_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 7) 0 F 0 d900_l0 = true := checkDesubChildren_cons_of d903_ok d900_l1_ok
private def d900 : DesubTree := BP 0 d900_l0
private theorem d900_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 7) d900 = true := checkDesubTree_branchP_of rfl d900_l0_ok
private def d899_l7 : List DesubTree := d900 :: d899_tl
private theorem d899_l7_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 1 T 7 d899_l7 = true := checkDesubChildren_cons_of d900_ok d899_tl_ok
private def d904 : DesubTree := (DG 4 1)
private theorem d904_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 6) d904 = true := rfl
private def d899_l6 : List DesubTree := d904 :: d899_l7
private theorem d899_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 1 T 6 d899_l6 = true := checkDesubChildren_cons_of d904_ok d899_l7_ok
private def d905 : DesubTree := (DL 3)
private theorem d905_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 5) d905 = true := rfl
private def d899_l5 : List DesubTree := d905 :: d899_l6
private theorem d899_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 1 T 5 d899_l5 = true := checkDesubChildren_cons_of d905_ok d899_l6_ok
private def d906_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d906_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 4) 0 F 3 d906_tl = true := rfl
private def d907 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d907_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 4).setP 0 2) d907 = true := rfl
private def d906_l2 : List DesubTree := d907 :: d906_tl
private theorem d906_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 4) 0 F 2 d906_l2 = true := checkDesubChildren_cons_of d907_ok d906_tl_ok
private def d908 : DesubTree := (DG 0 0)
private theorem d908_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 4).setP 0 1) d908 = true := rfl
private def d906_l1 : List DesubTree := d908 :: d906_l2
private theorem d906_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 4) 0 F 1 d906_l1 = true := checkDesubChildren_cons_of d908_ok d906_l2_ok
private def d909 : DesubTree := (DG 0 0)
private theorem d909_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 4).setP 0 0) d909 = true := rfl
private def d906_l0 : List DesubTree := d909 :: d906_l1
private theorem d906_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 4) 0 F 0 d906_l0 = true := checkDesubChildren_cons_of d909_ok d906_l1_ok
private def d906 : DesubTree := BP 0 d906_l0
private theorem d906_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 4) d906 = true := checkDesubTree_branchP_of rfl d906_l0_ok
private def d899_l4 : List DesubTree := d906 :: d899_l5
private theorem d899_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 1 T 4 d899_l4 = true := checkDesubChildren_cons_of d906_ok d899_l5_ok
private def d910 : DesubTree := (DL 3)
private theorem d910_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 3) d910 = true := rfl
private def d899_l3 : List DesubTree := d910 :: d899_l4
private theorem d899_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 1 T 3 d899_l3 = true := checkDesubChildren_cons_of d910_ok d899_l4_ok
private def d911 : DesubTree := (DL 3)
private theorem d911_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 2) d911 = true := rfl
private def d899_l2 : List DesubTree := d911 :: d899_l3
private theorem d899_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 1 T 2 d899_l2 = true := checkDesubChildren_cons_of d911_ok d899_l3_ok
private def d912 : DesubTree := (DG 4 1)
private theorem d912_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 1) d912 = true := rfl
private def d899_l1 : List DesubTree := d912 :: d899_l2
private theorem d899_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 1 T 1 d899_l1 = true := checkDesubChildren_cons_of d912_ok d899_l2_ok
private def d913 : DesubTree := (DG 4 1)
private theorem d913_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2).setS 1 0) d913 = true := rfl
private def d899_l0 : List DesubTree := d913 :: d899_l1
private theorem d899_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) 1 T 0 d899_l0 = true := checkDesubChildren_cons_of d913_ok d899_l1_ok
private def d899 : DesubTree := BS 1 d899_l0
private theorem d899_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 2) d899 = true := checkDesubTree_branchS_of rfl d899_l0_ok
private def d898_l2 : List DesubTree := d899 :: d898_tl
private theorem d898_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 7) 2 F 2 d898_l2 = true := checkDesubChildren_cons_of d899_ok d898_tl_ok
private def d914 : DesubTree := (DG 1 1)
private theorem d914_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 1) d914 = true := rfl
private def d898_l1 : List DesubTree := d914 :: d898_l2
private theorem d898_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 7) 2 F 1 d898_l1 = true := checkDesubChildren_cons_of d914_ok d898_l2_ok
private def d915 : DesubTree := (DG 1 1)
private theorem d915_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 7).setP 2 0) d915 = true := rfl
private def d898_l0 : List DesubTree := d915 :: d898_l1
private theorem d898_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 7) 2 F 0 d898_l0 = true := checkDesubChildren_cons_of d915_ok d898_l1_ok
private def d898 : DesubTree := BP 2 d898_l0
private theorem d898_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 7) d898 = true := checkDesubTree_branchP_of rfl d898_l0_ok
private def d897_l7 : List DesubTree := d898 :: d897_tl
private theorem d897_l7_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 2) 3 T 7 d897_l7 = true := checkDesubChildren_cons_of d898_ok d897_tl_ok
private def d916 : DesubTree := (DG 5 0)
private theorem d916_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 6) d916 = true := rfl
private def d897_l6 : List DesubTree := d916 :: d897_l7
private theorem d897_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 2) 3 T 6 d897_l6 = true := checkDesubChildren_cons_of d916_ok d897_l7_ok
private def d917 : DesubTree := (DG 5 0)
private theorem d917_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 5) d917 = true := rfl
private def d897_l5 : List DesubTree := d917 :: d897_l6
private theorem d897_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 2) 3 T 5 d897_l5 = true := checkDesubChildren_cons_of d917_ok d897_l6_ok
private def d918_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d918_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 4) 2 F 3 d918_tl = true := rfl
private def d919_tl : List DesubTree := [(DL 3),(DL 3),(DL 3)]
private theorem d919_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 1 T 8 d919_tl = true := rfl
private def d920_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d920_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 7) 0 F 3 d920_tl = true := rfl
private def d921 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 662 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 665 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d921_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 7).setP 0 2) d921 = true := rfl
private def d920_l2 : List DesubTree := d921 :: d920_tl
private theorem d920_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 7) 0 F 2 d920_l2 = true := checkDesubChildren_cons_of d921_ok d920_tl_ok
private def d922 : DesubTree := (DG 0 0)
private theorem d922_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 7).setP 0 1) d922 = true := rfl
private def d920_l1 : List DesubTree := d922 :: d920_l2
private theorem d920_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 7) 0 F 1 d920_l1 = true := checkDesubChildren_cons_of d922_ok d920_l2_ok
private def d923 : DesubTree := (DG 0 0)
private theorem d923_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 7).setP 0 0) d923 = true := rfl
private def d920_l0 : List DesubTree := d923 :: d920_l1
private theorem d920_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 7) 0 F 0 d920_l0 = true := checkDesubChildren_cons_of d923_ok d920_l1_ok
private def d920 : DesubTree := BP 0 d920_l0
private theorem d920_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 7) d920 = true := checkDesubTree_branchP_of rfl d920_l0_ok
private def d919_l7 : List DesubTree := d920 :: d919_tl
private theorem d919_l7_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 1 T 7 d919_l7 = true := checkDesubChildren_cons_of d920_ok d919_tl_ok
private def d924 : DesubTree := (DG 4 1)
private theorem d924_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 6) d924 = true := rfl
private def d919_l6 : List DesubTree := d924 :: d919_l7
private theorem d919_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 1 T 6 d919_l6 = true := checkDesubChildren_cons_of d924_ok d919_l7_ok
private def d925 : DesubTree := (DL 3)
private theorem d925_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 5) d925 = true := rfl
private def d919_l5 : List DesubTree := d925 :: d919_l6
private theorem d919_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 1 T 5 d919_l5 = true := checkDesubChildren_cons_of d925_ok d919_l6_ok
private def d926_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d926_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 4) 0 F 3 d926_tl = true := rfl
private def d927 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DN (SW 661 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d927_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 4).setP 0 2) d927 = true := rfl
private def d926_l2 : List DesubTree := d927 :: d926_tl
private theorem d926_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 4) 0 F 2 d926_l2 = true := checkDesubChildren_cons_of d927_ok d926_tl_ok
private def d928 : DesubTree := (DG 0 0)
private theorem d928_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 4).setP 0 1) d928 = true := rfl
private def d926_l1 : List DesubTree := d928 :: d926_l2
private theorem d926_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 4) 0 F 1 d926_l1 = true := checkDesubChildren_cons_of d928_ok d926_l2_ok
private def d929 : DesubTree := (DG 0 0)
private theorem d929_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 4).setP 0 0) d929 = true := rfl
private def d926_l0 : List DesubTree := d929 :: d926_l1
private theorem d926_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 4) 0 F 0 d926_l0 = true := checkDesubChildren_cons_of d929_ok d926_l1_ok
private def d926 : DesubTree := BP 0 d926_l0
private theorem d926_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 4) d926 = true := checkDesubTree_branchP_of rfl d926_l0_ok
private def d919_l4 : List DesubTree := d926 :: d919_l5
private theorem d919_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 1 T 4 d919_l4 = true := checkDesubChildren_cons_of d926_ok d919_l5_ok
private def d930 : DesubTree := (DL 3)
private theorem d930_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 3) d930 = true := rfl
private def d919_l3 : List DesubTree := d930 :: d919_l4
private theorem d919_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 1 T 3 d919_l3 = true := checkDesubChildren_cons_of d930_ok d919_l4_ok
private def d931 : DesubTree := (DL 3)
private theorem d931_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 2) d931 = true := rfl
private def d919_l2 : List DesubTree := d931 :: d919_l3
private theorem d919_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 1 T 2 d919_l2 = true := checkDesubChildren_cons_of d931_ok d919_l3_ok
private def d932 : DesubTree := (DG 4 1)
private theorem d932_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 1) d932 = true := rfl
private def d919_l1 : List DesubTree := d932 :: d919_l2
private theorem d919_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 1 T 1 d919_l1 = true := checkDesubChildren_cons_of d932_ok d919_l2_ok
private def d933 : DesubTree := (DG 4 1)
private theorem d933_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2).setS 1 0) d933 = true := rfl
private def d919_l0 : List DesubTree := d933 :: d919_l1
private theorem d919_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) 1 T 0 d919_l0 = true := checkDesubChildren_cons_of d933_ok d919_l1_ok
private def d919 : DesubTree := BS 1 d919_l0
private theorem d919_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 2) d919 = true := checkDesubTree_branchS_of rfl d919_l0_ok
private def d918_l2 : List DesubTree := d919 :: d918_tl
private theorem d918_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 4) 2 F 2 d918_l2 = true := checkDesubChildren_cons_of d919_ok d918_tl_ok
private def d934 : DesubTree := (DG 1 1)
private theorem d934_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 1) d934 = true := rfl
private def d918_l1 : List DesubTree := d934 :: d918_l2
private theorem d918_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 4) 2 F 1 d918_l1 = true := checkDesubChildren_cons_of d934_ok d918_l2_ok
private def d935 : DesubTree := (DG 1 1)
private theorem d935_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 4).setP 1 2).setS 3 4).setP 2 0) d935 = true := rfl
private def d918_l0 : List DesubTree := d935 :: d918_l1
private theorem d918_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 4) 2 F 0 d918_l0 = true := checkDesubChildren_cons_of d935_ok d918_l1_ok
private def d918 : DesubTree := BP 2 d918_l0
private theorem d918_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 4) d918 = true := checkDesubTree_branchP_of rfl d918_l0_ok
private def d897_l4 : List DesubTree := d918 :: d897_l5
private theorem d897_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 2) 3 T 4 d897_l4 = true := checkDesubChildren_cons_of d918_ok d897_l5_ok
private def d936 : DesubTree := (DG 5 0)
private theorem d936_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 3) d936 = true := rfl
private def d897_l3 : List DesubTree := d936 :: d897_l4
private theorem d897_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 2) 3 T 3 d897_l3 = true := checkDesubChildren_cons_of d936_ok d897_l4_ok
private def d937 : DesubTree := (DG 5 0)
private theorem d937_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 2) d937 = true := rfl
private def d897_l2 : List DesubTree := d937 :: d897_l3
private theorem d897_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 2) 3 T 2 d897_l2 = true := checkDesubChildren_cons_of d937_ok d897_l3_ok
private def d938 : DesubTree := (DG 5 0)
private theorem d938_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 1) d938 = true := rfl
private def d897_l1 : List DesubTree := d938 :: d897_l2
private theorem d897_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 2) 3 T 1 d897_l1 = true := checkDesubChildren_cons_of d938_ok d897_l2_ok
private def d939 : DesubTree := (DG 5 0)
private theorem d939_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 4).setP 1 2).setS 3 0) d939 = true := rfl
private def d897_l0 : List DesubTree := d939 :: d897_l1
private theorem d897_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 2) 3 T 0 d897_l0 = true := checkDesubChildren_cons_of d939_ok d897_l1_ok
private def d897 : DesubTree := BS 3 d897_l0
private theorem d897_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 2) d897 = true := checkDesubTree_branchS_of rfl d897_l0_ok
private def d896_l2 : List DesubTree := d897 :: d896_tl
private theorem d896_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 4) 1 F 2 d896_l2 = true := checkDesubChildren_cons_of d897_ok d896_tl_ok
private def d940 : DesubTree := (DG 0 1)
private theorem d940_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 1) d940 = true := rfl
private def d896_l1 : List DesubTree := d940 :: d896_l2
private theorem d896_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 4) 1 F 1 d896_l1 = true := checkDesubChildren_cons_of d940_ok d896_l2_ok
private def d941 : DesubTree := (DG 0 1)
private theorem d941_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 4).setP 1 0) d941 = true := rfl
private def d896_l0 : List DesubTree := d941 :: d896_l1
private theorem d896_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 4) 1 F 0 d896_l0 = true := checkDesubChildren_cons_of d941_ok d896_l1_ok
private def d896 : DesubTree := BP 1 d896_l0
private theorem d896_ok : checkDesubTree certSigmaS10Tbl st_3119 (A0.setS 0 4) d896 = true := checkDesubTree_branchP_of rfl d896_l0_ok
private def d830_l4 : List DesubTree := d896 :: d830_l5
private theorem d830_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 A0 0 T 4 d830_l4 = true := checkDesubChildren_cons_of d896_ok d830_l5_ok
private def d942 : DesubTree := (DL 0)
private theorem d942_ok : checkDesubTree certSigmaS10Tbl st_3119 (A0.setS 0 3) d942 = true := rfl
private def d830_l3 : List DesubTree := d942 :: d830_l4
private theorem d830_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 A0 0 T 3 d830_l3 = true := checkDesubChildren_cons_of d942_ok d830_l4_ok
private def d943 : DesubTree := (DL 0)
private theorem d943_ok : checkDesubTree certSigmaS10Tbl st_3119 (A0.setS 0 2) d943 = true := rfl
private def d830_l2 : List DesubTree := d943 :: d830_l3
private theorem d830_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 A0 0 T 2 d830_l2 = true := checkDesubChildren_cons_of d943_ok d830_l3_ok
private def d944_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d944_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 1) 1 F 4 d944_tl = true := rfl
private def d945_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d945_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 1).setP 1 3) 3 T 2 d945_tl = true := rfl
private def d946_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d946_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 1).setP 1 3).setS 3 1) 2 F 4 d946_tl = true := rfl
private def d947_tl : List DesubTree := [(DG 4 1),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DL 3)]
private theorem d947_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 1).setP 1 3).setS 3 1).setP 2 3) 1 T 0 d947_tl = true := rfl
private def d947 : DesubTree := BS 1 d947_tl
private theorem d947_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 1).setP 1 3).setS 3 1).setP 2 3) d947 = true := checkDesubTree_branchS_of rfl d947_tl_ok
private def d946_l3 : List DesubTree := d947 :: d946_tl
private theorem d946_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 1).setP 1 3).setS 3 1) 2 F 3 d946_l3 = true := checkDesubChildren_cons_of d947_ok d946_tl_ok
private def d948 : DesubTree := (DG 1 1)
private theorem d948_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 1).setP 1 3).setS 3 1).setP 2 2) d948 = true := rfl
private def d946_l2 : List DesubTree := d948 :: d946_l3
private theorem d946_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 1).setP 1 3).setS 3 1) 2 F 2 d946_l2 = true := checkDesubChildren_cons_of d948_ok d946_l3_ok
private def d949 : DesubTree := (DG 1 1)
private theorem d949_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 1).setP 1 3).setS 3 1).setP 2 1) d949 = true := rfl
private def d946_l1 : List DesubTree := d949 :: d946_l2
private theorem d946_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 1).setP 1 3).setS 3 1) 2 F 1 d946_l1 = true := checkDesubChildren_cons_of d949_ok d946_l2_ok
private def d950 : DesubTree := (DG 1 1)
private theorem d950_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 1).setP 1 3).setS 3 1).setP 2 0) d950 = true := rfl
private def d946_l0 : List DesubTree := d950 :: d946_l1
private theorem d946_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 1).setP 1 3).setS 3 1) 2 F 0 d946_l0 = true := checkDesubChildren_cons_of d950_ok d946_l1_ok
private def d946 : DesubTree := BP 2 d946_l0
private theorem d946_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 1).setP 1 3).setS 3 1) d946 = true := checkDesubTree_branchP_of rfl d946_l0_ok
private def d945_l1 : List DesubTree := d946 :: d945_tl
private theorem d945_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 1).setP 1 3) 3 T 1 d945_l1 = true := checkDesubChildren_cons_of d946_ok d945_tl_ok
private def d951 : DesubTree := (DG 5 0)
private theorem d951_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 1).setP 1 3).setS 3 0) d951 = true := rfl
private def d945_l0 : List DesubTree := d951 :: d945_l1
private theorem d945_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 1).setP 1 3) 3 T 0 d945_l0 = true := checkDesubChildren_cons_of d951_ok d945_l1_ok
private def d945 : DesubTree := BS 3 d945_l0
private theorem d945_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 1).setP 1 3) d945 = true := checkDesubTree_branchS_of rfl d945_l0_ok
private def d944_l3 : List DesubTree := d945 :: d944_tl
private theorem d944_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 1) 1 F 3 d944_l3 = true := checkDesubChildren_cons_of d945_ok d944_tl_ok
private def d952 : DesubTree := (DG 0 1)
private theorem d952_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 1).setP 1 2) d952 = true := rfl
private def d944_l2 : List DesubTree := d952 :: d944_l3
private theorem d944_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 1) 1 F 2 d944_l2 = true := checkDesubChildren_cons_of d952_ok d944_l3_ok
private def d953 : DesubTree := (DG 0 1)
private theorem d953_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 1).setP 1 1) d953 = true := rfl
private def d944_l1 : List DesubTree := d953 :: d944_l2
private theorem d944_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 1) 1 F 1 d944_l1 = true := checkDesubChildren_cons_of d953_ok d944_l2_ok
private def d954 : DesubTree := (DG 0 1)
private theorem d954_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 1).setP 1 0) d954 = true := rfl
private def d944_l0 : List DesubTree := d954 :: d944_l1
private theorem d944_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 1) 1 F 0 d944_l0 = true := checkDesubChildren_cons_of d954_ok d944_l1_ok
private def d944 : DesubTree := BP 1 d944_l0
private theorem d944_ok : checkDesubTree certSigmaS10Tbl st_3119 (A0.setS 0 1) d944 = true := checkDesubTree_branchP_of rfl d944_l0_ok
private def d830_l1 : List DesubTree := d944 :: d830_l2
private theorem d830_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 A0 0 T 1 d830_l1 = true := checkDesubChildren_cons_of d944_ok d830_l2_ok
private def d955_tl : List DesubTree := []
private theorem d955_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 0) 1 F 9 d955_tl = true := rfl
private def d956_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d956_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 8) 3 T 1 d956_tl = true := rfl
private def d957_tl : List DesubTree := []
private theorem d957_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 9 d957_tl = true := rfl
private def d958_tl : List DesubTree := [(DG 4 1),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DL 3)]
private theorem d958_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8) 1 T 1 d958_tl = true := rfl
private def d959_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 2 [(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 678 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])),(DG 2 1),(DG 2 1),(DN (SW 679 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d959_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0) 0 F 6 d959_tl = true := rfl
private def d960 : DesubTree := (BS 2 [(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 675 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 1),(DG 2 1),(DN (SW 676 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d960_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0).setP 0 5) d960 = true := rfl
private def d959_l5 : List DesubTree := d960 :: d959_tl
private theorem d959_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0) 0 F 5 d959_l5 = true := checkDesubChildren_cons_of d960_ok d959_tl_ok
private def d961 : DesubTree := (DG 0 0)
private theorem d961_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0).setP 0 4) d961 = true := rfl
private def d959_l4 : List DesubTree := d961 :: d959_l5
private theorem d959_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0) 0 F 4 d959_l4 = true := checkDesubChildren_cons_of d961_ok d959_l5_ok
private def d962 : DesubTree := (DG 0 0)
private theorem d962_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0).setP 0 3) d962 = true := rfl
private def d959_l3 : List DesubTree := d962 :: d959_l4
private theorem d959_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0) 0 F 3 d959_l3 = true := checkDesubChildren_cons_of d962_ok d959_l4_ok
private def d963 : DesubTree := (DG 0 0)
private theorem d963_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0).setP 0 2) d963 = true := rfl
private def d959_l2 : List DesubTree := d963 :: d959_l3
private theorem d959_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0) 0 F 2 d959_l2 = true := checkDesubChildren_cons_of d963_ok d959_l3_ok
private def d964 : DesubTree := (DG 0 0)
private theorem d964_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0).setP 0 1) d964 = true := rfl
private def d959_l1 : List DesubTree := d964 :: d959_l2
private theorem d959_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0) 0 F 1 d959_l1 = true := checkDesubChildren_cons_of d964_ok d959_l2_ok
private def d965 : DesubTree := (DG 0 0)
private theorem d965_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0).setP 0 0) d965 = true := rfl
private def d959_l0 : List DesubTree := d965 :: d959_l1
private theorem d959_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0) 0 F 0 d959_l0 = true := checkDesubChildren_cons_of d965_ok d959_l1_ok
private def d959 : DesubTree := BP 0 d959_l0
private theorem d959_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8).setS 1 0) d959 = true := checkDesubTree_branchP_of rfl d959_l0_ok
private def d958_l0 : List DesubTree := d959 :: d958_tl
private theorem d958_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8) 1 T 0 d958_l0 = true := checkDesubChildren_cons_of d959_ok d958_tl_ok
private def d958 : DesubTree := BS 1 d958_l0
private theorem d958_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 8) d958 = true := checkDesubTree_branchS_of rfl d958_l0_ok
private def d957_l8 : List DesubTree := d958 :: d957_tl
private theorem d957_l8_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 8 d957_l8 = true := checkDesubChildren_cons_of d958_ok d957_tl_ok
private def d966 : DesubTree := (DG 1 1)
private theorem d966_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 7) d966 = true := rfl
private def d957_l7 : List DesubTree := d966 :: d957_l8
private theorem d957_l7_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 7 d957_l7 = true := checkDesubChildren_cons_of d966_ok d957_l8_ok
private def d967 : DesubTree := (DG 1 1)
private theorem d967_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 6) d967 = true := rfl
private def d957_l6 : List DesubTree := d967 :: d957_l7
private theorem d957_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 6 d957_l6 = true := checkDesubChildren_cons_of d967_ok d957_l7_ok
private def d968_tl : List DesubTree := [(DG 4 1),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DL 3)]
private theorem d968_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5) 1 T 1 d968_tl = true := rfl
private def d969_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 2 [(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 677 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 1),(DG 2 1),(DN (SW 678 2 0 3 1 [6,7,1,2,0,9,8,4,3,5]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d969_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0) 0 F 6 d969_tl = true := rfl
private def d970 : DesubTree := (BS 2 [(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 672 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 1),(DG 2 1),(DN (SW 673 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d970_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0).setP 0 5) d970 = true := rfl
private def d969_l5 : List DesubTree := d970 :: d969_tl
private theorem d969_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0) 0 F 5 d969_l5 = true := checkDesubChildren_cons_of d970_ok d969_tl_ok
private def d971 : DesubTree := (DG 0 0)
private theorem d971_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0).setP 0 4) d971 = true := rfl
private def d969_l4 : List DesubTree := d971 :: d969_l5
private theorem d969_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0) 0 F 4 d969_l4 = true := checkDesubChildren_cons_of d971_ok d969_l5_ok
private def d972 : DesubTree := (DG 0 0)
private theorem d972_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0).setP 0 3) d972 = true := rfl
private def d969_l3 : List DesubTree := d972 :: d969_l4
private theorem d969_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0) 0 F 3 d969_l3 = true := checkDesubChildren_cons_of d972_ok d969_l4_ok
private def d973 : DesubTree := (DG 0 0)
private theorem d973_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0).setP 0 2) d973 = true := rfl
private def d969_l2 : List DesubTree := d973 :: d969_l3
private theorem d969_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0) 0 F 2 d969_l2 = true := checkDesubChildren_cons_of d973_ok d969_l3_ok
private def d974 : DesubTree := (DG 0 0)
private theorem d974_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0).setP 0 1) d974 = true := rfl
private def d969_l1 : List DesubTree := d974 :: d969_l2
private theorem d969_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0) 0 F 1 d969_l1 = true := checkDesubChildren_cons_of d974_ok d969_l2_ok
private def d975 : DesubTree := (DG 0 0)
private theorem d975_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0).setP 0 0) d975 = true := rfl
private def d969_l0 : List DesubTree := d975 :: d969_l1
private theorem d969_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0) 0 F 0 d969_l0 = true := checkDesubChildren_cons_of d975_ok d969_l1_ok
private def d969 : DesubTree := BP 0 d969_l0
private theorem d969_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5).setS 1 0) d969 = true := checkDesubTree_branchP_of rfl d969_l0_ok
private def d968_l0 : List DesubTree := d969 :: d968_tl
private theorem d968_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5) 1 T 0 d968_l0 = true := checkDesubChildren_cons_of d969_ok d968_tl_ok
private def d968 : DesubTree := BS 1 d968_l0
private theorem d968_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 5) d968 = true := checkDesubTree_branchS_of rfl d968_l0_ok
private def d957_l5 : List DesubTree := d968 :: d957_l6
private theorem d957_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 5 d957_l5 = true := checkDesubChildren_cons_of d968_ok d957_l6_ok
private def d976 : DesubTree := (DG 1 1)
private theorem d976_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 4) d976 = true := rfl
private def d957_l4 : List DesubTree := d976 :: d957_l5
private theorem d957_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 4 d957_l4 = true := checkDesubChildren_cons_of d976_ok d957_l5_ok
private def d977 : DesubTree := (DG 1 1)
private theorem d977_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 3) d977 = true := rfl
private def d957_l3 : List DesubTree := d977 :: d957_l4
private theorem d957_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 3 d957_l3 = true := checkDesubChildren_cons_of d977_ok d957_l4_ok
private def d978 : DesubTree := (DG 1 1)
private theorem d978_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 2) d978 = true := rfl
private def d957_l2 : List DesubTree := d978 :: d957_l3
private theorem d957_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 2 d957_l2 = true := checkDesubChildren_cons_of d978_ok d957_l3_ok
private def d979 : DesubTree := (DG 1 1)
private theorem d979_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 1) d979 = true := rfl
private def d957_l1 : List DesubTree := d979 :: d957_l2
private theorem d957_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 1 d957_l1 = true := checkDesubChildren_cons_of d979_ok d957_l2_ok
private def d980 : DesubTree := (DG 1 1)
private theorem d980_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 8).setS 3 0).setP 2 0) d980 = true := rfl
private def d957_l0 : List DesubTree := d980 :: d957_l1
private theorem d957_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) 2 F 0 d957_l0 = true := checkDesubChildren_cons_of d980_ok d957_l1_ok
private def d957 : DesubTree := BP 2 d957_l0
private theorem d957_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 8).setS 3 0) d957 = true := checkDesubTree_branchP_of rfl d957_l0_ok
private def d956_l0 : List DesubTree := d957 :: d956_tl
private theorem d956_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 8) 3 T 0 d956_l0 = true := checkDesubChildren_cons_of d957_ok d956_tl_ok
private def d956 : DesubTree := BS 3 d956_l0
private theorem d956_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 8) d956 = true := checkDesubTree_branchS_of rfl d956_l0_ok
private def d955_l8 : List DesubTree := d956 :: d955_tl
private theorem d955_l8_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 0) 1 F 8 d955_l8 = true := checkDesubChildren_cons_of d956_ok d955_tl_ok
private def d981 : DesubTree := (DG 0 1)
private theorem d981_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 7) d981 = true := rfl
private def d955_l7 : List DesubTree := d981 :: d955_l8
private theorem d955_l7_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 0) 1 F 7 d955_l7 = true := checkDesubChildren_cons_of d981_ok d955_l8_ok
private def d982 : DesubTree := (DG 0 1)
private theorem d982_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 6) d982 = true := rfl
private def d955_l6 : List DesubTree := d982 :: d955_l7
private theorem d955_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 0) 1 F 6 d955_l6 = true := checkDesubChildren_cons_of d982_ok d955_l7_ok
private def d983_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d983_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 5) 3 T 1 d983_tl = true := rfl
private def d984_tl : List DesubTree := []
private theorem d984_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 9 d984_tl = true := rfl
private def d985_tl : List DesubTree := [(DG 4 1),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DL 3)]
private theorem d985_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8) 1 T 1 d985_tl = true := rfl
private def d986_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 2 [(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 673 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DN (SW 676 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d986_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0) 0 F 6 d986_tl = true := rfl
private def d987 : DesubTree := (BS 2 [(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 671 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 1),(DG 2 1),(DN (SW 674 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d987_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0).setP 0 5) d987 = true := rfl
private def d986_l5 : List DesubTree := d987 :: d986_tl
private theorem d986_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0) 0 F 5 d986_l5 = true := checkDesubChildren_cons_of d987_ok d986_tl_ok
private def d988 : DesubTree := (DG 0 0)
private theorem d988_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0).setP 0 4) d988 = true := rfl
private def d986_l4 : List DesubTree := d988 :: d986_l5
private theorem d986_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0) 0 F 4 d986_l4 = true := checkDesubChildren_cons_of d988_ok d986_l5_ok
private def d989 : DesubTree := (DG 0 0)
private theorem d989_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0).setP 0 3) d989 = true := rfl
private def d986_l3 : List DesubTree := d989 :: d986_l4
private theorem d986_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0) 0 F 3 d986_l3 = true := checkDesubChildren_cons_of d989_ok d986_l4_ok
private def d990 : DesubTree := (DG 0 0)
private theorem d990_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0).setP 0 2) d990 = true := rfl
private def d986_l2 : List DesubTree := d990 :: d986_l3
private theorem d986_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0) 0 F 2 d986_l2 = true := checkDesubChildren_cons_of d990_ok d986_l3_ok
private def d991 : DesubTree := (DG 0 0)
private theorem d991_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0).setP 0 1) d991 = true := rfl
private def d986_l1 : List DesubTree := d991 :: d986_l2
private theorem d986_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0) 0 F 1 d986_l1 = true := checkDesubChildren_cons_of d991_ok d986_l2_ok
private def d992 : DesubTree := (DG 0 0)
private theorem d992_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0).setP 0 0) d992 = true := rfl
private def d986_l0 : List DesubTree := d992 :: d986_l1
private theorem d986_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0) 0 F 0 d986_l0 = true := checkDesubChildren_cons_of d992_ok d986_l1_ok
private def d986 : DesubTree := BP 0 d986_l0
private theorem d986_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8).setS 1 0) d986 = true := checkDesubTree_branchP_of rfl d986_l0_ok
private def d985_l0 : List DesubTree := d986 :: d985_tl
private theorem d985_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8) 1 T 0 d985_l0 = true := checkDesubChildren_cons_of d986_ok d985_tl_ok
private def d985 : DesubTree := BS 1 d985_l0
private theorem d985_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 8) d985 = true := checkDesubTree_branchS_of rfl d985_l0_ok
private def d984_l8 : List DesubTree := d985 :: d984_tl
private theorem d984_l8_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 8 d984_l8 = true := checkDesubChildren_cons_of d985_ok d984_tl_ok
private def d993 : DesubTree := (DG 1 1)
private theorem d993_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 7) d993 = true := rfl
private def d984_l7 : List DesubTree := d993 :: d984_l8
private theorem d984_l7_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 7 d984_l7 = true := checkDesubChildren_cons_of d993_ok d984_l8_ok
private def d994 : DesubTree := (DG 1 1)
private theorem d994_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 6) d994 = true := rfl
private def d984_l6 : List DesubTree := d994 :: d984_l7
private theorem d984_l6_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 6 d984_l6 = true := checkDesubChildren_cons_of d994_ok d984_l7_ok
private def d995_tl : List DesubTree := [(DG 4 1),(DL 3),(DL 3),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DL 3),(DL 3)]
private theorem d995_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5) 1 T 1 d995_tl = true := rfl
private def d996_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 2 [(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 672 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 1),(DG 2 1),(DN (SW 675 1 2 0 3 [4,3,5,6,7,0,1,2,8,9]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d996_tl_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0) 0 F 6 d996_tl = true := rfl
private def d997 : DesubTree := (BS 2 [(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 670 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 671 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d997_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0).setP 0 5) d997 = true := rfl
private def d996_l5 : List DesubTree := d997 :: d996_tl
private theorem d996_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0) 0 F 5 d996_l5 = true := checkDesubChildren_cons_of d997_ok d996_tl_ok
private def d998 : DesubTree := (DG 0 0)
private theorem d998_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0).setP 0 4) d998 = true := rfl
private def d996_l4 : List DesubTree := d998 :: d996_l5
private theorem d996_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0) 0 F 4 d996_l4 = true := checkDesubChildren_cons_of d998_ok d996_l5_ok
private def d999 : DesubTree := (DG 0 0)
private theorem d999_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0).setP 0 3) d999 = true := rfl
private def d996_l3 : List DesubTree := d999 :: d996_l4
private theorem d996_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0) 0 F 3 d996_l3 = true := checkDesubChildren_cons_of d999_ok d996_l4_ok
private def d1000 : DesubTree := (DG 0 0)
private theorem d1000_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0).setP 0 2) d1000 = true := rfl
private def d996_l2 : List DesubTree := d1000 :: d996_l3
private theorem d996_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0) 0 F 2 d996_l2 = true := checkDesubChildren_cons_of d1000_ok d996_l3_ok
private def d1001 : DesubTree := (DG 0 0)
private theorem d1001_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0).setP 0 1) d1001 = true := rfl
private def d996_l1 : List DesubTree := d1001 :: d996_l2
private theorem d996_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0) 0 F 1 d996_l1 = true := checkDesubChildren_cons_of d1001_ok d996_l2_ok
private def d1002 : DesubTree := (DG 0 0)
private theorem d1002_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0).setP 0 0) d1002 = true := rfl
private def d996_l0 : List DesubTree := d1002 :: d996_l1
private theorem d996_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0) 0 F 0 d996_l0 = true := checkDesubChildren_cons_of d1002_ok d996_l1_ok
private def d996 : DesubTree := BP 0 d996_l0
private theorem d996_ok : checkDesubTree certSigmaS10Tbl st_3119 (((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5).setS 1 0) d996 = true := checkDesubTree_branchP_of rfl d996_l0_ok
private def d995_l0 : List DesubTree := d996 :: d995_tl
private theorem d995_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5) 1 T 0 d995_l0 = true := checkDesubChildren_cons_of d996_ok d995_tl_ok
private def d995 : DesubTree := BS 1 d995_l0
private theorem d995_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 5) d995 = true := checkDesubTree_branchS_of rfl d995_l0_ok
private def d984_l5 : List DesubTree := d995 :: d984_l6
private theorem d984_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 5 d984_l5 = true := checkDesubChildren_cons_of d995_ok d984_l6_ok
private def d1003 : DesubTree := (DG 1 1)
private theorem d1003_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 4) d1003 = true := rfl
private def d984_l4 : List DesubTree := d1003 :: d984_l5
private theorem d984_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 4 d984_l4 = true := checkDesubChildren_cons_of d1003_ok d984_l5_ok
private def d1004 : DesubTree := (DG 1 1)
private theorem d1004_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 3) d1004 = true := rfl
private def d984_l3 : List DesubTree := d1004 :: d984_l4
private theorem d984_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 3 d984_l3 = true := checkDesubChildren_cons_of d1004_ok d984_l4_ok
private def d1005 : DesubTree := (DG 1 1)
private theorem d1005_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 2) d1005 = true := rfl
private def d984_l2 : List DesubTree := d1005 :: d984_l3
private theorem d984_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 2 d984_l2 = true := checkDesubChildren_cons_of d1005_ok d984_l3_ok
private def d1006 : DesubTree := (DG 1 1)
private theorem d1006_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 1) d1006 = true := rfl
private def d984_l1 : List DesubTree := d1006 :: d984_l2
private theorem d984_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 1 d984_l1 = true := checkDesubChildren_cons_of d1006_ok d984_l2_ok
private def d1007 : DesubTree := (DG 1 1)
private theorem d1007_ok : checkDesubTree certSigmaS10Tbl st_3119 ((((A0.setS 0 0).setP 1 5).setS 3 0).setP 2 0) d1007 = true := rfl
private def d984_l0 : List DesubTree := d1007 :: d984_l1
private theorem d984_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) 2 F 0 d984_l0 = true := checkDesubChildren_cons_of d1007_ok d984_l1_ok
private def d984 : DesubTree := BP 2 d984_l0
private theorem d984_ok : checkDesubTree certSigmaS10Tbl st_3119 (((A0.setS 0 0).setP 1 5).setS 3 0) d984 = true := checkDesubTree_branchP_of rfl d984_l0_ok
private def d983_l0 : List DesubTree := d984 :: d983_tl
private theorem d983_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 5) 3 T 0 d983_l0 = true := checkDesubChildren_cons_of d984_ok d983_tl_ok
private def d983 : DesubTree := BS 3 d983_l0
private theorem d983_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 5) d983 = true := checkDesubTree_branchS_of rfl d983_l0_ok
private def d955_l5 : List DesubTree := d983 :: d955_l6
private theorem d955_l5_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 0) 1 F 5 d955_l5 = true := checkDesubChildren_cons_of d983_ok d955_l6_ok
private def d1008 : DesubTree := (DG 0 1)
private theorem d1008_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 4) d1008 = true := rfl
private def d955_l4 : List DesubTree := d1008 :: d955_l5
private theorem d955_l4_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 0) 1 F 4 d955_l4 = true := checkDesubChildren_cons_of d1008_ok d955_l5_ok
private def d1009 : DesubTree := (DG 0 1)
private theorem d1009_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 3) d1009 = true := rfl
private def d955_l3 : List DesubTree := d1009 :: d955_l4
private theorem d955_l3_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 0) 1 F 3 d955_l3 = true := checkDesubChildren_cons_of d1009_ok d955_l4_ok
private def d1010 : DesubTree := (DG 0 1)
private theorem d1010_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 2) d1010 = true := rfl
private def d955_l2 : List DesubTree := d1010 :: d955_l3
private theorem d955_l2_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 0) 1 F 2 d955_l2 = true := checkDesubChildren_cons_of d1010_ok d955_l3_ok
private def d1011 : DesubTree := (DG 0 1)
private theorem d1011_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 1) d1011 = true := rfl
private def d955_l1 : List DesubTree := d1011 :: d955_l2
private theorem d955_l1_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 0) 1 F 1 d955_l1 = true := checkDesubChildren_cons_of d1011_ok d955_l2_ok
private def d1012 : DesubTree := (DG 0 1)
private theorem d1012_ok : checkDesubTree certSigmaS10Tbl st_3119 ((A0.setS 0 0).setP 1 0) d1012 = true := rfl
private def d955_l0 : List DesubTree := d1012 :: d955_l1
private theorem d955_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 (A0.setS 0 0) 1 F 0 d955_l0 = true := checkDesubChildren_cons_of d1012_ok d955_l1_ok
private def d955 : DesubTree := BP 1 d955_l0
private theorem d955_ok : checkDesubTree certSigmaS10Tbl st_3119 (A0.setS 0 0) d955 = true := checkDesubTree_branchP_of rfl d955_l0_ok
private def d830_l0 : List DesubTree := d955 :: d830_l1
private theorem d830_l0_ok : checkDesubChildren certSigmaS10Tbl st_3119 A0 0 T 0 d830_l0 = true := checkDesubChildren_cons_of d955_ok d830_l1_ok
private def d830 : DesubTree := BS 0 d830_l0
private theorem d830_ok : checkDesubTree certSigmaS10Tbl st_3119 A0 d830 = true := checkDesubTree_branchS_of rfl d830_l0_ok
private theorem st_3119_ok : ∃ st mv, certSigmaS10Tbl.get 3119 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3119) (mv := MD d830) rfl (checkSigmaMove_desub_of rfl d830_ok)

private def st_3120 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d1013_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1013_tl_ok : checkDesubChildren certSigmaS10Tbl st_3120 A0 0 T 2 d1013_tl = true := rfl
private def d1014_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d1014_tl_ok : checkDesubChildren certSigmaS10Tbl st_3120 (A0.setS 0 1) 2 F 4 d1014_tl = true := rfl
private def d1015_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 707 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1015_tl_ok : checkDesubChildren certSigmaS10Tbl st_3120 ((A0.setS 0 1).setP 2 3) 1 T 0 d1015_tl = true := rfl
private def d1015 : DesubTree := BS 1 d1015_tl
private theorem d1015_ok : checkDesubTree certSigmaS10Tbl st_3120 ((A0.setS 0 1).setP 2 3) d1015 = true := checkDesubTree_branchS_of rfl d1015_tl_ok
private def d1014_l3 : List DesubTree := d1015 :: d1014_tl
private theorem d1014_l3_ok : checkDesubChildren certSigmaS10Tbl st_3120 (A0.setS 0 1) 2 F 3 d1014_l3 = true := checkDesubChildren_cons_of d1015_ok d1014_tl_ok
private def d1016 : DesubTree := (DG 3 1)
private theorem d1016_ok : checkDesubTree certSigmaS10Tbl st_3120 ((A0.setS 0 1).setP 2 2) d1016 = true := rfl
private def d1014_l2 : List DesubTree := d1016 :: d1014_l3
private theorem d1014_l2_ok : checkDesubChildren certSigmaS10Tbl st_3120 (A0.setS 0 1) 2 F 2 d1014_l2 = true := checkDesubChildren_cons_of d1016_ok d1014_l3_ok
private def d1017 : DesubTree := (DG 3 1)
private theorem d1017_ok : checkDesubTree certSigmaS10Tbl st_3120 ((A0.setS 0 1).setP 2 1) d1017 = true := rfl
private def d1014_l1 : List DesubTree := d1017 :: d1014_l2
private theorem d1014_l1_ok : checkDesubChildren certSigmaS10Tbl st_3120 (A0.setS 0 1) 2 F 1 d1014_l1 = true := checkDesubChildren_cons_of d1017_ok d1014_l2_ok
private def d1018 : DesubTree := (DG 3 1)
private theorem d1018_ok : checkDesubTree certSigmaS10Tbl st_3120 ((A0.setS 0 1).setP 2 0) d1018 = true := rfl
private def d1014_l0 : List DesubTree := d1018 :: d1014_l1
private theorem d1014_l0_ok : checkDesubChildren certSigmaS10Tbl st_3120 (A0.setS 0 1) 2 F 0 d1014_l0 = true := checkDesubChildren_cons_of d1018_ok d1014_l1_ok
private def d1014 : DesubTree := BP 2 d1014_l0
private theorem d1014_ok : checkDesubTree certSigmaS10Tbl st_3120 (A0.setS 0 1) d1014 = true := checkDesubTree_branchP_of rfl d1014_l0_ok
private def d1013_l1 : List DesubTree := d1014 :: d1013_tl
private theorem d1013_l1_ok : checkDesubChildren certSigmaS10Tbl st_3120 A0 0 T 1 d1013_l1 = true := checkDesubChildren_cons_of d1014_ok d1013_tl_ok
private def d1019 : DesubTree := (DL 0)
private theorem d1019_ok : checkDesubTree certSigmaS10Tbl st_3120 (A0.setS 0 0) d1019 = true := rfl
private def d1013_l0 : List DesubTree := d1019 :: d1013_l1
private theorem d1013_l0_ok : checkDesubChildren certSigmaS10Tbl st_3120 A0 0 T 0 d1013_l0 = true := checkDesubChildren_cons_of d1019_ok d1013_l1_ok
private def d1013 : DesubTree := BS 0 d1013_l0
private theorem d1013_ok : checkDesubTree certSigmaS10Tbl st_3120 A0 d1013 = true := checkDesubTree_branchS_of rfl d1013_l0_ok
private theorem st_3120_ok : ∃ st mv, certSigmaS10Tbl.get 3120 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3120) (mv := MD d1013) rfl (checkSigmaMove_desub_of rfl d1013_ok)

private def st_3121 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d1020_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1020_tl_ok : checkDesubChildren certSigmaS10Tbl st_3121 A0 0 T 2 d1020_tl = true := rfl
private def d1021_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d1021_tl_ok : checkDesubChildren certSigmaS10Tbl st_3121 (A0.setS 0 1) 2 F 4 d1021_tl = true := rfl
private def d1022_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3646 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1022_tl_ok : checkDesubChildren certSigmaS10Tbl st_3121 ((A0.setS 0 1).setP 2 3) 1 T 0 d1022_tl = true := rfl
private def d1022 : DesubTree := BS 1 d1022_tl
private theorem d1022_ok : checkDesubTree certSigmaS10Tbl st_3121 ((A0.setS 0 1).setP 2 3) d1022 = true := checkDesubTree_branchS_of rfl d1022_tl_ok
private def d1021_l3 : List DesubTree := d1022 :: d1021_tl
private theorem d1021_l3_ok : checkDesubChildren certSigmaS10Tbl st_3121 (A0.setS 0 1) 2 F 3 d1021_l3 = true := checkDesubChildren_cons_of d1022_ok d1021_tl_ok
private def d1023 : DesubTree := (DG 3 1)
private theorem d1023_ok : checkDesubTree certSigmaS10Tbl st_3121 ((A0.setS 0 1).setP 2 2) d1023 = true := rfl
private def d1021_l2 : List DesubTree := d1023 :: d1021_l3
private theorem d1021_l2_ok : checkDesubChildren certSigmaS10Tbl st_3121 (A0.setS 0 1) 2 F 2 d1021_l2 = true := checkDesubChildren_cons_of d1023_ok d1021_l3_ok
private def d1024 : DesubTree := (DG 3 1)
private theorem d1024_ok : checkDesubTree certSigmaS10Tbl st_3121 ((A0.setS 0 1).setP 2 1) d1024 = true := rfl
private def d1021_l1 : List DesubTree := d1024 :: d1021_l2
private theorem d1021_l1_ok : checkDesubChildren certSigmaS10Tbl st_3121 (A0.setS 0 1) 2 F 1 d1021_l1 = true := checkDesubChildren_cons_of d1024_ok d1021_l2_ok
private def d1025 : DesubTree := (DG 3 1)
private theorem d1025_ok : checkDesubTree certSigmaS10Tbl st_3121 ((A0.setS 0 1).setP 2 0) d1025 = true := rfl
private def d1021_l0 : List DesubTree := d1025 :: d1021_l1
private theorem d1021_l0_ok : checkDesubChildren certSigmaS10Tbl st_3121 (A0.setS 0 1) 2 F 0 d1021_l0 = true := checkDesubChildren_cons_of d1025_ok d1021_l1_ok
private def d1021 : DesubTree := BP 2 d1021_l0
private theorem d1021_ok : checkDesubTree certSigmaS10Tbl st_3121 (A0.setS 0 1) d1021 = true := checkDesubTree_branchP_of rfl d1021_l0_ok
private def d1020_l1 : List DesubTree := d1021 :: d1020_tl
private theorem d1020_l1_ok : checkDesubChildren certSigmaS10Tbl st_3121 A0 0 T 1 d1020_l1 = true := checkDesubChildren_cons_of d1021_ok d1020_tl_ok
private def d1026 : DesubTree := (DL 0)
private theorem d1026_ok : checkDesubTree certSigmaS10Tbl st_3121 (A0.setS 0 0) d1026 = true := rfl
private def d1020_l0 : List DesubTree := d1026 :: d1020_l1
private theorem d1020_l0_ok : checkDesubChildren certSigmaS10Tbl st_3121 A0 0 T 0 d1020_l0 = true := checkDesubChildren_cons_of d1026_ok d1020_l1_ok
private def d1020 : DesubTree := BS 0 d1020_l0
private theorem d1020_ok : checkDesubTree certSigmaS10Tbl st_3121 A0 d1020 = true := checkDesubTree_branchS_of rfl d1020_l0_ok
private theorem st_3121_ok : ∃ st mv, certSigmaS10Tbl.get 3121 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3121) (mv := MD d1020) rfl (checkSigmaMove_desub_of rfl d1020_ok)

private def st_3122 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T]] [T] [])] 7)
private def d1027_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1027_tl_ok : checkDesubChildren certSigmaS10Tbl st_3122 A0 0 T 1 d1027_tl = true := rfl
private def d1028_tl : List DesubTree := []
private theorem d1028_tl_ok : checkDesubChildren certSigmaS10Tbl st_3122 (A0.setS 0 0) 2 F 9 d1028_tl = true := rfl
private def d1029_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1029_tl_ok : checkDesubChildren certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 8) 1 T 1 d1029_tl = true := rfl
private def d1030_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 713 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 715 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d1030_tl_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 6 d1030_tl = true := rfl
private def d1031 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 709 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 711 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d1031_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 5) d1031 = true := rfl
private def d1030_l5 : List DesubTree := d1031 :: d1030_tl
private theorem d1030_l5_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 5 d1030_l5 = true := checkDesubChildren_cons_of d1031_ok d1030_tl_ok
private def d1032 : DesubTree := (DR 0)
private theorem d1032_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 4) d1032 = true := rfl
private def d1030_l4 : List DesubTree := d1032 :: d1030_l5
private theorem d1030_l4_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 4 d1030_l4 = true := checkDesubChildren_cons_of d1032_ok d1030_l5_ok
private def d1033 : DesubTree := (DR 0)
private theorem d1033_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 3) d1033 = true := rfl
private def d1030_l3 : List DesubTree := d1033 :: d1030_l4
private theorem d1030_l3_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 3 d1030_l3 = true := checkDesubChildren_cons_of d1033_ok d1030_l4_ok
private def d1034 : DesubTree := (DR 0)
private theorem d1034_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 2) d1034 = true := rfl
private def d1030_l2 : List DesubTree := d1034 :: d1030_l3
private theorem d1030_l2_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 2 d1030_l2 = true := checkDesubChildren_cons_of d1034_ok d1030_l3_ok
private def d1035 : DesubTree := (DR 0)
private theorem d1035_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 1) d1035 = true := rfl
private def d1030_l1 : List DesubTree := d1035 :: d1030_l2
private theorem d1030_l1_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 1 d1030_l1 = true := checkDesubChildren_cons_of d1035_ok d1030_l2_ok
private def d1036 : DesubTree := (DR 0)
private theorem d1036_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 0) d1036 = true := rfl
private def d1030_l0 : List DesubTree := d1036 :: d1030_l1
private theorem d1030_l0_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 0 d1030_l0 = true := checkDesubChildren_cons_of d1036_ok d1030_l1_ok
private def d1030 : DesubTree := BP 0 d1030_l0
private theorem d1030_ok : checkDesubTree certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 8).setS 1 0) d1030 = true := checkDesubTree_branchP_of rfl d1030_l0_ok
private def d1029_l0 : List DesubTree := d1030 :: d1029_tl
private theorem d1029_l0_ok : checkDesubChildren certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 8) 1 T 0 d1029_l0 = true := checkDesubChildren_cons_of d1030_ok d1029_tl_ok
private def d1029 : DesubTree := BS 1 d1029_l0
private theorem d1029_ok : checkDesubTree certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 8) d1029 = true := checkDesubTree_branchS_of rfl d1029_l0_ok
private def d1028_l8 : List DesubTree := d1029 :: d1028_tl
private theorem d1028_l8_ok : checkDesubChildren certSigmaS10Tbl st_3122 (A0.setS 0 0) 2 F 8 d1028_l8 = true := checkDesubChildren_cons_of d1029_ok d1028_tl_ok
private def d1037 : DesubTree := (DG 3 1)
private theorem d1037_ok : checkDesubTree certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 7) d1037 = true := rfl
private def d1028_l7 : List DesubTree := d1037 :: d1028_l8
private theorem d1028_l7_ok : checkDesubChildren certSigmaS10Tbl st_3122 (A0.setS 0 0) 2 F 7 d1028_l7 = true := checkDesubChildren_cons_of d1037_ok d1028_l8_ok
private def d1038 : DesubTree := (DG 3 1)
private theorem d1038_ok : checkDesubTree certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 6) d1038 = true := rfl
private def d1028_l6 : List DesubTree := d1038 :: d1028_l7
private theorem d1028_l6_ok : checkDesubChildren certSigmaS10Tbl st_3122 (A0.setS 0 0) 2 F 6 d1028_l6 = true := checkDesubChildren_cons_of d1038_ok d1028_l7_ok
private def d1039_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d1039_tl_ok : checkDesubChildren certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 5) 1 T 1 d1039_tl = true := rfl
private def d1040_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 712 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 714 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d1040_tl_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 6 d1040_tl = true := rfl
private def d1041 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 708 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 710 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d1041_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 5) d1041 = true := rfl
private def d1040_l5 : List DesubTree := d1041 :: d1040_tl
private theorem d1040_l5_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 5 d1040_l5 = true := checkDesubChildren_cons_of d1041_ok d1040_tl_ok
private def d1042 : DesubTree := (DR 0)
private theorem d1042_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 4) d1042 = true := rfl
private def d1040_l4 : List DesubTree := d1042 :: d1040_l5
private theorem d1040_l4_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 4 d1040_l4 = true := checkDesubChildren_cons_of d1042_ok d1040_l5_ok
private def d1043 : DesubTree := (DR 0)
private theorem d1043_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 3) d1043 = true := rfl
private def d1040_l3 : List DesubTree := d1043 :: d1040_l4
private theorem d1040_l3_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 3 d1040_l3 = true := checkDesubChildren_cons_of d1043_ok d1040_l4_ok
private def d1044 : DesubTree := (DR 0)
private theorem d1044_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 2) d1044 = true := rfl
private def d1040_l2 : List DesubTree := d1044 :: d1040_l3
private theorem d1040_l2_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 2 d1040_l2 = true := checkDesubChildren_cons_of d1044_ok d1040_l3_ok
private def d1045 : DesubTree := (DR 0)
private theorem d1045_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 1) d1045 = true := rfl
private def d1040_l1 : List DesubTree := d1045 :: d1040_l2
private theorem d1040_l1_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 1 d1040_l1 = true := checkDesubChildren_cons_of d1045_ok d1040_l2_ok
private def d1046 : DesubTree := (DR 0)
private theorem d1046_ok : checkDesubTree certSigmaS10Tbl st_3122 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 0) d1046 = true := rfl
private def d1040_l0 : List DesubTree := d1046 :: d1040_l1
private theorem d1040_l0_ok : checkDesubChildren certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 0 d1040_l0 = true := checkDesubChildren_cons_of d1046_ok d1040_l1_ok
private def d1040 : DesubTree := BP 0 d1040_l0
private theorem d1040_ok : checkDesubTree certSigmaS10Tbl st_3122 (((A0.setS 0 0).setP 2 5).setS 1 0) d1040 = true := checkDesubTree_branchP_of rfl d1040_l0_ok
private def d1039_l0 : List DesubTree := d1040 :: d1039_tl
private theorem d1039_l0_ok : checkDesubChildren certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 5) 1 T 0 d1039_l0 = true := checkDesubChildren_cons_of d1040_ok d1039_tl_ok
private def d1039 : DesubTree := BS 1 d1039_l0
private theorem d1039_ok : checkDesubTree certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 5) d1039 = true := checkDesubTree_branchS_of rfl d1039_l0_ok
private def d1028_l5 : List DesubTree := d1039 :: d1028_l6
private theorem d1028_l5_ok : checkDesubChildren certSigmaS10Tbl st_3122 (A0.setS 0 0) 2 F 5 d1028_l5 = true := checkDesubChildren_cons_of d1039_ok d1028_l6_ok
private def d1047 : DesubTree := (DG 3 1)
private theorem d1047_ok : checkDesubTree certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 4) d1047 = true := rfl
private def d1028_l4 : List DesubTree := d1047 :: d1028_l5
private theorem d1028_l4_ok : checkDesubChildren certSigmaS10Tbl st_3122 (A0.setS 0 0) 2 F 4 d1028_l4 = true := checkDesubChildren_cons_of d1047_ok d1028_l5_ok
private def d1048 : DesubTree := (DG 3 1)
private theorem d1048_ok : checkDesubTree certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 3) d1048 = true := rfl
private def d1028_l3 : List DesubTree := d1048 :: d1028_l4
private theorem d1028_l3_ok : checkDesubChildren certSigmaS10Tbl st_3122 (A0.setS 0 0) 2 F 3 d1028_l3 = true := checkDesubChildren_cons_of d1048_ok d1028_l4_ok
private def d1049 : DesubTree := (DG 3 1)
private theorem d1049_ok : checkDesubTree certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 2) d1049 = true := rfl
private def d1028_l2 : List DesubTree := d1049 :: d1028_l3
private theorem d1028_l2_ok : checkDesubChildren certSigmaS10Tbl st_3122 (A0.setS 0 0) 2 F 2 d1028_l2 = true := checkDesubChildren_cons_of d1049_ok d1028_l3_ok
private def d1050 : DesubTree := (DG 3 1)
private theorem d1050_ok : checkDesubTree certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 1) d1050 = true := rfl
private def d1028_l1 : List DesubTree := d1050 :: d1028_l2
private theorem d1028_l1_ok : checkDesubChildren certSigmaS10Tbl st_3122 (A0.setS 0 0) 2 F 1 d1028_l1 = true := checkDesubChildren_cons_of d1050_ok d1028_l2_ok
private def d1051 : DesubTree := (DG 3 1)
private theorem d1051_ok : checkDesubTree certSigmaS10Tbl st_3122 ((A0.setS 0 0).setP 2 0) d1051 = true := rfl
private def d1028_l0 : List DesubTree := d1051 :: d1028_l1
private theorem d1028_l0_ok : checkDesubChildren certSigmaS10Tbl st_3122 (A0.setS 0 0) 2 F 0 d1028_l0 = true := checkDesubChildren_cons_of d1051_ok d1028_l1_ok
private def d1028 : DesubTree := BP 2 d1028_l0
private theorem d1028_ok : checkDesubTree certSigmaS10Tbl st_3122 (A0.setS 0 0) d1028 = true := checkDesubTree_branchP_of rfl d1028_l0_ok
private def d1027_l0 : List DesubTree := d1028 :: d1027_tl
private theorem d1027_l0_ok : checkDesubChildren certSigmaS10Tbl st_3122 A0 0 T 0 d1027_l0 = true := checkDesubChildren_cons_of d1028_ok d1027_tl_ok
private def d1027 : DesubTree := BS 0 d1027_l0
private theorem d1027_ok : checkDesubTree certSigmaS10Tbl st_3122 A0 d1027 = true := checkDesubTree_branchS_of rfl d1027_l0_ok
private theorem st_3122_ok : ∃ st mv, certSigmaS10Tbl.get 3122 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3122) (mv := MD d1027) rfl (checkSigmaMove_desub_of rfl d1027_ok)

theorem sigmaS10P34_ok :
    ∀ i, 3005 ≤ i → i < 3123 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 3064
  · 
    by_cases h1 : i < 3034
    · 
      by_cases h2 : i < 3019
      · 
        by_cases h3 : i < 3012
        · 
          by_cases h4 : i < 3008
          · 
            by_cases h5 : i < 3006
            · exact (by omega : 3005 = i) ▸ st_3005_ok
            · 
              by_cases h6 : i < 3007
              · exact (by omega : 3006 = i) ▸ st_3006_ok
              · exact (by omega : 3007 = i) ▸ st_3007_ok
          · 
            by_cases h7 : i < 3010
            · 
              by_cases h8 : i < 3009
              · exact (by omega : 3008 = i) ▸ st_3008_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 3010; omega)
            · 
              by_cases h9 : i < 3011
              · exact (by omega : 3010 = i) ▸ st_3010_ok
              · exact (by omega : 3011 = i) ▸ st_3011_ok
        · 
          by_cases h10 : i < 3015
          · 
            by_cases h11 : i < 3013
            · exact (by omega : 3012 = i) ▸ st_3012_ok
            · 
              by_cases h12 : i < 3014
              · exact (by omega : 3013 = i) ▸ st_3013_ok
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 3015; omega)
          · 
            by_cases h13 : i < 3017
            · 
              by_cases h14 : i < 3016
              · exact (by omega : 3015 = i) ▸ st_3015_ok
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 3017; omega)
            · 
              by_cases h15 : i < 3018
              · exact (by omega : 3017 = i) ▸ st_3017_ok
              · exact (by omega : 3018 = i) ▸ st_3018_ok
      · 
        by_cases h16 : i < 3026
        · 
          by_cases h17 : i < 3022
          · 
            by_cases h18 : i < 3020
            · exact (by omega : 3019 = i) ▸ st_3019_ok
            · 
              by_cases h19 : i < 3021
              · exact (by omega : 3020 = i) ▸ st_3020_ok
              · exact (by omega : 3021 = i) ▸ st_3021_ok
          · 
            by_cases h20 : i < 3024
            · 
              by_cases h21 : i < 3023
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 3023; omega)
              · exact (by omega : 3023 = i) ▸ st_3023_ok
            · 
              by_cases h22 : i < 3025
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 3025; omega)
              · exact (by omega : 3025 = i) ▸ st_3025_ok
        · 
          by_cases h23 : i < 3030
          · 
            by_cases h24 : i < 3028
            · 
              by_cases h25 : i < 3027
              · exact (by omega : 3026 = i) ▸ st_3026_ok
              · exact (by omega : 3027 = i) ▸ st_3027_ok
            · 
              by_cases h26 : i < 3029
              · exact (by omega : 3028 = i) ▸ st_3028_ok
              · exact (by omega : 3029 = i) ▸ st_3029_ok
          · 
            by_cases h27 : i < 3032
            · 
              by_cases h28 : i < 3031
              · exact (by omega : 3030 = i) ▸ st_3030_ok
              · exact (by omega : 3031 = i) ▸ st_3031_ok
            · 
              by_cases h29 : i < 3033
              · exact (by omega : 3032 = i) ▸ st_3032_ok
              · exact (by omega : 3033 = i) ▸ st_3033_ok
    · 
      by_cases h30 : i < 3048
      · 
        by_cases h31 : i < 3041
        · 
          by_cases h32 : i < 3037
          · 
            by_cases h33 : i < 3035
            · exact (by omega : 3034 = i) ▸ st_3034_ok
            · 
              by_cases h34 : i < 3036
              · exact (by omega : 3035 = i) ▸ st_3035_ok
              · exact (by omega : 3036 = i) ▸ st_3036_ok
          · 
            by_cases h35 : i < 3039
            · 
              by_cases h36 : i < 3038
              · exact (by omega : 3037 = i) ▸ st_3037_ok
              · exact (by omega : 3038 = i) ▸ st_3038_ok
            · 
              by_cases h37 : i < 3040
              · exact (by omega : 3039 = i) ▸ st_3039_ok
              · exact (by omega : 3040 = i) ▸ st_3040_ok
        · 
          by_cases h38 : i < 3044
          · 
            by_cases h39 : i < 3042
            · exact (by omega : 3041 = i) ▸ st_3041_ok
            · 
              by_cases h40 : i < 3043
              · exact (by omega : 3042 = i) ▸ st_3042_ok
              · exact (by omega : 3043 = i) ▸ st_3043_ok
          · 
            by_cases h41 : i < 3046
            · 
              by_cases h42 : i < 3045
              · exact (by omega : 3044 = i) ▸ st_3044_ok
              · exact (by omega : 3045 = i) ▸ st_3045_ok
            · 
              by_cases h43 : i < 3047
              · exact (by omega : 3046 = i) ▸ st_3046_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 3048; omega)
      · 
        by_cases h44 : i < 3055
        · 
          by_cases h45 : i < 3051
          · 
            by_cases h46 : i < 3049
            · exact (by omega : 3048 = i) ▸ st_3048_ok
            · 
              by_cases h47 : i < 3050
              · exact (by omega : 3049 = i) ▸ st_3049_ok
              · exact (by omega : 3050 = i) ▸ st_3050_ok
          · 
            by_cases h48 : i < 3053
            · 
              by_cases h49 : i < 3052
              · exact (by omega : 3051 = i) ▸ st_3051_ok
              · exact (by omega : 3052 = i) ▸ st_3052_ok
            · 
              by_cases h50 : i < 3054
              · exact (by omega : 3053 = i) ▸ st_3053_ok
              · exact (by omega : 3054 = i) ▸ st_3054_ok
        · 
          by_cases h51 : i < 3059
          · 
            by_cases h52 : i < 3057
            · 
              by_cases h53 : i < 3056
              · exact (by omega : 3055 = i) ▸ st_3055_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 3057; omega)
            · 
              by_cases h54 : i < 3058
              · exact (by omega : 3057 = i) ▸ st_3057_ok
              · exact (by omega : 3058 = i) ▸ st_3058_ok
          · 
            by_cases h55 : i < 3062
            · 
              by_cases h56 : i < 3061
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 3061; omega)
              · exact (by omega : 3061 = i) ▸ st_3061_ok
            · 
              by_cases h57 : i < 3063
              · exact (by omega : 3062 = i) ▸ st_3062_ok
              · exact (by omega : 3063 = i) ▸ st_3063_ok
  · 
    by_cases h58 : i < 3093
    · 
      by_cases h59 : i < 3078
      · 
        by_cases h60 : i < 3071
        · 
          by_cases h61 : i < 3067
          · 
            by_cases h62 : i < 3065
            · exact (by omega : 3064 = i) ▸ st_3064_ok
            · 
              by_cases h63 : i < 3066
              · exact (by omega : 3065 = i) ▸ st_3065_ok
              · exact (by omega : 3066 = i) ▸ st_3066_ok
          · 
            by_cases h64 : i < 3069
            · 
              by_cases h65 : i < 3068
              · exact (by omega : 3067 = i) ▸ st_3067_ok
              · exact (by omega : 3068 = i) ▸ st_3068_ok
            · 
              by_cases h66 : i < 3070
              · exact (by omega : 3069 = i) ▸ st_3069_ok
              · exact (by omega : 3070 = i) ▸ st_3070_ok
        · 
          by_cases h67 : i < 3074
          · 
            by_cases h68 : i < 3072
            · exact (by omega : 3071 = i) ▸ st_3071_ok
            · 
              by_cases h69 : i < 3073
              · exact (by omega : 3072 = i) ▸ st_3072_ok
              · exact (by omega : 3073 = i) ▸ st_3073_ok
          · 
            by_cases h70 : i < 3076
            · 
              by_cases h71 : i < 3075
              · exact (by omega : 3074 = i) ▸ st_3074_ok
              · exact (by omega : 3075 = i) ▸ st_3075_ok
            · 
              by_cases h72 : i < 3077
              · exact (by omega : 3076 = i) ▸ st_3076_ok
              · exact (by omega : 3077 = i) ▸ st_3077_ok
      · 
        by_cases h73 : i < 3085
        · 
          by_cases h74 : i < 3081
          · 
            by_cases h75 : i < 3079
            · exact (by omega : 3078 = i) ▸ st_3078_ok
            · 
              by_cases h76 : i < 3080
              · exact (by omega : 3079 = i) ▸ st_3079_ok
              · exact (by omega : 3080 = i) ▸ st_3080_ok
          · 
            by_cases h77 : i < 3083
            · 
              by_cases h78 : i < 3082
              · exact (by omega : 3081 = i) ▸ st_3081_ok
              · exact (by omega : 3082 = i) ▸ st_3082_ok
            · 
              by_cases h79 : i < 3084
              · exact (by omega : 3083 = i) ▸ st_3083_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 3085; omega)
        · 
          by_cases h80 : i < 3089
          · 
            by_cases h81 : i < 3087
            · 
              by_cases h82 : i < 3086
              · exact (by omega : 3085 = i) ▸ st_3085_ok
              · exact (by omega : 3086 = i) ▸ st_3086_ok
            · 
              by_cases h83 : i < 3088
              · exact (by omega : 3087 = i) ▸ st_3087_ok
              · exact (by omega : 3088 = i) ▸ st_3088_ok
          · 
            by_cases h84 : i < 3091
            · 
              by_cases h85 : i < 3090
              · exact (by omega : 3089 = i) ▸ st_3089_ok
              · exact (by omega : 3090 = i) ▸ st_3090_ok
            · 
              by_cases h86 : i < 3092
              · exact (by omega : 3091 = i) ▸ st_3091_ok
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 3093; omega)
    · 
      by_cases h87 : i < 3108
      · 
        by_cases h88 : i < 3100
        · 
          by_cases h89 : i < 3096
          · 
            by_cases h90 : i < 3094
            · exact (by omega : 3093 = i) ▸ st_3093_ok
            · 
              by_cases h91 : i < 3095
              · exact (by omega : 3094 = i) ▸ st_3094_ok
              · exact (by omega : 3095 = i) ▸ st_3095_ok
          · 
            by_cases h92 : i < 3098
            · 
              by_cases h93 : i < 3097
              · exact (by omega : 3096 = i) ▸ st_3096_ok
              · exact (by omega : 3097 = i) ▸ st_3097_ok
            · 
              by_cases h94 : i < 3099
              · exact (by omega : 3098 = i) ▸ st_3098_ok
              · exact (by omega : 3099 = i) ▸ st_3099_ok
        · 
          by_cases h95 : i < 3104
          · 
            by_cases h96 : i < 3102
            · 
              by_cases h97 : i < 3101
              · exact (by omega : 3100 = i) ▸ st_3100_ok
              · exact (by omega : 3101 = i) ▸ st_3101_ok
            · 
              by_cases h98 : i < 3103
              · exact (by omega : 3102 = i) ▸ st_3102_ok
              · exact (by omega : 3103 = i) ▸ st_3103_ok
          · 
            by_cases h99 : i < 3106
            · 
              by_cases h100 : i < 3105
              · exact (by omega : 3104 = i) ▸ st_3104_ok
              · exact (by omega : 3105 = i) ▸ st_3105_ok
            · 
              by_cases h101 : i < 3107
              · exact (by omega : 3106 = i) ▸ st_3106_ok
              · exact (by omega : 3107 = i) ▸ st_3107_ok
      · 
        by_cases h102 : i < 3115
        · 
          by_cases h103 : i < 3111
          · 
            by_cases h104 : i < 3109
            · exact (by omega : 3108 = i) ▸ st_3108_ok
            · 
              by_cases h105 : i < 3110
              · exact (by omega : 3109 = i) ▸ st_3109_ok
              · exact (by omega : 3110 = i) ▸ st_3110_ok
          · 
            by_cases h106 : i < 3113
            · 
              by_cases h107 : i < 3112
              · exact (by omega : 3111 = i) ▸ st_3111_ok
              · exact (by omega : 3112 = i) ▸ st_3112_ok
            · 
              by_cases h108 : i < 3114
              · exact (by omega : 3113 = i) ▸ st_3113_ok
              · exact (by omega : 3114 = i) ▸ st_3114_ok
        · 
          by_cases h109 : i < 3119
          · 
            by_cases h110 : i < 3117
            · 
              by_cases h111 : i < 3116
              · exact (by omega : 3115 = i) ▸ st_3115_ok
              · exact (by omega : 3116 = i) ▸ st_3116_ok
            · 
              by_cases h112 : i < 3118
              · exact (by omega : 3117 = i) ▸ st_3117_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 3119; omega)
          · 
            by_cases h113 : i < 3121
            · 
              by_cases h114 : i < 3120
              · exact (by omega : 3119 = i) ▸ st_3119_ok
              · exact (by omega : 3120 = i) ▸ st_3120_ok
            · 
              by_cases h115 : i < 3122
              · exact (by omega : 3121 = i) ▸ st_3121_ok
              · exact (by omega : 3122 = i) ▸ st_3122_ok

end SigmaS10P34

end XYXAvoid
