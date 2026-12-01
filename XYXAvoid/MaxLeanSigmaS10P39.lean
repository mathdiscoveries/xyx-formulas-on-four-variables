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
# Pure-Kernel `W_sigma` Verification Part 39 for `S10` (states 3574..3770)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P39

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

private def st_3574 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 7)
private def d0_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl st_3574 A0 0 T 1 d0_tl = true := rfl
private def d1_tl : List DesubTree := []
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl st_3574 (A0.setS 0 0) 1 F 9 d1_tl = true := rfl
private def d2_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d2_tl_ok : checkDesubChildren certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 8) 2 T 1 d2_tl = true := rfl
private def d3_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3797 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 3799 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d3_tl_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d3_tl = true := rfl
private def d4 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1112 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DN (SW 3796 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d4_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d4 = true := rfl
private def d3_l5 : List DesubTree := d4 :: d3_tl
private theorem d3_l5_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d3_l5 = true := checkDesubChildren_cons_of d4_ok d3_tl_ok
private def d5 : DesubTree := (DR 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d5 = true := rfl
private def d3_l4 : List DesubTree := d5 :: d3_l5
private theorem d3_l4_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d3_l4 = true := checkDesubChildren_cons_of d5_ok d3_l5_ok
private def d6 : DesubTree := (DR 0)
private theorem d6_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d6 = true := rfl
private def d3_l3 : List DesubTree := d6 :: d3_l4
private theorem d3_l3_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d3_l3 = true := checkDesubChildren_cons_of d6_ok d3_l4_ok
private def d7 : DesubTree := (DR 0)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d7 = true := rfl
private def d3_l2 : List DesubTree := d7 :: d3_l3
private theorem d3_l2_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d3_l2 = true := checkDesubChildren_cons_of d7_ok d3_l3_ok
private def d8 : DesubTree := (DR 0)
private theorem d8_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d8 = true := rfl
private def d3_l1 : List DesubTree := d8 :: d3_l2
private theorem d3_l1_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d3_l1 = true := checkDesubChildren_cons_of d8_ok d3_l2_ok
private def d9 : DesubTree := (DR 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d9 = true := rfl
private def d3_l0 : List DesubTree := d9 :: d3_l1
private theorem d3_l0_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d3_l0 = true := checkDesubChildren_cons_of d9_ok d3_l1_ok
private def d3 : DesubTree := BP 0 d3_l0
private theorem d3_ok : checkDesubTree certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 8).setS 2 0) d3 = true := checkDesubTree_branchP_of rfl d3_l0_ok
private def d2_l0 : List DesubTree := d3 :: d2_tl
private theorem d2_l0_ok : checkDesubChildren certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 8) 2 T 0 d2_l0 = true := checkDesubChildren_cons_of d3_ok d2_tl_ok
private def d2 : DesubTree := BS 2 d2_l0
private theorem d2_ok : checkDesubTree certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 8) d2 = true := checkDesubTree_branchS_of rfl d2_l0_ok
private def d1_l8 : List DesubTree := d2 :: d1_tl
private theorem d1_l8_ok : checkDesubChildren certSigmaS10Tbl st_3574 (A0.setS 0 0) 1 F 8 d1_l8 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d10 : DesubTree := (DG 2 1)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 7) d10 = true := rfl
private def d1_l7 : List DesubTree := d10 :: d1_l8
private theorem d1_l7_ok : checkDesubChildren certSigmaS10Tbl st_3574 (A0.setS 0 0) 1 F 7 d1_l7 = true := checkDesubChildren_cons_of d10_ok d1_l8_ok
private def d11 : DesubTree := (DG 2 1)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 6) d11 = true := rfl
private def d1_l6 : List DesubTree := d11 :: d1_l7
private theorem d1_l6_ok : checkDesubChildren certSigmaS10Tbl st_3574 (A0.setS 0 0) 1 F 6 d1_l6 = true := checkDesubChildren_cons_of d11_ok d1_l7_ok
private def d12_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d12_tl_ok : checkDesubChildren certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 5) 2 T 1 d12_tl = true := rfl
private def d13_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1128 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 3798 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d13_tl_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d13_tl = true := rfl
private def d14 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1066 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DN (SW 3795 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d14_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d14 = true := rfl
private def d13_l5 : List DesubTree := d14 :: d13_tl
private theorem d13_l5_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d13_l5 = true := checkDesubChildren_cons_of d14_ok d13_tl_ok
private def d15 : DesubTree := (DR 0)
private theorem d15_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d15 = true := rfl
private def d13_l4 : List DesubTree := d15 :: d13_l5
private theorem d13_l4_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d13_l4 = true := checkDesubChildren_cons_of d15_ok d13_l5_ok
private def d16 : DesubTree := (DR 0)
private theorem d16_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d16 = true := rfl
private def d13_l3 : List DesubTree := d16 :: d13_l4
private theorem d13_l3_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d13_l3 = true := checkDesubChildren_cons_of d16_ok d13_l4_ok
private def d17 : DesubTree := (DR 0)
private theorem d17_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d17 = true := rfl
private def d13_l2 : List DesubTree := d17 :: d13_l3
private theorem d13_l2_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d13_l2 = true := checkDesubChildren_cons_of d17_ok d13_l3_ok
private def d18 : DesubTree := (DR 0)
private theorem d18_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d18 = true := rfl
private def d13_l1 : List DesubTree := d18 :: d13_l2
private theorem d13_l1_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d13_l1 = true := checkDesubChildren_cons_of d18_ok d13_l2_ok
private def d19 : DesubTree := (DR 0)
private theorem d19_ok : checkDesubTree certSigmaS10Tbl st_3574 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d19 = true := rfl
private def d13_l0 : List DesubTree := d19 :: d13_l1
private theorem d13_l0_ok : checkDesubChildren certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d13_l0 = true := checkDesubChildren_cons_of d19_ok d13_l1_ok
private def d13 : DesubTree := BP 0 d13_l0
private theorem d13_ok : checkDesubTree certSigmaS10Tbl st_3574 (((A0.setS 0 0).setP 1 5).setS 2 0) d13 = true := checkDesubTree_branchP_of rfl d13_l0_ok
private def d12_l0 : List DesubTree := d13 :: d12_tl
private theorem d12_l0_ok : checkDesubChildren certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 5) 2 T 0 d12_l0 = true := checkDesubChildren_cons_of d13_ok d12_tl_ok
private def d12 : DesubTree := BS 2 d12_l0
private theorem d12_ok : checkDesubTree certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 5) d12 = true := checkDesubTree_branchS_of rfl d12_l0_ok
private def d1_l5 : List DesubTree := d12 :: d1_l6
private theorem d1_l5_ok : checkDesubChildren certSigmaS10Tbl st_3574 (A0.setS 0 0) 1 F 5 d1_l5 = true := checkDesubChildren_cons_of d12_ok d1_l6_ok
private def d20 : DesubTree := (DG 2 1)
private theorem d20_ok : checkDesubTree certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 4) d20 = true := rfl
private def d1_l4 : List DesubTree := d20 :: d1_l5
private theorem d1_l4_ok : checkDesubChildren certSigmaS10Tbl st_3574 (A0.setS 0 0) 1 F 4 d1_l4 = true := checkDesubChildren_cons_of d20_ok d1_l5_ok
private def d21 : DesubTree := (DG 2 1)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 3) d21 = true := rfl
private def d1_l3 : List DesubTree := d21 :: d1_l4
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl st_3574 (A0.setS 0 0) 1 F 3 d1_l3 = true := checkDesubChildren_cons_of d21_ok d1_l4_ok
private def d22 : DesubTree := (DG 2 1)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 2) d22 = true := rfl
private def d1_l2 : List DesubTree := d22 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl st_3574 (A0.setS 0 0) 1 F 2 d1_l2 = true := checkDesubChildren_cons_of d22_ok d1_l3_ok
private def d23 : DesubTree := (DG 2 1)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 1) d23 = true := rfl
private def d1_l1 : List DesubTree := d23 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl st_3574 (A0.setS 0 0) 1 F 1 d1_l1 = true := checkDesubChildren_cons_of d23_ok d1_l2_ok
private def d24 : DesubTree := (DG 2 1)
private theorem d24_ok : checkDesubTree certSigmaS10Tbl st_3574 ((A0.setS 0 0).setP 1 0) d24 = true := rfl
private def d1_l0 : List DesubTree := d24 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl st_3574 (A0.setS 0 0) 1 F 0 d1_l0 = true := checkDesubChildren_cons_of d24_ok d1_l1_ok
private def d1 : DesubTree := BP 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl st_3574 (A0.setS 0 0) d1 = true := checkDesubTree_branchP_of rfl d1_l0_ok
private def d0_l0 : List DesubTree := d1 :: d0_tl
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl st_3574 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl st_3574 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private theorem st_3574_ok : ∃ st mv, certSigmaS10Tbl.get 3574 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3574) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_3575 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d25_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d25_tl_ok : checkDesubChildren certSigmaS10Tbl st_3575 A0 0 T 1 d25_tl = true := rfl
private def d26_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3802 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 3803 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d26_tl_ok : checkDesubChildren certSigmaS10Tbl st_3575 (A0.setS 0 0) 0 F 6 d26_tl = true := rfl
private def d27 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3800 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 3801 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d27_ok : checkDesubTree certSigmaS10Tbl st_3575 ((A0.setS 0 0).setP 0 5) d27 = true := rfl
private def d26_l5 : List DesubTree := d27 :: d26_tl
private theorem d26_l5_ok : checkDesubChildren certSigmaS10Tbl st_3575 (A0.setS 0 0) 0 F 5 d26_l5 = true := checkDesubChildren_cons_of d27_ok d26_tl_ok
private def d28 : DesubTree := (DR 0)
private theorem d28_ok : checkDesubTree certSigmaS10Tbl st_3575 ((A0.setS 0 0).setP 0 4) d28 = true := rfl
private def d26_l4 : List DesubTree := d28 :: d26_l5
private theorem d26_l4_ok : checkDesubChildren certSigmaS10Tbl st_3575 (A0.setS 0 0) 0 F 4 d26_l4 = true := checkDesubChildren_cons_of d28_ok d26_l5_ok
private def d29 : DesubTree := (DR 0)
private theorem d29_ok : checkDesubTree certSigmaS10Tbl st_3575 ((A0.setS 0 0).setP 0 3) d29 = true := rfl
private def d26_l3 : List DesubTree := d29 :: d26_l4
private theorem d26_l3_ok : checkDesubChildren certSigmaS10Tbl st_3575 (A0.setS 0 0) 0 F 3 d26_l3 = true := checkDesubChildren_cons_of d29_ok d26_l4_ok
private def d30 : DesubTree := (DR 0)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl st_3575 ((A0.setS 0 0).setP 0 2) d30 = true := rfl
private def d26_l2 : List DesubTree := d30 :: d26_l3
private theorem d26_l2_ok : checkDesubChildren certSigmaS10Tbl st_3575 (A0.setS 0 0) 0 F 2 d26_l2 = true := checkDesubChildren_cons_of d30_ok d26_l3_ok
private def d31 : DesubTree := (DR 0)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl st_3575 ((A0.setS 0 0).setP 0 1) d31 = true := rfl
private def d26_l1 : List DesubTree := d31 :: d26_l2
private theorem d26_l1_ok : checkDesubChildren certSigmaS10Tbl st_3575 (A0.setS 0 0) 0 F 1 d26_l1 = true := checkDesubChildren_cons_of d31_ok d26_l2_ok
private def d32 : DesubTree := (DR 0)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl st_3575 ((A0.setS 0 0).setP 0 0) d32 = true := rfl
private def d26_l0 : List DesubTree := d32 :: d26_l1
private theorem d26_l0_ok : checkDesubChildren certSigmaS10Tbl st_3575 (A0.setS 0 0) 0 F 0 d26_l0 = true := checkDesubChildren_cons_of d32_ok d26_l1_ok
private def d26 : DesubTree := BP 0 d26_l0
private theorem d26_ok : checkDesubTree certSigmaS10Tbl st_3575 (A0.setS 0 0) d26 = true := checkDesubTree_branchP_of rfl d26_l0_ok
private def d25_l0 : List DesubTree := d26 :: d25_tl
private theorem d25_l0_ok : checkDesubChildren certSigmaS10Tbl st_3575 A0 0 T 0 d25_l0 = true := checkDesubChildren_cons_of d26_ok d25_tl_ok
private def d25 : DesubTree := BS 0 d25_l0
private theorem d25_ok : checkDesubTree certSigmaS10Tbl st_3575 A0 d25 = true := checkDesubTree_branchS_of rfl d25_l0_ok
private theorem st_3575_ok : ∃ st mv, certSigmaS10Tbl.get 3575 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3575) (mv := MD d25) rfl (checkSigmaMove_desub_of rfl d25_ok)

private def st_3576 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d33_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d33_tl_ok : checkDesubChildren certSigmaS10Tbl st_3576 A0 0 T 1 d33_tl = true := rfl
private def d34_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1364 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3804 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d34_tl_ok : checkDesubChildren certSigmaS10Tbl st_3576 (A0.setS 0 0) 1 F 6 d34_tl = true := rfl
private def d35 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1356 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1368 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d35_ok : checkDesubTree certSigmaS10Tbl st_3576 ((A0.setS 0 0).setP 1 5) d35 = true := rfl
private def d34_l5 : List DesubTree := d35 :: d34_tl
private theorem d34_l5_ok : checkDesubChildren certSigmaS10Tbl st_3576 (A0.setS 0 0) 1 F 5 d34_l5 = true := checkDesubChildren_cons_of d35_ok d34_tl_ok
private def d36 : DesubTree := (DG 3 1)
private theorem d36_ok : checkDesubTree certSigmaS10Tbl st_3576 ((A0.setS 0 0).setP 1 4) d36 = true := rfl
private def d34_l4 : List DesubTree := d36 :: d34_l5
private theorem d34_l4_ok : checkDesubChildren certSigmaS10Tbl st_3576 (A0.setS 0 0) 1 F 4 d34_l4 = true := checkDesubChildren_cons_of d36_ok d34_l5_ok
private def d37 : DesubTree := (DG 3 1)
private theorem d37_ok : checkDesubTree certSigmaS10Tbl st_3576 ((A0.setS 0 0).setP 1 3) d37 = true := rfl
private def d34_l3 : List DesubTree := d37 :: d34_l4
private theorem d34_l3_ok : checkDesubChildren certSigmaS10Tbl st_3576 (A0.setS 0 0) 1 F 3 d34_l3 = true := checkDesubChildren_cons_of d37_ok d34_l4_ok
private def d38 : DesubTree := (DG 3 1)
private theorem d38_ok : checkDesubTree certSigmaS10Tbl st_3576 ((A0.setS 0 0).setP 1 2) d38 = true := rfl
private def d34_l2 : List DesubTree := d38 :: d34_l3
private theorem d34_l2_ok : checkDesubChildren certSigmaS10Tbl st_3576 (A0.setS 0 0) 1 F 2 d34_l2 = true := checkDesubChildren_cons_of d38_ok d34_l3_ok
private def d39 : DesubTree := (DG 3 1)
private theorem d39_ok : checkDesubTree certSigmaS10Tbl st_3576 ((A0.setS 0 0).setP 1 1) d39 = true := rfl
private def d34_l1 : List DesubTree := d39 :: d34_l2
private theorem d34_l1_ok : checkDesubChildren certSigmaS10Tbl st_3576 (A0.setS 0 0) 1 F 1 d34_l1 = true := checkDesubChildren_cons_of d39_ok d34_l2_ok
private def d40 : DesubTree := (DG 3 1)
private theorem d40_ok : checkDesubTree certSigmaS10Tbl st_3576 ((A0.setS 0 0).setP 1 0) d40 = true := rfl
private def d34_l0 : List DesubTree := d40 :: d34_l1
private theorem d34_l0_ok : checkDesubChildren certSigmaS10Tbl st_3576 (A0.setS 0 0) 1 F 0 d34_l0 = true := checkDesubChildren_cons_of d40_ok d34_l1_ok
private def d34 : DesubTree := BP 1 d34_l0
private theorem d34_ok : checkDesubTree certSigmaS10Tbl st_3576 (A0.setS 0 0) d34 = true := checkDesubTree_branchP_of rfl d34_l0_ok
private def d33_l0 : List DesubTree := d34 :: d33_tl
private theorem d33_l0_ok : checkDesubChildren certSigmaS10Tbl st_3576 A0 0 T 0 d33_l0 = true := checkDesubChildren_cons_of d34_ok d33_tl_ok
private def d33 : DesubTree := BS 0 d33_l0
private theorem d33_ok : checkDesubTree certSigmaS10Tbl st_3576 A0 d33 = true := checkDesubTree_branchS_of rfl d33_l0_ok
private theorem st_3576_ok : ∃ st mv, certSigmaS10Tbl.get 3576 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3576) (mv := MD d33) rfl (checkSigmaMove_desub_of rfl d33_ok)

private def sl0 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3805 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3806 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 3577 sl0 = true := rfl

private def st_3578 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d41_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d41_tl_ok : checkDesubChildren certSigmaS10Tbl st_3578 A0 0 T 1 d41_tl = true := rfl
private def d42_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3808 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3810 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d42_tl_ok : checkDesubChildren certSigmaS10Tbl st_3578 (A0.setS 0 0) 1 F 6 d42_tl = true := rfl
private def d43 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3807 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3809 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d43_ok : checkDesubTree certSigmaS10Tbl st_3578 ((A0.setS 0 0).setP 1 5) d43 = true := rfl
private def d42_l5 : List DesubTree := d43 :: d42_tl
private theorem d42_l5_ok : checkDesubChildren certSigmaS10Tbl st_3578 (A0.setS 0 0) 1 F 5 d42_l5 = true := checkDesubChildren_cons_of d43_ok d42_tl_ok
private def d44 : DesubTree := (DG 3 1)
private theorem d44_ok : checkDesubTree certSigmaS10Tbl st_3578 ((A0.setS 0 0).setP 1 4) d44 = true := rfl
private def d42_l4 : List DesubTree := d44 :: d42_l5
private theorem d42_l4_ok : checkDesubChildren certSigmaS10Tbl st_3578 (A0.setS 0 0) 1 F 4 d42_l4 = true := checkDesubChildren_cons_of d44_ok d42_l5_ok
private def d45 : DesubTree := (DG 3 1)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl st_3578 ((A0.setS 0 0).setP 1 3) d45 = true := rfl
private def d42_l3 : List DesubTree := d45 :: d42_l4
private theorem d42_l3_ok : checkDesubChildren certSigmaS10Tbl st_3578 (A0.setS 0 0) 1 F 3 d42_l3 = true := checkDesubChildren_cons_of d45_ok d42_l4_ok
private def d46 : DesubTree := (DG 3 1)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl st_3578 ((A0.setS 0 0).setP 1 2) d46 = true := rfl
private def d42_l2 : List DesubTree := d46 :: d42_l3
private theorem d42_l2_ok : checkDesubChildren certSigmaS10Tbl st_3578 (A0.setS 0 0) 1 F 2 d42_l2 = true := checkDesubChildren_cons_of d46_ok d42_l3_ok
private def d47 : DesubTree := (DG 3 1)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl st_3578 ((A0.setS 0 0).setP 1 1) d47 = true := rfl
private def d42_l1 : List DesubTree := d47 :: d42_l2
private theorem d42_l1_ok : checkDesubChildren certSigmaS10Tbl st_3578 (A0.setS 0 0) 1 F 1 d42_l1 = true := checkDesubChildren_cons_of d47_ok d42_l2_ok
private def d48 : DesubTree := (DG 3 1)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl st_3578 ((A0.setS 0 0).setP 1 0) d48 = true := rfl
private def d42_l0 : List DesubTree := d48 :: d42_l1
private theorem d42_l0_ok : checkDesubChildren certSigmaS10Tbl st_3578 (A0.setS 0 0) 1 F 0 d42_l0 = true := checkDesubChildren_cons_of d48_ok d42_l1_ok
private def d42 : DesubTree := BP 1 d42_l0
private theorem d42_ok : checkDesubTree certSigmaS10Tbl st_3578 (A0.setS 0 0) d42 = true := checkDesubTree_branchP_of rfl d42_l0_ok
private def d41_l0 : List DesubTree := d42 :: d41_tl
private theorem d41_l0_ok : checkDesubChildren certSigmaS10Tbl st_3578 A0 0 T 0 d41_l0 = true := checkDesubChildren_cons_of d42_ok d41_tl_ok
private def d41 : DesubTree := BS 0 d41_l0
private theorem d41_ok : checkDesubTree certSigmaS10Tbl st_3578 A0 d41 = true := checkDesubTree_branchS_of rfl d41_l0_ok
private theorem st_3578_ok : ∃ st mv, certSigmaS10Tbl.get 3578 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3578) (mv := MD d41) rfl (checkSigmaMove_desub_of rfl d41_ok)

private def st_3579 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T])] 7)
private def d49_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d49_tl_ok : checkDesubChildren certSigmaS10Tbl st_3579 A0 0 F 3 d49_tl = true := rfl
private def d50_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d50_tl_ok : checkDesubChildren certSigmaS10Tbl st_3579 (A0.setP 0 2) 1 T 8 d50_tl = true := rfl
private def d51_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d51_tl_ok : checkDesubChildren certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 7) 2 F 3 d51_tl = true := rfl
private def d52_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 742 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d52_tl_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d52_tl = true := rfl
private def d53 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 738 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DG 3 0),(DN (SW 740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d53_ok : checkDesubTree certSigmaS10Tbl st_3579 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d53 = true := rfl
private def d52_l4 : List DesubTree := d53 :: d52_tl
private theorem d52_l4_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d52_l4 = true := checkDesubChildren_cons_of d53_ok d52_tl_ok
private def d54 : DesubTree := (DL 0)
private theorem d54_ok : checkDesubTree certSigmaS10Tbl st_3579 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d54 = true := rfl
private def d52_l3 : List DesubTree := d54 :: d52_l4
private theorem d52_l3_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d52_l3 = true := checkDesubChildren_cons_of d54_ok d52_l4_ok
private def d55 : DesubTree := (DL 0)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl st_3579 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d55 = true := rfl
private def d52_l2 : List DesubTree := d55 :: d52_l3
private theorem d52_l2_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d52_l2 = true := checkDesubChildren_cons_of d55_ok d52_l3_ok
private def d56 : DesubTree := (DL 0)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl st_3579 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d56 = true := rfl
private def d52_l1 : List DesubTree := d56 :: d52_l2
private theorem d52_l1_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d52_l1 = true := checkDesubChildren_cons_of d56_ok d52_l2_ok
private def d57 : DesubTree := (DG 1 0)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl st_3579 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d57 = true := rfl
private def d52_l0 : List DesubTree := d57 :: d52_l1
private theorem d52_l0_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d52_l0 = true := checkDesubChildren_cons_of d57_ok d52_l1_ok
private def d52 : DesubTree := BS 0 d52_l0
private theorem d52_ok : checkDesubTree certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 7).setP 2 2) d52 = true := checkDesubTree_branchS_of rfl d52_l0_ok
private def d51_l2 : List DesubTree := d52 :: d51_tl
private theorem d51_l2_ok : checkDesubChildren certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 7) 2 F 2 d51_l2 = true := checkDesubChildren_cons_of d52_ok d51_tl_ok
private def d58 : DesubTree := (DG 6 1)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 7).setP 2 1) d58 = true := rfl
private def d51_l1 : List DesubTree := d58 :: d51_l2
private theorem d51_l1_ok : checkDesubChildren certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 7) 2 F 1 d51_l1 = true := checkDesubChildren_cons_of d58_ok d51_l2_ok
private def d59 : DesubTree := (DG 6 1)
private theorem d59_ok : checkDesubTree certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 7).setP 2 0) d59 = true := rfl
private def d51_l0 : List DesubTree := d59 :: d51_l1
private theorem d51_l0_ok : checkDesubChildren certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 7) 2 F 0 d51_l0 = true := checkDesubChildren_cons_of d59_ok d51_l1_ok
private def d51 : DesubTree := BP 2 d51_l0
private theorem d51_ok : checkDesubTree certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 7) d51 = true := checkDesubTree_branchP_of rfl d51_l0_ok
private def d50_l7 : List DesubTree := d51 :: d50_tl
private theorem d50_l7_ok : checkDesubChildren certSigmaS10Tbl st_3579 (A0.setP 0 2) 1 T 7 d50_l7 = true := checkDesubChildren_cons_of d51_ok d50_tl_ok
private def d60 : DesubTree := (DG 2 0)
private theorem d60_ok : checkDesubTree certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 6) d60 = true := rfl
private def d50_l6 : List DesubTree := d60 :: d50_l7
private theorem d50_l6_ok : checkDesubChildren certSigmaS10Tbl st_3579 (A0.setP 0 2) 1 T 6 d50_l6 = true := checkDesubChildren_cons_of d60_ok d50_l7_ok
private def d61 : DesubTree := (DG 2 0)
private theorem d61_ok : checkDesubTree certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 5) d61 = true := rfl
private def d50_l5 : List DesubTree := d61 :: d50_l6
private theorem d50_l5_ok : checkDesubChildren certSigmaS10Tbl st_3579 (A0.setP 0 2) 1 T 5 d50_l5 = true := checkDesubChildren_cons_of d61_ok d50_l6_ok
private def d62_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d62_tl_ok : checkDesubChildren certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 4) 2 F 3 d62_tl = true := rfl
private def d63_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 741 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 743 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d63_tl_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d63_tl = true := rfl
private def d64 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DN (SW 739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d64_ok : checkDesubTree certSigmaS10Tbl st_3579 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d64 = true := rfl
private def d63_l4 : List DesubTree := d64 :: d63_tl
private theorem d63_l4_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d63_l4 = true := checkDesubChildren_cons_of d64_ok d63_tl_ok
private def d65 : DesubTree := (DL 0)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl st_3579 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d65 = true := rfl
private def d63_l3 : List DesubTree := d65 :: d63_l4
private theorem d63_l3_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d63_l3 = true := checkDesubChildren_cons_of d65_ok d63_l4_ok
private def d66 : DesubTree := (DL 0)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl st_3579 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d66 = true := rfl
private def d63_l2 : List DesubTree := d66 :: d63_l3
private theorem d63_l2_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d63_l2 = true := checkDesubChildren_cons_of d66_ok d63_l3_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl st_3579 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d67 = true := rfl
private def d63_l1 : List DesubTree := d67 :: d63_l2
private theorem d63_l1_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d63_l1 = true := checkDesubChildren_cons_of d67_ok d63_l2_ok
private def d68 : DesubTree := (DG 1 0)
private theorem d68_ok : checkDesubTree certSigmaS10Tbl st_3579 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d68 = true := rfl
private def d63_l0 : List DesubTree := d68 :: d63_l1
private theorem d63_l0_ok : checkDesubChildren certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d63_l0 = true := checkDesubChildren_cons_of d68_ok d63_l1_ok
private def d63 : DesubTree := BS 0 d63_l0
private theorem d63_ok : checkDesubTree certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 4).setP 2 2) d63 = true := checkDesubTree_branchS_of rfl d63_l0_ok
private def d62_l2 : List DesubTree := d63 :: d62_tl
private theorem d62_l2_ok : checkDesubChildren certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 4) 2 F 2 d62_l2 = true := checkDesubChildren_cons_of d63_ok d62_tl_ok
private def d69 : DesubTree := (DG 6 1)
private theorem d69_ok : checkDesubTree certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 4).setP 2 1) d69 = true := rfl
private def d62_l1 : List DesubTree := d69 :: d62_l2
private theorem d62_l1_ok : checkDesubChildren certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 4) 2 F 1 d62_l1 = true := checkDesubChildren_cons_of d69_ok d62_l2_ok
private def d70 : DesubTree := (DG 6 1)
private theorem d70_ok : checkDesubTree certSigmaS10Tbl st_3579 (((A0.setP 0 2).setS 1 4).setP 2 0) d70 = true := rfl
private def d62_l0 : List DesubTree := d70 :: d62_l1
private theorem d62_l0_ok : checkDesubChildren certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 4) 2 F 0 d62_l0 = true := checkDesubChildren_cons_of d70_ok d62_l1_ok
private def d62 : DesubTree := BP 2 d62_l0
private theorem d62_ok : checkDesubTree certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 4) d62 = true := checkDesubTree_branchP_of rfl d62_l0_ok
private def d50_l4 : List DesubTree := d62 :: d50_l5
private theorem d50_l4_ok : checkDesubChildren certSigmaS10Tbl st_3579 (A0.setP 0 2) 1 T 4 d50_l4 = true := checkDesubChildren_cons_of d62_ok d50_l5_ok
private def d71 : DesubTree := (DG 2 0)
private theorem d71_ok : checkDesubTree certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 3) d71 = true := rfl
private def d50_l3 : List DesubTree := d71 :: d50_l4
private theorem d50_l3_ok : checkDesubChildren certSigmaS10Tbl st_3579 (A0.setP 0 2) 1 T 3 d50_l3 = true := checkDesubChildren_cons_of d71_ok d50_l4_ok
private def d72 : DesubTree := (DG 2 0)
private theorem d72_ok : checkDesubTree certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 2) d72 = true := rfl
private def d50_l2 : List DesubTree := d72 :: d50_l3
private theorem d50_l2_ok : checkDesubChildren certSigmaS10Tbl st_3579 (A0.setP 0 2) 1 T 2 d50_l2 = true := checkDesubChildren_cons_of d72_ok d50_l3_ok
private def d73 : DesubTree := (DG 2 0)
private theorem d73_ok : checkDesubTree certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 1) d73 = true := rfl
private def d50_l1 : List DesubTree := d73 :: d50_l2
private theorem d50_l1_ok : checkDesubChildren certSigmaS10Tbl st_3579 (A0.setP 0 2) 1 T 1 d50_l1 = true := checkDesubChildren_cons_of d73_ok d50_l2_ok
private def d74 : DesubTree := (DG 2 0)
private theorem d74_ok : checkDesubTree certSigmaS10Tbl st_3579 ((A0.setP 0 2).setS 1 0) d74 = true := rfl
private def d50_l0 : List DesubTree := d74 :: d50_l1
private theorem d50_l0_ok : checkDesubChildren certSigmaS10Tbl st_3579 (A0.setP 0 2) 1 T 0 d50_l0 = true := checkDesubChildren_cons_of d74_ok d50_l1_ok
private def d50 : DesubTree := BS 1 d50_l0
private theorem d50_ok : checkDesubTree certSigmaS10Tbl st_3579 (A0.setP 0 2) d50 = true := checkDesubTree_branchS_of rfl d50_l0_ok
private def d49_l2 : List DesubTree := d50 :: d49_tl
private theorem d49_l2_ok : checkDesubChildren certSigmaS10Tbl st_3579 A0 0 F 2 d49_l2 = true := checkDesubChildren_cons_of d50_ok d49_tl_ok
private def d75 : DesubTree := (DR 0)
private theorem d75_ok : checkDesubTree certSigmaS10Tbl st_3579 (A0.setP 0 1) d75 = true := rfl
private def d49_l1 : List DesubTree := d75 :: d49_l2
private theorem d49_l1_ok : checkDesubChildren certSigmaS10Tbl st_3579 A0 0 F 1 d49_l1 = true := checkDesubChildren_cons_of d75_ok d49_l2_ok
private def d76 : DesubTree := (DR 0)
private theorem d76_ok : checkDesubTree certSigmaS10Tbl st_3579 (A0.setP 0 0) d76 = true := rfl
private def d49_l0 : List DesubTree := d76 :: d49_l1
private theorem d49_l0_ok : checkDesubChildren certSigmaS10Tbl st_3579 A0 0 F 0 d49_l0 = true := checkDesubChildren_cons_of d76_ok d49_l1_ok
private def d49 : DesubTree := BP 0 d49_l0
private theorem d49_ok : checkDesubTree certSigmaS10Tbl st_3579 A0 d49 = true := checkDesubTree_branchP_of rfl d49_l0_ok
private theorem st_3579_ok : ∃ st mv, certSigmaS10Tbl.get 3579 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3579) (mv := MD d49) rfl (checkSigmaMove_desub_of rfl d49_ok)

private def st_3580 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d77_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d77_tl_ok : checkDesubChildren certSigmaS10Tbl st_3580 A0 0 F 3 d77_tl = true := rfl
private def d78_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 751 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 752 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d78_tl_ok : checkDesubChildren certSigmaS10Tbl st_3580 (A0.setP 0 2) 0 T 5 d78_tl = true := rfl
private def d79 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 749 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 750 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d79_ok : checkDesubTree certSigmaS10Tbl st_3580 ((A0.setP 0 2).setS 0 4) d79 = true := rfl
private def d78_l4 : List DesubTree := d79 :: d78_tl
private theorem d78_l4_ok : checkDesubChildren certSigmaS10Tbl st_3580 (A0.setP 0 2) 0 T 4 d78_l4 = true := checkDesubChildren_cons_of d79_ok d78_tl_ok
private def d80 : DesubTree := (DL 0)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl st_3580 ((A0.setP 0 2).setS 0 3) d80 = true := rfl
private def d78_l3 : List DesubTree := d80 :: d78_l4
private theorem d78_l3_ok : checkDesubChildren certSigmaS10Tbl st_3580 (A0.setP 0 2) 0 T 3 d78_l3 = true := checkDesubChildren_cons_of d80_ok d78_l4_ok
private def d81 : DesubTree := (DL 0)
private theorem d81_ok : checkDesubTree certSigmaS10Tbl st_3580 ((A0.setP 0 2).setS 0 2) d81 = true := rfl
private def d78_l2 : List DesubTree := d81 :: d78_l3
private theorem d78_l2_ok : checkDesubChildren certSigmaS10Tbl st_3580 (A0.setP 0 2) 0 T 2 d78_l2 = true := checkDesubChildren_cons_of d81_ok d78_l3_ok
private def d82 : DesubTree := (DL 0)
private theorem d82_ok : checkDesubTree certSigmaS10Tbl st_3580 ((A0.setP 0 2).setS 0 1) d82 = true := rfl
private def d78_l1 : List DesubTree := d82 :: d78_l2
private theorem d78_l1_ok : checkDesubChildren certSigmaS10Tbl st_3580 (A0.setP 0 2) 0 T 1 d78_l1 = true := checkDesubChildren_cons_of d82_ok d78_l2_ok
private def d83 : DesubTree := (DL 1)
private theorem d83_ok : checkDesubTree certSigmaS10Tbl st_3580 ((A0.setP 0 2).setS 0 0) d83 = true := rfl
private def d78_l0 : List DesubTree := d83 :: d78_l1
private theorem d78_l0_ok : checkDesubChildren certSigmaS10Tbl st_3580 (A0.setP 0 2) 0 T 0 d78_l0 = true := checkDesubChildren_cons_of d83_ok d78_l1_ok
private def d78 : DesubTree := BS 0 d78_l0
private theorem d78_ok : checkDesubTree certSigmaS10Tbl st_3580 (A0.setP 0 2) d78 = true := checkDesubTree_branchS_of rfl d78_l0_ok
private def d77_l2 : List DesubTree := d78 :: d77_tl
private theorem d77_l2_ok : checkDesubChildren certSigmaS10Tbl st_3580 A0 0 F 2 d77_l2 = true := checkDesubChildren_cons_of d78_ok d77_tl_ok
private def d84 : DesubTree := (DR 0)
private theorem d84_ok : checkDesubTree certSigmaS10Tbl st_3580 (A0.setP 0 1) d84 = true := rfl
private def d77_l1 : List DesubTree := d84 :: d77_l2
private theorem d77_l1_ok : checkDesubChildren certSigmaS10Tbl st_3580 A0 0 F 1 d77_l1 = true := checkDesubChildren_cons_of d84_ok d77_l2_ok
private def d85 : DesubTree := (DR 0)
private theorem d85_ok : checkDesubTree certSigmaS10Tbl st_3580 (A0.setP 0 0) d85 = true := rfl
private def d77_l0 : List DesubTree := d85 :: d77_l1
private theorem d77_l0_ok : checkDesubChildren certSigmaS10Tbl st_3580 A0 0 F 0 d77_l0 = true := checkDesubChildren_cons_of d85_ok d77_l1_ok
private def d77 : DesubTree := BP 0 d77_l0
private theorem d77_ok : checkDesubTree certSigmaS10Tbl st_3580 A0 d77 = true := checkDesubTree_branchP_of rfl d77_l0_ok
private theorem st_3580_ok : ∃ st mv, certSigmaS10Tbl.get 3580 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3580) (mv := MD d77) rfl (checkSigmaMove_desub_of rfl d77_ok)

private def st_3581 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d86_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d86_tl_ok : checkDesubChildren certSigmaS10Tbl st_3581 A0 0 F 3 d86_tl = true := rfl
private def d87_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3691 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 3692 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d87_tl_ok : checkDesubChildren certSigmaS10Tbl st_3581 (A0.setP 0 2) 0 T 5 d87_tl = true := rfl
private def d88 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3689 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 3690 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d88_ok : checkDesubTree certSigmaS10Tbl st_3581 ((A0.setP 0 2).setS 0 4) d88 = true := rfl
private def d87_l4 : List DesubTree := d88 :: d87_tl
private theorem d87_l4_ok : checkDesubChildren certSigmaS10Tbl st_3581 (A0.setP 0 2) 0 T 4 d87_l4 = true := checkDesubChildren_cons_of d88_ok d87_tl_ok
private def d89 : DesubTree := (DL 0)
private theorem d89_ok : checkDesubTree certSigmaS10Tbl st_3581 ((A0.setP 0 2).setS 0 3) d89 = true := rfl
private def d87_l3 : List DesubTree := d89 :: d87_l4
private theorem d87_l3_ok : checkDesubChildren certSigmaS10Tbl st_3581 (A0.setP 0 2) 0 T 3 d87_l3 = true := checkDesubChildren_cons_of d89_ok d87_l4_ok
private def d90 : DesubTree := (DL 0)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl st_3581 ((A0.setP 0 2).setS 0 2) d90 = true := rfl
private def d87_l2 : List DesubTree := d90 :: d87_l3
private theorem d87_l2_ok : checkDesubChildren certSigmaS10Tbl st_3581 (A0.setP 0 2) 0 T 2 d87_l2 = true := checkDesubChildren_cons_of d90_ok d87_l3_ok
private def d91 : DesubTree := (DL 0)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl st_3581 ((A0.setP 0 2).setS 0 1) d91 = true := rfl
private def d87_l1 : List DesubTree := d91 :: d87_l2
private theorem d87_l1_ok : checkDesubChildren certSigmaS10Tbl st_3581 (A0.setP 0 2) 0 T 1 d87_l1 = true := checkDesubChildren_cons_of d91_ok d87_l2_ok
private def d92 : DesubTree := (DL 1)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl st_3581 ((A0.setP 0 2).setS 0 0) d92 = true := rfl
private def d87_l0 : List DesubTree := d92 :: d87_l1
private theorem d87_l0_ok : checkDesubChildren certSigmaS10Tbl st_3581 (A0.setP 0 2) 0 T 0 d87_l0 = true := checkDesubChildren_cons_of d92_ok d87_l1_ok
private def d87 : DesubTree := BS 0 d87_l0
private theorem d87_ok : checkDesubTree certSigmaS10Tbl st_3581 (A0.setP 0 2) d87 = true := checkDesubTree_branchS_of rfl d87_l0_ok
private def d86_l2 : List DesubTree := d87 :: d86_tl
private theorem d86_l2_ok : checkDesubChildren certSigmaS10Tbl st_3581 A0 0 F 2 d86_l2 = true := checkDesubChildren_cons_of d87_ok d86_tl_ok
private def d93 : DesubTree := (DR 0)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl st_3581 (A0.setP 0 1) d93 = true := rfl
private def d86_l1 : List DesubTree := d93 :: d86_l2
private theorem d86_l1_ok : checkDesubChildren certSigmaS10Tbl st_3581 A0 0 F 1 d86_l1 = true := checkDesubChildren_cons_of d93_ok d86_l2_ok
private def d94 : DesubTree := (DR 0)
private theorem d94_ok : checkDesubTree certSigmaS10Tbl st_3581 (A0.setP 0 0) d94 = true := rfl
private def d86_l0 : List DesubTree := d94 :: d86_l1
private theorem d86_l0_ok : checkDesubChildren certSigmaS10Tbl st_3581 A0 0 F 0 d86_l0 = true := checkDesubChildren_cons_of d94_ok d86_l1_ok
private def d86 : DesubTree := BP 0 d86_l0
private theorem d86_ok : checkDesubTree certSigmaS10Tbl st_3581 A0 d86 = true := checkDesubTree_branchP_of rfl d86_l0_ok
private theorem st_3581_ok : ∃ st mv, certSigmaS10Tbl.get 3581 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3581) (mv := MD d86) rfl (checkSigmaMove_desub_of rfl d86_ok)

private def st_3582 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d95_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d95_tl_ok : checkDesubChildren certSigmaS10Tbl st_3582 A0 0 F 3 d95_tl = true := rfl
private def d96_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 748 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d96_tl_ok : checkDesubChildren certSigmaS10Tbl st_3582 (A0.setP 0 2) 1 T 5 d96_tl = true := rfl
private def d97 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 747 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d97_ok : checkDesubTree certSigmaS10Tbl st_3582 ((A0.setP 0 2).setS 1 4) d97 = true := rfl
private def d96_l4 : List DesubTree := d97 :: d96_tl
private theorem d96_l4_ok : checkDesubChildren certSigmaS10Tbl st_3582 (A0.setP 0 2) 1 T 4 d96_l4 = true := checkDesubChildren_cons_of d97_ok d96_tl_ok
private def d98 : DesubTree := (DG 3 0)
private theorem d98_ok : checkDesubTree certSigmaS10Tbl st_3582 ((A0.setP 0 2).setS 1 3) d98 = true := rfl
private def d96_l3 : List DesubTree := d98 :: d96_l4
private theorem d96_l3_ok : checkDesubChildren certSigmaS10Tbl st_3582 (A0.setP 0 2) 1 T 3 d96_l3 = true := checkDesubChildren_cons_of d98_ok d96_l4_ok
private def d99 : DesubTree := (DG 3 0)
private theorem d99_ok : checkDesubTree certSigmaS10Tbl st_3582 ((A0.setP 0 2).setS 1 2) d99 = true := rfl
private def d96_l2 : List DesubTree := d99 :: d96_l3
private theorem d96_l2_ok : checkDesubChildren certSigmaS10Tbl st_3582 (A0.setP 0 2) 1 T 2 d96_l2 = true := checkDesubChildren_cons_of d99_ok d96_l3_ok
private def d100 : DesubTree := (DG 3 0)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl st_3582 ((A0.setP 0 2).setS 1 1) d100 = true := rfl
private def d96_l1 : List DesubTree := d100 :: d96_l2
private theorem d96_l1_ok : checkDesubChildren certSigmaS10Tbl st_3582 (A0.setP 0 2) 1 T 1 d96_l1 = true := checkDesubChildren_cons_of d100_ok d96_l2_ok
private def d101 : DesubTree := (DG 3 0)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl st_3582 ((A0.setP 0 2).setS 1 0) d101 = true := rfl
private def d96_l0 : List DesubTree := d101 :: d96_l1
private theorem d96_l0_ok : checkDesubChildren certSigmaS10Tbl st_3582 (A0.setP 0 2) 1 T 0 d96_l0 = true := checkDesubChildren_cons_of d101_ok d96_l1_ok
private def d96 : DesubTree := BS 1 d96_l0
private theorem d96_ok : checkDesubTree certSigmaS10Tbl st_3582 (A0.setP 0 2) d96 = true := checkDesubTree_branchS_of rfl d96_l0_ok
private def d95_l2 : List DesubTree := d96 :: d95_tl
private theorem d95_l2_ok : checkDesubChildren certSigmaS10Tbl st_3582 A0 0 F 2 d95_l2 = true := checkDesubChildren_cons_of d96_ok d95_tl_ok
private def d102 : DesubTree := (DR 0)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl st_3582 (A0.setP 0 1) d102 = true := rfl
private def d95_l1 : List DesubTree := d102 :: d95_l2
private theorem d95_l1_ok : checkDesubChildren certSigmaS10Tbl st_3582 A0 0 F 1 d95_l1 = true := checkDesubChildren_cons_of d102_ok d95_l2_ok
private def d103 : DesubTree := (DR 0)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl st_3582 (A0.setP 0 0) d103 = true := rfl
private def d95_l0 : List DesubTree := d103 :: d95_l1
private theorem d95_l0_ok : checkDesubChildren certSigmaS10Tbl st_3582 A0 0 F 0 d95_l0 = true := checkDesubChildren_cons_of d103_ok d95_l1_ok
private def d95 : DesubTree := BP 0 d95_l0
private theorem d95_ok : checkDesubTree certSigmaS10Tbl st_3582 A0 d95 = true := checkDesubTree_branchP_of rfl d95_l0_ok
private theorem st_3582_ok : ∃ st mv, certSigmaS10Tbl.get 3582 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3582) (mv := MD d95) rfl (checkSigmaMove_desub_of rfl d95_ok)

private def st_3583 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d104_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d104_tl_ok : checkDesubChildren certSigmaS10Tbl st_3583 A0 0 F 3 d104_tl = true := rfl
private def d105_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 1428 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1431 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d105_tl_ok : checkDesubChildren certSigmaS10Tbl st_3583 (A0.setP 0 2) 1 T 5 d105_tl = true := rfl
private def d106 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3684 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d106_ok : checkDesubTree certSigmaS10Tbl st_3583 ((A0.setP 0 2).setS 1 4) d106 = true := rfl
private def d105_l4 : List DesubTree := d106 :: d105_tl
private theorem d105_l4_ok : checkDesubChildren certSigmaS10Tbl st_3583 (A0.setP 0 2) 1 T 4 d105_l4 = true := checkDesubChildren_cons_of d106_ok d105_tl_ok
private def d107 : DesubTree := (DG 3 0)
private theorem d107_ok : checkDesubTree certSigmaS10Tbl st_3583 ((A0.setP 0 2).setS 1 3) d107 = true := rfl
private def d105_l3 : List DesubTree := d107 :: d105_l4
private theorem d105_l3_ok : checkDesubChildren certSigmaS10Tbl st_3583 (A0.setP 0 2) 1 T 3 d105_l3 = true := checkDesubChildren_cons_of d107_ok d105_l4_ok
private def d108 : DesubTree := (DG 3 0)
private theorem d108_ok : checkDesubTree certSigmaS10Tbl st_3583 ((A0.setP 0 2).setS 1 2) d108 = true := rfl
private def d105_l2 : List DesubTree := d108 :: d105_l3
private theorem d105_l2_ok : checkDesubChildren certSigmaS10Tbl st_3583 (A0.setP 0 2) 1 T 2 d105_l2 = true := checkDesubChildren_cons_of d108_ok d105_l3_ok
private def d109 : DesubTree := (DG 3 0)
private theorem d109_ok : checkDesubTree certSigmaS10Tbl st_3583 ((A0.setP 0 2).setS 1 1) d109 = true := rfl
private def d105_l1 : List DesubTree := d109 :: d105_l2
private theorem d105_l1_ok : checkDesubChildren certSigmaS10Tbl st_3583 (A0.setP 0 2) 1 T 1 d105_l1 = true := checkDesubChildren_cons_of d109_ok d105_l2_ok
private def d110 : DesubTree := (DG 3 0)
private theorem d110_ok : checkDesubTree certSigmaS10Tbl st_3583 ((A0.setP 0 2).setS 1 0) d110 = true := rfl
private def d105_l0 : List DesubTree := d110 :: d105_l1
private theorem d105_l0_ok : checkDesubChildren certSigmaS10Tbl st_3583 (A0.setP 0 2) 1 T 0 d105_l0 = true := checkDesubChildren_cons_of d110_ok d105_l1_ok
private def d105 : DesubTree := BS 1 d105_l0
private theorem d105_ok : checkDesubTree certSigmaS10Tbl st_3583 (A0.setP 0 2) d105 = true := checkDesubTree_branchS_of rfl d105_l0_ok
private def d104_l2 : List DesubTree := d105 :: d104_tl
private theorem d104_l2_ok : checkDesubChildren certSigmaS10Tbl st_3583 A0 0 F 2 d104_l2 = true := checkDesubChildren_cons_of d105_ok d104_tl_ok
private def d111 : DesubTree := (DR 0)
private theorem d111_ok : checkDesubTree certSigmaS10Tbl st_3583 (A0.setP 0 1) d111 = true := rfl
private def d104_l1 : List DesubTree := d111 :: d104_l2
private theorem d104_l1_ok : checkDesubChildren certSigmaS10Tbl st_3583 A0 0 F 1 d104_l1 = true := checkDesubChildren_cons_of d111_ok d104_l2_ok
private def d112 : DesubTree := (DR 0)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl st_3583 (A0.setP 0 0) d112 = true := rfl
private def d104_l0 : List DesubTree := d112 :: d104_l1
private theorem d104_l0_ok : checkDesubChildren certSigmaS10Tbl st_3583 A0 0 F 0 d104_l0 = true := checkDesubChildren_cons_of d112_ok d104_l1_ok
private def d104 : DesubTree := BP 0 d104_l0
private theorem d104_ok : checkDesubTree certSigmaS10Tbl st_3583 A0 d104 = true := checkDesubTree_branchP_of rfl d104_l0_ok
private theorem st_3583_ok : ∃ st mv, certSigmaS10Tbl.get 3583 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3583) (mv := MD d104) rfl (checkSigmaMove_desub_of rfl d104_ok)

private def sl1 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3693 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3694 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 3584 sl1 = true := rfl

private def st_3585 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d113_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d113_tl_ok : checkDesubChildren certSigmaS10Tbl st_3585 A0 0 F 3 d113_tl = true := rfl
private def d114_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3686 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3688 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d114_tl_ok : checkDesubChildren certSigmaS10Tbl st_3585 (A0.setP 0 2) 1 T 5 d114_tl = true := rfl
private def d115 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3685 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3687 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d115_ok : checkDesubTree certSigmaS10Tbl st_3585 ((A0.setP 0 2).setS 1 4) d115 = true := rfl
private def d114_l4 : List DesubTree := d115 :: d114_tl
private theorem d114_l4_ok : checkDesubChildren certSigmaS10Tbl st_3585 (A0.setP 0 2) 1 T 4 d114_l4 = true := checkDesubChildren_cons_of d115_ok d114_tl_ok
private def d116 : DesubTree := (DG 3 0)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl st_3585 ((A0.setP 0 2).setS 1 3) d116 = true := rfl
private def d114_l3 : List DesubTree := d116 :: d114_l4
private theorem d114_l3_ok : checkDesubChildren certSigmaS10Tbl st_3585 (A0.setP 0 2) 1 T 3 d114_l3 = true := checkDesubChildren_cons_of d116_ok d114_l4_ok
private def d117 : DesubTree := (DG 3 0)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl st_3585 ((A0.setP 0 2).setS 1 2) d117 = true := rfl
private def d114_l2 : List DesubTree := d117 :: d114_l3
private theorem d114_l2_ok : checkDesubChildren certSigmaS10Tbl st_3585 (A0.setP 0 2) 1 T 2 d114_l2 = true := checkDesubChildren_cons_of d117_ok d114_l3_ok
private def d118 : DesubTree := (DG 3 0)
private theorem d118_ok : checkDesubTree certSigmaS10Tbl st_3585 ((A0.setP 0 2).setS 1 1) d118 = true := rfl
private def d114_l1 : List DesubTree := d118 :: d114_l2
private theorem d114_l1_ok : checkDesubChildren certSigmaS10Tbl st_3585 (A0.setP 0 2) 1 T 1 d114_l1 = true := checkDesubChildren_cons_of d118_ok d114_l2_ok
private def d119 : DesubTree := (DG 3 0)
private theorem d119_ok : checkDesubTree certSigmaS10Tbl st_3585 ((A0.setP 0 2).setS 1 0) d119 = true := rfl
private def d114_l0 : List DesubTree := d119 :: d114_l1
private theorem d114_l0_ok : checkDesubChildren certSigmaS10Tbl st_3585 (A0.setP 0 2) 1 T 0 d114_l0 = true := checkDesubChildren_cons_of d119_ok d114_l1_ok
private def d114 : DesubTree := BS 1 d114_l0
private theorem d114_ok : checkDesubTree certSigmaS10Tbl st_3585 (A0.setP 0 2) d114 = true := checkDesubTree_branchS_of rfl d114_l0_ok
private def d113_l2 : List DesubTree := d114 :: d113_tl
private theorem d113_l2_ok : checkDesubChildren certSigmaS10Tbl st_3585 A0 0 F 2 d113_l2 = true := checkDesubChildren_cons_of d114_ok d113_tl_ok
private def d120 : DesubTree := (DR 0)
private theorem d120_ok : checkDesubTree certSigmaS10Tbl st_3585 (A0.setP 0 1) d120 = true := rfl
private def d113_l1 : List DesubTree := d120 :: d113_l2
private theorem d113_l1_ok : checkDesubChildren certSigmaS10Tbl st_3585 A0 0 F 1 d113_l1 = true := checkDesubChildren_cons_of d120_ok d113_l2_ok
private def d121 : DesubTree := (DR 0)
private theorem d121_ok : checkDesubTree certSigmaS10Tbl st_3585 (A0.setP 0 0) d121 = true := rfl
private def d113_l0 : List DesubTree := d121 :: d113_l1
private theorem d113_l0_ok : checkDesubChildren certSigmaS10Tbl st_3585 A0 0 F 0 d113_l0 = true := checkDesubChildren_cons_of d121_ok d113_l1_ok
private def d113 : DesubTree := BP 0 d113_l0
private theorem d113_ok : checkDesubTree certSigmaS10Tbl st_3585 A0 d113 = true := checkDesubTree_branchP_of rfl d113_l0_ok
private theorem st_3585_ok : ∃ st mv, certSigmaS10Tbl.get 3585 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3585) (mv := MD d113) rfl (checkSigmaMove_desub_of rfl d113_ok)

private def sl2 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3669 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3670 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 3586 sl2 = true := rfl

private def st_3587 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d122_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d122_tl_ok : checkDesubChildren certSigmaS10Tbl st_3587 A0 0 F 3 d122_tl = true := rfl
private def d123_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 754 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 756 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d123_tl_ok : checkDesubChildren certSigmaS10Tbl st_3587 (A0.setP 0 2) 1 T 5 d123_tl = true := rfl
private def d124 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 755 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d124_ok : checkDesubTree certSigmaS10Tbl st_3587 ((A0.setP 0 2).setS 1 4) d124 = true := rfl
private def d123_l4 : List DesubTree := d124 :: d123_tl
private theorem d123_l4_ok : checkDesubChildren certSigmaS10Tbl st_3587 (A0.setP 0 2) 1 T 4 d123_l4 = true := checkDesubChildren_cons_of d124_ok d123_tl_ok
private def d125 : DesubTree := (DG 3 0)
private theorem d125_ok : checkDesubTree certSigmaS10Tbl st_3587 ((A0.setP 0 2).setS 1 3) d125 = true := rfl
private def d123_l3 : List DesubTree := d125 :: d123_l4
private theorem d123_l3_ok : checkDesubChildren certSigmaS10Tbl st_3587 (A0.setP 0 2) 1 T 3 d123_l3 = true := checkDesubChildren_cons_of d125_ok d123_l4_ok
private def d126 : DesubTree := (DG 3 0)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl st_3587 ((A0.setP 0 2).setS 1 2) d126 = true := rfl
private def d123_l2 : List DesubTree := d126 :: d123_l3
private theorem d123_l2_ok : checkDesubChildren certSigmaS10Tbl st_3587 (A0.setP 0 2) 1 T 2 d123_l2 = true := checkDesubChildren_cons_of d126_ok d123_l3_ok
private def d127 : DesubTree := (DG 3 0)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl st_3587 ((A0.setP 0 2).setS 1 1) d127 = true := rfl
private def d123_l1 : List DesubTree := d127 :: d123_l2
private theorem d123_l1_ok : checkDesubChildren certSigmaS10Tbl st_3587 (A0.setP 0 2) 1 T 1 d123_l1 = true := checkDesubChildren_cons_of d127_ok d123_l2_ok
private def d128 : DesubTree := (DG 3 0)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl st_3587 ((A0.setP 0 2).setS 1 0) d128 = true := rfl
private def d123_l0 : List DesubTree := d128 :: d123_l1
private theorem d123_l0_ok : checkDesubChildren certSigmaS10Tbl st_3587 (A0.setP 0 2) 1 T 0 d123_l0 = true := checkDesubChildren_cons_of d128_ok d123_l1_ok
private def d123 : DesubTree := BS 1 d123_l0
private theorem d123_ok : checkDesubTree certSigmaS10Tbl st_3587 (A0.setP 0 2) d123 = true := checkDesubTree_branchS_of rfl d123_l0_ok
private def d122_l2 : List DesubTree := d123 :: d122_tl
private theorem d122_l2_ok : checkDesubChildren certSigmaS10Tbl st_3587 A0 0 F 2 d122_l2 = true := checkDesubChildren_cons_of d123_ok d122_tl_ok
private def d129 : DesubTree := (DR 0)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl st_3587 (A0.setP 0 1) d129 = true := rfl
private def d122_l1 : List DesubTree := d129 :: d122_l2
private theorem d122_l1_ok : checkDesubChildren certSigmaS10Tbl st_3587 A0 0 F 1 d122_l1 = true := checkDesubChildren_cons_of d129_ok d122_l2_ok
private def d130 : DesubTree := (DR 0)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl st_3587 (A0.setP 0 0) d130 = true := rfl
private def d122_l0 : List DesubTree := d130 :: d122_l1
private theorem d122_l0_ok : checkDesubChildren certSigmaS10Tbl st_3587 A0 0 F 0 d122_l0 = true := checkDesubChildren_cons_of d130_ok d122_l1_ok
private def d122 : DesubTree := BP 0 d122_l0
private theorem d122_ok : checkDesubTree certSigmaS10Tbl st_3587 A0 d122 = true := checkDesubTree_branchP_of rfl d122_l0_ok
private theorem st_3587_ok : ∃ st mv, certSigmaS10Tbl.get 3587 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3587) (mv := MD d122) rfl (checkSigmaMove_desub_of rfl d122_ok)

private def sl3 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3655 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3656 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 3588 sl3 = true := rfl

private def st_3589 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d131_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d131_tl_ok : checkDesubChildren certSigmaS10Tbl st_3589 A0 0 F 3 d131_tl = true := rfl
private def d132_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 1419 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1425 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d132_tl_ok : checkDesubChildren certSigmaS10Tbl st_3589 (A0.setP 0 2) 1 T 5 d132_tl = true := rfl
private def d133 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 1413 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1422 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d133_ok : checkDesubTree certSigmaS10Tbl st_3589 ((A0.setP 0 2).setS 1 4) d133 = true := rfl
private def d132_l4 : List DesubTree := d133 :: d132_tl
private theorem d132_l4_ok : checkDesubChildren certSigmaS10Tbl st_3589 (A0.setP 0 2) 1 T 4 d132_l4 = true := checkDesubChildren_cons_of d133_ok d132_tl_ok
private def d134 : DesubTree := (DG 3 0)
private theorem d134_ok : checkDesubTree certSigmaS10Tbl st_3589 ((A0.setP 0 2).setS 1 3) d134 = true := rfl
private def d132_l3 : List DesubTree := d134 :: d132_l4
private theorem d132_l3_ok : checkDesubChildren certSigmaS10Tbl st_3589 (A0.setP 0 2) 1 T 3 d132_l3 = true := checkDesubChildren_cons_of d134_ok d132_l4_ok
private def d135 : DesubTree := (DG 3 0)
private theorem d135_ok : checkDesubTree certSigmaS10Tbl st_3589 ((A0.setP 0 2).setS 1 2) d135 = true := rfl
private def d132_l2 : List DesubTree := d135 :: d132_l3
private theorem d132_l2_ok : checkDesubChildren certSigmaS10Tbl st_3589 (A0.setP 0 2) 1 T 2 d132_l2 = true := checkDesubChildren_cons_of d135_ok d132_l3_ok
private def d136 : DesubTree := (DG 3 0)
private theorem d136_ok : checkDesubTree certSigmaS10Tbl st_3589 ((A0.setP 0 2).setS 1 1) d136 = true := rfl
private def d132_l1 : List DesubTree := d136 :: d132_l2
private theorem d132_l1_ok : checkDesubChildren certSigmaS10Tbl st_3589 (A0.setP 0 2) 1 T 1 d132_l1 = true := checkDesubChildren_cons_of d136_ok d132_l2_ok
private def d137 : DesubTree := (DG 3 0)
private theorem d137_ok : checkDesubTree certSigmaS10Tbl st_3589 ((A0.setP 0 2).setS 1 0) d137 = true := rfl
private def d132_l0 : List DesubTree := d137 :: d132_l1
private theorem d132_l0_ok : checkDesubChildren certSigmaS10Tbl st_3589 (A0.setP 0 2) 1 T 0 d132_l0 = true := checkDesubChildren_cons_of d137_ok d132_l1_ok
private def d132 : DesubTree := BS 1 d132_l0
private theorem d132_ok : checkDesubTree certSigmaS10Tbl st_3589 (A0.setP 0 2) d132 = true := checkDesubTree_branchS_of rfl d132_l0_ok
private def d131_l2 : List DesubTree := d132 :: d131_tl
private theorem d131_l2_ok : checkDesubChildren certSigmaS10Tbl st_3589 A0 0 F 2 d131_l2 = true := checkDesubChildren_cons_of d132_ok d131_tl_ok
private def d138 : DesubTree := (DR 0)
private theorem d138_ok : checkDesubTree certSigmaS10Tbl st_3589 (A0.setP 0 1) d138 = true := rfl
private def d131_l1 : List DesubTree := d138 :: d131_l2
private theorem d131_l1_ok : checkDesubChildren certSigmaS10Tbl st_3589 A0 0 F 1 d131_l1 = true := checkDesubChildren_cons_of d138_ok d131_l2_ok
private def d139 : DesubTree := (DR 0)
private theorem d139_ok : checkDesubTree certSigmaS10Tbl st_3589 (A0.setP 0 0) d139 = true := rfl
private def d131_l0 : List DesubTree := d139 :: d131_l1
private theorem d131_l0_ok : checkDesubChildren certSigmaS10Tbl st_3589 A0 0 F 0 d131_l0 = true := checkDesubChildren_cons_of d139_ok d131_l1_ok
private def d131 : DesubTree := BP 0 d131_l0
private theorem d131_ok : checkDesubTree certSigmaS10Tbl st_3589 A0 d131 = true := checkDesubTree_branchP_of rfl d131_l0_ok
private theorem st_3589_ok : ∃ st mv, certSigmaS10Tbl.get 3589 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3589) (mv := MD d131) rfl (checkSigmaMove_desub_of rfl d131_ok)

private def sl4 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2347 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 3590 sl4 = true := rfl

private def st_3591 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d140_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d140_tl_ok : checkDesubChildren certSigmaS10Tbl st_3591 A0 0 F 3 d140_tl = true := rfl
private def d141_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1439 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d141_tl_ok : checkDesubChildren certSigmaS10Tbl st_3591 (A0.setP 0 2) 1 T 5 d141_tl = true := rfl
private def d142 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1434 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d142_ok : checkDesubTree certSigmaS10Tbl st_3591 ((A0.setP 0 2).setS 1 4) d142 = true := rfl
private def d141_l4 : List DesubTree := d142 :: d141_tl
private theorem d141_l4_ok : checkDesubChildren certSigmaS10Tbl st_3591 (A0.setP 0 2) 1 T 4 d141_l4 = true := checkDesubChildren_cons_of d142_ok d141_tl_ok
private def d143 : DesubTree := (DG 3 0)
private theorem d143_ok : checkDesubTree certSigmaS10Tbl st_3591 ((A0.setP 0 2).setS 1 3) d143 = true := rfl
private def d141_l3 : List DesubTree := d143 :: d141_l4
private theorem d141_l3_ok : checkDesubChildren certSigmaS10Tbl st_3591 (A0.setP 0 2) 1 T 3 d141_l3 = true := checkDesubChildren_cons_of d143_ok d141_l4_ok
private def d144 : DesubTree := (DG 3 0)
private theorem d144_ok : checkDesubTree certSigmaS10Tbl st_3591 ((A0.setP 0 2).setS 1 2) d144 = true := rfl
private def d141_l2 : List DesubTree := d144 :: d141_l3
private theorem d141_l2_ok : checkDesubChildren certSigmaS10Tbl st_3591 (A0.setP 0 2) 1 T 2 d141_l2 = true := checkDesubChildren_cons_of d144_ok d141_l3_ok
private def d145 : DesubTree := (DG 3 0)
private theorem d145_ok : checkDesubTree certSigmaS10Tbl st_3591 ((A0.setP 0 2).setS 1 1) d145 = true := rfl
private def d141_l1 : List DesubTree := d145 :: d141_l2
private theorem d141_l1_ok : checkDesubChildren certSigmaS10Tbl st_3591 (A0.setP 0 2) 1 T 1 d141_l1 = true := checkDesubChildren_cons_of d145_ok d141_l2_ok
private def d146 : DesubTree := (DG 3 0)
private theorem d146_ok : checkDesubTree certSigmaS10Tbl st_3591 ((A0.setP 0 2).setS 1 0) d146 = true := rfl
private def d141_l0 : List DesubTree := d146 :: d141_l1
private theorem d141_l0_ok : checkDesubChildren certSigmaS10Tbl st_3591 (A0.setP 0 2) 1 T 0 d141_l0 = true := checkDesubChildren_cons_of d146_ok d141_l1_ok
private def d141 : DesubTree := BS 1 d141_l0
private theorem d141_ok : checkDesubTree certSigmaS10Tbl st_3591 (A0.setP 0 2) d141 = true := checkDesubTree_branchS_of rfl d141_l0_ok
private def d140_l2 : List DesubTree := d141 :: d140_tl
private theorem d140_l2_ok : checkDesubChildren certSigmaS10Tbl st_3591 A0 0 F 2 d140_l2 = true := checkDesubChildren_cons_of d141_ok d140_tl_ok
private def d147 : DesubTree := (DR 0)
private theorem d147_ok : checkDesubTree certSigmaS10Tbl st_3591 (A0.setP 0 1) d147 = true := rfl
private def d140_l1 : List DesubTree := d147 :: d140_l2
private theorem d140_l1_ok : checkDesubChildren certSigmaS10Tbl st_3591 A0 0 F 1 d140_l1 = true := checkDesubChildren_cons_of d147_ok d140_l2_ok
private def d148 : DesubTree := (DR 0)
private theorem d148_ok : checkDesubTree certSigmaS10Tbl st_3591 (A0.setP 0 0) d148 = true := rfl
private def d140_l0 : List DesubTree := d148 :: d140_l1
private theorem d140_l0_ok : checkDesubChildren certSigmaS10Tbl st_3591 A0 0 F 0 d140_l0 = true := checkDesubChildren_cons_of d148_ok d140_l1_ok
private def d140 : DesubTree := BP 0 d140_l0
private theorem d140_ok : checkDesubTree certSigmaS10Tbl st_3591 A0 d140 = true := checkDesubTree_branchP_of rfl d140_l0_ok
private theorem st_3591_ok : ∃ st mv, certSigmaS10Tbl.get 3591 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3591) (mv := MD d140) rfl (checkSigmaMove_desub_of rfl d140_ok)

private def sl5 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3697 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3698 0 0 0 0 [0,2,1,4,3])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3699 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2342 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 3592 sl5 = true := rfl

private def st_3594 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 7)
private def d149_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d149_tl_ok : checkDesubChildren certSigmaS10Tbl st_3594 A0 0 T 8 d149_tl = true := rfl
private def d150_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d150_tl_ok : checkDesubChildren certSigmaS10Tbl st_3594 (A0.setS 0 7) 1 F 3 d150_tl = true := rfl
private def d151_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DL 7),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DN (SW 757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d151_tl_ok : checkDesubChildren certSigmaS10Tbl st_3594 ((A0.setS 0 7).setP 1 2) 2 T 0 d151_tl = true := rfl
private def d151 : DesubTree := BS 2 d151_tl
private theorem d151_ok : checkDesubTree certSigmaS10Tbl st_3594 ((A0.setS 0 7).setP 1 2) d151 = true := checkDesubTree_branchS_of rfl d151_tl_ok
private def d150_l2 : List DesubTree := d151 :: d150_tl
private theorem d150_l2_ok : checkDesubChildren certSigmaS10Tbl st_3594 (A0.setS 0 7) 1 F 2 d150_l2 = true := checkDesubChildren_cons_of d151_ok d150_tl_ok
private def d152 : DesubTree := (DG 2 1)
private theorem d152_ok : checkDesubTree certSigmaS10Tbl st_3594 ((A0.setS 0 7).setP 1 1) d152 = true := rfl
private def d150_l1 : List DesubTree := d152 :: d150_l2
private theorem d150_l1_ok : checkDesubChildren certSigmaS10Tbl st_3594 (A0.setS 0 7) 1 F 1 d150_l1 = true := checkDesubChildren_cons_of d152_ok d150_l2_ok
private def d153 : DesubTree := (DG 2 1)
private theorem d153_ok : checkDesubTree certSigmaS10Tbl st_3594 ((A0.setS 0 7).setP 1 0) d153 = true := rfl
private def d150_l0 : List DesubTree := d153 :: d150_l1
private theorem d150_l0_ok : checkDesubChildren certSigmaS10Tbl st_3594 (A0.setS 0 7) 1 F 0 d150_l0 = true := checkDesubChildren_cons_of d153_ok d150_l1_ok
private def d150 : DesubTree := BP 1 d150_l0
private theorem d150_ok : checkDesubTree certSigmaS10Tbl st_3594 (A0.setS 0 7) d150 = true := checkDesubTree_branchP_of rfl d150_l0_ok
private def d149_l7 : List DesubTree := d150 :: d149_tl
private theorem d149_l7_ok : checkDesubChildren certSigmaS10Tbl st_3594 A0 0 T 7 d149_l7 = true := checkDesubChildren_cons_of d150_ok d149_tl_ok
private def d154 : DesubTree := (DL 0)
private theorem d154_ok : checkDesubTree certSigmaS10Tbl st_3594 (A0.setS 0 6) d154 = true := rfl
private def d149_l6 : List DesubTree := d154 :: d149_l7
private theorem d149_l6_ok : checkDesubChildren certSigmaS10Tbl st_3594 A0 0 T 6 d149_l6 = true := checkDesubChildren_cons_of d154_ok d149_l7_ok
private def d155 : DesubTree := (DL 0)
private theorem d155_ok : checkDesubTree certSigmaS10Tbl st_3594 (A0.setS 0 5) d155 = true := rfl
private def d149_l5 : List DesubTree := d155 :: d149_l6
private theorem d149_l5_ok : checkDesubChildren certSigmaS10Tbl st_3594 A0 0 T 5 d149_l5 = true := checkDesubChildren_cons_of d155_ok d149_l6_ok
private def d156 : DesubTree := (DL 0)
private theorem d156_ok : checkDesubTree certSigmaS10Tbl st_3594 (A0.setS 0 4) d156 = true := rfl
private def d149_l4 : List DesubTree := d156 :: d149_l5
private theorem d149_l4_ok : checkDesubChildren certSigmaS10Tbl st_3594 A0 0 T 4 d149_l4 = true := checkDesubChildren_cons_of d156_ok d149_l5_ok
private def d157 : DesubTree := (DL 0)
private theorem d157_ok : checkDesubTree certSigmaS10Tbl st_3594 (A0.setS 0 3) d157 = true := rfl
private def d149_l3 : List DesubTree := d157 :: d149_l4
private theorem d149_l3_ok : checkDesubChildren certSigmaS10Tbl st_3594 A0 0 T 3 d149_l3 = true := checkDesubChildren_cons_of d157_ok d149_l4_ok
private def d158 : DesubTree := (DL 0)
private theorem d158_ok : checkDesubTree certSigmaS10Tbl st_3594 (A0.setS 0 2) d158 = true := rfl
private def d149_l2 : List DesubTree := d158 :: d149_l3
private theorem d149_l2_ok : checkDesubChildren certSigmaS10Tbl st_3594 A0 0 T 2 d149_l2 = true := checkDesubChildren_cons_of d158_ok d149_l3_ok
private def d159 : DesubTree := (DL 0)
private theorem d159_ok : checkDesubTree certSigmaS10Tbl st_3594 (A0.setS 0 1) d159 = true := rfl
private def d149_l1 : List DesubTree := d159 :: d149_l2
private theorem d149_l1_ok : checkDesubChildren certSigmaS10Tbl st_3594 A0 0 T 1 d149_l1 = true := checkDesubChildren_cons_of d159_ok d149_l2_ok
private def d160 : DesubTree := (DL 0)
private theorem d160_ok : checkDesubTree certSigmaS10Tbl st_3594 (A0.setS 0 0) d160 = true := rfl
private def d149_l0 : List DesubTree := d160 :: d149_l1
private theorem d149_l0_ok : checkDesubChildren certSigmaS10Tbl st_3594 A0 0 T 0 d149_l0 = true := checkDesubChildren_cons_of d160_ok d149_l1_ok
private def d149 : DesubTree := BS 0 d149_l0
private theorem d149_ok : checkDesubTree certSigmaS10Tbl st_3594 A0 d149 = true := checkDesubTree_branchS_of rfl d149_l0_ok
private theorem st_3594_ok : ∃ st mv, certSigmaS10Tbl.get 3594 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3594) (mv := MD d149) rfl (checkSigmaMove_desub_of rfl d149_ok)

private def st_3595 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d161_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DN (SW 758 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d161_tl_ok : checkDesubChildren certSigmaS10Tbl st_3595 A0 0 T 0 d161_tl = true := rfl
private def d161 : DesubTree := BS 0 d161_tl
private theorem d161_ok : checkDesubTree certSigmaS10Tbl st_3595 A0 d161 = true := checkDesubTree_branchS_of rfl d161_tl_ok
private theorem st_3595_ok : ∃ st mv, certSigmaS10Tbl.get 3595 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3595) (mv := MD d161) rfl (checkSigmaMove_desub_of rfl d161_ok)

private def st_3596 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d162_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DN (SW 759 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d162_tl_ok : checkDesubChildren certSigmaS10Tbl st_3596 A0 0 T 0 d162_tl = true := rfl
private def d162 : DesubTree := BS 0 d162_tl
private theorem d162_ok : checkDesubTree certSigmaS10Tbl st_3596 A0 d162 = true := checkDesubTree_branchS_of rfl d162_tl_ok
private theorem st_3596_ok : ∃ st mv, certSigmaS10Tbl.get 3596 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3596) (mv := MD d162) rfl (checkSigmaMove_desub_of rfl d162_ok)

private def st_3597 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d163_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DN (SW 760 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d163_tl_ok : checkDesubChildren certSigmaS10Tbl st_3597 A0 0 T 0 d163_tl = true := rfl
private def d163 : DesubTree := BS 0 d163_tl
private theorem d163_ok : checkDesubTree certSigmaS10Tbl st_3597 A0 d163 = true := checkDesubTree_branchS_of rfl d163_tl_ok
private theorem st_3597_ok : ∃ st mv, certSigmaS10Tbl.get 3597 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3597) (mv := MD d163) rfl (checkSigmaMove_desub_of rfl d163_ok)

private def st_3598 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 7)
private def d164_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d164_tl_ok : checkDesubChildren certSigmaS10Tbl st_3598 A0 0 F 3 d164_tl = true := rfl
private def d165_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d165_tl_ok : checkDesubChildren certSigmaS10Tbl st_3598 (A0.setP 0 2) 1 T 8 d165_tl = true := rfl
private def d166_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d166_tl_ok : checkDesubChildren certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 7) 2 F 3 d166_tl = true := rfl
private def d167_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3659 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 3661 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d167_tl_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d167_tl = true := rfl
private def d168 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 884 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DG 3 0),(DN (SW 3658 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d168_ok : checkDesubTree certSigmaS10Tbl st_3598 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d168 = true := rfl
private def d167_l4 : List DesubTree := d168 :: d167_tl
private theorem d167_l4_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d167_l4 = true := checkDesubChildren_cons_of d168_ok d167_tl_ok
private def d169 : DesubTree := (DL 0)
private theorem d169_ok : checkDesubTree certSigmaS10Tbl st_3598 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d169 = true := rfl
private def d167_l3 : List DesubTree := d169 :: d167_l4
private theorem d167_l3_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d167_l3 = true := checkDesubChildren_cons_of d169_ok d167_l4_ok
private def d170 : DesubTree := (DL 0)
private theorem d170_ok : checkDesubTree certSigmaS10Tbl st_3598 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d170 = true := rfl
private def d167_l2 : List DesubTree := d170 :: d167_l3
private theorem d167_l2_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d167_l2 = true := checkDesubChildren_cons_of d170_ok d167_l3_ok
private def d171 : DesubTree := (DL 0)
private theorem d171_ok : checkDesubTree certSigmaS10Tbl st_3598 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d171 = true := rfl
private def d167_l1 : List DesubTree := d171 :: d167_l2
private theorem d167_l1_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d167_l1 = true := checkDesubChildren_cons_of d171_ok d167_l2_ok
private def d172 : DesubTree := (DL 0)
private theorem d172_ok : checkDesubTree certSigmaS10Tbl st_3598 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d172 = true := rfl
private def d167_l0 : List DesubTree := d172 :: d167_l1
private theorem d167_l0_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d167_l0 = true := checkDesubChildren_cons_of d172_ok d167_l1_ok
private def d167 : DesubTree := BS 0 d167_l0
private theorem d167_ok : checkDesubTree certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 7).setP 2 2) d167 = true := checkDesubTree_branchS_of rfl d167_l0_ok
private def d166_l2 : List DesubTree := d167 :: d166_tl
private theorem d166_l2_ok : checkDesubChildren certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 7) 2 F 2 d166_l2 = true := checkDesubChildren_cons_of d167_ok d166_tl_ok
private def d173 : DesubTree := (DG 6 1)
private theorem d173_ok : checkDesubTree certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 7).setP 2 1) d173 = true := rfl
private def d166_l1 : List DesubTree := d173 :: d166_l2
private theorem d166_l1_ok : checkDesubChildren certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 7) 2 F 1 d166_l1 = true := checkDesubChildren_cons_of d173_ok d166_l2_ok
private def d174 : DesubTree := (DG 6 1)
private theorem d174_ok : checkDesubTree certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 7).setP 2 0) d174 = true := rfl
private def d166_l0 : List DesubTree := d174 :: d166_l1
private theorem d166_l0_ok : checkDesubChildren certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 7) 2 F 0 d166_l0 = true := checkDesubChildren_cons_of d174_ok d166_l1_ok
private def d166 : DesubTree := BP 2 d166_l0
private theorem d166_ok : checkDesubTree certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 7) d166 = true := checkDesubTree_branchP_of rfl d166_l0_ok
private def d165_l7 : List DesubTree := d166 :: d165_tl
private theorem d165_l7_ok : checkDesubChildren certSigmaS10Tbl st_3598 (A0.setP 0 2) 1 T 7 d165_l7 = true := checkDesubChildren_cons_of d166_ok d165_tl_ok
private def d175 : DesubTree := (DG 2 0)
private theorem d175_ok : checkDesubTree certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 6) d175 = true := rfl
private def d165_l6 : List DesubTree := d175 :: d165_l7
private theorem d165_l6_ok : checkDesubChildren certSigmaS10Tbl st_3598 (A0.setP 0 2) 1 T 6 d165_l6 = true := checkDesubChildren_cons_of d175_ok d165_l7_ok
private def d176 : DesubTree := (DG 2 0)
private theorem d176_ok : checkDesubTree certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 5) d176 = true := rfl
private def d165_l5 : List DesubTree := d176 :: d165_l6
private theorem d165_l5_ok : checkDesubChildren certSigmaS10Tbl st_3598 (A0.setP 0 2) 1 T 5 d165_l5 = true := checkDesubChildren_cons_of d176_ok d165_l6_ok
private def d177_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d177_tl_ok : checkDesubChildren certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 4) 2 F 3 d177_tl = true := rfl
private def d178_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 900 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 3660 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d178_tl_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d178_tl = true := rfl
private def d179 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DN (SW 3657 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d179_ok : checkDesubTree certSigmaS10Tbl st_3598 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d179 = true := rfl
private def d178_l4 : List DesubTree := d179 :: d178_tl
private theorem d178_l4_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d178_l4 = true := checkDesubChildren_cons_of d179_ok d178_tl_ok
private def d180 : DesubTree := (DL 0)
private theorem d180_ok : checkDesubTree certSigmaS10Tbl st_3598 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d180 = true := rfl
private def d178_l3 : List DesubTree := d180 :: d178_l4
private theorem d178_l3_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d178_l3 = true := checkDesubChildren_cons_of d180_ok d178_l4_ok
private def d181 : DesubTree := (DL 0)
private theorem d181_ok : checkDesubTree certSigmaS10Tbl st_3598 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d181 = true := rfl
private def d178_l2 : List DesubTree := d181 :: d178_l3
private theorem d178_l2_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d178_l2 = true := checkDesubChildren_cons_of d181_ok d178_l3_ok
private def d182 : DesubTree := (DL 0)
private theorem d182_ok : checkDesubTree certSigmaS10Tbl st_3598 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d182 = true := rfl
private def d178_l1 : List DesubTree := d182 :: d178_l2
private theorem d178_l1_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d178_l1 = true := checkDesubChildren_cons_of d182_ok d178_l2_ok
private def d183 : DesubTree := (DL 0)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl st_3598 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d183 = true := rfl
private def d178_l0 : List DesubTree := d183 :: d178_l1
private theorem d178_l0_ok : checkDesubChildren certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d178_l0 = true := checkDesubChildren_cons_of d183_ok d178_l1_ok
private def d178 : DesubTree := BS 0 d178_l0
private theorem d178_ok : checkDesubTree certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 4).setP 2 2) d178 = true := checkDesubTree_branchS_of rfl d178_l0_ok
private def d177_l2 : List DesubTree := d178 :: d177_tl
private theorem d177_l2_ok : checkDesubChildren certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 4) 2 F 2 d177_l2 = true := checkDesubChildren_cons_of d178_ok d177_tl_ok
private def d184 : DesubTree := (DG 6 1)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 4).setP 2 1) d184 = true := rfl
private def d177_l1 : List DesubTree := d184 :: d177_l2
private theorem d177_l1_ok : checkDesubChildren certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 4) 2 F 1 d177_l1 = true := checkDesubChildren_cons_of d184_ok d177_l2_ok
private def d185 : DesubTree := (DG 6 1)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl st_3598 (((A0.setP 0 2).setS 1 4).setP 2 0) d185 = true := rfl
private def d177_l0 : List DesubTree := d185 :: d177_l1
private theorem d177_l0_ok : checkDesubChildren certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 4) 2 F 0 d177_l0 = true := checkDesubChildren_cons_of d185_ok d177_l1_ok
private def d177 : DesubTree := BP 2 d177_l0
private theorem d177_ok : checkDesubTree certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 4) d177 = true := checkDesubTree_branchP_of rfl d177_l0_ok
private def d165_l4 : List DesubTree := d177 :: d165_l5
private theorem d165_l4_ok : checkDesubChildren certSigmaS10Tbl st_3598 (A0.setP 0 2) 1 T 4 d165_l4 = true := checkDesubChildren_cons_of d177_ok d165_l5_ok
private def d186 : DesubTree := (DG 2 0)
private theorem d186_ok : checkDesubTree certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 3) d186 = true := rfl
private def d165_l3 : List DesubTree := d186 :: d165_l4
private theorem d165_l3_ok : checkDesubChildren certSigmaS10Tbl st_3598 (A0.setP 0 2) 1 T 3 d165_l3 = true := checkDesubChildren_cons_of d186_ok d165_l4_ok
private def d187 : DesubTree := (DG 2 0)
private theorem d187_ok : checkDesubTree certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 2) d187 = true := rfl
private def d165_l2 : List DesubTree := d187 :: d165_l3
private theorem d165_l2_ok : checkDesubChildren certSigmaS10Tbl st_3598 (A0.setP 0 2) 1 T 2 d165_l2 = true := checkDesubChildren_cons_of d187_ok d165_l3_ok
private def d188 : DesubTree := (DG 2 0)
private theorem d188_ok : checkDesubTree certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 1) d188 = true := rfl
private def d165_l1 : List DesubTree := d188 :: d165_l2
private theorem d165_l1_ok : checkDesubChildren certSigmaS10Tbl st_3598 (A0.setP 0 2) 1 T 1 d165_l1 = true := checkDesubChildren_cons_of d188_ok d165_l2_ok
private def d189 : DesubTree := (DG 2 0)
private theorem d189_ok : checkDesubTree certSigmaS10Tbl st_3598 ((A0.setP 0 2).setS 1 0) d189 = true := rfl
private def d165_l0 : List DesubTree := d189 :: d165_l1
private theorem d165_l0_ok : checkDesubChildren certSigmaS10Tbl st_3598 (A0.setP 0 2) 1 T 0 d165_l0 = true := checkDesubChildren_cons_of d189_ok d165_l1_ok
private def d165 : DesubTree := BS 1 d165_l0
private theorem d165_ok : checkDesubTree certSigmaS10Tbl st_3598 (A0.setP 0 2) d165 = true := checkDesubTree_branchS_of rfl d165_l0_ok
private def d164_l2 : List DesubTree := d165 :: d164_tl
private theorem d164_l2_ok : checkDesubChildren certSigmaS10Tbl st_3598 A0 0 F 2 d164_l2 = true := checkDesubChildren_cons_of d165_ok d164_tl_ok
private def d190 : DesubTree := (DR 0)
private theorem d190_ok : checkDesubTree certSigmaS10Tbl st_3598 (A0.setP 0 1) d190 = true := rfl
private def d164_l1 : List DesubTree := d190 :: d164_l2
private theorem d164_l1_ok : checkDesubChildren certSigmaS10Tbl st_3598 A0 0 F 1 d164_l1 = true := checkDesubChildren_cons_of d190_ok d164_l2_ok
private def d191 : DesubTree := (DR 0)
private theorem d191_ok : checkDesubTree certSigmaS10Tbl st_3598 (A0.setP 0 0) d191 = true := rfl
private def d164_l0 : List DesubTree := d191 :: d164_l1
private theorem d164_l0_ok : checkDesubChildren certSigmaS10Tbl st_3598 A0 0 F 0 d164_l0 = true := checkDesubChildren_cons_of d191_ok d164_l1_ok
private def d164 : DesubTree := BP 0 d164_l0
private theorem d164_ok : checkDesubTree certSigmaS10Tbl st_3598 A0 d164 = true := checkDesubTree_branchP_of rfl d164_l0_ok
private theorem st_3598_ok : ∃ st mv, certSigmaS10Tbl.get 3598 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3598) (mv := MD d164) rfl (checkSigmaMove_desub_of rfl d164_ok)

private def st_3599 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d192_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d192_tl_ok : checkDesubChildren certSigmaS10Tbl st_3599 A0 0 F 3 d192_tl = true := rfl
private def d193_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 1311 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1317 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d193_tl_ok : checkDesubChildren certSigmaS10Tbl st_3599 (A0.setP 0 2) 1 T 5 d193_tl = true := rfl
private def d194 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 1305 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1314 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d194_ok : checkDesubTree certSigmaS10Tbl st_3599 ((A0.setP 0 2).setS 1 4) d194 = true := rfl
private def d193_l4 : List DesubTree := d194 :: d193_tl
private theorem d193_l4_ok : checkDesubChildren certSigmaS10Tbl st_3599 (A0.setP 0 2) 1 T 4 d193_l4 = true := checkDesubChildren_cons_of d194_ok d193_tl_ok
private def d195 : DesubTree := (DG 3 0)
private theorem d195_ok : checkDesubTree certSigmaS10Tbl st_3599 ((A0.setP 0 2).setS 1 3) d195 = true := rfl
private def d193_l3 : List DesubTree := d195 :: d193_l4
private theorem d193_l3_ok : checkDesubChildren certSigmaS10Tbl st_3599 (A0.setP 0 2) 1 T 3 d193_l3 = true := checkDesubChildren_cons_of d195_ok d193_l4_ok
private def d196 : DesubTree := (DG 3 0)
private theorem d196_ok : checkDesubTree certSigmaS10Tbl st_3599 ((A0.setP 0 2).setS 1 2) d196 = true := rfl
private def d193_l2 : List DesubTree := d196 :: d193_l3
private theorem d193_l2_ok : checkDesubChildren certSigmaS10Tbl st_3599 (A0.setP 0 2) 1 T 2 d193_l2 = true := checkDesubChildren_cons_of d196_ok d193_l3_ok
private def d197 : DesubTree := (DG 3 0)
private theorem d197_ok : checkDesubTree certSigmaS10Tbl st_3599 ((A0.setP 0 2).setS 1 1) d197 = true := rfl
private def d193_l1 : List DesubTree := d197 :: d193_l2
private theorem d193_l1_ok : checkDesubChildren certSigmaS10Tbl st_3599 (A0.setP 0 2) 1 T 1 d193_l1 = true := checkDesubChildren_cons_of d197_ok d193_l2_ok
private def d198 : DesubTree := (DG 3 0)
private theorem d198_ok : checkDesubTree certSigmaS10Tbl st_3599 ((A0.setP 0 2).setS 1 0) d198 = true := rfl
private def d193_l0 : List DesubTree := d198 :: d193_l1
private theorem d193_l0_ok : checkDesubChildren certSigmaS10Tbl st_3599 (A0.setP 0 2) 1 T 0 d193_l0 = true := checkDesubChildren_cons_of d198_ok d193_l1_ok
private def d193 : DesubTree := BS 1 d193_l0
private theorem d193_ok : checkDesubTree certSigmaS10Tbl st_3599 (A0.setP 0 2) d193 = true := checkDesubTree_branchS_of rfl d193_l0_ok
private def d192_l2 : List DesubTree := d193 :: d192_tl
private theorem d192_l2_ok : checkDesubChildren certSigmaS10Tbl st_3599 A0 0 F 2 d192_l2 = true := checkDesubChildren_cons_of d193_ok d192_tl_ok
private def d199 : DesubTree := (DR 0)
private theorem d199_ok : checkDesubTree certSigmaS10Tbl st_3599 (A0.setP 0 1) d199 = true := rfl
private def d192_l1 : List DesubTree := d199 :: d192_l2
private theorem d192_l1_ok : checkDesubChildren certSigmaS10Tbl st_3599 A0 0 F 1 d192_l1 = true := checkDesubChildren_cons_of d199_ok d192_l2_ok
private def d200 : DesubTree := (DR 0)
private theorem d200_ok : checkDesubTree certSigmaS10Tbl st_3599 (A0.setP 0 0) d200 = true := rfl
private def d192_l0 : List DesubTree := d200 :: d192_l1
private theorem d192_l0_ok : checkDesubChildren certSigmaS10Tbl st_3599 A0 0 F 0 d192_l0 = true := checkDesubChildren_cons_of d200_ok d192_l1_ok
private def d192 : DesubTree := BP 0 d192_l0
private theorem d192_ok : checkDesubTree certSigmaS10Tbl st_3599 A0 d192 = true := checkDesubTree_branchP_of rfl d192_l0_ok
private theorem st_3599_ok : ∃ st mv, certSigmaS10Tbl.get 3599 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3599) (mv := MD d192) rfl (checkSigmaMove_desub_of rfl d192_ok)

private def st_3600 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d201_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d201_tl_ok : checkDesubChildren certSigmaS10Tbl st_3600 A0 0 F 3 d201_tl = true := rfl
private def d202_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3663 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d202_tl_ok : checkDesubChildren certSigmaS10Tbl st_3600 (A0.setP 0 2) 1 T 5 d202_tl = true := rfl
private def d203 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3662 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3664 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d203_ok : checkDesubTree certSigmaS10Tbl st_3600 ((A0.setP 0 2).setS 1 4) d203 = true := rfl
private def d202_l4 : List DesubTree := d203 :: d202_tl
private theorem d202_l4_ok : checkDesubChildren certSigmaS10Tbl st_3600 (A0.setP 0 2) 1 T 4 d202_l4 = true := checkDesubChildren_cons_of d203_ok d202_tl_ok
private def d204 : DesubTree := (DG 3 0)
private theorem d204_ok : checkDesubTree certSigmaS10Tbl st_3600 ((A0.setP 0 2).setS 1 3) d204 = true := rfl
private def d202_l3 : List DesubTree := d204 :: d202_l4
private theorem d202_l3_ok : checkDesubChildren certSigmaS10Tbl st_3600 (A0.setP 0 2) 1 T 3 d202_l3 = true := checkDesubChildren_cons_of d204_ok d202_l4_ok
private def d205 : DesubTree := (DG 3 0)
private theorem d205_ok : checkDesubTree certSigmaS10Tbl st_3600 ((A0.setP 0 2).setS 1 2) d205 = true := rfl
private def d202_l2 : List DesubTree := d205 :: d202_l3
private theorem d202_l2_ok : checkDesubChildren certSigmaS10Tbl st_3600 (A0.setP 0 2) 1 T 2 d202_l2 = true := checkDesubChildren_cons_of d205_ok d202_l3_ok
private def d206 : DesubTree := (DG 3 0)
private theorem d206_ok : checkDesubTree certSigmaS10Tbl st_3600 ((A0.setP 0 2).setS 1 1) d206 = true := rfl
private def d202_l1 : List DesubTree := d206 :: d202_l2
private theorem d202_l1_ok : checkDesubChildren certSigmaS10Tbl st_3600 (A0.setP 0 2) 1 T 1 d202_l1 = true := checkDesubChildren_cons_of d206_ok d202_l2_ok
private def d207 : DesubTree := (DG 3 0)
private theorem d207_ok : checkDesubTree certSigmaS10Tbl st_3600 ((A0.setP 0 2).setS 1 0) d207 = true := rfl
private def d202_l0 : List DesubTree := d207 :: d202_l1
private theorem d202_l0_ok : checkDesubChildren certSigmaS10Tbl st_3600 (A0.setP 0 2) 1 T 0 d202_l0 = true := checkDesubChildren_cons_of d207_ok d202_l1_ok
private def d202 : DesubTree := BS 1 d202_l0
private theorem d202_ok : checkDesubTree certSigmaS10Tbl st_3600 (A0.setP 0 2) d202 = true := checkDesubTree_branchS_of rfl d202_l0_ok
private def d201_l2 : List DesubTree := d202 :: d201_tl
private theorem d201_l2_ok : checkDesubChildren certSigmaS10Tbl st_3600 A0 0 F 2 d201_l2 = true := checkDesubChildren_cons_of d202_ok d201_tl_ok
private def d208 : DesubTree := (DR 0)
private theorem d208_ok : checkDesubTree certSigmaS10Tbl st_3600 (A0.setP 0 1) d208 = true := rfl
private def d201_l1 : List DesubTree := d208 :: d201_l2
private theorem d201_l1_ok : checkDesubChildren certSigmaS10Tbl st_3600 A0 0 F 1 d201_l1 = true := checkDesubChildren_cons_of d208_ok d201_l2_ok
private def d209 : DesubTree := (DR 0)
private theorem d209_ok : checkDesubTree certSigmaS10Tbl st_3600 (A0.setP 0 0) d209 = true := rfl
private def d201_l0 : List DesubTree := d209 :: d201_l1
private theorem d201_l0_ok : checkDesubChildren certSigmaS10Tbl st_3600 A0 0 F 0 d201_l0 = true := checkDesubChildren_cons_of d209_ok d201_l1_ok
private def d201 : DesubTree := BP 0 d201_l0
private theorem d201_ok : checkDesubTree certSigmaS10Tbl st_3600 A0 d201 = true := checkDesubTree_branchP_of rfl d201_l0_ok
private theorem st_3600_ok : ∃ st mv, certSigmaS10Tbl.get 3600 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3600) (mv := MD d201) rfl (checkSigmaMove_desub_of rfl d201_ok)

private def st_3601 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d210_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d210_tl_ok : checkDesubChildren certSigmaS10Tbl st_3601 A0 0 F 3 d210_tl = true := rfl
private def d211_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3668 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 1326 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d211_tl_ok : checkDesubChildren certSigmaS10Tbl st_3601 (A0.setP 0 2) 0 T 5 d211_tl = true := rfl
private def d212 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3666 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 3667 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d212_ok : checkDesubTree certSigmaS10Tbl st_3601 ((A0.setP 0 2).setS 0 4) d212 = true := rfl
private def d211_l4 : List DesubTree := d212 :: d211_tl
private theorem d211_l4_ok : checkDesubChildren certSigmaS10Tbl st_3601 (A0.setP 0 2) 0 T 4 d211_l4 = true := checkDesubChildren_cons_of d212_ok d211_tl_ok
private def d213 : DesubTree := (DL 0)
private theorem d213_ok : checkDesubTree certSigmaS10Tbl st_3601 ((A0.setP 0 2).setS 0 3) d213 = true := rfl
private def d211_l3 : List DesubTree := d213 :: d211_l4
private theorem d211_l3_ok : checkDesubChildren certSigmaS10Tbl st_3601 (A0.setP 0 2) 0 T 3 d211_l3 = true := checkDesubChildren_cons_of d213_ok d211_l4_ok
private def d214 : DesubTree := (DL 0)
private theorem d214_ok : checkDesubTree certSigmaS10Tbl st_3601 ((A0.setP 0 2).setS 0 2) d214 = true := rfl
private def d211_l2 : List DesubTree := d214 :: d211_l3
private theorem d211_l2_ok : checkDesubChildren certSigmaS10Tbl st_3601 (A0.setP 0 2) 0 T 2 d211_l2 = true := checkDesubChildren_cons_of d214_ok d211_l3_ok
private def d215 : DesubTree := (DL 0)
private theorem d215_ok : checkDesubTree certSigmaS10Tbl st_3601 ((A0.setP 0 2).setS 0 1) d215 = true := rfl
private def d211_l1 : List DesubTree := d215 :: d211_l2
private theorem d211_l1_ok : checkDesubChildren certSigmaS10Tbl st_3601 (A0.setP 0 2) 0 T 1 d211_l1 = true := checkDesubChildren_cons_of d215_ok d211_l2_ok
private def d216 : DesubTree := (DL 1)
private theorem d216_ok : checkDesubTree certSigmaS10Tbl st_3601 ((A0.setP 0 2).setS 0 0) d216 = true := rfl
private def d211_l0 : List DesubTree := d216 :: d211_l1
private theorem d211_l0_ok : checkDesubChildren certSigmaS10Tbl st_3601 (A0.setP 0 2) 0 T 0 d211_l0 = true := checkDesubChildren_cons_of d216_ok d211_l1_ok
private def d211 : DesubTree := BS 0 d211_l0
private theorem d211_ok : checkDesubTree certSigmaS10Tbl st_3601 (A0.setP 0 2) d211 = true := checkDesubTree_branchS_of rfl d211_l0_ok
private def d210_l2 : List DesubTree := d211 :: d210_tl
private theorem d210_l2_ok : checkDesubChildren certSigmaS10Tbl st_3601 A0 0 F 2 d210_l2 = true := checkDesubChildren_cons_of d211_ok d210_tl_ok
private def d217 : DesubTree := (DR 0)
private theorem d217_ok : checkDesubTree certSigmaS10Tbl st_3601 (A0.setP 0 1) d217 = true := rfl
private def d210_l1 : List DesubTree := d217 :: d210_l2
private theorem d210_l1_ok : checkDesubChildren certSigmaS10Tbl st_3601 A0 0 F 1 d210_l1 = true := checkDesubChildren_cons_of d217_ok d210_l2_ok
private def d218 : DesubTree := (DR 0)
private theorem d218_ok : checkDesubTree certSigmaS10Tbl st_3601 (A0.setP 0 0) d218 = true := rfl
private def d210_l0 : List DesubTree := d218 :: d210_l1
private theorem d210_l0_ok : checkDesubChildren certSigmaS10Tbl st_3601 A0 0 F 0 d210_l0 = true := checkDesubChildren_cons_of d218_ok d210_l1_ok
private def d210 : DesubTree := BP 0 d210_l0
private theorem d210_ok : checkDesubTree certSigmaS10Tbl st_3601 A0 d210 = true := checkDesubTree_branchP_of rfl d210_l0_ok
private theorem st_3601_ok : ∃ st mv, certSigmaS10Tbl.get 3601 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3601) (mv := MD d210) rfl (checkSigmaMove_desub_of rfl d210_ok)

private def st_3602 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d219_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d219_tl_ok : checkDesubChildren certSigmaS10Tbl st_3602 A0 0 F 3 d219_tl = true := rfl
private def d220_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3673 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 3674 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d220_tl_ok : checkDesubChildren certSigmaS10Tbl st_3602 (A0.setP 0 2) 0 T 5 d220_tl = true := rfl
private def d221 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3671 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 3672 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d221_ok : checkDesubTree certSigmaS10Tbl st_3602 ((A0.setP 0 2).setS 0 4) d221 = true := rfl
private def d220_l4 : List DesubTree := d221 :: d220_tl
private theorem d220_l4_ok : checkDesubChildren certSigmaS10Tbl st_3602 (A0.setP 0 2) 0 T 4 d220_l4 = true := checkDesubChildren_cons_of d221_ok d220_tl_ok
private def d222 : DesubTree := (DL 0)
private theorem d222_ok : checkDesubTree certSigmaS10Tbl st_3602 ((A0.setP 0 2).setS 0 3) d222 = true := rfl
private def d220_l3 : List DesubTree := d222 :: d220_l4
private theorem d220_l3_ok : checkDesubChildren certSigmaS10Tbl st_3602 (A0.setP 0 2) 0 T 3 d220_l3 = true := checkDesubChildren_cons_of d222_ok d220_l4_ok
private def d223 : DesubTree := (DL 0)
private theorem d223_ok : checkDesubTree certSigmaS10Tbl st_3602 ((A0.setP 0 2).setS 0 2) d223 = true := rfl
private def d220_l2 : List DesubTree := d223 :: d220_l3
private theorem d220_l2_ok : checkDesubChildren certSigmaS10Tbl st_3602 (A0.setP 0 2) 0 T 2 d220_l2 = true := checkDesubChildren_cons_of d223_ok d220_l3_ok
private def d224 : DesubTree := (DL 0)
private theorem d224_ok : checkDesubTree certSigmaS10Tbl st_3602 ((A0.setP 0 2).setS 0 1) d224 = true := rfl
private def d220_l1 : List DesubTree := d224 :: d220_l2
private theorem d220_l1_ok : checkDesubChildren certSigmaS10Tbl st_3602 (A0.setP 0 2) 0 T 1 d220_l1 = true := checkDesubChildren_cons_of d224_ok d220_l2_ok
private def d225 : DesubTree := (DL 0)
private theorem d225_ok : checkDesubTree certSigmaS10Tbl st_3602 ((A0.setP 0 2).setS 0 0) d225 = true := rfl
private def d220_l0 : List DesubTree := d225 :: d220_l1
private theorem d220_l0_ok : checkDesubChildren certSigmaS10Tbl st_3602 (A0.setP 0 2) 0 T 0 d220_l0 = true := checkDesubChildren_cons_of d225_ok d220_l1_ok
private def d220 : DesubTree := BS 0 d220_l0
private theorem d220_ok : checkDesubTree certSigmaS10Tbl st_3602 (A0.setP 0 2) d220 = true := checkDesubTree_branchS_of rfl d220_l0_ok
private def d219_l2 : List DesubTree := d220 :: d219_tl
private theorem d219_l2_ok : checkDesubChildren certSigmaS10Tbl st_3602 A0 0 F 2 d219_l2 = true := checkDesubChildren_cons_of d220_ok d219_tl_ok
private def d226 : DesubTree := (DR 0)
private theorem d226_ok : checkDesubTree certSigmaS10Tbl st_3602 (A0.setP 0 1) d226 = true := rfl
private def d219_l1 : List DesubTree := d226 :: d219_l2
private theorem d219_l1_ok : checkDesubChildren certSigmaS10Tbl st_3602 A0 0 F 1 d219_l1 = true := checkDesubChildren_cons_of d226_ok d219_l2_ok
private def d227 : DesubTree := (DR 0)
private theorem d227_ok : checkDesubTree certSigmaS10Tbl st_3602 (A0.setP 0 0) d227 = true := rfl
private def d219_l0 : List DesubTree := d227 :: d219_l1
private theorem d219_l0_ok : checkDesubChildren certSigmaS10Tbl st_3602 A0 0 F 0 d219_l0 = true := checkDesubChildren_cons_of d227_ok d219_l1_ok
private def d219 : DesubTree := BP 0 d219_l0
private theorem d219_ok : checkDesubTree certSigmaS10Tbl st_3602 A0 d219 = true := checkDesubTree_branchP_of rfl d219_l0_ok
private theorem st_3602_ok : ∃ st mv, certSigmaS10Tbl.get 3602 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3602) (mv := MD d219) rfl (checkSigmaMove_desub_of rfl d219_ok)

private def sl6 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3675 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2341 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 3603 sl6 = true := rfl

private def st_3604 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d228_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d228_tl_ok : checkDesubChildren certSigmaS10Tbl st_3604 A0 0 F 3 d228_tl = true := rfl
private def d229_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3678 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3680 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d229_tl_ok : checkDesubChildren certSigmaS10Tbl st_3604 (A0.setP 0 2) 1 T 5 d229_tl = true := rfl
private def d230 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3677 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3679 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d230_ok : checkDesubTree certSigmaS10Tbl st_3604 ((A0.setP 0 2).setS 1 4) d230 = true := rfl
private def d229_l4 : List DesubTree := d230 :: d229_tl
private theorem d229_l4_ok : checkDesubChildren certSigmaS10Tbl st_3604 (A0.setP 0 2) 1 T 4 d229_l4 = true := checkDesubChildren_cons_of d230_ok d229_tl_ok
private def d231 : DesubTree := (DG 3 0)
private theorem d231_ok : checkDesubTree certSigmaS10Tbl st_3604 ((A0.setP 0 2).setS 1 3) d231 = true := rfl
private def d229_l3 : List DesubTree := d231 :: d229_l4
private theorem d229_l3_ok : checkDesubChildren certSigmaS10Tbl st_3604 (A0.setP 0 2) 1 T 3 d229_l3 = true := checkDesubChildren_cons_of d231_ok d229_l4_ok
private def d232 : DesubTree := (DG 3 0)
private theorem d232_ok : checkDesubTree certSigmaS10Tbl st_3604 ((A0.setP 0 2).setS 1 2) d232 = true := rfl
private def d229_l2 : List DesubTree := d232 :: d229_l3
private theorem d229_l2_ok : checkDesubChildren certSigmaS10Tbl st_3604 (A0.setP 0 2) 1 T 2 d229_l2 = true := checkDesubChildren_cons_of d232_ok d229_l3_ok
private def d233 : DesubTree := (DG 3 0)
private theorem d233_ok : checkDesubTree certSigmaS10Tbl st_3604 ((A0.setP 0 2).setS 1 1) d233 = true := rfl
private def d229_l1 : List DesubTree := d233 :: d229_l2
private theorem d229_l1_ok : checkDesubChildren certSigmaS10Tbl st_3604 (A0.setP 0 2) 1 T 1 d229_l1 = true := checkDesubChildren_cons_of d233_ok d229_l2_ok
private def d234 : DesubTree := (DG 3 0)
private theorem d234_ok : checkDesubTree certSigmaS10Tbl st_3604 ((A0.setP 0 2).setS 1 0) d234 = true := rfl
private def d229_l0 : List DesubTree := d234 :: d229_l1
private theorem d229_l0_ok : checkDesubChildren certSigmaS10Tbl st_3604 (A0.setP 0 2) 1 T 0 d229_l0 = true := checkDesubChildren_cons_of d234_ok d229_l1_ok
private def d229 : DesubTree := BS 1 d229_l0
private theorem d229_ok : checkDesubTree certSigmaS10Tbl st_3604 (A0.setP 0 2) d229 = true := checkDesubTree_branchS_of rfl d229_l0_ok
private def d228_l2 : List DesubTree := d229 :: d228_tl
private theorem d228_l2_ok : checkDesubChildren certSigmaS10Tbl st_3604 A0 0 F 2 d228_l2 = true := checkDesubChildren_cons_of d229_ok d228_tl_ok
private def d235 : DesubTree := (DR 0)
private theorem d235_ok : checkDesubTree certSigmaS10Tbl st_3604 (A0.setP 0 1) d235 = true := rfl
private def d228_l1 : List DesubTree := d235 :: d228_l2
private theorem d228_l1_ok : checkDesubChildren certSigmaS10Tbl st_3604 A0 0 F 1 d228_l1 = true := checkDesubChildren_cons_of d235_ok d228_l2_ok
private def d236 : DesubTree := (DR 0)
private theorem d236_ok : checkDesubTree certSigmaS10Tbl st_3604 (A0.setP 0 0) d236 = true := rfl
private def d228_l0 : List DesubTree := d236 :: d228_l1
private theorem d228_l0_ok : checkDesubChildren certSigmaS10Tbl st_3604 A0 0 F 0 d228_l0 = true := checkDesubChildren_cons_of d236_ok d228_l1_ok
private def d228 : DesubTree := BP 0 d228_l0
private theorem d228_ok : checkDesubTree certSigmaS10Tbl st_3604 A0 d228 = true := checkDesubTree_branchP_of rfl d228_l0_ok
private theorem st_3604_ok : ∃ st mv, certSigmaS10Tbl.get 3604 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3604) (mv := MD d228) rfl (checkSigmaMove_desub_of rfl d228_ok)

private def sl7 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3681 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3682 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 3605 sl7 = true := rfl

private def st_3606 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d237_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d237_tl_ok : checkDesubChildren certSigmaS10Tbl st_3606 A0 0 T 7 d237_tl = true := rfl
private def d238_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d238_tl_ok : checkDesubChildren certSigmaS10Tbl st_3606 (A0.setS 0 6) 1 F 5 d238_tl = true := rfl
private def d239_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 774 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d239_tl_ok : checkDesubChildren certSigmaS10Tbl st_3606 ((A0.setS 0 6).setP 1 4) 2 T 0 d239_tl = true := rfl
private def d239 : DesubTree := BS 2 d239_tl
private theorem d239_ok : checkDesubTree certSigmaS10Tbl st_3606 ((A0.setS 0 6).setP 1 4) d239 = true := checkDesubTree_branchS_of rfl d239_tl_ok
private def d238_l4 : List DesubTree := d239 :: d238_tl
private theorem d238_l4_ok : checkDesubChildren certSigmaS10Tbl st_3606 (A0.setS 0 6) 1 F 4 d238_l4 = true := checkDesubChildren_cons_of d239_ok d238_tl_ok
private def d240 : DesubTree := (DG 2 1)
private theorem d240_ok : checkDesubTree certSigmaS10Tbl st_3606 ((A0.setS 0 6).setP 1 3) d240 = true := rfl
private def d238_l3 : List DesubTree := d240 :: d238_l4
private theorem d238_l3_ok : checkDesubChildren certSigmaS10Tbl st_3606 (A0.setS 0 6) 1 F 3 d238_l3 = true := checkDesubChildren_cons_of d240_ok d238_l4_ok
private def d241 : DesubTree := (DG 2 1)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl st_3606 ((A0.setS 0 6).setP 1 2) d241 = true := rfl
private def d238_l2 : List DesubTree := d241 :: d238_l3
private theorem d238_l2_ok : checkDesubChildren certSigmaS10Tbl st_3606 (A0.setS 0 6) 1 F 2 d238_l2 = true := checkDesubChildren_cons_of d241_ok d238_l3_ok
private def d242 : DesubTree := (DG 2 1)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl st_3606 ((A0.setS 0 6).setP 1 1) d242 = true := rfl
private def d238_l1 : List DesubTree := d242 :: d238_l2
private theorem d238_l1_ok : checkDesubChildren certSigmaS10Tbl st_3606 (A0.setS 0 6) 1 F 1 d238_l1 = true := checkDesubChildren_cons_of d242_ok d238_l2_ok
private def d243 : DesubTree := (DG 2 1)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl st_3606 ((A0.setS 0 6).setP 1 0) d243 = true := rfl
private def d238_l0 : List DesubTree := d243 :: d238_l1
private theorem d238_l0_ok : checkDesubChildren certSigmaS10Tbl st_3606 (A0.setS 0 6) 1 F 0 d238_l0 = true := checkDesubChildren_cons_of d243_ok d238_l1_ok
private def d238 : DesubTree := BP 1 d238_l0
private theorem d238_ok : checkDesubTree certSigmaS10Tbl st_3606 (A0.setS 0 6) d238 = true := checkDesubTree_branchP_of rfl d238_l0_ok
private def d237_l6 : List DesubTree := d238 :: d237_tl
private theorem d237_l6_ok : checkDesubChildren certSigmaS10Tbl st_3606 A0 0 T 6 d237_l6 = true := checkDesubChildren_cons_of d238_ok d237_tl_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl st_3606 (A0.setS 0 5) d244 = true := rfl
private def d237_l5 : List DesubTree := d244 :: d237_l6
private theorem d237_l5_ok : checkDesubChildren certSigmaS10Tbl st_3606 A0 0 T 5 d237_l5 = true := checkDesubChildren_cons_of d244_ok d237_l6_ok
private def d245 : DesubTree := (DL 0)
private theorem d245_ok : checkDesubTree certSigmaS10Tbl st_3606 (A0.setS 0 4) d245 = true := rfl
private def d237_l4 : List DesubTree := d245 :: d237_l5
private theorem d237_l4_ok : checkDesubChildren certSigmaS10Tbl st_3606 A0 0 T 4 d237_l4 = true := checkDesubChildren_cons_of d245_ok d237_l5_ok
private def d246 : DesubTree := (DL 0)
private theorem d246_ok : checkDesubTree certSigmaS10Tbl st_3606 (A0.setS 0 3) d246 = true := rfl
private def d237_l3 : List DesubTree := d246 :: d237_l4
private theorem d237_l3_ok : checkDesubChildren certSigmaS10Tbl st_3606 A0 0 T 3 d237_l3 = true := checkDesubChildren_cons_of d246_ok d237_l4_ok
private def d247 : DesubTree := (DL 0)
private theorem d247_ok : checkDesubTree certSigmaS10Tbl st_3606 (A0.setS 0 2) d247 = true := rfl
private def d237_l2 : List DesubTree := d247 :: d237_l3
private theorem d237_l2_ok : checkDesubChildren certSigmaS10Tbl st_3606 A0 0 T 2 d237_l2 = true := checkDesubChildren_cons_of d247_ok d237_l3_ok
private def d248 : DesubTree := (DL 0)
private theorem d248_ok : checkDesubTree certSigmaS10Tbl st_3606 (A0.setS 0 1) d248 = true := rfl
private def d237_l1 : List DesubTree := d248 :: d237_l2
private theorem d237_l1_ok : checkDesubChildren certSigmaS10Tbl st_3606 A0 0 T 1 d237_l1 = true := checkDesubChildren_cons_of d248_ok d237_l2_ok
private def d249 : DesubTree := (DL 0)
private theorem d249_ok : checkDesubTree certSigmaS10Tbl st_3606 (A0.setS 0 0) d249 = true := rfl
private def d237_l0 : List DesubTree := d249 :: d237_l1
private theorem d237_l0_ok : checkDesubChildren certSigmaS10Tbl st_3606 A0 0 T 0 d237_l0 = true := checkDesubChildren_cons_of d249_ok d237_l1_ok
private def d237 : DesubTree := BS 0 d237_l0
private theorem d237_ok : checkDesubTree certSigmaS10Tbl st_3606 A0 d237 = true := checkDesubTree_branchS_of rfl d237_l0_ok
private theorem st_3606_ok : ∃ st mv, certSigmaS10Tbl.get 3606 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3606) (mv := MD d237) rfl (checkSigmaMove_desub_of rfl d237_ok)

private def st_3607 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d250_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3747 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d250_tl_ok : checkDesubChildren certSigmaS10Tbl st_3607 A0 0 T 0 d250_tl = true := rfl
private def d250 : DesubTree := BS 0 d250_tl
private theorem d250_ok : checkDesubTree certSigmaS10Tbl st_3607 A0 d250 = true := checkDesubTree_branchS_of rfl d250_tl_ok
private theorem st_3607_ok : ∃ st mv, certSigmaS10Tbl.get 3607 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3607) (mv := MD d250) rfl (checkSigmaMove_desub_of rfl d250_ok)

private def st_3608 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d251_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3755 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d251_tl_ok : checkDesubChildren certSigmaS10Tbl st_3608 A0 0 T 0 d251_tl = true := rfl
private def d251 : DesubTree := BS 0 d251_tl
private theorem d251_ok : checkDesubTree certSigmaS10Tbl st_3608 A0 d251 = true := checkDesubTree_branchS_of rfl d251_tl_ok
private theorem st_3608_ok : ∃ st mv, certSigmaS10Tbl.get 3608 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3608) (mv := MD d251) rfl (checkSigmaMove_desub_of rfl d251_ok)

private def st_3609 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d252_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1466 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d252_tl_ok : checkDesubChildren certSigmaS10Tbl st_3609 A0 0 T 0 d252_tl = true := rfl
private def d252 : DesubTree := BS 0 d252_tl
private theorem d252_ok : checkDesubTree certSigmaS10Tbl st_3609 A0 d252 = true := checkDesubTree_branchS_of rfl d252_tl_ok
private theorem st_3609_ok : ∃ st mv, certSigmaS10Tbl.get 3609 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3609) (mv := MD d252) rfl (checkSigmaMove_desub_of rfl d252_ok)

private def st_3610 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T]] [] [T])] 7)
private def d253_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d253_tl_ok : checkDesubChildren certSigmaS10Tbl st_3610 A0 0 F 3 d253_tl = true := rfl
private def d254_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d254_tl_ok : checkDesubChildren certSigmaS10Tbl st_3610 (A0.setP 0 2) 1 T 8 d254_tl = true := rfl
private def d255_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d255_tl_ok : checkDesubChildren certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 7) 2 F 3 d255_tl = true := rfl
private def d256_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 766 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d256_tl_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d256_tl = true := rfl
private def d257 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 762 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DG 3 0),(DN (SW 764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d257_ok : checkDesubTree certSigmaS10Tbl st_3610 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d257 = true := rfl
private def d256_l4 : List DesubTree := d257 :: d256_tl
private theorem d256_l4_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d256_l4 = true := checkDesubChildren_cons_of d257_ok d256_tl_ok
private def d258 : DesubTree := (DL 0)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl st_3610 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d258 = true := rfl
private def d256_l3 : List DesubTree := d258 :: d256_l4
private theorem d256_l3_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d256_l3 = true := checkDesubChildren_cons_of d258_ok d256_l4_ok
private def d259 : DesubTree := (DL 0)
private theorem d259_ok : checkDesubTree certSigmaS10Tbl st_3610 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d259 = true := rfl
private def d256_l2 : List DesubTree := d259 :: d256_l3
private theorem d256_l2_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d256_l2 = true := checkDesubChildren_cons_of d259_ok d256_l3_ok
private def d260 : DesubTree := (DL 0)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl st_3610 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d260 = true := rfl
private def d256_l1 : List DesubTree := d260 :: d256_l2
private theorem d256_l1_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d256_l1 = true := checkDesubChildren_cons_of d260_ok d256_l2_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl st_3610 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d261 = true := rfl
private def d256_l0 : List DesubTree := d261 :: d256_l1
private theorem d256_l0_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d256_l0 = true := checkDesubChildren_cons_of d261_ok d256_l1_ok
private def d256 : DesubTree := BS 0 d256_l0
private theorem d256_ok : checkDesubTree certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 7).setP 2 2) d256 = true := checkDesubTree_branchS_of rfl d256_l0_ok
private def d255_l2 : List DesubTree := d256 :: d255_tl
private theorem d255_l2_ok : checkDesubChildren certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 7) 2 F 2 d255_l2 = true := checkDesubChildren_cons_of d256_ok d255_tl_ok
private def d262 : DesubTree := (DG 6 1)
private theorem d262_ok : checkDesubTree certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 7).setP 2 1) d262 = true := rfl
private def d255_l1 : List DesubTree := d262 :: d255_l2
private theorem d255_l1_ok : checkDesubChildren certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 7) 2 F 1 d255_l1 = true := checkDesubChildren_cons_of d262_ok d255_l2_ok
private def d263 : DesubTree := (DG 6 1)
private theorem d263_ok : checkDesubTree certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 7).setP 2 0) d263 = true := rfl
private def d255_l0 : List DesubTree := d263 :: d255_l1
private theorem d255_l0_ok : checkDesubChildren certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 7) 2 F 0 d255_l0 = true := checkDesubChildren_cons_of d263_ok d255_l1_ok
private def d255 : DesubTree := BP 2 d255_l0
private theorem d255_ok : checkDesubTree certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 7) d255 = true := checkDesubTree_branchP_of rfl d255_l0_ok
private def d254_l7 : List DesubTree := d255 :: d254_tl
private theorem d254_l7_ok : checkDesubChildren certSigmaS10Tbl st_3610 (A0.setP 0 2) 1 T 7 d254_l7 = true := checkDesubChildren_cons_of d255_ok d254_tl_ok
private def d264 : DesubTree := (DG 2 0)
private theorem d264_ok : checkDesubTree certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 6) d264 = true := rfl
private def d254_l6 : List DesubTree := d264 :: d254_l7
private theorem d254_l6_ok : checkDesubChildren certSigmaS10Tbl st_3610 (A0.setP 0 2) 1 T 6 d254_l6 = true := checkDesubChildren_cons_of d264_ok d254_l7_ok
private def d265 : DesubTree := (DG 2 0)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 5) d265 = true := rfl
private def d254_l5 : List DesubTree := d265 :: d254_l6
private theorem d254_l5_ok : checkDesubChildren certSigmaS10Tbl st_3610 (A0.setP 0 2) 1 T 5 d254_l5 = true := checkDesubChildren_cons_of d265_ok d254_l6_ok
private def d266_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d266_tl_ok : checkDesubChildren certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 4) 2 F 3 d266_tl = true := rfl
private def d267_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 765 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 767 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d267_tl_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d267_tl = true := rfl
private def d268 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DN (SW 763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d268_ok : checkDesubTree certSigmaS10Tbl st_3610 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d268 = true := rfl
private def d267_l4 : List DesubTree := d268 :: d267_tl
private theorem d267_l4_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d267_l4 = true := checkDesubChildren_cons_of d268_ok d267_tl_ok
private def d269 : DesubTree := (DL 0)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl st_3610 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d269 = true := rfl
private def d267_l3 : List DesubTree := d269 :: d267_l4
private theorem d267_l3_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d267_l3 = true := checkDesubChildren_cons_of d269_ok d267_l4_ok
private def d270 : DesubTree := (DL 0)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl st_3610 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d270 = true := rfl
private def d267_l2 : List DesubTree := d270 :: d267_l3
private theorem d267_l2_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d267_l2 = true := checkDesubChildren_cons_of d270_ok d267_l3_ok
private def d271 : DesubTree := (DL 0)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl st_3610 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d271 = true := rfl
private def d267_l1 : List DesubTree := d271 :: d267_l2
private theorem d267_l1_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d267_l1 = true := checkDesubChildren_cons_of d271_ok d267_l2_ok
private def d272 : DesubTree := (DL 0)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl st_3610 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d272 = true := rfl
private def d267_l0 : List DesubTree := d272 :: d267_l1
private theorem d267_l0_ok : checkDesubChildren certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d267_l0 = true := checkDesubChildren_cons_of d272_ok d267_l1_ok
private def d267 : DesubTree := BS 0 d267_l0
private theorem d267_ok : checkDesubTree certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 4).setP 2 2) d267 = true := checkDesubTree_branchS_of rfl d267_l0_ok
private def d266_l2 : List DesubTree := d267 :: d266_tl
private theorem d266_l2_ok : checkDesubChildren certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 4) 2 F 2 d266_l2 = true := checkDesubChildren_cons_of d267_ok d266_tl_ok
private def d273 : DesubTree := (DG 6 1)
private theorem d273_ok : checkDesubTree certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 4).setP 2 1) d273 = true := rfl
private def d266_l1 : List DesubTree := d273 :: d266_l2
private theorem d266_l1_ok : checkDesubChildren certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 4) 2 F 1 d266_l1 = true := checkDesubChildren_cons_of d273_ok d266_l2_ok
private def d274 : DesubTree := (DG 6 1)
private theorem d274_ok : checkDesubTree certSigmaS10Tbl st_3610 (((A0.setP 0 2).setS 1 4).setP 2 0) d274 = true := rfl
private def d266_l0 : List DesubTree := d274 :: d266_l1
private theorem d266_l0_ok : checkDesubChildren certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 4) 2 F 0 d266_l0 = true := checkDesubChildren_cons_of d274_ok d266_l1_ok
private def d266 : DesubTree := BP 2 d266_l0
private theorem d266_ok : checkDesubTree certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 4) d266 = true := checkDesubTree_branchP_of rfl d266_l0_ok
private def d254_l4 : List DesubTree := d266 :: d254_l5
private theorem d254_l4_ok : checkDesubChildren certSigmaS10Tbl st_3610 (A0.setP 0 2) 1 T 4 d254_l4 = true := checkDesubChildren_cons_of d266_ok d254_l5_ok
private def d275 : DesubTree := (DG 2 0)
private theorem d275_ok : checkDesubTree certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 3) d275 = true := rfl
private def d254_l3 : List DesubTree := d275 :: d254_l4
private theorem d254_l3_ok : checkDesubChildren certSigmaS10Tbl st_3610 (A0.setP 0 2) 1 T 3 d254_l3 = true := checkDesubChildren_cons_of d275_ok d254_l4_ok
private def d276 : DesubTree := (DG 2 0)
private theorem d276_ok : checkDesubTree certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 2) d276 = true := rfl
private def d254_l2 : List DesubTree := d276 :: d254_l3
private theorem d254_l2_ok : checkDesubChildren certSigmaS10Tbl st_3610 (A0.setP 0 2) 1 T 2 d254_l2 = true := checkDesubChildren_cons_of d276_ok d254_l3_ok
private def d277 : DesubTree := (DG 2 0)
private theorem d277_ok : checkDesubTree certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 1) d277 = true := rfl
private def d254_l1 : List DesubTree := d277 :: d254_l2
private theorem d254_l1_ok : checkDesubChildren certSigmaS10Tbl st_3610 (A0.setP 0 2) 1 T 1 d254_l1 = true := checkDesubChildren_cons_of d277_ok d254_l2_ok
private def d278 : DesubTree := (DG 2 0)
private theorem d278_ok : checkDesubTree certSigmaS10Tbl st_3610 ((A0.setP 0 2).setS 1 0) d278 = true := rfl
private def d254_l0 : List DesubTree := d278 :: d254_l1
private theorem d254_l0_ok : checkDesubChildren certSigmaS10Tbl st_3610 (A0.setP 0 2) 1 T 0 d254_l0 = true := checkDesubChildren_cons_of d278_ok d254_l1_ok
private def d254 : DesubTree := BS 1 d254_l0
private theorem d254_ok : checkDesubTree certSigmaS10Tbl st_3610 (A0.setP 0 2) d254 = true := checkDesubTree_branchS_of rfl d254_l0_ok
private def d253_l2 : List DesubTree := d254 :: d253_tl
private theorem d253_l2_ok : checkDesubChildren certSigmaS10Tbl st_3610 A0 0 F 2 d253_l2 = true := checkDesubChildren_cons_of d254_ok d253_tl_ok
private def d279 : DesubTree := (DR 0)
private theorem d279_ok : checkDesubTree certSigmaS10Tbl st_3610 (A0.setP 0 1) d279 = true := rfl
private def d253_l1 : List DesubTree := d279 :: d253_l2
private theorem d253_l1_ok : checkDesubChildren certSigmaS10Tbl st_3610 A0 0 F 1 d253_l1 = true := checkDesubChildren_cons_of d279_ok d253_l2_ok
private def d280 : DesubTree := (DR 0)
private theorem d280_ok : checkDesubTree certSigmaS10Tbl st_3610 (A0.setP 0 0) d280 = true := rfl
private def d253_l0 : List DesubTree := d280 :: d253_l1
private theorem d253_l0_ok : checkDesubChildren certSigmaS10Tbl st_3610 A0 0 F 0 d253_l0 = true := checkDesubChildren_cons_of d280_ok d253_l1_ok
private def d253 : DesubTree := BP 0 d253_l0
private theorem d253_ok : checkDesubTree certSigmaS10Tbl st_3610 A0 d253 = true := checkDesubTree_branchP_of rfl d253_l0_ok
private theorem st_3610_ok : ∃ st mv, certSigmaS10Tbl.get 3610 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3610) (mv := MD d253) rfl (checkSigmaMove_desub_of rfl d253_ok)

private def st_3611 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d281_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d281_tl_ok : checkDesubChildren certSigmaS10Tbl st_3611 A0 0 F 3 d281_tl = true := rfl
private def d282_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3651 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 3652 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d282_tl_ok : checkDesubChildren certSigmaS10Tbl st_3611 (A0.setP 0 2) 0 T 5 d282_tl = true := rfl
private def d283 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3649 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 3650 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d283_ok : checkDesubTree certSigmaS10Tbl st_3611 ((A0.setP 0 2).setS 0 4) d283 = true := rfl
private def d282_l4 : List DesubTree := d283 :: d282_tl
private theorem d282_l4_ok : checkDesubChildren certSigmaS10Tbl st_3611 (A0.setP 0 2) 0 T 4 d282_l4 = true := checkDesubChildren_cons_of d283_ok d282_tl_ok
private def d284 : DesubTree := (DL 0)
private theorem d284_ok : checkDesubTree certSigmaS10Tbl st_3611 ((A0.setP 0 2).setS 0 3) d284 = true := rfl
private def d282_l3 : List DesubTree := d284 :: d282_l4
private theorem d282_l3_ok : checkDesubChildren certSigmaS10Tbl st_3611 (A0.setP 0 2) 0 T 3 d282_l3 = true := checkDesubChildren_cons_of d284_ok d282_l4_ok
private def d285 : DesubTree := (DL 0)
private theorem d285_ok : checkDesubTree certSigmaS10Tbl st_3611 ((A0.setP 0 2).setS 0 2) d285 = true := rfl
private def d282_l2 : List DesubTree := d285 :: d282_l3
private theorem d282_l2_ok : checkDesubChildren certSigmaS10Tbl st_3611 (A0.setP 0 2) 0 T 2 d282_l2 = true := checkDesubChildren_cons_of d285_ok d282_l3_ok
private def d286 : DesubTree := (DL 0)
private theorem d286_ok : checkDesubTree certSigmaS10Tbl st_3611 ((A0.setP 0 2).setS 0 1) d286 = true := rfl
private def d282_l1 : List DesubTree := d286 :: d282_l2
private theorem d282_l1_ok : checkDesubChildren certSigmaS10Tbl st_3611 (A0.setP 0 2) 0 T 1 d282_l1 = true := checkDesubChildren_cons_of d286_ok d282_l2_ok
private def d287 : DesubTree := (DL 0)
private theorem d287_ok : checkDesubTree certSigmaS10Tbl st_3611 ((A0.setP 0 2).setS 0 0) d287 = true := rfl
private def d282_l0 : List DesubTree := d287 :: d282_l1
private theorem d282_l0_ok : checkDesubChildren certSigmaS10Tbl st_3611 (A0.setP 0 2) 0 T 0 d282_l0 = true := checkDesubChildren_cons_of d287_ok d282_l1_ok
private def d282 : DesubTree := BS 0 d282_l0
private theorem d282_ok : checkDesubTree certSigmaS10Tbl st_3611 (A0.setP 0 2) d282 = true := checkDesubTree_branchS_of rfl d282_l0_ok
private def d281_l2 : List DesubTree := d282 :: d281_tl
private theorem d281_l2_ok : checkDesubChildren certSigmaS10Tbl st_3611 A0 0 F 2 d281_l2 = true := checkDesubChildren_cons_of d282_ok d281_tl_ok
private def d288 : DesubTree := (DR 0)
private theorem d288_ok : checkDesubTree certSigmaS10Tbl st_3611 (A0.setP 0 1) d288 = true := rfl
private def d281_l1 : List DesubTree := d288 :: d281_l2
private theorem d281_l1_ok : checkDesubChildren certSigmaS10Tbl st_3611 A0 0 F 1 d281_l1 = true := checkDesubChildren_cons_of d288_ok d281_l2_ok
private def d289 : DesubTree := (DR 0)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl st_3611 (A0.setP 0 0) d289 = true := rfl
private def d281_l0 : List DesubTree := d289 :: d281_l1
private theorem d281_l0_ok : checkDesubChildren certSigmaS10Tbl st_3611 A0 0 F 0 d281_l0 = true := checkDesubChildren_cons_of d289_ok d281_l1_ok
private def d281 : DesubTree := BP 0 d281_l0
private theorem d281_ok : checkDesubTree certSigmaS10Tbl st_3611 A0 d281 = true := checkDesubTree_branchP_of rfl d281_l0_ok
private theorem st_3611_ok : ∃ st mv, certSigmaS10Tbl.get 3611 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3611) (mv := MD d281) rfl (checkSigmaMove_desub_of rfl d281_ok)

private def st_3612 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d290_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d290_tl_ok : checkDesubChildren certSigmaS10Tbl st_3612 A0 0 F 3 d290_tl = true := rfl
private def d291_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 770 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 772 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d291_tl_ok : checkDesubChildren certSigmaS10Tbl st_3612 (A0.setP 0 2) 1 T 5 d291_tl = true := rfl
private def d292 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 769 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 771 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d292_ok : checkDesubTree certSigmaS10Tbl st_3612 ((A0.setP 0 2).setS 1 4) d292 = true := rfl
private def d291_l4 : List DesubTree := d292 :: d291_tl
private theorem d291_l4_ok : checkDesubChildren certSigmaS10Tbl st_3612 (A0.setP 0 2) 1 T 4 d291_l4 = true := checkDesubChildren_cons_of d292_ok d291_tl_ok
private def d293 : DesubTree := (DG 3 0)
private theorem d293_ok : checkDesubTree certSigmaS10Tbl st_3612 ((A0.setP 0 2).setS 1 3) d293 = true := rfl
private def d291_l3 : List DesubTree := d293 :: d291_l4
private theorem d291_l3_ok : checkDesubChildren certSigmaS10Tbl st_3612 (A0.setP 0 2) 1 T 3 d291_l3 = true := checkDesubChildren_cons_of d293_ok d291_l4_ok
private def d294 : DesubTree := (DG 3 0)
private theorem d294_ok : checkDesubTree certSigmaS10Tbl st_3612 ((A0.setP 0 2).setS 1 2) d294 = true := rfl
private def d291_l2 : List DesubTree := d294 :: d291_l3
private theorem d291_l2_ok : checkDesubChildren certSigmaS10Tbl st_3612 (A0.setP 0 2) 1 T 2 d291_l2 = true := checkDesubChildren_cons_of d294_ok d291_l3_ok
private def d295 : DesubTree := (DG 3 0)
private theorem d295_ok : checkDesubTree certSigmaS10Tbl st_3612 ((A0.setP 0 2).setS 1 1) d295 = true := rfl
private def d291_l1 : List DesubTree := d295 :: d291_l2
private theorem d291_l1_ok : checkDesubChildren certSigmaS10Tbl st_3612 (A0.setP 0 2) 1 T 1 d291_l1 = true := checkDesubChildren_cons_of d295_ok d291_l2_ok
private def d296 : DesubTree := (DG 3 0)
private theorem d296_ok : checkDesubTree certSigmaS10Tbl st_3612 ((A0.setP 0 2).setS 1 0) d296 = true := rfl
private def d291_l0 : List DesubTree := d296 :: d291_l1
private theorem d291_l0_ok : checkDesubChildren certSigmaS10Tbl st_3612 (A0.setP 0 2) 1 T 0 d291_l0 = true := checkDesubChildren_cons_of d296_ok d291_l1_ok
private def d291 : DesubTree := BS 1 d291_l0
private theorem d291_ok : checkDesubTree certSigmaS10Tbl st_3612 (A0.setP 0 2) d291 = true := checkDesubTree_branchS_of rfl d291_l0_ok
private def d290_l2 : List DesubTree := d291 :: d290_tl
private theorem d290_l2_ok : checkDesubChildren certSigmaS10Tbl st_3612 A0 0 F 2 d290_l2 = true := checkDesubChildren_cons_of d291_ok d290_tl_ok
private def d297 : DesubTree := (DR 0)
private theorem d297_ok : checkDesubTree certSigmaS10Tbl st_3612 (A0.setP 0 1) d297 = true := rfl
private def d290_l1 : List DesubTree := d297 :: d290_l2
private theorem d290_l1_ok : checkDesubChildren certSigmaS10Tbl st_3612 A0 0 F 1 d290_l1 = true := checkDesubChildren_cons_of d297_ok d290_l2_ok
private def d298 : DesubTree := (DR 0)
private theorem d298_ok : checkDesubTree certSigmaS10Tbl st_3612 (A0.setP 0 0) d298 = true := rfl
private def d290_l0 : List DesubTree := d298 :: d290_l1
private theorem d290_l0_ok : checkDesubChildren certSigmaS10Tbl st_3612 A0 0 F 0 d290_l0 = true := checkDesubChildren_cons_of d298_ok d290_l1_ok
private def d290 : DesubTree := BP 0 d290_l0
private theorem d290_ok : checkDesubTree certSigmaS10Tbl st_3612 A0 d290 = true := checkDesubTree_branchP_of rfl d290_l0_ok
private theorem st_3612_ok : ∃ st mv, certSigmaS10Tbl.get 3612 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3612) (mv := MD d290) rfl (checkSigmaMove_desub_of rfl d290_ok)

private def sl8 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3653 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3654 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 3613 sl8 = true := rfl

private def st_3614 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d299_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DN (SW 773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d299_tl_ok : checkDesubChildren certSigmaS10Tbl st_3614 A0 0 T 0 d299_tl = true := rfl
private def d299 : DesubTree := BS 0 d299_tl
private theorem d299_ok : checkDesubTree certSigmaS10Tbl st_3614 A0 d299 = true := checkDesubTree_branchS_of rfl d299_tl_ok
private theorem st_3614_ok : ∃ st mv, certSigmaS10Tbl.get 3614 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3614) (mv := MD d299) rfl (checkSigmaMove_desub_of rfl d299_ok)

private def st_3615 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 7)
private def d300_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d300_tl_ok : checkDesubChildren certSigmaS10Tbl st_3615 A0 0 F 3 d300_tl = true := rfl
private def d301_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d301_tl_ok : checkDesubChildren certSigmaS10Tbl st_3615 (A0.setP 0 2) 1 T 8 d301_tl = true := rfl
private def d302_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d302_tl_ok : checkDesubChildren certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 7) 2 F 3 d302_tl = true := rfl
private def d303_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 978 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d303_tl_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d303_tl = true := rfl
private def d304 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 939 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DG 3 0),(DN (SW 952 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d304_ok : checkDesubTree certSigmaS10Tbl st_3615 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d304 = true := rfl
private def d303_l4 : List DesubTree := d304 :: d303_tl
private theorem d303_l4_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d303_l4 = true := checkDesubChildren_cons_of d304_ok d303_tl_ok
private def d305 : DesubTree := (DL 0)
private theorem d305_ok : checkDesubTree certSigmaS10Tbl st_3615 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d305 = true := rfl
private def d303_l3 : List DesubTree := d305 :: d303_l4
private theorem d303_l3_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d303_l3 = true := checkDesubChildren_cons_of d305_ok d303_l4_ok
private def d306 : DesubTree := (DL 0)
private theorem d306_ok : checkDesubTree certSigmaS10Tbl st_3615 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d306 = true := rfl
private def d303_l2 : List DesubTree := d306 :: d303_l3
private theorem d303_l2_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d303_l2 = true := checkDesubChildren_cons_of d306_ok d303_l3_ok
private def d307 : DesubTree := (DL 0)
private theorem d307_ok : checkDesubTree certSigmaS10Tbl st_3615 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d307 = true := rfl
private def d303_l1 : List DesubTree := d307 :: d303_l2
private theorem d303_l1_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d303_l1 = true := checkDesubChildren_cons_of d307_ok d303_l2_ok
private def d308 : DesubTree := (DL 0)
private theorem d308_ok : checkDesubTree certSigmaS10Tbl st_3615 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d308 = true := rfl
private def d303_l0 : List DesubTree := d308 :: d303_l1
private theorem d303_l0_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d303_l0 = true := checkDesubChildren_cons_of d308_ok d303_l1_ok
private def d303 : DesubTree := BS 0 d303_l0
private theorem d303_ok : checkDesubTree certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 7).setP 2 2) d303 = true := checkDesubTree_branchS_of rfl d303_l0_ok
private def d302_l2 : List DesubTree := d303 :: d302_tl
private theorem d302_l2_ok : checkDesubChildren certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 7) 2 F 2 d302_l2 = true := checkDesubChildren_cons_of d303_ok d302_tl_ok
private def d309 : DesubTree := (DG 6 1)
private theorem d309_ok : checkDesubTree certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 7).setP 2 1) d309 = true := rfl
private def d302_l1 : List DesubTree := d309 :: d302_l2
private theorem d302_l1_ok : checkDesubChildren certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 7) 2 F 1 d302_l1 = true := checkDesubChildren_cons_of d309_ok d302_l2_ok
private def d310 : DesubTree := (DG 6 1)
private theorem d310_ok : checkDesubTree certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 7).setP 2 0) d310 = true := rfl
private def d302_l0 : List DesubTree := d310 :: d302_l1
private theorem d302_l0_ok : checkDesubChildren certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 7) 2 F 0 d302_l0 = true := checkDesubChildren_cons_of d310_ok d302_l1_ok
private def d302 : DesubTree := BP 2 d302_l0
private theorem d302_ok : checkDesubTree certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 7) d302 = true := checkDesubTree_branchP_of rfl d302_l0_ok
private def d301_l7 : List DesubTree := d302 :: d301_tl
private theorem d301_l7_ok : checkDesubChildren certSigmaS10Tbl st_3615 (A0.setP 0 2) 1 T 7 d301_l7 = true := checkDesubChildren_cons_of d302_ok d301_tl_ok
private def d311 : DesubTree := (DG 2 0)
private theorem d311_ok : checkDesubTree certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 6) d311 = true := rfl
private def d301_l6 : List DesubTree := d311 :: d301_l7
private theorem d301_l6_ok : checkDesubChildren certSigmaS10Tbl st_3615 (A0.setP 0 2) 1 T 6 d301_l6 = true := checkDesubChildren_cons_of d311_ok d301_l7_ok
private def d312 : DesubTree := (DG 2 0)
private theorem d312_ok : checkDesubTree certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 5) d312 = true := rfl
private def d301_l5 : List DesubTree := d312 :: d301_l6
private theorem d301_l5_ok : checkDesubChildren certSigmaS10Tbl st_3615 (A0.setP 0 2) 1 T 5 d301_l5 = true := checkDesubChildren_cons_of d312_ok d301_l6_ok
private def d313_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d313_tl_ok : checkDesubChildren certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 4) 2 F 3 d313_tl = true := rfl
private def d314_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 965 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 3702 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d314_tl_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d314_tl = true := rfl
private def d315 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DN (SW 3701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d315_ok : checkDesubTree certSigmaS10Tbl st_3615 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d315 = true := rfl
private def d314_l4 : List DesubTree := d315 :: d314_tl
private theorem d314_l4_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d314_l4 = true := checkDesubChildren_cons_of d315_ok d314_tl_ok
private def d316 : DesubTree := (DL 0)
private theorem d316_ok : checkDesubTree certSigmaS10Tbl st_3615 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d316 = true := rfl
private def d314_l3 : List DesubTree := d316 :: d314_l4
private theorem d314_l3_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d314_l3 = true := checkDesubChildren_cons_of d316_ok d314_l4_ok
private def d317 : DesubTree := (DL 0)
private theorem d317_ok : checkDesubTree certSigmaS10Tbl st_3615 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d317 = true := rfl
private def d314_l2 : List DesubTree := d317 :: d314_l3
private theorem d314_l2_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d314_l2 = true := checkDesubChildren_cons_of d317_ok d314_l3_ok
private def d318 : DesubTree := (DL 0)
private theorem d318_ok : checkDesubTree certSigmaS10Tbl st_3615 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d318 = true := rfl
private def d314_l1 : List DesubTree := d318 :: d314_l2
private theorem d314_l1_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d314_l1 = true := checkDesubChildren_cons_of d318_ok d314_l2_ok
private def d319 : DesubTree := (DL 0)
private theorem d319_ok : checkDesubTree certSigmaS10Tbl st_3615 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d319 = true := rfl
private def d314_l0 : List DesubTree := d319 :: d314_l1
private theorem d314_l0_ok : checkDesubChildren certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d314_l0 = true := checkDesubChildren_cons_of d319_ok d314_l1_ok
private def d314 : DesubTree := BS 0 d314_l0
private theorem d314_ok : checkDesubTree certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 4).setP 2 2) d314 = true := checkDesubTree_branchS_of rfl d314_l0_ok
private def d313_l2 : List DesubTree := d314 :: d313_tl
private theorem d313_l2_ok : checkDesubChildren certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 4) 2 F 2 d313_l2 = true := checkDesubChildren_cons_of d314_ok d313_tl_ok
private def d320 : DesubTree := (DG 6 1)
private theorem d320_ok : checkDesubTree certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 4).setP 2 1) d320 = true := rfl
private def d313_l1 : List DesubTree := d320 :: d313_l2
private theorem d313_l1_ok : checkDesubChildren certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 4) 2 F 1 d313_l1 = true := checkDesubChildren_cons_of d320_ok d313_l2_ok
private def d321 : DesubTree := (DG 6 1)
private theorem d321_ok : checkDesubTree certSigmaS10Tbl st_3615 (((A0.setP 0 2).setS 1 4).setP 2 0) d321 = true := rfl
private def d313_l0 : List DesubTree := d321 :: d313_l1
private theorem d313_l0_ok : checkDesubChildren certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 4) 2 F 0 d313_l0 = true := checkDesubChildren_cons_of d321_ok d313_l1_ok
private def d313 : DesubTree := BP 2 d313_l0
private theorem d313_ok : checkDesubTree certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 4) d313 = true := checkDesubTree_branchP_of rfl d313_l0_ok
private def d301_l4 : List DesubTree := d313 :: d301_l5
private theorem d301_l4_ok : checkDesubChildren certSigmaS10Tbl st_3615 (A0.setP 0 2) 1 T 4 d301_l4 = true := checkDesubChildren_cons_of d313_ok d301_l5_ok
private def d322 : DesubTree := (DG 2 0)
private theorem d322_ok : checkDesubTree certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 3) d322 = true := rfl
private def d301_l3 : List DesubTree := d322 :: d301_l4
private theorem d301_l3_ok : checkDesubChildren certSigmaS10Tbl st_3615 (A0.setP 0 2) 1 T 3 d301_l3 = true := checkDesubChildren_cons_of d322_ok d301_l4_ok
private def d323 : DesubTree := (DG 2 0)
private theorem d323_ok : checkDesubTree certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 2) d323 = true := rfl
private def d301_l2 : List DesubTree := d323 :: d301_l3
private theorem d301_l2_ok : checkDesubChildren certSigmaS10Tbl st_3615 (A0.setP 0 2) 1 T 2 d301_l2 = true := checkDesubChildren_cons_of d323_ok d301_l3_ok
private def d324 : DesubTree := (DG 2 0)
private theorem d324_ok : checkDesubTree certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 1) d324 = true := rfl
private def d301_l1 : List DesubTree := d324 :: d301_l2
private theorem d301_l1_ok : checkDesubChildren certSigmaS10Tbl st_3615 (A0.setP 0 2) 1 T 1 d301_l1 = true := checkDesubChildren_cons_of d324_ok d301_l2_ok
private def d325 : DesubTree := (DG 2 0)
private theorem d325_ok : checkDesubTree certSigmaS10Tbl st_3615 ((A0.setP 0 2).setS 1 0) d325 = true := rfl
private def d301_l0 : List DesubTree := d325 :: d301_l1
private theorem d301_l0_ok : checkDesubChildren certSigmaS10Tbl st_3615 (A0.setP 0 2) 1 T 0 d301_l0 = true := checkDesubChildren_cons_of d325_ok d301_l1_ok
private def d301 : DesubTree := BS 1 d301_l0
private theorem d301_ok : checkDesubTree certSigmaS10Tbl st_3615 (A0.setP 0 2) d301 = true := checkDesubTree_branchS_of rfl d301_l0_ok
private def d300_l2 : List DesubTree := d301 :: d300_tl
private theorem d300_l2_ok : checkDesubChildren certSigmaS10Tbl st_3615 A0 0 F 2 d300_l2 = true := checkDesubChildren_cons_of d301_ok d300_tl_ok
private def d326 : DesubTree := (DR 0)
private theorem d326_ok : checkDesubTree certSigmaS10Tbl st_3615 (A0.setP 0 1) d326 = true := rfl
private def d300_l1 : List DesubTree := d326 :: d300_l2
private theorem d300_l1_ok : checkDesubChildren certSigmaS10Tbl st_3615 A0 0 F 1 d300_l1 = true := checkDesubChildren_cons_of d326_ok d300_l2_ok
private def d327 : DesubTree := (DR 0)
private theorem d327_ok : checkDesubTree certSigmaS10Tbl st_3615 (A0.setP 0 0) d327 = true := rfl
private def d300_l0 : List DesubTree := d327 :: d300_l1
private theorem d300_l0_ok : checkDesubChildren certSigmaS10Tbl st_3615 A0 0 F 0 d300_l0 = true := checkDesubChildren_cons_of d327_ok d300_l1_ok
private def d300 : DesubTree := BP 0 d300_l0
private theorem d300_ok : checkDesubTree certSigmaS10Tbl st_3615 A0 d300 = true := checkDesubTree_branchP_of rfl d300_l0_ok
private theorem st_3615_ok : ∃ st mv, certSigmaS10Tbl.get 3615 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3615) (mv := MD d300) rfl (checkSigmaMove_desub_of rfl d300_ok)

private def st_3616 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d328_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d328_tl_ok : checkDesubChildren certSigmaS10Tbl st_3616 A0 0 F 3 d328_tl = true := rfl
private def d329_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3704 1 0 0 0 [5,6,7,8,1,0,4,3,2])),(DG 4 0),(DG 4 0),(DN (SW 3705 0 1 0 0 [1,0,3,2,4,6,5,8,7])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d329_tl_ok : checkDesubChildren certSigmaS10Tbl st_3616 (A0.setP 0 2) 0 T 5 d329_tl = true := rfl
private def d330 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1339 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 3703 0 1 0 0 [0,1,2,3,4,6,5,8,7])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d330_ok : checkDesubTree certSigmaS10Tbl st_3616 ((A0.setP 0 2).setS 0 4) d330 = true := rfl
private def d329_l4 : List DesubTree := d330 :: d329_tl
private theorem d329_l4_ok : checkDesubChildren certSigmaS10Tbl st_3616 (A0.setP 0 2) 0 T 4 d329_l4 = true := checkDesubChildren_cons_of d330_ok d329_tl_ok
private def d331 : DesubTree := (DL 0)
private theorem d331_ok : checkDesubTree certSigmaS10Tbl st_3616 ((A0.setP 0 2).setS 0 3) d331 = true := rfl
private def d329_l3 : List DesubTree := d331 :: d329_l4
private theorem d329_l3_ok : checkDesubChildren certSigmaS10Tbl st_3616 (A0.setP 0 2) 0 T 3 d329_l3 = true := checkDesubChildren_cons_of d331_ok d329_l4_ok
private def d332 : DesubTree := (DL 0)
private theorem d332_ok : checkDesubTree certSigmaS10Tbl st_3616 ((A0.setP 0 2).setS 0 2) d332 = true := rfl
private def d329_l2 : List DesubTree := d332 :: d329_l3
private theorem d329_l2_ok : checkDesubChildren certSigmaS10Tbl st_3616 (A0.setP 0 2) 0 T 2 d329_l2 = true := checkDesubChildren_cons_of d332_ok d329_l3_ok
private def d333 : DesubTree := (DL 0)
private theorem d333_ok : checkDesubTree certSigmaS10Tbl st_3616 ((A0.setP 0 2).setS 0 1) d333 = true := rfl
private def d329_l1 : List DesubTree := d333 :: d329_l2
private theorem d329_l1_ok : checkDesubChildren certSigmaS10Tbl st_3616 (A0.setP 0 2) 0 T 1 d329_l1 = true := checkDesubChildren_cons_of d333_ok d329_l2_ok
private def d334 : DesubTree := (DL 0)
private theorem d334_ok : checkDesubTree certSigmaS10Tbl st_3616 ((A0.setP 0 2).setS 0 0) d334 = true := rfl
private def d329_l0 : List DesubTree := d334 :: d329_l1
private theorem d329_l0_ok : checkDesubChildren certSigmaS10Tbl st_3616 (A0.setP 0 2) 0 T 0 d329_l0 = true := checkDesubChildren_cons_of d334_ok d329_l1_ok
private def d329 : DesubTree := BS 0 d329_l0
private theorem d329_ok : checkDesubTree certSigmaS10Tbl st_3616 (A0.setP 0 2) d329 = true := checkDesubTree_branchS_of rfl d329_l0_ok
private def d328_l2 : List DesubTree := d329 :: d328_tl
private theorem d328_l2_ok : checkDesubChildren certSigmaS10Tbl st_3616 A0 0 F 2 d328_l2 = true := checkDesubChildren_cons_of d329_ok d328_tl_ok
private def d335 : DesubTree := (DR 0)
private theorem d335_ok : checkDesubTree certSigmaS10Tbl st_3616 (A0.setP 0 1) d335 = true := rfl
private def d328_l1 : List DesubTree := d335 :: d328_l2
private theorem d328_l1_ok : checkDesubChildren certSigmaS10Tbl st_3616 A0 0 F 1 d328_l1 = true := checkDesubChildren_cons_of d335_ok d328_l2_ok
private def d336 : DesubTree := (DR 0)
private theorem d336_ok : checkDesubTree certSigmaS10Tbl st_3616 (A0.setP 0 0) d336 = true := rfl
private def d328_l0 : List DesubTree := d336 :: d328_l1
private theorem d328_l0_ok : checkDesubChildren certSigmaS10Tbl st_3616 A0 0 F 0 d328_l0 = true := checkDesubChildren_cons_of d336_ok d328_l1_ok
private def d328 : DesubTree := BP 0 d328_l0
private theorem d328_ok : checkDesubTree certSigmaS10Tbl st_3616 A0 d328 = true := checkDesubTree_branchP_of rfl d328_l0_ok
private theorem st_3616_ok : ∃ st mv, certSigmaS10Tbl.get 3616 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3616) (mv := MD d328) rfl (checkSigmaMove_desub_of rfl d328_ok)

private def st_3617 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d337_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d337_tl_ok : checkDesubChildren certSigmaS10Tbl st_3617 A0 0 F 3 d337_tl = true := rfl
private def d338_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3709 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d338_tl_ok : checkDesubChildren certSigmaS10Tbl st_3617 (A0.setP 0 2) 1 T 5 d338_tl = true := rfl
private def d339 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3708 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d339_ok : checkDesubTree certSigmaS10Tbl st_3617 ((A0.setP 0 2).setS 1 4) d339 = true := rfl
private def d338_l4 : List DesubTree := d339 :: d338_tl
private theorem d338_l4_ok : checkDesubChildren certSigmaS10Tbl st_3617 (A0.setP 0 2) 1 T 4 d338_l4 = true := checkDesubChildren_cons_of d339_ok d338_tl_ok
private def d340 : DesubTree := (DG 3 0)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl st_3617 ((A0.setP 0 2).setS 1 3) d340 = true := rfl
private def d338_l3 : List DesubTree := d340 :: d338_l4
private theorem d338_l3_ok : checkDesubChildren certSigmaS10Tbl st_3617 (A0.setP 0 2) 1 T 3 d338_l3 = true := checkDesubChildren_cons_of d340_ok d338_l4_ok
private def d341 : DesubTree := (DG 3 0)
private theorem d341_ok : checkDesubTree certSigmaS10Tbl st_3617 ((A0.setP 0 2).setS 1 2) d341 = true := rfl
private def d338_l2 : List DesubTree := d341 :: d338_l3
private theorem d338_l2_ok : checkDesubChildren certSigmaS10Tbl st_3617 (A0.setP 0 2) 1 T 2 d338_l2 = true := checkDesubChildren_cons_of d341_ok d338_l3_ok
private def d342 : DesubTree := (DG 3 0)
private theorem d342_ok : checkDesubTree certSigmaS10Tbl st_3617 ((A0.setP 0 2).setS 1 1) d342 = true := rfl
private def d338_l1 : List DesubTree := d342 :: d338_l2
private theorem d338_l1_ok : checkDesubChildren certSigmaS10Tbl st_3617 (A0.setP 0 2) 1 T 1 d338_l1 = true := checkDesubChildren_cons_of d342_ok d338_l2_ok
private def d343 : DesubTree := (DG 3 0)
private theorem d343_ok : checkDesubTree certSigmaS10Tbl st_3617 ((A0.setP 0 2).setS 1 0) d343 = true := rfl
private def d338_l0 : List DesubTree := d343 :: d338_l1
private theorem d338_l0_ok : checkDesubChildren certSigmaS10Tbl st_3617 (A0.setP 0 2) 1 T 0 d338_l0 = true := checkDesubChildren_cons_of d343_ok d338_l1_ok
private def d338 : DesubTree := BS 1 d338_l0
private theorem d338_ok : checkDesubTree certSigmaS10Tbl st_3617 (A0.setP 0 2) d338 = true := checkDesubTree_branchS_of rfl d338_l0_ok
private def d337_l2 : List DesubTree := d338 :: d337_tl
private theorem d337_l2_ok : checkDesubChildren certSigmaS10Tbl st_3617 A0 0 F 2 d337_l2 = true := checkDesubChildren_cons_of d338_ok d337_tl_ok
private def d344 : DesubTree := (DR 0)
private theorem d344_ok : checkDesubTree certSigmaS10Tbl st_3617 (A0.setP 0 1) d344 = true := rfl
private def d337_l1 : List DesubTree := d344 :: d337_l2
private theorem d337_l1_ok : checkDesubChildren certSigmaS10Tbl st_3617 A0 0 F 1 d337_l1 = true := checkDesubChildren_cons_of d344_ok d337_l2_ok
private def d345 : DesubTree := (DR 0)
private theorem d345_ok : checkDesubTree certSigmaS10Tbl st_3617 (A0.setP 0 0) d345 = true := rfl
private def d337_l0 : List DesubTree := d345 :: d337_l1
private theorem d337_l0_ok : checkDesubChildren certSigmaS10Tbl st_3617 A0 0 F 0 d337_l0 = true := checkDesubChildren_cons_of d345_ok d337_l1_ok
private def d337 : DesubTree := BP 0 d337_l0
private theorem d337_ok : checkDesubTree certSigmaS10Tbl st_3617 A0 d337 = true := checkDesubTree_branchP_of rfl d337_l0_ok
private theorem st_3617_ok : ∃ st mv, certSigmaS10Tbl.get 3617 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3617) (mv := MD d337) rfl (checkSigmaMove_desub_of rfl d337_ok)

private def st_3618 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d346_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d346_tl_ok : checkDesubChildren certSigmaS10Tbl st_3618 A0 0 F 3 d346_tl = true := rfl
private def d347_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3711 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1329 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d347_tl_ok : checkDesubChildren certSigmaS10Tbl st_3618 (A0.setP 0 2) 1 T 5 d347_tl = true := rfl
private def d348 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 3710 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3712 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d348_ok : checkDesubTree certSigmaS10Tbl st_3618 ((A0.setP 0 2).setS 1 4) d348 = true := rfl
private def d347_l4 : List DesubTree := d348 :: d347_tl
private theorem d347_l4_ok : checkDesubChildren certSigmaS10Tbl st_3618 (A0.setP 0 2) 1 T 4 d347_l4 = true := checkDesubChildren_cons_of d348_ok d347_tl_ok
private def d349 : DesubTree := (DG 3 0)
private theorem d349_ok : checkDesubTree certSigmaS10Tbl st_3618 ((A0.setP 0 2).setS 1 3) d349 = true := rfl
private def d347_l3 : List DesubTree := d349 :: d347_l4
private theorem d347_l3_ok : checkDesubChildren certSigmaS10Tbl st_3618 (A0.setP 0 2) 1 T 3 d347_l3 = true := checkDesubChildren_cons_of d349_ok d347_l4_ok
private def d350 : DesubTree := (DG 3 0)
private theorem d350_ok : checkDesubTree certSigmaS10Tbl st_3618 ((A0.setP 0 2).setS 1 2) d350 = true := rfl
private def d347_l2 : List DesubTree := d350 :: d347_l3
private theorem d347_l2_ok : checkDesubChildren certSigmaS10Tbl st_3618 (A0.setP 0 2) 1 T 2 d347_l2 = true := checkDesubChildren_cons_of d350_ok d347_l3_ok
private def d351 : DesubTree := (DG 3 0)
private theorem d351_ok : checkDesubTree certSigmaS10Tbl st_3618 ((A0.setP 0 2).setS 1 1) d351 = true := rfl
private def d347_l1 : List DesubTree := d351 :: d347_l2
private theorem d347_l1_ok : checkDesubChildren certSigmaS10Tbl st_3618 (A0.setP 0 2) 1 T 1 d347_l1 = true := checkDesubChildren_cons_of d351_ok d347_l2_ok
private def d352 : DesubTree := (DG 3 0)
private theorem d352_ok : checkDesubTree certSigmaS10Tbl st_3618 ((A0.setP 0 2).setS 1 0) d352 = true := rfl
private def d347_l0 : List DesubTree := d352 :: d347_l1
private theorem d347_l0_ok : checkDesubChildren certSigmaS10Tbl st_3618 (A0.setP 0 2) 1 T 0 d347_l0 = true := checkDesubChildren_cons_of d352_ok d347_l1_ok
private def d347 : DesubTree := BS 1 d347_l0
private theorem d347_ok : checkDesubTree certSigmaS10Tbl st_3618 (A0.setP 0 2) d347 = true := checkDesubTree_branchS_of rfl d347_l0_ok
private def d346_l2 : List DesubTree := d347 :: d346_tl
private theorem d346_l2_ok : checkDesubChildren certSigmaS10Tbl st_3618 A0 0 F 2 d346_l2 = true := checkDesubChildren_cons_of d347_ok d346_tl_ok
private def d353 : DesubTree := (DR 0)
private theorem d353_ok : checkDesubTree certSigmaS10Tbl st_3618 (A0.setP 0 1) d353 = true := rfl
private def d346_l1 : List DesubTree := d353 :: d346_l2
private theorem d346_l1_ok : checkDesubChildren certSigmaS10Tbl st_3618 A0 0 F 1 d346_l1 = true := checkDesubChildren_cons_of d353_ok d346_l2_ok
private def d354 : DesubTree := (DR 0)
private theorem d354_ok : checkDesubTree certSigmaS10Tbl st_3618 (A0.setP 0 0) d354 = true := rfl
private def d346_l0 : List DesubTree := d354 :: d346_l1
private theorem d346_l0_ok : checkDesubChildren certSigmaS10Tbl st_3618 A0 0 F 0 d346_l0 = true := checkDesubChildren_cons_of d354_ok d346_l1_ok
private def d346 : DesubTree := BP 0 d346_l0
private theorem d346_ok : checkDesubTree certSigmaS10Tbl st_3618 A0 d346 = true := checkDesubTree_branchP_of rfl d346_l0_ok
private theorem st_3618_ok : ∃ st mv, certSigmaS10Tbl.get 3618 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3618) (mv := MD d346) rfl (checkSigmaMove_desub_of rfl d346_ok)

private def sl9 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3713 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3714 0 0 0 0 [1,0,2,4,3])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 3619 sl9 = true := rfl

private def st_3620 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d355_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d355_tl_ok : checkDesubChildren certSigmaS10Tbl st_3620 A0 0 T 7 d355_tl = true := rfl
private def d356_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d356_tl_ok : checkDesubChildren certSigmaS10Tbl st_3620 (A0.setS 0 6) 1 F 5 d356_tl = true := rfl
private def d357_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1066 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d357_tl_ok : checkDesubChildren certSigmaS10Tbl st_3620 ((A0.setS 0 6).setP 1 4) 2 T 0 d357_tl = true := rfl
private def d357 : DesubTree := BS 2 d357_tl
private theorem d357_ok : checkDesubTree certSigmaS10Tbl st_3620 ((A0.setS 0 6).setP 1 4) d357 = true := checkDesubTree_branchS_of rfl d357_tl_ok
private def d356_l4 : List DesubTree := d357 :: d356_tl
private theorem d356_l4_ok : checkDesubChildren certSigmaS10Tbl st_3620 (A0.setS 0 6) 1 F 4 d356_l4 = true := checkDesubChildren_cons_of d357_ok d356_tl_ok
private def d358 : DesubTree := (DG 2 1)
private theorem d358_ok : checkDesubTree certSigmaS10Tbl st_3620 ((A0.setS 0 6).setP 1 3) d358 = true := rfl
private def d356_l3 : List DesubTree := d358 :: d356_l4
private theorem d356_l3_ok : checkDesubChildren certSigmaS10Tbl st_3620 (A0.setS 0 6) 1 F 3 d356_l3 = true := checkDesubChildren_cons_of d358_ok d356_l4_ok
private def d359 : DesubTree := (DG 2 1)
private theorem d359_ok : checkDesubTree certSigmaS10Tbl st_3620 ((A0.setS 0 6).setP 1 2) d359 = true := rfl
private def d356_l2 : List DesubTree := d359 :: d356_l3
private theorem d356_l2_ok : checkDesubChildren certSigmaS10Tbl st_3620 (A0.setS 0 6) 1 F 2 d356_l2 = true := checkDesubChildren_cons_of d359_ok d356_l3_ok
private def d360 : DesubTree := (DG 2 1)
private theorem d360_ok : checkDesubTree certSigmaS10Tbl st_3620 ((A0.setS 0 6).setP 1 1) d360 = true := rfl
private def d356_l1 : List DesubTree := d360 :: d356_l2
private theorem d356_l1_ok : checkDesubChildren certSigmaS10Tbl st_3620 (A0.setS 0 6) 1 F 1 d356_l1 = true := checkDesubChildren_cons_of d360_ok d356_l2_ok
private def d361 : DesubTree := (DG 2 1)
private theorem d361_ok : checkDesubTree certSigmaS10Tbl st_3620 ((A0.setS 0 6).setP 1 0) d361 = true := rfl
private def d356_l0 : List DesubTree := d361 :: d356_l1
private theorem d356_l0_ok : checkDesubChildren certSigmaS10Tbl st_3620 (A0.setS 0 6) 1 F 0 d356_l0 = true := checkDesubChildren_cons_of d361_ok d356_l1_ok
private def d356 : DesubTree := BP 1 d356_l0
private theorem d356_ok : checkDesubTree certSigmaS10Tbl st_3620 (A0.setS 0 6) d356 = true := checkDesubTree_branchP_of rfl d356_l0_ok
private def d355_l6 : List DesubTree := d356 :: d355_tl
private theorem d355_l6_ok : checkDesubChildren certSigmaS10Tbl st_3620 A0 0 T 6 d355_l6 = true := checkDesubChildren_cons_of d356_ok d355_tl_ok
private def d362 : DesubTree := (DL 0)
private theorem d362_ok : checkDesubTree certSigmaS10Tbl st_3620 (A0.setS 0 5) d362 = true := rfl
private def d355_l5 : List DesubTree := d362 :: d355_l6
private theorem d355_l5_ok : checkDesubChildren certSigmaS10Tbl st_3620 A0 0 T 5 d355_l5 = true := checkDesubChildren_cons_of d362_ok d355_l6_ok
private def d363 : DesubTree := (DL 0)
private theorem d363_ok : checkDesubTree certSigmaS10Tbl st_3620 (A0.setS 0 4) d363 = true := rfl
private def d355_l4 : List DesubTree := d363 :: d355_l5
private theorem d355_l4_ok : checkDesubChildren certSigmaS10Tbl st_3620 A0 0 T 4 d355_l4 = true := checkDesubChildren_cons_of d363_ok d355_l5_ok
private def d364 : DesubTree := (DL 0)
private theorem d364_ok : checkDesubTree certSigmaS10Tbl st_3620 (A0.setS 0 3) d364 = true := rfl
private def d355_l3 : List DesubTree := d364 :: d355_l4
private theorem d355_l3_ok : checkDesubChildren certSigmaS10Tbl st_3620 A0 0 T 3 d355_l3 = true := checkDesubChildren_cons_of d364_ok d355_l4_ok
private def d365 : DesubTree := (DL 0)
private theorem d365_ok : checkDesubTree certSigmaS10Tbl st_3620 (A0.setS 0 2) d365 = true := rfl
private def d355_l2 : List DesubTree := d365 :: d355_l3
private theorem d355_l2_ok : checkDesubChildren certSigmaS10Tbl st_3620 A0 0 T 2 d355_l2 = true := checkDesubChildren_cons_of d365_ok d355_l3_ok
private def d366 : DesubTree := (DL 0)
private theorem d366_ok : checkDesubTree certSigmaS10Tbl st_3620 (A0.setS 0 1) d366 = true := rfl
private def d355_l1 : List DesubTree := d366 :: d355_l2
private theorem d355_l1_ok : checkDesubChildren certSigmaS10Tbl st_3620 A0 0 T 1 d355_l1 = true := checkDesubChildren_cons_of d366_ok d355_l2_ok
private def d367 : DesubTree := (DL 0)
private theorem d367_ok : checkDesubTree certSigmaS10Tbl st_3620 (A0.setS 0 0) d367 = true := rfl
private def d355_l0 : List DesubTree := d367 :: d355_l1
private theorem d355_l0_ok : checkDesubChildren certSigmaS10Tbl st_3620 A0 0 T 0 d355_l0 = true := checkDesubChildren_cons_of d367_ok d355_l1_ok
private def d355 : DesubTree := BS 0 d355_l0
private theorem d355_ok : checkDesubTree certSigmaS10Tbl st_3620 A0 d355 = true := checkDesubTree_branchS_of rfl d355_l0_ok
private theorem st_3620_ok : ∃ st mv, certSigmaS10Tbl.get 3620 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3620) (mv := MD d355) rfl (checkSigmaMove_desub_of rfl d355_ok)

private def st_3621 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d368_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1356 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d368_tl_ok : checkDesubChildren certSigmaS10Tbl st_3621 A0 0 T 0 d368_tl = true := rfl
private def d368 : DesubTree := BS 0 d368_tl
private theorem d368_ok : checkDesubTree certSigmaS10Tbl st_3621 A0 d368 = true := checkDesubTree_branchS_of rfl d368_tl_ok
private theorem st_3621_ok : ∃ st mv, certSigmaS10Tbl.get 3621 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3621) (mv := MD d368) rfl (checkSigmaMove_desub_of rfl d368_ok)

private def st_3622 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F]] [F] [])] 0)
private def h371 : HereWit := (DF 0)
private theorem h371_ok : checkHereWit certSigmaS10Tbl st_3622 0 [F] h371 = true := rfl
private def t372 : ShortTree := (PR 0 0)
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [F,F] t372 = true := rfl
private def h374 : HereWit := (DF 0)
private theorem h374_ok : checkHereWit certSigmaS10Tbl st_3622 0 [T,F] h374 = true := rfl
private def t375 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 3819 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [F,T,F] t375 = true := rfl
private def h377 : HereWit := (HS (SW 3820 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_3622 0 [T,T,F] h377 = true := rfl
private def h379 : HereWit := (HS (SW 3821 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h379_ok : checkHereWit certSigmaS10Tbl st_3622 0 [F,T,T,F] h379 = true := rfl
private def t380 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 3822 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t380_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [F,F,T,T,F] t380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 1 1))) PF) PF)
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [T,F,T,T,F] t381 = true := rfl
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [F,T,T,F] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def t382 : ShortTree := PF
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [T,T,T,F] t382 = true := rfl
private def t376 : ShortTree := SN (some h377) t378 t382
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [T,T,F] t376 = true := checkShortTree_node_of h377_ok t378_ok t382_ok
private def t373 : ShortTree := SN (some h374) t375 t376
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [T,F] t373 = true := checkShortTree_node_of h374_ok t375_ok t376_ok
private def t370 : ShortTree := SN (some h371) t372 t373
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [F] t370 = true := checkShortTree_node_of h371_ok t372_ok t373_ok
private def t383 : ShortTree := (PR 1 1)
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [T] t383 = true := rfl
private def t369 : ShortTree := SN none t370 t383
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_3622 0 F [] t369 = true := checkShortTree_node_of rfl t370_ok t383_ok
private theorem st_3622_ok : ∃ st mv, certSigmaS10Tbl.get 3622 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3622) (mv := MF 0 F (LS (SW 3818 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t369) rfl (checkSigmaMove_freeze_of rfl rfl t369_ok)

private def sl10 : List SigmaMove := [
  (MF 0 F (LS (SW 1673 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 1 1))),
  (MF 0 F (LS (SW 3823 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 1 1)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 3623 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 F (LS (SW 3824 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1))) (PR 1 1))),
  (MF 0 F (LS (SW 3825 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 7 2) (PR 0 0)) PF))) PF) (PR 7 2))) (PR 1 1)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 3625 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 F (LS (SW 3826 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1))) (PR 1 1))),
  (MF 1 F (LS (SW 3827 1 0 2 0 [5,4,6,0,2,1,3,7,8,9])) (SN none (SN (some (DF 5)) (PR 5 1) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 2)) PF (SN (some (DF 5)) (PR 5 1) (SN (some (HS (SW 3828 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (SN (some (DF 2)) (PR 2 2) (PR 5 1)) PF))) PF) (PR 2 2))) (PR 5 1)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 3627 sl12 = true := rfl

private def st_3629 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 0)
private def t385 : ShortTree := (SN (some (HS (SW 3709 1 2 0 0 [2,0,3,4,1,6,7,5]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 3830 1 2 0 0 [2,0,3,4,1,6,7,5]))) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1)))
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [F] t385 = true := rfl
private def h387 : HereWit := (DF 0)
private theorem h387_ok : checkHereWit certSigmaS10Tbl st_3629 0 [T] h387 = true := rfl
private def h389 : HereWit := (DF 0)
private theorem h389_ok : checkHereWit certSigmaS10Tbl st_3629 0 [F,T] h389 = true := rfl
private def h391 : HereWit := (HS (SW 3831 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h391_ok : checkHereWit certSigmaS10Tbl st_3629 0 [F,F,T] h391 = true := rfl
private def t392 : ShortTree := PF
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [F,F,F,T] t392 = true := rfl
private def h394 : HereWit := (DF 0)
private theorem h394_ok : checkHereWit certSigmaS10Tbl st_3629 0 [T,F,F,T] h394 = true := rfl
private def t395 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 3832 1 2 0 0 [2,0,3,4,1,6,7,5]))) PF (SN (some (DF 0)) (PR 2 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [F,T,F,F,T] t395 = true := rfl
private def t396 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [T,T,F,F,T] t396 = true := rfl
private def t393 : ShortTree := SN (some h394) t395 t396
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [T,F,F,T] t393 = true := checkShortTree_node_of h394_ok t395_ok t396_ok
private def t390 : ShortTree := SN (some h391) t392 t393
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [F,F,T] t390 = true := checkShortTree_node_of h391_ok t392_ok t393_ok
private def t397 : ShortTree := (PR 0 0)
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [T,F,T] t397 = true := rfl
private def t388 : ShortTree := SN (some h389) t390 t397
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [F,T] t388 = true := checkShortTree_node_of h389_ok t390_ok t397_ok
private def t398 : ShortTree := (PR 0 0)
private theorem t398_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [T,T] t398 = true := rfl
private def t386 : ShortTree := SN (some h387) t388 t398
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [T] t386 = true := checkShortTree_node_of h387_ok t388_ok t398_ok
private def t384 : ShortTree := SN none t385 t386
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_3629 0 F [] t384 = true := checkShortTree_node_of rfl t385_ok t386_ok
private theorem st_3629_ok : ∃ st mv, certSigmaS10Tbl.get 3629 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3629) (mv := MF 0 F (LS (SW 3829 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t384) rfl (checkSigmaMove_freeze_of rfl rfl t384_ok)

private def sl13 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) (SN none (PR 1 1) (PR 2 1)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 3630 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) (SN none (PR 1 1) (PR 2 1)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 3631 sl14 = true := rfl

private def st_3632 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t399 : ShortTree := (SN none (SN (some (DF 0)) (PR 0 0) (PR 2 1)) (PR 1 1))
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_3632 0 F [] t399 = true := rfl
private theorem st_3632_ok : ∃ st mv, certSigmaS10Tbl.get 3632 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3632) (mv := MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0)])) t399) rfl (checkSigmaMove_freeze_of rfl rfl t399_ok)

private def sl15 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 6 1))),
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 2 1) (PL 0 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 3633 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(BP 0 [(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 2 1) (PL 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 3635 sl16 = true := rfl

private def st_3636 : SState := (SS [(SF [0] [] [T,F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1] [] [T,F,T] [T,F,T]),(SF [1,1] [[T,F,T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2,0,2] [[T],[T]] [T] [T]),(SF [2,1,2] [[T],[T]] [T] [T]),(SF [2,2] [[T,F,T]] [T] [T])] 0)
private def t401 : ShortTree := (PL 0 0)
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [F] t401 = true := rfl
private def h403 : HereWit := (DF 0)
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_3636 0 [T] h403 = true := rfl
private def h405 : HereWit := (DF 0)
private theorem h405_ok : checkHereWit certSigmaS10Tbl st_3636 0 [T,F] h405 = true := rfl
private def h407 : HereWit := (HS (SW 3834 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_3636 0 [T,F,F] h407 = true := rfl
private def t408 : ShortTree := PF
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [T,F,F,F] t408 = true := rfl
private def h410 : HereWit := (DF 0)
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_3636 0 [T,F,F,T] h410 = true := rfl
private def t411 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [T,F,F,T,F] t411 = true := rfl
private def t412 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 3835 1 2 0 0 [2,0,3,4,1,6,7,5]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [T,F,F,T,T] t412 = true := rfl
private def t409 : ShortTree := SN (some h410) t411 t412
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [T,F,F,T] t409 = true := checkShortTree_node_of h410_ok t411_ok t412_ok
private def t406 : ShortTree := SN (some h407) t408 t409
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [T,F,F] t406 = true := checkShortTree_node_of h407_ok t408_ok t409_ok
private def t413 : ShortTree := (PL 0 0)
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [T,F,T] t413 = true := rfl
private def t404 : ShortTree := SN (some h405) t406 t413
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [T,F] t404 = true := checkShortTree_node_of h405_ok t406_ok t413_ok
private def t414 : ShortTree := (PL 0 0)
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [T,T] t414 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t414
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [T] t402 = true := checkShortTree_node_of h403_ok t404_ok t414_ok
private def t400 : ShortTree := SN none t401 t402
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_3636 0 T [] t400 = true := checkShortTree_node_of rfl t401_ok t402_ok
private theorem st_3636_ok : ∃ st mv, certSigmaS10Tbl.get 3636 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3636) (mv := MF 0 T (LS (SW 3833 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t400) rfl (checkSigmaMove_freeze_of rfl rfl t400_ok)

private def st_3637 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t415 : ShortTree := (SN none (PR 1 1) (SN (some (HS (SW 3675 1 0 0 0 [0,1,3,2,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (DF 2)) (SN (some (DF 0)) (PR 2 1) (PR 1 1)) PF))) (PR 0 0)) (PR 2 1)))
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_3637 0 F [] t415 = true := rfl
private theorem st_3637_ok : ∃ st mv, certSigmaS10Tbl.get 3637 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3637) (mv := MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) t415) rfl (checkSigmaMove_freeze_of rfl rfl t415_ok)

private def sl17 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 4)) (PR 3 2) (PR 4 0)) (PR 7 1)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 3638 sl17 = true := rfl

private def st_3639 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def lst_3639 : SState := ⟨st_3639.frags, setBit4 st_3639.lmask 0⟩
private def d416_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d416_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3639 A0 0 T 1 d416_tl = true := rfl
private def d417 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d417_ok : checkDesubTree certSigmaS10Tbl lst_3639 (A0.setS 0 0) d417 = true := rfl
private def d416_l0 : List DesubTree := d417 :: d416_tl
private theorem d416_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3639 A0 0 T 0 d416_l0 = true := checkDesubChildren_cons_of d417_ok d416_tl_ok
private def d416 : DesubTree := BS 0 d416_l0
private theorem d416_ok : checkDesubTree certSigmaS10Tbl lst_3639 A0 d416 = true := checkDesubTree_branchS_of rfl d416_l0_ok
private def t418 : ShortTree := (SN none (SN (some (DF 2)) (PR 0 0) (PR 2 1)) (PR 2 1))
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_3639 0 F [] t418 = true := rfl
private theorem st_3639_ok : ∃ st mv, certSigmaS10Tbl.get 3639 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3639) (mv := MF 0 F (LD d416) t418) rfl (checkSigmaMove_freeze_of rfl d416_ok t418_ok)

private def st_3640 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T] [T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,F,T]] [T] [])] 0)
private def lst_3640 : SState := ⟨st_3640.frags, setBit4 st_3640.lmask 0⟩
private def d419_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d419_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3640 A0 0 T 1 d419_tl = true := rfl
private def d420 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d420_ok : checkDesubTree certSigmaS10Tbl lst_3640 (A0.setS 0 0) d420 = true := rfl
private def d419_l0 : List DesubTree := d420 :: d419_tl
private theorem d419_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3640 A0 0 T 0 d419_l0 = true := checkDesubChildren_cons_of d420_ok d419_tl_ok
private def d419 : DesubTree := BS 0 d419_l0
private theorem d419_ok : checkDesubTree certSigmaS10Tbl lst_3640 A0 d419 = true := checkDesubTree_branchS_of rfl d419_l0_ok
private def t421 : ShortTree := (SN none (SN (some (DF 2)) (PR 0 0) (PR 2 1)) (PR 2 1))
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_3640 0 F [] t421 = true := rfl
private theorem st_3640_ok : ∃ st mv, certSigmaS10Tbl.get 3640 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3640) (mv := MF 0 F (LD d419) t421) rfl (checkSigmaMove_freeze_of rfl d419_ok t421_ok)

private def st_3641 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,1] [[T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 0)
private def t423 : ShortTree := (SN (some (DF 0)) (PR 2 1) (PR 0 0))
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [F] t423 = true := rfl
private def h425 : HereWit := (HS (SW 3662 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h425_ok : checkHereWit certSigmaS10Tbl st_3641 0 [T] h425 = true := rfl
private def h427 : HereWit := (DF 0)
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_3641 0 [F,T] h427 = true := rfl
private def h429 : HereWit := (DF 0)
private theorem h429_ok : checkHereWit certSigmaS10Tbl st_3641 0 [F,F,T] h429 = true := rfl
private def t430 : ShortTree := PF
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [F,F,F,T] t430 = true := rfl
private def h432 : HereWit := (HS (SW 3837 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h432_ok : checkHereWit certSigmaS10Tbl st_3641 0 [T,F,F,T] h432 = true := rfl
private def t433 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [F,T,F,F,T] t433 = true := rfl
private def t434 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 2 1))) PF) PF)) PF)
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [T,T,F,F,T] t434 = true := rfl
private def t431 : ShortTree := SN (some h432) t433 t434
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [T,F,F,T] t431 = true := checkShortTree_node_of h432_ok t433_ok t434_ok
private def t428 : ShortTree := SN (some h429) t430 t431
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [F,F,T] t428 = true := checkShortTree_node_of h429_ok t430_ok t431_ok
private def t435 : ShortTree := (PR 2 1)
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [T,F,T] t435 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t435
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [F,T] t426 = true := checkShortTree_node_of h427_ok t428_ok t435_ok
private def t436 : ShortTree := (PR 0 0)
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [T,T] t436 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t436
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [T] t424 = true := checkShortTree_node_of h425_ok t426_ok t436_ok
private def t422 : ShortTree := SN none t423 t424
private theorem t422_ok : checkShortTree certSigmaS10Tbl st_3641 0 F [] t422 = true := checkShortTree_node_of rfl t423_ok t424_ok
private theorem st_3641_ok : ∃ st mv, certSigmaS10Tbl.get 3641 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3641) (mv := MF 0 F (LS (SW 3836 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t422) rfl (checkSigmaMove_freeze_of rfl rfl t422_ok)

private def sl18 : List SigmaMove := [
  (MF 2 F (LS (SW 1741 2 0 1 0 [9,7,8,0,3,1,2,4,6,5])) (SN none (SN (some (DF 9)) (PR 3 2) (PR 9 1)) (PR 9 1))),
  (MF 1 F (LS (SW 3838 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 0)) (PR 5 1))),
  (MF 1 F (LS (SW 1811 1 0 2 0 [4,3,5,0,2,1,6,8,7,9])) (SN none (SN (some (DF 4)) (PR 2 2) (PR 4 1)) (PR 4 1))),
  (MF 0 F (LS (SW 1773 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 2 1) (PR 0 0)) (PR 1 1)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 3642 sl18 = true := rfl

private def st_3646 : SState := (SS [(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T] [T,F]),(SF [1,1] [[T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T]] [T] [])] 0)
private def t438 : ShortTree := (PL 0 0)
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [F] t438 = true := rfl
private def h440 : HereWit := (DF 0)
private theorem h440_ok : checkHereWit certSigmaS10Tbl st_3646 0 [T] h440 = true := rfl
private def h442 : HereWit := (DF 0)
private theorem h442_ok : checkHereWit certSigmaS10Tbl st_3646 0 [T,F] h442 = true := rfl
private def h444 : HereWit := (HS (SW 3840 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h444_ok : checkHereWit certSigmaS10Tbl st_3646 0 [T,F,F] h444 = true := rfl
private def t445 : ShortTree := PF
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [T,F,F,F] t445 = true := rfl
private def h447 : HereWit := (DF 1)
private theorem h447_ok : checkHereWit certSigmaS10Tbl st_3646 0 [T,F,F,T] h447 = true := rfl
private def t448 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [T,F,F,T,F] t448 = true := rfl
private def t449 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 3841 1 2 0 0 [2,0,3,4,1,6,7,5]))) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [T,F,F,T,T] t449 = true := rfl
private def t446 : ShortTree := SN (some h447) t448 t449
private theorem t446_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [T,F,F,T] t446 = true := checkShortTree_node_of h447_ok t448_ok t449_ok
private def t443 : ShortTree := SN (some h444) t445 t446
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [T,F,F] t443 = true := checkShortTree_node_of h444_ok t445_ok t446_ok
private def t450 : ShortTree := (PL 0 0)
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [T,F,T] t450 = true := rfl
private def t441 : ShortTree := SN (some h442) t443 t450
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [T,F] t441 = true := checkShortTree_node_of h442_ok t443_ok t450_ok
private def t451 : ShortTree := (PL 0 0)
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [T,T] t451 = true := rfl
private def t439 : ShortTree := SN (some h440) t441 t451
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [T] t439 = true := checkShortTree_node_of h440_ok t441_ok t451_ok
private def t437 : ShortTree := SN none t438 t439
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_3646 0 T [] t437 = true := checkShortTree_node_of rfl t438_ok t439_ok
private theorem st_3646_ok : ∃ st mv, certSigmaS10Tbl.get 3646 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3646) (mv := MF 0 T (LS (SW 3839 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t437) rfl (checkSigmaMove_freeze_of rfl rfl t437_ok)

private def sl19 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 3647 sl19 = true := rfl

private def sl20 : List SigmaMove := [
  (MF 0 F (LS (SW 3842 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 3843 1 2 0 0 [2,0,3,4,1,6,7,5]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 3 1)) (PR 2 1)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 3648 sl20 = true := rfl

private def sl21 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 3 1)) (PR 2 1))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 3 1)) (PR 2 1)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 3650 sl21 = true := rfl

private def st_3652 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1] [] [T,T] [T]),(SF [1,1] [[F,T,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t452 : ShortTree := (SN none (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 3844 1 0 0 0 [1,0,2,3,4]))) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 3 1))
private theorem t452_ok : checkShortTree certSigmaS10Tbl st_3652 0 F [] t452 = true := rfl
private theorem st_3652_ok : ∃ st mv, certSigmaS10Tbl.get 3652 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3652) (mv := MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(BS 0 [(DG 3 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) t452) rfl (checkSigmaMove_freeze_of rfl rfl t452_ok)

private def sl22 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (PR 2 1) (PR 3 1)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 3653 sl22 = true := rfl

private def st_3654 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[F,T,T]] [T] []),(SF [0,0] [[T,T]] [T] [])] 0)
private def t453 : ShortTree := (SN none (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 4 1))
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_3654 0 F [] t453 = true := rfl
private theorem st_3654_ok : ∃ st mv, certSigmaS10Tbl.get 3654 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3654) (mv := MF 0 F (LD (BP 0 [(DR 0),(DR 1),(DR 0),(BS 0 [(DG 2 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) t453) rfl (checkSigmaMove_freeze_of rfl rfl t453_ok)

private def sl23 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 4 1)) (PR 3 1)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 3655 sl23 = true := rfl

private def st_3656 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [F,T,T] [F,T]),(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,0] [[T,T]] [T] [])] 0)
private def t454 : ShortTree := (SN none (SN (some (DF 2)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 0) (PR 0 0)) PF))) PF) (PR 2 0))) (PR 4 1))
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_3656 0 F [] t454 = true := rfl
private theorem st_3656_ok : ∃ st mv, certSigmaS10Tbl.get 3656 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3656) (mv := MF 0 F (LD (BS 0 [(BP 0 [(DR 1),(DR 2),(DR 0),(DG 4 0),(DR 0),(DR 0),(DR 1),(DR 2),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) t454) rfl (checkSigmaMove_freeze_of rfl rfl t454_ok)

private def sl24 : List SigmaMove := [
  (MF 0 F (LS (SW 1640 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 3 1) (PR 0 0)) PF))) PF) (PR 3 1))) (PR 1 1))),
  (MF 0 F (LS (SW 3845 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1))) (PR 1 1)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS10Tbl 3657 sl24 = true := rfl

private def sl25 : List SigmaMove := [
  (MF 0 F (LS (SW 3846 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1))) (PR 1 1)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS10Tbl 3659 sl25 = true := rfl

private def st_3660 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 0)
private def t456 : ShortTree := (SN (some (HS (SW 3679 0 2 0 0 [0,3,1,2,5,4,6,7]))) (PR 1 2) (SN (some (DF 3)) (SN (some (DF 1)) (SN (some (HS (SW 1757 0 2 0 0 [0,3,1,2,5,4,6,7]))) PF (SN (some (DF 3)) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 6 1) (PR 1 2)) PF))) PF) (PR 6 1)))
private theorem t456_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [F] t456 = true := rfl
private def h458 : HereWit := (DF 3)
private theorem h458_ok : checkHereWit certSigmaS10Tbl st_3660 1 [T] h458 = true := rfl
private def h460 : HereWit := (DF 1)
private theorem h460_ok : checkHereWit certSigmaS10Tbl st_3660 1 [F,T] h460 = true := rfl
private def h462 : HereWit := (HS (SW 3848 0 2 0 0 [0,3,1,2,5,4,6,7]))
private theorem h462_ok : checkHereWit certSigmaS10Tbl st_3660 1 [F,F,T] h462 = true := rfl
private def t463 : ShortTree := PF
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [F,F,F,T] t463 = true := rfl
private def h465 : HereWit := (DF 3)
private theorem h465_ok : checkHereWit certSigmaS10Tbl st_3660 1 [T,F,F,T] h465 = true := rfl
private def t466 : ShortTree := (SN (some (DF 1)) (SN (some (DF 5)) PF (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 3849 0 2 0 0 [0,3,1,2,5,4,6,7]))) PF (SN (some (DF 3)) (PR 6 1) (SL (DF 1)))) PF) PF))) PF)
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [F,T,F,F,T] t466 = true := rfl
private def t467 : ShortTree := (SN (some (DF 1)) (SN (some (DF 3)) (PR 3 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 5)) PF) (PR 1 2))) PF) PF)) PF)
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [T,T,F,F,T] t467 = true := rfl
private def t464 : ShortTree := SN (some h465) t466 t467
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [T,F,F,T] t464 = true := checkShortTree_node_of h465_ok t466_ok t467_ok
private def t461 : ShortTree := SN (some h462) t463 t464
private theorem t461_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [F,F,T] t461 = true := checkShortTree_node_of h462_ok t463_ok t464_ok
private def t468 : ShortTree := (PR 1 2)
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [T,F,T] t468 = true := rfl
private def t459 : ShortTree := SN (some h460) t461 t468
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [F,T] t459 = true := checkShortTree_node_of h460_ok t461_ok t468_ok
private def t469 : ShortTree := (PR 3 0)
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [T,T] t469 = true := rfl
private def t457 : ShortTree := SN (some h458) t459 t469
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [T] t457 = true := checkShortTree_node_of h458_ok t459_ok t469_ok
private def t455 : ShortTree := SN none t456 t457
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_3660 1 F [] t455 = true := checkShortTree_node_of rfl t456_ok t457_ok
private theorem st_3660_ok : ∃ st mv, certSigmaS10Tbl.get 3660 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3660) (mv := MF 1 F (LS (SW 3847 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) t455) rfl (checkSigmaMove_freeze_of rfl rfl t455_ok)

private def st_3661 : SState := (SS [(SF [0] [] [F,T,T] [F,T]),(SF [0,0] [[F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T] [F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T] [F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T]] [T] [])] 0)
private def t471 : ShortTree := (SN (some (HS (SW 3680 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 3851 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1)))
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [F] t471 = true := rfl
private def h473 : HereWit := (DF 0)
private theorem h473_ok : checkHereWit certSigmaS10Tbl st_3661 0 [T] h473 = true := rfl
private def h475 : HereWit := (DF 0)
private theorem h475_ok : checkHereWit certSigmaS10Tbl st_3661 0 [F,T] h475 = true := rfl
private def h477 : HereWit := (HS (SW 3852 2 1 0 0 [5,1,7,6,2,0,4,3]))
private theorem h477_ok : checkHereWit certSigmaS10Tbl st_3661 0 [F,F,T] h477 = true := rfl
private def t478 : ShortTree := PF
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [F,F,F,T] t478 = true := rfl
private def h480 : HereWit := (DF 0)
private theorem h480_ok : checkHereWit certSigmaS10Tbl st_3661 0 [T,F,F,T] h480 = true := rfl
private def t481 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 3853 2 1 0 0 [5,1,7,6,2,0,4,3]))) PF (SN (some (DF 0)) (PR 2 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [F,T,F,F,T] t481 = true := rfl
private def t482 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t482_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [T,T,F,F,T] t482 = true := rfl
private def t479 : ShortTree := SN (some h480) t481 t482
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [T,F,F,T] t479 = true := checkShortTree_node_of h480_ok t481_ok t482_ok
private def t476 : ShortTree := SN (some h477) t478 t479
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [F,F,T] t476 = true := checkShortTree_node_of h477_ok t478_ok t479_ok
private def t483 : ShortTree := (PR 0 0)
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [T,F,T] t483 = true := rfl
private def t474 : ShortTree := SN (some h475) t476 t483
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [F,T] t474 = true := checkShortTree_node_of h475_ok t476_ok t483_ok
private def t484 : ShortTree := (PR 0 0)
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [T,T] t484 = true := rfl
private def t472 : ShortTree := SN (some h473) t474 t484
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [T] t472 = true := checkShortTree_node_of h473_ok t474_ok t484_ok
private def t470 : ShortTree := SN none t471 t472
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_3661 0 F [] t470 = true := checkShortTree_node_of rfl t471_ok t472_ok
private theorem st_3661_ok : ∃ st mv, certSigmaS10Tbl.get 3661 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3661) (mv := MF 0 F (LS (SW 3850 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t470) rfl (checkSigmaMove_freeze_of rfl rfl t470_ok)

private def st_3662 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t485 : ShortTree := (SN none (SN (some (DF 3)) (PR 3 2) (PR 7 1)) (PR 6 1))
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_3662 1 F [] t485 = true := rfl
private theorem st_3662_ok : ∃ st mv, certSigmaS10Tbl.get 3662 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3662) (mv := MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 7 0),(DR 4)]),(DL 4),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 7 0),(DR 4)]),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4)])) t485) rfl (checkSigmaMove_freeze_of rfl rfl t485_ok)

private def sl26 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(BP 1 [(DR 4),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 7 1) (PL 4 0))),
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 5 0) (PL 4 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS10Tbl 3663 sl26 = true := rfl

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 2 1) (PR 3 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 2 1) (PR 3 1)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS10Tbl 3665 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 2 1) (PR 3 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 2 1) (PR 3 1))),
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 1),(DG 2 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 4 1) (PL 1 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS10Tbl 3668 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 2 1))),
  (MF 1 T (LD (BS 1 [(DL 6),(DL 6),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5)])) (SN none (PL 6 0) (PL 5 0))),
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 5 0) (PL 4 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS10Tbl 3671 sl29 = true := rfl

private def sl30 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 2 1) (PR 3 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 2 0)) (PR 3 1)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS10Tbl 3674 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 2 1))),
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 5 0) (PL 4 0))),
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 5 0) (PL 4 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS10Tbl 3677 sl31 = true := rfl

private def sl32 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS10Tbl 3680 sl32 = true := rfl

private def sl33 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 2),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 2 0) (PL 1 0))),
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 7 0),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DG 7 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DG 7 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)])])) (SN none (PR 6 1) (PR 7 1)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS10Tbl 3682 sl33 = true := rfl

private def sl34 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) (SN none (PR 1 1) (PR 2 1)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS10Tbl 3684 sl34 = true := rfl

private def st_3685 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t486 : ShortTree := (SN none (PR 6 1) (SN (some (HS (SW 3676 0 0 0 0 [0,4,1,3,2]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 6)) (PR 6 1) (SN (some (DF 7)) (SN (some (DF 4)) (PR 7 1) (PR 6 1)) PF))) (PR 3 2)) (PR 7 1)))
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_3685 1 F [] t486 = true := rfl
private theorem st_3685_ok : ∃ st mv, certSigmaS10Tbl.get 3685 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3685) (mv := MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 7 0),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DG 7 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DG 7 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)])])) t486) rfl (checkSigmaMove_freeze_of rfl rfl t486_ok)

private def st_3686 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,F,T]] [T] [])] 0)
private def lst_3686 : SState := ⟨st_3686.frags, setBit4 st_3686.lmask 1⟩
private def d487_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(BP 1 [(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DL 4),(BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(BP 1 [(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4)]),(DL 4),(DL 4),(DL 4)]
private theorem d487_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3686 A0 1 T 1 d487_tl = true := rfl
private def d488 : DesubTree := (BP 1 [(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0),(DG 7 0),(DR 4)])
private theorem d488_ok : checkDesubTree certSigmaS10Tbl lst_3686 (A0.setS 1 0) d488 = true := rfl
private def d487_l0 : List DesubTree := d488 :: d487_tl
private theorem d487_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3686 A0 1 T 0 d487_l0 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d487 : DesubTree := BS 1 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS10Tbl lst_3686 A0 d487 = true := checkDesubTree_branchS_of rfl d487_l0_ok
private def t489 : ShortTree := (SN none (SN (some (DF 7)) (PR 3 2) (PR 7 1)) (PR 7 1))
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_3686 1 F [] t489 = true := rfl
private theorem st_3686_ok : ∃ st mv, certSigmaS10Tbl.get 3686 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3686) (mv := MF 1 F (LD d487) t489) rfl (checkSigmaMove_freeze_of rfl d487_ok t489_ok)

private def sl35 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 5),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(BP 1 [(DR 5),(DR 5),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 5),(DR 5),(DR 4)]),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 5)) (PR 3 2) (PR 5 0)) (PR 7 1))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 1),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (PR 1 0)) (PR 2 1)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS10Tbl 3687 sl35 = true := rfl

private def st_3689 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1] [] [T,F,F] [T,F]),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t490 : ShortTree := (SN none (PR 2 1) (SN (some (HS (SW 3681 1 0 0 0 [1,0,2,3,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 2 1)) PF))) (PR 0 0)) (PR 1 0)))
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_3689 0 F [] t490 = true := rfl
private theorem st_3689_ok : ∃ st mv, certSigmaS10Tbl.get 3689 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3689) (mv := MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) t490) rfl (checkSigmaMove_freeze_of rfl rfl t490_ok)

private def sl36 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 6),(DL 5),(DL 5),(DL 5),(DL 6),(DL 5),(BP 1 [(DR 6),(DR 6),(DR 5),(DG 8 0),(DR 5),(DR 5),(DR 6),(DR 6),(DR 5)]),(DL 6),(DL 5),(DL 5),(DL 5)])) (SN none (SN (some (DF 6)) (PR 4 2) (PR 6 0)) (PR 8 1))),
  (MF 1 F (LD (BS 1 [(DL 5),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(BP 1 [(DR 5),(DR 5),(DR 4),(DG 8 0),(DR 4),(DR 4),(DR 5),(DR 5),(DR 4)]),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 5)) (PR 4 0) (PR 5 0)) (PR 8 1)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS10Tbl 3690 sl36 = true := rfl

private def sl37 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 1),(DR 1),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (PR 1 0)) (PR 3 1))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) (SN none (PR 2 1) (PR 3 1)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS10Tbl 3692 sl37 = true := rfl

private def sl38 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 1),(DR 1),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 3 1)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS10Tbl 3694 sl38 = true := rfl

private def st_3695 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t491 : ShortTree := (SN none (PR 2 1) (SN (some (HS (SW 3676 1 0 0 0 [1,0,2,3,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 2 1)) PF))) (PR 0 0)) (PR 1 0)))
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_3695 0 F [] t491 = true := rfl
private theorem st_3695_ok : ∃ st mv, certSigmaS10Tbl.get 3695 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3695) (mv := MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) t491) rfl (checkSigmaMove_freeze_of rfl rfl t491_ok)

private def sl39 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 5),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(BP 1 [(DR 5),(DR 5),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 5),(DR 5),(DR 4)]),(DL 5),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 5)) (PR 3 2) (PR 5 0)) (PR 7 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 3)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS10Tbl 3696 sl39 = true := rfl

private def sl40 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 2),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 2 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 3 1) (PR 4 1)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS10Tbl 3698 sl40 = true := rfl

private def st_3700 : SState := (SS [(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F] [T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F]] [F] [])] 0)
private def t493 : ShortTree := (SN (some (DF 0)) (PR 2 1) (PR 0 0))
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [F] t493 = true := rfl
private def h495 : HereWit := (HS (SW 3677 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h495_ok : checkHereWit certSigmaS10Tbl st_3700 0 [T] h495 = true := rfl
private def h497 : HereWit := (DF 0)
private theorem h497_ok : checkHereWit certSigmaS10Tbl st_3700 0 [F,T] h497 = true := rfl
private def h499 : HereWit := (DF 0)
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_3700 0 [F,F,T] h499 = true := rfl
private def t500 : ShortTree := PF
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [F,F,F,T] t500 = true := rfl
private def h502 : HereWit := (HS (SW 3855 1 2 0 0 [0,2,3,4,1,5,6,7]))
private theorem h502_ok : checkHereWit certSigmaS10Tbl st_3700 0 [T,F,F,T] h502 = true := rfl
private def t503 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [F,T,F,F,T] t503 = true := rfl
private def t504 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 2 1))) PF) PF)) PF)
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [T,T,F,F,T] t504 = true := rfl
private def t501 : ShortTree := SN (some h502) t503 t504
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [T,F,F,T] t501 = true := checkShortTree_node_of h502_ok t503_ok t504_ok
private def t498 : ShortTree := SN (some h499) t500 t501
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [F,F,T] t498 = true := checkShortTree_node_of h499_ok t500_ok t501_ok
private def t505 : ShortTree := (PR 2 1)
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [T,F,T] t505 = true := rfl
private def t496 : ShortTree := SN (some h497) t498 t505
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [F,T] t496 = true := checkShortTree_node_of h497_ok t498_ok t505_ok
private def t506 : ShortTree := (PR 0 0)
private theorem t506_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [T,T] t506 = true := rfl
private def t494 : ShortTree := SN (some h495) t496 t506
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [T] t494 = true := checkShortTree_node_of h495_ok t496_ok t506_ok
private def t492 : ShortTree := SN none t493 t494
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_3700 0 F [] t492 = true := checkShortTree_node_of rfl t493_ok t494_ok
private theorem st_3700_ok : ∃ st mv, certSigmaS10Tbl.get 3700 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3700) (mv := MF 0 F (LS (SW 3854 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t492) rfl (checkSigmaMove_freeze_of rfl rfl t492_ok)

private def sl41 : List SigmaMove := [
  (MF 2 F (LS (SW 1703 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (SN none (SN (some (DF 7)) (PR 3 2) (PR 7 0)) (PR 9 1))),
  (MF 1 F (LS (SW 3856 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (SN none (SN (some (DF 3)) (PR 1 2) (PR 3 0)) (PR 5 1))),
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 5),(DL 6),(DL 5),(DL 5),(DL 5),(DL 5)])) (SN none (PL 5 0) (PL 6 0))),
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 5 0)))
]
private theorem sl41_ok : checkSigmaMoveSlice certSigmaS10Tbl 3701 sl41 = true := rfl

private def sl42 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (PR 1 0)) (PR 2 1))),
  (MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PL 4 0) (PL 6 1)))
]
private theorem sl42_ok : checkSigmaMoveSlice certSigmaS10Tbl 3705 sl42 = true := rfl

private def sl43 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0)))
]
private theorem sl43_ok : checkSigmaMoveSlice certSigmaS10Tbl 3708 sl43 = true := rfl

private def st_3710 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F,F] [T,F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t507 : ShortTree := (SN none (PR 2 1) (SN (some (HS (SW 3675 1 0 0 0 [0,1,3,2,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 2 1)) PF))) (PR 0 0)) (PR 1 0)))
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_3710 0 F [] t507 = true := rfl
private theorem st_3710_ok : ∃ st mv, certSigmaS10Tbl.get 3710 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3710) (mv := MF 0 F (LD (BP 0 [(DR 1),(DR 1),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)])) t507) rfl (checkSigmaMove_freeze_of rfl rfl t507_ok)

private def sl44 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 7 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (SN (some (DF 4)) (PR 3 2) (PR 4 0)) (PR 7 1)))
]
private theorem sl44_ok : checkSigmaMoveSlice certSigmaS10Tbl 3711 sl44 = true := rfl

private def st_3712 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [T,F,T] [T,F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [T,F,F] [T,F]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F,F]] [F] [])] 0)
private def t508 : ShortTree := (SN none (PR 6 1) (SN (some (HS (SW 2342 0 0 0 0 [0,4,1,2,3]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 6)) (PR 6 1) (SN (some (DF 4)) (SN (some (DF 3)) (PR 3 2) (PR 6 1)) PF))) (PR 6 1)) (PR 3 2)))
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_3712 1 F [] t508 = true := rfl
private theorem st_3712_ok : ∃ st mv, certSigmaS10Tbl.get 3712 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3712) (mv := MF 1 F (LD (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DG 6 0)])])) t508) rfl (checkSigmaMove_freeze_of rfl rfl t508_ok)

private def sl45 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 3)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl45_ok : checkSigmaMoveSlice certSigmaS10Tbl 3713 sl45 = true := rfl

private def sl46 : List SigmaMove := [
  (MF 1 F (LD (BS 1 [(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DR 4),(DR 4),(DG 6 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])) (SN none (PR 6 1) (PR 7 1))),
  (MF 1 F (LD (BP 1 [(DR 5),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 5),(DR 4),(DR 4)])) (SN none (PR 4 0) (PR 7 1)))
]
private theorem sl46_ok : checkSigmaMoveSlice certSigmaS10Tbl 3715 sl46 = true := rfl

private def sl47 : List SigmaMove := [
  (MF 0 F (LS (SW 3857 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 3858 2 1 0 0 [5,1,7,6,2,0,4,3]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1)))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 3 1)))
]
private theorem sl47_ok : checkSigmaMoveSlice certSigmaS10Tbl 3717 sl47 = true := rfl

private def st_3720 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F])] 0)
private def t509 : ShortTree := (SN none (PL 1 1) (SN (some (HS (SW 3783 1 0 0 0 [1,0,3,4,2]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 1)) (PL 2 1))) (PL 2 1)) (PL 2 1)))
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_3720 0 T [] t509 = true := rfl
private theorem st_3720_ok : ∃ st mv, certSigmaS10Tbl.get 3720 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3720) (mv := MF 0 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) t509) rfl (checkSigmaMove_freeze_of rfl rfl t509_ok)

private def st_3721 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F])] 0)
private def lst_3721 : SState := ⟨st_3721.frags, setBit4 st_3721.lmask 0⟩
private def d510_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d510_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3721 A0 0 F 3 d510_tl = true := rfl
private def d511 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d511_ok : checkDesubTree certSigmaS10Tbl lst_3721 (A0.setP 0 2) d511 = true := rfl
private def d510_l2 : List DesubTree := d511 :: d510_tl
private theorem d510_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3721 A0 0 F 2 d510_l2 = true := checkDesubChildren_cons_of d511_ok d510_tl_ok
private def d512 : DesubTree := (DR 0)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl lst_3721 (A0.setP 0 1) d512 = true := rfl
private def d510_l1 : List DesubTree := d512 :: d510_l2
private theorem d510_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3721 A0 0 F 1 d510_l1 = true := checkDesubChildren_cons_of d512_ok d510_l2_ok
private def d513 : DesubTree := (DR 0)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl lst_3721 (A0.setP 0 0) d513 = true := rfl
private def d510_l0 : List DesubTree := d513 :: d510_l1
private theorem d510_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3721 A0 0 F 0 d510_l0 = true := checkDesubChildren_cons_of d513_ok d510_l1_ok
private def d510 : DesubTree := BP 0 d510_l0
private theorem d510_ok : checkDesubTree certSigmaS10Tbl lst_3721 A0 d510 = true := checkDesubTree_branchP_of rfl d510_l0_ok
private def t514 : ShortTree := (SN none (PL 2 1) (SN (some (DF 1)) (PL 1 1) (PL 2 1)))
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_3721 0 T [] t514 = true := rfl
private theorem st_3721_ok : ∃ st mv, certSigmaS10Tbl.get 3721 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3721) (mv := MF 0 T (LD d510) t514) rfl (checkSigmaMove_freeze_of rfl d510_ok t514_ok)

private def st_3722 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T])] 0)
private def lst_3722 : SState := ⟨st_3722.frags, setBit4 st_3722.lmask 0⟩
private def d515_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d515_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3722 A0 0 F 3 d515_tl = true := rfl
private def d516 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d516_ok : checkDesubTree certSigmaS10Tbl lst_3722 (A0.setP 0 2) d516 = true := rfl
private def d515_l2 : List DesubTree := d516 :: d515_tl
private theorem d515_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3722 A0 0 F 2 d515_l2 = true := checkDesubChildren_cons_of d516_ok d515_tl_ok
private def d517 : DesubTree := (DR 0)
private theorem d517_ok : checkDesubTree certSigmaS10Tbl lst_3722 (A0.setP 0 1) d517 = true := rfl
private def d515_l1 : List DesubTree := d517 :: d515_l2
private theorem d515_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3722 A0 0 F 1 d515_l1 = true := checkDesubChildren_cons_of d517_ok d515_l2_ok
private def d518 : DesubTree := (DR 0)
private theorem d518_ok : checkDesubTree certSigmaS10Tbl lst_3722 (A0.setP 0 0) d518 = true := rfl
private def d515_l0 : List DesubTree := d518 :: d515_l1
private theorem d515_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3722 A0 0 F 0 d515_l0 = true := checkDesubChildren_cons_of d518_ok d515_l1_ok
private def d515 : DesubTree := BP 0 d515_l0
private theorem d515_ok : checkDesubTree certSigmaS10Tbl lst_3722 A0 d515 = true := checkDesubTree_branchP_of rfl d515_l0_ok
private def t519 : ShortTree := (SN none (PL 2 1) (SN (some (DF 1)) (PL 1 1) (PL 2 1)))
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_3722 0 T [] t519 = true := rfl
private theorem st_3722_ok : ∃ st mv, certSigmaS10Tbl.get 3722 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3722) (mv := MF 0 T (LD d515) t519) rfl (checkSigmaMove_freeze_of rfl d515_ok t519_ok)

private def sl48 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl48_ok : checkSigmaMoveSlice certSigmaS10Tbl 3723 sl48 = true := rfl

private def sl49 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl49_ok : checkSigmaMoveSlice certSigmaS10Tbl 3724 sl49 = true := rfl

private def st_3725 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F] [T,T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,T,F]] [] [T])] 0)
private def lst_3725 : SState := ⟨st_3725.frags, setBit4 st_3725.lmask 0⟩
private def d520_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d520_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3725 A0 0 F 3 d520_tl = true := rfl
private def d521 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d521_ok : checkDesubTree certSigmaS10Tbl lst_3725 (A0.setP 0 2) d521 = true := rfl
private def d520_l2 : List DesubTree := d521 :: d520_tl
private theorem d520_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3725 A0 0 F 2 d520_l2 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d522 : DesubTree := (DR 0)
private theorem d522_ok : checkDesubTree certSigmaS10Tbl lst_3725 (A0.setP 0 1) d522 = true := rfl
private def d520_l1 : List DesubTree := d522 :: d520_l2
private theorem d520_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3725 A0 0 F 1 d520_l1 = true := checkDesubChildren_cons_of d522_ok d520_l2_ok
private def d523 : DesubTree := (DR 0)
private theorem d523_ok : checkDesubTree certSigmaS10Tbl lst_3725 (A0.setP 0 0) d523 = true := rfl
private def d520_l0 : List DesubTree := d523 :: d520_l1
private theorem d520_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3725 A0 0 F 0 d520_l0 = true := checkDesubChildren_cons_of d523_ok d520_l1_ok
private def d520 : DesubTree := BP 0 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS10Tbl lst_3725 A0 d520 = true := checkDesubTree_branchP_of rfl d520_l0_ok
private def t524 : ShortTree := (SN none (SN (some (HS (SW 3784 1 0 0 0 [0,1,3,2,4]))) (PL 0 0) (SN (some (DF 2)) (PL 3 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 2 1))
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_3725 0 T [] t524 = true := rfl
private theorem st_3725_ok : ∃ st mv, certSigmaS10Tbl.get 3725 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3725) (mv := MF 0 T (LD d520) t524) rfl (checkSigmaMove_freeze_of rfl d520_ok t524_ok)

private def st_3726 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 0)
private def t526 : ShortTree := (SN (some (DF 0)) (PL 2 2) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 3860 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF)))
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_3726 0 T [F] t526 = true := rfl
private def t527 : ShortTree := (SN (some (HS (SW 3807 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 3861 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1))) (PL 0 0)) (PL 0 0))
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_3726 0 T [T] t527 = true := rfl
private def t525 : ShortTree := SN none t526 t527
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_3726 0 T [] t525 = true := checkShortTree_node_of rfl t526_ok t527_ok
private theorem st_3726_ok : ∃ st mv, certSigmaS10Tbl.get 3726 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3726) (mv := MF 0 T (LS (SW 3859 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t525) rfl (checkSigmaMove_freeze_of rfl rfl t525_ok)

private def st_3727 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t529 : ShortTree := (PL 9 1)
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [F] t529 = true := rfl
private def h531 : HereWit := (DF 9)
private theorem h531_ok : checkHereWit certSigmaS10Tbl st_3727 2 [T] h531 = true := rfl
private def h533 : HereWit := (DF 9)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_3727 2 [T,F] h533 = true := rfl
private def h535 : HereWit := (HS (SW 3862 0 1 0 0 [0,7,1,3,2,4,8,5,6]))
private theorem h535_ok : checkHereWit certSigmaS10Tbl st_3727 2 [T,F,F] h535 = true := rfl
private def t536 : ShortTree := PF
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [T,F,F,F] t536 = true := rfl
private def h538 : HereWit := (DF 9)
private theorem h538_ok : checkHereWit certSigmaS10Tbl st_3727 2 [T,F,F,T] h538 = true := rfl
private def t539 : ShortTree := (SN (some (DF 9)) (PL 3 1) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 9)) (PL 9 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [T,F,F,T,F] t539 = true := rfl
private def t540 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 9)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 3863 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) PF (SN (some (DF 3)) (SL (DF 9)) (PL 3 1))) PF) PF)) PF) PF)
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [T,F,F,T,T] t540 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t540
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [T,F,F,T] t537 = true := checkShortTree_node_of h538_ok t539_ok t540_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [T,F,F] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t541 : ShortTree := (PL 9 1)
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [T,F,T] t541 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t541
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [T,F] t532 = true := checkShortTree_node_of h533_ok t534_ok t541_ok
private def t542 : ShortTree := (PL 9 1)
private theorem t542_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [T,T] t542 = true := rfl
private def t530 : ShortTree := SN (some h531) t532 t542
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [T] t530 = true := checkShortTree_node_of h531_ok t532_ok t542_ok
private def t528 : ShortTree := SN none t529 t530
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_3727 2 T [] t528 = true := checkShortTree_node_of rfl t529_ok t530_ok
private theorem st_3727_ok : ∃ st mv, certSigmaS10Tbl.get 3727 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3727) (mv := MF 2 T (LS (SW 2149 2 0 1 0 [9,7,8,0,3,1,2,4,6,5])) t528) rfl (checkSigmaMove_freeze_of rfl rfl t528_ok)

private def st_3728 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [T,F,T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t544 : ShortTree := (PL 5 1)
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [F] t544 = true := rfl
private def h546 : HereWit := (DF 4)
private theorem h546_ok : checkHereWit certSigmaS10Tbl st_3728 1 [T] h546 = true := rfl
private def h548 : HereWit := (DF 4)
private theorem h548_ok : checkHereWit certSigmaS10Tbl st_3728 1 [T,F] h548 = true := rfl
private def h550 : HereWit := (HS (SW 3865 0 2 0 0 [0,1,2,3,4,5,7,6]))
private theorem h550_ok : checkHereWit certSigmaS10Tbl st_3728 1 [T,F,F] h550 = true := rfl
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [T,F,F,F] t551 = true := rfl
private def h553 : HereWit := (DF 4)
private theorem h553_ok : checkHereWit certSigmaS10Tbl st_3728 1 [T,F,F,T] h553 = true := rfl
private def t554 : ShortTree := (SN (some (DF 4)) (PL 2 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [T,F,F,T,F] t554 = true := rfl
private def t555 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 3866 0 2 0 0 [0,1,2,3,4,5,7,6]))) PF (SN (some (DF 2)) (SL (DF 4)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [T,F,F,T,T] t555 = true := rfl
private def t552 : ShortTree := SN (some h553) t554 t555
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [T,F,F,T] t552 = true := checkShortTree_node_of h553_ok t554_ok t555_ok
private def t549 : ShortTree := SN (some h550) t551 t552
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [T,F,F] t549 = true := checkShortTree_node_of h550_ok t551_ok t552_ok
private def t556 : ShortTree := (PL 4 0)
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [T,F,T] t556 = true := rfl
private def t547 : ShortTree := SN (some h548) t549 t556
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [T,F] t547 = true := checkShortTree_node_of h548_ok t549_ok t556_ok
private def t557 : ShortTree := (PL 4 0)
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [T,T] t557 = true := rfl
private def t545 : ShortTree := SN (some h546) t547 t557
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [T] t545 = true := checkShortTree_node_of h546_ok t547_ok t557_ok
private def t543 : ShortTree := SN none t544 t545
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_3728 1 T [] t543 = true := checkShortTree_node_of rfl t544_ok t545_ok
private theorem st_3728_ok : ∃ st mv, certSigmaS10Tbl.get 3728 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3728) (mv := MF 1 T (LS (SW 3864 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) t543) rfl (checkSigmaMove_freeze_of rfl rfl t543_ok)

private def st_3729 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t559 : ShortTree := (PL 4 1)
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [F] t559 = true := rfl
private def h561 : HereWit := (DF 4)
private theorem h561_ok : checkHereWit certSigmaS10Tbl st_3729 1 [T] h561 = true := rfl
private def h563 : HereWit := (DF 4)
private theorem h563_ok : checkHereWit certSigmaS10Tbl st_3729 1 [T,F] h563 = true := rfl
private def h565 : HereWit := (HS (SW 3867 0 2 0 0 [0,3,1,2,5,4,6,8,7]))
private theorem h565_ok : checkHereWit certSigmaS10Tbl st_3729 1 [T,F,F] h565 = true := rfl
private def t566 : ShortTree := PF
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [T,F,F,F] t566 = true := rfl
private def h568 : HereWit := (DF 4)
private theorem h568_ok : checkHereWit certSigmaS10Tbl st_3729 1 [T,F,F,T] h568 = true := rfl
private def t569 : ShortTree := (SN (some (DF 4)) (PL 2 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [T,F,F,T,F] t569 = true := rfl
private def t570 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 3868 0 2 0 0 [0,3,1,2,5,4,6,8,7]))) PF (SN (some (DF 2)) (SL (DF 4)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [T,F,F,T,T] t570 = true := rfl
private def t567 : ShortTree := SN (some h568) t569 t570
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [T,F,F,T] t567 = true := checkShortTree_node_of h568_ok t569_ok t570_ok
private def t564 : ShortTree := SN (some h565) t566 t567
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [T,F,F] t564 = true := checkShortTree_node_of h565_ok t566_ok t567_ok
private def t571 : ShortTree := (PL 4 1)
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [T,F,T] t571 = true := rfl
private def t562 : ShortTree := SN (some h563) t564 t571
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [T,F] t562 = true := checkShortTree_node_of h563_ok t564_ok t571_ok
private def t572 : ShortTree := (PL 4 1)
private theorem t572_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [T,T] t572 = true := rfl
private def t560 : ShortTree := SN (some h561) t562 t572
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [T] t560 = true := checkShortTree_node_of h561_ok t562_ok t572_ok
private def t558 : ShortTree := SN none t559 t560
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_3729 1 T [] t558 = true := checkShortTree_node_of rfl t559_ok t560_ok
private theorem st_3729_ok : ∃ st mv, certSigmaS10Tbl.get 3729 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3729) (mv := MF 1 T (LS (SW 2227 1 0 2 0 [4,3,5,0,2,1,6,8,7,9])) t558) rfl (checkSigmaMove_freeze_of rfl rfl t558_ok)

private def st_3730 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t574 : ShortTree := (PL 1 1)
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [F] t574 = true := rfl
private def h576 : HereWit := (DF 0)
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_3730 0 [T] h576 = true := rfl
private def h578 : HereWit := (DF 0)
private theorem h578_ok : checkHereWit certSigmaS10Tbl st_3730 0 [T,F] h578 = true := rfl
private def h580 : HereWit := (HS (SW 2198 2 1 0 0 [5,1,7,6,0,4,3,2]))
private theorem h580_ok : checkHereWit certSigmaS10Tbl st_3730 0 [T,F,F] h580 = true := rfl
private def t581 : ShortTree := PF
private theorem t581_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [T,F,F,F] t581 = true := rfl
private def h583 : HereWit := (DF 0)
private theorem h583_ok : checkHereWit certSigmaS10Tbl st_3730 0 [T,F,F,T] h583 = true := rfl
private def t584 : ShortTree := (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [T,F,F,T,F] t584 = true := rfl
private def t585 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 3869 2 1 0 0 [5,1,7,6,0,4,3,2]))) PF (SN (some (DF 0)) (SL (DF 0)) (PL 2 2))) PF) PF)) PF) PF)
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [T,F,F,T,T] t585 = true := rfl
private def t582 : ShortTree := SN (some h583) t584 t585
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [T,F,F,T] t582 = true := checkShortTree_node_of h583_ok t584_ok t585_ok
private def t579 : ShortTree := SN (some h580) t581 t582
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [T,F,F] t579 = true := checkShortTree_node_of h580_ok t581_ok t582_ok
private def t586 : ShortTree := (PL 0 0)
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [T,F,T] t586 = true := rfl
private def t577 : ShortTree := SN (some h578) t579 t586
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [T,F] t577 = true := checkShortTree_node_of h578_ok t579_ok t586_ok
private def t587 : ShortTree := (PL 0 0)
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [T,T] t587 = true := rfl
private def t575 : ShortTree := SN (some h576) t577 t587
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [T] t575 = true := checkShortTree_node_of h576_ok t577_ok t587_ok
private def t573 : ShortTree := SN none t574 t575
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_3730 0 T [] t573 = true := checkShortTree_node_of rfl t574_ok t575_ok
private theorem st_3730_ok : ∃ st mv, certSigmaS10Tbl.get 3730 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3730) (mv := MF 0 T (LS (SW 2180 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t573) rfl (checkSigmaMove_freeze_of rfl rfl t573_ok)

private def st_3731 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [T,F,T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 0)
private def t589 : ShortTree := (PL 1 1)
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [F] t589 = true := rfl
private def h591 : HereWit := (DF 0)
private theorem h591_ok : checkHereWit certSigmaS10Tbl st_3731 0 [T] h591 = true := rfl
private def h593 : HereWit := (DF 0)
private theorem h593_ok : checkHereWit certSigmaS10Tbl st_3731 0 [T,F] h593 = true := rfl
private def h595 : HereWit := (HS (SW 3871 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h595_ok : checkHereWit certSigmaS10Tbl st_3731 0 [T,F,F] h595 = true := rfl
private def t596 : ShortTree := PF
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [T,F,F,F] t596 = true := rfl
private def h598 : HereWit := (DF 0)
private theorem h598_ok : checkHereWit certSigmaS10Tbl st_3731 0 [T,F,F,T] h598 = true := rfl
private def t599 : ShortTree := (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [T,F,F,T,F] t599 = true := rfl
private def t600 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 3872 1 2 0 0 [2,0,3,4,1,6,7,5]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [T,F,F,T,T] t600 = true := rfl
private def t597 : ShortTree := SN (some h598) t599 t600
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [T,F,F,T] t597 = true := checkShortTree_node_of h598_ok t599_ok t600_ok
private def t594 : ShortTree := SN (some h595) t596 t597
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [T,F,F] t594 = true := checkShortTree_node_of h595_ok t596_ok t597_ok
private def t601 : ShortTree := (PL 0 0)
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [T,F,T] t601 = true := rfl
private def t592 : ShortTree := SN (some h593) t594 t601
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [T,F] t592 = true := checkShortTree_node_of h593_ok t594_ok t601_ok
private def t602 : ShortTree := (PL 0 0)
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [T,T] t602 = true := rfl
private def t590 : ShortTree := SN (some h591) t592 t602
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [T] t590 = true := checkShortTree_node_of h591_ok t592_ok t602_ok
private def t588 : ShortTree := SN none t589 t590
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_3731 0 T [] t588 = true := checkShortTree_node_of rfl t589_ok t590_ok
private theorem st_3731_ok : ∃ st mv, certSigmaS10Tbl.get 3731 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3731) (mv := MF 0 T (LS (SW 3870 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t588) rfl (checkSigmaMove_freeze_of rfl rfl t588_ok)

private def sl50 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl50_ok : checkSigmaMoveSlice certSigmaS10Tbl 3732 sl50 = true := rfl

private def sl51 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl51_ok : checkSigmaMoveSlice certSigmaS10Tbl 3733 sl51 = true := rfl

private def sl52 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl52_ok : checkSigmaMoveSlice certSigmaS10Tbl 3735 sl52 = true := rfl

private def st_3736 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F]] [] [F])] 0)
private def h605 : HereWit := (DF 0)
private theorem h605_ok : checkHereWit certSigmaS10Tbl st_3736 0 [F] h605 = true := rfl
private def t606 : ShortTree := (PR 0 0)
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [F,F] t606 = true := rfl
private def h608 : HereWit := (DF 0)
private theorem h608_ok : checkHereWit certSigmaS10Tbl st_3736 0 [T,F] h608 = true := rfl
private def t609 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 3874 1 2 0 0 [2,0,3,4,1,6,7,5]))) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [F,T,F] t609 = true := rfl
private def h611 : HereWit := (HS (SW 3875 1 2 0 0 [2,0,3,4,1,6,7,5]))
private theorem h611_ok : checkHereWit certSigmaS10Tbl st_3736 0 [T,T,F] h611 = true := rfl
private def h613 : HereWit := (HS (SW 3876 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h613_ok : checkHereWit certSigmaS10Tbl st_3736 0 [F,T,T,F] h613 = true := rfl
private def t614 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 3877 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [F,F,T,T,F] t614 = true := rfl
private def t615 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 0))) PF) PF)
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [T,F,T,T,F] t615 = true := rfl
private def t612 : ShortTree := SN (some h613) t614 t615
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [F,T,T,F] t612 = true := checkShortTree_node_of h613_ok t614_ok t615_ok
private def t616 : ShortTree := PF
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [T,T,T,F] t616 = true := rfl
private def t610 : ShortTree := SN (some h611) t612 t616
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [T,T,F] t610 = true := checkShortTree_node_of h611_ok t612_ok t616_ok
private def t607 : ShortTree := SN (some h608) t609 t610
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [T,F] t607 = true := checkShortTree_node_of h608_ok t609_ok t610_ok
private def t604 : ShortTree := SN (some h605) t606 t607
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [F] t604 = true := checkShortTree_node_of h605_ok t606_ok t607_ok
private def t617 : ShortTree := (PR 0 0)
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [T] t617 = true := rfl
private def t603 : ShortTree := SN none t604 t617
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_3736 0 F [] t603 = true := checkShortTree_node_of rfl t604_ok t617_ok
private theorem st_3736_ok : ∃ st mv, certSigmaS10Tbl.get 3736 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3736) (mv := MF 0 F (LS (SW 3873 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t603) rfl (checkSigmaMove_freeze_of rfl rfl t603_ok)

private def sl53 : List SigmaMove := [
  (MF 0 T (LS (SW 2071 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (HS (SW 3878 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 0)) (PL 0 0) (PL 3 2))))
]
private theorem sl53_ok : checkSigmaMoveSlice certSigmaS10Tbl 3737 sl53 = true := rfl

private def sl54 : List SigmaMove := [
  (MF 0 T (LS (SW 3879 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (HS (SW 3880 1 2 0 0 [0,2,3,4,1,5,6,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 0)) (PL 0 0) (PL 3 2))))
]
private theorem sl54_ok : checkSigmaMoveSlice certSigmaS10Tbl 3738 sl54 = true := rfl

private def sl55 : List SigmaMove := [
  (MF 1 T (LS (SW 3881 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (SN none (SN (some (HS (SW 3734 2 0 0 0 [4,6,7,5,0,3,2,1]))) (PL 2 1) (SN (some (DF 4)) (PL 6 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 6 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 5 1)))
]
private theorem sl55_ok : checkSigmaMoveSlice certSigmaS10Tbl 3739 sl55 = true := rfl

private def sl56 : List SigmaMove := [
  (MF 0 T (LS (SW 3882 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 7 1) (SN (some (DF 0)) (SN (some (HS (SW 3883 1 2 0 0 [0,1,2,3,4,6,5,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 7 1) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 0)) (PL 0 0) (PL 7 1))))
]
private theorem sl56_ok : checkSigmaMoveSlice certSigmaS10Tbl 3740 sl56 = true := rfl

private def sl57 : List SigmaMove := [
  (MF 1 T (LS (SW 3884 1 0 2 0 [4,3,5,0,2,1,6,8,7,9])) (SN none (SN (some (HS (SW 3781 0 2 0 0 [3,0,2,1,4,5,6,7,8]))) (PL 2 1) (SN (some (DF 4)) (PL 5 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 5 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 4 1)))
]
private theorem sl57_ok : checkSigmaMoveSlice certSigmaS10Tbl 3741 sl57 = true := rfl

private def sl58 : List SigmaMove := [
  (MF 0 T (LS (SW 3885 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (HS (SW 3777 1 2 0 0 [0,2,3,4,1,5,6,7]))) (PL 0 0) (SN (some (DF 0)) (PL 3 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 1 1)))
]
private theorem sl58_ok : checkSigmaMoveSlice certSigmaS10Tbl 3742 sl58 = true := rfl

private def sl59 : List SigmaMove := [
  (MF 0 T (LS (SW 3886 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (HS (SW 3778 1 2 0 0 [0,2,3,4,1,6,5,7]))) (PL 0 0) (SN (some (DF 0)) (PL 2 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 1 1)))
]
private theorem sl59_ok : checkSigmaMoveSlice certSigmaS10Tbl 3743 sl59 = true := rfl

private def st_3744 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F])] 0)
private def t618 : ShortTree := (SN none (PL 6 1) (SN (some (HS (SW 3762 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) (PL 3 1) (PL 7 1)) (PL 7 1))) (PL 7 1)) (PL 7 1)))
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_3744 1 T [] t618 = true := rfl
private theorem st_3744_ok : ∃ st mv, certSigmaS10Tbl.get 3744 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3744) (mv := MF 1 T (LD (BP 1 [(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 7 0),(DG 6 0),(DG 7 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(DR 4)])) t618) rfl (checkSigmaMove_freeze_of rfl rfl t618_ok)

private def st_3745 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T])] 0)
private def lst_3745 : SState := ⟨st_3745.frags, setBit4 st_3745.lmask 1⟩
private def d619_tl : List DesubTree := [(BS 1 [(DL 4),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)])]
private theorem d619_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3745 A0 1 F 3 d619_tl = true := rfl
private def d620 : DesubTree := (BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 7 0),(DG 6 0)])
private theorem d620_ok : checkDesubTree certSigmaS10Tbl lst_3745 (A0.setP 1 2) d620 = true := rfl
private def d619_l2 : List DesubTree := d620 :: d619_tl
private theorem d619_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3745 A0 1 F 2 d619_l2 = true := checkDesubChildren_cons_of d620_ok d619_tl_ok
private def d621 : DesubTree := (DR 4)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl lst_3745 (A0.setP 1 1) d621 = true := rfl
private def d619_l1 : List DesubTree := d621 :: d619_l2
private theorem d619_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3745 A0 1 F 1 d619_l1 = true := checkDesubChildren_cons_of d621_ok d619_l2_ok
private def d622 : DesubTree := (DR 4)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl lst_3745 (A0.setP 1 0) d622 = true := rfl
private def d619_l0 : List DesubTree := d622 :: d619_l1
private theorem d619_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3745 A0 1 F 0 d619_l0 = true := checkDesubChildren_cons_of d622_ok d619_l1_ok
private def d619 : DesubTree := BP 1 d619_l0
private theorem d619_ok : checkDesubTree certSigmaS10Tbl lst_3745 A0 d619 = true := checkDesubTree_branchP_of rfl d619_l0_ok
private def t623 : ShortTree := (SN none (PL 7 1) (SN (some (DF 6)) (PL 6 1) (PL 7 1)))
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_3745 1 T [] t623 = true := rfl
private theorem st_3745_ok : ∃ st mv, certSigmaS10Tbl.get 3745 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3745) (mv := MF 1 T (LD d619) t623) rfl (checkSigmaMove_freeze_of rfl d619_ok t623_ok)

private def st_3746 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,F,T]] [] [T])] 0)
private def lst_3746 : SState := ⟨st_3746.frags, setBit4 st_3746.lmask 1⟩
private def d624_tl : List DesubTree := [(BS 1 [(DL 4),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)])]
private theorem d624_tl_ok : checkDesubChildren certSigmaS10Tbl lst_3746 A0 1 F 3 d624_tl = true := rfl
private def d625 : DesubTree := (BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 7 0),(DG 6 0)])
private theorem d625_ok : checkDesubTree certSigmaS10Tbl lst_3746 (A0.setP 1 2) d625 = true := rfl
private def d624_l2 : List DesubTree := d625 :: d624_tl
private theorem d624_l2_ok : checkDesubChildren certSigmaS10Tbl lst_3746 A0 1 F 2 d624_l2 = true := checkDesubChildren_cons_of d625_ok d624_tl_ok
private def d626 : DesubTree := (DR 4)
private theorem d626_ok : checkDesubTree certSigmaS10Tbl lst_3746 (A0.setP 1 1) d626 = true := rfl
private def d624_l1 : List DesubTree := d626 :: d624_l2
private theorem d624_l1_ok : checkDesubChildren certSigmaS10Tbl lst_3746 A0 1 F 1 d624_l1 = true := checkDesubChildren_cons_of d626_ok d624_l2_ok
private def d627 : DesubTree := (DR 4)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl lst_3746 (A0.setP 1 0) d627 = true := rfl
private def d624_l0 : List DesubTree := d627 :: d624_l1
private theorem d624_l0_ok : checkDesubChildren certSigmaS10Tbl lst_3746 A0 1 F 0 d624_l0 = true := checkDesubChildren_cons_of d627_ok d624_l1_ok
private def d624 : DesubTree := BP 1 d624_l0
private theorem d624_ok : checkDesubTree certSigmaS10Tbl lst_3746 A0 d624 = true := checkDesubTree_branchP_of rfl d624_l0_ok
private def t628 : ShortTree := (SN none (PL 7 1) (SN (some (DF 3)) (PL 6 1) (PL 3 1)))
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_3746 1 T [] t628 = true := rfl
private theorem st_3746_ok : ∃ st mv, certSigmaS10Tbl.get 3746 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3746) (mv := MF 1 T (LD d624) t628) rfl (checkSigmaMove_freeze_of rfl d624_ok t628_ok)

private def sl60 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1)))
]
private theorem sl60_ok : checkSigmaMoveSlice certSigmaS10Tbl 3747 sl60 = true := rfl

private def sl61 : List SigmaMove := [
  (MF 0 T (LS (SW 3887 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (HS (SW 3754 1 0 0 0 [1,0,3,2,4]))) (PL 0 0) (SN (some (DF 1)) (PL 3 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 2 1)))
]
private theorem sl61_ok : checkSigmaMoveSlice certSigmaS10Tbl 3749 sl61 = true := rfl

private def sl62 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 2 1) (SN (some (HS (SW 3768 1 0 0 0 [1,2,0,3,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 1)) (PL 3 1))) (PL 1 0)) (PL 1 0))))
]
private theorem sl62_ok : checkSigmaMoveSlice certSigmaS10Tbl 3750 sl62 = true := rfl

private def sl63 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 5),(DL 5),(DL 6),(DL 6),(DL 5),(DL 6),(BP 1 [(DR 5),(DR 5),(DG 7 0),(DR 6),(DR 5),(DR 6),(DR 5),(DR 5),(DR 6)]),(DL 5),(DL 6),(DL 6),(DL 6)])) (SN none (PL 8 1) (SN (some (DF 6)) (PL 7 1) (PL 6 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 3 1) (SN (some (DF 1)) (PL 2 1) (PL 1 0))))
]
private theorem sl63_ok : checkSigmaMoveSlice certSigmaS10Tbl 3751 sl63 = true := rfl

private def sl64 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PR 0 0) (PR 4 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 3 1) (PL 4 1)))
]
private theorem sl64_ok : checkSigmaMoveSlice certSigmaS10Tbl 3753 sl64 = true := rfl

private def sl65 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl65_ok : checkSigmaMoveSlice certSigmaS10Tbl 3755 sl65 = true := rfl

private def st_3758 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0] [] [T,F] [T,T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1] [] [T,F] [T,T,F]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,T,F]] [] [T])] 0)
private def t629 : ShortTree := (SN none (SN (some (HS (SW 2343 1 0 0 0 [1,0,2,3,4]))) (PL 0 0) (SN (some (DF 1)) (PL 4 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 4 2) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 3 1))
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_3758 0 T [] t629 = true := rfl
private theorem st_3758_ok : ∃ st mv, certSigmaS10Tbl.get 3758 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3758) (mv := MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 2 0),(DL 0),(DG 2 0),(DL 1),(DL 0),(DL 1),(DG 3 0),(DL 1)]),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) t629) rfl (checkSigmaMove_freeze_of rfl rfl t629_ok)

private def sl66 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 2 0),(DL 0),(DG 2 0),(DL 1),(DL 0),(DL 1),(DG 3 0),(DL 1)]),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (PL 3 1) (PL 4 1)))
]
private theorem sl66_ok : checkSigmaMoveSlice certSigmaS10Tbl 3759 sl66 = true := rfl

private def st_3761 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F])] 0)
private def t630 : ShortTree := (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 5)) (PL 5 0) (SN (some (HS (SW 3888 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (PL 5 0) (PL 3 1)) (PL 3 1))) PF) PF))) (SN (some (HS (SW 3788 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) (PL 3 1) (PL 7 1)) (PL 7 1))) (PL 5 0)) (PL 5 0)))
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_3761 1 T [] t630 = true := rfl
private theorem st_3761_ok : ∃ st mv, certSigmaS10Tbl.get 3761 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3761) (mv := MF 1 T (LD (BS 1 [(DL 4),(DL 4),(DL 5),(DL 5),(DL 4),(DL 5),(BP 1 [(DG 7 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 7 0),(DR 4),(DR 4)]),(DL 4),(DL 5),(DL 5),(DL 5)])) t630) rfl (checkSigmaMove_freeze_of rfl rfl t630_ok)

private def sl67 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PR 0 0) (PR 2 0))),
  (MF 0 F (LD (BP 0 [(DR 2),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 2),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (PR 2 0) (PR 0 0)) PF))) (PR 0 0)) (PR 2 0))))
]
private theorem sl67_ok : checkSigmaMoveSlice certSigmaS10Tbl 3762 sl67 = true := rfl

private def sl68 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 0),(DR 0),(DG 4 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 3 1) (PL 4 1))),
  (MF 1 T (LS (SW 3889 1 0 0 0 [4,5,7,6,0,1,3,2])) (SN none (SN (some (HS (SW 3769 0 0 0 0 [0,4,1,2,3]))) (PL 4 0) (SN (some (DF 5)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 3 1) (PL 4 0)) (PL 4 0))) PF) PF))) (PL 7 1)))
]
private theorem sl68_ok : checkSigmaMoveSlice certSigmaS10Tbl 3764 sl68 = true := rfl

private def sl69 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PR 0 0) (PR 2 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 3)) (PL 0 0) (PL 3 1)) (PL 3 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PR 0 0) (PR 2 0)))
]
private theorem sl69_ok : checkSigmaMoveSlice certSigmaS10Tbl 3766 sl69 = true := rfl

private def sl70 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 4 1) (SN (some (DF 1)) (PL 2 0) (PL 1 0))))
]
private theorem sl70_ok : checkSigmaMoveSlice certSigmaS10Tbl 3769 sl70 = true := rfl

private def st_3770 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T] [F,F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 0)
private def t632 : ShortTree := (SN (some (DF 0)) (PL 2 2) (SN (some (DF 0)) (PL 0 0) (SN (some (HS (SW 3891 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF)))
private theorem t632_ok : checkShortTree certSigmaS10Tbl st_3770 0 T [F] t632 = true := rfl
private def t633 : ShortTree := (SN (some (HS (SW 3785 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 3892 2 1 0 0 [5,1,7,6,2,0,4,3]))) (SN (some (DF 0)) (PL 2 2) (PL 1 1)) (PL 1 1))) (PL 0 0)) (PL 0 0))
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_3770 0 T [T] t633 = true := rfl
private def t631 : ShortTree := SN none t632 t633
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_3770 0 T [] t631 = true := checkShortTree_node_of rfl t632_ok t633_ok
private theorem st_3770_ok : ∃ st mv, certSigmaS10Tbl.get 3770 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3770) (mv := MF 0 T (LS (SW 3890 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t631) rfl (checkSigmaMove_freeze_of rfl rfl t631_ok)

theorem sigmaS10P39_ok :
    ∀ i, 3574 ≤ i → i < 3771 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 3657
  · 
    by_cases h1 : i < 3611
    · 
      by_cases h2 : i < 3592
      · 
        by_cases h3 : i < 3583
        · 
          by_cases h4 : i < 3578
          · 
            by_cases h5 : i < 3576
            · 
              by_cases h6 : i < 3575
              · exact (by omega : 3574 = i) ▸ st_3574_ok
              · exact (by omega : 3575 = i) ▸ st_3575_ok
            · 
              by_cases h7 : i < 3577
              · exact (by omega : 3576 = i) ▸ st_3576_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 3578; omega)
          · 
            by_cases h8 : i < 3580
            · 
              by_cases h9 : i < 3579
              · exact (by omega : 3578 = i) ▸ st_3578_ok
              · exact (by omega : 3579 = i) ▸ st_3579_ok
            · 
              by_cases h10 : i < 3581
              · exact (by omega : 3580 = i) ▸ st_3580_ok
              · 
                by_cases h11 : i < 3582
                · exact (by omega : 3581 = i) ▸ st_3581_ok
                · exact (by omega : 3582 = i) ▸ st_3582_ok
        · 
          by_cases h12 : i < 3587
          · 
            by_cases h13 : i < 3585
            · 
              by_cases h14 : i < 3584
              · exact (by omega : 3583 = i) ▸ st_3583_ok
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 3585; omega)
            · 
              by_cases h15 : i < 3586
              · exact (by omega : 3585 = i) ▸ st_3585_ok
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 3587; omega)
          · 
            by_cases h16 : i < 3589
            · 
              by_cases h17 : i < 3588
              · exact (by omega : 3587 = i) ▸ st_3587_ok
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 3589; omega)
            · 
              by_cases h18 : i < 3590
              · exact (by omega : 3589 = i) ▸ st_3589_ok
              · 
                by_cases h19 : i < 3591
                · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 3591; omega)
                · exact (by omega : 3591 = i) ▸ st_3591_ok
      · 
        by_cases h20 : i < 3602
        · 
          by_cases h21 : i < 3597
          · 
            by_cases h22 : i < 3595
            · 
              by_cases h23 : i < 3594
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 3594; omega)
              · exact (by omega : 3594 = i) ▸ st_3594_ok
            · 
              by_cases h24 : i < 3596
              · exact (by omega : 3595 = i) ▸ st_3595_ok
              · exact (by omega : 3596 = i) ▸ st_3596_ok
          · 
            by_cases h25 : i < 3599
            · 
              by_cases h26 : i < 3598
              · exact (by omega : 3597 = i) ▸ st_3597_ok
              · exact (by omega : 3598 = i) ▸ st_3598_ok
            · 
              by_cases h27 : i < 3600
              · exact (by omega : 3599 = i) ▸ st_3599_ok
              · 
                by_cases h28 : i < 3601
                · exact (by omega : 3600 = i) ▸ st_3600_ok
                · exact (by omega : 3601 = i) ▸ st_3601_ok
        · 
          by_cases h29 : i < 3606
          · 
            by_cases h30 : i < 3604
            · 
              by_cases h31 : i < 3603
              · exact (by omega : 3602 = i) ▸ st_3602_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 3604; omega)
            · 
              by_cases h32 : i < 3605
              · exact (by omega : 3604 = i) ▸ st_3604_ok
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 3606; omega)
          · 
            by_cases h33 : i < 3608
            · 
              by_cases h34 : i < 3607
              · exact (by omega : 3606 = i) ▸ st_3606_ok
              · exact (by omega : 3607 = i) ▸ st_3607_ok
            · 
              by_cases h35 : i < 3609
              · exact (by omega : 3608 = i) ▸ st_3608_ok
              · 
                by_cases h36 : i < 3610
                · exact (by omega : 3609 = i) ▸ st_3609_ok
                · exact (by omega : 3610 = i) ▸ st_3610_ok
    · 
      by_cases h37 : i < 3632
      · 
        by_cases h38 : i < 3620
        · 
          by_cases h39 : i < 3615
          · 
            by_cases h40 : i < 3613
            · 
              by_cases h41 : i < 3612
              · exact (by omega : 3611 = i) ▸ st_3611_ok
              · exact (by omega : 3612 = i) ▸ st_3612_ok
            · 
              by_cases h42 : i < 3614
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 3614; omega)
              · exact (by omega : 3614 = i) ▸ st_3614_ok
          · 
            by_cases h43 : i < 3617
            · 
              by_cases h44 : i < 3616
              · exact (by omega : 3615 = i) ▸ st_3615_ok
              · exact (by omega : 3616 = i) ▸ st_3616_ok
            · 
              by_cases h45 : i < 3618
              · exact (by omega : 3617 = i) ▸ st_3617_ok
              · 
                by_cases h46 : i < 3619
                · exact (by omega : 3618 = i) ▸ st_3618_ok
                · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 3620; omega)
        · 
          by_cases h47 : i < 3625
          · 
            by_cases h48 : i < 3622
            · 
              by_cases h49 : i < 3621
              · exact (by omega : 3620 = i) ▸ st_3620_ok
              · exact (by omega : 3621 = i) ▸ st_3621_ok
            · 
              by_cases h50 : i < 3623
              · exact (by omega : 3622 = i) ▸ st_3622_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 3625; omega)
          · 
            by_cases h51 : i < 3629
            · 
              by_cases h52 : i < 3627
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 3627; omega)
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 3629; omega)
            · 
              by_cases h53 : i < 3630
              · exact (by omega : 3629 = i) ▸ st_3629_ok
              · 
                by_cases h54 : i < 3631
                · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 3631; omega)
                · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 3632; omega)
      · 
        by_cases h55 : i < 3642
        · 
          by_cases h56 : i < 3637
          · 
            by_cases h57 : i < 3635
            · 
              by_cases h58 : i < 3633
              · exact (by omega : 3632 = i) ▸ st_3632_ok
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 3635; omega)
            · 
              by_cases h59 : i < 3636
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 3636; omega)
              · exact (by omega : 3636 = i) ▸ st_3636_ok
          · 
            by_cases h60 : i < 3639
            · 
              by_cases h61 : i < 3638
              · exact (by omega : 3637 = i) ▸ st_3637_ok
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 3639; omega)
            · 
              by_cases h62 : i < 3640
              · exact (by omega : 3639 = i) ▸ st_3639_ok
              · 
                by_cases h63 : i < 3641
                · exact (by omega : 3640 = i) ▸ st_3640_ok
                · exact (by omega : 3641 = i) ▸ st_3641_ok
        · 
          by_cases h64 : i < 3652
          · 
            by_cases h65 : i < 3647
            · 
              by_cases h66 : i < 3646
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 3646; omega)
              · exact (by omega : 3646 = i) ▸ st_3646_ok
            · 
              by_cases h67 : i < 3648
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 3648; omega)
              · 
                by_cases h68 : i < 3650
                · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 3650; omega)
                · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 3652; omega)
          · 
            by_cases h69 : i < 3654
            · 
              by_cases h70 : i < 3653
              · exact (by omega : 3652 = i) ▸ st_3652_ok
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 3654; omega)
            · 
              by_cases h71 : i < 3655
              · exact (by omega : 3654 = i) ▸ st_3654_ok
              · 
                by_cases h72 : i < 3656
                · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 3656; omega)
                · exact (by omega : 3656 = i) ▸ st_3656_ok
  · 
    by_cases h73 : i < 3723
    · 
      by_cases h74 : i < 3690
      · 
        by_cases h75 : i < 3674
        · 
          by_cases h76 : i < 3662
          · 
            by_cases h77 : i < 3660
            · 
              by_cases h78 : i < 3659
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 3659; omega)
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 3660; omega)
            · 
              by_cases h79 : i < 3661
              · exact (by omega : 3660 = i) ▸ st_3660_ok
              · exact (by omega : 3661 = i) ▸ st_3661_ok
          · 
            by_cases h80 : i < 3665
            · 
              by_cases h81 : i < 3663
              · exact (by omega : 3662 = i) ▸ st_3662_ok
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 3665; omega)
            · 
              by_cases h82 : i < 3668
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 3668; omega)
              · 
                by_cases h83 : i < 3671
                · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 3671; omega)
                · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 3674; omega)
        · 
          by_cases h84 : i < 3684
          · 
            by_cases h85 : i < 3680
            · 
              by_cases h86 : i < 3677
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 3677; omega)
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 3680; omega)
            · 
              by_cases h87 : i < 3682
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 3682; omega)
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 3684; omega)
          · 
            by_cases h88 : i < 3686
            · 
              by_cases h89 : i < 3685
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 3685; omega)
              · exact (by omega : 3685 = i) ▸ st_3685_ok
            · 
              by_cases h90 : i < 3687
              · exact (by omega : 3686 = i) ▸ st_3686_ok
              · 
                by_cases h91 : i < 3689
                · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 3689; omega)
                · exact (by omega : 3689 = i) ▸ st_3689_ok
      · 
        by_cases h92 : i < 3708
        · 
          by_cases h93 : i < 3696
          · 
            by_cases h94 : i < 3694
            · 
              by_cases h95 : i < 3692
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 3692; omega)
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 3694; omega)
            · 
              by_cases h96 : i < 3695
              · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 3695; omega)
              · exact (by omega : 3695 = i) ▸ st_3695_ok
          · 
            by_cases h97 : i < 3700
            · 
              by_cases h98 : i < 3698
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 3698; omega)
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 3700; omega)
            · 
              by_cases h99 : i < 3701
              · exact (by omega : 3700 = i) ▸ st_3700_ok
              · 
                by_cases h100 : i < 3705
                · exact sigma_step_of_checkMoveSlice sl41_ok i (by omega) (by change i < 3705; omega)
                · exact sigma_step_of_checkMoveSlice sl42_ok i (by omega) (by change i < 3708; omega)
        · 
          by_cases h101 : i < 3715
          · 
            by_cases h102 : i < 3711
            · 
              by_cases h103 : i < 3710
              · exact sigma_step_of_checkMoveSlice sl43_ok i (by omega) (by change i < 3710; omega)
              · exact (by omega : 3710 = i) ▸ st_3710_ok
            · 
              by_cases h104 : i < 3712
              · exact sigma_step_of_checkMoveSlice sl44_ok i (by omega) (by change i < 3712; omega)
              · 
                by_cases h105 : i < 3713
                · exact (by omega : 3712 = i) ▸ st_3712_ok
                · exact sigma_step_of_checkMoveSlice sl45_ok i (by omega) (by change i < 3715; omega)
          · 
            by_cases h106 : i < 3720
            · 
              by_cases h107 : i < 3717
              · exact sigma_step_of_checkMoveSlice sl46_ok i (by omega) (by change i < 3717; omega)
              · exact sigma_step_of_checkMoveSlice sl47_ok i (by omega) (by change i < 3720; omega)
            · 
              by_cases h108 : i < 3721
              · exact (by omega : 3720 = i) ▸ st_3720_ok
              · 
                by_cases h109 : i < 3722
                · exact (by omega : 3721 = i) ▸ st_3721_ok
                · exact (by omega : 3722 = i) ▸ st_3722_ok
    · 
      by_cases h110 : i < 3742
      · 
        by_cases h111 : i < 3732
        · 
          by_cases h112 : i < 3727
          · 
            by_cases h113 : i < 3725
            · 
              by_cases h114 : i < 3724
              · exact sigma_step_of_checkMoveSlice sl48_ok i (by omega) (by change i < 3724; omega)
              · exact sigma_step_of_checkMoveSlice sl49_ok i (by omega) (by change i < 3725; omega)
            · 
              by_cases h115 : i < 3726
              · exact (by omega : 3725 = i) ▸ st_3725_ok
              · exact (by omega : 3726 = i) ▸ st_3726_ok
          · 
            by_cases h116 : i < 3729
            · 
              by_cases h117 : i < 3728
              · exact (by omega : 3727 = i) ▸ st_3727_ok
              · exact (by omega : 3728 = i) ▸ st_3728_ok
            · 
              by_cases h118 : i < 3730
              · exact (by omega : 3729 = i) ▸ st_3729_ok
              · 
                by_cases h119 : i < 3731
                · exact (by omega : 3730 = i) ▸ st_3730_ok
                · exact (by omega : 3731 = i) ▸ st_3731_ok
        · 
          by_cases h120 : i < 3737
          · 
            by_cases h121 : i < 3735
            · 
              by_cases h122 : i < 3733
              · exact sigma_step_of_checkMoveSlice sl50_ok i (by omega) (by change i < 3733; omega)
              · exact sigma_step_of_checkMoveSlice sl51_ok i (by omega) (by change i < 3735; omega)
            · 
              by_cases h123 : i < 3736
              · exact sigma_step_of_checkMoveSlice sl52_ok i (by omega) (by change i < 3736; omega)
              · exact (by omega : 3736 = i) ▸ st_3736_ok
          · 
            by_cases h124 : i < 3739
            · 
              by_cases h125 : i < 3738
              · exact sigma_step_of_checkMoveSlice sl53_ok i (by omega) (by change i < 3738; omega)
              · exact sigma_step_of_checkMoveSlice sl54_ok i (by omega) (by change i < 3739; omega)
            · 
              by_cases h126 : i < 3740
              · exact sigma_step_of_checkMoveSlice sl55_ok i (by omega) (by change i < 3740; omega)
              · 
                by_cases h127 : i < 3741
                · exact sigma_step_of_checkMoveSlice sl56_ok i (by omega) (by change i < 3741; omega)
                · exact sigma_step_of_checkMoveSlice sl57_ok i (by omega) (by change i < 3742; omega)
      · 
        by_cases h128 : i < 3753
        · 
          by_cases h129 : i < 3746
          · 
            by_cases h130 : i < 3744
            · 
              by_cases h131 : i < 3743
              · exact sigma_step_of_checkMoveSlice sl58_ok i (by omega) (by change i < 3743; omega)
              · exact sigma_step_of_checkMoveSlice sl59_ok i (by omega) (by change i < 3744; omega)
            · 
              by_cases h132 : i < 3745
              · exact (by omega : 3744 = i) ▸ st_3744_ok
              · exact (by omega : 3745 = i) ▸ st_3745_ok
          · 
            by_cases h133 : i < 3749
            · 
              by_cases h134 : i < 3747
              · exact (by omega : 3746 = i) ▸ st_3746_ok
              · exact sigma_step_of_checkMoveSlice sl60_ok i (by omega) (by change i < 3749; omega)
            · 
              by_cases h135 : i < 3750
              · exact sigma_step_of_checkMoveSlice sl61_ok i (by omega) (by change i < 3750; omega)
              · 
                by_cases h136 : i < 3751
                · exact sigma_step_of_checkMoveSlice sl62_ok i (by omega) (by change i < 3751; omega)
                · exact sigma_step_of_checkMoveSlice sl63_ok i (by omega) (by change i < 3753; omega)
        · 
          by_cases h137 : i < 3762
          · 
            by_cases h138 : i < 3758
            · 
              by_cases h139 : i < 3755
              · exact sigma_step_of_checkMoveSlice sl64_ok i (by omega) (by change i < 3755; omega)
              · exact sigma_step_of_checkMoveSlice sl65_ok i (by omega) (by change i < 3758; omega)
            · 
              by_cases h140 : i < 3759
              · exact (by omega : 3758 = i) ▸ st_3758_ok
              · 
                by_cases h141 : i < 3761
                · exact sigma_step_of_checkMoveSlice sl66_ok i (by omega) (by change i < 3761; omega)
                · exact (by omega : 3761 = i) ▸ st_3761_ok
          · 
            by_cases h142 : i < 3766
            · 
              by_cases h143 : i < 3764
              · exact sigma_step_of_checkMoveSlice sl67_ok i (by omega) (by change i < 3764; omega)
              · exact sigma_step_of_checkMoveSlice sl68_ok i (by omega) (by change i < 3766; omega)
            · 
              by_cases h144 : i < 3769
              · exact sigma_step_of_checkMoveSlice sl69_ok i (by omega) (by change i < 3769; omega)
              · 
                by_cases h145 : i < 3770
                · exact sigma_step_of_checkMoveSlice sl70_ok i (by omega) (by change i < 3770; omega)
                · exact (by omega : 3770 = i) ▸ st_3770_ok

end SigmaS10P39

end XYXAvoid
