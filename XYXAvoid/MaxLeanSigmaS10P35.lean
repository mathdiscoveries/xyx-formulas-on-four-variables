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
# Pure-Kernel `W_sigma` Verification Part 35 for `S10` (states 3123..3227)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P35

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

private def st_3123 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d0_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl st_3123 A0 0 T 1 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3721 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 3722 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl st_3123 (A0.setS 0 0) 0 F 6 d1_tl = true := rfl
private def d2 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3720 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 1372 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d2_ok : checkDesubTree certSigmaS10Tbl st_3123 ((A0.setS 0 0).setP 0 5) d2 = true := rfl
private def d1_l5 : List DesubTree := d2 :: d1_tl
private theorem d1_l5_ok : checkDesubChildren certSigmaS10Tbl st_3123 (A0.setS 0 0) 0 F 5 d1_l5 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DR 0)
private theorem d3_ok : checkDesubTree certSigmaS10Tbl st_3123 ((A0.setS 0 0).setP 0 4) d3 = true := rfl
private def d1_l4 : List DesubTree := d3 :: d1_l5
private theorem d1_l4_ok : checkDesubChildren certSigmaS10Tbl st_3123 (A0.setS 0 0) 0 F 4 d1_l4 = true := checkDesubChildren_cons_of d3_ok d1_l5_ok
private def d4 : DesubTree := (DR 0)
private theorem d4_ok : checkDesubTree certSigmaS10Tbl st_3123 ((A0.setS 0 0).setP 0 3) d4 = true := rfl
private def d1_l3 : List DesubTree := d4 :: d1_l4
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl st_3123 (A0.setS 0 0) 0 F 3 d1_l3 = true := checkDesubChildren_cons_of d4_ok d1_l4_ok
private def d5 : DesubTree := (DR 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl st_3123 ((A0.setS 0 0).setP 0 2) d5 = true := rfl
private def d1_l2 : List DesubTree := d5 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl st_3123 (A0.setS 0 0) 0 F 2 d1_l2 = true := checkDesubChildren_cons_of d5_ok d1_l3_ok
private def d6 : DesubTree := (DR 0)
private theorem d6_ok : checkDesubTree certSigmaS10Tbl st_3123 ((A0.setS 0 0).setP 0 1) d6 = true := rfl
private def d1_l1 : List DesubTree := d6 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl st_3123 (A0.setS 0 0) 0 F 1 d1_l1 = true := checkDesubChildren_cons_of d6_ok d1_l2_ok
private def d7 : DesubTree := (DR 0)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl st_3123 ((A0.setS 0 0).setP 0 0) d7 = true := rfl
private def d1_l0 : List DesubTree := d7 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl st_3123 (A0.setS 0 0) 0 F 0 d1_l0 = true := checkDesubChildren_cons_of d7_ok d1_l1_ok
private def d1 : DesubTree := BP 0 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl st_3123 (A0.setS 0 0) d1 = true := checkDesubTree_branchP_of rfl d1_l0_ok
private def d0_l0 : List DesubTree := d1 :: d0_tl
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl st_3123 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl st_3123 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private theorem st_3123_ok : ∃ st mv, certSigmaS10Tbl.get 3123 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3123) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_3124 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d8_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d8_tl_ok : checkDesubChildren certSigmaS10Tbl st_3124 A0 0 T 1 d8_tl = true := rfl
private def d9_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 718 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 719 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d9_tl_ok : checkDesubChildren certSigmaS10Tbl st_3124 (A0.setS 0 0) 0 F 6 d9_tl = true := rfl
private def d10 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 716 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 717 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d10_ok : checkDesubTree certSigmaS10Tbl st_3124 ((A0.setS 0 0).setP 0 5) d10 = true := rfl
private def d9_l5 : List DesubTree := d10 :: d9_tl
private theorem d9_l5_ok : checkDesubChildren certSigmaS10Tbl st_3124 (A0.setS 0 0) 0 F 5 d9_l5 = true := checkDesubChildren_cons_of d10_ok d9_tl_ok
private def d11 : DesubTree := (DR 0)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl st_3124 ((A0.setS 0 0).setP 0 4) d11 = true := rfl
private def d9_l4 : List DesubTree := d11 :: d9_l5
private theorem d9_l4_ok : checkDesubChildren certSigmaS10Tbl st_3124 (A0.setS 0 0) 0 F 4 d9_l4 = true := checkDesubChildren_cons_of d11_ok d9_l5_ok
private def d12 : DesubTree := (DR 0)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl st_3124 ((A0.setS 0 0).setP 0 3) d12 = true := rfl
private def d9_l3 : List DesubTree := d12 :: d9_l4
private theorem d9_l3_ok : checkDesubChildren certSigmaS10Tbl st_3124 (A0.setS 0 0) 0 F 3 d9_l3 = true := checkDesubChildren_cons_of d12_ok d9_l4_ok
private def d13 : DesubTree := (DR 0)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl st_3124 ((A0.setS 0 0).setP 0 2) d13 = true := rfl
private def d9_l2 : List DesubTree := d13 :: d9_l3
private theorem d9_l2_ok : checkDesubChildren certSigmaS10Tbl st_3124 (A0.setS 0 0) 0 F 2 d9_l2 = true := checkDesubChildren_cons_of d13_ok d9_l3_ok
private def d14 : DesubTree := (DR 0)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl st_3124 ((A0.setS 0 0).setP 0 1) d14 = true := rfl
private def d9_l1 : List DesubTree := d14 :: d9_l2
private theorem d9_l1_ok : checkDesubChildren certSigmaS10Tbl st_3124 (A0.setS 0 0) 0 F 1 d9_l1 = true := checkDesubChildren_cons_of d14_ok d9_l2_ok
private def d15 : DesubTree := (DR 0)
private theorem d15_ok : checkDesubTree certSigmaS10Tbl st_3124 ((A0.setS 0 0).setP 0 0) d15 = true := rfl
private def d9_l0 : List DesubTree := d15 :: d9_l1
private theorem d9_l0_ok : checkDesubChildren certSigmaS10Tbl st_3124 (A0.setS 0 0) 0 F 0 d9_l0 = true := checkDesubChildren_cons_of d15_ok d9_l1_ok
private def d9 : DesubTree := BP 0 d9_l0
private theorem d9_ok : checkDesubTree certSigmaS10Tbl st_3124 (A0.setS 0 0) d9 = true := checkDesubTree_branchP_of rfl d9_l0_ok
private def d8_l0 : List DesubTree := d9 :: d8_tl
private theorem d8_l0_ok : checkDesubChildren certSigmaS10Tbl st_3124 A0 0 T 0 d8_l0 = true := checkDesubChildren_cons_of d9_ok d8_tl_ok
private def d8 : DesubTree := BS 0 d8_l0
private theorem d8_ok : checkDesubTree certSigmaS10Tbl st_3124 A0 d8 = true := checkDesubTree_branchS_of rfl d8_l0_ok
private theorem st_3124_ok : ∃ st mv, certSigmaS10Tbl.get 3124 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3124) (mv := MD d8) rfl (checkSigmaMove_desub_of rfl d8_ok)

private def st_3125 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d16_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d16_tl_ok : checkDesubChildren certSigmaS10Tbl st_3125 A0 0 T 1 d16_tl = true := rfl
private def d17_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1376 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 3725 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d17_tl_ok : checkDesubChildren certSigmaS10Tbl st_3125 (A0.setS 0 0) 0 F 6 d17_tl = true := rfl
private def d18 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3723 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 3724 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d18_ok : checkDesubTree certSigmaS10Tbl st_3125 ((A0.setS 0 0).setP 0 5) d18 = true := rfl
private def d17_l5 : List DesubTree := d18 :: d17_tl
private theorem d17_l5_ok : checkDesubChildren certSigmaS10Tbl st_3125 (A0.setS 0 0) 0 F 5 d17_l5 = true := checkDesubChildren_cons_of d18_ok d17_tl_ok
private def d19 : DesubTree := (DR 0)
private theorem d19_ok : checkDesubTree certSigmaS10Tbl st_3125 ((A0.setS 0 0).setP 0 4) d19 = true := rfl
private def d17_l4 : List DesubTree := d19 :: d17_l5
private theorem d17_l4_ok : checkDesubChildren certSigmaS10Tbl st_3125 (A0.setS 0 0) 0 F 4 d17_l4 = true := checkDesubChildren_cons_of d19_ok d17_l5_ok
private def d20 : DesubTree := (DR 0)
private theorem d20_ok : checkDesubTree certSigmaS10Tbl st_3125 ((A0.setS 0 0).setP 0 3) d20 = true := rfl
private def d17_l3 : List DesubTree := d20 :: d17_l4
private theorem d17_l3_ok : checkDesubChildren certSigmaS10Tbl st_3125 (A0.setS 0 0) 0 F 3 d17_l3 = true := checkDesubChildren_cons_of d20_ok d17_l4_ok
private def d21 : DesubTree := (DR 0)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl st_3125 ((A0.setS 0 0).setP 0 2) d21 = true := rfl
private def d17_l2 : List DesubTree := d21 :: d17_l3
private theorem d17_l2_ok : checkDesubChildren certSigmaS10Tbl st_3125 (A0.setS 0 0) 0 F 2 d17_l2 = true := checkDesubChildren_cons_of d21_ok d17_l3_ok
private def d22 : DesubTree := (DR 0)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl st_3125 ((A0.setS 0 0).setP 0 1) d22 = true := rfl
private def d17_l1 : List DesubTree := d22 :: d17_l2
private theorem d17_l1_ok : checkDesubChildren certSigmaS10Tbl st_3125 (A0.setS 0 0) 0 F 1 d17_l1 = true := checkDesubChildren_cons_of d22_ok d17_l2_ok
private def d23 : DesubTree := (DR 0)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl st_3125 ((A0.setS 0 0).setP 0 0) d23 = true := rfl
private def d17_l0 : List DesubTree := d23 :: d17_l1
private theorem d17_l0_ok : checkDesubChildren certSigmaS10Tbl st_3125 (A0.setS 0 0) 0 F 0 d17_l0 = true := checkDesubChildren_cons_of d23_ok d17_l1_ok
private def d17 : DesubTree := BP 0 d17_l0
private theorem d17_ok : checkDesubTree certSigmaS10Tbl st_3125 (A0.setS 0 0) d17 = true := checkDesubTree_branchP_of rfl d17_l0_ok
private def d16_l0 : List DesubTree := d17 :: d16_tl
private theorem d16_l0_ok : checkDesubChildren certSigmaS10Tbl st_3125 A0 0 T 0 d16_l0 = true := checkDesubChildren_cons_of d17_ok d16_tl_ok
private def d16 : DesubTree := BS 0 d16_l0
private theorem d16_ok : checkDesubTree certSigmaS10Tbl st_3125 A0 d16 = true := checkDesubTree_branchS_of rfl d16_l0_ok
private theorem st_3125_ok : ∃ st mv, certSigmaS10Tbl.get 3125 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3125) (mv := MD d16) rfl (checkSigmaMove_desub_of rfl d16_ok)

private def st_3126 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] [])] 7)
private def d24_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d24_tl_ok : checkDesubChildren certSigmaS10Tbl st_3126 A0 0 T 1 d24_tl = true := rfl
private def d25_tl : List DesubTree := []
private theorem d25_tl_ok : checkDesubChildren certSigmaS10Tbl st_3126 (A0.setS 0 0) 2 F 9 d25_tl = true := rfl
private def d26_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DN (SW 720 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d26_tl_ok : checkDesubChildren certSigmaS10Tbl st_3126 ((A0.setS 0 0).setP 2 8) 1 T 0 d26_tl = true := rfl
private def d26 : DesubTree := BS 1 d26_tl
private theorem d26_ok : checkDesubTree certSigmaS10Tbl st_3126 ((A0.setS 0 0).setP 2 8) d26 = true := checkDesubTree_branchS_of rfl d26_tl_ok
private def d25_l8 : List DesubTree := d26 :: d25_tl
private theorem d25_l8_ok : checkDesubChildren certSigmaS10Tbl st_3126 (A0.setS 0 0) 2 F 8 d25_l8 = true := checkDesubChildren_cons_of d26_ok d25_tl_ok
private def d27 : DesubTree := (DG 3 1)
private theorem d27_ok : checkDesubTree certSigmaS10Tbl st_3126 ((A0.setS 0 0).setP 2 7) d27 = true := rfl
private def d25_l7 : List DesubTree := d27 :: d25_l8
private theorem d25_l7_ok : checkDesubChildren certSigmaS10Tbl st_3126 (A0.setS 0 0) 2 F 7 d25_l7 = true := checkDesubChildren_cons_of d27_ok d25_l8_ok
private def d28 : DesubTree := (DG 3 1)
private theorem d28_ok : checkDesubTree certSigmaS10Tbl st_3126 ((A0.setS 0 0).setP 2 6) d28 = true := rfl
private def d25_l6 : List DesubTree := d28 :: d25_l7
private theorem d25_l6_ok : checkDesubChildren certSigmaS10Tbl st_3126 (A0.setS 0 0) 2 F 6 d25_l6 = true := checkDesubChildren_cons_of d28_ok d25_l7_ok
private def d29 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 9 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d29_ok : checkDesubTree certSigmaS10Tbl st_3126 ((A0.setS 0 0).setP 2 5) d29 = true := rfl
private def d25_l5 : List DesubTree := d29 :: d25_l6
private theorem d25_l5_ok : checkDesubChildren certSigmaS10Tbl st_3126 (A0.setS 0 0) 2 F 5 d25_l5 = true := checkDesubChildren_cons_of d29_ok d25_l6_ok
private def d30 : DesubTree := (DG 3 1)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl st_3126 ((A0.setS 0 0).setP 2 4) d30 = true := rfl
private def d25_l4 : List DesubTree := d30 :: d25_l5
private theorem d25_l4_ok : checkDesubChildren certSigmaS10Tbl st_3126 (A0.setS 0 0) 2 F 4 d25_l4 = true := checkDesubChildren_cons_of d30_ok d25_l5_ok
private def d31 : DesubTree := (DG 3 1)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl st_3126 ((A0.setS 0 0).setP 2 3) d31 = true := rfl
private def d25_l3 : List DesubTree := d31 :: d25_l4
private theorem d25_l3_ok : checkDesubChildren certSigmaS10Tbl st_3126 (A0.setS 0 0) 2 F 3 d25_l3 = true := checkDesubChildren_cons_of d31_ok d25_l4_ok
private def d32 : DesubTree := (DG 3 1)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl st_3126 ((A0.setS 0 0).setP 2 2) d32 = true := rfl
private def d25_l2 : List DesubTree := d32 :: d25_l3
private theorem d25_l2_ok : checkDesubChildren certSigmaS10Tbl st_3126 (A0.setS 0 0) 2 F 2 d25_l2 = true := checkDesubChildren_cons_of d32_ok d25_l3_ok
private def d33 : DesubTree := (DG 3 1)
private theorem d33_ok : checkDesubTree certSigmaS10Tbl st_3126 ((A0.setS 0 0).setP 2 1) d33 = true := rfl
private def d25_l1 : List DesubTree := d33 :: d25_l2
private theorem d25_l1_ok : checkDesubChildren certSigmaS10Tbl st_3126 (A0.setS 0 0) 2 F 1 d25_l1 = true := checkDesubChildren_cons_of d33_ok d25_l2_ok
private def d34 : DesubTree := (DG 3 1)
private theorem d34_ok : checkDesubTree certSigmaS10Tbl st_3126 ((A0.setS 0 0).setP 2 0) d34 = true := rfl
private def d25_l0 : List DesubTree := d34 :: d25_l1
private theorem d25_l0_ok : checkDesubChildren certSigmaS10Tbl st_3126 (A0.setS 0 0) 2 F 0 d25_l0 = true := checkDesubChildren_cons_of d34_ok d25_l1_ok
private def d25 : DesubTree := BP 2 d25_l0
private theorem d25_ok : checkDesubTree certSigmaS10Tbl st_3126 (A0.setS 0 0) d25 = true := checkDesubTree_branchP_of rfl d25_l0_ok
private def d24_l0 : List DesubTree := d25 :: d24_tl
private theorem d24_l0_ok : checkDesubChildren certSigmaS10Tbl st_3126 A0 0 T 0 d24_l0 = true := checkDesubChildren_cons_of d25_ok d24_tl_ok
private def d24 : DesubTree := BS 0 d24_l0
private theorem d24_ok : checkDesubTree certSigmaS10Tbl st_3126 A0 d24 = true := checkDesubTree_branchS_of rfl d24_l0_ok
private theorem st_3126_ok : ∃ st mv, certSigmaS10Tbl.get 3126 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3126) (mv := MD d24) rfl (checkSigmaMove_desub_of rfl d24_ok)

private def st_3127 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d35_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 6 0),(DG 3 1),(DG 3 1),(DN (SW 721 1 0 0 0 [4,6,7,5,0,3,1,2]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d35_tl_ok : checkDesubChildren certSigmaS10Tbl st_3127 A0 0 T 0 d35_tl = true := rfl
private def d35 : DesubTree := BS 0 d35_tl
private theorem d35_ok : checkDesubTree certSigmaS10Tbl st_3127 A0 d35 = true := checkDesubTree_branchS_of rfl d35_tl_ok
private theorem st_3127_ok : ∃ st mv, certSigmaS10Tbl.get 3127 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3127) (mv := MD d35) rfl (checkSigmaMove_desub_of rfl d35_ok)

private def st_3128 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d36_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d36_tl_ok : checkDesubChildren certSigmaS10Tbl st_3128 A0 0 T 1 d36_tl = true := rfl
private def d37_tl : List DesubTree := []
private theorem d37_tl_ok : checkDesubChildren certSigmaS10Tbl st_3128 (A0.setS 0 0) 2 F 9 d37_tl = true := rfl
private def d38_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d38_tl_ok : checkDesubChildren certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 8) 1 T 1 d38_tl = true := rfl
private def d39_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3729 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 3731 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d39_tl_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 6 d39_tl = true := rfl
private def d40 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3727 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 3728 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d40_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 5) d40 = true := rfl
private def d39_l5 : List DesubTree := d40 :: d39_tl
private theorem d39_l5_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 5 d39_l5 = true := checkDesubChildren_cons_of d40_ok d39_tl_ok
private def d41 : DesubTree := (DR 0)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 4) d41 = true := rfl
private def d39_l4 : List DesubTree := d41 :: d39_l5
private theorem d39_l4_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 4 d39_l4 = true := checkDesubChildren_cons_of d41_ok d39_l5_ok
private def d42 : DesubTree := (DR 0)
private theorem d42_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 3) d42 = true := rfl
private def d39_l3 : List DesubTree := d42 :: d39_l4
private theorem d39_l3_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 3 d39_l3 = true := checkDesubChildren_cons_of d42_ok d39_l4_ok
private def d43 : DesubTree := (DR 0)
private theorem d43_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 2) d43 = true := rfl
private def d39_l2 : List DesubTree := d43 :: d39_l3
private theorem d39_l2_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 2 d39_l2 = true := checkDesubChildren_cons_of d43_ok d39_l3_ok
private def d44 : DesubTree := (DR 0)
private theorem d44_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 1) d44 = true := rfl
private def d39_l1 : List DesubTree := d44 :: d39_l2
private theorem d39_l1_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 1 d39_l1 = true := checkDesubChildren_cons_of d44_ok d39_l2_ok
private def d45 : DesubTree := (DR 0)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 0) d45 = true := rfl
private def d39_l0 : List DesubTree := d45 :: d39_l1
private theorem d39_l0_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 0 d39_l0 = true := checkDesubChildren_cons_of d45_ok d39_l1_ok
private def d39 : DesubTree := BP 0 d39_l0
private theorem d39_ok : checkDesubTree certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 8).setS 1 0) d39 = true := checkDesubTree_branchP_of rfl d39_l0_ok
private def d38_l0 : List DesubTree := d39 :: d38_tl
private theorem d38_l0_ok : checkDesubChildren certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 8) 1 T 0 d38_l0 = true := checkDesubChildren_cons_of d39_ok d38_tl_ok
private def d38 : DesubTree := BS 1 d38_l0
private theorem d38_ok : checkDesubTree certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 8) d38 = true := checkDesubTree_branchS_of rfl d38_l0_ok
private def d37_l8 : List DesubTree := d38 :: d37_tl
private theorem d37_l8_ok : checkDesubChildren certSigmaS10Tbl st_3128 (A0.setS 0 0) 2 F 8 d37_l8 = true := checkDesubChildren_cons_of d38_ok d37_tl_ok
private def d46 : DesubTree := (DG 3 1)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 7) d46 = true := rfl
private def d37_l7 : List DesubTree := d46 :: d37_l8
private theorem d37_l7_ok : checkDesubChildren certSigmaS10Tbl st_3128 (A0.setS 0 0) 2 F 7 d37_l7 = true := checkDesubChildren_cons_of d46_ok d37_l8_ok
private def d47 : DesubTree := (DG 3 1)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 6) d47 = true := rfl
private def d37_l6 : List DesubTree := d47 :: d37_l7
private theorem d37_l6_ok : checkDesubChildren certSigmaS10Tbl st_3128 (A0.setS 0 0) 2 F 6 d37_l6 = true := checkDesubChildren_cons_of d47_ok d37_l7_ok
private def d48_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d48_tl_ok : checkDesubChildren certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 5) 1 T 1 d48_tl = true := rfl
private def d49_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 1141 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 3730 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d49_tl_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 6 d49_tl = true := rfl
private def d50 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3726 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 1154 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d50_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 5) d50 = true := rfl
private def d49_l5 : List DesubTree := d50 :: d49_tl
private theorem d49_l5_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 5 d49_l5 = true := checkDesubChildren_cons_of d50_ok d49_tl_ok
private def d51 : DesubTree := (DR 0)
private theorem d51_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 4) d51 = true := rfl
private def d49_l4 : List DesubTree := d51 :: d49_l5
private theorem d49_l4_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 4 d49_l4 = true := checkDesubChildren_cons_of d51_ok d49_l5_ok
private def d52 : DesubTree := (DR 0)
private theorem d52_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 3) d52 = true := rfl
private def d49_l3 : List DesubTree := d52 :: d49_l4
private theorem d49_l3_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 3 d49_l3 = true := checkDesubChildren_cons_of d52_ok d49_l4_ok
private def d53 : DesubTree := (DR 0)
private theorem d53_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 2) d53 = true := rfl
private def d49_l2 : List DesubTree := d53 :: d49_l3
private theorem d49_l2_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 2 d49_l2 = true := checkDesubChildren_cons_of d53_ok d49_l3_ok
private def d54 : DesubTree := (DR 0)
private theorem d54_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 1) d54 = true := rfl
private def d49_l1 : List DesubTree := d54 :: d49_l2
private theorem d49_l1_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 1 d49_l1 = true := checkDesubChildren_cons_of d54_ok d49_l2_ok
private def d55 : DesubTree := (DR 0)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl st_3128 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 0) d55 = true := rfl
private def d49_l0 : List DesubTree := d55 :: d49_l1
private theorem d49_l0_ok : checkDesubChildren certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 0 d49_l0 = true := checkDesubChildren_cons_of d55_ok d49_l1_ok
private def d49 : DesubTree := BP 0 d49_l0
private theorem d49_ok : checkDesubTree certSigmaS10Tbl st_3128 (((A0.setS 0 0).setP 2 5).setS 1 0) d49 = true := checkDesubTree_branchP_of rfl d49_l0_ok
private def d48_l0 : List DesubTree := d49 :: d48_tl
private theorem d48_l0_ok : checkDesubChildren certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 5) 1 T 0 d48_l0 = true := checkDesubChildren_cons_of d49_ok d48_tl_ok
private def d48 : DesubTree := BS 1 d48_l0
private theorem d48_ok : checkDesubTree certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 5) d48 = true := checkDesubTree_branchS_of rfl d48_l0_ok
private def d37_l5 : List DesubTree := d48 :: d37_l6
private theorem d37_l5_ok : checkDesubChildren certSigmaS10Tbl st_3128 (A0.setS 0 0) 2 F 5 d37_l5 = true := checkDesubChildren_cons_of d48_ok d37_l6_ok
private def d56 : DesubTree := (DG 3 1)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 4) d56 = true := rfl
private def d37_l4 : List DesubTree := d56 :: d37_l5
private theorem d37_l4_ok : checkDesubChildren certSigmaS10Tbl st_3128 (A0.setS 0 0) 2 F 4 d37_l4 = true := checkDesubChildren_cons_of d56_ok d37_l5_ok
private def d57 : DesubTree := (DG 3 1)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 3) d57 = true := rfl
private def d37_l3 : List DesubTree := d57 :: d37_l4
private theorem d37_l3_ok : checkDesubChildren certSigmaS10Tbl st_3128 (A0.setS 0 0) 2 F 3 d37_l3 = true := checkDesubChildren_cons_of d57_ok d37_l4_ok
private def d58 : DesubTree := (DG 3 1)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 2) d58 = true := rfl
private def d37_l2 : List DesubTree := d58 :: d37_l3
private theorem d37_l2_ok : checkDesubChildren certSigmaS10Tbl st_3128 (A0.setS 0 0) 2 F 2 d37_l2 = true := checkDesubChildren_cons_of d58_ok d37_l3_ok
private def d59 : DesubTree := (DG 3 1)
private theorem d59_ok : checkDesubTree certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 1) d59 = true := rfl
private def d37_l1 : List DesubTree := d59 :: d37_l2
private theorem d37_l1_ok : checkDesubChildren certSigmaS10Tbl st_3128 (A0.setS 0 0) 2 F 1 d37_l1 = true := checkDesubChildren_cons_of d59_ok d37_l2_ok
private def d60 : DesubTree := (DG 3 1)
private theorem d60_ok : checkDesubTree certSigmaS10Tbl st_3128 ((A0.setS 0 0).setP 2 0) d60 = true := rfl
private def d37_l0 : List DesubTree := d60 :: d37_l1
private theorem d37_l0_ok : checkDesubChildren certSigmaS10Tbl st_3128 (A0.setS 0 0) 2 F 0 d37_l0 = true := checkDesubChildren_cons_of d60_ok d37_l1_ok
private def d37 : DesubTree := BP 2 d37_l0
private theorem d37_ok : checkDesubTree certSigmaS10Tbl st_3128 (A0.setS 0 0) d37 = true := checkDesubTree_branchP_of rfl d37_l0_ok
private def d36_l0 : List DesubTree := d37 :: d36_tl
private theorem d36_l0_ok : checkDesubChildren certSigmaS10Tbl st_3128 A0 0 T 0 d36_l0 = true := checkDesubChildren_cons_of d37_ok d36_tl_ok
private def d36 : DesubTree := BS 0 d36_l0
private theorem d36_ok : checkDesubTree certSigmaS10Tbl st_3128 A0 d36 = true := checkDesubTree_branchS_of rfl d36_l0_ok
private theorem st_3128_ok : ∃ st mv, certSigmaS10Tbl.get 3128 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3128) (mv := MD d36) rfl (checkSigmaMove_desub_of rfl d36_ok)

private def st_3129 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d61_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d61_tl_ok : checkDesubChildren certSigmaS10Tbl st_3129 A0 0 T 1 d61_tl = true := rfl
private def d62_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3734 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 3735 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d62_tl_ok : checkDesubChildren certSigmaS10Tbl st_3129 (A0.setS 0 0) 0 F 6 d62_tl = true := rfl
private def d63 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3732 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 3733 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d63_ok : checkDesubTree certSigmaS10Tbl st_3129 ((A0.setS 0 0).setP 0 5) d63 = true := rfl
private def d62_l5 : List DesubTree := d63 :: d62_tl
private theorem d62_l5_ok : checkDesubChildren certSigmaS10Tbl st_3129 (A0.setS 0 0) 0 F 5 d62_l5 = true := checkDesubChildren_cons_of d63_ok d62_tl_ok
private def d64 : DesubTree := (DR 0)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl st_3129 ((A0.setS 0 0).setP 0 4) d64 = true := rfl
private def d62_l4 : List DesubTree := d64 :: d62_l5
private theorem d62_l4_ok : checkDesubChildren certSigmaS10Tbl st_3129 (A0.setS 0 0) 0 F 4 d62_l4 = true := checkDesubChildren_cons_of d64_ok d62_l5_ok
private def d65 : DesubTree := (DR 0)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl st_3129 ((A0.setS 0 0).setP 0 3) d65 = true := rfl
private def d62_l3 : List DesubTree := d65 :: d62_l4
private theorem d62_l3_ok : checkDesubChildren certSigmaS10Tbl st_3129 (A0.setS 0 0) 0 F 3 d62_l3 = true := checkDesubChildren_cons_of d65_ok d62_l4_ok
private def d66 : DesubTree := (DR 0)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl st_3129 ((A0.setS 0 0).setP 0 2) d66 = true := rfl
private def d62_l2 : List DesubTree := d66 :: d62_l3
private theorem d62_l2_ok : checkDesubChildren certSigmaS10Tbl st_3129 (A0.setS 0 0) 0 F 2 d62_l2 = true := checkDesubChildren_cons_of d66_ok d62_l3_ok
private def d67 : DesubTree := (DR 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl st_3129 ((A0.setS 0 0).setP 0 1) d67 = true := rfl
private def d62_l1 : List DesubTree := d67 :: d62_l2
private theorem d62_l1_ok : checkDesubChildren certSigmaS10Tbl st_3129 (A0.setS 0 0) 0 F 1 d62_l1 = true := checkDesubChildren_cons_of d67_ok d62_l2_ok
private def d68 : DesubTree := (DR 0)
private theorem d68_ok : checkDesubTree certSigmaS10Tbl st_3129 ((A0.setS 0 0).setP 0 0) d68 = true := rfl
private def d62_l0 : List DesubTree := d68 :: d62_l1
private theorem d62_l0_ok : checkDesubChildren certSigmaS10Tbl st_3129 (A0.setS 0 0) 0 F 0 d62_l0 = true := checkDesubChildren_cons_of d68_ok d62_l1_ok
private def d62 : DesubTree := BP 0 d62_l0
private theorem d62_ok : checkDesubTree certSigmaS10Tbl st_3129 (A0.setS 0 0) d62 = true := checkDesubTree_branchP_of rfl d62_l0_ok
private def d61_l0 : List DesubTree := d62 :: d61_tl
private theorem d61_l0_ok : checkDesubChildren certSigmaS10Tbl st_3129 A0 0 T 0 d61_l0 = true := checkDesubChildren_cons_of d62_ok d61_tl_ok
private def d61 : DesubTree := BS 0 d61_l0
private theorem d61_ok : checkDesubTree certSigmaS10Tbl st_3129 A0 d61 = true := checkDesubTree_branchS_of rfl d61_l0_ok
private theorem st_3129_ok : ∃ st mv, certSigmaS10Tbl.get 3129 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3129) (mv := MD d61) rfl (checkSigmaMove_desub_of rfl d61_ok)

private def st_3130 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d69_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d69_tl_ok : checkDesubChildren certSigmaS10Tbl st_3130 A0 0 T 1 d69_tl = true := rfl
private def d70_tl : List DesubTree := []
private theorem d70_tl_ok : checkDesubChildren certSigmaS10Tbl st_3130 (A0.setS 0 0) 2 F 9 d70_tl = true := rfl
private def d71_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d71_tl_ok : checkDesubChildren certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 8) 1 T 1 d71_tl = true := rfl
private def d72_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 727 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 729 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d72_tl_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 6 d72_tl = true := rfl
private def d73 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 723 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 725 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d73_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 5) d73 = true := rfl
private def d72_l5 : List DesubTree := d73 :: d72_tl
private theorem d72_l5_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 5 d72_l5 = true := checkDesubChildren_cons_of d73_ok d72_tl_ok
private def d74 : DesubTree := (DR 0)
private theorem d74_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 4) d74 = true := rfl
private def d72_l4 : List DesubTree := d74 :: d72_l5
private theorem d72_l4_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 4 d72_l4 = true := checkDesubChildren_cons_of d74_ok d72_l5_ok
private def d75 : DesubTree := (DR 0)
private theorem d75_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 3) d75 = true := rfl
private def d72_l3 : List DesubTree := d75 :: d72_l4
private theorem d72_l3_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 3 d72_l3 = true := checkDesubChildren_cons_of d75_ok d72_l4_ok
private def d76 : DesubTree := (DR 0)
private theorem d76_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 2) d76 = true := rfl
private def d72_l2 : List DesubTree := d76 :: d72_l3
private theorem d72_l2_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 2 d72_l2 = true := checkDesubChildren_cons_of d76_ok d72_l3_ok
private def d77 : DesubTree := (DR 0)
private theorem d77_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 1) d77 = true := rfl
private def d72_l1 : List DesubTree := d77 :: d72_l2
private theorem d72_l1_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 1 d72_l1 = true := checkDesubChildren_cons_of d77_ok d72_l2_ok
private def d78 : DesubTree := (DR 0)
private theorem d78_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 0) d78 = true := rfl
private def d72_l0 : List DesubTree := d78 :: d72_l1
private theorem d72_l0_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 0 d72_l0 = true := checkDesubChildren_cons_of d78_ok d72_l1_ok
private def d72 : DesubTree := BP 0 d72_l0
private theorem d72_ok : checkDesubTree certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 8).setS 1 0) d72 = true := checkDesubTree_branchP_of rfl d72_l0_ok
private def d71_l0 : List DesubTree := d72 :: d71_tl
private theorem d71_l0_ok : checkDesubChildren certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 8) 1 T 0 d71_l0 = true := checkDesubChildren_cons_of d72_ok d71_tl_ok
private def d71 : DesubTree := BS 1 d71_l0
private theorem d71_ok : checkDesubTree certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 8) d71 = true := checkDesubTree_branchS_of rfl d71_l0_ok
private def d70_l8 : List DesubTree := d71 :: d70_tl
private theorem d70_l8_ok : checkDesubChildren certSigmaS10Tbl st_3130 (A0.setS 0 0) 2 F 8 d70_l8 = true := checkDesubChildren_cons_of d71_ok d70_tl_ok
private def d79 : DesubTree := (DG 3 1)
private theorem d79_ok : checkDesubTree certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 7) d79 = true := rfl
private def d70_l7 : List DesubTree := d79 :: d70_l8
private theorem d70_l7_ok : checkDesubChildren certSigmaS10Tbl st_3130 (A0.setS 0 0) 2 F 7 d70_l7 = true := checkDesubChildren_cons_of d79_ok d70_l8_ok
private def d80 : DesubTree := (DG 3 1)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 6) d80 = true := rfl
private def d70_l6 : List DesubTree := d80 :: d70_l7
private theorem d70_l6_ok : checkDesubChildren certSigmaS10Tbl st_3130 (A0.setS 0 0) 2 F 6 d70_l6 = true := checkDesubChildren_cons_of d80_ok d70_l7_ok
private def d81_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d81_tl_ok : checkDesubChildren certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 5) 1 T 1 d81_tl = true := rfl
private def d82_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 726 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 728 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d82_tl_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 6 d82_tl = true := rfl
private def d83 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 724 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d83_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 5) d83 = true := rfl
private def d82_l5 : List DesubTree := d83 :: d82_tl
private theorem d82_l5_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 5 d82_l5 = true := checkDesubChildren_cons_of d83_ok d82_tl_ok
private def d84 : DesubTree := (DR 0)
private theorem d84_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 4) d84 = true := rfl
private def d82_l4 : List DesubTree := d84 :: d82_l5
private theorem d82_l4_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 4 d82_l4 = true := checkDesubChildren_cons_of d84_ok d82_l5_ok
private def d85 : DesubTree := (DR 0)
private theorem d85_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 3) d85 = true := rfl
private def d82_l3 : List DesubTree := d85 :: d82_l4
private theorem d82_l3_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 3 d82_l3 = true := checkDesubChildren_cons_of d85_ok d82_l4_ok
private def d86 : DesubTree := (DR 0)
private theorem d86_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 2) d86 = true := rfl
private def d82_l2 : List DesubTree := d86 :: d82_l3
private theorem d82_l2_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 2 d82_l2 = true := checkDesubChildren_cons_of d86_ok d82_l3_ok
private def d87 : DesubTree := (DR 0)
private theorem d87_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 1) d87 = true := rfl
private def d82_l1 : List DesubTree := d87 :: d82_l2
private theorem d82_l1_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 1 d82_l1 = true := checkDesubChildren_cons_of d87_ok d82_l2_ok
private def d88 : DesubTree := (DR 0)
private theorem d88_ok : checkDesubTree certSigmaS10Tbl st_3130 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 0) d88 = true := rfl
private def d82_l0 : List DesubTree := d88 :: d82_l1
private theorem d82_l0_ok : checkDesubChildren certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 0 d82_l0 = true := checkDesubChildren_cons_of d88_ok d82_l1_ok
private def d82 : DesubTree := BP 0 d82_l0
private theorem d82_ok : checkDesubTree certSigmaS10Tbl st_3130 (((A0.setS 0 0).setP 2 5).setS 1 0) d82 = true := checkDesubTree_branchP_of rfl d82_l0_ok
private def d81_l0 : List DesubTree := d82 :: d81_tl
private theorem d81_l0_ok : checkDesubChildren certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 5) 1 T 0 d81_l0 = true := checkDesubChildren_cons_of d82_ok d81_tl_ok
private def d81 : DesubTree := BS 1 d81_l0
private theorem d81_ok : checkDesubTree certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 5) d81 = true := checkDesubTree_branchS_of rfl d81_l0_ok
private def d70_l5 : List DesubTree := d81 :: d70_l6
private theorem d70_l5_ok : checkDesubChildren certSigmaS10Tbl st_3130 (A0.setS 0 0) 2 F 5 d70_l5 = true := checkDesubChildren_cons_of d81_ok d70_l6_ok
private def d89 : DesubTree := (DG 3 1)
private theorem d89_ok : checkDesubTree certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 4) d89 = true := rfl
private def d70_l4 : List DesubTree := d89 :: d70_l5
private theorem d70_l4_ok : checkDesubChildren certSigmaS10Tbl st_3130 (A0.setS 0 0) 2 F 4 d70_l4 = true := checkDesubChildren_cons_of d89_ok d70_l5_ok
private def d90 : DesubTree := (DG 3 1)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 3) d90 = true := rfl
private def d70_l3 : List DesubTree := d90 :: d70_l4
private theorem d70_l3_ok : checkDesubChildren certSigmaS10Tbl st_3130 (A0.setS 0 0) 2 F 3 d70_l3 = true := checkDesubChildren_cons_of d90_ok d70_l4_ok
private def d91 : DesubTree := (DG 3 1)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 2) d91 = true := rfl
private def d70_l2 : List DesubTree := d91 :: d70_l3
private theorem d70_l2_ok : checkDesubChildren certSigmaS10Tbl st_3130 (A0.setS 0 0) 2 F 2 d70_l2 = true := checkDesubChildren_cons_of d91_ok d70_l3_ok
private def d92 : DesubTree := (DG 3 1)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 1) d92 = true := rfl
private def d70_l1 : List DesubTree := d92 :: d70_l2
private theorem d70_l1_ok : checkDesubChildren certSigmaS10Tbl st_3130 (A0.setS 0 0) 2 F 1 d70_l1 = true := checkDesubChildren_cons_of d92_ok d70_l2_ok
private def d93 : DesubTree := (DG 3 1)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl st_3130 ((A0.setS 0 0).setP 2 0) d93 = true := rfl
private def d70_l0 : List DesubTree := d93 :: d70_l1
private theorem d70_l0_ok : checkDesubChildren certSigmaS10Tbl st_3130 (A0.setS 0 0) 2 F 0 d70_l0 = true := checkDesubChildren_cons_of d93_ok d70_l1_ok
private def d70 : DesubTree := BP 2 d70_l0
private theorem d70_ok : checkDesubTree certSigmaS10Tbl st_3130 (A0.setS 0 0) d70 = true := checkDesubTree_branchP_of rfl d70_l0_ok
private def d69_l0 : List DesubTree := d70 :: d69_tl
private theorem d69_l0_ok : checkDesubChildren certSigmaS10Tbl st_3130 A0 0 T 0 d69_l0 = true := checkDesubChildren_cons_of d70_ok d69_tl_ok
private def d69 : DesubTree := BS 0 d69_l0
private theorem d69_ok : checkDesubTree certSigmaS10Tbl st_3130 A0 d69 = true := checkDesubTree_branchS_of rfl d69_l0_ok
private theorem st_3130_ok : ∃ st mv, certSigmaS10Tbl.get 3130 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3130) (mv := MD d69) rfl (checkSigmaMove_desub_of rfl d69_ok)

private def st_3131 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 7)
private def d94_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d94_tl_ok : checkDesubChildren certSigmaS10Tbl st_3131 A0 0 T 1 d94_tl = true := rfl
private def d95_tl : List DesubTree := []
private theorem d95_tl_ok : checkDesubChildren certSigmaS10Tbl st_3131 (A0.setS 0 0) 2 F 9 d95_tl = true := rfl
private def d96_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d96_tl_ok : checkDesubChildren certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 8) 1 T 1 d96_tl = true := rfl
private def d97_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3741 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 3743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d97_tl_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 6 d97_tl = true := rfl
private def d98 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 3739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d98_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 5) d98 = true := rfl
private def d97_l5 : List DesubTree := d98 :: d97_tl
private theorem d97_l5_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 5 d97_l5 = true := checkDesubChildren_cons_of d98_ok d97_tl_ok
private def d99 : DesubTree := (DR 0)
private theorem d99_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 4) d99 = true := rfl
private def d97_l4 : List DesubTree := d99 :: d97_l5
private theorem d97_l4_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 4 d97_l4 = true := checkDesubChildren_cons_of d99_ok d97_l5_ok
private def d100 : DesubTree := (DR 0)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 3) d100 = true := rfl
private def d97_l3 : List DesubTree := d100 :: d97_l4
private theorem d97_l3_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 3 d97_l3 = true := checkDesubChildren_cons_of d100_ok d97_l4_ok
private def d101 : DesubTree := (DR 0)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 2) d101 = true := rfl
private def d97_l2 : List DesubTree := d101 :: d97_l3
private theorem d97_l2_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 2 d97_l2 = true := checkDesubChildren_cons_of d101_ok d97_l3_ok
private def d102 : DesubTree := (DR 0)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 1) d102 = true := rfl
private def d97_l1 : List DesubTree := d102 :: d97_l2
private theorem d97_l1_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 1 d97_l1 = true := checkDesubChildren_cons_of d102_ok d97_l2_ok
private def d103 : DesubTree := (DR 0)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 0) d103 = true := rfl
private def d97_l0 : List DesubTree := d103 :: d97_l1
private theorem d97_l0_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 0 d97_l0 = true := checkDesubChildren_cons_of d103_ok d97_l1_ok
private def d97 : DesubTree := BP 0 d97_l0
private theorem d97_ok : checkDesubTree certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 8).setS 1 0) d97 = true := checkDesubTree_branchP_of rfl d97_l0_ok
private def d96_l0 : List DesubTree := d97 :: d96_tl
private theorem d96_l0_ok : checkDesubChildren certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 8) 1 T 0 d96_l0 = true := checkDesubChildren_cons_of d97_ok d96_tl_ok
private def d96 : DesubTree := BS 1 d96_l0
private theorem d96_ok : checkDesubTree certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 8) d96 = true := checkDesubTree_branchS_of rfl d96_l0_ok
private def d95_l8 : List DesubTree := d96 :: d95_tl
private theorem d95_l8_ok : checkDesubChildren certSigmaS10Tbl st_3131 (A0.setS 0 0) 2 F 8 d95_l8 = true := checkDesubChildren_cons_of d96_ok d95_tl_ok
private def d104 : DesubTree := (DG 3 1)
private theorem d104_ok : checkDesubTree certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 7) d104 = true := rfl
private def d95_l7 : List DesubTree := d104 :: d95_l8
private theorem d95_l7_ok : checkDesubChildren certSigmaS10Tbl st_3131 (A0.setS 0 0) 2 F 7 d95_l7 = true := checkDesubChildren_cons_of d104_ok d95_l8_ok
private def d105 : DesubTree := (DG 3 1)
private theorem d105_ok : checkDesubTree certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 6) d105 = true := rfl
private def d95_l6 : List DesubTree := d105 :: d95_l7
private theorem d95_l6_ok : checkDesubChildren certSigmaS10Tbl st_3131 (A0.setS 0 0) 2 F 6 d95_l6 = true := checkDesubChildren_cons_of d105_ok d95_l7_ok
private def d106_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d106_tl_ok : checkDesubChildren certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 5) 1 T 1 d106_tl = true := rfl
private def d107_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3740 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 3742 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d107_tl_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 6 d107_tl = true := rfl
private def d108 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3736 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 3738 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d108_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 5) d108 = true := rfl
private def d107_l5 : List DesubTree := d108 :: d107_tl
private theorem d107_l5_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 5 d107_l5 = true := checkDesubChildren_cons_of d108_ok d107_tl_ok
private def d109 : DesubTree := (DR 0)
private theorem d109_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 4) d109 = true := rfl
private def d107_l4 : List DesubTree := d109 :: d107_l5
private theorem d107_l4_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 4 d107_l4 = true := checkDesubChildren_cons_of d109_ok d107_l5_ok
private def d110 : DesubTree := (DR 0)
private theorem d110_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 3) d110 = true := rfl
private def d107_l3 : List DesubTree := d110 :: d107_l4
private theorem d107_l3_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 3 d107_l3 = true := checkDesubChildren_cons_of d110_ok d107_l4_ok
private def d111 : DesubTree := (DR 0)
private theorem d111_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 2) d111 = true := rfl
private def d107_l2 : List DesubTree := d111 :: d107_l3
private theorem d107_l2_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 2 d107_l2 = true := checkDesubChildren_cons_of d111_ok d107_l3_ok
private def d112 : DesubTree := (DR 0)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 1) d112 = true := rfl
private def d107_l1 : List DesubTree := d112 :: d107_l2
private theorem d107_l1_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 1 d107_l1 = true := checkDesubChildren_cons_of d112_ok d107_l2_ok
private def d113 : DesubTree := (DR 0)
private theorem d113_ok : checkDesubTree certSigmaS10Tbl st_3131 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 0) d113 = true := rfl
private def d107_l0 : List DesubTree := d113 :: d107_l1
private theorem d107_l0_ok : checkDesubChildren certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 0 d107_l0 = true := checkDesubChildren_cons_of d113_ok d107_l1_ok
private def d107 : DesubTree := BP 0 d107_l0
private theorem d107_ok : checkDesubTree certSigmaS10Tbl st_3131 (((A0.setS 0 0).setP 2 5).setS 1 0) d107 = true := checkDesubTree_branchP_of rfl d107_l0_ok
private def d106_l0 : List DesubTree := d107 :: d106_tl
private theorem d106_l0_ok : checkDesubChildren certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 5) 1 T 0 d106_l0 = true := checkDesubChildren_cons_of d107_ok d106_tl_ok
private def d106 : DesubTree := BS 1 d106_l0
private theorem d106_ok : checkDesubTree certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 5) d106 = true := checkDesubTree_branchS_of rfl d106_l0_ok
private def d95_l5 : List DesubTree := d106 :: d95_l6
private theorem d95_l5_ok : checkDesubChildren certSigmaS10Tbl st_3131 (A0.setS 0 0) 2 F 5 d95_l5 = true := checkDesubChildren_cons_of d106_ok d95_l6_ok
private def d114 : DesubTree := (DG 3 1)
private theorem d114_ok : checkDesubTree certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 4) d114 = true := rfl
private def d95_l4 : List DesubTree := d114 :: d95_l5
private theorem d95_l4_ok : checkDesubChildren certSigmaS10Tbl st_3131 (A0.setS 0 0) 2 F 4 d95_l4 = true := checkDesubChildren_cons_of d114_ok d95_l5_ok
private def d115 : DesubTree := (DG 3 1)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 3) d115 = true := rfl
private def d95_l3 : List DesubTree := d115 :: d95_l4
private theorem d95_l3_ok : checkDesubChildren certSigmaS10Tbl st_3131 (A0.setS 0 0) 2 F 3 d95_l3 = true := checkDesubChildren_cons_of d115_ok d95_l4_ok
private def d116 : DesubTree := (DG 3 1)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 2) d116 = true := rfl
private def d95_l2 : List DesubTree := d116 :: d95_l3
private theorem d95_l2_ok : checkDesubChildren certSigmaS10Tbl st_3131 (A0.setS 0 0) 2 F 2 d95_l2 = true := checkDesubChildren_cons_of d116_ok d95_l3_ok
private def d117 : DesubTree := (DG 3 1)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 1) d117 = true := rfl
private def d95_l1 : List DesubTree := d117 :: d95_l2
private theorem d95_l1_ok : checkDesubChildren certSigmaS10Tbl st_3131 (A0.setS 0 0) 2 F 1 d95_l1 = true := checkDesubChildren_cons_of d117_ok d95_l2_ok
private def d118 : DesubTree := (DG 3 1)
private theorem d118_ok : checkDesubTree certSigmaS10Tbl st_3131 ((A0.setS 0 0).setP 2 0) d118 = true := rfl
private def d95_l0 : List DesubTree := d118 :: d95_l1
private theorem d95_l0_ok : checkDesubChildren certSigmaS10Tbl st_3131 (A0.setS 0 0) 2 F 0 d95_l0 = true := checkDesubChildren_cons_of d118_ok d95_l1_ok
private def d95 : DesubTree := BP 2 d95_l0
private theorem d95_ok : checkDesubTree certSigmaS10Tbl st_3131 (A0.setS 0 0) d95 = true := checkDesubTree_branchP_of rfl d95_l0_ok
private def d94_l0 : List DesubTree := d95 :: d94_tl
private theorem d94_l0_ok : checkDesubChildren certSigmaS10Tbl st_3131 A0 0 T 0 d94_l0 = true := checkDesubChildren_cons_of d95_ok d94_tl_ok
private def d94 : DesubTree := BS 0 d94_l0
private theorem d94_ok : checkDesubTree certSigmaS10Tbl st_3131 A0 d94 = true := checkDesubTree_branchS_of rfl d94_l0_ok
private theorem st_3131_ok : ∃ st mv, certSigmaS10Tbl.get 3131 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3131) (mv := MD d94) rfl (checkSigmaMove_desub_of rfl d94_ok)

private def st_3132 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T]] [T] [])] 7)
private def d119_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d119_tl_ok : checkDesubChildren certSigmaS10Tbl st_3132 A0 0 F 3 d119_tl = true := rfl
private def d120_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d120_tl_ok : checkDesubChildren certSigmaS10Tbl st_3132 (A0.setP 0 2) 2 T 8 d120_tl = true := rfl
private def d121_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d121_tl_ok : checkDesubChildren certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 7) 1 F 3 d121_tl = true := rfl
private def d122_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 691 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d122_tl_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 5 d122_tl = true := rfl
private def d123 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d123_ok : checkDesubTree certSigmaS10Tbl st_3132 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 4) d123 = true := rfl
private def d122_l4 : List DesubTree := d123 :: d122_tl
private theorem d122_l4_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 4 d122_l4 = true := checkDesubChildren_cons_of d123_ok d122_tl_ok
private def d124 : DesubTree := (DL 0)
private theorem d124_ok : checkDesubTree certSigmaS10Tbl st_3132 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 3) d124 = true := rfl
private def d122_l3 : List DesubTree := d124 :: d122_l4
private theorem d122_l3_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 3 d122_l3 = true := checkDesubChildren_cons_of d124_ok d122_l4_ok
private def d125 : DesubTree := (DL 0)
private theorem d125_ok : checkDesubTree certSigmaS10Tbl st_3132 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 2) d125 = true := rfl
private def d122_l2 : List DesubTree := d125 :: d122_l3
private theorem d122_l2_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 2 d122_l2 = true := checkDesubChildren_cons_of d125_ok d122_l3_ok
private def d126 : DesubTree := (DL 0)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl st_3132 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 1) d126 = true := rfl
private def d122_l1 : List DesubTree := d126 :: d122_l2
private theorem d122_l1_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 1 d122_l1 = true := checkDesubChildren_cons_of d126_ok d122_l2_ok
private def d127 : DesubTree := (DL 0)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl st_3132 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 0) d127 = true := rfl
private def d122_l0 : List DesubTree := d127 :: d122_l1
private theorem d122_l0_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 0 d122_l0 = true := checkDesubChildren_cons_of d127_ok d122_l1_ok
private def d122 : DesubTree := BS 0 d122_l0
private theorem d122_ok : checkDesubTree certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 7).setP 1 2) d122 = true := checkDesubTree_branchS_of rfl d122_l0_ok
private def d121_l2 : List DesubTree := d122 :: d121_tl
private theorem d121_l2_ok : checkDesubChildren certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 7) 1 F 2 d121_l2 = true := checkDesubChildren_cons_of d122_ok d121_tl_ok
private def d128 : DesubTree := (DR 4)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 7).setP 1 1) d128 = true := rfl
private def d121_l1 : List DesubTree := d128 :: d121_l2
private theorem d121_l1_ok : checkDesubChildren certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 7) 1 F 1 d121_l1 = true := checkDesubChildren_cons_of d128_ok d121_l2_ok
private def d129 : DesubTree := (DR 4)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 7).setP 1 0) d129 = true := rfl
private def d121_l0 : List DesubTree := d129 :: d121_l1
private theorem d121_l0_ok : checkDesubChildren certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 7) 1 F 0 d121_l0 = true := checkDesubChildren_cons_of d129_ok d121_l1_ok
private def d121 : DesubTree := BP 1 d121_l0
private theorem d121_ok : checkDesubTree certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 7) d121 = true := checkDesubTree_branchP_of rfl d121_l0_ok
private def d120_l7 : List DesubTree := d121 :: d120_tl
private theorem d120_l7_ok : checkDesubChildren certSigmaS10Tbl st_3132 (A0.setP 0 2) 2 T 7 d120_l7 = true := checkDesubChildren_cons_of d121_ok d120_tl_ok
private def d130 : DesubTree := (DG 3 0)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 6) d130 = true := rfl
private def d120_l6 : List DesubTree := d130 :: d120_l7
private theorem d120_l6_ok : checkDesubChildren certSigmaS10Tbl st_3132 (A0.setP 0 2) 2 T 6 d120_l6 = true := checkDesubChildren_cons_of d130_ok d120_l7_ok
private def d131 : DesubTree := (DG 3 0)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 5) d131 = true := rfl
private def d120_l5 : List DesubTree := d131 :: d120_l6
private theorem d120_l5_ok : checkDesubChildren certSigmaS10Tbl st_3132 (A0.setP 0 2) 2 T 5 d120_l5 = true := checkDesubChildren_cons_of d131_ok d120_l6_ok
private def d132_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d132_tl_ok : checkDesubChildren certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 4) 1 F 3 d132_tl = true := rfl
private def d133_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 690 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 692 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d133_tl_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 5 d133_tl = true := rfl
private def d134 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 688 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d134_ok : checkDesubTree certSigmaS10Tbl st_3132 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 4) d134 = true := rfl
private def d133_l4 : List DesubTree := d134 :: d133_tl
private theorem d133_l4_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 4 d133_l4 = true := checkDesubChildren_cons_of d134_ok d133_tl_ok
private def d135 : DesubTree := (DL 0)
private theorem d135_ok : checkDesubTree certSigmaS10Tbl st_3132 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 3) d135 = true := rfl
private def d133_l3 : List DesubTree := d135 :: d133_l4
private theorem d133_l3_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 3 d133_l3 = true := checkDesubChildren_cons_of d135_ok d133_l4_ok
private def d136 : DesubTree := (DL 0)
private theorem d136_ok : checkDesubTree certSigmaS10Tbl st_3132 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 2) d136 = true := rfl
private def d133_l2 : List DesubTree := d136 :: d133_l3
private theorem d133_l2_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 2 d133_l2 = true := checkDesubChildren_cons_of d136_ok d133_l3_ok
private def d137 : DesubTree := (DL 0)
private theorem d137_ok : checkDesubTree certSigmaS10Tbl st_3132 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 1) d137 = true := rfl
private def d133_l1 : List DesubTree := d137 :: d133_l2
private theorem d133_l1_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 1 d133_l1 = true := checkDesubChildren_cons_of d137_ok d133_l2_ok
private def d138 : DesubTree := (DL 0)
private theorem d138_ok : checkDesubTree certSigmaS10Tbl st_3132 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 0) d138 = true := rfl
private def d133_l0 : List DesubTree := d138 :: d133_l1
private theorem d133_l0_ok : checkDesubChildren certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 0 d133_l0 = true := checkDesubChildren_cons_of d138_ok d133_l1_ok
private def d133 : DesubTree := BS 0 d133_l0
private theorem d133_ok : checkDesubTree certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 4).setP 1 2) d133 = true := checkDesubTree_branchS_of rfl d133_l0_ok
private def d132_l2 : List DesubTree := d133 :: d132_tl
private theorem d132_l2_ok : checkDesubChildren certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 4) 1 F 2 d132_l2 = true := checkDesubChildren_cons_of d133_ok d132_tl_ok
private def d139 : DesubTree := (DR 4)
private theorem d139_ok : checkDesubTree certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 4).setP 1 1) d139 = true := rfl
private def d132_l1 : List DesubTree := d139 :: d132_l2
private theorem d132_l1_ok : checkDesubChildren certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 4) 1 F 1 d132_l1 = true := checkDesubChildren_cons_of d139_ok d132_l2_ok
private def d140 : DesubTree := (DR 4)
private theorem d140_ok : checkDesubTree certSigmaS10Tbl st_3132 (((A0.setP 0 2).setS 2 4).setP 1 0) d140 = true := rfl
private def d132_l0 : List DesubTree := d140 :: d132_l1
private theorem d132_l0_ok : checkDesubChildren certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 4) 1 F 0 d132_l0 = true := checkDesubChildren_cons_of d140_ok d132_l1_ok
private def d132 : DesubTree := BP 1 d132_l0
private theorem d132_ok : checkDesubTree certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 4) d132 = true := checkDesubTree_branchP_of rfl d132_l0_ok
private def d120_l4 : List DesubTree := d132 :: d120_l5
private theorem d120_l4_ok : checkDesubChildren certSigmaS10Tbl st_3132 (A0.setP 0 2) 2 T 4 d120_l4 = true := checkDesubChildren_cons_of d132_ok d120_l5_ok
private def d141 : DesubTree := (DG 3 0)
private theorem d141_ok : checkDesubTree certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 3) d141 = true := rfl
private def d120_l3 : List DesubTree := d141 :: d120_l4
private theorem d120_l3_ok : checkDesubChildren certSigmaS10Tbl st_3132 (A0.setP 0 2) 2 T 3 d120_l3 = true := checkDesubChildren_cons_of d141_ok d120_l4_ok
private def d142 : DesubTree := (DG 3 0)
private theorem d142_ok : checkDesubTree certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 2) d142 = true := rfl
private def d120_l2 : List DesubTree := d142 :: d120_l3
private theorem d120_l2_ok : checkDesubChildren certSigmaS10Tbl st_3132 (A0.setP 0 2) 2 T 2 d120_l2 = true := checkDesubChildren_cons_of d142_ok d120_l3_ok
private def d143 : DesubTree := (DG 3 0)
private theorem d143_ok : checkDesubTree certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 1) d143 = true := rfl
private def d120_l1 : List DesubTree := d143 :: d120_l2
private theorem d120_l1_ok : checkDesubChildren certSigmaS10Tbl st_3132 (A0.setP 0 2) 2 T 1 d120_l1 = true := checkDesubChildren_cons_of d143_ok d120_l2_ok
private def d144 : DesubTree := (DG 3 0)
private theorem d144_ok : checkDesubTree certSigmaS10Tbl st_3132 ((A0.setP 0 2).setS 2 0) d144 = true := rfl
private def d120_l0 : List DesubTree := d144 :: d120_l1
private theorem d120_l0_ok : checkDesubChildren certSigmaS10Tbl st_3132 (A0.setP 0 2) 2 T 0 d120_l0 = true := checkDesubChildren_cons_of d144_ok d120_l1_ok
private def d120 : DesubTree := BS 2 d120_l0
private theorem d120_ok : checkDesubTree certSigmaS10Tbl st_3132 (A0.setP 0 2) d120 = true := checkDesubTree_branchS_of rfl d120_l0_ok
private def d119_l2 : List DesubTree := d120 :: d119_tl
private theorem d119_l2_ok : checkDesubChildren certSigmaS10Tbl st_3132 A0 0 F 2 d119_l2 = true := checkDesubChildren_cons_of d120_ok d119_tl_ok
private def d145 : DesubTree := (DR 0)
private theorem d145_ok : checkDesubTree certSigmaS10Tbl st_3132 (A0.setP 0 1) d145 = true := rfl
private def d119_l1 : List DesubTree := d145 :: d119_l2
private theorem d119_l1_ok : checkDesubChildren certSigmaS10Tbl st_3132 A0 0 F 1 d119_l1 = true := checkDesubChildren_cons_of d145_ok d119_l2_ok
private def d146 : DesubTree := (DR 0)
private theorem d146_ok : checkDesubTree certSigmaS10Tbl st_3132 (A0.setP 0 0) d146 = true := rfl
private def d119_l0 : List DesubTree := d146 :: d119_l1
private theorem d119_l0_ok : checkDesubChildren certSigmaS10Tbl st_3132 A0 0 F 0 d119_l0 = true := checkDesubChildren_cons_of d146_ok d119_l1_ok
private def d119 : DesubTree := BP 0 d119_l0
private theorem d119_ok : checkDesubTree certSigmaS10Tbl st_3132 A0 d119 = true := checkDesubTree_branchP_of rfl d119_l0_ok
private theorem st_3132_ok : ∃ st mv, certSigmaS10Tbl.get 3132 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3132) (mv := MD d119) rfl (checkSigmaMove_desub_of rfl d119_ok)

private def st_3133 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d147_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d147_tl_ok : checkDesubChildren certSigmaS10Tbl st_3133 A0 0 F 3 d147_tl = true := rfl
private def d148_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d148_tl_ok : checkDesubChildren certSigmaS10Tbl st_3133 (A0.setP 0 2) 0 T 5 d148_tl = true := rfl
private def d149 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d149_ok : checkDesubTree certSigmaS10Tbl st_3133 ((A0.setP 0 2).setS 0 4) d149 = true := rfl
private def d148_l4 : List DesubTree := d149 :: d148_tl
private theorem d148_l4_ok : checkDesubChildren certSigmaS10Tbl st_3133 (A0.setP 0 2) 0 T 4 d148_l4 = true := checkDesubChildren_cons_of d149_ok d148_tl_ok
private def d150 : DesubTree := (DL 0)
private theorem d150_ok : checkDesubTree certSigmaS10Tbl st_3133 ((A0.setP 0 2).setS 0 3) d150 = true := rfl
private def d148_l3 : List DesubTree := d150 :: d148_l4
private theorem d148_l3_ok : checkDesubChildren certSigmaS10Tbl st_3133 (A0.setP 0 2) 0 T 3 d148_l3 = true := checkDesubChildren_cons_of d150_ok d148_l4_ok
private def d151 : DesubTree := (DL 0)
private theorem d151_ok : checkDesubTree certSigmaS10Tbl st_3133 ((A0.setP 0 2).setS 0 2) d151 = true := rfl
private def d148_l2 : List DesubTree := d151 :: d148_l3
private theorem d148_l2_ok : checkDesubChildren certSigmaS10Tbl st_3133 (A0.setP 0 2) 0 T 2 d148_l2 = true := checkDesubChildren_cons_of d151_ok d148_l3_ok
private def d152 : DesubTree := (DL 0)
private theorem d152_ok : checkDesubTree certSigmaS10Tbl st_3133 ((A0.setP 0 2).setS 0 1) d152 = true := rfl
private def d148_l1 : List DesubTree := d152 :: d148_l2
private theorem d148_l1_ok : checkDesubChildren certSigmaS10Tbl st_3133 (A0.setP 0 2) 0 T 1 d148_l1 = true := checkDesubChildren_cons_of d152_ok d148_l2_ok
private def d153 : DesubTree := (DL 0)
private theorem d153_ok : checkDesubTree certSigmaS10Tbl st_3133 ((A0.setP 0 2).setS 0 0) d153 = true := rfl
private def d148_l0 : List DesubTree := d153 :: d148_l1
private theorem d148_l0_ok : checkDesubChildren certSigmaS10Tbl st_3133 (A0.setP 0 2) 0 T 0 d148_l0 = true := checkDesubChildren_cons_of d153_ok d148_l1_ok
private def d148 : DesubTree := BS 0 d148_l0
private theorem d148_ok : checkDesubTree certSigmaS10Tbl st_3133 (A0.setP 0 2) d148 = true := checkDesubTree_branchS_of rfl d148_l0_ok
private def d147_l2 : List DesubTree := d148 :: d147_tl
private theorem d147_l2_ok : checkDesubChildren certSigmaS10Tbl st_3133 A0 0 F 2 d147_l2 = true := checkDesubChildren_cons_of d148_ok d147_tl_ok
private def d154 : DesubTree := (DR 0)
private theorem d154_ok : checkDesubTree certSigmaS10Tbl st_3133 (A0.setP 0 1) d154 = true := rfl
private def d147_l1 : List DesubTree := d154 :: d147_l2
private theorem d147_l1_ok : checkDesubChildren certSigmaS10Tbl st_3133 A0 0 F 1 d147_l1 = true := checkDesubChildren_cons_of d154_ok d147_l2_ok
private def d155 : DesubTree := (DR 0)
private theorem d155_ok : checkDesubTree certSigmaS10Tbl st_3133 (A0.setP 0 0) d155 = true := rfl
private def d147_l0 : List DesubTree := d155 :: d147_l1
private theorem d147_l0_ok : checkDesubChildren certSigmaS10Tbl st_3133 A0 0 F 0 d147_l0 = true := checkDesubChildren_cons_of d155_ok d147_l1_ok
private def d147 : DesubTree := BP 0 d147_l0
private theorem d147_ok : checkDesubTree certSigmaS10Tbl st_3133 A0 d147 = true := checkDesubTree_branchP_of rfl d147_l0_ok
private theorem st_3133_ok : ∃ st mv, certSigmaS10Tbl.get 3133 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3133) (mv := MD d147) rfl (checkSigmaMove_desub_of rfl d147_ok)

private def st_3134 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d156_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d156_tl_ok : checkDesubChildren certSigmaS10Tbl st_3134 A0 0 F 3 d156_tl = true := rfl
private def d157_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1320 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 1323 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d157_tl_ok : checkDesubChildren certSigmaS10Tbl st_3134 (A0.setP 0 2) 0 T 5 d157_tl = true := rfl
private def d158 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3630 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 3631 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d158_ok : checkDesubTree certSigmaS10Tbl st_3134 ((A0.setP 0 2).setS 0 4) d158 = true := rfl
private def d157_l4 : List DesubTree := d158 :: d157_tl
private theorem d157_l4_ok : checkDesubChildren certSigmaS10Tbl st_3134 (A0.setP 0 2) 0 T 4 d157_l4 = true := checkDesubChildren_cons_of d158_ok d157_tl_ok
private def d159 : DesubTree := (DL 0)
private theorem d159_ok : checkDesubTree certSigmaS10Tbl st_3134 ((A0.setP 0 2).setS 0 3) d159 = true := rfl
private def d157_l3 : List DesubTree := d159 :: d157_l4
private theorem d157_l3_ok : checkDesubChildren certSigmaS10Tbl st_3134 (A0.setP 0 2) 0 T 3 d157_l3 = true := checkDesubChildren_cons_of d159_ok d157_l4_ok
private def d160 : DesubTree := (DL 0)
private theorem d160_ok : checkDesubTree certSigmaS10Tbl st_3134 ((A0.setP 0 2).setS 0 2) d160 = true := rfl
private def d157_l2 : List DesubTree := d160 :: d157_l3
private theorem d157_l2_ok : checkDesubChildren certSigmaS10Tbl st_3134 (A0.setP 0 2) 0 T 2 d157_l2 = true := checkDesubChildren_cons_of d160_ok d157_l3_ok
private def d161 : DesubTree := (DL 0)
private theorem d161_ok : checkDesubTree certSigmaS10Tbl st_3134 ((A0.setP 0 2).setS 0 1) d161 = true := rfl
private def d157_l1 : List DesubTree := d161 :: d157_l2
private theorem d157_l1_ok : checkDesubChildren certSigmaS10Tbl st_3134 (A0.setP 0 2) 0 T 1 d157_l1 = true := checkDesubChildren_cons_of d161_ok d157_l2_ok
private def d162 : DesubTree := (DL 0)
private theorem d162_ok : checkDesubTree certSigmaS10Tbl st_3134 ((A0.setP 0 2).setS 0 0) d162 = true := rfl
private def d157_l0 : List DesubTree := d162 :: d157_l1
private theorem d157_l0_ok : checkDesubChildren certSigmaS10Tbl st_3134 (A0.setP 0 2) 0 T 0 d157_l0 = true := checkDesubChildren_cons_of d162_ok d157_l1_ok
private def d157 : DesubTree := BS 0 d157_l0
private theorem d157_ok : checkDesubTree certSigmaS10Tbl st_3134 (A0.setP 0 2) d157 = true := checkDesubTree_branchS_of rfl d157_l0_ok
private def d156_l2 : List DesubTree := d157 :: d156_tl
private theorem d156_l2_ok : checkDesubChildren certSigmaS10Tbl st_3134 A0 0 F 2 d156_l2 = true := checkDesubChildren_cons_of d157_ok d156_tl_ok
private def d163 : DesubTree := (DR 0)
private theorem d163_ok : checkDesubTree certSigmaS10Tbl st_3134 (A0.setP 0 1) d163 = true := rfl
private def d156_l1 : List DesubTree := d163 :: d156_l2
private theorem d156_l1_ok : checkDesubChildren certSigmaS10Tbl st_3134 A0 0 F 1 d156_l1 = true := checkDesubChildren_cons_of d163_ok d156_l2_ok
private def d164 : DesubTree := (DR 0)
private theorem d164_ok : checkDesubTree certSigmaS10Tbl st_3134 (A0.setP 0 0) d164 = true := rfl
private def d156_l0 : List DesubTree := d164 :: d156_l1
private theorem d156_l0_ok : checkDesubChildren certSigmaS10Tbl st_3134 A0 0 F 0 d156_l0 = true := checkDesubChildren_cons_of d164_ok d156_l1_ok
private def d156 : DesubTree := BP 0 d156_l0
private theorem d156_ok : checkDesubTree certSigmaS10Tbl st_3134 A0 d156 = true := checkDesubTree_branchP_of rfl d156_l0_ok
private theorem st_3134_ok : ∃ st mv, certSigmaS10Tbl.get 3134 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3134) (mv := MD d156) rfl (checkSigmaMove_desub_of rfl d156_ok)

private def st_3135 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d165_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d165_tl_ok : checkDesubChildren certSigmaS10Tbl st_3135 A0 0 F 3 d165_tl = true := rfl
private def d166_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3639 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 3640 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d166_tl_ok : checkDesubChildren certSigmaS10Tbl st_3135 (A0.setP 0 2) 0 T 5 d166_tl = true := rfl
private def d167 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3637 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 3638 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d167_ok : checkDesubTree certSigmaS10Tbl st_3135 ((A0.setP 0 2).setS 0 4) d167 = true := rfl
private def d166_l4 : List DesubTree := d167 :: d166_tl
private theorem d166_l4_ok : checkDesubChildren certSigmaS10Tbl st_3135 (A0.setP 0 2) 0 T 4 d166_l4 = true := checkDesubChildren_cons_of d167_ok d166_tl_ok
private def d168 : DesubTree := (DL 0)
private theorem d168_ok : checkDesubTree certSigmaS10Tbl st_3135 ((A0.setP 0 2).setS 0 3) d168 = true := rfl
private def d166_l3 : List DesubTree := d168 :: d166_l4
private theorem d166_l3_ok : checkDesubChildren certSigmaS10Tbl st_3135 (A0.setP 0 2) 0 T 3 d166_l3 = true := checkDesubChildren_cons_of d168_ok d166_l4_ok
private def d169 : DesubTree := (DL 0)
private theorem d169_ok : checkDesubTree certSigmaS10Tbl st_3135 ((A0.setP 0 2).setS 0 2) d169 = true := rfl
private def d166_l2 : List DesubTree := d169 :: d166_l3
private theorem d166_l2_ok : checkDesubChildren certSigmaS10Tbl st_3135 (A0.setP 0 2) 0 T 2 d166_l2 = true := checkDesubChildren_cons_of d169_ok d166_l3_ok
private def d170 : DesubTree := (DL 0)
private theorem d170_ok : checkDesubTree certSigmaS10Tbl st_3135 ((A0.setP 0 2).setS 0 1) d170 = true := rfl
private def d166_l1 : List DesubTree := d170 :: d166_l2
private theorem d166_l1_ok : checkDesubChildren certSigmaS10Tbl st_3135 (A0.setP 0 2) 0 T 1 d166_l1 = true := checkDesubChildren_cons_of d170_ok d166_l2_ok
private def d171 : DesubTree := (DL 0)
private theorem d171_ok : checkDesubTree certSigmaS10Tbl st_3135 ((A0.setP 0 2).setS 0 0) d171 = true := rfl
private def d166_l0 : List DesubTree := d171 :: d166_l1
private theorem d166_l0_ok : checkDesubChildren certSigmaS10Tbl st_3135 (A0.setP 0 2) 0 T 0 d166_l0 = true := checkDesubChildren_cons_of d171_ok d166_l1_ok
private def d166 : DesubTree := BS 0 d166_l0
private theorem d166_ok : checkDesubTree certSigmaS10Tbl st_3135 (A0.setP 0 2) d166 = true := checkDesubTree_branchS_of rfl d166_l0_ok
private def d165_l2 : List DesubTree := d166 :: d165_tl
private theorem d165_l2_ok : checkDesubChildren certSigmaS10Tbl st_3135 A0 0 F 2 d165_l2 = true := checkDesubChildren_cons_of d166_ok d165_tl_ok
private def d172 : DesubTree := (DR 0)
private theorem d172_ok : checkDesubTree certSigmaS10Tbl st_3135 (A0.setP 0 1) d172 = true := rfl
private def d165_l1 : List DesubTree := d172 :: d165_l2
private theorem d165_l1_ok : checkDesubChildren certSigmaS10Tbl st_3135 A0 0 F 1 d165_l1 = true := checkDesubChildren_cons_of d172_ok d165_l2_ok
private def d173 : DesubTree := (DR 0)
private theorem d173_ok : checkDesubTree certSigmaS10Tbl st_3135 (A0.setP 0 0) d173 = true := rfl
private def d165_l0 : List DesubTree := d173 :: d165_l1
private theorem d165_l0_ok : checkDesubChildren certSigmaS10Tbl st_3135 A0 0 F 0 d165_l0 = true := checkDesubChildren_cons_of d173_ok d165_l1_ok
private def d165 : DesubTree := BP 0 d165_l0
private theorem d165_ok : checkDesubTree certSigmaS10Tbl st_3135 A0 d165 = true := checkDesubTree_branchP_of rfl d165_l0_ok
private theorem st_3135_ok : ∃ st mv, certSigmaS10Tbl.get 3135 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3135) (mv := MD d165) rfl (checkSigmaMove_desub_of rfl d165_ok)

private def st_3136 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d174_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d174_tl_ok : checkDesubChildren certSigmaS10Tbl st_3136 A0 0 T 8 d174_tl = true := rfl
private def d175_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d175_tl_ok : checkDesubChildren certSigmaS10Tbl st_3136 (A0.setS 0 7) 2 F 3 d175_tl = true := rfl
private def d176_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 9 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DN (SW 698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]
private theorem d176_tl_ok : checkDesubChildren certSigmaS10Tbl st_3136 ((A0.setS 0 7).setP 2 2) 1 T 0 d176_tl = true := rfl
private def d176 : DesubTree := BS 1 d176_tl
private theorem d176_ok : checkDesubTree certSigmaS10Tbl st_3136 ((A0.setS 0 7).setP 2 2) d176 = true := checkDesubTree_branchS_of rfl d176_tl_ok
private def d175_l2 : List DesubTree := d176 :: d175_tl
private theorem d175_l2_ok : checkDesubChildren certSigmaS10Tbl st_3136 (A0.setS 0 7) 2 F 2 d175_l2 = true := checkDesubChildren_cons_of d176_ok d175_tl_ok
private def d177 : DesubTree := (DG 3 1)
private theorem d177_ok : checkDesubTree certSigmaS10Tbl st_3136 ((A0.setS 0 7).setP 2 1) d177 = true := rfl
private def d175_l1 : List DesubTree := d177 :: d175_l2
private theorem d175_l1_ok : checkDesubChildren certSigmaS10Tbl st_3136 (A0.setS 0 7) 2 F 1 d175_l1 = true := checkDesubChildren_cons_of d177_ok d175_l2_ok
private def d178 : DesubTree := (DG 3 1)
private theorem d178_ok : checkDesubTree certSigmaS10Tbl st_3136 ((A0.setS 0 7).setP 2 0) d178 = true := rfl
private def d175_l0 : List DesubTree := d178 :: d175_l1
private theorem d175_l0_ok : checkDesubChildren certSigmaS10Tbl st_3136 (A0.setS 0 7) 2 F 0 d175_l0 = true := checkDesubChildren_cons_of d178_ok d175_l1_ok
private def d175 : DesubTree := BP 2 d175_l0
private theorem d175_ok : checkDesubTree certSigmaS10Tbl st_3136 (A0.setS 0 7) d175 = true := checkDesubTree_branchP_of rfl d175_l0_ok
private def d174_l7 : List DesubTree := d175 :: d174_tl
private theorem d174_l7_ok : checkDesubChildren certSigmaS10Tbl st_3136 A0 0 T 7 d174_l7 = true := checkDesubChildren_cons_of d175_ok d174_tl_ok
private def d179 : DesubTree := (DL 0)
private theorem d179_ok : checkDesubTree certSigmaS10Tbl st_3136 (A0.setS 0 6) d179 = true := rfl
private def d174_l6 : List DesubTree := d179 :: d174_l7
private theorem d174_l6_ok : checkDesubChildren certSigmaS10Tbl st_3136 A0 0 T 6 d174_l6 = true := checkDesubChildren_cons_of d179_ok d174_l7_ok
private def d180 : DesubTree := (DL 0)
private theorem d180_ok : checkDesubTree certSigmaS10Tbl st_3136 (A0.setS 0 5) d180 = true := rfl
private def d174_l5 : List DesubTree := d180 :: d174_l6
private theorem d174_l5_ok : checkDesubChildren certSigmaS10Tbl st_3136 A0 0 T 5 d174_l5 = true := checkDesubChildren_cons_of d180_ok d174_l6_ok
private def d181 : DesubTree := (DL 0)
private theorem d181_ok : checkDesubTree certSigmaS10Tbl st_3136 (A0.setS 0 4) d181 = true := rfl
private def d174_l4 : List DesubTree := d181 :: d174_l5
private theorem d174_l4_ok : checkDesubChildren certSigmaS10Tbl st_3136 A0 0 T 4 d174_l4 = true := checkDesubChildren_cons_of d181_ok d174_l5_ok
private def d182 : DesubTree := (DL 0)
private theorem d182_ok : checkDesubTree certSigmaS10Tbl st_3136 (A0.setS 0 3) d182 = true := rfl
private def d174_l3 : List DesubTree := d182 :: d174_l4
private theorem d174_l3_ok : checkDesubChildren certSigmaS10Tbl st_3136 A0 0 T 3 d174_l3 = true := checkDesubChildren_cons_of d182_ok d174_l4_ok
private def d183 : DesubTree := (DL 0)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl st_3136 (A0.setS 0 2) d183 = true := rfl
private def d174_l2 : List DesubTree := d183 :: d174_l3
private theorem d174_l2_ok : checkDesubChildren certSigmaS10Tbl st_3136 A0 0 T 2 d174_l2 = true := checkDesubChildren_cons_of d183_ok d174_l3_ok
private def d184 : DesubTree := (DL 0)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl st_3136 (A0.setS 0 1) d184 = true := rfl
private def d174_l1 : List DesubTree := d184 :: d174_l2
private theorem d174_l1_ok : checkDesubChildren certSigmaS10Tbl st_3136 A0 0 T 1 d174_l1 = true := checkDesubChildren_cons_of d184_ok d174_l2_ok
private def d185 : DesubTree := (DL 0)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl st_3136 (A0.setS 0 0) d185 = true := rfl
private def d174_l0 : List DesubTree := d185 :: d174_l1
private theorem d174_l0_ok : checkDesubChildren certSigmaS10Tbl st_3136 A0 0 T 0 d174_l0 = true := checkDesubChildren_cons_of d185_ok d174_l1_ok
private def d174 : DesubTree := BS 0 d174_l0
private theorem d174_ok : checkDesubTree certSigmaS10Tbl st_3136 A0 d174 = true := checkDesubTree_branchS_of rfl d174_l0_ok
private theorem st_3136_ok : ∃ st mv, certSigmaS10Tbl.get 3136 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3136) (mv := MD d174) rfl (checkSigmaMove_desub_of rfl d174_ok)

private def st_3137 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d186_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DG 3 0),(DN (SW 699 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d186_tl_ok : checkDesubChildren certSigmaS10Tbl st_3137 A0 0 T 0 d186_tl = true := rfl
private def d186 : DesubTree := BS 0 d186_tl
private theorem d186_ok : checkDesubTree certSigmaS10Tbl st_3137 A0 d186 = true := checkDesubTree_branchS_of rfl d186_tl_ok
private theorem st_3137_ok : ∃ st mv, certSigmaS10Tbl.get 3137 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3137) (mv := MD d186) rfl (checkSigmaMove_desub_of rfl d186_ok)

private def st_3138 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d187_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d187_tl_ok : checkDesubChildren certSigmaS10Tbl st_3138 A0 0 F 3 d187_tl = true := rfl
private def d188_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d188_tl_ok : checkDesubChildren certSigmaS10Tbl st_3138 (A0.setP 0 2) 2 T 8 d188_tl = true := rfl
private def d189_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d189_tl_ok : checkDesubChildren certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 7) 1 F 3 d189_tl = true := rfl
private def d190_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3627 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 3629 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d190_tl_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 5 d190_tl = true := rfl
private def d191 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3623 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 3625 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d191_ok : checkDesubTree certSigmaS10Tbl st_3138 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 4) d191 = true := rfl
private def d190_l4 : List DesubTree := d191 :: d190_tl
private theorem d190_l4_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 4 d190_l4 = true := checkDesubChildren_cons_of d191_ok d190_tl_ok
private def d192 : DesubTree := (DL 0)
private theorem d192_ok : checkDesubTree certSigmaS10Tbl st_3138 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 3) d192 = true := rfl
private def d190_l3 : List DesubTree := d192 :: d190_l4
private theorem d190_l3_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 3 d190_l3 = true := checkDesubChildren_cons_of d192_ok d190_l4_ok
private def d193 : DesubTree := (DL 0)
private theorem d193_ok : checkDesubTree certSigmaS10Tbl st_3138 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 2) d193 = true := rfl
private def d190_l2 : List DesubTree := d193 :: d190_l3
private theorem d190_l2_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 2 d190_l2 = true := checkDesubChildren_cons_of d193_ok d190_l3_ok
private def d194 : DesubTree := (DL 0)
private theorem d194_ok : checkDesubTree certSigmaS10Tbl st_3138 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 1) d194 = true := rfl
private def d190_l1 : List DesubTree := d194 :: d190_l2
private theorem d190_l1_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 1 d190_l1 = true := checkDesubChildren_cons_of d194_ok d190_l2_ok
private def d195 : DesubTree := (DL 0)
private theorem d195_ok : checkDesubTree certSigmaS10Tbl st_3138 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 0) d195 = true := rfl
private def d190_l0 : List DesubTree := d195 :: d190_l1
private theorem d190_l0_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 0 d190_l0 = true := checkDesubChildren_cons_of d195_ok d190_l1_ok
private def d190 : DesubTree := BS 0 d190_l0
private theorem d190_ok : checkDesubTree certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 7).setP 1 2) d190 = true := checkDesubTree_branchS_of rfl d190_l0_ok
private def d189_l2 : List DesubTree := d190 :: d189_tl
private theorem d189_l2_ok : checkDesubChildren certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 7) 1 F 2 d189_l2 = true := checkDesubChildren_cons_of d190_ok d189_tl_ok
private def d196 : DesubTree := (DR 4)
private theorem d196_ok : checkDesubTree certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 7).setP 1 1) d196 = true := rfl
private def d189_l1 : List DesubTree := d196 :: d189_l2
private theorem d189_l1_ok : checkDesubChildren certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 7) 1 F 1 d189_l1 = true := checkDesubChildren_cons_of d196_ok d189_l2_ok
private def d197 : DesubTree := (DR 4)
private theorem d197_ok : checkDesubTree certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 7).setP 1 0) d197 = true := rfl
private def d189_l0 : List DesubTree := d197 :: d189_l1
private theorem d189_l0_ok : checkDesubChildren certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 7) 1 F 0 d189_l0 = true := checkDesubChildren_cons_of d197_ok d189_l1_ok
private def d189 : DesubTree := BP 1 d189_l0
private theorem d189_ok : checkDesubTree certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 7) d189 = true := checkDesubTree_branchP_of rfl d189_l0_ok
private def d188_l7 : List DesubTree := d189 :: d188_tl
private theorem d188_l7_ok : checkDesubChildren certSigmaS10Tbl st_3138 (A0.setP 0 2) 2 T 7 d188_l7 = true := checkDesubChildren_cons_of d189_ok d188_tl_ok
private def d198 : DesubTree := (DG 3 0)
private theorem d198_ok : checkDesubTree certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 6) d198 = true := rfl
private def d188_l6 : List DesubTree := d198 :: d188_l7
private theorem d188_l6_ok : checkDesubChildren certSigmaS10Tbl st_3138 (A0.setP 0 2) 2 T 6 d188_l6 = true := checkDesubChildren_cons_of d198_ok d188_l7_ok
private def d199 : DesubTree := (DG 3 0)
private theorem d199_ok : checkDesubTree certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 5) d199 = true := rfl
private def d188_l5 : List DesubTree := d199 :: d188_l6
private theorem d188_l5_ok : checkDesubChildren certSigmaS10Tbl st_3138 (A0.setP 0 2) 2 T 5 d188_l5 = true := checkDesubChildren_cons_of d199_ok d188_l6_ok
private def d200_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d200_tl_ok : checkDesubChildren certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 4) 1 F 3 d200_tl = true := rfl
private def d201_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3626 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 3628 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d201_tl_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 5 d201_tl = true := rfl
private def d202 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3622 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 3624 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d202_ok : checkDesubTree certSigmaS10Tbl st_3138 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 4) d202 = true := rfl
private def d201_l4 : List DesubTree := d202 :: d201_tl
private theorem d201_l4_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 4 d201_l4 = true := checkDesubChildren_cons_of d202_ok d201_tl_ok
private def d203 : DesubTree := (DL 0)
private theorem d203_ok : checkDesubTree certSigmaS10Tbl st_3138 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 3) d203 = true := rfl
private def d201_l3 : List DesubTree := d203 :: d201_l4
private theorem d201_l3_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 3 d201_l3 = true := checkDesubChildren_cons_of d203_ok d201_l4_ok
private def d204 : DesubTree := (DL 0)
private theorem d204_ok : checkDesubTree certSigmaS10Tbl st_3138 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 2) d204 = true := rfl
private def d201_l2 : List DesubTree := d204 :: d201_l3
private theorem d201_l2_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 2 d201_l2 = true := checkDesubChildren_cons_of d204_ok d201_l3_ok
private def d205 : DesubTree := (DL 0)
private theorem d205_ok : checkDesubTree certSigmaS10Tbl st_3138 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 1) d205 = true := rfl
private def d201_l1 : List DesubTree := d205 :: d201_l2
private theorem d201_l1_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 1 d201_l1 = true := checkDesubChildren_cons_of d205_ok d201_l2_ok
private def d206 : DesubTree := (DL 0)
private theorem d206_ok : checkDesubTree certSigmaS10Tbl st_3138 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 0) d206 = true := rfl
private def d201_l0 : List DesubTree := d206 :: d201_l1
private theorem d201_l0_ok : checkDesubChildren certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 0 d201_l0 = true := checkDesubChildren_cons_of d206_ok d201_l1_ok
private def d201 : DesubTree := BS 0 d201_l0
private theorem d201_ok : checkDesubTree certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 4).setP 1 2) d201 = true := checkDesubTree_branchS_of rfl d201_l0_ok
private def d200_l2 : List DesubTree := d201 :: d200_tl
private theorem d200_l2_ok : checkDesubChildren certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 4) 1 F 2 d200_l2 = true := checkDesubChildren_cons_of d201_ok d200_tl_ok
private def d207 : DesubTree := (DR 4)
private theorem d207_ok : checkDesubTree certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 4).setP 1 1) d207 = true := rfl
private def d200_l1 : List DesubTree := d207 :: d200_l2
private theorem d200_l1_ok : checkDesubChildren certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 4) 1 F 1 d200_l1 = true := checkDesubChildren_cons_of d207_ok d200_l2_ok
private def d208 : DesubTree := (DR 4)
private theorem d208_ok : checkDesubTree certSigmaS10Tbl st_3138 (((A0.setP 0 2).setS 2 4).setP 1 0) d208 = true := rfl
private def d200_l0 : List DesubTree := d208 :: d200_l1
private theorem d200_l0_ok : checkDesubChildren certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 4) 1 F 0 d200_l0 = true := checkDesubChildren_cons_of d208_ok d200_l1_ok
private def d200 : DesubTree := BP 1 d200_l0
private theorem d200_ok : checkDesubTree certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 4) d200 = true := checkDesubTree_branchP_of rfl d200_l0_ok
private def d188_l4 : List DesubTree := d200 :: d188_l5
private theorem d188_l4_ok : checkDesubChildren certSigmaS10Tbl st_3138 (A0.setP 0 2) 2 T 4 d188_l4 = true := checkDesubChildren_cons_of d200_ok d188_l5_ok
private def d209 : DesubTree := (DG 3 0)
private theorem d209_ok : checkDesubTree certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 3) d209 = true := rfl
private def d188_l3 : List DesubTree := d209 :: d188_l4
private theorem d188_l3_ok : checkDesubChildren certSigmaS10Tbl st_3138 (A0.setP 0 2) 2 T 3 d188_l3 = true := checkDesubChildren_cons_of d209_ok d188_l4_ok
private def d210 : DesubTree := (DG 3 0)
private theorem d210_ok : checkDesubTree certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 2) d210 = true := rfl
private def d188_l2 : List DesubTree := d210 :: d188_l3
private theorem d188_l2_ok : checkDesubChildren certSigmaS10Tbl st_3138 (A0.setP 0 2) 2 T 2 d188_l2 = true := checkDesubChildren_cons_of d210_ok d188_l3_ok
private def d211 : DesubTree := (DG 3 0)
private theorem d211_ok : checkDesubTree certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 1) d211 = true := rfl
private def d188_l1 : List DesubTree := d211 :: d188_l2
private theorem d188_l1_ok : checkDesubChildren certSigmaS10Tbl st_3138 (A0.setP 0 2) 2 T 1 d188_l1 = true := checkDesubChildren_cons_of d211_ok d188_l2_ok
private def d212 : DesubTree := (DG 3 0)
private theorem d212_ok : checkDesubTree certSigmaS10Tbl st_3138 ((A0.setP 0 2).setS 2 0) d212 = true := rfl
private def d188_l0 : List DesubTree := d212 :: d188_l1
private theorem d188_l0_ok : checkDesubChildren certSigmaS10Tbl st_3138 (A0.setP 0 2) 2 T 0 d188_l0 = true := checkDesubChildren_cons_of d212_ok d188_l1_ok
private def d188 : DesubTree := BS 2 d188_l0
private theorem d188_ok : checkDesubTree certSigmaS10Tbl st_3138 (A0.setP 0 2) d188 = true := checkDesubTree_branchS_of rfl d188_l0_ok
private def d187_l2 : List DesubTree := d188 :: d187_tl
private theorem d187_l2_ok : checkDesubChildren certSigmaS10Tbl st_3138 A0 0 F 2 d187_l2 = true := checkDesubChildren_cons_of d188_ok d187_tl_ok
private def d213 : DesubTree := (DR 0)
private theorem d213_ok : checkDesubTree certSigmaS10Tbl st_3138 (A0.setP 0 1) d213 = true := rfl
private def d187_l1 : List DesubTree := d213 :: d187_l2
private theorem d187_l1_ok : checkDesubChildren certSigmaS10Tbl st_3138 A0 0 F 1 d187_l1 = true := checkDesubChildren_cons_of d213_ok d187_l2_ok
private def d214 : DesubTree := (DR 0)
private theorem d214_ok : checkDesubTree certSigmaS10Tbl st_3138 (A0.setP 0 0) d214 = true := rfl
private def d187_l0 : List DesubTree := d214 :: d187_l1
private theorem d187_l0_ok : checkDesubChildren certSigmaS10Tbl st_3138 A0 0 F 0 d187_l0 = true := checkDesubChildren_cons_of d214_ok d187_l1_ok
private def d187 : DesubTree := BP 0 d187_l0
private theorem d187_ok : checkDesubTree certSigmaS10Tbl st_3138 A0 d187 = true := checkDesubTree_branchP_of rfl d187_l0_ok
private theorem st_3138_ok : ∃ st mv, certSigmaS10Tbl.get 3138 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3138) (mv := MD d187) rfl (checkSigmaMove_desub_of rfl d187_ok)

private def st_3139 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d215_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d215_tl_ok : checkDesubChildren certSigmaS10Tbl st_3139 A0 0 F 3 d215_tl = true := rfl
private def d216_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3634 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 3635 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d216_tl_ok : checkDesubChildren certSigmaS10Tbl st_3139 (A0.setP 0 2) 0 T 5 d216_tl = true := rfl
private def d217 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3632 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 3633 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d217_ok : checkDesubTree certSigmaS10Tbl st_3139 ((A0.setP 0 2).setS 0 4) d217 = true := rfl
private def d216_l4 : List DesubTree := d217 :: d216_tl
private theorem d216_l4_ok : checkDesubChildren certSigmaS10Tbl st_3139 (A0.setP 0 2) 0 T 4 d216_l4 = true := checkDesubChildren_cons_of d217_ok d216_tl_ok
private def d218 : DesubTree := (DL 0)
private theorem d218_ok : checkDesubTree certSigmaS10Tbl st_3139 ((A0.setP 0 2).setS 0 3) d218 = true := rfl
private def d216_l3 : List DesubTree := d218 :: d216_l4
private theorem d216_l3_ok : checkDesubChildren certSigmaS10Tbl st_3139 (A0.setP 0 2) 0 T 3 d216_l3 = true := checkDesubChildren_cons_of d218_ok d216_l4_ok
private def d219 : DesubTree := (DL 0)
private theorem d219_ok : checkDesubTree certSigmaS10Tbl st_3139 ((A0.setP 0 2).setS 0 2) d219 = true := rfl
private def d216_l2 : List DesubTree := d219 :: d216_l3
private theorem d216_l2_ok : checkDesubChildren certSigmaS10Tbl st_3139 (A0.setP 0 2) 0 T 2 d216_l2 = true := checkDesubChildren_cons_of d219_ok d216_l3_ok
private def d220 : DesubTree := (DL 0)
private theorem d220_ok : checkDesubTree certSigmaS10Tbl st_3139 ((A0.setP 0 2).setS 0 1) d220 = true := rfl
private def d216_l1 : List DesubTree := d220 :: d216_l2
private theorem d216_l1_ok : checkDesubChildren certSigmaS10Tbl st_3139 (A0.setP 0 2) 0 T 1 d216_l1 = true := checkDesubChildren_cons_of d220_ok d216_l2_ok
private def d221 : DesubTree := (DL 0)
private theorem d221_ok : checkDesubTree certSigmaS10Tbl st_3139 ((A0.setP 0 2).setS 0 0) d221 = true := rfl
private def d216_l0 : List DesubTree := d221 :: d216_l1
private theorem d216_l0_ok : checkDesubChildren certSigmaS10Tbl st_3139 (A0.setP 0 2) 0 T 0 d216_l0 = true := checkDesubChildren_cons_of d221_ok d216_l1_ok
private def d216 : DesubTree := BS 0 d216_l0
private theorem d216_ok : checkDesubTree certSigmaS10Tbl st_3139 (A0.setP 0 2) d216 = true := checkDesubTree_branchS_of rfl d216_l0_ok
private def d215_l2 : List DesubTree := d216 :: d215_tl
private theorem d215_l2_ok : checkDesubChildren certSigmaS10Tbl st_3139 A0 0 F 2 d215_l2 = true := checkDesubChildren_cons_of d216_ok d215_tl_ok
private def d222 : DesubTree := (DR 0)
private theorem d222_ok : checkDesubTree certSigmaS10Tbl st_3139 (A0.setP 0 1) d222 = true := rfl
private def d215_l1 : List DesubTree := d222 :: d215_l2
private theorem d215_l1_ok : checkDesubChildren certSigmaS10Tbl st_3139 A0 0 F 1 d215_l1 = true := checkDesubChildren_cons_of d222_ok d215_l2_ok
private def d223 : DesubTree := (DR 0)
private theorem d223_ok : checkDesubTree certSigmaS10Tbl st_3139 (A0.setP 0 0) d223 = true := rfl
private def d215_l0 : List DesubTree := d223 :: d215_l1
private theorem d215_l0_ok : checkDesubChildren certSigmaS10Tbl st_3139 A0 0 F 0 d215_l0 = true := checkDesubChildren_cons_of d223_ok d215_l1_ok
private def d215 : DesubTree := BP 0 d215_l0
private theorem d215_ok : checkDesubTree certSigmaS10Tbl st_3139 A0 d215 = true := checkDesubTree_branchP_of rfl d215_l0_ok
private theorem st_3139_ok : ∃ st mv, certSigmaS10Tbl.get 3139 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3139) (mv := MD d215) rfl (checkSigmaMove_desub_of rfl d215_ok)

private def st_3140 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] [])] 7)
private def d224_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d224_tl_ok : checkDesubChildren certSigmaS10Tbl st_3140 A0 0 T 7 d224_tl = true := rfl
private def d225_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d225_tl_ok : checkDesubChildren certSigmaS10Tbl st_3140 (A0.setS 0 6) 2 F 5 d225_tl = true := rfl
private def d226_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d226_tl_ok : checkDesubChildren certSigmaS10Tbl st_3140 ((A0.setS 0 6).setP 2 4) 1 T 0 d226_tl = true := rfl
private def d226 : DesubTree := BS 1 d226_tl
private theorem d226_ok : checkDesubTree certSigmaS10Tbl st_3140 ((A0.setS 0 6).setP 2 4) d226 = true := checkDesubTree_branchS_of rfl d226_tl_ok
private def d225_l4 : List DesubTree := d226 :: d225_tl
private theorem d225_l4_ok : checkDesubChildren certSigmaS10Tbl st_3140 (A0.setS 0 6) 2 F 4 d225_l4 = true := checkDesubChildren_cons_of d226_ok d225_tl_ok
private def d227 : DesubTree := (DG 3 1)
private theorem d227_ok : checkDesubTree certSigmaS10Tbl st_3140 ((A0.setS 0 6).setP 2 3) d227 = true := rfl
private def d225_l3 : List DesubTree := d227 :: d225_l4
private theorem d225_l3_ok : checkDesubChildren certSigmaS10Tbl st_3140 (A0.setS 0 6) 2 F 3 d225_l3 = true := checkDesubChildren_cons_of d227_ok d225_l4_ok
private def d228 : DesubTree := (DG 3 1)
private theorem d228_ok : checkDesubTree certSigmaS10Tbl st_3140 ((A0.setS 0 6).setP 2 2) d228 = true := rfl
private def d225_l2 : List DesubTree := d228 :: d225_l3
private theorem d225_l2_ok : checkDesubChildren certSigmaS10Tbl st_3140 (A0.setS 0 6) 2 F 2 d225_l2 = true := checkDesubChildren_cons_of d228_ok d225_l3_ok
private def d229 : DesubTree := (DG 3 1)
private theorem d229_ok : checkDesubTree certSigmaS10Tbl st_3140 ((A0.setS 0 6).setP 2 1) d229 = true := rfl
private def d225_l1 : List DesubTree := d229 :: d225_l2
private theorem d225_l1_ok : checkDesubChildren certSigmaS10Tbl st_3140 (A0.setS 0 6) 2 F 1 d225_l1 = true := checkDesubChildren_cons_of d229_ok d225_l2_ok
private def d230 : DesubTree := (DG 3 1)
private theorem d230_ok : checkDesubTree certSigmaS10Tbl st_3140 ((A0.setS 0 6).setP 2 0) d230 = true := rfl
private def d225_l0 : List DesubTree := d230 :: d225_l1
private theorem d225_l0_ok : checkDesubChildren certSigmaS10Tbl st_3140 (A0.setS 0 6) 2 F 0 d225_l0 = true := checkDesubChildren_cons_of d230_ok d225_l1_ok
private def d225 : DesubTree := BP 2 d225_l0
private theorem d225_ok : checkDesubTree certSigmaS10Tbl st_3140 (A0.setS 0 6) d225 = true := checkDesubTree_branchP_of rfl d225_l0_ok
private def d224_l6 : List DesubTree := d225 :: d224_tl
private theorem d224_l6_ok : checkDesubChildren certSigmaS10Tbl st_3140 A0 0 T 6 d224_l6 = true := checkDesubChildren_cons_of d225_ok d224_tl_ok
private def d231 : DesubTree := (DL 0)
private theorem d231_ok : checkDesubTree certSigmaS10Tbl st_3140 (A0.setS 0 5) d231 = true := rfl
private def d224_l5 : List DesubTree := d231 :: d224_l6
private theorem d224_l5_ok : checkDesubChildren certSigmaS10Tbl st_3140 A0 0 T 5 d224_l5 = true := checkDesubChildren_cons_of d231_ok d224_l6_ok
private def d232 : DesubTree := (DL 0)
private theorem d232_ok : checkDesubTree certSigmaS10Tbl st_3140 (A0.setS 0 4) d232 = true := rfl
private def d224_l4 : List DesubTree := d232 :: d224_l5
private theorem d224_l4_ok : checkDesubChildren certSigmaS10Tbl st_3140 A0 0 T 4 d224_l4 = true := checkDesubChildren_cons_of d232_ok d224_l5_ok
private def d233 : DesubTree := (DL 0)
private theorem d233_ok : checkDesubTree certSigmaS10Tbl st_3140 (A0.setS 0 3) d233 = true := rfl
private def d224_l3 : List DesubTree := d233 :: d224_l4
private theorem d224_l3_ok : checkDesubChildren certSigmaS10Tbl st_3140 A0 0 T 3 d224_l3 = true := checkDesubChildren_cons_of d233_ok d224_l4_ok
private def d234 : DesubTree := (DL 0)
private theorem d234_ok : checkDesubTree certSigmaS10Tbl st_3140 (A0.setS 0 2) d234 = true := rfl
private def d224_l2 : List DesubTree := d234 :: d224_l3
private theorem d224_l2_ok : checkDesubChildren certSigmaS10Tbl st_3140 A0 0 T 2 d224_l2 = true := checkDesubChildren_cons_of d234_ok d224_l3_ok
private def d235 : DesubTree := (DL 0)
private theorem d235_ok : checkDesubTree certSigmaS10Tbl st_3140 (A0.setS 0 1) d235 = true := rfl
private def d224_l1 : List DesubTree := d235 :: d224_l2
private theorem d224_l1_ok : checkDesubChildren certSigmaS10Tbl st_3140 A0 0 T 1 d224_l1 = true := checkDesubChildren_cons_of d235_ok d224_l2_ok
private def d236 : DesubTree := (DL 0)
private theorem d236_ok : checkDesubTree certSigmaS10Tbl st_3140 (A0.setS 0 0) d236 = true := rfl
private def d224_l0 : List DesubTree := d236 :: d224_l1
private theorem d224_l0_ok : checkDesubChildren certSigmaS10Tbl st_3140 A0 0 T 0 d224_l0 = true := checkDesubChildren_cons_of d236_ok d224_l1_ok
private def d224 : DesubTree := BS 0 d224_l0
private theorem d224_ok : checkDesubTree certSigmaS10Tbl st_3140 A0 d224 = true := checkDesubTree_branchS_of rfl d224_l0_ok
private theorem st_3140_ok : ∃ st mv, certSigmaS10Tbl.get 3140 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3140) (mv := MD d224) rfl (checkSigmaMove_desub_of rfl d224_ok)

private def st_3141 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 3)
private def d237_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DN (SW 3630 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d237_tl_ok : checkDesubChildren certSigmaS10Tbl st_3141 A0 0 T 0 d237_tl = true := rfl
private def d237 : DesubTree := BS 0 d237_tl
private theorem d237_ok : checkDesubTree certSigmaS10Tbl st_3141 A0 d237 = true := checkDesubTree_branchS_of rfl d237_tl_ok
private theorem st_3141_ok : ∃ st mv, certSigmaS10Tbl.get 3141 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3141) (mv := MD d237) rfl (checkSigmaMove_desub_of rfl d237_ok)

private def st_3142 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d238_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d238_tl_ok : checkDesubChildren certSigmaS10Tbl st_3142 A0 0 F 3 d238_tl = true := rfl
private def d239_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d239_tl_ok : checkDesubChildren certSigmaS10Tbl st_3142 (A0.setP 0 2) 2 T 8 d239_tl = true := rfl
private def d240_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d240_tl_ok : checkDesubChildren certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 7) 1 F 3 d240_tl = true := rfl
private def d241_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 705 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 707 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d241_tl_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 5 d241_tl = true := rfl
private def d242 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d242_ok : checkDesubTree certSigmaS10Tbl st_3142 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 4) d242 = true := rfl
private def d241_l4 : List DesubTree := d242 :: d241_tl
private theorem d241_l4_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 4 d241_l4 = true := checkDesubChildren_cons_of d242_ok d241_tl_ok
private def d243 : DesubTree := (DL 0)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl st_3142 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 3) d243 = true := rfl
private def d241_l3 : List DesubTree := d243 :: d241_l4
private theorem d241_l3_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 3 d241_l3 = true := checkDesubChildren_cons_of d243_ok d241_l4_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl st_3142 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 2) d244 = true := rfl
private def d241_l2 : List DesubTree := d244 :: d241_l3
private theorem d241_l2_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 2 d241_l2 = true := checkDesubChildren_cons_of d244_ok d241_l3_ok
private def d245 : DesubTree := (DL 0)
private theorem d245_ok : checkDesubTree certSigmaS10Tbl st_3142 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 1) d245 = true := rfl
private def d241_l1 : List DesubTree := d245 :: d241_l2
private theorem d241_l1_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 1 d241_l1 = true := checkDesubChildren_cons_of d245_ok d241_l2_ok
private def d246 : DesubTree := (DL 0)
private theorem d246_ok : checkDesubTree certSigmaS10Tbl st_3142 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 0) d246 = true := rfl
private def d241_l0 : List DesubTree := d246 :: d241_l1
private theorem d241_l0_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 0 d241_l0 = true := checkDesubChildren_cons_of d246_ok d241_l1_ok
private def d241 : DesubTree := BS 0 d241_l0
private theorem d241_ok : checkDesubTree certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 7).setP 1 2) d241 = true := checkDesubTree_branchS_of rfl d241_l0_ok
private def d240_l2 : List DesubTree := d241 :: d240_tl
private theorem d240_l2_ok : checkDesubChildren certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 7) 1 F 2 d240_l2 = true := checkDesubChildren_cons_of d241_ok d240_tl_ok
private def d247 : DesubTree := (DR 4)
private theorem d247_ok : checkDesubTree certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 7).setP 1 1) d247 = true := rfl
private def d240_l1 : List DesubTree := d247 :: d240_l2
private theorem d240_l1_ok : checkDesubChildren certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 7) 1 F 1 d240_l1 = true := checkDesubChildren_cons_of d247_ok d240_l2_ok
private def d248 : DesubTree := (DR 4)
private theorem d248_ok : checkDesubTree certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 7).setP 1 0) d248 = true := rfl
private def d240_l0 : List DesubTree := d248 :: d240_l1
private theorem d240_l0_ok : checkDesubChildren certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 7) 1 F 0 d240_l0 = true := checkDesubChildren_cons_of d248_ok d240_l1_ok
private def d240 : DesubTree := BP 1 d240_l0
private theorem d240_ok : checkDesubTree certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 7) d240 = true := checkDesubTree_branchP_of rfl d240_l0_ok
private def d239_l7 : List DesubTree := d240 :: d239_tl
private theorem d239_l7_ok : checkDesubChildren certSigmaS10Tbl st_3142 (A0.setP 0 2) 2 T 7 d239_l7 = true := checkDesubChildren_cons_of d240_ok d239_tl_ok
private def d249 : DesubTree := (DG 3 0)
private theorem d249_ok : checkDesubTree certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 6) d249 = true := rfl
private def d239_l6 : List DesubTree := d249 :: d239_l7
private theorem d239_l6_ok : checkDesubChildren certSigmaS10Tbl st_3142 (A0.setP 0 2) 2 T 6 d239_l6 = true := checkDesubChildren_cons_of d249_ok d239_l7_ok
private def d250 : DesubTree := (DG 3 0)
private theorem d250_ok : checkDesubTree certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 5) d250 = true := rfl
private def d239_l5 : List DesubTree := d250 :: d239_l6
private theorem d239_l5_ok : checkDesubChildren certSigmaS10Tbl st_3142 (A0.setP 0 2) 2 T 5 d239_l5 = true := checkDesubChildren_cons_of d250_ok d239_l6_ok
private def d251_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d251_tl_ok : checkDesubChildren certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 4) 1 F 3 d251_tl = true := rfl
private def d252_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 704 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d252_tl_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 5 d252_tl = true := rfl
private def d253 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 702 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d253_ok : checkDesubTree certSigmaS10Tbl st_3142 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 4) d253 = true := rfl
private def d252_l4 : List DesubTree := d253 :: d252_tl
private theorem d252_l4_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 4 d252_l4 = true := checkDesubChildren_cons_of d253_ok d252_tl_ok
private def d254 : DesubTree := (DL 0)
private theorem d254_ok : checkDesubTree certSigmaS10Tbl st_3142 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 3) d254 = true := rfl
private def d252_l3 : List DesubTree := d254 :: d252_l4
private theorem d252_l3_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 3 d252_l3 = true := checkDesubChildren_cons_of d254_ok d252_l4_ok
private def d255 : DesubTree := (DL 0)
private theorem d255_ok : checkDesubTree certSigmaS10Tbl st_3142 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 2) d255 = true := rfl
private def d252_l2 : List DesubTree := d255 :: d252_l3
private theorem d252_l2_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 2 d252_l2 = true := checkDesubChildren_cons_of d255_ok d252_l3_ok
private def d256 : DesubTree := (DL 0)
private theorem d256_ok : checkDesubTree certSigmaS10Tbl st_3142 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 1) d256 = true := rfl
private def d252_l1 : List DesubTree := d256 :: d252_l2
private theorem d252_l1_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 1 d252_l1 = true := checkDesubChildren_cons_of d256_ok d252_l2_ok
private def d257 : DesubTree := (DL 0)
private theorem d257_ok : checkDesubTree certSigmaS10Tbl st_3142 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 0) d257 = true := rfl
private def d252_l0 : List DesubTree := d257 :: d252_l1
private theorem d252_l0_ok : checkDesubChildren certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 0 d252_l0 = true := checkDesubChildren_cons_of d257_ok d252_l1_ok
private def d252 : DesubTree := BS 0 d252_l0
private theorem d252_ok : checkDesubTree certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 4).setP 1 2) d252 = true := checkDesubTree_branchS_of rfl d252_l0_ok
private def d251_l2 : List DesubTree := d252 :: d251_tl
private theorem d251_l2_ok : checkDesubChildren certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 4) 1 F 2 d251_l2 = true := checkDesubChildren_cons_of d252_ok d251_tl_ok
private def d258 : DesubTree := (DR 4)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 4).setP 1 1) d258 = true := rfl
private def d251_l1 : List DesubTree := d258 :: d251_l2
private theorem d251_l1_ok : checkDesubChildren certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 4) 1 F 1 d251_l1 = true := checkDesubChildren_cons_of d258_ok d251_l2_ok
private def d259 : DesubTree := (DR 4)
private theorem d259_ok : checkDesubTree certSigmaS10Tbl st_3142 (((A0.setP 0 2).setS 2 4).setP 1 0) d259 = true := rfl
private def d251_l0 : List DesubTree := d259 :: d251_l1
private theorem d251_l0_ok : checkDesubChildren certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 4) 1 F 0 d251_l0 = true := checkDesubChildren_cons_of d259_ok d251_l1_ok
private def d251 : DesubTree := BP 1 d251_l0
private theorem d251_ok : checkDesubTree certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 4) d251 = true := checkDesubTree_branchP_of rfl d251_l0_ok
private def d239_l4 : List DesubTree := d251 :: d239_l5
private theorem d239_l4_ok : checkDesubChildren certSigmaS10Tbl st_3142 (A0.setP 0 2) 2 T 4 d239_l4 = true := checkDesubChildren_cons_of d251_ok d239_l5_ok
private def d260 : DesubTree := (DG 3 0)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 3) d260 = true := rfl
private def d239_l3 : List DesubTree := d260 :: d239_l4
private theorem d239_l3_ok : checkDesubChildren certSigmaS10Tbl st_3142 (A0.setP 0 2) 2 T 3 d239_l3 = true := checkDesubChildren_cons_of d260_ok d239_l4_ok
private def d261 : DesubTree := (DG 3 0)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 2) d261 = true := rfl
private def d239_l2 : List DesubTree := d261 :: d239_l3
private theorem d239_l2_ok : checkDesubChildren certSigmaS10Tbl st_3142 (A0.setP 0 2) 2 T 2 d239_l2 = true := checkDesubChildren_cons_of d261_ok d239_l3_ok
private def d262 : DesubTree := (DG 3 0)
private theorem d262_ok : checkDesubTree certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 1) d262 = true := rfl
private def d239_l1 : List DesubTree := d262 :: d239_l2
private theorem d239_l1_ok : checkDesubChildren certSigmaS10Tbl st_3142 (A0.setP 0 2) 2 T 1 d239_l1 = true := checkDesubChildren_cons_of d262_ok d239_l2_ok
private def d263 : DesubTree := (DG 3 0)
private theorem d263_ok : checkDesubTree certSigmaS10Tbl st_3142 ((A0.setP 0 2).setS 2 0) d263 = true := rfl
private def d239_l0 : List DesubTree := d263 :: d239_l1
private theorem d239_l0_ok : checkDesubChildren certSigmaS10Tbl st_3142 (A0.setP 0 2) 2 T 0 d239_l0 = true := checkDesubChildren_cons_of d263_ok d239_l1_ok
private def d239 : DesubTree := BS 2 d239_l0
private theorem d239_ok : checkDesubTree certSigmaS10Tbl st_3142 (A0.setP 0 2) d239 = true := checkDesubTree_branchS_of rfl d239_l0_ok
private def d238_l2 : List DesubTree := d239 :: d238_tl
private theorem d238_l2_ok : checkDesubChildren certSigmaS10Tbl st_3142 A0 0 F 2 d238_l2 = true := checkDesubChildren_cons_of d239_ok d238_tl_ok
private def d264 : DesubTree := (DR 0)
private theorem d264_ok : checkDesubTree certSigmaS10Tbl st_3142 (A0.setP 0 1) d264 = true := rfl
private def d238_l1 : List DesubTree := d264 :: d238_l2
private theorem d238_l1_ok : checkDesubChildren certSigmaS10Tbl st_3142 A0 0 F 1 d238_l1 = true := checkDesubChildren_cons_of d264_ok d238_l2_ok
private def d265 : DesubTree := (DR 0)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl st_3142 (A0.setP 0 0) d265 = true := rfl
private def d238_l0 : List DesubTree := d265 :: d238_l1
private theorem d238_l0_ok : checkDesubChildren certSigmaS10Tbl st_3142 A0 0 F 0 d238_l0 = true := checkDesubChildren_cons_of d265_ok d238_l1_ok
private def d238 : DesubTree := BP 0 d238_l0
private theorem d238_ok : checkDesubTree certSigmaS10Tbl st_3142 A0 d238 = true := checkDesubTree_branchP_of rfl d238_l0_ok
private theorem st_3142_ok : ∃ st mv, certSigmaS10Tbl.get 3142 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3142) (mv := MD d238) rfl (checkSigmaMove_desub_of rfl d238_ok)

private def st_3143 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d266_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d266_tl_ok : checkDesubChildren certSigmaS10Tbl st_3143 A0 0 F 3 d266_tl = true := rfl
private def d267_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d267_tl_ok : checkDesubChildren certSigmaS10Tbl st_3143 (A0.setP 0 2) 2 T 8 d267_tl = true := rfl
private def d268_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d268_tl_ok : checkDesubChildren certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 7) 1 F 3 d268_tl = true := rfl
private def d269_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3644 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 3646 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d269_tl_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 5 d269_tl = true := rfl
private def d270 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3642 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 3643 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d270_ok : checkDesubTree certSigmaS10Tbl st_3143 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 4) d270 = true := rfl
private def d269_l4 : List DesubTree := d270 :: d269_tl
private theorem d269_l4_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 4 d269_l4 = true := checkDesubChildren_cons_of d270_ok d269_tl_ok
private def d271 : DesubTree := (DL 0)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl st_3143 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 3) d271 = true := rfl
private def d269_l3 : List DesubTree := d271 :: d269_l4
private theorem d269_l3_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 3 d269_l3 = true := checkDesubChildren_cons_of d271_ok d269_l4_ok
private def d272 : DesubTree := (DL 0)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl st_3143 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 2) d272 = true := rfl
private def d269_l2 : List DesubTree := d272 :: d269_l3
private theorem d269_l2_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 2 d269_l2 = true := checkDesubChildren_cons_of d272_ok d269_l3_ok
private def d273 : DesubTree := (DL 0)
private theorem d273_ok : checkDesubTree certSigmaS10Tbl st_3143 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 1) d273 = true := rfl
private def d269_l1 : List DesubTree := d273 :: d269_l2
private theorem d269_l1_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 1 d269_l1 = true := checkDesubChildren_cons_of d273_ok d269_l2_ok
private def d274 : DesubTree := (DL 0)
private theorem d274_ok : checkDesubTree certSigmaS10Tbl st_3143 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 0) d274 = true := rfl
private def d269_l0 : List DesubTree := d274 :: d269_l1
private theorem d269_l0_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 0 d269_l0 = true := checkDesubChildren_cons_of d274_ok d269_l1_ok
private def d269 : DesubTree := BS 0 d269_l0
private theorem d269_ok : checkDesubTree certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 7).setP 1 2) d269 = true := checkDesubTree_branchS_of rfl d269_l0_ok
private def d268_l2 : List DesubTree := d269 :: d268_tl
private theorem d268_l2_ok : checkDesubChildren certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 7) 1 F 2 d268_l2 = true := checkDesubChildren_cons_of d269_ok d268_tl_ok
private def d275 : DesubTree := (DR 4)
private theorem d275_ok : checkDesubTree certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 7).setP 1 1) d275 = true := rfl
private def d268_l1 : List DesubTree := d275 :: d268_l2
private theorem d268_l1_ok : checkDesubChildren certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 7) 1 F 1 d268_l1 = true := checkDesubChildren_cons_of d275_ok d268_l2_ok
private def d276 : DesubTree := (DR 4)
private theorem d276_ok : checkDesubTree certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 7).setP 1 0) d276 = true := rfl
private def d268_l0 : List DesubTree := d276 :: d268_l1
private theorem d268_l0_ok : checkDesubChildren certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 7) 1 F 0 d268_l0 = true := checkDesubChildren_cons_of d276_ok d268_l1_ok
private def d268 : DesubTree := BP 1 d268_l0
private theorem d268_ok : checkDesubTree certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 7) d268 = true := checkDesubTree_branchP_of rfl d268_l0_ok
private def d267_l7 : List DesubTree := d268 :: d267_tl
private theorem d267_l7_ok : checkDesubChildren certSigmaS10Tbl st_3143 (A0.setP 0 2) 2 T 7 d267_l7 = true := checkDesubChildren_cons_of d268_ok d267_tl_ok
private def d277 : DesubTree := (DG 3 0)
private theorem d277_ok : checkDesubTree certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 6) d277 = true := rfl
private def d267_l6 : List DesubTree := d277 :: d267_l7
private theorem d267_l6_ok : checkDesubChildren certSigmaS10Tbl st_3143 (A0.setP 0 2) 2 T 6 d267_l6 = true := checkDesubChildren_cons_of d277_ok d267_l7_ok
private def d278 : DesubTree := (DG 3 0)
private theorem d278_ok : checkDesubTree certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 5) d278 = true := rfl
private def d267_l5 : List DesubTree := d278 :: d267_l6
private theorem d267_l5_ok : checkDesubChildren certSigmaS10Tbl st_3143 (A0.setP 0 2) 2 T 5 d267_l5 = true := checkDesubChildren_cons_of d278_ok d267_l6_ok
private def d279_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d279_tl_ok : checkDesubChildren certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 4) 1 F 3 d279_tl = true := rfl
private def d280_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 913 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 3645 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d280_tl_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 5 d280_tl = true := rfl
private def d281 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3641 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 926 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d281_ok : checkDesubTree certSigmaS10Tbl st_3143 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 4) d281 = true := rfl
private def d280_l4 : List DesubTree := d281 :: d280_tl
private theorem d280_l4_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 4 d280_l4 = true := checkDesubChildren_cons_of d281_ok d280_tl_ok
private def d282 : DesubTree := (DL 0)
private theorem d282_ok : checkDesubTree certSigmaS10Tbl st_3143 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 3) d282 = true := rfl
private def d280_l3 : List DesubTree := d282 :: d280_l4
private theorem d280_l3_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 3 d280_l3 = true := checkDesubChildren_cons_of d282_ok d280_l4_ok
private def d283 : DesubTree := (DL 0)
private theorem d283_ok : checkDesubTree certSigmaS10Tbl st_3143 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 2) d283 = true := rfl
private def d280_l2 : List DesubTree := d283 :: d280_l3
private theorem d280_l2_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 2 d280_l2 = true := checkDesubChildren_cons_of d283_ok d280_l3_ok
private def d284 : DesubTree := (DL 0)
private theorem d284_ok : checkDesubTree certSigmaS10Tbl st_3143 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 1) d284 = true := rfl
private def d280_l1 : List DesubTree := d284 :: d280_l2
private theorem d280_l1_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 1 d280_l1 = true := checkDesubChildren_cons_of d284_ok d280_l2_ok
private def d285 : DesubTree := (DL 0)
private theorem d285_ok : checkDesubTree certSigmaS10Tbl st_3143 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 0) d285 = true := rfl
private def d280_l0 : List DesubTree := d285 :: d280_l1
private theorem d280_l0_ok : checkDesubChildren certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 0 d280_l0 = true := checkDesubChildren_cons_of d285_ok d280_l1_ok
private def d280 : DesubTree := BS 0 d280_l0
private theorem d280_ok : checkDesubTree certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 4).setP 1 2) d280 = true := checkDesubTree_branchS_of rfl d280_l0_ok
private def d279_l2 : List DesubTree := d280 :: d279_tl
private theorem d279_l2_ok : checkDesubChildren certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 4) 1 F 2 d279_l2 = true := checkDesubChildren_cons_of d280_ok d279_tl_ok
private def d286 : DesubTree := (DR 4)
private theorem d286_ok : checkDesubTree certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 4).setP 1 1) d286 = true := rfl
private def d279_l1 : List DesubTree := d286 :: d279_l2
private theorem d279_l1_ok : checkDesubChildren certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 4) 1 F 1 d279_l1 = true := checkDesubChildren_cons_of d286_ok d279_l2_ok
private def d287 : DesubTree := (DR 4)
private theorem d287_ok : checkDesubTree certSigmaS10Tbl st_3143 (((A0.setP 0 2).setS 2 4).setP 1 0) d287 = true := rfl
private def d279_l0 : List DesubTree := d287 :: d279_l1
private theorem d279_l0_ok : checkDesubChildren certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 4) 1 F 0 d279_l0 = true := checkDesubChildren_cons_of d287_ok d279_l1_ok
private def d279 : DesubTree := BP 1 d279_l0
private theorem d279_ok : checkDesubTree certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 4) d279 = true := checkDesubTree_branchP_of rfl d279_l0_ok
private def d267_l4 : List DesubTree := d279 :: d267_l5
private theorem d267_l4_ok : checkDesubChildren certSigmaS10Tbl st_3143 (A0.setP 0 2) 2 T 4 d267_l4 = true := checkDesubChildren_cons_of d279_ok d267_l5_ok
private def d288 : DesubTree := (DG 3 0)
private theorem d288_ok : checkDesubTree certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 3) d288 = true := rfl
private def d267_l3 : List DesubTree := d288 :: d267_l4
private theorem d267_l3_ok : checkDesubChildren certSigmaS10Tbl st_3143 (A0.setP 0 2) 2 T 3 d267_l3 = true := checkDesubChildren_cons_of d288_ok d267_l4_ok
private def d289 : DesubTree := (DG 3 0)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 2) d289 = true := rfl
private def d267_l2 : List DesubTree := d289 :: d267_l3
private theorem d267_l2_ok : checkDesubChildren certSigmaS10Tbl st_3143 (A0.setP 0 2) 2 T 2 d267_l2 = true := checkDesubChildren_cons_of d289_ok d267_l3_ok
private def d290 : DesubTree := (DG 3 0)
private theorem d290_ok : checkDesubTree certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 1) d290 = true := rfl
private def d267_l1 : List DesubTree := d290 :: d267_l2
private theorem d267_l1_ok : checkDesubChildren certSigmaS10Tbl st_3143 (A0.setP 0 2) 2 T 1 d267_l1 = true := checkDesubChildren_cons_of d290_ok d267_l2_ok
private def d291 : DesubTree := (DG 3 0)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl st_3143 ((A0.setP 0 2).setS 2 0) d291 = true := rfl
private def d267_l0 : List DesubTree := d291 :: d267_l1
private theorem d267_l0_ok : checkDesubChildren certSigmaS10Tbl st_3143 (A0.setP 0 2) 2 T 0 d267_l0 = true := checkDesubChildren_cons_of d291_ok d267_l1_ok
private def d267 : DesubTree := BS 2 d267_l0
private theorem d267_ok : checkDesubTree certSigmaS10Tbl st_3143 (A0.setP 0 2) d267 = true := checkDesubTree_branchS_of rfl d267_l0_ok
private def d266_l2 : List DesubTree := d267 :: d266_tl
private theorem d266_l2_ok : checkDesubChildren certSigmaS10Tbl st_3143 A0 0 F 2 d266_l2 = true := checkDesubChildren_cons_of d267_ok d266_tl_ok
private def d292 : DesubTree := (DR 0)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl st_3143 (A0.setP 0 1) d292 = true := rfl
private def d266_l1 : List DesubTree := d292 :: d266_l2
private theorem d266_l1_ok : checkDesubChildren certSigmaS10Tbl st_3143 A0 0 F 1 d266_l1 = true := checkDesubChildren_cons_of d292_ok d266_l2_ok
private def d293 : DesubTree := (DR 0)
private theorem d293_ok : checkDesubTree certSigmaS10Tbl st_3143 (A0.setP 0 0) d293 = true := rfl
private def d266_l0 : List DesubTree := d293 :: d266_l1
private theorem d266_l0_ok : checkDesubChildren certSigmaS10Tbl st_3143 A0 0 F 0 d266_l0 = true := checkDesubChildren_cons_of d293_ok d266_l1_ok
private def d266 : DesubTree := BP 0 d266_l0
private theorem d266_ok : checkDesubTree certSigmaS10Tbl st_3143 A0 d266 = true := checkDesubTree_branchP_of rfl d266_l0_ok
private theorem st_3143_ok : ∃ st mv, certSigmaS10Tbl.get 3143 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3143) (mv := MD d266) rfl (checkSigmaMove_desub_of rfl d266_ok)

private def st_3144 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 7)
private def d294_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d294_tl_ok : checkDesubChildren certSigmaS10Tbl st_3144 A0 0 T 7 d294_tl = true := rfl
private def d295_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d295_tl_ok : checkDesubChildren certSigmaS10Tbl st_3144 (A0.setS 0 6) 2 F 5 d295_tl = true := rfl
private def d296_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3622 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d296_tl_ok : checkDesubChildren certSigmaS10Tbl st_3144 ((A0.setS 0 6).setP 2 4) 1 T 0 d296_tl = true := rfl
private def d296 : DesubTree := BS 1 d296_tl
private theorem d296_ok : checkDesubTree certSigmaS10Tbl st_3144 ((A0.setS 0 6).setP 2 4) d296 = true := checkDesubTree_branchS_of rfl d296_tl_ok
private def d295_l4 : List DesubTree := d296 :: d295_tl
private theorem d295_l4_ok : checkDesubChildren certSigmaS10Tbl st_3144 (A0.setS 0 6) 2 F 4 d295_l4 = true := checkDesubChildren_cons_of d296_ok d295_tl_ok
private def d297 : DesubTree := (DG 3 1)
private theorem d297_ok : checkDesubTree certSigmaS10Tbl st_3144 ((A0.setS 0 6).setP 2 3) d297 = true := rfl
private def d295_l3 : List DesubTree := d297 :: d295_l4
private theorem d295_l3_ok : checkDesubChildren certSigmaS10Tbl st_3144 (A0.setS 0 6) 2 F 3 d295_l3 = true := checkDesubChildren_cons_of d297_ok d295_l4_ok
private def d298 : DesubTree := (DG 3 1)
private theorem d298_ok : checkDesubTree certSigmaS10Tbl st_3144 ((A0.setS 0 6).setP 2 2) d298 = true := rfl
private def d295_l2 : List DesubTree := d298 :: d295_l3
private theorem d295_l2_ok : checkDesubChildren certSigmaS10Tbl st_3144 (A0.setS 0 6) 2 F 2 d295_l2 = true := checkDesubChildren_cons_of d298_ok d295_l3_ok
private def d299 : DesubTree := (DG 3 1)
private theorem d299_ok : checkDesubTree certSigmaS10Tbl st_3144 ((A0.setS 0 6).setP 2 1) d299 = true := rfl
private def d295_l1 : List DesubTree := d299 :: d295_l2
private theorem d295_l1_ok : checkDesubChildren certSigmaS10Tbl st_3144 (A0.setS 0 6) 2 F 1 d295_l1 = true := checkDesubChildren_cons_of d299_ok d295_l2_ok
private def d300 : DesubTree := (DG 3 1)
private theorem d300_ok : checkDesubTree certSigmaS10Tbl st_3144 ((A0.setS 0 6).setP 2 0) d300 = true := rfl
private def d295_l0 : List DesubTree := d300 :: d295_l1
private theorem d295_l0_ok : checkDesubChildren certSigmaS10Tbl st_3144 (A0.setS 0 6) 2 F 0 d295_l0 = true := checkDesubChildren_cons_of d300_ok d295_l1_ok
private def d295 : DesubTree := BP 2 d295_l0
private theorem d295_ok : checkDesubTree certSigmaS10Tbl st_3144 (A0.setS 0 6) d295 = true := checkDesubTree_branchP_of rfl d295_l0_ok
private def d294_l6 : List DesubTree := d295 :: d294_tl
private theorem d294_l6_ok : checkDesubChildren certSigmaS10Tbl st_3144 A0 0 T 6 d294_l6 = true := checkDesubChildren_cons_of d295_ok d294_tl_ok
private def d301 : DesubTree := (DL 0)
private theorem d301_ok : checkDesubTree certSigmaS10Tbl st_3144 (A0.setS 0 5) d301 = true := rfl
private def d294_l5 : List DesubTree := d301 :: d294_l6
private theorem d294_l5_ok : checkDesubChildren certSigmaS10Tbl st_3144 A0 0 T 5 d294_l5 = true := checkDesubChildren_cons_of d301_ok d294_l6_ok
private def d302 : DesubTree := (DL 0)
private theorem d302_ok : checkDesubTree certSigmaS10Tbl st_3144 (A0.setS 0 4) d302 = true := rfl
private def d294_l4 : List DesubTree := d302 :: d294_l5
private theorem d294_l4_ok : checkDesubChildren certSigmaS10Tbl st_3144 A0 0 T 4 d294_l4 = true := checkDesubChildren_cons_of d302_ok d294_l5_ok
private def d303 : DesubTree := (DL 0)
private theorem d303_ok : checkDesubTree certSigmaS10Tbl st_3144 (A0.setS 0 3) d303 = true := rfl
private def d294_l3 : List DesubTree := d303 :: d294_l4
private theorem d294_l3_ok : checkDesubChildren certSigmaS10Tbl st_3144 A0 0 T 3 d294_l3 = true := checkDesubChildren_cons_of d303_ok d294_l4_ok
private def d304 : DesubTree := (DL 0)
private theorem d304_ok : checkDesubTree certSigmaS10Tbl st_3144 (A0.setS 0 2) d304 = true := rfl
private def d294_l2 : List DesubTree := d304 :: d294_l3
private theorem d294_l2_ok : checkDesubChildren certSigmaS10Tbl st_3144 A0 0 T 2 d294_l2 = true := checkDesubChildren_cons_of d304_ok d294_l3_ok
private def d305 : DesubTree := (DL 0)
private theorem d305_ok : checkDesubTree certSigmaS10Tbl st_3144 (A0.setS 0 1) d305 = true := rfl
private def d294_l1 : List DesubTree := d305 :: d294_l2
private theorem d294_l1_ok : checkDesubChildren certSigmaS10Tbl st_3144 A0 0 T 1 d294_l1 = true := checkDesubChildren_cons_of d305_ok d294_l2_ok
private def d306 : DesubTree := (DL 0)
private theorem d306_ok : checkDesubTree certSigmaS10Tbl st_3144 (A0.setS 0 0) d306 = true := rfl
private def d294_l0 : List DesubTree := d306 :: d294_l1
private theorem d294_l0_ok : checkDesubChildren certSigmaS10Tbl st_3144 A0 0 T 0 d294_l0 = true := checkDesubChildren_cons_of d306_ok d294_l1_ok
private def d294 : DesubTree := BS 0 d294_l0
private theorem d294_ok : checkDesubTree certSigmaS10Tbl st_3144 A0 d294 = true := checkDesubTree_branchS_of rfl d294_l0_ok
private theorem st_3144_ok : ∃ st mv, certSigmaS10Tbl.get 3144 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3144) (mv := MD d294) rfl (checkSigmaMove_desub_of rfl d294_ok)

private def st_3145 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d307_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d307_tl_ok : checkDesubChildren certSigmaS10Tbl st_3145 A0 0 T 2 d307_tl = true := rfl
private def d308_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d308_tl_ok : checkDesubChildren certSigmaS10Tbl st_3145 (A0.setS 0 1) 1 F 4 d308_tl = true := rfl
private def d309_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d309_tl_ok : checkDesubChildren certSigmaS10Tbl st_3145 ((A0.setS 0 1).setP 1 3) 2 T 0 d309_tl = true := rfl
private def d309 : DesubTree := BS 2 d309_tl
private theorem d309_ok : checkDesubTree certSigmaS10Tbl st_3145 ((A0.setS 0 1).setP 1 3) d309 = true := checkDesubTree_branchS_of rfl d309_tl_ok
private def d308_l3 : List DesubTree := d309 :: d308_tl
private theorem d308_l3_ok : checkDesubChildren certSigmaS10Tbl st_3145 (A0.setS 0 1) 1 F 3 d308_l3 = true := checkDesubChildren_cons_of d309_ok d308_tl_ok
private def d310 : DesubTree := (DG 2 1)
private theorem d310_ok : checkDesubTree certSigmaS10Tbl st_3145 ((A0.setS 0 1).setP 1 2) d310 = true := rfl
private def d308_l2 : List DesubTree := d310 :: d308_l3
private theorem d308_l2_ok : checkDesubChildren certSigmaS10Tbl st_3145 (A0.setS 0 1) 1 F 2 d308_l2 = true := checkDesubChildren_cons_of d310_ok d308_l3_ok
private def d311 : DesubTree := (DG 2 1)
private theorem d311_ok : checkDesubTree certSigmaS10Tbl st_3145 ((A0.setS 0 1).setP 1 1) d311 = true := rfl
private def d308_l1 : List DesubTree := d311 :: d308_l2
private theorem d308_l1_ok : checkDesubChildren certSigmaS10Tbl st_3145 (A0.setS 0 1) 1 F 1 d308_l1 = true := checkDesubChildren_cons_of d311_ok d308_l2_ok
private def d312 : DesubTree := (DG 2 1)
private theorem d312_ok : checkDesubTree certSigmaS10Tbl st_3145 ((A0.setS 0 1).setP 1 0) d312 = true := rfl
private def d308_l0 : List DesubTree := d312 :: d308_l1
private theorem d308_l0_ok : checkDesubChildren certSigmaS10Tbl st_3145 (A0.setS 0 1) 1 F 0 d308_l0 = true := checkDesubChildren_cons_of d312_ok d308_l1_ok
private def d308 : DesubTree := BP 1 d308_l0
private theorem d308_ok : checkDesubTree certSigmaS10Tbl st_3145 (A0.setS 0 1) d308 = true := checkDesubTree_branchP_of rfl d308_l0_ok
private def d307_l1 : List DesubTree := d308 :: d307_tl
private theorem d307_l1_ok : checkDesubChildren certSigmaS10Tbl st_3145 A0 0 T 1 d307_l1 = true := checkDesubChildren_cons_of d308_ok d307_tl_ok
private def d313 : DesubTree := (DL 0)
private theorem d313_ok : checkDesubTree certSigmaS10Tbl st_3145 (A0.setS 0 0) d313 = true := rfl
private def d307_l0 : List DesubTree := d313 :: d307_l1
private theorem d307_l0_ok : checkDesubChildren certSigmaS10Tbl st_3145 A0 0 T 0 d307_l0 = true := checkDesubChildren_cons_of d313_ok d307_l1_ok
private def d307 : DesubTree := BS 0 d307_l0
private theorem d307_ok : checkDesubTree certSigmaS10Tbl st_3145 A0 d307 = true := checkDesubTree_branchS_of rfl d307_l0_ok
private theorem st_3145_ok : ∃ st mv, certSigmaS10Tbl.get 3145 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3145) (mv := MD d307) rfl (checkSigmaMove_desub_of rfl d307_ok)

private def st_3146 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d314_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d314_tl_ok : checkDesubChildren certSigmaS10Tbl st_3146 A0 0 T 2 d314_tl = true := rfl
private def d315_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d315_tl_ok : checkDesubChildren certSigmaS10Tbl st_3146 (A0.setS 0 1) 1 F 4 d315_tl = true := rfl
private def d316_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d316_tl_ok : checkDesubChildren certSigmaS10Tbl st_3146 ((A0.setS 0 1).setP 1 3) 2 T 0 d316_tl = true := rfl
private def d316 : DesubTree := BS 2 d316_tl
private theorem d316_ok : checkDesubTree certSigmaS10Tbl st_3146 ((A0.setS 0 1).setP 1 3) d316 = true := checkDesubTree_branchS_of rfl d316_tl_ok
private def d315_l3 : List DesubTree := d316 :: d315_tl
private theorem d315_l3_ok : checkDesubChildren certSigmaS10Tbl st_3146 (A0.setS 0 1) 1 F 3 d315_l3 = true := checkDesubChildren_cons_of d316_ok d315_tl_ok
private def d317 : DesubTree := (DG 2 1)
private theorem d317_ok : checkDesubTree certSigmaS10Tbl st_3146 ((A0.setS 0 1).setP 1 2) d317 = true := rfl
private def d315_l2 : List DesubTree := d317 :: d315_l3
private theorem d315_l2_ok : checkDesubChildren certSigmaS10Tbl st_3146 (A0.setS 0 1) 1 F 2 d315_l2 = true := checkDesubChildren_cons_of d317_ok d315_l3_ok
private def d318 : DesubTree := (DG 2 1)
private theorem d318_ok : checkDesubTree certSigmaS10Tbl st_3146 ((A0.setS 0 1).setP 1 1) d318 = true := rfl
private def d315_l1 : List DesubTree := d318 :: d315_l2
private theorem d315_l1_ok : checkDesubChildren certSigmaS10Tbl st_3146 (A0.setS 0 1) 1 F 1 d315_l1 = true := checkDesubChildren_cons_of d318_ok d315_l2_ok
private def d319 : DesubTree := (DG 2 1)
private theorem d319_ok : checkDesubTree certSigmaS10Tbl st_3146 ((A0.setS 0 1).setP 1 0) d319 = true := rfl
private def d315_l0 : List DesubTree := d319 :: d315_l1
private theorem d315_l0_ok : checkDesubChildren certSigmaS10Tbl st_3146 (A0.setS 0 1) 1 F 0 d315_l0 = true := checkDesubChildren_cons_of d319_ok d315_l1_ok
private def d315 : DesubTree := BP 1 d315_l0
private theorem d315_ok : checkDesubTree certSigmaS10Tbl st_3146 (A0.setS 0 1) d315 = true := checkDesubTree_branchP_of rfl d315_l0_ok
private def d314_l1 : List DesubTree := d315 :: d314_tl
private theorem d314_l1_ok : checkDesubChildren certSigmaS10Tbl st_3146 A0 0 T 1 d314_l1 = true := checkDesubChildren_cons_of d315_ok d314_tl_ok
private def d320 : DesubTree := (DL 0)
private theorem d320_ok : checkDesubTree certSigmaS10Tbl st_3146 (A0.setS 0 0) d320 = true := rfl
private def d314_l0 : List DesubTree := d320 :: d314_l1
private theorem d314_l0_ok : checkDesubChildren certSigmaS10Tbl st_3146 A0 0 T 0 d314_l0 = true := checkDesubChildren_cons_of d320_ok d314_l1_ok
private def d314 : DesubTree := BS 0 d314_l0
private theorem d314_ok : checkDesubTree certSigmaS10Tbl st_3146 A0 d314 = true := checkDesubTree_branchS_of rfl d314_l0_ok
private theorem st_3146_ok : ∃ st mv, certSigmaS10Tbl.get 3146 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3146) (mv := MD d314) rfl (checkSigmaMove_desub_of rfl d314_ok)

private def st_3147 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d321_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3705 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d321_tl_ok : checkDesubChildren certSigmaS10Tbl st_3147 A0 0 T 0 d321_tl = true := rfl
private def d321 : DesubTree := BS 0 d321_tl
private theorem d321_ok : checkDesubTree certSigmaS10Tbl st_3147 A0 d321 = true := checkDesubTree_branchS_of rfl d321_tl_ok
private theorem st_3147_ok : ∃ st mv, certSigmaS10Tbl.get 3147 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3147) (mv := MD d321) rfl (checkSigmaMove_desub_of rfl d321_ok)

private def st_3148 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T]] [T] [])] 7)
private def d322_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d322_tl_ok : checkDesubChildren certSigmaS10Tbl st_3148 A0 0 T 1 d322_tl = true := rfl
private def d323_tl : List DesubTree := []
private theorem d323_tl_ok : checkDesubChildren certSigmaS10Tbl st_3148 (A0.setS 0 0) 1 F 9 d323_tl = true := rfl
private def d324_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d324_tl_ok : checkDesubChildren certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 8) 2 T 1 d324_tl = true := rfl
private def d325_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 779 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 781 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d325_tl_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d325_tl = true := rfl
private def d326 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 775 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DN (SW 777 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d326_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d326 = true := rfl
private def d325_l5 : List DesubTree := d326 :: d325_tl
private theorem d325_l5_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d325_l5 = true := checkDesubChildren_cons_of d326_ok d325_tl_ok
private def d327 : DesubTree := (DR 0)
private theorem d327_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d327 = true := rfl
private def d325_l4 : List DesubTree := d327 :: d325_l5
private theorem d325_l4_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d325_l4 = true := checkDesubChildren_cons_of d327_ok d325_l5_ok
private def d328 : DesubTree := (DR 0)
private theorem d328_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d328 = true := rfl
private def d325_l3 : List DesubTree := d328 :: d325_l4
private theorem d325_l3_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d325_l3 = true := checkDesubChildren_cons_of d328_ok d325_l4_ok
private def d329 : DesubTree := (DR 0)
private theorem d329_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d329 = true := rfl
private def d325_l2 : List DesubTree := d329 :: d325_l3
private theorem d325_l2_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d325_l2 = true := checkDesubChildren_cons_of d329_ok d325_l3_ok
private def d330 : DesubTree := (DR 0)
private theorem d330_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d330 = true := rfl
private def d325_l1 : List DesubTree := d330 :: d325_l2
private theorem d325_l1_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d325_l1 = true := checkDesubChildren_cons_of d330_ok d325_l2_ok
private def d331 : DesubTree := (DR 0)
private theorem d331_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d331 = true := rfl
private def d325_l0 : List DesubTree := d331 :: d325_l1
private theorem d325_l0_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d325_l0 = true := checkDesubChildren_cons_of d331_ok d325_l1_ok
private def d325 : DesubTree := BP 0 d325_l0
private theorem d325_ok : checkDesubTree certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 8).setS 2 0) d325 = true := checkDesubTree_branchP_of rfl d325_l0_ok
private def d324_l0 : List DesubTree := d325 :: d324_tl
private theorem d324_l0_ok : checkDesubChildren certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 8) 2 T 0 d324_l0 = true := checkDesubChildren_cons_of d325_ok d324_tl_ok
private def d324 : DesubTree := BS 2 d324_l0
private theorem d324_ok : checkDesubTree certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 8) d324 = true := checkDesubTree_branchS_of rfl d324_l0_ok
private def d323_l8 : List DesubTree := d324 :: d323_tl
private theorem d323_l8_ok : checkDesubChildren certSigmaS10Tbl st_3148 (A0.setS 0 0) 1 F 8 d323_l8 = true := checkDesubChildren_cons_of d324_ok d323_tl_ok
private def d332 : DesubTree := (DG 2 1)
private theorem d332_ok : checkDesubTree certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 7) d332 = true := rfl
private def d323_l7 : List DesubTree := d332 :: d323_l8
private theorem d323_l7_ok : checkDesubChildren certSigmaS10Tbl st_3148 (A0.setS 0 0) 1 F 7 d323_l7 = true := checkDesubChildren_cons_of d332_ok d323_l8_ok
private def d333 : DesubTree := (DG 2 1)
private theorem d333_ok : checkDesubTree certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 6) d333 = true := rfl
private def d323_l6 : List DesubTree := d333 :: d323_l7
private theorem d323_l6_ok : checkDesubChildren certSigmaS10Tbl st_3148 (A0.setS 0 0) 1 F 6 d323_l6 = true := checkDesubChildren_cons_of d333_ok d323_l7_ok
private def d334_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d334_tl_ok : checkDesubChildren certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 5) 2 T 1 d334_tl = true := rfl
private def d335_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 778 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 780 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d335_tl_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d335_tl = true := rfl
private def d336 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 774 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DN (SW 776 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d336_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d336 = true := rfl
private def d335_l5 : List DesubTree := d336 :: d335_tl
private theorem d335_l5_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d335_l5 = true := checkDesubChildren_cons_of d336_ok d335_tl_ok
private def d337 : DesubTree := (DR 0)
private theorem d337_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d337 = true := rfl
private def d335_l4 : List DesubTree := d337 :: d335_l5
private theorem d335_l4_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d335_l4 = true := checkDesubChildren_cons_of d337_ok d335_l5_ok
private def d338 : DesubTree := (DR 0)
private theorem d338_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d338 = true := rfl
private def d335_l3 : List DesubTree := d338 :: d335_l4
private theorem d335_l3_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d335_l3 = true := checkDesubChildren_cons_of d338_ok d335_l4_ok
private def d339 : DesubTree := (DR 0)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d339 = true := rfl
private def d335_l2 : List DesubTree := d339 :: d335_l3
private theorem d335_l2_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d335_l2 = true := checkDesubChildren_cons_of d339_ok d335_l3_ok
private def d340 : DesubTree := (DR 0)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d340 = true := rfl
private def d335_l1 : List DesubTree := d340 :: d335_l2
private theorem d335_l1_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d335_l1 = true := checkDesubChildren_cons_of d340_ok d335_l2_ok
private def d341 : DesubTree := (DR 0)
private theorem d341_ok : checkDesubTree certSigmaS10Tbl st_3148 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d341 = true := rfl
private def d335_l0 : List DesubTree := d341 :: d335_l1
private theorem d335_l0_ok : checkDesubChildren certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d335_l0 = true := checkDesubChildren_cons_of d341_ok d335_l1_ok
private def d335 : DesubTree := BP 0 d335_l0
private theorem d335_ok : checkDesubTree certSigmaS10Tbl st_3148 (((A0.setS 0 0).setP 1 5).setS 2 0) d335 = true := checkDesubTree_branchP_of rfl d335_l0_ok
private def d334_l0 : List DesubTree := d335 :: d334_tl
private theorem d334_l0_ok : checkDesubChildren certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 5) 2 T 0 d334_l0 = true := checkDesubChildren_cons_of d335_ok d334_tl_ok
private def d334 : DesubTree := BS 2 d334_l0
private theorem d334_ok : checkDesubTree certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 5) d334 = true := checkDesubTree_branchS_of rfl d334_l0_ok
private def d323_l5 : List DesubTree := d334 :: d323_l6
private theorem d323_l5_ok : checkDesubChildren certSigmaS10Tbl st_3148 (A0.setS 0 0) 1 F 5 d323_l5 = true := checkDesubChildren_cons_of d334_ok d323_l6_ok
private def d342 : DesubTree := (DG 2 1)
private theorem d342_ok : checkDesubTree certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 4) d342 = true := rfl
private def d323_l4 : List DesubTree := d342 :: d323_l5
private theorem d323_l4_ok : checkDesubChildren certSigmaS10Tbl st_3148 (A0.setS 0 0) 1 F 4 d323_l4 = true := checkDesubChildren_cons_of d342_ok d323_l5_ok
private def d343 : DesubTree := (DG 2 1)
private theorem d343_ok : checkDesubTree certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 3) d343 = true := rfl
private def d323_l3 : List DesubTree := d343 :: d323_l4
private theorem d323_l3_ok : checkDesubChildren certSigmaS10Tbl st_3148 (A0.setS 0 0) 1 F 3 d323_l3 = true := checkDesubChildren_cons_of d343_ok d323_l4_ok
private def d344 : DesubTree := (DG 2 1)
private theorem d344_ok : checkDesubTree certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 2) d344 = true := rfl
private def d323_l2 : List DesubTree := d344 :: d323_l3
private theorem d323_l2_ok : checkDesubChildren certSigmaS10Tbl st_3148 (A0.setS 0 0) 1 F 2 d323_l2 = true := checkDesubChildren_cons_of d344_ok d323_l3_ok
private def d345 : DesubTree := (DG 2 1)
private theorem d345_ok : checkDesubTree certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 1) d345 = true := rfl
private def d323_l1 : List DesubTree := d345 :: d323_l2
private theorem d323_l1_ok : checkDesubChildren certSigmaS10Tbl st_3148 (A0.setS 0 0) 1 F 1 d323_l1 = true := checkDesubChildren_cons_of d345_ok d323_l2_ok
private def d346 : DesubTree := (DG 2 1)
private theorem d346_ok : checkDesubTree certSigmaS10Tbl st_3148 ((A0.setS 0 0).setP 1 0) d346 = true := rfl
private def d323_l0 : List DesubTree := d346 :: d323_l1
private theorem d323_l0_ok : checkDesubChildren certSigmaS10Tbl st_3148 (A0.setS 0 0) 1 F 0 d323_l0 = true := checkDesubChildren_cons_of d346_ok d323_l1_ok
private def d323 : DesubTree := BP 1 d323_l0
private theorem d323_ok : checkDesubTree certSigmaS10Tbl st_3148 (A0.setS 0 0) d323 = true := checkDesubTree_branchP_of rfl d323_l0_ok
private def d322_l0 : List DesubTree := d323 :: d322_tl
private theorem d322_l0_ok : checkDesubChildren certSigmaS10Tbl st_3148 A0 0 T 0 d322_l0 = true := checkDesubChildren_cons_of d323_ok d322_tl_ok
private def d322 : DesubTree := BS 0 d322_l0
private theorem d322_ok : checkDesubTree certSigmaS10Tbl st_3148 A0 d322 = true := checkDesubTree_branchS_of rfl d322_l0_ok
private theorem st_3148_ok : ∃ st mv, certSigmaS10Tbl.get 3148 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3148) (mv := MD d322) rfl (checkSigmaMove_desub_of rfl d322_ok)

private def st_3149 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d347_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d347_tl_ok : checkDesubChildren certSigmaS10Tbl st_3149 A0 0 T 1 d347_tl = true := rfl
private def d348_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3746 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d348_tl_ok : checkDesubChildren certSigmaS10Tbl st_3149 (A0.setS 0 0) 1 F 6 d348_tl = true := rfl
private def d349 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3744 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1482 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d349_ok : checkDesubTree certSigmaS10Tbl st_3149 ((A0.setS 0 0).setP 1 5) d349 = true := rfl
private def d348_l5 : List DesubTree := d349 :: d348_tl
private theorem d348_l5_ok : checkDesubChildren certSigmaS10Tbl st_3149 (A0.setS 0 0) 1 F 5 d348_l5 = true := checkDesubChildren_cons_of d349_ok d348_tl_ok
private def d350 : DesubTree := (DG 3 1)
private theorem d350_ok : checkDesubTree certSigmaS10Tbl st_3149 ((A0.setS 0 0).setP 1 4) d350 = true := rfl
private def d348_l4 : List DesubTree := d350 :: d348_l5
private theorem d348_l4_ok : checkDesubChildren certSigmaS10Tbl st_3149 (A0.setS 0 0) 1 F 4 d348_l4 = true := checkDesubChildren_cons_of d350_ok d348_l5_ok
private def d351 : DesubTree := (DG 3 1)
private theorem d351_ok : checkDesubTree certSigmaS10Tbl st_3149 ((A0.setS 0 0).setP 1 3) d351 = true := rfl
private def d348_l3 : List DesubTree := d351 :: d348_l4
private theorem d348_l3_ok : checkDesubChildren certSigmaS10Tbl st_3149 (A0.setS 0 0) 1 F 3 d348_l3 = true := checkDesubChildren_cons_of d351_ok d348_l4_ok
private def d352 : DesubTree := (DG 3 1)
private theorem d352_ok : checkDesubTree certSigmaS10Tbl st_3149 ((A0.setS 0 0).setP 1 2) d352 = true := rfl
private def d348_l2 : List DesubTree := d352 :: d348_l3
private theorem d348_l2_ok : checkDesubChildren certSigmaS10Tbl st_3149 (A0.setS 0 0) 1 F 2 d348_l2 = true := checkDesubChildren_cons_of d352_ok d348_l3_ok
private def d353 : DesubTree := (DG 3 1)
private theorem d353_ok : checkDesubTree certSigmaS10Tbl st_3149 ((A0.setS 0 0).setP 1 1) d353 = true := rfl
private def d348_l1 : List DesubTree := d353 :: d348_l2
private theorem d348_l1_ok : checkDesubChildren certSigmaS10Tbl st_3149 (A0.setS 0 0) 1 F 1 d348_l1 = true := checkDesubChildren_cons_of d353_ok d348_l2_ok
private def d354 : DesubTree := (DG 3 1)
private theorem d354_ok : checkDesubTree certSigmaS10Tbl st_3149 ((A0.setS 0 0).setP 1 0) d354 = true := rfl
private def d348_l0 : List DesubTree := d354 :: d348_l1
private theorem d348_l0_ok : checkDesubChildren certSigmaS10Tbl st_3149 (A0.setS 0 0) 1 F 0 d348_l0 = true := checkDesubChildren_cons_of d354_ok d348_l1_ok
private def d348 : DesubTree := BP 1 d348_l0
private theorem d348_ok : checkDesubTree certSigmaS10Tbl st_3149 (A0.setS 0 0) d348 = true := checkDesubTree_branchP_of rfl d348_l0_ok
private def d347_l0 : List DesubTree := d348 :: d347_tl
private theorem d347_l0_ok : checkDesubChildren certSigmaS10Tbl st_3149 A0 0 T 0 d347_l0 = true := checkDesubChildren_cons_of d348_ok d347_tl_ok
private def d347 : DesubTree := BS 0 d347_l0
private theorem d347_ok : checkDesubTree certSigmaS10Tbl st_3149 A0 d347 = true := checkDesubTree_branchS_of rfl d347_l0_ok
private theorem st_3149_ok : ∃ st mv, certSigmaS10Tbl.get 3149 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3149) (mv := MD d347) rfl (checkSigmaMove_desub_of rfl d347_ok)

private def st_3150 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d355_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d355_tl_ok : checkDesubChildren certSigmaS10Tbl st_3150 A0 0 T 1 d355_tl = true := rfl
private def d356_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 783 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 785 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d356_tl_ok : checkDesubChildren certSigmaS10Tbl st_3150 (A0.setS 0 0) 1 F 6 d356_tl = true := rfl
private def d357 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 782 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 784 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d357_ok : checkDesubTree certSigmaS10Tbl st_3150 ((A0.setS 0 0).setP 1 5) d357 = true := rfl
private def d356_l5 : List DesubTree := d357 :: d356_tl
private theorem d356_l5_ok : checkDesubChildren certSigmaS10Tbl st_3150 (A0.setS 0 0) 1 F 5 d356_l5 = true := checkDesubChildren_cons_of d357_ok d356_tl_ok
private def d358 : DesubTree := (DG 3 1)
private theorem d358_ok : checkDesubTree certSigmaS10Tbl st_3150 ((A0.setS 0 0).setP 1 4) d358 = true := rfl
private def d356_l4 : List DesubTree := d358 :: d356_l5
private theorem d356_l4_ok : checkDesubChildren certSigmaS10Tbl st_3150 (A0.setS 0 0) 1 F 4 d356_l4 = true := checkDesubChildren_cons_of d358_ok d356_l5_ok
private def d359 : DesubTree := (DG 3 1)
private theorem d359_ok : checkDesubTree certSigmaS10Tbl st_3150 ((A0.setS 0 0).setP 1 3) d359 = true := rfl
private def d356_l3 : List DesubTree := d359 :: d356_l4
private theorem d356_l3_ok : checkDesubChildren certSigmaS10Tbl st_3150 (A0.setS 0 0) 1 F 3 d356_l3 = true := checkDesubChildren_cons_of d359_ok d356_l4_ok
private def d360 : DesubTree := (DG 3 1)
private theorem d360_ok : checkDesubTree certSigmaS10Tbl st_3150 ((A0.setS 0 0).setP 1 2) d360 = true := rfl
private def d356_l2 : List DesubTree := d360 :: d356_l3
private theorem d356_l2_ok : checkDesubChildren certSigmaS10Tbl st_3150 (A0.setS 0 0) 1 F 2 d356_l2 = true := checkDesubChildren_cons_of d360_ok d356_l3_ok
private def d361 : DesubTree := (DG 3 1)
private theorem d361_ok : checkDesubTree certSigmaS10Tbl st_3150 ((A0.setS 0 0).setP 1 1) d361 = true := rfl
private def d356_l1 : List DesubTree := d361 :: d356_l2
private theorem d356_l1_ok : checkDesubChildren certSigmaS10Tbl st_3150 (A0.setS 0 0) 1 F 1 d356_l1 = true := checkDesubChildren_cons_of d361_ok d356_l2_ok
private def d362 : DesubTree := (DG 3 1)
private theorem d362_ok : checkDesubTree certSigmaS10Tbl st_3150 ((A0.setS 0 0).setP 1 0) d362 = true := rfl
private def d356_l0 : List DesubTree := d362 :: d356_l1
private theorem d356_l0_ok : checkDesubChildren certSigmaS10Tbl st_3150 (A0.setS 0 0) 1 F 0 d356_l0 = true := checkDesubChildren_cons_of d362_ok d356_l1_ok
private def d356 : DesubTree := BP 1 d356_l0
private theorem d356_ok : checkDesubTree certSigmaS10Tbl st_3150 (A0.setS 0 0) d356 = true := checkDesubTree_branchP_of rfl d356_l0_ok
private def d355_l0 : List DesubTree := d356 :: d355_tl
private theorem d355_l0_ok : checkDesubChildren certSigmaS10Tbl st_3150 A0 0 T 0 d355_l0 = true := checkDesubChildren_cons_of d356_ok d355_tl_ok
private def d355 : DesubTree := BS 0 d355_l0
private theorem d355_ok : checkDesubTree certSigmaS10Tbl st_3150 A0 d355 = true := checkDesubTree_branchS_of rfl d355_l0_ok
private theorem st_3150_ok : ∃ st mv, certSigmaS10Tbl.get 3150 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3150) (mv := MD d355) rfl (checkSigmaMove_desub_of rfl d355_ok)

private def st_3151 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d363_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d363_tl_ok : checkDesubChildren certSigmaS10Tbl st_3151 A0 0 T 1 d363_tl = true := rfl
private def d364_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1486 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3749 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d364_tl_ok : checkDesubChildren certSigmaS10Tbl st_3151 (A0.setS 0 0) 1 F 6 d364_tl = true := rfl
private def d365 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3747 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3748 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d365_ok : checkDesubTree certSigmaS10Tbl st_3151 ((A0.setS 0 0).setP 1 5) d365 = true := rfl
private def d364_l5 : List DesubTree := d365 :: d364_tl
private theorem d364_l5_ok : checkDesubChildren certSigmaS10Tbl st_3151 (A0.setS 0 0) 1 F 5 d364_l5 = true := checkDesubChildren_cons_of d365_ok d364_tl_ok
private def d366 : DesubTree := (DG 3 1)
private theorem d366_ok : checkDesubTree certSigmaS10Tbl st_3151 ((A0.setS 0 0).setP 1 4) d366 = true := rfl
private def d364_l4 : List DesubTree := d366 :: d364_l5
private theorem d364_l4_ok : checkDesubChildren certSigmaS10Tbl st_3151 (A0.setS 0 0) 1 F 4 d364_l4 = true := checkDesubChildren_cons_of d366_ok d364_l5_ok
private def d367 : DesubTree := (DG 3 1)
private theorem d367_ok : checkDesubTree certSigmaS10Tbl st_3151 ((A0.setS 0 0).setP 1 3) d367 = true := rfl
private def d364_l3 : List DesubTree := d367 :: d364_l4
private theorem d364_l3_ok : checkDesubChildren certSigmaS10Tbl st_3151 (A0.setS 0 0) 1 F 3 d364_l3 = true := checkDesubChildren_cons_of d367_ok d364_l4_ok
private def d368 : DesubTree := (DG 3 1)
private theorem d368_ok : checkDesubTree certSigmaS10Tbl st_3151 ((A0.setS 0 0).setP 1 2) d368 = true := rfl
private def d364_l2 : List DesubTree := d368 :: d364_l3
private theorem d364_l2_ok : checkDesubChildren certSigmaS10Tbl st_3151 (A0.setS 0 0) 1 F 2 d364_l2 = true := checkDesubChildren_cons_of d368_ok d364_l3_ok
private def d369 : DesubTree := (DG 3 1)
private theorem d369_ok : checkDesubTree certSigmaS10Tbl st_3151 ((A0.setS 0 0).setP 1 1) d369 = true := rfl
private def d364_l1 : List DesubTree := d369 :: d364_l2
private theorem d364_l1_ok : checkDesubChildren certSigmaS10Tbl st_3151 (A0.setS 0 0) 1 F 1 d364_l1 = true := checkDesubChildren_cons_of d369_ok d364_l2_ok
private def d370 : DesubTree := (DG 3 1)
private theorem d370_ok : checkDesubTree certSigmaS10Tbl st_3151 ((A0.setS 0 0).setP 1 0) d370 = true := rfl
private def d364_l0 : List DesubTree := d370 :: d364_l1
private theorem d364_l0_ok : checkDesubChildren certSigmaS10Tbl st_3151 (A0.setS 0 0) 1 F 0 d364_l0 = true := checkDesubChildren_cons_of d370_ok d364_l1_ok
private def d364 : DesubTree := BP 1 d364_l0
private theorem d364_ok : checkDesubTree certSigmaS10Tbl st_3151 (A0.setS 0 0) d364 = true := checkDesubTree_branchP_of rfl d364_l0_ok
private def d363_l0 : List DesubTree := d364 :: d363_tl
private theorem d363_l0_ok : checkDesubChildren certSigmaS10Tbl st_3151 A0 0 T 0 d363_l0 = true := checkDesubChildren_cons_of d364_ok d363_tl_ok
private def d363 : DesubTree := BS 0 d363_l0
private theorem d363_ok : checkDesubTree certSigmaS10Tbl st_3151 A0 d363 = true := checkDesubTree_branchS_of rfl d363_l0_ok
private theorem st_3151_ok : ∃ st mv, certSigmaS10Tbl.get 3151 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3151) (mv := MD d363) rfl (checkSigmaMove_desub_of rfl d363_ok)

private def st_3152 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d371_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d371_tl_ok : checkDesubChildren certSigmaS10Tbl st_3152 A0 0 T 1 d371_tl = true := rfl
private def d372_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1380 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 3752 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d372_tl_ok : checkDesubChildren certSigmaS10Tbl st_3152 (A0.setS 0 0) 0 F 6 d372_tl = true := rfl
private def d373 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3750 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 3751 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d373_ok : checkDesubTree certSigmaS10Tbl st_3152 ((A0.setS 0 0).setP 0 5) d373 = true := rfl
private def d372_l5 : List DesubTree := d373 :: d372_tl
private theorem d372_l5_ok : checkDesubChildren certSigmaS10Tbl st_3152 (A0.setS 0 0) 0 F 5 d372_l5 = true := checkDesubChildren_cons_of d373_ok d372_tl_ok
private def d374 : DesubTree := (DR 0)
private theorem d374_ok : checkDesubTree certSigmaS10Tbl st_3152 ((A0.setS 0 0).setP 0 4) d374 = true := rfl
private def d372_l4 : List DesubTree := d374 :: d372_l5
private theorem d372_l4_ok : checkDesubChildren certSigmaS10Tbl st_3152 (A0.setS 0 0) 0 F 4 d372_l4 = true := checkDesubChildren_cons_of d374_ok d372_l5_ok
private def d375 : DesubTree := (DR 0)
private theorem d375_ok : checkDesubTree certSigmaS10Tbl st_3152 ((A0.setS 0 0).setP 0 3) d375 = true := rfl
private def d372_l3 : List DesubTree := d375 :: d372_l4
private theorem d372_l3_ok : checkDesubChildren certSigmaS10Tbl st_3152 (A0.setS 0 0) 0 F 3 d372_l3 = true := checkDesubChildren_cons_of d375_ok d372_l4_ok
private def d376 : DesubTree := (DR 0)
private theorem d376_ok : checkDesubTree certSigmaS10Tbl st_3152 ((A0.setS 0 0).setP 0 2) d376 = true := rfl
private def d372_l2 : List DesubTree := d376 :: d372_l3
private theorem d372_l2_ok : checkDesubChildren certSigmaS10Tbl st_3152 (A0.setS 0 0) 0 F 2 d372_l2 = true := checkDesubChildren_cons_of d376_ok d372_l3_ok
private def d377 : DesubTree := (DR 0)
private theorem d377_ok : checkDesubTree certSigmaS10Tbl st_3152 ((A0.setS 0 0).setP 0 1) d377 = true := rfl
private def d372_l1 : List DesubTree := d377 :: d372_l2
private theorem d372_l1_ok : checkDesubChildren certSigmaS10Tbl st_3152 (A0.setS 0 0) 0 F 1 d372_l1 = true := checkDesubChildren_cons_of d377_ok d372_l2_ok
private def d378 : DesubTree := (DR 0)
private theorem d378_ok : checkDesubTree certSigmaS10Tbl st_3152 ((A0.setS 0 0).setP 0 0) d378 = true := rfl
private def d372_l0 : List DesubTree := d378 :: d372_l1
private theorem d372_l0_ok : checkDesubChildren certSigmaS10Tbl st_3152 (A0.setS 0 0) 0 F 0 d372_l0 = true := checkDesubChildren_cons_of d378_ok d372_l1_ok
private def d372 : DesubTree := BP 0 d372_l0
private theorem d372_ok : checkDesubTree certSigmaS10Tbl st_3152 (A0.setS 0 0) d372 = true := checkDesubTree_branchP_of rfl d372_l0_ok
private def d371_l0 : List DesubTree := d372 :: d371_tl
private theorem d371_l0_ok : checkDesubChildren certSigmaS10Tbl st_3152 A0 0 T 0 d371_l0 = true := checkDesubChildren_cons_of d372_ok d371_tl_ok
private def d371 : DesubTree := BS 0 d371_l0
private theorem d371_ok : checkDesubTree certSigmaS10Tbl st_3152 A0 d371 = true := checkDesubTree_branchS_of rfl d371_l0_ok
private theorem st_3152_ok : ∃ st mv, certSigmaS10Tbl.get 3152 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3152) (mv := MD d371) rfl (checkSigmaMove_desub_of rfl d371_ok)

private def sl0 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3753 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3754 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 3153 sl0 = true := rfl

private def st_3154 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d379_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d379_tl_ok : checkDesubChildren certSigmaS10Tbl st_3154 A0 0 T 1 d379_tl = true := rfl
private def d380_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 788 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 789 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d380_tl_ok : checkDesubChildren certSigmaS10Tbl st_3154 (A0.setS 0 0) 0 F 6 d380_tl = true := rfl
private def d381 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 786 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 787 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d381_ok : checkDesubTree certSigmaS10Tbl st_3154 ((A0.setS 0 0).setP 0 5) d381 = true := rfl
private def d380_l5 : List DesubTree := d381 :: d380_tl
private theorem d380_l5_ok : checkDesubChildren certSigmaS10Tbl st_3154 (A0.setS 0 0) 0 F 5 d380_l5 = true := checkDesubChildren_cons_of d381_ok d380_tl_ok
private def d382 : DesubTree := (DR 0)
private theorem d382_ok : checkDesubTree certSigmaS10Tbl st_3154 ((A0.setS 0 0).setP 0 4) d382 = true := rfl
private def d380_l4 : List DesubTree := d382 :: d380_l5
private theorem d380_l4_ok : checkDesubChildren certSigmaS10Tbl st_3154 (A0.setS 0 0) 0 F 4 d380_l4 = true := checkDesubChildren_cons_of d382_ok d380_l5_ok
private def d383 : DesubTree := (DR 0)
private theorem d383_ok : checkDesubTree certSigmaS10Tbl st_3154 ((A0.setS 0 0).setP 0 3) d383 = true := rfl
private def d380_l3 : List DesubTree := d383 :: d380_l4
private theorem d380_l3_ok : checkDesubChildren certSigmaS10Tbl st_3154 (A0.setS 0 0) 0 F 3 d380_l3 = true := checkDesubChildren_cons_of d383_ok d380_l4_ok
private def d384 : DesubTree := (DR 0)
private theorem d384_ok : checkDesubTree certSigmaS10Tbl st_3154 ((A0.setS 0 0).setP 0 2) d384 = true := rfl
private def d380_l2 : List DesubTree := d384 :: d380_l3
private theorem d380_l2_ok : checkDesubChildren certSigmaS10Tbl st_3154 (A0.setS 0 0) 0 F 2 d380_l2 = true := checkDesubChildren_cons_of d384_ok d380_l3_ok
private def d385 : DesubTree := (DR 0)
private theorem d385_ok : checkDesubTree certSigmaS10Tbl st_3154 ((A0.setS 0 0).setP 0 1) d385 = true := rfl
private def d380_l1 : List DesubTree := d385 :: d380_l2
private theorem d380_l1_ok : checkDesubChildren certSigmaS10Tbl st_3154 (A0.setS 0 0) 0 F 1 d380_l1 = true := checkDesubChildren_cons_of d385_ok d380_l2_ok
private def d386 : DesubTree := (DR 0)
private theorem d386_ok : checkDesubTree certSigmaS10Tbl st_3154 ((A0.setS 0 0).setP 0 0) d386 = true := rfl
private def d380_l0 : List DesubTree := d386 :: d380_l1
private theorem d380_l0_ok : checkDesubChildren certSigmaS10Tbl st_3154 (A0.setS 0 0) 0 F 0 d380_l0 = true := checkDesubChildren_cons_of d386_ok d380_l1_ok
private def d380 : DesubTree := BP 0 d380_l0
private theorem d380_ok : checkDesubTree certSigmaS10Tbl st_3154 (A0.setS 0 0) d380 = true := checkDesubTree_branchP_of rfl d380_l0_ok
private def d379_l0 : List DesubTree := d380 :: d379_tl
private theorem d379_l0_ok : checkDesubChildren certSigmaS10Tbl st_3154 A0 0 T 0 d379_l0 = true := checkDesubChildren_cons_of d380_ok d379_tl_ok
private def d379 : DesubTree := BS 0 d379_l0
private theorem d379_ok : checkDesubTree certSigmaS10Tbl st_3154 A0 d379 = true := checkDesubTree_branchS_of rfl d379_l0_ok
private theorem st_3154_ok : ∃ st mv, certSigmaS10Tbl.get 3154 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3154) (mv := MD d379) rfl (checkSigmaMove_desub_of rfl d379_ok)

private def st_3155 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d387_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d387_tl_ok : checkDesubChildren certSigmaS10Tbl st_3155 A0 0 T 1 d387_tl = true := rfl
private def d388_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3757 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 3758 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d388_tl_ok : checkDesubChildren certSigmaS10Tbl st_3155 (A0.setS 0 0) 0 F 6 d388_tl = true := rfl
private def d389 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3755 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 3756 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d389_ok : checkDesubTree certSigmaS10Tbl st_3155 ((A0.setS 0 0).setP 0 5) d389 = true := rfl
private def d388_l5 : List DesubTree := d389 :: d388_tl
private theorem d388_l5_ok : checkDesubChildren certSigmaS10Tbl st_3155 (A0.setS 0 0) 0 F 5 d388_l5 = true := checkDesubChildren_cons_of d389_ok d388_tl_ok
private def d390 : DesubTree := (DR 0)
private theorem d390_ok : checkDesubTree certSigmaS10Tbl st_3155 ((A0.setS 0 0).setP 0 4) d390 = true := rfl
private def d388_l4 : List DesubTree := d390 :: d388_l5
private theorem d388_l4_ok : checkDesubChildren certSigmaS10Tbl st_3155 (A0.setS 0 0) 0 F 4 d388_l4 = true := checkDesubChildren_cons_of d390_ok d388_l5_ok
private def d391 : DesubTree := (DR 0)
private theorem d391_ok : checkDesubTree certSigmaS10Tbl st_3155 ((A0.setS 0 0).setP 0 3) d391 = true := rfl
private def d388_l3 : List DesubTree := d391 :: d388_l4
private theorem d388_l3_ok : checkDesubChildren certSigmaS10Tbl st_3155 (A0.setS 0 0) 0 F 3 d388_l3 = true := checkDesubChildren_cons_of d391_ok d388_l4_ok
private def d392 : DesubTree := (DR 0)
private theorem d392_ok : checkDesubTree certSigmaS10Tbl st_3155 ((A0.setS 0 0).setP 0 2) d392 = true := rfl
private def d388_l2 : List DesubTree := d392 :: d388_l3
private theorem d388_l2_ok : checkDesubChildren certSigmaS10Tbl st_3155 (A0.setS 0 0) 0 F 2 d388_l2 = true := checkDesubChildren_cons_of d392_ok d388_l3_ok
private def d393 : DesubTree := (DR 0)
private theorem d393_ok : checkDesubTree certSigmaS10Tbl st_3155 ((A0.setS 0 0).setP 0 1) d393 = true := rfl
private def d388_l1 : List DesubTree := d393 :: d388_l2
private theorem d388_l1_ok : checkDesubChildren certSigmaS10Tbl st_3155 (A0.setS 0 0) 0 F 1 d388_l1 = true := checkDesubChildren_cons_of d393_ok d388_l2_ok
private def d394 : DesubTree := (DR 0)
private theorem d394_ok : checkDesubTree certSigmaS10Tbl st_3155 ((A0.setS 0 0).setP 0 0) d394 = true := rfl
private def d388_l0 : List DesubTree := d394 :: d388_l1
private theorem d388_l0_ok : checkDesubChildren certSigmaS10Tbl st_3155 (A0.setS 0 0) 0 F 0 d388_l0 = true := checkDesubChildren_cons_of d394_ok d388_l1_ok
private def d388 : DesubTree := BP 0 d388_l0
private theorem d388_ok : checkDesubTree certSigmaS10Tbl st_3155 (A0.setS 0 0) d388 = true := checkDesubTree_branchP_of rfl d388_l0_ok
private def d387_l0 : List DesubTree := d388 :: d387_tl
private theorem d387_l0_ok : checkDesubChildren certSigmaS10Tbl st_3155 A0 0 T 0 d387_l0 = true := checkDesubChildren_cons_of d388_ok d387_tl_ok
private def d387 : DesubTree := BS 0 d387_l0
private theorem d387_ok : checkDesubTree certSigmaS10Tbl st_3155 A0 d387 = true := checkDesubTree_branchS_of rfl d387_l0_ok
private theorem st_3155_ok : ∃ st mv, certSigmaS10Tbl.get 3155 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3155) (mv := MD d387) rfl (checkSigmaMove_desub_of rfl d387_ok)

private def sl1 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3759 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3760 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 3156 sl1 = true := rfl

private def st_3157 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d395_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d395_tl_ok : checkDesubChildren certSigmaS10Tbl st_3157 A0 0 T 1 d395_tl = true := rfl
private def d396_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1490 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1498 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d396_tl_ok : checkDesubChildren certSigmaS10Tbl st_3157 (A0.setS 0 0) 1 F 6 d396_tl = true := rfl
private def d397 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3761 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1494 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d397_ok : checkDesubTree certSigmaS10Tbl st_3157 ((A0.setS 0 0).setP 1 5) d397 = true := rfl
private def d396_l5 : List DesubTree := d397 :: d396_tl
private theorem d396_l5_ok : checkDesubChildren certSigmaS10Tbl st_3157 (A0.setS 0 0) 1 F 5 d396_l5 = true := checkDesubChildren_cons_of d397_ok d396_tl_ok
private def d398 : DesubTree := (DG 3 1)
private theorem d398_ok : checkDesubTree certSigmaS10Tbl st_3157 ((A0.setS 0 0).setP 1 4) d398 = true := rfl
private def d396_l4 : List DesubTree := d398 :: d396_l5
private theorem d396_l4_ok : checkDesubChildren certSigmaS10Tbl st_3157 (A0.setS 0 0) 1 F 4 d396_l4 = true := checkDesubChildren_cons_of d398_ok d396_l5_ok
private def d399 : DesubTree := (DG 3 1)
private theorem d399_ok : checkDesubTree certSigmaS10Tbl st_3157 ((A0.setS 0 0).setP 1 3) d399 = true := rfl
private def d396_l3 : List DesubTree := d399 :: d396_l4
private theorem d396_l3_ok : checkDesubChildren certSigmaS10Tbl st_3157 (A0.setS 0 0) 1 F 3 d396_l3 = true := checkDesubChildren_cons_of d399_ok d396_l4_ok
private def d400 : DesubTree := (DG 3 1)
private theorem d400_ok : checkDesubTree certSigmaS10Tbl st_3157 ((A0.setS 0 0).setP 1 2) d400 = true := rfl
private def d396_l2 : List DesubTree := d400 :: d396_l3
private theorem d396_l2_ok : checkDesubChildren certSigmaS10Tbl st_3157 (A0.setS 0 0) 1 F 2 d396_l2 = true := checkDesubChildren_cons_of d400_ok d396_l3_ok
private def d401 : DesubTree := (DG 3 1)
private theorem d401_ok : checkDesubTree certSigmaS10Tbl st_3157 ((A0.setS 0 0).setP 1 1) d401 = true := rfl
private def d396_l1 : List DesubTree := d401 :: d396_l2
private theorem d396_l1_ok : checkDesubChildren certSigmaS10Tbl st_3157 (A0.setS 0 0) 1 F 1 d396_l1 = true := checkDesubChildren_cons_of d401_ok d396_l2_ok
private def d402 : DesubTree := (DG 3 1)
private theorem d402_ok : checkDesubTree certSigmaS10Tbl st_3157 ((A0.setS 0 0).setP 1 0) d402 = true := rfl
private def d396_l0 : List DesubTree := d402 :: d396_l1
private theorem d396_l0_ok : checkDesubChildren certSigmaS10Tbl st_3157 (A0.setS 0 0) 1 F 0 d396_l0 = true := checkDesubChildren_cons_of d402_ok d396_l1_ok
private def d396 : DesubTree := BP 1 d396_l0
private theorem d396_ok : checkDesubTree certSigmaS10Tbl st_3157 (A0.setS 0 0) d396 = true := checkDesubTree_branchP_of rfl d396_l0_ok
private def d395_l0 : List DesubTree := d396 :: d395_tl
private theorem d395_l0_ok : checkDesubChildren certSigmaS10Tbl st_3157 A0 0 T 0 d395_l0 = true := checkDesubChildren_cons_of d396_ok d395_tl_ok
private def d395 : DesubTree := BS 0 d395_l0
private theorem d395_ok : checkDesubTree certSigmaS10Tbl st_3157 A0 d395 = true := checkDesubTree_branchS_of rfl d395_l0_ok
private theorem st_3157_ok : ∃ st mv, certSigmaS10Tbl.get 3157 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3157) (mv := MD d395) rfl (checkSigmaMove_desub_of rfl d395_ok)

private def sl2 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3762 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2352 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 3158 sl2 = true := rfl

private def st_3159 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d403_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d403_tl_ok : checkDesubChildren certSigmaS10Tbl st_3159 A0 0 T 1 d403_tl = true := rfl
private def d404_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 791 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 793 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d404_tl_ok : checkDesubChildren certSigmaS10Tbl st_3159 (A0.setS 0 0) 1 F 6 d404_tl = true := rfl
private def d405 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 790 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 792 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d405_ok : checkDesubTree certSigmaS10Tbl st_3159 ((A0.setS 0 0).setP 1 5) d405 = true := rfl
private def d404_l5 : List DesubTree := d405 :: d404_tl
private theorem d404_l5_ok : checkDesubChildren certSigmaS10Tbl st_3159 (A0.setS 0 0) 1 F 5 d404_l5 = true := checkDesubChildren_cons_of d405_ok d404_tl_ok
private def d406 : DesubTree := (DG 3 1)
private theorem d406_ok : checkDesubTree certSigmaS10Tbl st_3159 ((A0.setS 0 0).setP 1 4) d406 = true := rfl
private def d404_l4 : List DesubTree := d406 :: d404_l5
private theorem d404_l4_ok : checkDesubChildren certSigmaS10Tbl st_3159 (A0.setS 0 0) 1 F 4 d404_l4 = true := checkDesubChildren_cons_of d406_ok d404_l5_ok
private def d407 : DesubTree := (DG 3 1)
private theorem d407_ok : checkDesubTree certSigmaS10Tbl st_3159 ((A0.setS 0 0).setP 1 3) d407 = true := rfl
private def d404_l3 : List DesubTree := d407 :: d404_l4
private theorem d404_l3_ok : checkDesubChildren certSigmaS10Tbl st_3159 (A0.setS 0 0) 1 F 3 d404_l3 = true := checkDesubChildren_cons_of d407_ok d404_l4_ok
private def d408 : DesubTree := (DG 3 1)
private theorem d408_ok : checkDesubTree certSigmaS10Tbl st_3159 ((A0.setS 0 0).setP 1 2) d408 = true := rfl
private def d404_l2 : List DesubTree := d408 :: d404_l3
private theorem d404_l2_ok : checkDesubChildren certSigmaS10Tbl st_3159 (A0.setS 0 0) 1 F 2 d404_l2 = true := checkDesubChildren_cons_of d408_ok d404_l3_ok
private def d409 : DesubTree := (DG 3 1)
private theorem d409_ok : checkDesubTree certSigmaS10Tbl st_3159 ((A0.setS 0 0).setP 1 1) d409 = true := rfl
private def d404_l1 : List DesubTree := d409 :: d404_l2
private theorem d404_l1_ok : checkDesubChildren certSigmaS10Tbl st_3159 (A0.setS 0 0) 1 F 1 d404_l1 = true := checkDesubChildren_cons_of d409_ok d404_l2_ok
private def d410 : DesubTree := (DG 3 1)
private theorem d410_ok : checkDesubTree certSigmaS10Tbl st_3159 ((A0.setS 0 0).setP 1 0) d410 = true := rfl
private def d404_l0 : List DesubTree := d410 :: d404_l1
private theorem d404_l0_ok : checkDesubChildren certSigmaS10Tbl st_3159 (A0.setS 0 0) 1 F 0 d404_l0 = true := checkDesubChildren_cons_of d410_ok d404_l1_ok
private def d404 : DesubTree := BP 1 d404_l0
private theorem d404_ok : checkDesubTree certSigmaS10Tbl st_3159 (A0.setS 0 0) d404 = true := checkDesubTree_branchP_of rfl d404_l0_ok
private def d403_l0 : List DesubTree := d404 :: d403_tl
private theorem d403_l0_ok : checkDesubChildren certSigmaS10Tbl st_3159 A0 0 T 0 d403_l0 = true := checkDesubChildren_cons_of d404_ok d403_tl_ok
private def d403 : DesubTree := BS 0 d403_l0
private theorem d403_ok : checkDesubTree certSigmaS10Tbl st_3159 A0 d403 = true := checkDesubTree_branchS_of rfl d403_l0_ok
private theorem st_3159_ok : ∃ st mv, certSigmaS10Tbl.get 3159 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3159) (mv := MD d403) rfl (checkSigmaMove_desub_of rfl d403_ok)

private def sl3 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3763 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3764 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 3160 sl3 = true := rfl

private def st_3161 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d411_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d411_tl_ok : checkDesubChildren certSigmaS10Tbl st_3161 A0 0 T 1 d411_tl = true := rfl
private def d412_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1474 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3765 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d412_tl_ok : checkDesubChildren certSigmaS10Tbl st_3161 (A0.setS 0 0) 1 F 6 d412_tl = true := rfl
private def d413 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1466 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1478 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d413_ok : checkDesubTree certSigmaS10Tbl st_3161 ((A0.setS 0 0).setP 1 5) d413 = true := rfl
private def d412_l5 : List DesubTree := d413 :: d412_tl
private theorem d412_l5_ok : checkDesubChildren certSigmaS10Tbl st_3161 (A0.setS 0 0) 1 F 5 d412_l5 = true := checkDesubChildren_cons_of d413_ok d412_tl_ok
private def d414 : DesubTree := (DG 3 1)
private theorem d414_ok : checkDesubTree certSigmaS10Tbl st_3161 ((A0.setS 0 0).setP 1 4) d414 = true := rfl
private def d412_l4 : List DesubTree := d414 :: d412_l5
private theorem d412_l4_ok : checkDesubChildren certSigmaS10Tbl st_3161 (A0.setS 0 0) 1 F 4 d412_l4 = true := checkDesubChildren_cons_of d414_ok d412_l5_ok
private def d415 : DesubTree := (DG 3 1)
private theorem d415_ok : checkDesubTree certSigmaS10Tbl st_3161 ((A0.setS 0 0).setP 1 3) d415 = true := rfl
private def d412_l3 : List DesubTree := d415 :: d412_l4
private theorem d412_l3_ok : checkDesubChildren certSigmaS10Tbl st_3161 (A0.setS 0 0) 1 F 3 d412_l3 = true := checkDesubChildren_cons_of d415_ok d412_l4_ok
private def d416 : DesubTree := (DG 3 1)
private theorem d416_ok : checkDesubTree certSigmaS10Tbl st_3161 ((A0.setS 0 0).setP 1 2) d416 = true := rfl
private def d412_l2 : List DesubTree := d416 :: d412_l3
private theorem d412_l2_ok : checkDesubChildren certSigmaS10Tbl st_3161 (A0.setS 0 0) 1 F 2 d412_l2 = true := checkDesubChildren_cons_of d416_ok d412_l3_ok
private def d417 : DesubTree := (DG 3 1)
private theorem d417_ok : checkDesubTree certSigmaS10Tbl st_3161 ((A0.setS 0 0).setP 1 1) d417 = true := rfl
private def d412_l1 : List DesubTree := d417 :: d412_l2
private theorem d412_l1_ok : checkDesubChildren certSigmaS10Tbl st_3161 (A0.setS 0 0) 1 F 1 d412_l1 = true := checkDesubChildren_cons_of d417_ok d412_l2_ok
private def d418 : DesubTree := (DG 3 1)
private theorem d418_ok : checkDesubTree certSigmaS10Tbl st_3161 ((A0.setS 0 0).setP 1 0) d418 = true := rfl
private def d412_l0 : List DesubTree := d418 :: d412_l1
private theorem d412_l0_ok : checkDesubChildren certSigmaS10Tbl st_3161 (A0.setS 0 0) 1 F 0 d412_l0 = true := checkDesubChildren_cons_of d418_ok d412_l1_ok
private def d412 : DesubTree := BP 1 d412_l0
private theorem d412_ok : checkDesubTree certSigmaS10Tbl st_3161 (A0.setS 0 0) d412 = true := checkDesubTree_branchP_of rfl d412_l0_ok
private def d411_l0 : List DesubTree := d412 :: d411_tl
private theorem d411_l0_ok : checkDesubChildren certSigmaS10Tbl st_3161 A0 0 T 0 d411_l0 = true := checkDesubChildren_cons_of d412_ok d411_tl_ok
private def d411 : DesubTree := BS 0 d411_l0
private theorem d411_ok : checkDesubTree certSigmaS10Tbl st_3161 A0 d411 = true := checkDesubTree_branchS_of rfl d411_l0_ok
private theorem st_3161_ok : ∃ st mv, certSigmaS10Tbl.get 3161 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3161) (mv := MD d411) rfl (checkSigmaMove_desub_of rfl d411_ok)

private def sl4 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3766 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3767 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3768 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3769 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 3162 sl4 = true := rfl

private def st_3164 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] [])] 7)
private def d419_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d419_tl_ok : checkDesubChildren certSigmaS10Tbl st_3164 A0 0 T 1 d419_tl = true := rfl
private def d420_tl : List DesubTree := []
private theorem d420_tl_ok : checkDesubChildren certSigmaS10Tbl st_3164 (A0.setS 0 0) 1 F 9 d420_tl = true := rfl
private def d421_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DN (SW 794 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d421_tl_ok : checkDesubChildren certSigmaS10Tbl st_3164 ((A0.setS 0 0).setP 1 8) 2 T 0 d421_tl = true := rfl
private def d421 : DesubTree := BS 2 d421_tl
private theorem d421_ok : checkDesubTree certSigmaS10Tbl st_3164 ((A0.setS 0 0).setP 1 8) d421 = true := checkDesubTree_branchS_of rfl d421_tl_ok
private def d420_l8 : List DesubTree := d421 :: d420_tl
private theorem d420_l8_ok : checkDesubChildren certSigmaS10Tbl st_3164 (A0.setS 0 0) 1 F 8 d420_l8 = true := checkDesubChildren_cons_of d421_ok d420_tl_ok
private def d422 : DesubTree := (DG 2 1)
private theorem d422_ok : checkDesubTree certSigmaS10Tbl st_3164 ((A0.setS 0 0).setP 1 7) d422 = true := rfl
private def d420_l7 : List DesubTree := d422 :: d420_l8
private theorem d420_l7_ok : checkDesubChildren certSigmaS10Tbl st_3164 (A0.setS 0 0) 1 F 7 d420_l7 = true := checkDesubChildren_cons_of d422_ok d420_l8_ok
private def d423 : DesubTree := (DG 2 1)
private theorem d423_ok : checkDesubTree certSigmaS10Tbl st_3164 ((A0.setS 0 0).setP 1 6) d423 = true := rfl
private def d420_l6 : List DesubTree := d423 :: d420_l7
private theorem d420_l6_ok : checkDesubChildren certSigmaS10Tbl st_3164 (A0.setS 0 0) 1 F 6 d420_l6 = true := checkDesubChildren_cons_of d423_ok d420_l7_ok
private def d424 : DesubTree := (DR 4)
private theorem d424_ok : checkDesubTree certSigmaS10Tbl st_3164 ((A0.setS 0 0).setP 1 5) d424 = true := rfl
private def d420_l5 : List DesubTree := d424 :: d420_l6
private theorem d420_l5_ok : checkDesubChildren certSigmaS10Tbl st_3164 (A0.setS 0 0) 1 F 5 d420_l5 = true := checkDesubChildren_cons_of d424_ok d420_l6_ok
private def d425 : DesubTree := (DG 2 1)
private theorem d425_ok : checkDesubTree certSigmaS10Tbl st_3164 ((A0.setS 0 0).setP 1 4) d425 = true := rfl
private def d420_l4 : List DesubTree := d425 :: d420_l5
private theorem d420_l4_ok : checkDesubChildren certSigmaS10Tbl st_3164 (A0.setS 0 0) 1 F 4 d420_l4 = true := checkDesubChildren_cons_of d425_ok d420_l5_ok
private def d426 : DesubTree := (DG 2 1)
private theorem d426_ok : checkDesubTree certSigmaS10Tbl st_3164 ((A0.setS 0 0).setP 1 3) d426 = true := rfl
private def d420_l3 : List DesubTree := d426 :: d420_l4
private theorem d420_l3_ok : checkDesubChildren certSigmaS10Tbl st_3164 (A0.setS 0 0) 1 F 3 d420_l3 = true := checkDesubChildren_cons_of d426_ok d420_l4_ok
private def d427 : DesubTree := (DG 2 1)
private theorem d427_ok : checkDesubTree certSigmaS10Tbl st_3164 ((A0.setS 0 0).setP 1 2) d427 = true := rfl
private def d420_l2 : List DesubTree := d427 :: d420_l3
private theorem d420_l2_ok : checkDesubChildren certSigmaS10Tbl st_3164 (A0.setS 0 0) 1 F 2 d420_l2 = true := checkDesubChildren_cons_of d427_ok d420_l3_ok
private def d428 : DesubTree := (DG 2 1)
private theorem d428_ok : checkDesubTree certSigmaS10Tbl st_3164 ((A0.setS 0 0).setP 1 1) d428 = true := rfl
private def d420_l1 : List DesubTree := d428 :: d420_l2
private theorem d420_l1_ok : checkDesubChildren certSigmaS10Tbl st_3164 (A0.setS 0 0) 1 F 1 d420_l1 = true := checkDesubChildren_cons_of d428_ok d420_l2_ok
private def d429 : DesubTree := (DG 2 1)
private theorem d429_ok : checkDesubTree certSigmaS10Tbl st_3164 ((A0.setS 0 0).setP 1 0) d429 = true := rfl
private def d420_l0 : List DesubTree := d429 :: d420_l1
private theorem d420_l0_ok : checkDesubChildren certSigmaS10Tbl st_3164 (A0.setS 0 0) 1 F 0 d420_l0 = true := checkDesubChildren_cons_of d429_ok d420_l1_ok
private def d420 : DesubTree := BP 1 d420_l0
private theorem d420_ok : checkDesubTree certSigmaS10Tbl st_3164 (A0.setS 0 0) d420 = true := checkDesubTree_branchP_of rfl d420_l0_ok
private def d419_l0 : List DesubTree := d420 :: d419_tl
private theorem d419_l0_ok : checkDesubChildren certSigmaS10Tbl st_3164 A0 0 T 0 d419_l0 = true := checkDesubChildren_cons_of d420_ok d419_tl_ok
private def d419 : DesubTree := BS 0 d419_l0
private theorem d419_ok : checkDesubTree certSigmaS10Tbl st_3164 A0 d419 = true := checkDesubTree_branchS_of rfl d419_l0_ok
private theorem st_3164_ok : ∃ st mv, certSigmaS10Tbl.get 3164 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3164) (mv := MD d419) rfl (checkSigmaMove_desub_of rfl d419_ok)

private def st_3165 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d430_tl : List DesubTree := [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 795 0 1 0 0 [1,0,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d430_tl_ok : checkDesubChildren certSigmaS10Tbl st_3165 A0 0 T 0 d430_tl = true := rfl
private def d430 : DesubTree := BS 0 d430_tl
private theorem d430_ok : checkDesubTree certSigmaS10Tbl st_3165 A0 d430 = true := checkDesubTree_branchS_of rfl d430_tl_ok
private theorem st_3165_ok : ∃ st mv, certSigmaS10Tbl.get 3165 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3165) (mv := MD d430) rfl (checkSigmaMove_desub_of rfl d430_ok)

private def st_3166 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d431_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DR 5),(DG 4 1),(DG 4 1),(DN (SW 796 0 1 0 0 [1,0,2,3,4,6,5,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d431_tl_ok : checkDesubChildren certSigmaS10Tbl st_3166 A0 0 T 0 d431_tl = true := rfl
private def d431 : DesubTree := BS 0 d431_tl
private theorem d431_ok : checkDesubTree certSigmaS10Tbl st_3166 A0 d431 = true := checkDesubTree_branchS_of rfl d431_tl_ok
private theorem st_3166_ok : ∃ st mv, certSigmaS10Tbl.get 3166 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3166) (mv := MD d431) rfl (checkSigmaMove_desub_of rfl d431_ok)

private def st_3167 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d432_tl : List DesubTree := [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 797 0 1 0 0 [1,0,2,3,5,4,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d432_tl_ok : checkDesubChildren certSigmaS10Tbl st_3167 A0 0 T 0 d432_tl = true := rfl
private def d432 : DesubTree := BS 0 d432_tl
private theorem d432_ok : checkDesubTree certSigmaS10Tbl st_3167 A0 d432 = true := checkDesubTree_branchS_of rfl d432_tl_ok
private theorem st_3167_ok : ∃ st mv, certSigmaS10Tbl.get 3167 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3167) (mv := MD d432) rfl (checkSigmaMove_desub_of rfl d432_ok)

private def st_3168 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d433_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d433_tl_ok : checkDesubChildren certSigmaS10Tbl st_3168 A0 0 T 1 d433_tl = true := rfl
private def d434_tl : List DesubTree := []
private theorem d434_tl_ok : checkDesubChildren certSigmaS10Tbl st_3168 (A0.setS 0 0) 1 F 9 d434_tl = true := rfl
private def d435_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d435_tl_ok : checkDesubChildren certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 8) 2 T 1 d435_tl = true := rfl
private def d436_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1206 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 1219 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d436_tl_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d436_tl = true := rfl
private def d437 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1167 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DN (SW 1180 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d437_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d437 = true := rfl
private def d436_l5 : List DesubTree := d437 :: d436_tl
private theorem d436_l5_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d436_l5 = true := checkDesubChildren_cons_of d437_ok d436_tl_ok
private def d438 : DesubTree := (DR 0)
private theorem d438_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d438 = true := rfl
private def d436_l4 : List DesubTree := d438 :: d436_l5
private theorem d436_l4_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d436_l4 = true := checkDesubChildren_cons_of d438_ok d436_l5_ok
private def d439 : DesubTree := (DR 0)
private theorem d439_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d439 = true := rfl
private def d436_l3 : List DesubTree := d439 :: d436_l4
private theorem d436_l3_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d436_l3 = true := checkDesubChildren_cons_of d439_ok d436_l4_ok
private def d440 : DesubTree := (DR 0)
private theorem d440_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d440 = true := rfl
private def d436_l2 : List DesubTree := d440 :: d436_l3
private theorem d436_l2_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d436_l2 = true := checkDesubChildren_cons_of d440_ok d436_l3_ok
private def d441 : DesubTree := (DR 0)
private theorem d441_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d441 = true := rfl
private def d436_l1 : List DesubTree := d441 :: d436_l2
private theorem d436_l1_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d436_l1 = true := checkDesubChildren_cons_of d441_ok d436_l2_ok
private def d442 : DesubTree := (DR 0)
private theorem d442_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d442 = true := rfl
private def d436_l0 : List DesubTree := d442 :: d436_l1
private theorem d436_l0_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d436_l0 = true := checkDesubChildren_cons_of d442_ok d436_l1_ok
private def d436 : DesubTree := BP 0 d436_l0
private theorem d436_ok : checkDesubTree certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 8).setS 2 0) d436 = true := checkDesubTree_branchP_of rfl d436_l0_ok
private def d435_l0 : List DesubTree := d436 :: d435_tl
private theorem d435_l0_ok : checkDesubChildren certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 8) 2 T 0 d435_l0 = true := checkDesubChildren_cons_of d436_ok d435_tl_ok
private def d435 : DesubTree := BS 2 d435_l0
private theorem d435_ok : checkDesubTree certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 8) d435 = true := checkDesubTree_branchS_of rfl d435_l0_ok
private def d434_l8 : List DesubTree := d435 :: d434_tl
private theorem d434_l8_ok : checkDesubChildren certSigmaS10Tbl st_3168 (A0.setS 0 0) 1 F 8 d434_l8 = true := checkDesubChildren_cons_of d435_ok d434_tl_ok
private def d443 : DesubTree := (DG 2 1)
private theorem d443_ok : checkDesubTree certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 7) d443 = true := rfl
private def d434_l7 : List DesubTree := d443 :: d434_l8
private theorem d434_l7_ok : checkDesubChildren certSigmaS10Tbl st_3168 (A0.setS 0 0) 1 F 7 d434_l7 = true := checkDesubChildren_cons_of d443_ok d434_l8_ok
private def d444 : DesubTree := (DG 2 1)
private theorem d444_ok : checkDesubTree certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 6) d444 = true := rfl
private def d434_l6 : List DesubTree := d444 :: d434_l7
private theorem d434_l6_ok : checkDesubChildren certSigmaS10Tbl st_3168 (A0.setS 0 0) 1 F 6 d434_l6 = true := checkDesubChildren_cons_of d444_ok d434_l7_ok
private def d445_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 5) 2 T 1 d445_tl = true := rfl
private def d446_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1193 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 3772 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d446_tl_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d446_tl = true := rfl
private def d447 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DN (SW 3771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d447_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d447 = true := rfl
private def d446_l5 : List DesubTree := d447 :: d446_tl
private theorem d446_l5_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d446_l5 = true := checkDesubChildren_cons_of d447_ok d446_tl_ok
private def d448 : DesubTree := (DR 0)
private theorem d448_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d448 = true := rfl
private def d446_l4 : List DesubTree := d448 :: d446_l5
private theorem d446_l4_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d446_l4 = true := checkDesubChildren_cons_of d448_ok d446_l5_ok
private def d449 : DesubTree := (DR 0)
private theorem d449_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d449 = true := rfl
private def d446_l3 : List DesubTree := d449 :: d446_l4
private theorem d446_l3_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d446_l3 = true := checkDesubChildren_cons_of d449_ok d446_l4_ok
private def d450 : DesubTree := (DR 0)
private theorem d450_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d450 = true := rfl
private def d446_l2 : List DesubTree := d450 :: d446_l3
private theorem d446_l2_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d446_l2 = true := checkDesubChildren_cons_of d450_ok d446_l3_ok
private def d451 : DesubTree := (DR 0)
private theorem d451_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d451 = true := rfl
private def d446_l1 : List DesubTree := d451 :: d446_l2
private theorem d446_l1_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d446_l1 = true := checkDesubChildren_cons_of d451_ok d446_l2_ok
private def d452 : DesubTree := (DR 0)
private theorem d452_ok : checkDesubTree certSigmaS10Tbl st_3168 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d452 = true := rfl
private def d446_l0 : List DesubTree := d452 :: d446_l1
private theorem d446_l0_ok : checkDesubChildren certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d446_l0 = true := checkDesubChildren_cons_of d452_ok d446_l1_ok
private def d446 : DesubTree := BP 0 d446_l0
private theorem d446_ok : checkDesubTree certSigmaS10Tbl st_3168 (((A0.setS 0 0).setP 1 5).setS 2 0) d446 = true := checkDesubTree_branchP_of rfl d446_l0_ok
private def d445_l0 : List DesubTree := d446 :: d445_tl
private theorem d445_l0_ok : checkDesubChildren certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 5) 2 T 0 d445_l0 = true := checkDesubChildren_cons_of d446_ok d445_tl_ok
private def d445 : DesubTree := BS 2 d445_l0
private theorem d445_ok : checkDesubTree certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 5) d445 = true := checkDesubTree_branchS_of rfl d445_l0_ok
private def d434_l5 : List DesubTree := d445 :: d434_l6
private theorem d434_l5_ok : checkDesubChildren certSigmaS10Tbl st_3168 (A0.setS 0 0) 1 F 5 d434_l5 = true := checkDesubChildren_cons_of d445_ok d434_l6_ok
private def d453 : DesubTree := (DG 2 1)
private theorem d453_ok : checkDesubTree certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 4) d453 = true := rfl
private def d434_l4 : List DesubTree := d453 :: d434_l5
private theorem d434_l4_ok : checkDesubChildren certSigmaS10Tbl st_3168 (A0.setS 0 0) 1 F 4 d434_l4 = true := checkDesubChildren_cons_of d453_ok d434_l5_ok
private def d454 : DesubTree := (DG 2 1)
private theorem d454_ok : checkDesubTree certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 3) d454 = true := rfl
private def d434_l3 : List DesubTree := d454 :: d434_l4
private theorem d434_l3_ok : checkDesubChildren certSigmaS10Tbl st_3168 (A0.setS 0 0) 1 F 3 d434_l3 = true := checkDesubChildren_cons_of d454_ok d434_l4_ok
private def d455 : DesubTree := (DG 2 1)
private theorem d455_ok : checkDesubTree certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 2) d455 = true := rfl
private def d434_l2 : List DesubTree := d455 :: d434_l3
private theorem d434_l2_ok : checkDesubChildren certSigmaS10Tbl st_3168 (A0.setS 0 0) 1 F 2 d434_l2 = true := checkDesubChildren_cons_of d455_ok d434_l3_ok
private def d456 : DesubTree := (DG 2 1)
private theorem d456_ok : checkDesubTree certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 1) d456 = true := rfl
private def d434_l1 : List DesubTree := d456 :: d434_l2
private theorem d434_l1_ok : checkDesubChildren certSigmaS10Tbl st_3168 (A0.setS 0 0) 1 F 1 d434_l1 = true := checkDesubChildren_cons_of d456_ok d434_l2_ok
private def d457 : DesubTree := (DG 2 1)
private theorem d457_ok : checkDesubTree certSigmaS10Tbl st_3168 ((A0.setS 0 0).setP 1 0) d457 = true := rfl
private def d434_l0 : List DesubTree := d457 :: d434_l1
private theorem d434_l0_ok : checkDesubChildren certSigmaS10Tbl st_3168 (A0.setS 0 0) 1 F 0 d434_l0 = true := checkDesubChildren_cons_of d457_ok d434_l1_ok
private def d434 : DesubTree := BP 1 d434_l0
private theorem d434_ok : checkDesubTree certSigmaS10Tbl st_3168 (A0.setS 0 0) d434 = true := checkDesubTree_branchP_of rfl d434_l0_ok
private def d433_l0 : List DesubTree := d434 :: d433_tl
private theorem d433_l0_ok : checkDesubChildren certSigmaS10Tbl st_3168 A0 0 T 0 d433_l0 = true := checkDesubChildren_cons_of d434_ok d433_tl_ok
private def d433 : DesubTree := BS 0 d433_l0
private theorem d433_ok : checkDesubTree certSigmaS10Tbl st_3168 A0 d433 = true := checkDesubTree_branchS_of rfl d433_l0_ok
private theorem st_3168_ok : ∃ st mv, certSigmaS10Tbl.get 3168 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3168) (mv := MD d433) rfl (checkSigmaMove_desub_of rfl d433_ok)

private def st_3169 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d458_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d458_tl_ok : checkDesubChildren certSigmaS10Tbl st_3169 A0 0 T 1 d458_tl = true := rfl
private def d459_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3774 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1388 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d459_tl_ok : checkDesubChildren certSigmaS10Tbl st_3169 (A0.setS 0 0) 1 F 6 d459_tl = true := rfl
private def d460 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1384 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d460_ok : checkDesubTree certSigmaS10Tbl st_3169 ((A0.setS 0 0).setP 1 5) d460 = true := rfl
private def d459_l5 : List DesubTree := d460 :: d459_tl
private theorem d459_l5_ok : checkDesubChildren certSigmaS10Tbl st_3169 (A0.setS 0 0) 1 F 5 d459_l5 = true := checkDesubChildren_cons_of d460_ok d459_tl_ok
private def d461 : DesubTree := (DG 3 1)
private theorem d461_ok : checkDesubTree certSigmaS10Tbl st_3169 ((A0.setS 0 0).setP 1 4) d461 = true := rfl
private def d459_l4 : List DesubTree := d461 :: d459_l5
private theorem d459_l4_ok : checkDesubChildren certSigmaS10Tbl st_3169 (A0.setS 0 0) 1 F 4 d459_l4 = true := checkDesubChildren_cons_of d461_ok d459_l5_ok
private def d462 : DesubTree := (DG 3 1)
private theorem d462_ok : checkDesubTree certSigmaS10Tbl st_3169 ((A0.setS 0 0).setP 1 3) d462 = true := rfl
private def d459_l3 : List DesubTree := d462 :: d459_l4
private theorem d459_l3_ok : checkDesubChildren certSigmaS10Tbl st_3169 (A0.setS 0 0) 1 F 3 d459_l3 = true := checkDesubChildren_cons_of d462_ok d459_l4_ok
private def d463 : DesubTree := (DG 3 1)
private theorem d463_ok : checkDesubTree certSigmaS10Tbl st_3169 ((A0.setS 0 0).setP 1 2) d463 = true := rfl
private def d459_l2 : List DesubTree := d463 :: d459_l3
private theorem d459_l2_ok : checkDesubChildren certSigmaS10Tbl st_3169 (A0.setS 0 0) 1 F 2 d459_l2 = true := checkDesubChildren_cons_of d463_ok d459_l3_ok
private def d464 : DesubTree := (DG 3 1)
private theorem d464_ok : checkDesubTree certSigmaS10Tbl st_3169 ((A0.setS 0 0).setP 1 1) d464 = true := rfl
private def d459_l1 : List DesubTree := d464 :: d459_l2
private theorem d459_l1_ok : checkDesubChildren certSigmaS10Tbl st_3169 (A0.setS 0 0) 1 F 1 d459_l1 = true := checkDesubChildren_cons_of d464_ok d459_l2_ok
private def d465 : DesubTree := (DG 3 1)
private theorem d465_ok : checkDesubTree certSigmaS10Tbl st_3169 ((A0.setS 0 0).setP 1 0) d465 = true := rfl
private def d459_l0 : List DesubTree := d465 :: d459_l1
private theorem d459_l0_ok : checkDesubChildren certSigmaS10Tbl st_3169 (A0.setS 0 0) 1 F 0 d459_l0 = true := checkDesubChildren_cons_of d465_ok d459_l1_ok
private def d459 : DesubTree := BP 1 d459_l0
private theorem d459_ok : checkDesubTree certSigmaS10Tbl st_3169 (A0.setS 0 0) d459 = true := checkDesubTree_branchP_of rfl d459_l0_ok
private def d458_l0 : List DesubTree := d459 :: d458_tl
private theorem d458_l0_ok : checkDesubChildren certSigmaS10Tbl st_3169 A0 0 T 0 d458_l0 = true := checkDesubChildren_cons_of d459_ok d458_tl_ok
private def d458 : DesubTree := BS 0 d458_l0
private theorem d458_ok : checkDesubTree certSigmaS10Tbl st_3169 A0 d458 = true := checkDesubTree_branchS_of rfl d458_l0_ok
private theorem st_3169_ok : ∃ st mv, certSigmaS10Tbl.get 3169 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3169) (mv := MD d458) rfl (checkSigmaMove_desub_of rfl d458_ok)

private def st_3170 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d466_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d466_tl_ok : checkDesubChildren certSigmaS10Tbl st_3170 A0 0 T 1 d466_tl = true := rfl
private def d467_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3776 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3778 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d467_tl_ok : checkDesubChildren certSigmaS10Tbl st_3170 (A0.setS 0 0) 1 F 6 d467_tl = true := rfl
private def d468 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3775 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3777 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d468_ok : checkDesubTree certSigmaS10Tbl st_3170 ((A0.setS 0 0).setP 1 5) d468 = true := rfl
private def d467_l5 : List DesubTree := d468 :: d467_tl
private theorem d467_l5_ok : checkDesubChildren certSigmaS10Tbl st_3170 (A0.setS 0 0) 1 F 5 d467_l5 = true := checkDesubChildren_cons_of d468_ok d467_tl_ok
private def d469 : DesubTree := (DG 3 1)
private theorem d469_ok : checkDesubTree certSigmaS10Tbl st_3170 ((A0.setS 0 0).setP 1 4) d469 = true := rfl
private def d467_l4 : List DesubTree := d469 :: d467_l5
private theorem d467_l4_ok : checkDesubChildren certSigmaS10Tbl st_3170 (A0.setS 0 0) 1 F 4 d467_l4 = true := checkDesubChildren_cons_of d469_ok d467_l5_ok
private def d470 : DesubTree := (DG 3 1)
private theorem d470_ok : checkDesubTree certSigmaS10Tbl st_3170 ((A0.setS 0 0).setP 1 3) d470 = true := rfl
private def d467_l3 : List DesubTree := d470 :: d467_l4
private theorem d467_l3_ok : checkDesubChildren certSigmaS10Tbl st_3170 (A0.setS 0 0) 1 F 3 d467_l3 = true := checkDesubChildren_cons_of d470_ok d467_l4_ok
private def d471 : DesubTree := (DG 3 1)
private theorem d471_ok : checkDesubTree certSigmaS10Tbl st_3170 ((A0.setS 0 0).setP 1 2) d471 = true := rfl
private def d467_l2 : List DesubTree := d471 :: d467_l3
private theorem d467_l2_ok : checkDesubChildren certSigmaS10Tbl st_3170 (A0.setS 0 0) 1 F 2 d467_l2 = true := checkDesubChildren_cons_of d471_ok d467_l3_ok
private def d472 : DesubTree := (DG 3 1)
private theorem d472_ok : checkDesubTree certSigmaS10Tbl st_3170 ((A0.setS 0 0).setP 1 1) d472 = true := rfl
private def d467_l1 : List DesubTree := d472 :: d467_l2
private theorem d467_l1_ok : checkDesubChildren certSigmaS10Tbl st_3170 (A0.setS 0 0) 1 F 1 d467_l1 = true := checkDesubChildren_cons_of d472_ok d467_l2_ok
private def d473 : DesubTree := (DG 3 1)
private theorem d473_ok : checkDesubTree certSigmaS10Tbl st_3170 ((A0.setS 0 0).setP 1 0) d473 = true := rfl
private def d467_l0 : List DesubTree := d473 :: d467_l1
private theorem d467_l0_ok : checkDesubChildren certSigmaS10Tbl st_3170 (A0.setS 0 0) 1 F 0 d467_l0 = true := checkDesubChildren_cons_of d473_ok d467_l1_ok
private def d467 : DesubTree := BP 1 d467_l0
private theorem d467_ok : checkDesubTree certSigmaS10Tbl st_3170 (A0.setS 0 0) d467 = true := checkDesubTree_branchP_of rfl d467_l0_ok
private def d466_l0 : List DesubTree := d467 :: d466_tl
private theorem d466_l0_ok : checkDesubChildren certSigmaS10Tbl st_3170 A0 0 T 0 d466_l0 = true := checkDesubChildren_cons_of d467_ok d466_tl_ok
private def d466 : DesubTree := BS 0 d466_l0
private theorem d466_ok : checkDesubTree certSigmaS10Tbl st_3170 A0 d466 = true := checkDesubTree_branchS_of rfl d466_l0_ok
private theorem st_3170_ok : ∃ st mv, certSigmaS10Tbl.get 3170 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3170) (mv := MD d466) rfl (checkSigmaMove_desub_of rfl d466_ok)

private def st_3171 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d474_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d474_tl_ok : checkDesubChildren certSigmaS10Tbl st_3171 A0 0 T 1 d474_tl = true := rfl
private def d475_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3781 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 3782 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d475_tl_ok : checkDesubChildren certSigmaS10Tbl st_3171 (A0.setS 0 0) 0 F 6 d475_tl = true := rfl
private def d476 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3779 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 3780 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d476_ok : checkDesubTree certSigmaS10Tbl st_3171 ((A0.setS 0 0).setP 0 5) d476 = true := rfl
private def d475_l5 : List DesubTree := d476 :: d475_tl
private theorem d475_l5_ok : checkDesubChildren certSigmaS10Tbl st_3171 (A0.setS 0 0) 0 F 5 d475_l5 = true := checkDesubChildren_cons_of d476_ok d475_tl_ok
private def d477 : DesubTree := (DR 0)
private theorem d477_ok : checkDesubTree certSigmaS10Tbl st_3171 ((A0.setS 0 0).setP 0 4) d477 = true := rfl
private def d475_l4 : List DesubTree := d477 :: d475_l5
private theorem d475_l4_ok : checkDesubChildren certSigmaS10Tbl st_3171 (A0.setS 0 0) 0 F 4 d475_l4 = true := checkDesubChildren_cons_of d477_ok d475_l5_ok
private def d478 : DesubTree := (DR 0)
private theorem d478_ok : checkDesubTree certSigmaS10Tbl st_3171 ((A0.setS 0 0).setP 0 3) d478 = true := rfl
private def d475_l3 : List DesubTree := d478 :: d475_l4
private theorem d475_l3_ok : checkDesubChildren certSigmaS10Tbl st_3171 (A0.setS 0 0) 0 F 3 d475_l3 = true := checkDesubChildren_cons_of d478_ok d475_l4_ok
private def d479 : DesubTree := (DR 0)
private theorem d479_ok : checkDesubTree certSigmaS10Tbl st_3171 ((A0.setS 0 0).setP 0 2) d479 = true := rfl
private def d475_l2 : List DesubTree := d479 :: d475_l3
private theorem d475_l2_ok : checkDesubChildren certSigmaS10Tbl st_3171 (A0.setS 0 0) 0 F 2 d475_l2 = true := checkDesubChildren_cons_of d479_ok d475_l3_ok
private def d480 : DesubTree := (DR 0)
private theorem d480_ok : checkDesubTree certSigmaS10Tbl st_3171 ((A0.setS 0 0).setP 0 1) d480 = true := rfl
private def d475_l1 : List DesubTree := d480 :: d475_l2
private theorem d475_l1_ok : checkDesubChildren certSigmaS10Tbl st_3171 (A0.setS 0 0) 0 F 1 d475_l1 = true := checkDesubChildren_cons_of d480_ok d475_l2_ok
private def d481 : DesubTree := (DR 0)
private theorem d481_ok : checkDesubTree certSigmaS10Tbl st_3171 ((A0.setS 0 0).setP 0 0) d481 = true := rfl
private def d475_l0 : List DesubTree := d481 :: d475_l1
private theorem d475_l0_ok : checkDesubChildren certSigmaS10Tbl st_3171 (A0.setS 0 0) 0 F 0 d475_l0 = true := checkDesubChildren_cons_of d481_ok d475_l1_ok
private def d475 : DesubTree := BP 0 d475_l0
private theorem d475_ok : checkDesubTree certSigmaS10Tbl st_3171 (A0.setS 0 0) d475 = true := checkDesubTree_branchP_of rfl d475_l0_ok
private def d474_l0 : List DesubTree := d475 :: d474_tl
private theorem d474_l0_ok : checkDesubChildren certSigmaS10Tbl st_3171 A0 0 T 0 d474_l0 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d474 : DesubTree := BS 0 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS10Tbl st_3171 A0 d474 = true := checkDesubTree_branchS_of rfl d474_l0_ok
private theorem st_3171_ok : ∃ st mv, certSigmaS10Tbl.get 3171 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3171) (mv := MD d474) rfl (checkSigmaMove_desub_of rfl d474_ok)

private def sl5 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3783 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3784 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 3172 sl5 = true := rfl

private def st_3173 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d482_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d482_tl_ok : checkDesubChildren certSigmaS10Tbl st_3173 A0 0 T 1 d482_tl = true := rfl
private def d483_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2163 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3787 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d483_tl_ok : checkDesubChildren certSigmaS10Tbl st_3173 (A0.setS 0 0) 1 F 6 d483_tl = true := rfl
private def d484 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3785 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3786 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d484_ok : checkDesubTree certSigmaS10Tbl st_3173 ((A0.setS 0 0).setP 1 5) d484 = true := rfl
private def d483_l5 : List DesubTree := d484 :: d483_tl
private theorem d483_l5_ok : checkDesubChildren certSigmaS10Tbl st_3173 (A0.setS 0 0) 1 F 5 d483_l5 = true := checkDesubChildren_cons_of d484_ok d483_tl_ok
private def d485 : DesubTree := (DG 3 1)
private theorem d485_ok : checkDesubTree certSigmaS10Tbl st_3173 ((A0.setS 0 0).setP 1 4) d485 = true := rfl
private def d483_l4 : List DesubTree := d485 :: d483_l5
private theorem d483_l4_ok : checkDesubChildren certSigmaS10Tbl st_3173 (A0.setS 0 0) 1 F 4 d483_l4 = true := checkDesubChildren_cons_of d485_ok d483_l5_ok
private def d486 : DesubTree := (DG 3 1)
private theorem d486_ok : checkDesubTree certSigmaS10Tbl st_3173 ((A0.setS 0 0).setP 1 3) d486 = true := rfl
private def d483_l3 : List DesubTree := d486 :: d483_l4
private theorem d483_l3_ok : checkDesubChildren certSigmaS10Tbl st_3173 (A0.setS 0 0) 1 F 3 d483_l3 = true := checkDesubChildren_cons_of d486_ok d483_l4_ok
private def d487 : DesubTree := (DG 3 1)
private theorem d487_ok : checkDesubTree certSigmaS10Tbl st_3173 ((A0.setS 0 0).setP 1 2) d487 = true := rfl
private def d483_l2 : List DesubTree := d487 :: d483_l3
private theorem d483_l2_ok : checkDesubChildren certSigmaS10Tbl st_3173 (A0.setS 0 0) 1 F 2 d483_l2 = true := checkDesubChildren_cons_of d487_ok d483_l3_ok
private def d488 : DesubTree := (DG 3 1)
private theorem d488_ok : checkDesubTree certSigmaS10Tbl st_3173 ((A0.setS 0 0).setP 1 1) d488 = true := rfl
private def d483_l1 : List DesubTree := d488 :: d483_l2
private theorem d483_l1_ok : checkDesubChildren certSigmaS10Tbl st_3173 (A0.setS 0 0) 1 F 1 d483_l1 = true := checkDesubChildren_cons_of d488_ok d483_l2_ok
private def d489 : DesubTree := (DG 3 1)
private theorem d489_ok : checkDesubTree certSigmaS10Tbl st_3173 ((A0.setS 0 0).setP 1 0) d489 = true := rfl
private def d483_l0 : List DesubTree := d489 :: d483_l1
private theorem d483_l0_ok : checkDesubChildren certSigmaS10Tbl st_3173 (A0.setS 0 0) 1 F 0 d483_l0 = true := checkDesubChildren_cons_of d489_ok d483_l1_ok
private def d483 : DesubTree := BP 1 d483_l0
private theorem d483_ok : checkDesubTree certSigmaS10Tbl st_3173 (A0.setS 0 0) d483 = true := checkDesubTree_branchP_of rfl d483_l0_ok
private def d482_l0 : List DesubTree := d483 :: d482_tl
private theorem d482_l0_ok : checkDesubChildren certSigmaS10Tbl st_3173 A0 0 T 0 d482_l0 = true := checkDesubChildren_cons_of d483_ok d482_tl_ok
private def d482 : DesubTree := BS 0 d482_l0
private theorem d482_ok : checkDesubTree certSigmaS10Tbl st_3173 A0 d482 = true := checkDesubTree_branchS_of rfl d482_l0_ok
private theorem st_3173_ok : ∃ st mv, certSigmaS10Tbl.get 3173 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3173) (mv := MD d482) rfl (checkSigmaMove_desub_of rfl d482_ok)

private def sl6 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3788 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2343 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 3174 sl6 = true := rfl

private def st_3175 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T]] [T] [])] 7)
private def d490_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d490_tl_ok : checkDesubChildren certSigmaS10Tbl st_3175 A0 0 T 1 d490_tl = true := rfl
private def d491_tl : List DesubTree := []
private theorem d491_tl_ok : checkDesubChildren certSigmaS10Tbl st_3175 (A0.setS 0 0) 1 F 9 d491_tl = true := rfl
private def d492_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d492_tl_ok : checkDesubChildren certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 8) 2 T 1 d492_tl = true := rfl
private def d493_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 803 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 805 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d493_tl_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d493_tl = true := rfl
private def d494 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 799 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DN (SW 801 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d494_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d494 = true := rfl
private def d493_l5 : List DesubTree := d494 :: d493_tl
private theorem d493_l5_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d493_l5 = true := checkDesubChildren_cons_of d494_ok d493_tl_ok
private def d495 : DesubTree := (DR 0)
private theorem d495_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d495 = true := rfl
private def d493_l4 : List DesubTree := d495 :: d493_l5
private theorem d493_l4_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d493_l4 = true := checkDesubChildren_cons_of d495_ok d493_l5_ok
private def d496 : DesubTree := (DR 0)
private theorem d496_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d496 = true := rfl
private def d493_l3 : List DesubTree := d496 :: d493_l4
private theorem d493_l3_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d493_l3 = true := checkDesubChildren_cons_of d496_ok d493_l4_ok
private def d497 : DesubTree := (DR 0)
private theorem d497_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d497 = true := rfl
private def d493_l2 : List DesubTree := d497 :: d493_l3
private theorem d493_l2_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d493_l2 = true := checkDesubChildren_cons_of d497_ok d493_l3_ok
private def d498 : DesubTree := (DR 0)
private theorem d498_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d498 = true := rfl
private def d493_l1 : List DesubTree := d498 :: d493_l2
private theorem d493_l1_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d493_l1 = true := checkDesubChildren_cons_of d498_ok d493_l2_ok
private def d499 : DesubTree := (DR 0)
private theorem d499_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d499 = true := rfl
private def d493_l0 : List DesubTree := d499 :: d493_l1
private theorem d493_l0_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d493_l0 = true := checkDesubChildren_cons_of d499_ok d493_l1_ok
private def d493 : DesubTree := BP 0 d493_l0
private theorem d493_ok : checkDesubTree certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 8).setS 2 0) d493 = true := checkDesubTree_branchP_of rfl d493_l0_ok
private def d492_l0 : List DesubTree := d493 :: d492_tl
private theorem d492_l0_ok : checkDesubChildren certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 8) 2 T 0 d492_l0 = true := checkDesubChildren_cons_of d493_ok d492_tl_ok
private def d492 : DesubTree := BS 2 d492_l0
private theorem d492_ok : checkDesubTree certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 8) d492 = true := checkDesubTree_branchS_of rfl d492_l0_ok
private def d491_l8 : List DesubTree := d492 :: d491_tl
private theorem d491_l8_ok : checkDesubChildren certSigmaS10Tbl st_3175 (A0.setS 0 0) 1 F 8 d491_l8 = true := checkDesubChildren_cons_of d492_ok d491_tl_ok
private def d500 : DesubTree := (DG 2 1)
private theorem d500_ok : checkDesubTree certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 7) d500 = true := rfl
private def d491_l7 : List DesubTree := d500 :: d491_l8
private theorem d491_l7_ok : checkDesubChildren certSigmaS10Tbl st_3175 (A0.setS 0 0) 1 F 7 d491_l7 = true := checkDesubChildren_cons_of d500_ok d491_l8_ok
private def d501 : DesubTree := (DG 2 1)
private theorem d501_ok : checkDesubTree certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 6) d501 = true := rfl
private def d491_l6 : List DesubTree := d501 :: d491_l7
private theorem d491_l6_ok : checkDesubChildren certSigmaS10Tbl st_3175 (A0.setS 0 0) 1 F 6 d491_l6 = true := checkDesubChildren_cons_of d501_ok d491_l7_ok
private def d502_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d502_tl_ok : checkDesubChildren certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 5) 2 T 1 d502_tl = true := rfl
private def d503_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 802 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 804 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d503_tl_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d503_tl = true := rfl
private def d504 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 798 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DN (SW 800 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d504_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d504 = true := rfl
private def d503_l5 : List DesubTree := d504 :: d503_tl
private theorem d503_l5_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d503_l5 = true := checkDesubChildren_cons_of d504_ok d503_tl_ok
private def d505 : DesubTree := (DR 0)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d505 = true := rfl
private def d503_l4 : List DesubTree := d505 :: d503_l5
private theorem d503_l4_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d503_l4 = true := checkDesubChildren_cons_of d505_ok d503_l5_ok
private def d506 : DesubTree := (DR 0)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d506 = true := rfl
private def d503_l3 : List DesubTree := d506 :: d503_l4
private theorem d503_l3_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d503_l3 = true := checkDesubChildren_cons_of d506_ok d503_l4_ok
private def d507 : DesubTree := (DR 0)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d507 = true := rfl
private def d503_l2 : List DesubTree := d507 :: d503_l3
private theorem d503_l2_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d503_l2 = true := checkDesubChildren_cons_of d507_ok d503_l3_ok
private def d508 : DesubTree := (DR 0)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d508 = true := rfl
private def d503_l1 : List DesubTree := d508 :: d503_l2
private theorem d503_l1_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d503_l1 = true := checkDesubChildren_cons_of d508_ok d503_l2_ok
private def d509 : DesubTree := (DR 0)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl st_3175 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d509 = true := rfl
private def d503_l0 : List DesubTree := d509 :: d503_l1
private theorem d503_l0_ok : checkDesubChildren certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d503_l0 = true := checkDesubChildren_cons_of d509_ok d503_l1_ok
private def d503 : DesubTree := BP 0 d503_l0
private theorem d503_ok : checkDesubTree certSigmaS10Tbl st_3175 (((A0.setS 0 0).setP 1 5).setS 2 0) d503 = true := checkDesubTree_branchP_of rfl d503_l0_ok
private def d502_l0 : List DesubTree := d503 :: d502_tl
private theorem d502_l0_ok : checkDesubChildren certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 5) 2 T 0 d502_l0 = true := checkDesubChildren_cons_of d503_ok d502_tl_ok
private def d502 : DesubTree := BS 2 d502_l0
private theorem d502_ok : checkDesubTree certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 5) d502 = true := checkDesubTree_branchS_of rfl d502_l0_ok
private def d491_l5 : List DesubTree := d502 :: d491_l6
private theorem d491_l5_ok : checkDesubChildren certSigmaS10Tbl st_3175 (A0.setS 0 0) 1 F 5 d491_l5 = true := checkDesubChildren_cons_of d502_ok d491_l6_ok
private def d510 : DesubTree := (DG 2 1)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 4) d510 = true := rfl
private def d491_l4 : List DesubTree := d510 :: d491_l5
private theorem d491_l4_ok : checkDesubChildren certSigmaS10Tbl st_3175 (A0.setS 0 0) 1 F 4 d491_l4 = true := checkDesubChildren_cons_of d510_ok d491_l5_ok
private def d511 : DesubTree := (DG 2 1)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 3) d511 = true := rfl
private def d491_l3 : List DesubTree := d511 :: d491_l4
private theorem d491_l3_ok : checkDesubChildren certSigmaS10Tbl st_3175 (A0.setS 0 0) 1 F 3 d491_l3 = true := checkDesubChildren_cons_of d511_ok d491_l4_ok
private def d512 : DesubTree := (DG 2 1)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 2) d512 = true := rfl
private def d491_l2 : List DesubTree := d512 :: d491_l3
private theorem d491_l2_ok : checkDesubChildren certSigmaS10Tbl st_3175 (A0.setS 0 0) 1 F 2 d491_l2 = true := checkDesubChildren_cons_of d512_ok d491_l3_ok
private def d513 : DesubTree := (DG 2 1)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 1) d513 = true := rfl
private def d491_l1 : List DesubTree := d513 :: d491_l2
private theorem d491_l1_ok : checkDesubChildren certSigmaS10Tbl st_3175 (A0.setS 0 0) 1 F 1 d491_l1 = true := checkDesubChildren_cons_of d513_ok d491_l2_ok
private def d514 : DesubTree := (DG 2 1)
private theorem d514_ok : checkDesubTree certSigmaS10Tbl st_3175 ((A0.setS 0 0).setP 1 0) d514 = true := rfl
private def d491_l0 : List DesubTree := d514 :: d491_l1
private theorem d491_l0_ok : checkDesubChildren certSigmaS10Tbl st_3175 (A0.setS 0 0) 1 F 0 d491_l0 = true := checkDesubChildren_cons_of d514_ok d491_l1_ok
private def d491 : DesubTree := BP 1 d491_l0
private theorem d491_ok : checkDesubTree certSigmaS10Tbl st_3175 (A0.setS 0 0) d491 = true := checkDesubTree_branchP_of rfl d491_l0_ok
private def d490_l0 : List DesubTree := d491 :: d490_tl
private theorem d490_l0_ok : checkDesubChildren certSigmaS10Tbl st_3175 A0 0 T 0 d490_l0 = true := checkDesubChildren_cons_of d491_ok d490_tl_ok
private def d490 : DesubTree := BS 0 d490_l0
private theorem d490_ok : checkDesubTree certSigmaS10Tbl st_3175 A0 d490 = true := checkDesubTree_branchS_of rfl d490_l0_ok
private theorem st_3175_ok : ∃ st mv, certSigmaS10Tbl.get 3175 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3175) (mv := MD d490) rfl (checkSigmaMove_desub_of rfl d490_ok)

private def st_3176 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d515_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d515_tl_ok : checkDesubChildren certSigmaS10Tbl st_3176 A0 0 T 1 d515_tl = true := rfl
private def d516_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3791 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 3792 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d516_tl_ok : checkDesubChildren certSigmaS10Tbl st_3176 (A0.setS 0 0) 0 F 6 d516_tl = true := rfl
private def d517 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3789 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 3790 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d517_ok : checkDesubTree certSigmaS10Tbl st_3176 ((A0.setS 0 0).setP 0 5) d517 = true := rfl
private def d516_l5 : List DesubTree := d517 :: d516_tl
private theorem d516_l5_ok : checkDesubChildren certSigmaS10Tbl st_3176 (A0.setS 0 0) 0 F 5 d516_l5 = true := checkDesubChildren_cons_of d517_ok d516_tl_ok
private def d518 : DesubTree := (DR 0)
private theorem d518_ok : checkDesubTree certSigmaS10Tbl st_3176 ((A0.setS 0 0).setP 0 4) d518 = true := rfl
private def d516_l4 : List DesubTree := d518 :: d516_l5
private theorem d516_l4_ok : checkDesubChildren certSigmaS10Tbl st_3176 (A0.setS 0 0) 0 F 4 d516_l4 = true := checkDesubChildren_cons_of d518_ok d516_l5_ok
private def d519 : DesubTree := (DR 0)
private theorem d519_ok : checkDesubTree certSigmaS10Tbl st_3176 ((A0.setS 0 0).setP 0 3) d519 = true := rfl
private def d516_l3 : List DesubTree := d519 :: d516_l4
private theorem d516_l3_ok : checkDesubChildren certSigmaS10Tbl st_3176 (A0.setS 0 0) 0 F 3 d516_l3 = true := checkDesubChildren_cons_of d519_ok d516_l4_ok
private def d520 : DesubTree := (DR 0)
private theorem d520_ok : checkDesubTree certSigmaS10Tbl st_3176 ((A0.setS 0 0).setP 0 2) d520 = true := rfl
private def d516_l2 : List DesubTree := d520 :: d516_l3
private theorem d516_l2_ok : checkDesubChildren certSigmaS10Tbl st_3176 (A0.setS 0 0) 0 F 2 d516_l2 = true := checkDesubChildren_cons_of d520_ok d516_l3_ok
private def d521 : DesubTree := (DR 0)
private theorem d521_ok : checkDesubTree certSigmaS10Tbl st_3176 ((A0.setS 0 0).setP 0 1) d521 = true := rfl
private def d516_l1 : List DesubTree := d521 :: d516_l2
private theorem d516_l1_ok : checkDesubChildren certSigmaS10Tbl st_3176 (A0.setS 0 0) 0 F 1 d516_l1 = true := checkDesubChildren_cons_of d521_ok d516_l2_ok
private def d522 : DesubTree := (DR 0)
private theorem d522_ok : checkDesubTree certSigmaS10Tbl st_3176 ((A0.setS 0 0).setP 0 0) d522 = true := rfl
private def d516_l0 : List DesubTree := d522 :: d516_l1
private theorem d516_l0_ok : checkDesubChildren certSigmaS10Tbl st_3176 (A0.setS 0 0) 0 F 0 d516_l0 = true := checkDesubChildren_cons_of d522_ok d516_l1_ok
private def d516 : DesubTree := BP 0 d516_l0
private theorem d516_ok : checkDesubTree certSigmaS10Tbl st_3176 (A0.setS 0 0) d516 = true := checkDesubTree_branchP_of rfl d516_l0_ok
private def d515_l0 : List DesubTree := d516 :: d515_tl
private theorem d515_l0_ok : checkDesubChildren certSigmaS10Tbl st_3176 A0 0 T 0 d515_l0 = true := checkDesubChildren_cons_of d516_ok d515_tl_ok
private def d515 : DesubTree := BS 0 d515_l0
private theorem d515_ok : checkDesubTree certSigmaS10Tbl st_3176 A0 d515 = true := checkDesubTree_branchS_of rfl d515_l0_ok
private theorem st_3176_ok : ∃ st mv, certSigmaS10Tbl.get 3176 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3176) (mv := MD d515) rfl (checkSigmaMove_desub_of rfl d515_ok)

private def st_3177 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d523_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d523_tl_ok : checkDesubChildren certSigmaS10Tbl st_3177 A0 0 T 1 d523_tl = true := rfl
private def d524_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 807 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 809 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d524_tl_ok : checkDesubChildren certSigmaS10Tbl st_3177 (A0.setS 0 0) 1 F 6 d524_tl = true := rfl
private def d525 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 806 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 808 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d525_ok : checkDesubTree certSigmaS10Tbl st_3177 ((A0.setS 0 0).setP 1 5) d525 = true := rfl
private def d524_l5 : List DesubTree := d525 :: d524_tl
private theorem d524_l5_ok : checkDesubChildren certSigmaS10Tbl st_3177 (A0.setS 0 0) 1 F 5 d524_l5 = true := checkDesubChildren_cons_of d525_ok d524_tl_ok
private def d526 : DesubTree := (DG 3 1)
private theorem d526_ok : checkDesubTree certSigmaS10Tbl st_3177 ((A0.setS 0 0).setP 1 4) d526 = true := rfl
private def d524_l4 : List DesubTree := d526 :: d524_l5
private theorem d524_l4_ok : checkDesubChildren certSigmaS10Tbl st_3177 (A0.setS 0 0) 1 F 4 d524_l4 = true := checkDesubChildren_cons_of d526_ok d524_l5_ok
private def d527 : DesubTree := (DG 3 1)
private theorem d527_ok : checkDesubTree certSigmaS10Tbl st_3177 ((A0.setS 0 0).setP 1 3) d527 = true := rfl
private def d524_l3 : List DesubTree := d527 :: d524_l4
private theorem d524_l3_ok : checkDesubChildren certSigmaS10Tbl st_3177 (A0.setS 0 0) 1 F 3 d524_l3 = true := checkDesubChildren_cons_of d527_ok d524_l4_ok
private def d528 : DesubTree := (DG 3 1)
private theorem d528_ok : checkDesubTree certSigmaS10Tbl st_3177 ((A0.setS 0 0).setP 1 2) d528 = true := rfl
private def d524_l2 : List DesubTree := d528 :: d524_l3
private theorem d524_l2_ok : checkDesubChildren certSigmaS10Tbl st_3177 (A0.setS 0 0) 1 F 2 d524_l2 = true := checkDesubChildren_cons_of d528_ok d524_l3_ok
private def d529 : DesubTree := (DG 3 1)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl st_3177 ((A0.setS 0 0).setP 1 1) d529 = true := rfl
private def d524_l1 : List DesubTree := d529 :: d524_l2
private theorem d524_l1_ok : checkDesubChildren certSigmaS10Tbl st_3177 (A0.setS 0 0) 1 F 1 d524_l1 = true := checkDesubChildren_cons_of d529_ok d524_l2_ok
private def d530 : DesubTree := (DG 3 1)
private theorem d530_ok : checkDesubTree certSigmaS10Tbl st_3177 ((A0.setS 0 0).setP 1 0) d530 = true := rfl
private def d524_l0 : List DesubTree := d530 :: d524_l1
private theorem d524_l0_ok : checkDesubChildren certSigmaS10Tbl st_3177 (A0.setS 0 0) 1 F 0 d524_l0 = true := checkDesubChildren_cons_of d530_ok d524_l1_ok
private def d524 : DesubTree := BP 1 d524_l0
private theorem d524_ok : checkDesubTree certSigmaS10Tbl st_3177 (A0.setS 0 0) d524 = true := checkDesubTree_branchP_of rfl d524_l0_ok
private def d523_l0 : List DesubTree := d524 :: d523_tl
private theorem d523_l0_ok : checkDesubChildren certSigmaS10Tbl st_3177 A0 0 T 0 d523_l0 = true := checkDesubChildren_cons_of d524_ok d523_tl_ok
private def d523 : DesubTree := BS 0 d523_l0
private theorem d523_ok : checkDesubTree certSigmaS10Tbl st_3177 A0 d523 = true := checkDesubTree_branchS_of rfl d523_l0_ok
private theorem st_3177_ok : ∃ st mv, certSigmaS10Tbl.get 3177 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3177) (mv := MD d523) rfl (checkSigmaMove_desub_of rfl d523_ok)

private def sl7 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3793 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3794 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 3178 sl7 = true := rfl

private def st_3179 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] [])] 3)
private def d531_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d531_tl_ok : checkDesubChildren certSigmaS10Tbl st_3179 A0 0 T 1 d531_tl = true := rfl
private def d532_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 810 0 1 0 0 [1,0,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d532_tl_ok : checkDesubChildren certSigmaS10Tbl st_3179 (A0.setS 0 0) 1 F 0 d532_tl = true := rfl
private def d532 : DesubTree := BP 1 d532_tl
private theorem d532_ok : checkDesubTree certSigmaS10Tbl st_3179 (A0.setS 0 0) d532 = true := checkDesubTree_branchP_of rfl d532_tl_ok
private def d531_l0 : List DesubTree := d532 :: d531_tl
private theorem d531_l0_ok : checkDesubChildren certSigmaS10Tbl st_3179 A0 0 T 0 d531_l0 = true := checkDesubChildren_cons_of d532_ok d531_tl_ok
private def d531 : DesubTree := BS 0 d531_l0
private theorem d531_ok : checkDesubTree certSigmaS10Tbl st_3179 A0 d531 = true := checkDesubTree_branchS_of rfl d531_l0_ok
private theorem st_3179_ok : ∃ st mv, certSigmaS10Tbl.get 3179 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3179) (mv := MD d531) rfl (checkSigmaMove_desub_of rfl d531_ok)

private def st_3180 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 7)
private def d533_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d533_tl_ok : checkDesubChildren certSigmaS10Tbl st_3180 A0 0 T 1 d533_tl = true := rfl
private def d534_tl : List DesubTree := []
private theorem d534_tl_ok : checkDesubChildren certSigmaS10Tbl st_3180 (A0.setS 0 0) 1 F 9 d534_tl = true := rfl
private def d535_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d535_tl_ok : checkDesubChildren certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 8) 2 T 1 d535_tl = true := rfl
private def d536_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3797 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 3799 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d536_tl_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d536_tl = true := rfl
private def d537 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1112 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DN (SW 3796 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d537_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d537 = true := rfl
private def d536_l5 : List DesubTree := d537 :: d536_tl
private theorem d536_l5_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d536_l5 = true := checkDesubChildren_cons_of d537_ok d536_tl_ok
private def d538 : DesubTree := (DR 0)
private theorem d538_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d538 = true := rfl
private def d536_l4 : List DesubTree := d538 :: d536_l5
private theorem d536_l4_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d536_l4 = true := checkDesubChildren_cons_of d538_ok d536_l5_ok
private def d539 : DesubTree := (DR 0)
private theorem d539_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d539 = true := rfl
private def d536_l3 : List DesubTree := d539 :: d536_l4
private theorem d536_l3_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d536_l3 = true := checkDesubChildren_cons_of d539_ok d536_l4_ok
private def d540 : DesubTree := (DR 0)
private theorem d540_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d540 = true := rfl
private def d536_l2 : List DesubTree := d540 :: d536_l3
private theorem d536_l2_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d536_l2 = true := checkDesubChildren_cons_of d540_ok d536_l3_ok
private def d541 : DesubTree := (DR 0)
private theorem d541_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d541 = true := rfl
private def d536_l1 : List DesubTree := d541 :: d536_l2
private theorem d536_l1_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d536_l1 = true := checkDesubChildren_cons_of d541_ok d536_l2_ok
private def d542 : DesubTree := (DR 0)
private theorem d542_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d542 = true := rfl
private def d536_l0 : List DesubTree := d542 :: d536_l1
private theorem d536_l0_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d536_l0 = true := checkDesubChildren_cons_of d542_ok d536_l1_ok
private def d536 : DesubTree := BP 0 d536_l0
private theorem d536_ok : checkDesubTree certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 8).setS 2 0) d536 = true := checkDesubTree_branchP_of rfl d536_l0_ok
private def d535_l0 : List DesubTree := d536 :: d535_tl
private theorem d535_l0_ok : checkDesubChildren certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 8) 2 T 0 d535_l0 = true := checkDesubChildren_cons_of d536_ok d535_tl_ok
private def d535 : DesubTree := BS 2 d535_l0
private theorem d535_ok : checkDesubTree certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 8) d535 = true := checkDesubTree_branchS_of rfl d535_l0_ok
private def d534_l8 : List DesubTree := d535 :: d534_tl
private theorem d534_l8_ok : checkDesubChildren certSigmaS10Tbl st_3180 (A0.setS 0 0) 1 F 8 d534_l8 = true := checkDesubChildren_cons_of d535_ok d534_tl_ok
private def d543 : DesubTree := (DG 2 1)
private theorem d543_ok : checkDesubTree certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 7) d543 = true := rfl
private def d534_l7 : List DesubTree := d543 :: d534_l8
private theorem d534_l7_ok : checkDesubChildren certSigmaS10Tbl st_3180 (A0.setS 0 0) 1 F 7 d534_l7 = true := checkDesubChildren_cons_of d543_ok d534_l8_ok
private def d544 : DesubTree := (DG 2 1)
private theorem d544_ok : checkDesubTree certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 6) d544 = true := rfl
private def d534_l6 : List DesubTree := d544 :: d534_l7
private theorem d534_l6_ok : checkDesubChildren certSigmaS10Tbl st_3180 (A0.setS 0 0) 1 F 6 d534_l6 = true := checkDesubChildren_cons_of d544_ok d534_l7_ok
private def d545_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d545_tl_ok : checkDesubChildren certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 5) 2 T 1 d545_tl = true := rfl
private def d546_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1128 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 3798 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d546_tl_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d546_tl = true := rfl
private def d547 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1066 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DN (SW 3795 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d547_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d547 = true := rfl
private def d546_l5 : List DesubTree := d547 :: d546_tl
private theorem d546_l5_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d546_l5 = true := checkDesubChildren_cons_of d547_ok d546_tl_ok
private def d548 : DesubTree := (DR 0)
private theorem d548_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d548 = true := rfl
private def d546_l4 : List DesubTree := d548 :: d546_l5
private theorem d546_l4_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d546_l4 = true := checkDesubChildren_cons_of d548_ok d546_l5_ok
private def d549 : DesubTree := (DR 0)
private theorem d549_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d549 = true := rfl
private def d546_l3 : List DesubTree := d549 :: d546_l4
private theorem d546_l3_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d546_l3 = true := checkDesubChildren_cons_of d549_ok d546_l4_ok
private def d550 : DesubTree := (DR 0)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d550 = true := rfl
private def d546_l2 : List DesubTree := d550 :: d546_l3
private theorem d546_l2_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d546_l2 = true := checkDesubChildren_cons_of d550_ok d546_l3_ok
private def d551 : DesubTree := (DR 0)
private theorem d551_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d551 = true := rfl
private def d546_l1 : List DesubTree := d551 :: d546_l2
private theorem d546_l1_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d546_l1 = true := checkDesubChildren_cons_of d551_ok d546_l2_ok
private def d552 : DesubTree := (DR 0)
private theorem d552_ok : checkDesubTree certSigmaS10Tbl st_3180 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d552 = true := rfl
private def d546_l0 : List DesubTree := d552 :: d546_l1
private theorem d546_l0_ok : checkDesubChildren certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d546_l0 = true := checkDesubChildren_cons_of d552_ok d546_l1_ok
private def d546 : DesubTree := BP 0 d546_l0
private theorem d546_ok : checkDesubTree certSigmaS10Tbl st_3180 (((A0.setS 0 0).setP 1 5).setS 2 0) d546 = true := checkDesubTree_branchP_of rfl d546_l0_ok
private def d545_l0 : List DesubTree := d546 :: d545_tl
private theorem d545_l0_ok : checkDesubChildren certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 5) 2 T 0 d545_l0 = true := checkDesubChildren_cons_of d546_ok d545_tl_ok
private def d545 : DesubTree := BS 2 d545_l0
private theorem d545_ok : checkDesubTree certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 5) d545 = true := checkDesubTree_branchS_of rfl d545_l0_ok
private def d534_l5 : List DesubTree := d545 :: d534_l6
private theorem d534_l5_ok : checkDesubChildren certSigmaS10Tbl st_3180 (A0.setS 0 0) 1 F 5 d534_l5 = true := checkDesubChildren_cons_of d545_ok d534_l6_ok
private def d553 : DesubTree := (DG 2 1)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 4) d553 = true := rfl
private def d534_l4 : List DesubTree := d553 :: d534_l5
private theorem d534_l4_ok : checkDesubChildren certSigmaS10Tbl st_3180 (A0.setS 0 0) 1 F 4 d534_l4 = true := checkDesubChildren_cons_of d553_ok d534_l5_ok
private def d554 : DesubTree := (DG 2 1)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 3) d554 = true := rfl
private def d534_l3 : List DesubTree := d554 :: d534_l4
private theorem d534_l3_ok : checkDesubChildren certSigmaS10Tbl st_3180 (A0.setS 0 0) 1 F 3 d534_l3 = true := checkDesubChildren_cons_of d554_ok d534_l4_ok
private def d555 : DesubTree := (DG 2 1)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 2) d555 = true := rfl
private def d534_l2 : List DesubTree := d555 :: d534_l3
private theorem d534_l2_ok : checkDesubChildren certSigmaS10Tbl st_3180 (A0.setS 0 0) 1 F 2 d534_l2 = true := checkDesubChildren_cons_of d555_ok d534_l3_ok
private def d556 : DesubTree := (DG 2 1)
private theorem d556_ok : checkDesubTree certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 1) d556 = true := rfl
private def d534_l1 : List DesubTree := d556 :: d534_l2
private theorem d534_l1_ok : checkDesubChildren certSigmaS10Tbl st_3180 (A0.setS 0 0) 1 F 1 d534_l1 = true := checkDesubChildren_cons_of d556_ok d534_l2_ok
private def d557 : DesubTree := (DG 2 1)
private theorem d557_ok : checkDesubTree certSigmaS10Tbl st_3180 ((A0.setS 0 0).setP 1 0) d557 = true := rfl
private def d534_l0 : List DesubTree := d557 :: d534_l1
private theorem d534_l0_ok : checkDesubChildren certSigmaS10Tbl st_3180 (A0.setS 0 0) 1 F 0 d534_l0 = true := checkDesubChildren_cons_of d557_ok d534_l1_ok
private def d534 : DesubTree := BP 1 d534_l0
private theorem d534_ok : checkDesubTree certSigmaS10Tbl st_3180 (A0.setS 0 0) d534 = true := checkDesubTree_branchP_of rfl d534_l0_ok
private def d533_l0 : List DesubTree := d534 :: d533_tl
private theorem d533_l0_ok : checkDesubChildren certSigmaS10Tbl st_3180 A0 0 T 0 d533_l0 = true := checkDesubChildren_cons_of d534_ok d533_tl_ok
private def d533 : DesubTree := BS 0 d533_l0
private theorem d533_ok : checkDesubTree certSigmaS10Tbl st_3180 A0 d533 = true := checkDesubTree_branchS_of rfl d533_l0_ok
private theorem st_3180_ok : ∃ st mv, certSigmaS10Tbl.get 3180 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3180) (mv := MD d533) rfl (checkSigmaMove_desub_of rfl d533_ok)

private def st_3181 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d558_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d558_tl_ok : checkDesubChildren certSigmaS10Tbl st_3181 A0 0 T 1 d558_tl = true := rfl
private def d559_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3802 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 3803 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d559_tl_ok : checkDesubChildren certSigmaS10Tbl st_3181 (A0.setS 0 0) 0 F 6 d559_tl = true := rfl
private def d560 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3800 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 3801 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d560_ok : checkDesubTree certSigmaS10Tbl st_3181 ((A0.setS 0 0).setP 0 5) d560 = true := rfl
private def d559_l5 : List DesubTree := d560 :: d559_tl
private theorem d559_l5_ok : checkDesubChildren certSigmaS10Tbl st_3181 (A0.setS 0 0) 0 F 5 d559_l5 = true := checkDesubChildren_cons_of d560_ok d559_tl_ok
private def d561 : DesubTree := (DR 0)
private theorem d561_ok : checkDesubTree certSigmaS10Tbl st_3181 ((A0.setS 0 0).setP 0 4) d561 = true := rfl
private def d559_l4 : List DesubTree := d561 :: d559_l5
private theorem d559_l4_ok : checkDesubChildren certSigmaS10Tbl st_3181 (A0.setS 0 0) 0 F 4 d559_l4 = true := checkDesubChildren_cons_of d561_ok d559_l5_ok
private def d562 : DesubTree := (DR 0)
private theorem d562_ok : checkDesubTree certSigmaS10Tbl st_3181 ((A0.setS 0 0).setP 0 3) d562 = true := rfl
private def d559_l3 : List DesubTree := d562 :: d559_l4
private theorem d559_l3_ok : checkDesubChildren certSigmaS10Tbl st_3181 (A0.setS 0 0) 0 F 3 d559_l3 = true := checkDesubChildren_cons_of d562_ok d559_l4_ok
private def d563 : DesubTree := (DR 0)
private theorem d563_ok : checkDesubTree certSigmaS10Tbl st_3181 ((A0.setS 0 0).setP 0 2) d563 = true := rfl
private def d559_l2 : List DesubTree := d563 :: d559_l3
private theorem d559_l2_ok : checkDesubChildren certSigmaS10Tbl st_3181 (A0.setS 0 0) 0 F 2 d559_l2 = true := checkDesubChildren_cons_of d563_ok d559_l3_ok
private def d564 : DesubTree := (DR 0)
private theorem d564_ok : checkDesubTree certSigmaS10Tbl st_3181 ((A0.setS 0 0).setP 0 1) d564 = true := rfl
private def d559_l1 : List DesubTree := d564 :: d559_l2
private theorem d559_l1_ok : checkDesubChildren certSigmaS10Tbl st_3181 (A0.setS 0 0) 0 F 1 d559_l1 = true := checkDesubChildren_cons_of d564_ok d559_l2_ok
private def d565 : DesubTree := (DR 0)
private theorem d565_ok : checkDesubTree certSigmaS10Tbl st_3181 ((A0.setS 0 0).setP 0 0) d565 = true := rfl
private def d559_l0 : List DesubTree := d565 :: d559_l1
private theorem d559_l0_ok : checkDesubChildren certSigmaS10Tbl st_3181 (A0.setS 0 0) 0 F 0 d559_l0 = true := checkDesubChildren_cons_of d565_ok d559_l1_ok
private def d559 : DesubTree := BP 0 d559_l0
private theorem d559_ok : checkDesubTree certSigmaS10Tbl st_3181 (A0.setS 0 0) d559 = true := checkDesubTree_branchP_of rfl d559_l0_ok
private def d558_l0 : List DesubTree := d559 :: d558_tl
private theorem d558_l0_ok : checkDesubChildren certSigmaS10Tbl st_3181 A0 0 T 0 d558_l0 = true := checkDesubChildren_cons_of d559_ok d558_tl_ok
private def d558 : DesubTree := BS 0 d558_l0
private theorem d558_ok : checkDesubTree certSigmaS10Tbl st_3181 A0 d558 = true := checkDesubTree_branchS_of rfl d558_l0_ok
private theorem st_3181_ok : ∃ st mv, certSigmaS10Tbl.get 3181 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3181) (mv := MD d558) rfl (checkSigmaMove_desub_of rfl d558_ok)

private def st_3182 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d566_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d566_tl_ok : checkDesubChildren certSigmaS10Tbl st_3182 A0 0 T 1 d566_tl = true := rfl
private def d567_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1364 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3804 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d567_tl_ok : checkDesubChildren certSigmaS10Tbl st_3182 (A0.setS 0 0) 1 F 6 d567_tl = true := rfl
private def d568 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1356 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1368 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d568_ok : checkDesubTree certSigmaS10Tbl st_3182 ((A0.setS 0 0).setP 1 5) d568 = true := rfl
private def d567_l5 : List DesubTree := d568 :: d567_tl
private theorem d567_l5_ok : checkDesubChildren certSigmaS10Tbl st_3182 (A0.setS 0 0) 1 F 5 d567_l5 = true := checkDesubChildren_cons_of d568_ok d567_tl_ok
private def d569 : DesubTree := (DG 3 1)
private theorem d569_ok : checkDesubTree certSigmaS10Tbl st_3182 ((A0.setS 0 0).setP 1 4) d569 = true := rfl
private def d567_l4 : List DesubTree := d569 :: d567_l5
private theorem d567_l4_ok : checkDesubChildren certSigmaS10Tbl st_3182 (A0.setS 0 0) 1 F 4 d567_l4 = true := checkDesubChildren_cons_of d569_ok d567_l5_ok
private def d570 : DesubTree := (DG 3 1)
private theorem d570_ok : checkDesubTree certSigmaS10Tbl st_3182 ((A0.setS 0 0).setP 1 3) d570 = true := rfl
private def d567_l3 : List DesubTree := d570 :: d567_l4
private theorem d567_l3_ok : checkDesubChildren certSigmaS10Tbl st_3182 (A0.setS 0 0) 1 F 3 d567_l3 = true := checkDesubChildren_cons_of d570_ok d567_l4_ok
private def d571 : DesubTree := (DG 3 1)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl st_3182 ((A0.setS 0 0).setP 1 2) d571 = true := rfl
private def d567_l2 : List DesubTree := d571 :: d567_l3
private theorem d567_l2_ok : checkDesubChildren certSigmaS10Tbl st_3182 (A0.setS 0 0) 1 F 2 d567_l2 = true := checkDesubChildren_cons_of d571_ok d567_l3_ok
private def d572 : DesubTree := (DG 3 1)
private theorem d572_ok : checkDesubTree certSigmaS10Tbl st_3182 ((A0.setS 0 0).setP 1 1) d572 = true := rfl
private def d567_l1 : List DesubTree := d572 :: d567_l2
private theorem d567_l1_ok : checkDesubChildren certSigmaS10Tbl st_3182 (A0.setS 0 0) 1 F 1 d567_l1 = true := checkDesubChildren_cons_of d572_ok d567_l2_ok
private def d573 : DesubTree := (DG 3 1)
private theorem d573_ok : checkDesubTree certSigmaS10Tbl st_3182 ((A0.setS 0 0).setP 1 0) d573 = true := rfl
private def d567_l0 : List DesubTree := d573 :: d567_l1
private theorem d567_l0_ok : checkDesubChildren certSigmaS10Tbl st_3182 (A0.setS 0 0) 1 F 0 d567_l0 = true := checkDesubChildren_cons_of d573_ok d567_l1_ok
private def d567 : DesubTree := BP 1 d567_l0
private theorem d567_ok : checkDesubTree certSigmaS10Tbl st_3182 (A0.setS 0 0) d567 = true := checkDesubTree_branchP_of rfl d567_l0_ok
private def d566_l0 : List DesubTree := d567 :: d566_tl
private theorem d566_l0_ok : checkDesubChildren certSigmaS10Tbl st_3182 A0 0 T 0 d566_l0 = true := checkDesubChildren_cons_of d567_ok d566_tl_ok
private def d566 : DesubTree := BS 0 d566_l0
private theorem d566_ok : checkDesubTree certSigmaS10Tbl st_3182 A0 d566 = true := checkDesubTree_branchS_of rfl d566_l0_ok
private theorem st_3182_ok : ∃ st mv, certSigmaS10Tbl.get 3182 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3182) (mv := MD d566) rfl (checkSigmaMove_desub_of rfl d566_ok)

private def sl8 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3805 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3806 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 3183 sl8 = true := rfl

private def st_3184 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [T] [])] 3)
private def d574_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d574_tl_ok : checkDesubChildren certSigmaS10Tbl st_3184 A0 0 T 1 d574_tl = true := rfl
private def d575_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3808 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3810 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d575_tl_ok : checkDesubChildren certSigmaS10Tbl st_3184 (A0.setS 0 0) 1 F 6 d575_tl = true := rfl
private def d576 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3807 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3809 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d576_ok : checkDesubTree certSigmaS10Tbl st_3184 ((A0.setS 0 0).setP 1 5) d576 = true := rfl
private def d575_l5 : List DesubTree := d576 :: d575_tl
private theorem d575_l5_ok : checkDesubChildren certSigmaS10Tbl st_3184 (A0.setS 0 0) 1 F 5 d575_l5 = true := checkDesubChildren_cons_of d576_ok d575_tl_ok
private def d577 : DesubTree := (DG 3 1)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl st_3184 ((A0.setS 0 0).setP 1 4) d577 = true := rfl
private def d575_l4 : List DesubTree := d577 :: d575_l5
private theorem d575_l4_ok : checkDesubChildren certSigmaS10Tbl st_3184 (A0.setS 0 0) 1 F 4 d575_l4 = true := checkDesubChildren_cons_of d577_ok d575_l5_ok
private def d578 : DesubTree := (DG 3 1)
private theorem d578_ok : checkDesubTree certSigmaS10Tbl st_3184 ((A0.setS 0 0).setP 1 3) d578 = true := rfl
private def d575_l3 : List DesubTree := d578 :: d575_l4
private theorem d575_l3_ok : checkDesubChildren certSigmaS10Tbl st_3184 (A0.setS 0 0) 1 F 3 d575_l3 = true := checkDesubChildren_cons_of d578_ok d575_l4_ok
private def d579 : DesubTree := (DG 3 1)
private theorem d579_ok : checkDesubTree certSigmaS10Tbl st_3184 ((A0.setS 0 0).setP 1 2) d579 = true := rfl
private def d575_l2 : List DesubTree := d579 :: d575_l3
private theorem d575_l2_ok : checkDesubChildren certSigmaS10Tbl st_3184 (A0.setS 0 0) 1 F 2 d575_l2 = true := checkDesubChildren_cons_of d579_ok d575_l3_ok
private def d580 : DesubTree := (DG 3 1)
private theorem d580_ok : checkDesubTree certSigmaS10Tbl st_3184 ((A0.setS 0 0).setP 1 1) d580 = true := rfl
private def d575_l1 : List DesubTree := d580 :: d575_l2
private theorem d575_l1_ok : checkDesubChildren certSigmaS10Tbl st_3184 (A0.setS 0 0) 1 F 1 d575_l1 = true := checkDesubChildren_cons_of d580_ok d575_l2_ok
private def d581 : DesubTree := (DG 3 1)
private theorem d581_ok : checkDesubTree certSigmaS10Tbl st_3184 ((A0.setS 0 0).setP 1 0) d581 = true := rfl
private def d575_l0 : List DesubTree := d581 :: d575_l1
private theorem d575_l0_ok : checkDesubChildren certSigmaS10Tbl st_3184 (A0.setS 0 0) 1 F 0 d575_l0 = true := checkDesubChildren_cons_of d581_ok d575_l1_ok
private def d575 : DesubTree := BP 1 d575_l0
private theorem d575_ok : checkDesubTree certSigmaS10Tbl st_3184 (A0.setS 0 0) d575 = true := checkDesubTree_branchP_of rfl d575_l0_ok
private def d574_l0 : List DesubTree := d575 :: d574_tl
private theorem d574_l0_ok : checkDesubChildren certSigmaS10Tbl st_3184 A0 0 T 0 d574_l0 = true := checkDesubChildren_cons_of d575_ok d574_tl_ok
private def d574 : DesubTree := BS 0 d574_l0
private theorem d574_ok : checkDesubTree certSigmaS10Tbl st_3184 A0 d574 = true := checkDesubTree_branchS_of rfl d574_l0_ok
private theorem st_3184_ok : ∃ st mv, certSigmaS10Tbl.get 3184 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3184) (mv := MD d574) rfl (checkSigmaMove_desub_of rfl d574_ok)

private def st_3185 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T]] [T] [])] 7)
private def d582_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d582_tl_ok : checkDesubChildren certSigmaS10Tbl st_3185 A0 0 F 3 d582_tl = true := rfl
private def d583_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d583_tl_ok : checkDesubChildren certSigmaS10Tbl st_3185 (A0.setP 0 2) 1 T 8 d583_tl = true := rfl
private def d584_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d584_tl_ok : checkDesubChildren certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 7) 2 F 3 d584_tl = true := rfl
private def d585_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 742 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d585_tl = true := rfl
private def d586 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 738 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DG 3 0),(DN (SW 740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d586_ok : checkDesubTree certSigmaS10Tbl st_3185 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d586 = true := rfl
private def d585_l4 : List DesubTree := d586 :: d585_tl
private theorem d585_l4_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d585_l4 = true := checkDesubChildren_cons_of d586_ok d585_tl_ok
private def d587 : DesubTree := (DL 0)
private theorem d587_ok : checkDesubTree certSigmaS10Tbl st_3185 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d587 = true := rfl
private def d585_l3 : List DesubTree := d587 :: d585_l4
private theorem d585_l3_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d585_l3 = true := checkDesubChildren_cons_of d587_ok d585_l4_ok
private def d588 : DesubTree := (DL 0)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl st_3185 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d588 = true := rfl
private def d585_l2 : List DesubTree := d588 :: d585_l3
private theorem d585_l2_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d585_l2 = true := checkDesubChildren_cons_of d588_ok d585_l3_ok
private def d589 : DesubTree := (DL 0)
private theorem d589_ok : checkDesubTree certSigmaS10Tbl st_3185 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d589 = true := rfl
private def d585_l1 : List DesubTree := d589 :: d585_l2
private theorem d585_l1_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d585_l1 = true := checkDesubChildren_cons_of d589_ok d585_l2_ok
private def d590 : DesubTree := (DL 0)
private theorem d590_ok : checkDesubTree certSigmaS10Tbl st_3185 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d590 = true := rfl
private def d585_l0 : List DesubTree := d590 :: d585_l1
private theorem d585_l0_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d585_l0 = true := checkDesubChildren_cons_of d590_ok d585_l1_ok
private def d585 : DesubTree := BS 0 d585_l0
private theorem d585_ok : checkDesubTree certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 7).setP 2 2) d585 = true := checkDesubTree_branchS_of rfl d585_l0_ok
private def d584_l2 : List DesubTree := d585 :: d584_tl
private theorem d584_l2_ok : checkDesubChildren certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 7) 2 F 2 d584_l2 = true := checkDesubChildren_cons_of d585_ok d584_tl_ok
private def d591 : DesubTree := (DG 6 1)
private theorem d591_ok : checkDesubTree certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 7).setP 2 1) d591 = true := rfl
private def d584_l1 : List DesubTree := d591 :: d584_l2
private theorem d584_l1_ok : checkDesubChildren certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 7) 2 F 1 d584_l1 = true := checkDesubChildren_cons_of d591_ok d584_l2_ok
private def d592 : DesubTree := (DG 6 1)
private theorem d592_ok : checkDesubTree certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 7).setP 2 0) d592 = true := rfl
private def d584_l0 : List DesubTree := d592 :: d584_l1
private theorem d584_l0_ok : checkDesubChildren certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 7) 2 F 0 d584_l0 = true := checkDesubChildren_cons_of d592_ok d584_l1_ok
private def d584 : DesubTree := BP 2 d584_l0
private theorem d584_ok : checkDesubTree certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 7) d584 = true := checkDesubTree_branchP_of rfl d584_l0_ok
private def d583_l7 : List DesubTree := d584 :: d583_tl
private theorem d583_l7_ok : checkDesubChildren certSigmaS10Tbl st_3185 (A0.setP 0 2) 1 T 7 d583_l7 = true := checkDesubChildren_cons_of d584_ok d583_tl_ok
private def d593 : DesubTree := (DG 2 0)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 6) d593 = true := rfl
private def d583_l6 : List DesubTree := d593 :: d583_l7
private theorem d583_l6_ok : checkDesubChildren certSigmaS10Tbl st_3185 (A0.setP 0 2) 1 T 6 d583_l6 = true := checkDesubChildren_cons_of d593_ok d583_l7_ok
private def d594 : DesubTree := (DG 2 0)
private theorem d594_ok : checkDesubTree certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 5) d594 = true := rfl
private def d583_l5 : List DesubTree := d594 :: d583_l6
private theorem d583_l5_ok : checkDesubChildren certSigmaS10Tbl st_3185 (A0.setP 0 2) 1 T 5 d583_l5 = true := checkDesubChildren_cons_of d594_ok d583_l6_ok
private def d595_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d595_tl_ok : checkDesubChildren certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 4) 2 F 3 d595_tl = true := rfl
private def d596_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 741 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 743 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d596_tl_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d596_tl = true := rfl
private def d597 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DN (SW 739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d597_ok : checkDesubTree certSigmaS10Tbl st_3185 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d597 = true := rfl
private def d596_l4 : List DesubTree := d597 :: d596_tl
private theorem d596_l4_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d596_l4 = true := checkDesubChildren_cons_of d597_ok d596_tl_ok
private def d598 : DesubTree := (DL 0)
private theorem d598_ok : checkDesubTree certSigmaS10Tbl st_3185 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d598 = true := rfl
private def d596_l3 : List DesubTree := d598 :: d596_l4
private theorem d596_l3_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d596_l3 = true := checkDesubChildren_cons_of d598_ok d596_l4_ok
private def d599 : DesubTree := (DL 0)
private theorem d599_ok : checkDesubTree certSigmaS10Tbl st_3185 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d599 = true := rfl
private def d596_l2 : List DesubTree := d599 :: d596_l3
private theorem d596_l2_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d596_l2 = true := checkDesubChildren_cons_of d599_ok d596_l3_ok
private def d600 : DesubTree := (DL 0)
private theorem d600_ok : checkDesubTree certSigmaS10Tbl st_3185 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d600 = true := rfl
private def d596_l1 : List DesubTree := d600 :: d596_l2
private theorem d596_l1_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d596_l1 = true := checkDesubChildren_cons_of d600_ok d596_l2_ok
private def d601 : DesubTree := (DL 0)
private theorem d601_ok : checkDesubTree certSigmaS10Tbl st_3185 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d601 = true := rfl
private def d596_l0 : List DesubTree := d601 :: d596_l1
private theorem d596_l0_ok : checkDesubChildren certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d596_l0 = true := checkDesubChildren_cons_of d601_ok d596_l1_ok
private def d596 : DesubTree := BS 0 d596_l0
private theorem d596_ok : checkDesubTree certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 4).setP 2 2) d596 = true := checkDesubTree_branchS_of rfl d596_l0_ok
private def d595_l2 : List DesubTree := d596 :: d595_tl
private theorem d595_l2_ok : checkDesubChildren certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 4) 2 F 2 d595_l2 = true := checkDesubChildren_cons_of d596_ok d595_tl_ok
private def d602 : DesubTree := (DG 6 1)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 4).setP 2 1) d602 = true := rfl
private def d595_l1 : List DesubTree := d602 :: d595_l2
private theorem d595_l1_ok : checkDesubChildren certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 4) 2 F 1 d595_l1 = true := checkDesubChildren_cons_of d602_ok d595_l2_ok
private def d603 : DesubTree := (DG 6 1)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl st_3185 (((A0.setP 0 2).setS 1 4).setP 2 0) d603 = true := rfl
private def d595_l0 : List DesubTree := d603 :: d595_l1
private theorem d595_l0_ok : checkDesubChildren certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 4) 2 F 0 d595_l0 = true := checkDesubChildren_cons_of d603_ok d595_l1_ok
private def d595 : DesubTree := BP 2 d595_l0
private theorem d595_ok : checkDesubTree certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 4) d595 = true := checkDesubTree_branchP_of rfl d595_l0_ok
private def d583_l4 : List DesubTree := d595 :: d583_l5
private theorem d583_l4_ok : checkDesubChildren certSigmaS10Tbl st_3185 (A0.setP 0 2) 1 T 4 d583_l4 = true := checkDesubChildren_cons_of d595_ok d583_l5_ok
private def d604 : DesubTree := (DG 2 0)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 3) d604 = true := rfl
private def d583_l3 : List DesubTree := d604 :: d583_l4
private theorem d583_l3_ok : checkDesubChildren certSigmaS10Tbl st_3185 (A0.setP 0 2) 1 T 3 d583_l3 = true := checkDesubChildren_cons_of d604_ok d583_l4_ok
private def d605 : DesubTree := (DG 2 0)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 2) d605 = true := rfl
private def d583_l2 : List DesubTree := d605 :: d583_l3
private theorem d583_l2_ok : checkDesubChildren certSigmaS10Tbl st_3185 (A0.setP 0 2) 1 T 2 d583_l2 = true := checkDesubChildren_cons_of d605_ok d583_l3_ok
private def d606 : DesubTree := (DG 2 0)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 1) d606 = true := rfl
private def d583_l1 : List DesubTree := d606 :: d583_l2
private theorem d583_l1_ok : checkDesubChildren certSigmaS10Tbl st_3185 (A0.setP 0 2) 1 T 1 d583_l1 = true := checkDesubChildren_cons_of d606_ok d583_l2_ok
private def d607 : DesubTree := (DG 2 0)
private theorem d607_ok : checkDesubTree certSigmaS10Tbl st_3185 ((A0.setP 0 2).setS 1 0) d607 = true := rfl
private def d583_l0 : List DesubTree := d607 :: d583_l1
private theorem d583_l0_ok : checkDesubChildren certSigmaS10Tbl st_3185 (A0.setP 0 2) 1 T 0 d583_l0 = true := checkDesubChildren_cons_of d607_ok d583_l1_ok
private def d583 : DesubTree := BS 1 d583_l0
private theorem d583_ok : checkDesubTree certSigmaS10Tbl st_3185 (A0.setP 0 2) d583 = true := checkDesubTree_branchS_of rfl d583_l0_ok
private def d582_l2 : List DesubTree := d583 :: d582_tl
private theorem d582_l2_ok : checkDesubChildren certSigmaS10Tbl st_3185 A0 0 F 2 d582_l2 = true := checkDesubChildren_cons_of d583_ok d582_tl_ok
private def d608 : DesubTree := (DR 0)
private theorem d608_ok : checkDesubTree certSigmaS10Tbl st_3185 (A0.setP 0 1) d608 = true := rfl
private def d582_l1 : List DesubTree := d608 :: d582_l2
private theorem d582_l1_ok : checkDesubChildren certSigmaS10Tbl st_3185 A0 0 F 1 d582_l1 = true := checkDesubChildren_cons_of d608_ok d582_l2_ok
private def d609 : DesubTree := (DR 0)
private theorem d609_ok : checkDesubTree certSigmaS10Tbl st_3185 (A0.setP 0 0) d609 = true := rfl
private def d582_l0 : List DesubTree := d609 :: d582_l1
private theorem d582_l0_ok : checkDesubChildren certSigmaS10Tbl st_3185 A0 0 F 0 d582_l0 = true := checkDesubChildren_cons_of d609_ok d582_l1_ok
private def d582 : DesubTree := BP 0 d582_l0
private theorem d582_ok : checkDesubTree certSigmaS10Tbl st_3185 A0 d582 = true := checkDesubTree_branchP_of rfl d582_l0_ok
private theorem st_3185_ok : ∃ st mv, certSigmaS10Tbl.get 3185 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3185) (mv := MD d582) rfl (checkSigmaMove_desub_of rfl d582_ok)

private def st_3186 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d610_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d610_tl_ok : checkDesubChildren certSigmaS10Tbl st_3186 A0 0 F 3 d610_tl = true := rfl
private def d611_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 748 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d611_tl_ok : checkDesubChildren certSigmaS10Tbl st_3186 (A0.setP 0 2) 1 T 5 d611_tl = true := rfl
private def d612 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 747 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d612_ok : checkDesubTree certSigmaS10Tbl st_3186 ((A0.setP 0 2).setS 1 4) d612 = true := rfl
private def d611_l4 : List DesubTree := d612 :: d611_tl
private theorem d611_l4_ok : checkDesubChildren certSigmaS10Tbl st_3186 (A0.setP 0 2) 1 T 4 d611_l4 = true := checkDesubChildren_cons_of d612_ok d611_tl_ok
private def d613 : DesubTree := (DG 3 0)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl st_3186 ((A0.setP 0 2).setS 1 3) d613 = true := rfl
private def d611_l3 : List DesubTree := d613 :: d611_l4
private theorem d611_l3_ok : checkDesubChildren certSigmaS10Tbl st_3186 (A0.setP 0 2) 1 T 3 d611_l3 = true := checkDesubChildren_cons_of d613_ok d611_l4_ok
private def d614 : DesubTree := (DG 3 0)
private theorem d614_ok : checkDesubTree certSigmaS10Tbl st_3186 ((A0.setP 0 2).setS 1 2) d614 = true := rfl
private def d611_l2 : List DesubTree := d614 :: d611_l3
private theorem d611_l2_ok : checkDesubChildren certSigmaS10Tbl st_3186 (A0.setP 0 2) 1 T 2 d611_l2 = true := checkDesubChildren_cons_of d614_ok d611_l3_ok
private def d615 : DesubTree := (DG 3 0)
private theorem d615_ok : checkDesubTree certSigmaS10Tbl st_3186 ((A0.setP 0 2).setS 1 1) d615 = true := rfl
private def d611_l1 : List DesubTree := d615 :: d611_l2
private theorem d611_l1_ok : checkDesubChildren certSigmaS10Tbl st_3186 (A0.setP 0 2) 1 T 1 d611_l1 = true := checkDesubChildren_cons_of d615_ok d611_l2_ok
private def d616 : DesubTree := (DG 3 0)
private theorem d616_ok : checkDesubTree certSigmaS10Tbl st_3186 ((A0.setP 0 2).setS 1 0) d616 = true := rfl
private def d611_l0 : List DesubTree := d616 :: d611_l1
private theorem d611_l0_ok : checkDesubChildren certSigmaS10Tbl st_3186 (A0.setP 0 2) 1 T 0 d611_l0 = true := checkDesubChildren_cons_of d616_ok d611_l1_ok
private def d611 : DesubTree := BS 1 d611_l0
private theorem d611_ok : checkDesubTree certSigmaS10Tbl st_3186 (A0.setP 0 2) d611 = true := checkDesubTree_branchS_of rfl d611_l0_ok
private def d610_l2 : List DesubTree := d611 :: d610_tl
private theorem d610_l2_ok : checkDesubChildren certSigmaS10Tbl st_3186 A0 0 F 2 d610_l2 = true := checkDesubChildren_cons_of d611_ok d610_tl_ok
private def d617 : DesubTree := (DR 0)
private theorem d617_ok : checkDesubTree certSigmaS10Tbl st_3186 (A0.setP 0 1) d617 = true := rfl
private def d610_l1 : List DesubTree := d617 :: d610_l2
private theorem d610_l1_ok : checkDesubChildren certSigmaS10Tbl st_3186 A0 0 F 1 d610_l1 = true := checkDesubChildren_cons_of d617_ok d610_l2_ok
private def d618 : DesubTree := (DR 0)
private theorem d618_ok : checkDesubTree certSigmaS10Tbl st_3186 (A0.setP 0 0) d618 = true := rfl
private def d610_l0 : List DesubTree := d618 :: d610_l1
private theorem d610_l0_ok : checkDesubChildren certSigmaS10Tbl st_3186 A0 0 F 0 d610_l0 = true := checkDesubChildren_cons_of d618_ok d610_l1_ok
private def d610 : DesubTree := BP 0 d610_l0
private theorem d610_ok : checkDesubTree certSigmaS10Tbl st_3186 A0 d610 = true := checkDesubTree_branchP_of rfl d610_l0_ok
private theorem st_3186_ok : ∃ st mv, certSigmaS10Tbl.get 3186 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3186) (mv := MD d610) rfl (checkSigmaMove_desub_of rfl d610_ok)

private def st_3187 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d619_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d619_tl_ok : checkDesubChildren certSigmaS10Tbl st_3187 A0 0 F 3 d619_tl = true := rfl
private def d620_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1428 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1431 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d620_tl_ok : checkDesubChildren certSigmaS10Tbl st_3187 (A0.setP 0 2) 1 T 5 d620_tl = true := rfl
private def d621 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3684 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d621_ok : checkDesubTree certSigmaS10Tbl st_3187 ((A0.setP 0 2).setS 1 4) d621 = true := rfl
private def d620_l4 : List DesubTree := d621 :: d620_tl
private theorem d620_l4_ok : checkDesubChildren certSigmaS10Tbl st_3187 (A0.setP 0 2) 1 T 4 d620_l4 = true := checkDesubChildren_cons_of d621_ok d620_tl_ok
private def d622 : DesubTree := (DG 3 0)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl st_3187 ((A0.setP 0 2).setS 1 3) d622 = true := rfl
private def d620_l3 : List DesubTree := d622 :: d620_l4
private theorem d620_l3_ok : checkDesubChildren certSigmaS10Tbl st_3187 (A0.setP 0 2) 1 T 3 d620_l3 = true := checkDesubChildren_cons_of d622_ok d620_l4_ok
private def d623 : DesubTree := (DG 3 0)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl st_3187 ((A0.setP 0 2).setS 1 2) d623 = true := rfl
private def d620_l2 : List DesubTree := d623 :: d620_l3
private theorem d620_l2_ok : checkDesubChildren certSigmaS10Tbl st_3187 (A0.setP 0 2) 1 T 2 d620_l2 = true := checkDesubChildren_cons_of d623_ok d620_l3_ok
private def d624 : DesubTree := (DG 3 0)
private theorem d624_ok : checkDesubTree certSigmaS10Tbl st_3187 ((A0.setP 0 2).setS 1 1) d624 = true := rfl
private def d620_l1 : List DesubTree := d624 :: d620_l2
private theorem d620_l1_ok : checkDesubChildren certSigmaS10Tbl st_3187 (A0.setP 0 2) 1 T 1 d620_l1 = true := checkDesubChildren_cons_of d624_ok d620_l2_ok
private def d625 : DesubTree := (DG 3 0)
private theorem d625_ok : checkDesubTree certSigmaS10Tbl st_3187 ((A0.setP 0 2).setS 1 0) d625 = true := rfl
private def d620_l0 : List DesubTree := d625 :: d620_l1
private theorem d620_l0_ok : checkDesubChildren certSigmaS10Tbl st_3187 (A0.setP 0 2) 1 T 0 d620_l0 = true := checkDesubChildren_cons_of d625_ok d620_l1_ok
private def d620 : DesubTree := BS 1 d620_l0
private theorem d620_ok : checkDesubTree certSigmaS10Tbl st_3187 (A0.setP 0 2) d620 = true := checkDesubTree_branchS_of rfl d620_l0_ok
private def d619_l2 : List DesubTree := d620 :: d619_tl
private theorem d619_l2_ok : checkDesubChildren certSigmaS10Tbl st_3187 A0 0 F 2 d619_l2 = true := checkDesubChildren_cons_of d620_ok d619_tl_ok
private def d626 : DesubTree := (DR 0)
private theorem d626_ok : checkDesubTree certSigmaS10Tbl st_3187 (A0.setP 0 1) d626 = true := rfl
private def d619_l1 : List DesubTree := d626 :: d619_l2
private theorem d619_l1_ok : checkDesubChildren certSigmaS10Tbl st_3187 A0 0 F 1 d619_l1 = true := checkDesubChildren_cons_of d626_ok d619_l2_ok
private def d627 : DesubTree := (DR 0)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl st_3187 (A0.setP 0 0) d627 = true := rfl
private def d619_l0 : List DesubTree := d627 :: d619_l1
private theorem d619_l0_ok : checkDesubChildren certSigmaS10Tbl st_3187 A0 0 F 0 d619_l0 = true := checkDesubChildren_cons_of d627_ok d619_l1_ok
private def d619 : DesubTree := BP 0 d619_l0
private theorem d619_ok : checkDesubTree certSigmaS10Tbl st_3187 A0 d619 = true := checkDesubTree_branchP_of rfl d619_l0_ok
private theorem st_3187_ok : ∃ st mv, certSigmaS10Tbl.get 3187 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3187) (mv := MD d619) rfl (checkSigmaMove_desub_of rfl d619_ok)

private def st_3188 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d628_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d628_tl_ok : checkDesubChildren certSigmaS10Tbl st_3188 A0 0 F 3 d628_tl = true := rfl
private def d629_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3686 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3688 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d629_tl_ok : checkDesubChildren certSigmaS10Tbl st_3188 (A0.setP 0 2) 1 T 5 d629_tl = true := rfl
private def d630 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3685 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3687 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d630_ok : checkDesubTree certSigmaS10Tbl st_3188 ((A0.setP 0 2).setS 1 4) d630 = true := rfl
private def d629_l4 : List DesubTree := d630 :: d629_tl
private theorem d629_l4_ok : checkDesubChildren certSigmaS10Tbl st_3188 (A0.setP 0 2) 1 T 4 d629_l4 = true := checkDesubChildren_cons_of d630_ok d629_tl_ok
private def d631 : DesubTree := (DG 3 0)
private theorem d631_ok : checkDesubTree certSigmaS10Tbl st_3188 ((A0.setP 0 2).setS 1 3) d631 = true := rfl
private def d629_l3 : List DesubTree := d631 :: d629_l4
private theorem d629_l3_ok : checkDesubChildren certSigmaS10Tbl st_3188 (A0.setP 0 2) 1 T 3 d629_l3 = true := checkDesubChildren_cons_of d631_ok d629_l4_ok
private def d632 : DesubTree := (DG 3 0)
private theorem d632_ok : checkDesubTree certSigmaS10Tbl st_3188 ((A0.setP 0 2).setS 1 2) d632 = true := rfl
private def d629_l2 : List DesubTree := d632 :: d629_l3
private theorem d629_l2_ok : checkDesubChildren certSigmaS10Tbl st_3188 (A0.setP 0 2) 1 T 2 d629_l2 = true := checkDesubChildren_cons_of d632_ok d629_l3_ok
private def d633 : DesubTree := (DG 3 0)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl st_3188 ((A0.setP 0 2).setS 1 1) d633 = true := rfl
private def d629_l1 : List DesubTree := d633 :: d629_l2
private theorem d629_l1_ok : checkDesubChildren certSigmaS10Tbl st_3188 (A0.setP 0 2) 1 T 1 d629_l1 = true := checkDesubChildren_cons_of d633_ok d629_l2_ok
private def d634 : DesubTree := (DG 3 0)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl st_3188 ((A0.setP 0 2).setS 1 0) d634 = true := rfl
private def d629_l0 : List DesubTree := d634 :: d629_l1
private theorem d629_l0_ok : checkDesubChildren certSigmaS10Tbl st_3188 (A0.setP 0 2) 1 T 0 d629_l0 = true := checkDesubChildren_cons_of d634_ok d629_l1_ok
private def d629 : DesubTree := BS 1 d629_l0
private theorem d629_ok : checkDesubTree certSigmaS10Tbl st_3188 (A0.setP 0 2) d629 = true := checkDesubTree_branchS_of rfl d629_l0_ok
private def d628_l2 : List DesubTree := d629 :: d628_tl
private theorem d628_l2_ok : checkDesubChildren certSigmaS10Tbl st_3188 A0 0 F 2 d628_l2 = true := checkDesubChildren_cons_of d629_ok d628_tl_ok
private def d635 : DesubTree := (DR 0)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl st_3188 (A0.setP 0 1) d635 = true := rfl
private def d628_l1 : List DesubTree := d635 :: d628_l2
private theorem d628_l1_ok : checkDesubChildren certSigmaS10Tbl st_3188 A0 0 F 1 d628_l1 = true := checkDesubChildren_cons_of d635_ok d628_l2_ok
private def d636 : DesubTree := (DR 0)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl st_3188 (A0.setP 0 0) d636 = true := rfl
private def d628_l0 : List DesubTree := d636 :: d628_l1
private theorem d628_l0_ok : checkDesubChildren certSigmaS10Tbl st_3188 A0 0 F 0 d628_l0 = true := checkDesubChildren_cons_of d636_ok d628_l1_ok
private def d628 : DesubTree := BP 0 d628_l0
private theorem d628_ok : checkDesubTree certSigmaS10Tbl st_3188 A0 d628 = true := checkDesubTree_branchP_of rfl d628_l0_ok
private theorem st_3188_ok : ∃ st mv, certSigmaS10Tbl.get 3188 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3188) (mv := MD d628) rfl (checkSigmaMove_desub_of rfl d628_ok)

private def st_3189 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d637_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d637_tl_ok : checkDesubChildren certSigmaS10Tbl st_3189 A0 0 F 3 d637_tl = true := rfl
private def d638_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 751 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 752 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d638_tl_ok : checkDesubChildren certSigmaS10Tbl st_3189 (A0.setP 0 2) 0 T 5 d638_tl = true := rfl
private def d639 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 749 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 750 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d639_ok : checkDesubTree certSigmaS10Tbl st_3189 ((A0.setP 0 2).setS 0 4) d639 = true := rfl
private def d638_l4 : List DesubTree := d639 :: d638_tl
private theorem d638_l4_ok : checkDesubChildren certSigmaS10Tbl st_3189 (A0.setP 0 2) 0 T 4 d638_l4 = true := checkDesubChildren_cons_of d639_ok d638_tl_ok
private def d640 : DesubTree := (DL 0)
private theorem d640_ok : checkDesubTree certSigmaS10Tbl st_3189 ((A0.setP 0 2).setS 0 3) d640 = true := rfl
private def d638_l3 : List DesubTree := d640 :: d638_l4
private theorem d638_l3_ok : checkDesubChildren certSigmaS10Tbl st_3189 (A0.setP 0 2) 0 T 3 d638_l3 = true := checkDesubChildren_cons_of d640_ok d638_l4_ok
private def d641 : DesubTree := (DL 0)
private theorem d641_ok : checkDesubTree certSigmaS10Tbl st_3189 ((A0.setP 0 2).setS 0 2) d641 = true := rfl
private def d638_l2 : List DesubTree := d641 :: d638_l3
private theorem d638_l2_ok : checkDesubChildren certSigmaS10Tbl st_3189 (A0.setP 0 2) 0 T 2 d638_l2 = true := checkDesubChildren_cons_of d641_ok d638_l3_ok
private def d642 : DesubTree := (DL 0)
private theorem d642_ok : checkDesubTree certSigmaS10Tbl st_3189 ((A0.setP 0 2).setS 0 1) d642 = true := rfl
private def d638_l1 : List DesubTree := d642 :: d638_l2
private theorem d638_l1_ok : checkDesubChildren certSigmaS10Tbl st_3189 (A0.setP 0 2) 0 T 1 d638_l1 = true := checkDesubChildren_cons_of d642_ok d638_l2_ok
private def d643 : DesubTree := (DL 0)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl st_3189 ((A0.setP 0 2).setS 0 0) d643 = true := rfl
private def d638_l0 : List DesubTree := d643 :: d638_l1
private theorem d638_l0_ok : checkDesubChildren certSigmaS10Tbl st_3189 (A0.setP 0 2) 0 T 0 d638_l0 = true := checkDesubChildren_cons_of d643_ok d638_l1_ok
private def d638 : DesubTree := BS 0 d638_l0
private theorem d638_ok : checkDesubTree certSigmaS10Tbl st_3189 (A0.setP 0 2) d638 = true := checkDesubTree_branchS_of rfl d638_l0_ok
private def d637_l2 : List DesubTree := d638 :: d637_tl
private theorem d637_l2_ok : checkDesubChildren certSigmaS10Tbl st_3189 A0 0 F 2 d637_l2 = true := checkDesubChildren_cons_of d638_ok d637_tl_ok
private def d644 : DesubTree := (DR 0)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl st_3189 (A0.setP 0 1) d644 = true := rfl
private def d637_l1 : List DesubTree := d644 :: d637_l2
private theorem d637_l1_ok : checkDesubChildren certSigmaS10Tbl st_3189 A0 0 F 1 d637_l1 = true := checkDesubChildren_cons_of d644_ok d637_l2_ok
private def d645 : DesubTree := (DR 0)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl st_3189 (A0.setP 0 0) d645 = true := rfl
private def d637_l0 : List DesubTree := d645 :: d637_l1
private theorem d637_l0_ok : checkDesubChildren certSigmaS10Tbl st_3189 A0 0 F 0 d637_l0 = true := checkDesubChildren_cons_of d645_ok d637_l1_ok
private def d637 : DesubTree := BP 0 d637_l0
private theorem d637_ok : checkDesubTree certSigmaS10Tbl st_3189 A0 d637 = true := checkDesubTree_branchP_of rfl d637_l0_ok
private theorem st_3189_ok : ∃ st mv, certSigmaS10Tbl.get 3189 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3189) (mv := MD d637) rfl (checkSigmaMove_desub_of rfl d637_ok)

private def st_3190 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d646_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d646_tl_ok : checkDesubChildren certSigmaS10Tbl st_3190 A0 0 F 3 d646_tl = true := rfl
private def d647_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3668 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 1326 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d647_tl_ok : checkDesubChildren certSigmaS10Tbl st_3190 (A0.setP 0 2) 0 T 5 d647_tl = true := rfl
private def d648 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3666 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 3667 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d648_ok : checkDesubTree certSigmaS10Tbl st_3190 ((A0.setP 0 2).setS 0 4) d648 = true := rfl
private def d647_l4 : List DesubTree := d648 :: d647_tl
private theorem d647_l4_ok : checkDesubChildren certSigmaS10Tbl st_3190 (A0.setP 0 2) 0 T 4 d647_l4 = true := checkDesubChildren_cons_of d648_ok d647_tl_ok
private def d649 : DesubTree := (DL 0)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl st_3190 ((A0.setP 0 2).setS 0 3) d649 = true := rfl
private def d647_l3 : List DesubTree := d649 :: d647_l4
private theorem d647_l3_ok : checkDesubChildren certSigmaS10Tbl st_3190 (A0.setP 0 2) 0 T 3 d647_l3 = true := checkDesubChildren_cons_of d649_ok d647_l4_ok
private def d650 : DesubTree := (DL 0)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl st_3190 ((A0.setP 0 2).setS 0 2) d650 = true := rfl
private def d647_l2 : List DesubTree := d650 :: d647_l3
private theorem d647_l2_ok : checkDesubChildren certSigmaS10Tbl st_3190 (A0.setP 0 2) 0 T 2 d647_l2 = true := checkDesubChildren_cons_of d650_ok d647_l3_ok
private def d651 : DesubTree := (DL 0)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl st_3190 ((A0.setP 0 2).setS 0 1) d651 = true := rfl
private def d647_l1 : List DesubTree := d651 :: d647_l2
private theorem d647_l1_ok : checkDesubChildren certSigmaS10Tbl st_3190 (A0.setP 0 2) 0 T 1 d647_l1 = true := checkDesubChildren_cons_of d651_ok d647_l2_ok
private def d652 : DesubTree := (DL 0)
private theorem d652_ok : checkDesubTree certSigmaS10Tbl st_3190 ((A0.setP 0 2).setS 0 0) d652 = true := rfl
private def d647_l0 : List DesubTree := d652 :: d647_l1
private theorem d647_l0_ok : checkDesubChildren certSigmaS10Tbl st_3190 (A0.setP 0 2) 0 T 0 d647_l0 = true := checkDesubChildren_cons_of d652_ok d647_l1_ok
private def d647 : DesubTree := BS 0 d647_l0
private theorem d647_ok : checkDesubTree certSigmaS10Tbl st_3190 (A0.setP 0 2) d647 = true := checkDesubTree_branchS_of rfl d647_l0_ok
private def d646_l2 : List DesubTree := d647 :: d646_tl
private theorem d646_l2_ok : checkDesubChildren certSigmaS10Tbl st_3190 A0 0 F 2 d646_l2 = true := checkDesubChildren_cons_of d647_ok d646_tl_ok
private def d653 : DesubTree := (DR 0)
private theorem d653_ok : checkDesubTree certSigmaS10Tbl st_3190 (A0.setP 0 1) d653 = true := rfl
private def d646_l1 : List DesubTree := d653 :: d646_l2
private theorem d646_l1_ok : checkDesubChildren certSigmaS10Tbl st_3190 A0 0 F 1 d646_l1 = true := checkDesubChildren_cons_of d653_ok d646_l2_ok
private def d654 : DesubTree := (DR 0)
private theorem d654_ok : checkDesubTree certSigmaS10Tbl st_3190 (A0.setP 0 0) d654 = true := rfl
private def d646_l0 : List DesubTree := d654 :: d646_l1
private theorem d646_l0_ok : checkDesubChildren certSigmaS10Tbl st_3190 A0 0 F 0 d646_l0 = true := checkDesubChildren_cons_of d654_ok d646_l1_ok
private def d646 : DesubTree := BP 0 d646_l0
private theorem d646_ok : checkDesubTree certSigmaS10Tbl st_3190 A0 d646 = true := checkDesubTree_branchP_of rfl d646_l0_ok
private theorem st_3190_ok : ∃ st mv, certSigmaS10Tbl.get 3190 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3190) (mv := MD d646) rfl (checkSigmaMove_desub_of rfl d646_ok)

private def sl9 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3669 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3670 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 3191 sl9 = true := rfl

private def st_3192 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d655_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d655_tl_ok : checkDesubChildren certSigmaS10Tbl st_3192 A0 0 F 3 d655_tl = true := rfl
private def d656_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3691 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 3692 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d656_tl_ok : checkDesubChildren certSigmaS10Tbl st_3192 (A0.setP 0 2) 0 T 5 d656_tl = true := rfl
private def d657 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3689 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 3690 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d657_ok : checkDesubTree certSigmaS10Tbl st_3192 ((A0.setP 0 2).setS 0 4) d657 = true := rfl
private def d656_l4 : List DesubTree := d657 :: d656_tl
private theorem d656_l4_ok : checkDesubChildren certSigmaS10Tbl st_3192 (A0.setP 0 2) 0 T 4 d656_l4 = true := checkDesubChildren_cons_of d657_ok d656_tl_ok
private def d658 : DesubTree := (DL 0)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl st_3192 ((A0.setP 0 2).setS 0 3) d658 = true := rfl
private def d656_l3 : List DesubTree := d658 :: d656_l4
private theorem d656_l3_ok : checkDesubChildren certSigmaS10Tbl st_3192 (A0.setP 0 2) 0 T 3 d656_l3 = true := checkDesubChildren_cons_of d658_ok d656_l4_ok
private def d659 : DesubTree := (DL 0)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl st_3192 ((A0.setP 0 2).setS 0 2) d659 = true := rfl
private def d656_l2 : List DesubTree := d659 :: d656_l3
private theorem d656_l2_ok : checkDesubChildren certSigmaS10Tbl st_3192 (A0.setP 0 2) 0 T 2 d656_l2 = true := checkDesubChildren_cons_of d659_ok d656_l3_ok
private def d660 : DesubTree := (DL 0)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl st_3192 ((A0.setP 0 2).setS 0 1) d660 = true := rfl
private def d656_l1 : List DesubTree := d660 :: d656_l2
private theorem d656_l1_ok : checkDesubChildren certSigmaS10Tbl st_3192 (A0.setP 0 2) 0 T 1 d656_l1 = true := checkDesubChildren_cons_of d660_ok d656_l2_ok
private def d661 : DesubTree := (DL 0)
private theorem d661_ok : checkDesubTree certSigmaS10Tbl st_3192 ((A0.setP 0 2).setS 0 0) d661 = true := rfl
private def d656_l0 : List DesubTree := d661 :: d656_l1
private theorem d656_l0_ok : checkDesubChildren certSigmaS10Tbl st_3192 (A0.setP 0 2) 0 T 0 d656_l0 = true := checkDesubChildren_cons_of d661_ok d656_l1_ok
private def d656 : DesubTree := BS 0 d656_l0
private theorem d656_ok : checkDesubTree certSigmaS10Tbl st_3192 (A0.setP 0 2) d656 = true := checkDesubTree_branchS_of rfl d656_l0_ok
private def d655_l2 : List DesubTree := d656 :: d655_tl
private theorem d655_l2_ok : checkDesubChildren certSigmaS10Tbl st_3192 A0 0 F 2 d655_l2 = true := checkDesubChildren_cons_of d656_ok d655_tl_ok
private def d662 : DesubTree := (DR 0)
private theorem d662_ok : checkDesubTree certSigmaS10Tbl st_3192 (A0.setP 0 1) d662 = true := rfl
private def d655_l1 : List DesubTree := d662 :: d655_l2
private theorem d655_l1_ok : checkDesubChildren certSigmaS10Tbl st_3192 A0 0 F 1 d655_l1 = true := checkDesubChildren_cons_of d662_ok d655_l2_ok
private def d663 : DesubTree := (DR 0)
private theorem d663_ok : checkDesubTree certSigmaS10Tbl st_3192 (A0.setP 0 0) d663 = true := rfl
private def d655_l0 : List DesubTree := d663 :: d655_l1
private theorem d655_l0_ok : checkDesubChildren certSigmaS10Tbl st_3192 A0 0 F 0 d655_l0 = true := checkDesubChildren_cons_of d663_ok d655_l1_ok
private def d655 : DesubTree := BP 0 d655_l0
private theorem d655_ok : checkDesubTree certSigmaS10Tbl st_3192 A0 d655 = true := checkDesubTree_branchP_of rfl d655_l0_ok
private theorem st_3192_ok : ∃ st mv, certSigmaS10Tbl.get 3192 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3192) (mv := MD d655) rfl (checkSigmaMove_desub_of rfl d655_ok)

private def sl10 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3693 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3694 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 3193 sl10 = true := rfl

private def st_3194 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d664_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d664_tl_ok : checkDesubChildren certSigmaS10Tbl st_3194 A0 0 F 3 d664_tl = true := rfl
private def d665_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 754 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 756 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d665_tl_ok : checkDesubChildren certSigmaS10Tbl st_3194 (A0.setP 0 2) 1 T 5 d665_tl = true := rfl
private def d666 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 755 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d666_ok : checkDesubTree certSigmaS10Tbl st_3194 ((A0.setP 0 2).setS 1 4) d666 = true := rfl
private def d665_l4 : List DesubTree := d666 :: d665_tl
private theorem d665_l4_ok : checkDesubChildren certSigmaS10Tbl st_3194 (A0.setP 0 2) 1 T 4 d665_l4 = true := checkDesubChildren_cons_of d666_ok d665_tl_ok
private def d667 : DesubTree := (DG 3 0)
private theorem d667_ok : checkDesubTree certSigmaS10Tbl st_3194 ((A0.setP 0 2).setS 1 3) d667 = true := rfl
private def d665_l3 : List DesubTree := d667 :: d665_l4
private theorem d665_l3_ok : checkDesubChildren certSigmaS10Tbl st_3194 (A0.setP 0 2) 1 T 3 d665_l3 = true := checkDesubChildren_cons_of d667_ok d665_l4_ok
private def d668 : DesubTree := (DG 3 0)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl st_3194 ((A0.setP 0 2).setS 1 2) d668 = true := rfl
private def d665_l2 : List DesubTree := d668 :: d665_l3
private theorem d665_l2_ok : checkDesubChildren certSigmaS10Tbl st_3194 (A0.setP 0 2) 1 T 2 d665_l2 = true := checkDesubChildren_cons_of d668_ok d665_l3_ok
private def d669 : DesubTree := (DG 3 0)
private theorem d669_ok : checkDesubTree certSigmaS10Tbl st_3194 ((A0.setP 0 2).setS 1 1) d669 = true := rfl
private def d665_l1 : List DesubTree := d669 :: d665_l2
private theorem d665_l1_ok : checkDesubChildren certSigmaS10Tbl st_3194 (A0.setP 0 2) 1 T 1 d665_l1 = true := checkDesubChildren_cons_of d669_ok d665_l2_ok
private def d670 : DesubTree := (DG 3 0)
private theorem d670_ok : checkDesubTree certSigmaS10Tbl st_3194 ((A0.setP 0 2).setS 1 0) d670 = true := rfl
private def d665_l0 : List DesubTree := d670 :: d665_l1
private theorem d665_l0_ok : checkDesubChildren certSigmaS10Tbl st_3194 (A0.setP 0 2) 1 T 0 d665_l0 = true := checkDesubChildren_cons_of d670_ok d665_l1_ok
private def d665 : DesubTree := BS 1 d665_l0
private theorem d665_ok : checkDesubTree certSigmaS10Tbl st_3194 (A0.setP 0 2) d665 = true := checkDesubTree_branchS_of rfl d665_l0_ok
private def d664_l2 : List DesubTree := d665 :: d664_tl
private theorem d664_l2_ok : checkDesubChildren certSigmaS10Tbl st_3194 A0 0 F 2 d664_l2 = true := checkDesubChildren_cons_of d665_ok d664_tl_ok
private def d671 : DesubTree := (DR 0)
private theorem d671_ok : checkDesubTree certSigmaS10Tbl st_3194 (A0.setP 0 1) d671 = true := rfl
private def d664_l1 : List DesubTree := d671 :: d664_l2
private theorem d664_l1_ok : checkDesubChildren certSigmaS10Tbl st_3194 A0 0 F 1 d664_l1 = true := checkDesubChildren_cons_of d671_ok d664_l2_ok
private def d672 : DesubTree := (DR 0)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl st_3194 (A0.setP 0 0) d672 = true := rfl
private def d664_l0 : List DesubTree := d672 :: d664_l1
private theorem d664_l0_ok : checkDesubChildren certSigmaS10Tbl st_3194 A0 0 F 0 d664_l0 = true := checkDesubChildren_cons_of d672_ok d664_l1_ok
private def d664 : DesubTree := BP 0 d664_l0
private theorem d664_ok : checkDesubTree certSigmaS10Tbl st_3194 A0 d664 = true := checkDesubTree_branchP_of rfl d664_l0_ok
private theorem st_3194_ok : ∃ st mv, certSigmaS10Tbl.get 3194 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3194) (mv := MD d664) rfl (checkSigmaMove_desub_of rfl d664_ok)

private def sl11 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3655 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3656 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 3195 sl11 = true := rfl

private def st_3196 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d673_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d673_tl_ok : checkDesubChildren certSigmaS10Tbl st_3196 A0 0 F 3 d673_tl = true := rfl
private def d674_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1419 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1425 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d674_tl_ok : checkDesubChildren certSigmaS10Tbl st_3196 (A0.setP 0 2) 1 T 5 d674_tl = true := rfl
private def d675 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1413 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1422 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d675_ok : checkDesubTree certSigmaS10Tbl st_3196 ((A0.setP 0 2).setS 1 4) d675 = true := rfl
private def d674_l4 : List DesubTree := d675 :: d674_tl
private theorem d674_l4_ok : checkDesubChildren certSigmaS10Tbl st_3196 (A0.setP 0 2) 1 T 4 d674_l4 = true := checkDesubChildren_cons_of d675_ok d674_tl_ok
private def d676 : DesubTree := (DG 3 0)
private theorem d676_ok : checkDesubTree certSigmaS10Tbl st_3196 ((A0.setP 0 2).setS 1 3) d676 = true := rfl
private def d674_l3 : List DesubTree := d676 :: d674_l4
private theorem d674_l3_ok : checkDesubChildren certSigmaS10Tbl st_3196 (A0.setP 0 2) 1 T 3 d674_l3 = true := checkDesubChildren_cons_of d676_ok d674_l4_ok
private def d677 : DesubTree := (DG 3 0)
private theorem d677_ok : checkDesubTree certSigmaS10Tbl st_3196 ((A0.setP 0 2).setS 1 2) d677 = true := rfl
private def d674_l2 : List DesubTree := d677 :: d674_l3
private theorem d674_l2_ok : checkDesubChildren certSigmaS10Tbl st_3196 (A0.setP 0 2) 1 T 2 d674_l2 = true := checkDesubChildren_cons_of d677_ok d674_l3_ok
private def d678 : DesubTree := (DG 3 0)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl st_3196 ((A0.setP 0 2).setS 1 1) d678 = true := rfl
private def d674_l1 : List DesubTree := d678 :: d674_l2
private theorem d674_l1_ok : checkDesubChildren certSigmaS10Tbl st_3196 (A0.setP 0 2) 1 T 1 d674_l1 = true := checkDesubChildren_cons_of d678_ok d674_l2_ok
private def d679 : DesubTree := (DG 3 0)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl st_3196 ((A0.setP 0 2).setS 1 0) d679 = true := rfl
private def d674_l0 : List DesubTree := d679 :: d674_l1
private theorem d674_l0_ok : checkDesubChildren certSigmaS10Tbl st_3196 (A0.setP 0 2) 1 T 0 d674_l0 = true := checkDesubChildren_cons_of d679_ok d674_l1_ok
private def d674 : DesubTree := BS 1 d674_l0
private theorem d674_ok : checkDesubTree certSigmaS10Tbl st_3196 (A0.setP 0 2) d674 = true := checkDesubTree_branchS_of rfl d674_l0_ok
private def d673_l2 : List DesubTree := d674 :: d673_tl
private theorem d673_l2_ok : checkDesubChildren certSigmaS10Tbl st_3196 A0 0 F 2 d673_l2 = true := checkDesubChildren_cons_of d674_ok d673_tl_ok
private def d680 : DesubTree := (DR 0)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl st_3196 (A0.setP 0 1) d680 = true := rfl
private def d673_l1 : List DesubTree := d680 :: d673_l2
private theorem d673_l1_ok : checkDesubChildren certSigmaS10Tbl st_3196 A0 0 F 1 d673_l1 = true := checkDesubChildren_cons_of d680_ok d673_l2_ok
private def d681 : DesubTree := (DR 0)
private theorem d681_ok : checkDesubTree certSigmaS10Tbl st_3196 (A0.setP 0 0) d681 = true := rfl
private def d673_l0 : List DesubTree := d681 :: d673_l1
private theorem d673_l0_ok : checkDesubChildren certSigmaS10Tbl st_3196 A0 0 F 0 d673_l0 = true := checkDesubChildren_cons_of d681_ok d673_l1_ok
private def d673 : DesubTree := BP 0 d673_l0
private theorem d673_ok : checkDesubTree certSigmaS10Tbl st_3196 A0 d673 = true := checkDesubTree_branchP_of rfl d673_l0_ok
private theorem st_3196_ok : ∃ st mv, certSigmaS10Tbl.get 3196 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3196) (mv := MD d673) rfl (checkSigmaMove_desub_of rfl d673_ok)

private def sl12 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2347 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 3197 sl12 = true := rfl

private def st_3198 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d682_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d682_tl_ok : checkDesubChildren certSigmaS10Tbl st_3198 A0 0 F 3 d682_tl = true := rfl
private def d683_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1439 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d683_tl_ok : checkDesubChildren certSigmaS10Tbl st_3198 (A0.setP 0 2) 1 T 5 d683_tl = true := rfl
private def d684 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1434 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d684_ok : checkDesubTree certSigmaS10Tbl st_3198 ((A0.setP 0 2).setS 1 4) d684 = true := rfl
private def d683_l4 : List DesubTree := d684 :: d683_tl
private theorem d683_l4_ok : checkDesubChildren certSigmaS10Tbl st_3198 (A0.setP 0 2) 1 T 4 d683_l4 = true := checkDesubChildren_cons_of d684_ok d683_tl_ok
private def d685 : DesubTree := (DG 3 0)
private theorem d685_ok : checkDesubTree certSigmaS10Tbl st_3198 ((A0.setP 0 2).setS 1 3) d685 = true := rfl
private def d683_l3 : List DesubTree := d685 :: d683_l4
private theorem d683_l3_ok : checkDesubChildren certSigmaS10Tbl st_3198 (A0.setP 0 2) 1 T 3 d683_l3 = true := checkDesubChildren_cons_of d685_ok d683_l4_ok
private def d686 : DesubTree := (DG 3 0)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl st_3198 ((A0.setP 0 2).setS 1 2) d686 = true := rfl
private def d683_l2 : List DesubTree := d686 :: d683_l3
private theorem d683_l2_ok : checkDesubChildren certSigmaS10Tbl st_3198 (A0.setP 0 2) 1 T 2 d683_l2 = true := checkDesubChildren_cons_of d686_ok d683_l3_ok
private def d687 : DesubTree := (DG 3 0)
private theorem d687_ok : checkDesubTree certSigmaS10Tbl st_3198 ((A0.setP 0 2).setS 1 1) d687 = true := rfl
private def d683_l1 : List DesubTree := d687 :: d683_l2
private theorem d683_l1_ok : checkDesubChildren certSigmaS10Tbl st_3198 (A0.setP 0 2) 1 T 1 d683_l1 = true := checkDesubChildren_cons_of d687_ok d683_l2_ok
private def d688 : DesubTree := (DG 3 0)
private theorem d688_ok : checkDesubTree certSigmaS10Tbl st_3198 ((A0.setP 0 2).setS 1 0) d688 = true := rfl
private def d683_l0 : List DesubTree := d688 :: d683_l1
private theorem d683_l0_ok : checkDesubChildren certSigmaS10Tbl st_3198 (A0.setP 0 2) 1 T 0 d683_l0 = true := checkDesubChildren_cons_of d688_ok d683_l1_ok
private def d683 : DesubTree := BS 1 d683_l0
private theorem d683_ok : checkDesubTree certSigmaS10Tbl st_3198 (A0.setP 0 2) d683 = true := checkDesubTree_branchS_of rfl d683_l0_ok
private def d682_l2 : List DesubTree := d683 :: d682_tl
private theorem d682_l2_ok : checkDesubChildren certSigmaS10Tbl st_3198 A0 0 F 2 d682_l2 = true := checkDesubChildren_cons_of d683_ok d682_tl_ok
private def d689 : DesubTree := (DR 0)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl st_3198 (A0.setP 0 1) d689 = true := rfl
private def d682_l1 : List DesubTree := d689 :: d682_l2
private theorem d682_l1_ok : checkDesubChildren certSigmaS10Tbl st_3198 A0 0 F 1 d682_l1 = true := checkDesubChildren_cons_of d689_ok d682_l2_ok
private def d690 : DesubTree := (DR 0)
private theorem d690_ok : checkDesubTree certSigmaS10Tbl st_3198 (A0.setP 0 0) d690 = true := rfl
private def d682_l0 : List DesubTree := d690 :: d682_l1
private theorem d682_l0_ok : checkDesubChildren certSigmaS10Tbl st_3198 A0 0 F 0 d682_l0 = true := checkDesubChildren_cons_of d690_ok d682_l1_ok
private def d682 : DesubTree := BP 0 d682_l0
private theorem d682_ok : checkDesubTree certSigmaS10Tbl st_3198 A0 d682 = true := checkDesubTree_branchP_of rfl d682_l0_ok
private theorem st_3198_ok : ∃ st mv, certSigmaS10Tbl.get 3198 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3198) (mv := MD d682) rfl (checkSigmaMove_desub_of rfl d682_ok)

private def sl13 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3697 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3698 0 0 0 0 [0,2,1,4,3])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3699 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2342 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 3199 sl13 = true := rfl

private def st_3201 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d691_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d691_tl_ok : checkDesubChildren certSigmaS10Tbl st_3201 A0 0 T 8 d691_tl = true := rfl
private def d692_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d692_tl_ok : checkDesubChildren certSigmaS10Tbl st_3201 (A0.setS 0 7) 1 F 3 d692_tl = true := rfl
private def d693_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DL 7),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DN (SW 757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d693_tl_ok : checkDesubChildren certSigmaS10Tbl st_3201 ((A0.setS 0 7).setP 1 2) 2 T 0 d693_tl = true := rfl
private def d693 : DesubTree := BS 2 d693_tl
private theorem d693_ok : checkDesubTree certSigmaS10Tbl st_3201 ((A0.setS 0 7).setP 1 2) d693 = true := checkDesubTree_branchS_of rfl d693_tl_ok
private def d692_l2 : List DesubTree := d693 :: d692_tl
private theorem d692_l2_ok : checkDesubChildren certSigmaS10Tbl st_3201 (A0.setS 0 7) 1 F 2 d692_l2 = true := checkDesubChildren_cons_of d693_ok d692_tl_ok
private def d694 : DesubTree := (DG 2 1)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl st_3201 ((A0.setS 0 7).setP 1 1) d694 = true := rfl
private def d692_l1 : List DesubTree := d694 :: d692_l2
private theorem d692_l1_ok : checkDesubChildren certSigmaS10Tbl st_3201 (A0.setS 0 7) 1 F 1 d692_l1 = true := checkDesubChildren_cons_of d694_ok d692_l2_ok
private def d695 : DesubTree := (DG 2 1)
private theorem d695_ok : checkDesubTree certSigmaS10Tbl st_3201 ((A0.setS 0 7).setP 1 0) d695 = true := rfl
private def d692_l0 : List DesubTree := d695 :: d692_l1
private theorem d692_l0_ok : checkDesubChildren certSigmaS10Tbl st_3201 (A0.setS 0 7) 1 F 0 d692_l0 = true := checkDesubChildren_cons_of d695_ok d692_l1_ok
private def d692 : DesubTree := BP 1 d692_l0
private theorem d692_ok : checkDesubTree certSigmaS10Tbl st_3201 (A0.setS 0 7) d692 = true := checkDesubTree_branchP_of rfl d692_l0_ok
private def d691_l7 : List DesubTree := d692 :: d691_tl
private theorem d691_l7_ok : checkDesubChildren certSigmaS10Tbl st_3201 A0 0 T 7 d691_l7 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d696 : DesubTree := (DL 0)
private theorem d696_ok : checkDesubTree certSigmaS10Tbl st_3201 (A0.setS 0 6) d696 = true := rfl
private def d691_l6 : List DesubTree := d696 :: d691_l7
private theorem d691_l6_ok : checkDesubChildren certSigmaS10Tbl st_3201 A0 0 T 6 d691_l6 = true := checkDesubChildren_cons_of d696_ok d691_l7_ok
private def d697 : DesubTree := (DL 0)
private theorem d697_ok : checkDesubTree certSigmaS10Tbl st_3201 (A0.setS 0 5) d697 = true := rfl
private def d691_l5 : List DesubTree := d697 :: d691_l6
private theorem d691_l5_ok : checkDesubChildren certSigmaS10Tbl st_3201 A0 0 T 5 d691_l5 = true := checkDesubChildren_cons_of d697_ok d691_l6_ok
private def d698 : DesubTree := (DL 0)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl st_3201 (A0.setS 0 4) d698 = true := rfl
private def d691_l4 : List DesubTree := d698 :: d691_l5
private theorem d691_l4_ok : checkDesubChildren certSigmaS10Tbl st_3201 A0 0 T 4 d691_l4 = true := checkDesubChildren_cons_of d698_ok d691_l5_ok
private def d699 : DesubTree := (DL 0)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl st_3201 (A0.setS 0 3) d699 = true := rfl
private def d691_l3 : List DesubTree := d699 :: d691_l4
private theorem d691_l3_ok : checkDesubChildren certSigmaS10Tbl st_3201 A0 0 T 3 d691_l3 = true := checkDesubChildren_cons_of d699_ok d691_l4_ok
private def d700 : DesubTree := (DL 0)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl st_3201 (A0.setS 0 2) d700 = true := rfl
private def d691_l2 : List DesubTree := d700 :: d691_l3
private theorem d691_l2_ok : checkDesubChildren certSigmaS10Tbl st_3201 A0 0 T 2 d691_l2 = true := checkDesubChildren_cons_of d700_ok d691_l3_ok
private def d701 : DesubTree := (DL 0)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl st_3201 (A0.setS 0 1) d701 = true := rfl
private def d691_l1 : List DesubTree := d701 :: d691_l2
private theorem d691_l1_ok : checkDesubChildren certSigmaS10Tbl st_3201 A0 0 T 1 d691_l1 = true := checkDesubChildren_cons_of d701_ok d691_l2_ok
private def d702 : DesubTree := (DL 0)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl st_3201 (A0.setS 0 0) d702 = true := rfl
private def d691_l0 : List DesubTree := d702 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS10Tbl st_3201 A0 0 T 0 d691_l0 = true := checkDesubChildren_cons_of d702_ok d691_l1_ok
private def d691 : DesubTree := BS 0 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS10Tbl st_3201 A0 d691 = true := checkDesubTree_branchS_of rfl d691_l0_ok
private theorem st_3201_ok : ∃ st mv, certSigmaS10Tbl.get 3201 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3201) (mv := MD d691) rfl (checkSigmaMove_desub_of rfl d691_ok)

private def st_3202 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d703_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DN (SW 758 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d703_tl_ok : checkDesubChildren certSigmaS10Tbl st_3202 A0 0 T 0 d703_tl = true := rfl
private def d703 : DesubTree := BS 0 d703_tl
private theorem d703_ok : checkDesubTree certSigmaS10Tbl st_3202 A0 d703 = true := checkDesubTree_branchS_of rfl d703_tl_ok
private theorem st_3202_ok : ∃ st mv, certSigmaS10Tbl.get 3202 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3202) (mv := MD d703) rfl (checkSigmaMove_desub_of rfl d703_ok)

private def st_3203 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d704_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DN (SW 759 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d704_tl_ok : checkDesubChildren certSigmaS10Tbl st_3203 A0 0 T 0 d704_tl = true := rfl
private def d704 : DesubTree := BS 0 d704_tl
private theorem d704_ok : checkDesubTree certSigmaS10Tbl st_3203 A0 d704 = true := checkDesubTree_branchS_of rfl d704_tl_ok
private theorem st_3203_ok : ∃ st mv, certSigmaS10Tbl.get 3203 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3203) (mv := MD d704) rfl (checkSigmaMove_desub_of rfl d704_ok)

private def st_3204 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d705_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DN (SW 760 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d705_tl_ok : checkDesubChildren certSigmaS10Tbl st_3204 A0 0 T 0 d705_tl = true := rfl
private def d705 : DesubTree := BS 0 d705_tl
private theorem d705_ok : checkDesubTree certSigmaS10Tbl st_3204 A0 d705 = true := checkDesubTree_branchS_of rfl d705_tl_ok
private theorem st_3204_ok : ∃ st mv, certSigmaS10Tbl.get 3204 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3204) (mv := MD d705) rfl (checkSigmaMove_desub_of rfl d705_ok)

private def st_3205 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d706_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d706_tl_ok : checkDesubChildren certSigmaS10Tbl st_3205 A0 0 F 3 d706_tl = true := rfl
private def d707_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d707_tl_ok : checkDesubChildren certSigmaS10Tbl st_3205 (A0.setP 0 2) 1 T 8 d707_tl = true := rfl
private def d708_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d708_tl_ok : checkDesubChildren certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 7) 2 F 3 d708_tl = true := rfl
private def d709_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3659 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 3661 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d709_tl_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d709_tl = true := rfl
private def d710 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 884 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DG 3 0),(DN (SW 3658 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d710_ok : checkDesubTree certSigmaS10Tbl st_3205 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d710 = true := rfl
private def d709_l4 : List DesubTree := d710 :: d709_tl
private theorem d709_l4_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d709_l4 = true := checkDesubChildren_cons_of d710_ok d709_tl_ok
private def d711 : DesubTree := (DL 0)
private theorem d711_ok : checkDesubTree certSigmaS10Tbl st_3205 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d711 = true := rfl
private def d709_l3 : List DesubTree := d711 :: d709_l4
private theorem d709_l3_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d709_l3 = true := checkDesubChildren_cons_of d711_ok d709_l4_ok
private def d712 : DesubTree := (DL 0)
private theorem d712_ok : checkDesubTree certSigmaS10Tbl st_3205 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d712 = true := rfl
private def d709_l2 : List DesubTree := d712 :: d709_l3
private theorem d709_l2_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d709_l2 = true := checkDesubChildren_cons_of d712_ok d709_l3_ok
private def d713 : DesubTree := (DL 0)
private theorem d713_ok : checkDesubTree certSigmaS10Tbl st_3205 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d713 = true := rfl
private def d709_l1 : List DesubTree := d713 :: d709_l2
private theorem d709_l1_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d709_l1 = true := checkDesubChildren_cons_of d713_ok d709_l2_ok
private def d714 : DesubTree := (DL 0)
private theorem d714_ok : checkDesubTree certSigmaS10Tbl st_3205 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d714 = true := rfl
private def d709_l0 : List DesubTree := d714 :: d709_l1
private theorem d709_l0_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d709_l0 = true := checkDesubChildren_cons_of d714_ok d709_l1_ok
private def d709 : DesubTree := BS 0 d709_l0
private theorem d709_ok : checkDesubTree certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 7).setP 2 2) d709 = true := checkDesubTree_branchS_of rfl d709_l0_ok
private def d708_l2 : List DesubTree := d709 :: d708_tl
private theorem d708_l2_ok : checkDesubChildren certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 7) 2 F 2 d708_l2 = true := checkDesubChildren_cons_of d709_ok d708_tl_ok
private def d715 : DesubTree := (DG 6 1)
private theorem d715_ok : checkDesubTree certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 7).setP 2 1) d715 = true := rfl
private def d708_l1 : List DesubTree := d715 :: d708_l2
private theorem d708_l1_ok : checkDesubChildren certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 7) 2 F 1 d708_l1 = true := checkDesubChildren_cons_of d715_ok d708_l2_ok
private def d716 : DesubTree := (DG 6 1)
private theorem d716_ok : checkDesubTree certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 7).setP 2 0) d716 = true := rfl
private def d708_l0 : List DesubTree := d716 :: d708_l1
private theorem d708_l0_ok : checkDesubChildren certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 7) 2 F 0 d708_l0 = true := checkDesubChildren_cons_of d716_ok d708_l1_ok
private def d708 : DesubTree := BP 2 d708_l0
private theorem d708_ok : checkDesubTree certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 7) d708 = true := checkDesubTree_branchP_of rfl d708_l0_ok
private def d707_l7 : List DesubTree := d708 :: d707_tl
private theorem d707_l7_ok : checkDesubChildren certSigmaS10Tbl st_3205 (A0.setP 0 2) 1 T 7 d707_l7 = true := checkDesubChildren_cons_of d708_ok d707_tl_ok
private def d717 : DesubTree := (DG 2 0)
private theorem d717_ok : checkDesubTree certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 6) d717 = true := rfl
private def d707_l6 : List DesubTree := d717 :: d707_l7
private theorem d707_l6_ok : checkDesubChildren certSigmaS10Tbl st_3205 (A0.setP 0 2) 1 T 6 d707_l6 = true := checkDesubChildren_cons_of d717_ok d707_l7_ok
private def d718 : DesubTree := (DG 2 0)
private theorem d718_ok : checkDesubTree certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 5) d718 = true := rfl
private def d707_l5 : List DesubTree := d718 :: d707_l6
private theorem d707_l5_ok : checkDesubChildren certSigmaS10Tbl st_3205 (A0.setP 0 2) 1 T 5 d707_l5 = true := checkDesubChildren_cons_of d718_ok d707_l6_ok
private def d719_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d719_tl_ok : checkDesubChildren certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 4) 2 F 3 d719_tl = true := rfl
private def d720_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 900 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 3660 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d720_tl_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d720_tl = true := rfl
private def d721 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DN (SW 3657 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d721_ok : checkDesubTree certSigmaS10Tbl st_3205 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d721 = true := rfl
private def d720_l4 : List DesubTree := d721 :: d720_tl
private theorem d720_l4_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d720_l4 = true := checkDesubChildren_cons_of d721_ok d720_tl_ok
private def d722 : DesubTree := (DL 0)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl st_3205 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d722 = true := rfl
private def d720_l3 : List DesubTree := d722 :: d720_l4
private theorem d720_l3_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d720_l3 = true := checkDesubChildren_cons_of d722_ok d720_l4_ok
private def d723 : DesubTree := (DL 0)
private theorem d723_ok : checkDesubTree certSigmaS10Tbl st_3205 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d723 = true := rfl
private def d720_l2 : List DesubTree := d723 :: d720_l3
private theorem d720_l2_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d720_l2 = true := checkDesubChildren_cons_of d723_ok d720_l3_ok
private def d724 : DesubTree := (DL 0)
private theorem d724_ok : checkDesubTree certSigmaS10Tbl st_3205 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d724 = true := rfl
private def d720_l1 : List DesubTree := d724 :: d720_l2
private theorem d720_l1_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d720_l1 = true := checkDesubChildren_cons_of d724_ok d720_l2_ok
private def d725 : DesubTree := (DL 0)
private theorem d725_ok : checkDesubTree certSigmaS10Tbl st_3205 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d725 = true := rfl
private def d720_l0 : List DesubTree := d725 :: d720_l1
private theorem d720_l0_ok : checkDesubChildren certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d720_l0 = true := checkDesubChildren_cons_of d725_ok d720_l1_ok
private def d720 : DesubTree := BS 0 d720_l0
private theorem d720_ok : checkDesubTree certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 4).setP 2 2) d720 = true := checkDesubTree_branchS_of rfl d720_l0_ok
private def d719_l2 : List DesubTree := d720 :: d719_tl
private theorem d719_l2_ok : checkDesubChildren certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 4) 2 F 2 d719_l2 = true := checkDesubChildren_cons_of d720_ok d719_tl_ok
private def d726 : DesubTree := (DG 6 1)
private theorem d726_ok : checkDesubTree certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 4).setP 2 1) d726 = true := rfl
private def d719_l1 : List DesubTree := d726 :: d719_l2
private theorem d719_l1_ok : checkDesubChildren certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 4) 2 F 1 d719_l1 = true := checkDesubChildren_cons_of d726_ok d719_l2_ok
private def d727 : DesubTree := (DG 6 1)
private theorem d727_ok : checkDesubTree certSigmaS10Tbl st_3205 (((A0.setP 0 2).setS 1 4).setP 2 0) d727 = true := rfl
private def d719_l0 : List DesubTree := d727 :: d719_l1
private theorem d719_l0_ok : checkDesubChildren certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 4) 2 F 0 d719_l0 = true := checkDesubChildren_cons_of d727_ok d719_l1_ok
private def d719 : DesubTree := BP 2 d719_l0
private theorem d719_ok : checkDesubTree certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 4) d719 = true := checkDesubTree_branchP_of rfl d719_l0_ok
private def d707_l4 : List DesubTree := d719 :: d707_l5
private theorem d707_l4_ok : checkDesubChildren certSigmaS10Tbl st_3205 (A0.setP 0 2) 1 T 4 d707_l4 = true := checkDesubChildren_cons_of d719_ok d707_l5_ok
private def d728 : DesubTree := (DG 2 0)
private theorem d728_ok : checkDesubTree certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 3) d728 = true := rfl
private def d707_l3 : List DesubTree := d728 :: d707_l4
private theorem d707_l3_ok : checkDesubChildren certSigmaS10Tbl st_3205 (A0.setP 0 2) 1 T 3 d707_l3 = true := checkDesubChildren_cons_of d728_ok d707_l4_ok
private def d729 : DesubTree := (DG 2 0)
private theorem d729_ok : checkDesubTree certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 2) d729 = true := rfl
private def d707_l2 : List DesubTree := d729 :: d707_l3
private theorem d707_l2_ok : checkDesubChildren certSigmaS10Tbl st_3205 (A0.setP 0 2) 1 T 2 d707_l2 = true := checkDesubChildren_cons_of d729_ok d707_l3_ok
private def d730 : DesubTree := (DG 2 0)
private theorem d730_ok : checkDesubTree certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 1) d730 = true := rfl
private def d707_l1 : List DesubTree := d730 :: d707_l2
private theorem d707_l1_ok : checkDesubChildren certSigmaS10Tbl st_3205 (A0.setP 0 2) 1 T 1 d707_l1 = true := checkDesubChildren_cons_of d730_ok d707_l2_ok
private def d731 : DesubTree := (DG 2 0)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl st_3205 ((A0.setP 0 2).setS 1 0) d731 = true := rfl
private def d707_l0 : List DesubTree := d731 :: d707_l1
private theorem d707_l0_ok : checkDesubChildren certSigmaS10Tbl st_3205 (A0.setP 0 2) 1 T 0 d707_l0 = true := checkDesubChildren_cons_of d731_ok d707_l1_ok
private def d707 : DesubTree := BS 1 d707_l0
private theorem d707_ok : checkDesubTree certSigmaS10Tbl st_3205 (A0.setP 0 2) d707 = true := checkDesubTree_branchS_of rfl d707_l0_ok
private def d706_l2 : List DesubTree := d707 :: d706_tl
private theorem d706_l2_ok : checkDesubChildren certSigmaS10Tbl st_3205 A0 0 F 2 d706_l2 = true := checkDesubChildren_cons_of d707_ok d706_tl_ok
private def d732 : DesubTree := (DR 0)
private theorem d732_ok : checkDesubTree certSigmaS10Tbl st_3205 (A0.setP 0 1) d732 = true := rfl
private def d706_l1 : List DesubTree := d732 :: d706_l2
private theorem d706_l1_ok : checkDesubChildren certSigmaS10Tbl st_3205 A0 0 F 1 d706_l1 = true := checkDesubChildren_cons_of d732_ok d706_l2_ok
private def d733 : DesubTree := (DR 0)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl st_3205 (A0.setP 0 0) d733 = true := rfl
private def d706_l0 : List DesubTree := d733 :: d706_l1
private theorem d706_l0_ok : checkDesubChildren certSigmaS10Tbl st_3205 A0 0 F 0 d706_l0 = true := checkDesubChildren_cons_of d733_ok d706_l1_ok
private def d706 : DesubTree := BP 0 d706_l0
private theorem d706_ok : checkDesubTree certSigmaS10Tbl st_3205 A0 d706 = true := checkDesubTree_branchP_of rfl d706_l0_ok
private theorem st_3205_ok : ∃ st mv, certSigmaS10Tbl.get 3205 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3205) (mv := MD d706) rfl (checkSigmaMove_desub_of rfl d706_ok)

private def st_3206 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d734_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d734_tl_ok : checkDesubChildren certSigmaS10Tbl st_3206 A0 0 F 3 d734_tl = true := rfl
private def d735_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1311 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1317 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d735_tl_ok : checkDesubChildren certSigmaS10Tbl st_3206 (A0.setP 0 2) 1 T 5 d735_tl = true := rfl
private def d736 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1305 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1314 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d736_ok : checkDesubTree certSigmaS10Tbl st_3206 ((A0.setP 0 2).setS 1 4) d736 = true := rfl
private def d735_l4 : List DesubTree := d736 :: d735_tl
private theorem d735_l4_ok : checkDesubChildren certSigmaS10Tbl st_3206 (A0.setP 0 2) 1 T 4 d735_l4 = true := checkDesubChildren_cons_of d736_ok d735_tl_ok
private def d737 : DesubTree := (DG 3 0)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl st_3206 ((A0.setP 0 2).setS 1 3) d737 = true := rfl
private def d735_l3 : List DesubTree := d737 :: d735_l4
private theorem d735_l3_ok : checkDesubChildren certSigmaS10Tbl st_3206 (A0.setP 0 2) 1 T 3 d735_l3 = true := checkDesubChildren_cons_of d737_ok d735_l4_ok
private def d738 : DesubTree := (DG 3 0)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl st_3206 ((A0.setP 0 2).setS 1 2) d738 = true := rfl
private def d735_l2 : List DesubTree := d738 :: d735_l3
private theorem d735_l2_ok : checkDesubChildren certSigmaS10Tbl st_3206 (A0.setP 0 2) 1 T 2 d735_l2 = true := checkDesubChildren_cons_of d738_ok d735_l3_ok
private def d739 : DesubTree := (DG 3 0)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl st_3206 ((A0.setP 0 2).setS 1 1) d739 = true := rfl
private def d735_l1 : List DesubTree := d739 :: d735_l2
private theorem d735_l1_ok : checkDesubChildren certSigmaS10Tbl st_3206 (A0.setP 0 2) 1 T 1 d735_l1 = true := checkDesubChildren_cons_of d739_ok d735_l2_ok
private def d740 : DesubTree := (DG 3 0)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl st_3206 ((A0.setP 0 2).setS 1 0) d740 = true := rfl
private def d735_l0 : List DesubTree := d740 :: d735_l1
private theorem d735_l0_ok : checkDesubChildren certSigmaS10Tbl st_3206 (A0.setP 0 2) 1 T 0 d735_l0 = true := checkDesubChildren_cons_of d740_ok d735_l1_ok
private def d735 : DesubTree := BS 1 d735_l0
private theorem d735_ok : checkDesubTree certSigmaS10Tbl st_3206 (A0.setP 0 2) d735 = true := checkDesubTree_branchS_of rfl d735_l0_ok
private def d734_l2 : List DesubTree := d735 :: d734_tl
private theorem d734_l2_ok : checkDesubChildren certSigmaS10Tbl st_3206 A0 0 F 2 d734_l2 = true := checkDesubChildren_cons_of d735_ok d734_tl_ok
private def d741 : DesubTree := (DR 0)
private theorem d741_ok : checkDesubTree certSigmaS10Tbl st_3206 (A0.setP 0 1) d741 = true := rfl
private def d734_l1 : List DesubTree := d741 :: d734_l2
private theorem d734_l1_ok : checkDesubChildren certSigmaS10Tbl st_3206 A0 0 F 1 d734_l1 = true := checkDesubChildren_cons_of d741_ok d734_l2_ok
private def d742 : DesubTree := (DR 0)
private theorem d742_ok : checkDesubTree certSigmaS10Tbl st_3206 (A0.setP 0 0) d742 = true := rfl
private def d734_l0 : List DesubTree := d742 :: d734_l1
private theorem d734_l0_ok : checkDesubChildren certSigmaS10Tbl st_3206 A0 0 F 0 d734_l0 = true := checkDesubChildren_cons_of d742_ok d734_l1_ok
private def d734 : DesubTree := BP 0 d734_l0
private theorem d734_ok : checkDesubTree certSigmaS10Tbl st_3206 A0 d734 = true := checkDesubTree_branchP_of rfl d734_l0_ok
private theorem st_3206_ok : ∃ st mv, certSigmaS10Tbl.get 3206 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3206) (mv := MD d734) rfl (checkSigmaMove_desub_of rfl d734_ok)

private def st_3207 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d743_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d743_tl_ok : checkDesubChildren certSigmaS10Tbl st_3207 A0 0 F 3 d743_tl = true := rfl
private def d744_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3663 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d744_tl_ok : checkDesubChildren certSigmaS10Tbl st_3207 (A0.setP 0 2) 1 T 5 d744_tl = true := rfl
private def d745 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3662 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3664 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d745_ok : checkDesubTree certSigmaS10Tbl st_3207 ((A0.setP 0 2).setS 1 4) d745 = true := rfl
private def d744_l4 : List DesubTree := d745 :: d744_tl
private theorem d744_l4_ok : checkDesubChildren certSigmaS10Tbl st_3207 (A0.setP 0 2) 1 T 4 d744_l4 = true := checkDesubChildren_cons_of d745_ok d744_tl_ok
private def d746 : DesubTree := (DG 3 0)
private theorem d746_ok : checkDesubTree certSigmaS10Tbl st_3207 ((A0.setP 0 2).setS 1 3) d746 = true := rfl
private def d744_l3 : List DesubTree := d746 :: d744_l4
private theorem d744_l3_ok : checkDesubChildren certSigmaS10Tbl st_3207 (A0.setP 0 2) 1 T 3 d744_l3 = true := checkDesubChildren_cons_of d746_ok d744_l4_ok
private def d747 : DesubTree := (DG 3 0)
private theorem d747_ok : checkDesubTree certSigmaS10Tbl st_3207 ((A0.setP 0 2).setS 1 2) d747 = true := rfl
private def d744_l2 : List DesubTree := d747 :: d744_l3
private theorem d744_l2_ok : checkDesubChildren certSigmaS10Tbl st_3207 (A0.setP 0 2) 1 T 2 d744_l2 = true := checkDesubChildren_cons_of d747_ok d744_l3_ok
private def d748 : DesubTree := (DG 3 0)
private theorem d748_ok : checkDesubTree certSigmaS10Tbl st_3207 ((A0.setP 0 2).setS 1 1) d748 = true := rfl
private def d744_l1 : List DesubTree := d748 :: d744_l2
private theorem d744_l1_ok : checkDesubChildren certSigmaS10Tbl st_3207 (A0.setP 0 2) 1 T 1 d744_l1 = true := checkDesubChildren_cons_of d748_ok d744_l2_ok
private def d749 : DesubTree := (DG 3 0)
private theorem d749_ok : checkDesubTree certSigmaS10Tbl st_3207 ((A0.setP 0 2).setS 1 0) d749 = true := rfl
private def d744_l0 : List DesubTree := d749 :: d744_l1
private theorem d744_l0_ok : checkDesubChildren certSigmaS10Tbl st_3207 (A0.setP 0 2) 1 T 0 d744_l0 = true := checkDesubChildren_cons_of d749_ok d744_l1_ok
private def d744 : DesubTree := BS 1 d744_l0
private theorem d744_ok : checkDesubTree certSigmaS10Tbl st_3207 (A0.setP 0 2) d744 = true := checkDesubTree_branchS_of rfl d744_l0_ok
private def d743_l2 : List DesubTree := d744 :: d743_tl
private theorem d743_l2_ok : checkDesubChildren certSigmaS10Tbl st_3207 A0 0 F 2 d743_l2 = true := checkDesubChildren_cons_of d744_ok d743_tl_ok
private def d750 : DesubTree := (DR 0)
private theorem d750_ok : checkDesubTree certSigmaS10Tbl st_3207 (A0.setP 0 1) d750 = true := rfl
private def d743_l1 : List DesubTree := d750 :: d743_l2
private theorem d743_l1_ok : checkDesubChildren certSigmaS10Tbl st_3207 A0 0 F 1 d743_l1 = true := checkDesubChildren_cons_of d750_ok d743_l2_ok
private def d751 : DesubTree := (DR 0)
private theorem d751_ok : checkDesubTree certSigmaS10Tbl st_3207 (A0.setP 0 0) d751 = true := rfl
private def d743_l0 : List DesubTree := d751 :: d743_l1
private theorem d743_l0_ok : checkDesubChildren certSigmaS10Tbl st_3207 A0 0 F 0 d743_l0 = true := checkDesubChildren_cons_of d751_ok d743_l1_ok
private def d743 : DesubTree := BP 0 d743_l0
private theorem d743_ok : checkDesubTree certSigmaS10Tbl st_3207 A0 d743 = true := checkDesubTree_branchP_of rfl d743_l0_ok
private theorem st_3207_ok : ∃ st mv, certSigmaS10Tbl.get 3207 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3207) (mv := MD d743) rfl (checkSigmaMove_desub_of rfl d743_ok)

private def st_3208 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d752_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d752_tl_ok : checkDesubChildren certSigmaS10Tbl st_3208 A0 0 F 3 d752_tl = true := rfl
private def d753_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3673 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 3674 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d753_tl_ok : checkDesubChildren certSigmaS10Tbl st_3208 (A0.setP 0 2) 0 T 5 d753_tl = true := rfl
private def d754 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3671 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 3672 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d754_ok : checkDesubTree certSigmaS10Tbl st_3208 ((A0.setP 0 2).setS 0 4) d754 = true := rfl
private def d753_l4 : List DesubTree := d754 :: d753_tl
private theorem d753_l4_ok : checkDesubChildren certSigmaS10Tbl st_3208 (A0.setP 0 2) 0 T 4 d753_l4 = true := checkDesubChildren_cons_of d754_ok d753_tl_ok
private def d755 : DesubTree := (DL 0)
private theorem d755_ok : checkDesubTree certSigmaS10Tbl st_3208 ((A0.setP 0 2).setS 0 3) d755 = true := rfl
private def d753_l3 : List DesubTree := d755 :: d753_l4
private theorem d753_l3_ok : checkDesubChildren certSigmaS10Tbl st_3208 (A0.setP 0 2) 0 T 3 d753_l3 = true := checkDesubChildren_cons_of d755_ok d753_l4_ok
private def d756 : DesubTree := (DL 0)
private theorem d756_ok : checkDesubTree certSigmaS10Tbl st_3208 ((A0.setP 0 2).setS 0 2) d756 = true := rfl
private def d753_l2 : List DesubTree := d756 :: d753_l3
private theorem d753_l2_ok : checkDesubChildren certSigmaS10Tbl st_3208 (A0.setP 0 2) 0 T 2 d753_l2 = true := checkDesubChildren_cons_of d756_ok d753_l3_ok
private def d757 : DesubTree := (DL 0)
private theorem d757_ok : checkDesubTree certSigmaS10Tbl st_3208 ((A0.setP 0 2).setS 0 1) d757 = true := rfl
private def d753_l1 : List DesubTree := d757 :: d753_l2
private theorem d753_l1_ok : checkDesubChildren certSigmaS10Tbl st_3208 (A0.setP 0 2) 0 T 1 d753_l1 = true := checkDesubChildren_cons_of d757_ok d753_l2_ok
private def d758 : DesubTree := (DL 0)
private theorem d758_ok : checkDesubTree certSigmaS10Tbl st_3208 ((A0.setP 0 2).setS 0 0) d758 = true := rfl
private def d753_l0 : List DesubTree := d758 :: d753_l1
private theorem d753_l0_ok : checkDesubChildren certSigmaS10Tbl st_3208 (A0.setP 0 2) 0 T 0 d753_l0 = true := checkDesubChildren_cons_of d758_ok d753_l1_ok
private def d753 : DesubTree := BS 0 d753_l0
private theorem d753_ok : checkDesubTree certSigmaS10Tbl st_3208 (A0.setP 0 2) d753 = true := checkDesubTree_branchS_of rfl d753_l0_ok
private def d752_l2 : List DesubTree := d753 :: d752_tl
private theorem d752_l2_ok : checkDesubChildren certSigmaS10Tbl st_3208 A0 0 F 2 d752_l2 = true := checkDesubChildren_cons_of d753_ok d752_tl_ok
private def d759 : DesubTree := (DR 0)
private theorem d759_ok : checkDesubTree certSigmaS10Tbl st_3208 (A0.setP 0 1) d759 = true := rfl
private def d752_l1 : List DesubTree := d759 :: d752_l2
private theorem d752_l1_ok : checkDesubChildren certSigmaS10Tbl st_3208 A0 0 F 1 d752_l1 = true := checkDesubChildren_cons_of d759_ok d752_l2_ok
private def d760 : DesubTree := (DR 0)
private theorem d760_ok : checkDesubTree certSigmaS10Tbl st_3208 (A0.setP 0 0) d760 = true := rfl
private def d752_l0 : List DesubTree := d760 :: d752_l1
private theorem d752_l0_ok : checkDesubChildren certSigmaS10Tbl st_3208 A0 0 F 0 d752_l0 = true := checkDesubChildren_cons_of d760_ok d752_l1_ok
private def d752 : DesubTree := BP 0 d752_l0
private theorem d752_ok : checkDesubTree certSigmaS10Tbl st_3208 A0 d752 = true := checkDesubTree_branchP_of rfl d752_l0_ok
private theorem st_3208_ok : ∃ st mv, certSigmaS10Tbl.get 3208 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3208) (mv := MD d752) rfl (checkSigmaMove_desub_of rfl d752_ok)

private def sl14 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3675 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 2341 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 3209 sl14 = true := rfl

private def st_3210 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d761_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d761_tl_ok : checkDesubChildren certSigmaS10Tbl st_3210 A0 0 F 3 d761_tl = true := rfl
private def d762_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3678 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3680 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d762_tl_ok : checkDesubChildren certSigmaS10Tbl st_3210 (A0.setP 0 2) 1 T 5 d762_tl = true := rfl
private def d763 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3677 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3679 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d763_ok : checkDesubTree certSigmaS10Tbl st_3210 ((A0.setP 0 2).setS 1 4) d763 = true := rfl
private def d762_l4 : List DesubTree := d763 :: d762_tl
private theorem d762_l4_ok : checkDesubChildren certSigmaS10Tbl st_3210 (A0.setP 0 2) 1 T 4 d762_l4 = true := checkDesubChildren_cons_of d763_ok d762_tl_ok
private def d764 : DesubTree := (DG 3 0)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl st_3210 ((A0.setP 0 2).setS 1 3) d764 = true := rfl
private def d762_l3 : List DesubTree := d764 :: d762_l4
private theorem d762_l3_ok : checkDesubChildren certSigmaS10Tbl st_3210 (A0.setP 0 2) 1 T 3 d762_l3 = true := checkDesubChildren_cons_of d764_ok d762_l4_ok
private def d765 : DesubTree := (DG 3 0)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl st_3210 ((A0.setP 0 2).setS 1 2) d765 = true := rfl
private def d762_l2 : List DesubTree := d765 :: d762_l3
private theorem d762_l2_ok : checkDesubChildren certSigmaS10Tbl st_3210 (A0.setP 0 2) 1 T 2 d762_l2 = true := checkDesubChildren_cons_of d765_ok d762_l3_ok
private def d766 : DesubTree := (DG 3 0)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl st_3210 ((A0.setP 0 2).setS 1 1) d766 = true := rfl
private def d762_l1 : List DesubTree := d766 :: d762_l2
private theorem d762_l1_ok : checkDesubChildren certSigmaS10Tbl st_3210 (A0.setP 0 2) 1 T 1 d762_l1 = true := checkDesubChildren_cons_of d766_ok d762_l2_ok
private def d767 : DesubTree := (DG 3 0)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl st_3210 ((A0.setP 0 2).setS 1 0) d767 = true := rfl
private def d762_l0 : List DesubTree := d767 :: d762_l1
private theorem d762_l0_ok : checkDesubChildren certSigmaS10Tbl st_3210 (A0.setP 0 2) 1 T 0 d762_l0 = true := checkDesubChildren_cons_of d767_ok d762_l1_ok
private def d762 : DesubTree := BS 1 d762_l0
private theorem d762_ok : checkDesubTree certSigmaS10Tbl st_3210 (A0.setP 0 2) d762 = true := checkDesubTree_branchS_of rfl d762_l0_ok
private def d761_l2 : List DesubTree := d762 :: d761_tl
private theorem d761_l2_ok : checkDesubChildren certSigmaS10Tbl st_3210 A0 0 F 2 d761_l2 = true := checkDesubChildren_cons_of d762_ok d761_tl_ok
private def d768 : DesubTree := (DR 0)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl st_3210 (A0.setP 0 1) d768 = true := rfl
private def d761_l1 : List DesubTree := d768 :: d761_l2
private theorem d761_l1_ok : checkDesubChildren certSigmaS10Tbl st_3210 A0 0 F 1 d761_l1 = true := checkDesubChildren_cons_of d768_ok d761_l2_ok
private def d769 : DesubTree := (DR 0)
private theorem d769_ok : checkDesubTree certSigmaS10Tbl st_3210 (A0.setP 0 0) d769 = true := rfl
private def d761_l0 : List DesubTree := d769 :: d761_l1
private theorem d761_l0_ok : checkDesubChildren certSigmaS10Tbl st_3210 A0 0 F 0 d761_l0 = true := checkDesubChildren_cons_of d769_ok d761_l1_ok
private def d761 : DesubTree := BP 0 d761_l0
private theorem d761_ok : checkDesubTree certSigmaS10Tbl st_3210 A0 d761 = true := checkDesubTree_branchP_of rfl d761_l0_ok
private theorem st_3210_ok : ∃ st mv, certSigmaS10Tbl.get 3210 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3210) (mv := MD d761) rfl (checkSigmaMove_desub_of rfl d761_ok)

private def sl15 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3681 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3682 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 3211 sl15 = true := rfl

private def st_3212 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,T]] [T] [])] 7)
private def d770_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d770_tl_ok : checkDesubChildren certSigmaS10Tbl st_3212 A0 0 T 7 d770_tl = true := rfl
private def d771_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d771_tl_ok : checkDesubChildren certSigmaS10Tbl st_3212 (A0.setS 0 6) 1 F 5 d771_tl = true := rfl
private def d772_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d772_tl_ok : checkDesubChildren certSigmaS10Tbl st_3212 ((A0.setS 0 6).setP 1 4) 2 T 0 d772_tl = true := rfl
private def d772 : DesubTree := BS 2 d772_tl
private theorem d772_ok : checkDesubTree certSigmaS10Tbl st_3212 ((A0.setS 0 6).setP 1 4) d772 = true := checkDesubTree_branchS_of rfl d772_tl_ok
private def d771_l4 : List DesubTree := d772 :: d771_tl
private theorem d771_l4_ok : checkDesubChildren certSigmaS10Tbl st_3212 (A0.setS 0 6) 1 F 4 d771_l4 = true := checkDesubChildren_cons_of d772_ok d771_tl_ok
private def d773 : DesubTree := (DG 2 1)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl st_3212 ((A0.setS 0 6).setP 1 3) d773 = true := rfl
private def d771_l3 : List DesubTree := d773 :: d771_l4
private theorem d771_l3_ok : checkDesubChildren certSigmaS10Tbl st_3212 (A0.setS 0 6) 1 F 3 d771_l3 = true := checkDesubChildren_cons_of d773_ok d771_l4_ok
private def d774 : DesubTree := (DG 2 1)
private theorem d774_ok : checkDesubTree certSigmaS10Tbl st_3212 ((A0.setS 0 6).setP 1 2) d774 = true := rfl
private def d771_l2 : List DesubTree := d774 :: d771_l3
private theorem d771_l2_ok : checkDesubChildren certSigmaS10Tbl st_3212 (A0.setS 0 6) 1 F 2 d771_l2 = true := checkDesubChildren_cons_of d774_ok d771_l3_ok
private def d775 : DesubTree := (DG 2 1)
private theorem d775_ok : checkDesubTree certSigmaS10Tbl st_3212 ((A0.setS 0 6).setP 1 1) d775 = true := rfl
private def d771_l1 : List DesubTree := d775 :: d771_l2
private theorem d771_l1_ok : checkDesubChildren certSigmaS10Tbl st_3212 (A0.setS 0 6) 1 F 1 d771_l1 = true := checkDesubChildren_cons_of d775_ok d771_l2_ok
private def d776 : DesubTree := (DG 2 1)
private theorem d776_ok : checkDesubTree certSigmaS10Tbl st_3212 ((A0.setS 0 6).setP 1 0) d776 = true := rfl
private def d771_l0 : List DesubTree := d776 :: d771_l1
private theorem d771_l0_ok : checkDesubChildren certSigmaS10Tbl st_3212 (A0.setS 0 6) 1 F 0 d771_l0 = true := checkDesubChildren_cons_of d776_ok d771_l1_ok
private def d771 : DesubTree := BP 1 d771_l0
private theorem d771_ok : checkDesubTree certSigmaS10Tbl st_3212 (A0.setS 0 6) d771 = true := checkDesubTree_branchP_of rfl d771_l0_ok
private def d770_l6 : List DesubTree := d771 :: d770_tl
private theorem d770_l6_ok : checkDesubChildren certSigmaS10Tbl st_3212 A0 0 T 6 d770_l6 = true := checkDesubChildren_cons_of d771_ok d770_tl_ok
private def d777 : DesubTree := (DL 0)
private theorem d777_ok : checkDesubTree certSigmaS10Tbl st_3212 (A0.setS 0 5) d777 = true := rfl
private def d770_l5 : List DesubTree := d777 :: d770_l6
private theorem d770_l5_ok : checkDesubChildren certSigmaS10Tbl st_3212 A0 0 T 5 d770_l5 = true := checkDesubChildren_cons_of d777_ok d770_l6_ok
private def d778 : DesubTree := (DL 0)
private theorem d778_ok : checkDesubTree certSigmaS10Tbl st_3212 (A0.setS 0 4) d778 = true := rfl
private def d770_l4 : List DesubTree := d778 :: d770_l5
private theorem d770_l4_ok : checkDesubChildren certSigmaS10Tbl st_3212 A0 0 T 4 d770_l4 = true := checkDesubChildren_cons_of d778_ok d770_l5_ok
private def d779 : DesubTree := (DL 0)
private theorem d779_ok : checkDesubTree certSigmaS10Tbl st_3212 (A0.setS 0 3) d779 = true := rfl
private def d770_l3 : List DesubTree := d779 :: d770_l4
private theorem d770_l3_ok : checkDesubChildren certSigmaS10Tbl st_3212 A0 0 T 3 d770_l3 = true := checkDesubChildren_cons_of d779_ok d770_l4_ok
private def d780 : DesubTree := (DL 0)
private theorem d780_ok : checkDesubTree certSigmaS10Tbl st_3212 (A0.setS 0 2) d780 = true := rfl
private def d770_l2 : List DesubTree := d780 :: d770_l3
private theorem d770_l2_ok : checkDesubChildren certSigmaS10Tbl st_3212 A0 0 T 2 d770_l2 = true := checkDesubChildren_cons_of d780_ok d770_l3_ok
private def d781 : DesubTree := (DL 0)
private theorem d781_ok : checkDesubTree certSigmaS10Tbl st_3212 (A0.setS 0 1) d781 = true := rfl
private def d770_l1 : List DesubTree := d781 :: d770_l2
private theorem d770_l1_ok : checkDesubChildren certSigmaS10Tbl st_3212 A0 0 T 1 d770_l1 = true := checkDesubChildren_cons_of d781_ok d770_l2_ok
private def d782 : DesubTree := (DL 0)
private theorem d782_ok : checkDesubTree certSigmaS10Tbl st_3212 (A0.setS 0 0) d782 = true := rfl
private def d770_l0 : List DesubTree := d782 :: d770_l1
private theorem d770_l0_ok : checkDesubChildren certSigmaS10Tbl st_3212 A0 0 T 0 d770_l0 = true := checkDesubChildren_cons_of d782_ok d770_l1_ok
private def d770 : DesubTree := BS 0 d770_l0
private theorem d770_ok : checkDesubTree certSigmaS10Tbl st_3212 A0 d770 = true := checkDesubTree_branchS_of rfl d770_l0_ok
private theorem st_3212_ok : ∃ st mv, certSigmaS10Tbl.get 3212 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3212) (mv := MD d770) rfl (checkSigmaMove_desub_of rfl d770_ok)

private def st_3213 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 3)
private def d783_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(DN (SW 3683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d783_tl_ok : checkDesubChildren certSigmaS10Tbl st_3213 A0 0 T 0 d783_tl = true := rfl
private def d783 : DesubTree := BS 0 d783_tl
private theorem d783_ok : checkDesubTree certSigmaS10Tbl st_3213 A0 d783 = true := checkDesubTree_branchS_of rfl d783_tl_ok
private theorem st_3213_ok : ∃ st mv, certSigmaS10Tbl.get 3213 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3213) (mv := MD d783) rfl (checkSigmaMove_desub_of rfl d783_ok)

private def st_3214 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 3)
private def d784_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(DN (SW 1413 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d784_tl_ok : checkDesubChildren certSigmaS10Tbl st_3214 A0 0 T 0 d784_tl = true := rfl
private def d784 : DesubTree := BS 0 d784_tl
private theorem d784_ok : checkDesubTree certSigmaS10Tbl st_3214 A0 d784 = true := checkDesubTree_branchS_of rfl d784_tl_ok
private theorem st_3214_ok : ∃ st mv, certSigmaS10Tbl.get 3214 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3214) (mv := MD d784) rfl (checkSigmaMove_desub_of rfl d784_ok)

private def st_3215 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T]] [T] [])] 7)
private def d785_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d785_tl_ok : checkDesubChildren certSigmaS10Tbl st_3215 A0 0 F 3 d785_tl = true := rfl
private def d786_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d786_tl_ok : checkDesubChildren certSigmaS10Tbl st_3215 (A0.setP 0 2) 1 T 8 d786_tl = true := rfl
private def d787_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d787_tl_ok : checkDesubChildren certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 7) 2 F 3 d787_tl = true := rfl
private def d788_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 766 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d788_tl_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d788_tl = true := rfl
private def d789 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 762 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DG 3 0),(DN (SW 764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d789_ok : checkDesubTree certSigmaS10Tbl st_3215 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d789 = true := rfl
private def d788_l4 : List DesubTree := d789 :: d788_tl
private theorem d788_l4_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d788_l4 = true := checkDesubChildren_cons_of d789_ok d788_tl_ok
private def d790 : DesubTree := (DL 0)
private theorem d790_ok : checkDesubTree certSigmaS10Tbl st_3215 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d790 = true := rfl
private def d788_l3 : List DesubTree := d790 :: d788_l4
private theorem d788_l3_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d788_l3 = true := checkDesubChildren_cons_of d790_ok d788_l4_ok
private def d791 : DesubTree := (DL 0)
private theorem d791_ok : checkDesubTree certSigmaS10Tbl st_3215 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d791 = true := rfl
private def d788_l2 : List DesubTree := d791 :: d788_l3
private theorem d788_l2_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d788_l2 = true := checkDesubChildren_cons_of d791_ok d788_l3_ok
private def d792 : DesubTree := (DL 0)
private theorem d792_ok : checkDesubTree certSigmaS10Tbl st_3215 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d792 = true := rfl
private def d788_l1 : List DesubTree := d792 :: d788_l2
private theorem d788_l1_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d788_l1 = true := checkDesubChildren_cons_of d792_ok d788_l2_ok
private def d793 : DesubTree := (DL 0)
private theorem d793_ok : checkDesubTree certSigmaS10Tbl st_3215 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d793 = true := rfl
private def d788_l0 : List DesubTree := d793 :: d788_l1
private theorem d788_l0_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d788_l0 = true := checkDesubChildren_cons_of d793_ok d788_l1_ok
private def d788 : DesubTree := BS 0 d788_l0
private theorem d788_ok : checkDesubTree certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 7).setP 2 2) d788 = true := checkDesubTree_branchS_of rfl d788_l0_ok
private def d787_l2 : List DesubTree := d788 :: d787_tl
private theorem d787_l2_ok : checkDesubChildren certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 7) 2 F 2 d787_l2 = true := checkDesubChildren_cons_of d788_ok d787_tl_ok
private def d794 : DesubTree := (DG 6 1)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 7).setP 2 1) d794 = true := rfl
private def d787_l1 : List DesubTree := d794 :: d787_l2
private theorem d787_l1_ok : checkDesubChildren certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 7) 2 F 1 d787_l1 = true := checkDesubChildren_cons_of d794_ok d787_l2_ok
private def d795 : DesubTree := (DG 6 1)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 7).setP 2 0) d795 = true := rfl
private def d787_l0 : List DesubTree := d795 :: d787_l1
private theorem d787_l0_ok : checkDesubChildren certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 7) 2 F 0 d787_l0 = true := checkDesubChildren_cons_of d795_ok d787_l1_ok
private def d787 : DesubTree := BP 2 d787_l0
private theorem d787_ok : checkDesubTree certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 7) d787 = true := checkDesubTree_branchP_of rfl d787_l0_ok
private def d786_l7 : List DesubTree := d787 :: d786_tl
private theorem d786_l7_ok : checkDesubChildren certSigmaS10Tbl st_3215 (A0.setP 0 2) 1 T 7 d786_l7 = true := checkDesubChildren_cons_of d787_ok d786_tl_ok
private def d796 : DesubTree := (DG 2 0)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 6) d796 = true := rfl
private def d786_l6 : List DesubTree := d796 :: d786_l7
private theorem d786_l6_ok : checkDesubChildren certSigmaS10Tbl st_3215 (A0.setP 0 2) 1 T 6 d786_l6 = true := checkDesubChildren_cons_of d796_ok d786_l7_ok
private def d797 : DesubTree := (DG 2 0)
private theorem d797_ok : checkDesubTree certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 5) d797 = true := rfl
private def d786_l5 : List DesubTree := d797 :: d786_l6
private theorem d786_l5_ok : checkDesubChildren certSigmaS10Tbl st_3215 (A0.setP 0 2) 1 T 5 d786_l5 = true := checkDesubChildren_cons_of d797_ok d786_l6_ok
private def d798_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d798_tl_ok : checkDesubChildren certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 4) 2 F 3 d798_tl = true := rfl
private def d799_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 765 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 767 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d799_tl_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d799_tl = true := rfl
private def d800 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DN (SW 763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d800_ok : checkDesubTree certSigmaS10Tbl st_3215 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d800 = true := rfl
private def d799_l4 : List DesubTree := d800 :: d799_tl
private theorem d799_l4_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d799_l4 = true := checkDesubChildren_cons_of d800_ok d799_tl_ok
private def d801 : DesubTree := (DL 0)
private theorem d801_ok : checkDesubTree certSigmaS10Tbl st_3215 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d801 = true := rfl
private def d799_l3 : List DesubTree := d801 :: d799_l4
private theorem d799_l3_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d799_l3 = true := checkDesubChildren_cons_of d801_ok d799_l4_ok
private def d802 : DesubTree := (DL 0)
private theorem d802_ok : checkDesubTree certSigmaS10Tbl st_3215 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d802 = true := rfl
private def d799_l2 : List DesubTree := d802 :: d799_l3
private theorem d799_l2_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d799_l2 = true := checkDesubChildren_cons_of d802_ok d799_l3_ok
private def d803 : DesubTree := (DL 0)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl st_3215 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d803 = true := rfl
private def d799_l1 : List DesubTree := d803 :: d799_l2
private theorem d799_l1_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d799_l1 = true := checkDesubChildren_cons_of d803_ok d799_l2_ok
private def d804 : DesubTree := (DL 0)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl st_3215 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d804 = true := rfl
private def d799_l0 : List DesubTree := d804 :: d799_l1
private theorem d799_l0_ok : checkDesubChildren certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d799_l0 = true := checkDesubChildren_cons_of d804_ok d799_l1_ok
private def d799 : DesubTree := BS 0 d799_l0
private theorem d799_ok : checkDesubTree certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 4).setP 2 2) d799 = true := checkDesubTree_branchS_of rfl d799_l0_ok
private def d798_l2 : List DesubTree := d799 :: d798_tl
private theorem d798_l2_ok : checkDesubChildren certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 4) 2 F 2 d798_l2 = true := checkDesubChildren_cons_of d799_ok d798_tl_ok
private def d805 : DesubTree := (DG 6 1)
private theorem d805_ok : checkDesubTree certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 4).setP 2 1) d805 = true := rfl
private def d798_l1 : List DesubTree := d805 :: d798_l2
private theorem d798_l1_ok : checkDesubChildren certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 4) 2 F 1 d798_l1 = true := checkDesubChildren_cons_of d805_ok d798_l2_ok
private def d806 : DesubTree := (DG 6 1)
private theorem d806_ok : checkDesubTree certSigmaS10Tbl st_3215 (((A0.setP 0 2).setS 1 4).setP 2 0) d806 = true := rfl
private def d798_l0 : List DesubTree := d806 :: d798_l1
private theorem d798_l0_ok : checkDesubChildren certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 4) 2 F 0 d798_l0 = true := checkDesubChildren_cons_of d806_ok d798_l1_ok
private def d798 : DesubTree := BP 2 d798_l0
private theorem d798_ok : checkDesubTree certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 4) d798 = true := checkDesubTree_branchP_of rfl d798_l0_ok
private def d786_l4 : List DesubTree := d798 :: d786_l5
private theorem d786_l4_ok : checkDesubChildren certSigmaS10Tbl st_3215 (A0.setP 0 2) 1 T 4 d786_l4 = true := checkDesubChildren_cons_of d798_ok d786_l5_ok
private def d807 : DesubTree := (DG 2 0)
private theorem d807_ok : checkDesubTree certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 3) d807 = true := rfl
private def d786_l3 : List DesubTree := d807 :: d786_l4
private theorem d786_l3_ok : checkDesubChildren certSigmaS10Tbl st_3215 (A0.setP 0 2) 1 T 3 d786_l3 = true := checkDesubChildren_cons_of d807_ok d786_l4_ok
private def d808 : DesubTree := (DG 2 0)
private theorem d808_ok : checkDesubTree certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 2) d808 = true := rfl
private def d786_l2 : List DesubTree := d808 :: d786_l3
private theorem d786_l2_ok : checkDesubChildren certSigmaS10Tbl st_3215 (A0.setP 0 2) 1 T 2 d786_l2 = true := checkDesubChildren_cons_of d808_ok d786_l3_ok
private def d809 : DesubTree := (DG 2 0)
private theorem d809_ok : checkDesubTree certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 1) d809 = true := rfl
private def d786_l1 : List DesubTree := d809 :: d786_l2
private theorem d786_l1_ok : checkDesubChildren certSigmaS10Tbl st_3215 (A0.setP 0 2) 1 T 1 d786_l1 = true := checkDesubChildren_cons_of d809_ok d786_l2_ok
private def d810 : DesubTree := (DG 2 0)
private theorem d810_ok : checkDesubTree certSigmaS10Tbl st_3215 ((A0.setP 0 2).setS 1 0) d810 = true := rfl
private def d786_l0 : List DesubTree := d810 :: d786_l1
private theorem d786_l0_ok : checkDesubChildren certSigmaS10Tbl st_3215 (A0.setP 0 2) 1 T 0 d786_l0 = true := checkDesubChildren_cons_of d810_ok d786_l1_ok
private def d786 : DesubTree := BS 1 d786_l0
private theorem d786_ok : checkDesubTree certSigmaS10Tbl st_3215 (A0.setP 0 2) d786 = true := checkDesubTree_branchS_of rfl d786_l0_ok
private def d785_l2 : List DesubTree := d786 :: d785_tl
private theorem d785_l2_ok : checkDesubChildren certSigmaS10Tbl st_3215 A0 0 F 2 d785_l2 = true := checkDesubChildren_cons_of d786_ok d785_tl_ok
private def d811 : DesubTree := (DR 0)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl st_3215 (A0.setP 0 1) d811 = true := rfl
private def d785_l1 : List DesubTree := d811 :: d785_l2
private theorem d785_l1_ok : checkDesubChildren certSigmaS10Tbl st_3215 A0 0 F 1 d785_l1 = true := checkDesubChildren_cons_of d811_ok d785_l2_ok
private def d812 : DesubTree := (DR 0)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl st_3215 (A0.setP 0 0) d812 = true := rfl
private def d785_l0 : List DesubTree := d812 :: d785_l1
private theorem d785_l0_ok : checkDesubChildren certSigmaS10Tbl st_3215 A0 0 F 0 d785_l0 = true := checkDesubChildren_cons_of d812_ok d785_l1_ok
private def d785 : DesubTree := BP 0 d785_l0
private theorem d785_ok : checkDesubTree certSigmaS10Tbl st_3215 A0 d785 = true := checkDesubTree_branchP_of rfl d785_l0_ok
private theorem st_3215_ok : ∃ st mv, certSigmaS10Tbl.get 3215 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3215) (mv := MD d785) rfl (checkSigmaMove_desub_of rfl d785_ok)

private def st_3216 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d813_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d813_tl_ok : checkDesubChildren certSigmaS10Tbl st_3216 A0 0 F 3 d813_tl = true := rfl
private def d814_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3651 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 3652 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d814_tl_ok : checkDesubChildren certSigmaS10Tbl st_3216 (A0.setP 0 2) 0 T 5 d814_tl = true := rfl
private def d815 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3649 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 3650 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d815_ok : checkDesubTree certSigmaS10Tbl st_3216 ((A0.setP 0 2).setS 0 4) d815 = true := rfl
private def d814_l4 : List DesubTree := d815 :: d814_tl
private theorem d814_l4_ok : checkDesubChildren certSigmaS10Tbl st_3216 (A0.setP 0 2) 0 T 4 d814_l4 = true := checkDesubChildren_cons_of d815_ok d814_tl_ok
private def d816 : DesubTree := (DL 0)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl st_3216 ((A0.setP 0 2).setS 0 3) d816 = true := rfl
private def d814_l3 : List DesubTree := d816 :: d814_l4
private theorem d814_l3_ok : checkDesubChildren certSigmaS10Tbl st_3216 (A0.setP 0 2) 0 T 3 d814_l3 = true := checkDesubChildren_cons_of d816_ok d814_l4_ok
private def d817 : DesubTree := (DL 0)
private theorem d817_ok : checkDesubTree certSigmaS10Tbl st_3216 ((A0.setP 0 2).setS 0 2) d817 = true := rfl
private def d814_l2 : List DesubTree := d817 :: d814_l3
private theorem d814_l2_ok : checkDesubChildren certSigmaS10Tbl st_3216 (A0.setP 0 2) 0 T 2 d814_l2 = true := checkDesubChildren_cons_of d817_ok d814_l3_ok
private def d818 : DesubTree := (DL 0)
private theorem d818_ok : checkDesubTree certSigmaS10Tbl st_3216 ((A0.setP 0 2).setS 0 1) d818 = true := rfl
private def d814_l1 : List DesubTree := d818 :: d814_l2
private theorem d814_l1_ok : checkDesubChildren certSigmaS10Tbl st_3216 (A0.setP 0 2) 0 T 1 d814_l1 = true := checkDesubChildren_cons_of d818_ok d814_l2_ok
private def d819 : DesubTree := (DL 0)
private theorem d819_ok : checkDesubTree certSigmaS10Tbl st_3216 ((A0.setP 0 2).setS 0 0) d819 = true := rfl
private def d814_l0 : List DesubTree := d819 :: d814_l1
private theorem d814_l0_ok : checkDesubChildren certSigmaS10Tbl st_3216 (A0.setP 0 2) 0 T 0 d814_l0 = true := checkDesubChildren_cons_of d819_ok d814_l1_ok
private def d814 : DesubTree := BS 0 d814_l0
private theorem d814_ok : checkDesubTree certSigmaS10Tbl st_3216 (A0.setP 0 2) d814 = true := checkDesubTree_branchS_of rfl d814_l0_ok
private def d813_l2 : List DesubTree := d814 :: d813_tl
private theorem d813_l2_ok : checkDesubChildren certSigmaS10Tbl st_3216 A0 0 F 2 d813_l2 = true := checkDesubChildren_cons_of d814_ok d813_tl_ok
private def d820 : DesubTree := (DR 0)
private theorem d820_ok : checkDesubTree certSigmaS10Tbl st_3216 (A0.setP 0 1) d820 = true := rfl
private def d813_l1 : List DesubTree := d820 :: d813_l2
private theorem d813_l1_ok : checkDesubChildren certSigmaS10Tbl st_3216 A0 0 F 1 d813_l1 = true := checkDesubChildren_cons_of d820_ok d813_l2_ok
private def d821 : DesubTree := (DR 0)
private theorem d821_ok : checkDesubTree certSigmaS10Tbl st_3216 (A0.setP 0 0) d821 = true := rfl
private def d813_l0 : List DesubTree := d821 :: d813_l1
private theorem d813_l0_ok : checkDesubChildren certSigmaS10Tbl st_3216 A0 0 F 0 d813_l0 = true := checkDesubChildren_cons_of d821_ok d813_l1_ok
private def d813 : DesubTree := BP 0 d813_l0
private theorem d813_ok : checkDesubTree certSigmaS10Tbl st_3216 A0 d813 = true := checkDesubTree_branchP_of rfl d813_l0_ok
private theorem st_3216_ok : ∃ st mv, certSigmaS10Tbl.get 3216 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3216) (mv := MD d813) rfl (checkSigmaMove_desub_of rfl d813_ok)

private def st_3217 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d822_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d822_tl_ok : checkDesubChildren certSigmaS10Tbl st_3217 A0 0 F 3 d822_tl = true := rfl
private def d823_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 770 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 772 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d823_tl_ok : checkDesubChildren certSigmaS10Tbl st_3217 (A0.setP 0 2) 1 T 5 d823_tl = true := rfl
private def d824 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 769 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 771 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d824_ok : checkDesubTree certSigmaS10Tbl st_3217 ((A0.setP 0 2).setS 1 4) d824 = true := rfl
private def d823_l4 : List DesubTree := d824 :: d823_tl
private theorem d823_l4_ok : checkDesubChildren certSigmaS10Tbl st_3217 (A0.setP 0 2) 1 T 4 d823_l4 = true := checkDesubChildren_cons_of d824_ok d823_tl_ok
private def d825 : DesubTree := (DG 3 0)
private theorem d825_ok : checkDesubTree certSigmaS10Tbl st_3217 ((A0.setP 0 2).setS 1 3) d825 = true := rfl
private def d823_l3 : List DesubTree := d825 :: d823_l4
private theorem d823_l3_ok : checkDesubChildren certSigmaS10Tbl st_3217 (A0.setP 0 2) 1 T 3 d823_l3 = true := checkDesubChildren_cons_of d825_ok d823_l4_ok
private def d826 : DesubTree := (DG 3 0)
private theorem d826_ok : checkDesubTree certSigmaS10Tbl st_3217 ((A0.setP 0 2).setS 1 2) d826 = true := rfl
private def d823_l2 : List DesubTree := d826 :: d823_l3
private theorem d823_l2_ok : checkDesubChildren certSigmaS10Tbl st_3217 (A0.setP 0 2) 1 T 2 d823_l2 = true := checkDesubChildren_cons_of d826_ok d823_l3_ok
private def d827 : DesubTree := (DG 3 0)
private theorem d827_ok : checkDesubTree certSigmaS10Tbl st_3217 ((A0.setP 0 2).setS 1 1) d827 = true := rfl
private def d823_l1 : List DesubTree := d827 :: d823_l2
private theorem d823_l1_ok : checkDesubChildren certSigmaS10Tbl st_3217 (A0.setP 0 2) 1 T 1 d823_l1 = true := checkDesubChildren_cons_of d827_ok d823_l2_ok
private def d828 : DesubTree := (DG 3 0)
private theorem d828_ok : checkDesubTree certSigmaS10Tbl st_3217 ((A0.setP 0 2).setS 1 0) d828 = true := rfl
private def d823_l0 : List DesubTree := d828 :: d823_l1
private theorem d823_l0_ok : checkDesubChildren certSigmaS10Tbl st_3217 (A0.setP 0 2) 1 T 0 d823_l0 = true := checkDesubChildren_cons_of d828_ok d823_l1_ok
private def d823 : DesubTree := BS 1 d823_l0
private theorem d823_ok : checkDesubTree certSigmaS10Tbl st_3217 (A0.setP 0 2) d823 = true := checkDesubTree_branchS_of rfl d823_l0_ok
private def d822_l2 : List DesubTree := d823 :: d822_tl
private theorem d822_l2_ok : checkDesubChildren certSigmaS10Tbl st_3217 A0 0 F 2 d822_l2 = true := checkDesubChildren_cons_of d823_ok d822_tl_ok
private def d829 : DesubTree := (DR 0)
private theorem d829_ok : checkDesubTree certSigmaS10Tbl st_3217 (A0.setP 0 1) d829 = true := rfl
private def d822_l1 : List DesubTree := d829 :: d822_l2
private theorem d822_l1_ok : checkDesubChildren certSigmaS10Tbl st_3217 A0 0 F 1 d822_l1 = true := checkDesubChildren_cons_of d829_ok d822_l2_ok
private def d830 : DesubTree := (DR 0)
private theorem d830_ok : checkDesubTree certSigmaS10Tbl st_3217 (A0.setP 0 0) d830 = true := rfl
private def d822_l0 : List DesubTree := d830 :: d822_l1
private theorem d822_l0_ok : checkDesubChildren certSigmaS10Tbl st_3217 A0 0 F 0 d822_l0 = true := checkDesubChildren_cons_of d830_ok d822_l1_ok
private def d822 : DesubTree := BP 0 d822_l0
private theorem d822_ok : checkDesubTree certSigmaS10Tbl st_3217 A0 d822 = true := checkDesubTree_branchP_of rfl d822_l0_ok
private theorem st_3217_ok : ∃ st mv, certSigmaS10Tbl.get 3217 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3217) (mv := MD d822) rfl (checkSigmaMove_desub_of rfl d822_ok)

private def sl16 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3653 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3654 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 3218 sl16 = true := rfl

private def st_3219 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] [])] 3)
private def d831_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DN (SW 773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d831_tl_ok : checkDesubChildren certSigmaS10Tbl st_3219 A0 0 T 0 d831_tl = true := rfl
private def d831 : DesubTree := BS 0 d831_tl
private theorem d831_ok : checkDesubTree certSigmaS10Tbl st_3219 A0 d831 = true := checkDesubTree_branchS_of rfl d831_tl_ok
private theorem st_3219_ok : ∃ st mv, certSigmaS10Tbl.get 3219 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3219) (mv := MD d831) rfl (checkSigmaMove_desub_of rfl d831_ok)

private def st_3220 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 7)
private def d832_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d832_tl_ok : checkDesubChildren certSigmaS10Tbl st_3220 A0 0 F 3 d832_tl = true := rfl
private def d833_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d833_tl_ok : checkDesubChildren certSigmaS10Tbl st_3220 (A0.setP 0 2) 1 T 8 d833_tl = true := rfl
private def d834_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d834_tl_ok : checkDesubChildren certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 7) 2 F 3 d834_tl = true := rfl
private def d835_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 978 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d835_tl_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 5 d835_tl = true := rfl
private def d836 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 939 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DG 3 0),(DN (SW 952 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d836_ok : checkDesubTree certSigmaS10Tbl st_3220 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 4) d836 = true := rfl
private def d835_l4 : List DesubTree := d836 :: d835_tl
private theorem d835_l4_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 4 d835_l4 = true := checkDesubChildren_cons_of d836_ok d835_tl_ok
private def d837 : DesubTree := (DL 0)
private theorem d837_ok : checkDesubTree certSigmaS10Tbl st_3220 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 3) d837 = true := rfl
private def d835_l3 : List DesubTree := d837 :: d835_l4
private theorem d835_l3_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 3 d835_l3 = true := checkDesubChildren_cons_of d837_ok d835_l4_ok
private def d838 : DesubTree := (DL 0)
private theorem d838_ok : checkDesubTree certSigmaS10Tbl st_3220 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 2) d838 = true := rfl
private def d835_l2 : List DesubTree := d838 :: d835_l3
private theorem d835_l2_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 2 d835_l2 = true := checkDesubChildren_cons_of d838_ok d835_l3_ok
private def d839 : DesubTree := (DL 0)
private theorem d839_ok : checkDesubTree certSigmaS10Tbl st_3220 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 1) d839 = true := rfl
private def d835_l1 : List DesubTree := d839 :: d835_l2
private theorem d835_l1_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 1 d835_l1 = true := checkDesubChildren_cons_of d839_ok d835_l2_ok
private def d840 : DesubTree := (DL 0)
private theorem d840_ok : checkDesubTree certSigmaS10Tbl st_3220 ((((A0.setP 0 2).setS 1 7).setP 2 2).setS 0 0) d840 = true := rfl
private def d835_l0 : List DesubTree := d840 :: d835_l1
private theorem d835_l0_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 7).setP 2 2) 0 T 0 d835_l0 = true := checkDesubChildren_cons_of d840_ok d835_l1_ok
private def d835 : DesubTree := BS 0 d835_l0
private theorem d835_ok : checkDesubTree certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 7).setP 2 2) d835 = true := checkDesubTree_branchS_of rfl d835_l0_ok
private def d834_l2 : List DesubTree := d835 :: d834_tl
private theorem d834_l2_ok : checkDesubChildren certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 7) 2 F 2 d834_l2 = true := checkDesubChildren_cons_of d835_ok d834_tl_ok
private def d841 : DesubTree := (DG 6 1)
private theorem d841_ok : checkDesubTree certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 7).setP 2 1) d841 = true := rfl
private def d834_l1 : List DesubTree := d841 :: d834_l2
private theorem d834_l1_ok : checkDesubChildren certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 7) 2 F 1 d834_l1 = true := checkDesubChildren_cons_of d841_ok d834_l2_ok
private def d842 : DesubTree := (DG 6 1)
private theorem d842_ok : checkDesubTree certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 7).setP 2 0) d842 = true := rfl
private def d834_l0 : List DesubTree := d842 :: d834_l1
private theorem d834_l0_ok : checkDesubChildren certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 7) 2 F 0 d834_l0 = true := checkDesubChildren_cons_of d842_ok d834_l1_ok
private def d834 : DesubTree := BP 2 d834_l0
private theorem d834_ok : checkDesubTree certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 7) d834 = true := checkDesubTree_branchP_of rfl d834_l0_ok
private def d833_l7 : List DesubTree := d834 :: d833_tl
private theorem d833_l7_ok : checkDesubChildren certSigmaS10Tbl st_3220 (A0.setP 0 2) 1 T 7 d833_l7 = true := checkDesubChildren_cons_of d834_ok d833_tl_ok
private def d843 : DesubTree := (DG 2 0)
private theorem d843_ok : checkDesubTree certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 6) d843 = true := rfl
private def d833_l6 : List DesubTree := d843 :: d833_l7
private theorem d833_l6_ok : checkDesubChildren certSigmaS10Tbl st_3220 (A0.setP 0 2) 1 T 6 d833_l6 = true := checkDesubChildren_cons_of d843_ok d833_l7_ok
private def d844 : DesubTree := (DG 2 0)
private theorem d844_ok : checkDesubTree certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 5) d844 = true := rfl
private def d833_l5 : List DesubTree := d844 :: d833_l6
private theorem d833_l5_ok : checkDesubChildren certSigmaS10Tbl st_3220 (A0.setP 0 2) 1 T 5 d833_l5 = true := checkDesubChildren_cons_of d844_ok d833_l6_ok
private def d845_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d845_tl_ok : checkDesubChildren certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 4) 2 F 3 d845_tl = true := rfl
private def d846_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 965 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 3702 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d846_tl_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 5 d846_tl = true := rfl
private def d847 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DN (SW 3701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d847_ok : checkDesubTree certSigmaS10Tbl st_3220 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 4) d847 = true := rfl
private def d846_l4 : List DesubTree := d847 :: d846_tl
private theorem d846_l4_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 4 d846_l4 = true := checkDesubChildren_cons_of d847_ok d846_tl_ok
private def d848 : DesubTree := (DL 0)
private theorem d848_ok : checkDesubTree certSigmaS10Tbl st_3220 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 3) d848 = true := rfl
private def d846_l3 : List DesubTree := d848 :: d846_l4
private theorem d846_l3_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 3 d846_l3 = true := checkDesubChildren_cons_of d848_ok d846_l4_ok
private def d849 : DesubTree := (DL 0)
private theorem d849_ok : checkDesubTree certSigmaS10Tbl st_3220 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 2) d849 = true := rfl
private def d846_l2 : List DesubTree := d849 :: d846_l3
private theorem d846_l2_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 2 d846_l2 = true := checkDesubChildren_cons_of d849_ok d846_l3_ok
private def d850 : DesubTree := (DL 0)
private theorem d850_ok : checkDesubTree certSigmaS10Tbl st_3220 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 1) d850 = true := rfl
private def d846_l1 : List DesubTree := d850 :: d846_l2
private theorem d846_l1_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 1 d846_l1 = true := checkDesubChildren_cons_of d850_ok d846_l2_ok
private def d851 : DesubTree := (DL 0)
private theorem d851_ok : checkDesubTree certSigmaS10Tbl st_3220 ((((A0.setP 0 2).setS 1 4).setP 2 2).setS 0 0) d851 = true := rfl
private def d846_l0 : List DesubTree := d851 :: d846_l1
private theorem d846_l0_ok : checkDesubChildren certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 4).setP 2 2) 0 T 0 d846_l0 = true := checkDesubChildren_cons_of d851_ok d846_l1_ok
private def d846 : DesubTree := BS 0 d846_l0
private theorem d846_ok : checkDesubTree certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 4).setP 2 2) d846 = true := checkDesubTree_branchS_of rfl d846_l0_ok
private def d845_l2 : List DesubTree := d846 :: d845_tl
private theorem d845_l2_ok : checkDesubChildren certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 4) 2 F 2 d845_l2 = true := checkDesubChildren_cons_of d846_ok d845_tl_ok
private def d852 : DesubTree := (DG 6 1)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 4).setP 2 1) d852 = true := rfl
private def d845_l1 : List DesubTree := d852 :: d845_l2
private theorem d845_l1_ok : checkDesubChildren certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 4) 2 F 1 d845_l1 = true := checkDesubChildren_cons_of d852_ok d845_l2_ok
private def d853 : DesubTree := (DG 6 1)
private theorem d853_ok : checkDesubTree certSigmaS10Tbl st_3220 (((A0.setP 0 2).setS 1 4).setP 2 0) d853 = true := rfl
private def d845_l0 : List DesubTree := d853 :: d845_l1
private theorem d845_l0_ok : checkDesubChildren certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 4) 2 F 0 d845_l0 = true := checkDesubChildren_cons_of d853_ok d845_l1_ok
private def d845 : DesubTree := BP 2 d845_l0
private theorem d845_ok : checkDesubTree certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 4) d845 = true := checkDesubTree_branchP_of rfl d845_l0_ok
private def d833_l4 : List DesubTree := d845 :: d833_l5
private theorem d833_l4_ok : checkDesubChildren certSigmaS10Tbl st_3220 (A0.setP 0 2) 1 T 4 d833_l4 = true := checkDesubChildren_cons_of d845_ok d833_l5_ok
private def d854 : DesubTree := (DG 2 0)
private theorem d854_ok : checkDesubTree certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 3) d854 = true := rfl
private def d833_l3 : List DesubTree := d854 :: d833_l4
private theorem d833_l3_ok : checkDesubChildren certSigmaS10Tbl st_3220 (A0.setP 0 2) 1 T 3 d833_l3 = true := checkDesubChildren_cons_of d854_ok d833_l4_ok
private def d855 : DesubTree := (DG 2 0)
private theorem d855_ok : checkDesubTree certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 2) d855 = true := rfl
private def d833_l2 : List DesubTree := d855 :: d833_l3
private theorem d833_l2_ok : checkDesubChildren certSigmaS10Tbl st_3220 (A0.setP 0 2) 1 T 2 d833_l2 = true := checkDesubChildren_cons_of d855_ok d833_l3_ok
private def d856 : DesubTree := (DG 2 0)
private theorem d856_ok : checkDesubTree certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 1) d856 = true := rfl
private def d833_l1 : List DesubTree := d856 :: d833_l2
private theorem d833_l1_ok : checkDesubChildren certSigmaS10Tbl st_3220 (A0.setP 0 2) 1 T 1 d833_l1 = true := checkDesubChildren_cons_of d856_ok d833_l2_ok
private def d857 : DesubTree := (DG 2 0)
private theorem d857_ok : checkDesubTree certSigmaS10Tbl st_3220 ((A0.setP 0 2).setS 1 0) d857 = true := rfl
private def d833_l0 : List DesubTree := d857 :: d833_l1
private theorem d833_l0_ok : checkDesubChildren certSigmaS10Tbl st_3220 (A0.setP 0 2) 1 T 0 d833_l0 = true := checkDesubChildren_cons_of d857_ok d833_l1_ok
private def d833 : DesubTree := BS 1 d833_l0
private theorem d833_ok : checkDesubTree certSigmaS10Tbl st_3220 (A0.setP 0 2) d833 = true := checkDesubTree_branchS_of rfl d833_l0_ok
private def d832_l2 : List DesubTree := d833 :: d832_tl
private theorem d832_l2_ok : checkDesubChildren certSigmaS10Tbl st_3220 A0 0 F 2 d832_l2 = true := checkDesubChildren_cons_of d833_ok d832_tl_ok
private def d858 : DesubTree := (DR 0)
private theorem d858_ok : checkDesubTree certSigmaS10Tbl st_3220 (A0.setP 0 1) d858 = true := rfl
private def d832_l1 : List DesubTree := d858 :: d832_l2
private theorem d832_l1_ok : checkDesubChildren certSigmaS10Tbl st_3220 A0 0 F 1 d832_l1 = true := checkDesubChildren_cons_of d858_ok d832_l2_ok
private def d859 : DesubTree := (DR 0)
private theorem d859_ok : checkDesubTree certSigmaS10Tbl st_3220 (A0.setP 0 0) d859 = true := rfl
private def d832_l0 : List DesubTree := d859 :: d832_l1
private theorem d832_l0_ok : checkDesubChildren certSigmaS10Tbl st_3220 A0 0 F 0 d832_l0 = true := checkDesubChildren_cons_of d859_ok d832_l1_ok
private def d832 : DesubTree := BP 0 d832_l0
private theorem d832_ok : checkDesubTree certSigmaS10Tbl st_3220 A0 d832 = true := checkDesubTree_branchP_of rfl d832_l0_ok
private theorem st_3220_ok : ∃ st mv, certSigmaS10Tbl.get 3220 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3220) (mv := MD d832) rfl (checkSigmaMove_desub_of rfl d832_ok)

private def st_3221 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d860_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d860_tl_ok : checkDesubChildren certSigmaS10Tbl st_3221 A0 0 F 3 d860_tl = true := rfl
private def d861_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3704 1 0 0 0 [5,6,7,8,1,0,4,3,2])),(DG 4 0),(DG 4 0),(DN (SW 3705 0 1 0 0 [1,0,3,2,4,6,5,8,7])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d861_tl_ok : checkDesubChildren certSigmaS10Tbl st_3221 (A0.setP 0 2) 0 T 5 d861_tl = true := rfl
private def d862 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1339 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 3703 0 1 0 0 [0,1,2,3,4,6,5,8,7])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d862_ok : checkDesubTree certSigmaS10Tbl st_3221 ((A0.setP 0 2).setS 0 4) d862 = true := rfl
private def d861_l4 : List DesubTree := d862 :: d861_tl
private theorem d861_l4_ok : checkDesubChildren certSigmaS10Tbl st_3221 (A0.setP 0 2) 0 T 4 d861_l4 = true := checkDesubChildren_cons_of d862_ok d861_tl_ok
private def d863 : DesubTree := (DL 0)
private theorem d863_ok : checkDesubTree certSigmaS10Tbl st_3221 ((A0.setP 0 2).setS 0 3) d863 = true := rfl
private def d861_l3 : List DesubTree := d863 :: d861_l4
private theorem d861_l3_ok : checkDesubChildren certSigmaS10Tbl st_3221 (A0.setP 0 2) 0 T 3 d861_l3 = true := checkDesubChildren_cons_of d863_ok d861_l4_ok
private def d864 : DesubTree := (DL 0)
private theorem d864_ok : checkDesubTree certSigmaS10Tbl st_3221 ((A0.setP 0 2).setS 0 2) d864 = true := rfl
private def d861_l2 : List DesubTree := d864 :: d861_l3
private theorem d861_l2_ok : checkDesubChildren certSigmaS10Tbl st_3221 (A0.setP 0 2) 0 T 2 d861_l2 = true := checkDesubChildren_cons_of d864_ok d861_l3_ok
private def d865 : DesubTree := (DL 0)
private theorem d865_ok : checkDesubTree certSigmaS10Tbl st_3221 ((A0.setP 0 2).setS 0 1) d865 = true := rfl
private def d861_l1 : List DesubTree := d865 :: d861_l2
private theorem d861_l1_ok : checkDesubChildren certSigmaS10Tbl st_3221 (A0.setP 0 2) 0 T 1 d861_l1 = true := checkDesubChildren_cons_of d865_ok d861_l2_ok
private def d866 : DesubTree := (DL 0)
private theorem d866_ok : checkDesubTree certSigmaS10Tbl st_3221 ((A0.setP 0 2).setS 0 0) d866 = true := rfl
private def d861_l0 : List DesubTree := d866 :: d861_l1
private theorem d861_l0_ok : checkDesubChildren certSigmaS10Tbl st_3221 (A0.setP 0 2) 0 T 0 d861_l0 = true := checkDesubChildren_cons_of d866_ok d861_l1_ok
private def d861 : DesubTree := BS 0 d861_l0
private theorem d861_ok : checkDesubTree certSigmaS10Tbl st_3221 (A0.setP 0 2) d861 = true := checkDesubTree_branchS_of rfl d861_l0_ok
private def d860_l2 : List DesubTree := d861 :: d860_tl
private theorem d860_l2_ok : checkDesubChildren certSigmaS10Tbl st_3221 A0 0 F 2 d860_l2 = true := checkDesubChildren_cons_of d861_ok d860_tl_ok
private def d867 : DesubTree := (DR 0)
private theorem d867_ok : checkDesubTree certSigmaS10Tbl st_3221 (A0.setP 0 1) d867 = true := rfl
private def d860_l1 : List DesubTree := d867 :: d860_l2
private theorem d860_l1_ok : checkDesubChildren certSigmaS10Tbl st_3221 A0 0 F 1 d860_l1 = true := checkDesubChildren_cons_of d867_ok d860_l2_ok
private def d868 : DesubTree := (DR 0)
private theorem d868_ok : checkDesubTree certSigmaS10Tbl st_3221 (A0.setP 0 0) d868 = true := rfl
private def d860_l0 : List DesubTree := d868 :: d860_l1
private theorem d860_l0_ok : checkDesubChildren certSigmaS10Tbl st_3221 A0 0 F 0 d860_l0 = true := checkDesubChildren_cons_of d868_ok d860_l1_ok
private def d860 : DesubTree := BP 0 d860_l0
private theorem d860_ok : checkDesubTree certSigmaS10Tbl st_3221 A0 d860 = true := checkDesubTree_branchP_of rfl d860_l0_ok
private theorem st_3221_ok : ∃ st mv, certSigmaS10Tbl.get 3221 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3221) (mv := MD d860) rfl (checkSigmaMove_desub_of rfl d860_ok)

private def st_3222 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d869_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d869_tl_ok : checkDesubChildren certSigmaS10Tbl st_3222 A0 0 F 3 d869_tl = true := rfl
private def d870_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3709 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d870_tl_ok : checkDesubChildren certSigmaS10Tbl st_3222 (A0.setP 0 2) 1 T 5 d870_tl = true := rfl
private def d871 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3708 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d871_ok : checkDesubTree certSigmaS10Tbl st_3222 ((A0.setP 0 2).setS 1 4) d871 = true := rfl
private def d870_l4 : List DesubTree := d871 :: d870_tl
private theorem d870_l4_ok : checkDesubChildren certSigmaS10Tbl st_3222 (A0.setP 0 2) 1 T 4 d870_l4 = true := checkDesubChildren_cons_of d871_ok d870_tl_ok
private def d872 : DesubTree := (DG 3 0)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl st_3222 ((A0.setP 0 2).setS 1 3) d872 = true := rfl
private def d870_l3 : List DesubTree := d872 :: d870_l4
private theorem d870_l3_ok : checkDesubChildren certSigmaS10Tbl st_3222 (A0.setP 0 2) 1 T 3 d870_l3 = true := checkDesubChildren_cons_of d872_ok d870_l4_ok
private def d873 : DesubTree := (DG 3 0)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl st_3222 ((A0.setP 0 2).setS 1 2) d873 = true := rfl
private def d870_l2 : List DesubTree := d873 :: d870_l3
private theorem d870_l2_ok : checkDesubChildren certSigmaS10Tbl st_3222 (A0.setP 0 2) 1 T 2 d870_l2 = true := checkDesubChildren_cons_of d873_ok d870_l3_ok
private def d874 : DesubTree := (DG 3 0)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl st_3222 ((A0.setP 0 2).setS 1 1) d874 = true := rfl
private def d870_l1 : List DesubTree := d874 :: d870_l2
private theorem d870_l1_ok : checkDesubChildren certSigmaS10Tbl st_3222 (A0.setP 0 2) 1 T 1 d870_l1 = true := checkDesubChildren_cons_of d874_ok d870_l2_ok
private def d875 : DesubTree := (DG 3 0)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl st_3222 ((A0.setP 0 2).setS 1 0) d875 = true := rfl
private def d870_l0 : List DesubTree := d875 :: d870_l1
private theorem d870_l0_ok : checkDesubChildren certSigmaS10Tbl st_3222 (A0.setP 0 2) 1 T 0 d870_l0 = true := checkDesubChildren_cons_of d875_ok d870_l1_ok
private def d870 : DesubTree := BS 1 d870_l0
private theorem d870_ok : checkDesubTree certSigmaS10Tbl st_3222 (A0.setP 0 2) d870 = true := checkDesubTree_branchS_of rfl d870_l0_ok
private def d869_l2 : List DesubTree := d870 :: d869_tl
private theorem d869_l2_ok : checkDesubChildren certSigmaS10Tbl st_3222 A0 0 F 2 d869_l2 = true := checkDesubChildren_cons_of d870_ok d869_tl_ok
private def d876 : DesubTree := (DR 0)
private theorem d876_ok : checkDesubTree certSigmaS10Tbl st_3222 (A0.setP 0 1) d876 = true := rfl
private def d869_l1 : List DesubTree := d876 :: d869_l2
private theorem d869_l1_ok : checkDesubChildren certSigmaS10Tbl st_3222 A0 0 F 1 d869_l1 = true := checkDesubChildren_cons_of d876_ok d869_l2_ok
private def d877 : DesubTree := (DR 0)
private theorem d877_ok : checkDesubTree certSigmaS10Tbl st_3222 (A0.setP 0 0) d877 = true := rfl
private def d869_l0 : List DesubTree := d877 :: d869_l1
private theorem d869_l0_ok : checkDesubChildren certSigmaS10Tbl st_3222 A0 0 F 0 d869_l0 = true := checkDesubChildren_cons_of d877_ok d869_l1_ok
private def d869 : DesubTree := BP 0 d869_l0
private theorem d869_ok : checkDesubTree certSigmaS10Tbl st_3222 A0 d869 = true := checkDesubTree_branchP_of rfl d869_l0_ok
private theorem st_3222_ok : ∃ st mv, certSigmaS10Tbl.get 3222 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3222) (mv := MD d869) rfl (checkSigmaMove_desub_of rfl d869_ok)

private def st_3223 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,F,T,T,F,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [T] [])] 3)
private def d878_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d878_tl_ok : checkDesubChildren certSigmaS10Tbl st_3223 A0 0 F 3 d878_tl = true := rfl
private def d879_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3711 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1329 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d879_tl_ok : checkDesubChildren certSigmaS10Tbl st_3223 (A0.setP 0 2) 1 T 5 d879_tl = true := rfl
private def d880 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3710 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3712 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d880_ok : checkDesubTree certSigmaS10Tbl st_3223 ((A0.setP 0 2).setS 1 4) d880 = true := rfl
private def d879_l4 : List DesubTree := d880 :: d879_tl
private theorem d879_l4_ok : checkDesubChildren certSigmaS10Tbl st_3223 (A0.setP 0 2) 1 T 4 d879_l4 = true := checkDesubChildren_cons_of d880_ok d879_tl_ok
private def d881 : DesubTree := (DG 3 0)
private theorem d881_ok : checkDesubTree certSigmaS10Tbl st_3223 ((A0.setP 0 2).setS 1 3) d881 = true := rfl
private def d879_l3 : List DesubTree := d881 :: d879_l4
private theorem d879_l3_ok : checkDesubChildren certSigmaS10Tbl st_3223 (A0.setP 0 2) 1 T 3 d879_l3 = true := checkDesubChildren_cons_of d881_ok d879_l4_ok
private def d882 : DesubTree := (DG 3 0)
private theorem d882_ok : checkDesubTree certSigmaS10Tbl st_3223 ((A0.setP 0 2).setS 1 2) d882 = true := rfl
private def d879_l2 : List DesubTree := d882 :: d879_l3
private theorem d879_l2_ok : checkDesubChildren certSigmaS10Tbl st_3223 (A0.setP 0 2) 1 T 2 d879_l2 = true := checkDesubChildren_cons_of d882_ok d879_l3_ok
private def d883 : DesubTree := (DG 3 0)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl st_3223 ((A0.setP 0 2).setS 1 1) d883 = true := rfl
private def d879_l1 : List DesubTree := d883 :: d879_l2
private theorem d879_l1_ok : checkDesubChildren certSigmaS10Tbl st_3223 (A0.setP 0 2) 1 T 1 d879_l1 = true := checkDesubChildren_cons_of d883_ok d879_l2_ok
private def d884 : DesubTree := (DG 3 0)
private theorem d884_ok : checkDesubTree certSigmaS10Tbl st_3223 ((A0.setP 0 2).setS 1 0) d884 = true := rfl
private def d879_l0 : List DesubTree := d884 :: d879_l1
private theorem d879_l0_ok : checkDesubChildren certSigmaS10Tbl st_3223 (A0.setP 0 2) 1 T 0 d879_l0 = true := checkDesubChildren_cons_of d884_ok d879_l1_ok
private def d879 : DesubTree := BS 1 d879_l0
private theorem d879_ok : checkDesubTree certSigmaS10Tbl st_3223 (A0.setP 0 2) d879 = true := checkDesubTree_branchS_of rfl d879_l0_ok
private def d878_l2 : List DesubTree := d879 :: d878_tl
private theorem d878_l2_ok : checkDesubChildren certSigmaS10Tbl st_3223 A0 0 F 2 d878_l2 = true := checkDesubChildren_cons_of d879_ok d878_tl_ok
private def d885 : DesubTree := (DR 0)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl st_3223 (A0.setP 0 1) d885 = true := rfl
private def d878_l1 : List DesubTree := d885 :: d878_l2
private theorem d878_l1_ok : checkDesubChildren certSigmaS10Tbl st_3223 A0 0 F 1 d878_l1 = true := checkDesubChildren_cons_of d885_ok d878_l2_ok
private def d886 : DesubTree := (DR 0)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl st_3223 (A0.setP 0 0) d886 = true := rfl
private def d878_l0 : List DesubTree := d886 :: d878_l1
private theorem d878_l0_ok : checkDesubChildren certSigmaS10Tbl st_3223 A0 0 F 0 d878_l0 = true := checkDesubChildren_cons_of d886_ok d878_l1_ok
private def d878 : DesubTree := BP 0 d878_l0
private theorem d878_ok : checkDesubTree certSigmaS10Tbl st_3223 A0 d878 = true := checkDesubTree_branchP_of rfl d878_l0_ok
private theorem st_3223_ok : ∃ st mv, certSigmaS10Tbl.get 3223 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3223) (mv := MD d878) rfl (checkSigmaMove_desub_of rfl d878_ok)

private def sl17 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3713 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DN (SW 3714 0 0 0 0 [1,0,2,4,3])),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 3224 sl17 = true := rfl

private def st_3225 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 7)
private def d887_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d887_tl_ok : checkDesubChildren certSigmaS10Tbl st_3225 A0 0 T 7 d887_tl = true := rfl
private def d888_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d888_tl_ok : checkDesubChildren certSigmaS10Tbl st_3225 (A0.setS 0 6) 1 F 5 d888_tl = true := rfl
private def d889_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d889_tl_ok : checkDesubChildren certSigmaS10Tbl st_3225 ((A0.setS 0 6).setP 1 4) 2 T 0 d889_tl = true := rfl
private def d889 : DesubTree := BS 2 d889_tl
private theorem d889_ok : checkDesubTree certSigmaS10Tbl st_3225 ((A0.setS 0 6).setP 1 4) d889 = true := checkDesubTree_branchS_of rfl d889_tl_ok
private def d888_l4 : List DesubTree := d889 :: d888_tl
private theorem d888_l4_ok : checkDesubChildren certSigmaS10Tbl st_3225 (A0.setS 0 6) 1 F 4 d888_l4 = true := checkDesubChildren_cons_of d889_ok d888_tl_ok
private def d890 : DesubTree := (DG 2 1)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl st_3225 ((A0.setS 0 6).setP 1 3) d890 = true := rfl
private def d888_l3 : List DesubTree := d890 :: d888_l4
private theorem d888_l3_ok : checkDesubChildren certSigmaS10Tbl st_3225 (A0.setS 0 6) 1 F 3 d888_l3 = true := checkDesubChildren_cons_of d890_ok d888_l4_ok
private def d891 : DesubTree := (DG 2 1)
private theorem d891_ok : checkDesubTree certSigmaS10Tbl st_3225 ((A0.setS 0 6).setP 1 2) d891 = true := rfl
private def d888_l2 : List DesubTree := d891 :: d888_l3
private theorem d888_l2_ok : checkDesubChildren certSigmaS10Tbl st_3225 (A0.setS 0 6) 1 F 2 d888_l2 = true := checkDesubChildren_cons_of d891_ok d888_l3_ok
private def d892 : DesubTree := (DG 2 1)
private theorem d892_ok : checkDesubTree certSigmaS10Tbl st_3225 ((A0.setS 0 6).setP 1 1) d892 = true := rfl
private def d888_l1 : List DesubTree := d892 :: d888_l2
private theorem d888_l1_ok : checkDesubChildren certSigmaS10Tbl st_3225 (A0.setS 0 6) 1 F 1 d888_l1 = true := checkDesubChildren_cons_of d892_ok d888_l2_ok
private def d893 : DesubTree := (DG 2 1)
private theorem d893_ok : checkDesubTree certSigmaS10Tbl st_3225 ((A0.setS 0 6).setP 1 0) d893 = true := rfl
private def d888_l0 : List DesubTree := d893 :: d888_l1
private theorem d888_l0_ok : checkDesubChildren certSigmaS10Tbl st_3225 (A0.setS 0 6) 1 F 0 d888_l0 = true := checkDesubChildren_cons_of d893_ok d888_l1_ok
private def d888 : DesubTree := BP 1 d888_l0
private theorem d888_ok : checkDesubTree certSigmaS10Tbl st_3225 (A0.setS 0 6) d888 = true := checkDesubTree_branchP_of rfl d888_l0_ok
private def d887_l6 : List DesubTree := d888 :: d887_tl
private theorem d887_l6_ok : checkDesubChildren certSigmaS10Tbl st_3225 A0 0 T 6 d887_l6 = true := checkDesubChildren_cons_of d888_ok d887_tl_ok
private def d894 : DesubTree := (DL 0)
private theorem d894_ok : checkDesubTree certSigmaS10Tbl st_3225 (A0.setS 0 5) d894 = true := rfl
private def d887_l5 : List DesubTree := d894 :: d887_l6
private theorem d887_l5_ok : checkDesubChildren certSigmaS10Tbl st_3225 A0 0 T 5 d887_l5 = true := checkDesubChildren_cons_of d894_ok d887_l6_ok
private def d895 : DesubTree := (DL 0)
private theorem d895_ok : checkDesubTree certSigmaS10Tbl st_3225 (A0.setS 0 4) d895 = true := rfl
private def d887_l4 : List DesubTree := d895 :: d887_l5
private theorem d887_l4_ok : checkDesubChildren certSigmaS10Tbl st_3225 A0 0 T 4 d887_l4 = true := checkDesubChildren_cons_of d895_ok d887_l5_ok
private def d896 : DesubTree := (DL 0)
private theorem d896_ok : checkDesubTree certSigmaS10Tbl st_3225 (A0.setS 0 3) d896 = true := rfl
private def d887_l3 : List DesubTree := d896 :: d887_l4
private theorem d887_l3_ok : checkDesubChildren certSigmaS10Tbl st_3225 A0 0 T 3 d887_l3 = true := checkDesubChildren_cons_of d896_ok d887_l4_ok
private def d897 : DesubTree := (DL 0)
private theorem d897_ok : checkDesubTree certSigmaS10Tbl st_3225 (A0.setS 0 2) d897 = true := rfl
private def d887_l2 : List DesubTree := d897 :: d887_l3
private theorem d887_l2_ok : checkDesubChildren certSigmaS10Tbl st_3225 A0 0 T 2 d887_l2 = true := checkDesubChildren_cons_of d897_ok d887_l3_ok
private def d898 : DesubTree := (DL 0)
private theorem d898_ok : checkDesubTree certSigmaS10Tbl st_3225 (A0.setS 0 1) d898 = true := rfl
private def d887_l1 : List DesubTree := d898 :: d887_l2
private theorem d887_l1_ok : checkDesubChildren certSigmaS10Tbl st_3225 A0 0 T 1 d887_l1 = true := checkDesubChildren_cons_of d898_ok d887_l2_ok
private def d899 : DesubTree := (DL 0)
private theorem d899_ok : checkDesubTree certSigmaS10Tbl st_3225 (A0.setS 0 0) d899 = true := rfl
private def d887_l0 : List DesubTree := d899 :: d887_l1
private theorem d887_l0_ok : checkDesubChildren certSigmaS10Tbl st_3225 A0 0 T 0 d887_l0 = true := checkDesubChildren_cons_of d899_ok d887_l1_ok
private def d887 : DesubTree := BS 0 d887_l0
private theorem d887_ok : checkDesubTree certSigmaS10Tbl st_3225 A0 d887 = true := checkDesubTree_branchS_of rfl d887_l0_ok
private theorem st_3225_ok : ∃ st mv, certSigmaS10Tbl.get 3225 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3225) (mv := MD d887) rfl (checkSigmaMove_desub_of rfl d887_ok)

private def st_3226 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 3)
private def d900_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(DN (SW 1305 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d900_tl_ok : checkDesubChildren certSigmaS10Tbl st_3226 A0 0 T 0 d900_tl = true := rfl
private def d900 : DesubTree := BS 0 d900_tl
private theorem d900_ok : checkDesubTree certSigmaS10Tbl st_3226 A0 d900 = true := checkDesubTree_branchS_of rfl d900_tl_ok
private theorem st_3226_ok : ∃ st mv, certSigmaS10Tbl.get 3226 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3226) (mv := MD d900) rfl (checkSigmaMove_desub_of rfl d900_ok)

private def st_3227 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [T] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,1] [[T,T,F,F,T,F,T]] [T] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [T] [])] 3)
private def d901_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3666 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d901_tl_ok : checkDesubChildren certSigmaS10Tbl st_3227 A0 0 T 0 d901_tl = true := rfl
private def d901 : DesubTree := BS 0 d901_tl
private theorem d901_ok : checkDesubTree certSigmaS10Tbl st_3227 A0 d901 = true := checkDesubTree_branchS_of rfl d901_tl_ok
private theorem st_3227_ok : ∃ st mv, certSigmaS10Tbl.get 3227 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3227) (mv := MD d901) rfl (checkSigmaMove_desub_of rfl d901_ok)

theorem sigmaS10P35_ok :
    ∀ i, 3123 ≤ i → i < 3228 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 3175
  · 
    by_cases h1 : i < 3148
    · 
      by_cases h2 : i < 3135
      · 
        by_cases h3 : i < 3129
        · 
          by_cases h4 : i < 3126
          · 
            by_cases h5 : i < 3124
            · exact (by omega : 3123 = i) ▸ st_3123_ok
            · 
              by_cases h6 : i < 3125
              · exact (by omega : 3124 = i) ▸ st_3124_ok
              · exact (by omega : 3125 = i) ▸ st_3125_ok
          · 
            by_cases h7 : i < 3127
            · exact (by omega : 3126 = i) ▸ st_3126_ok
            · 
              by_cases h8 : i < 3128
              · exact (by omega : 3127 = i) ▸ st_3127_ok
              · exact (by omega : 3128 = i) ▸ st_3128_ok
        · 
          by_cases h9 : i < 3132
          · 
            by_cases h10 : i < 3130
            · exact (by omega : 3129 = i) ▸ st_3129_ok
            · 
              by_cases h11 : i < 3131
              · exact (by omega : 3130 = i) ▸ st_3130_ok
              · exact (by omega : 3131 = i) ▸ st_3131_ok
          · 
            by_cases h12 : i < 3133
            · exact (by omega : 3132 = i) ▸ st_3132_ok
            · 
              by_cases h13 : i < 3134
              · exact (by omega : 3133 = i) ▸ st_3133_ok
              · exact (by omega : 3134 = i) ▸ st_3134_ok
      · 
        by_cases h14 : i < 3141
        · 
          by_cases h15 : i < 3138
          · 
            by_cases h16 : i < 3136
            · exact (by omega : 3135 = i) ▸ st_3135_ok
            · 
              by_cases h17 : i < 3137
              · exact (by omega : 3136 = i) ▸ st_3136_ok
              · exact (by omega : 3137 = i) ▸ st_3137_ok
          · 
            by_cases h18 : i < 3139
            · exact (by omega : 3138 = i) ▸ st_3138_ok
            · 
              by_cases h19 : i < 3140
              · exact (by omega : 3139 = i) ▸ st_3139_ok
              · exact (by omega : 3140 = i) ▸ st_3140_ok
        · 
          by_cases h20 : i < 3144
          · 
            by_cases h21 : i < 3142
            · exact (by omega : 3141 = i) ▸ st_3141_ok
            · 
              by_cases h22 : i < 3143
              · exact (by omega : 3142 = i) ▸ st_3142_ok
              · exact (by omega : 3143 = i) ▸ st_3143_ok
          · 
            by_cases h23 : i < 3146
            · 
              by_cases h24 : i < 3145
              · exact (by omega : 3144 = i) ▸ st_3144_ok
              · exact (by omega : 3145 = i) ▸ st_3145_ok
            · 
              by_cases h25 : i < 3147
              · exact (by omega : 3146 = i) ▸ st_3146_ok
              · exact (by omega : 3147 = i) ▸ st_3147_ok
    · 
      by_cases h26 : i < 3161
      · 
        by_cases h27 : i < 3154
        · 
          by_cases h28 : i < 3151
          · 
            by_cases h29 : i < 3149
            · exact (by omega : 3148 = i) ▸ st_3148_ok
            · 
              by_cases h30 : i < 3150
              · exact (by omega : 3149 = i) ▸ st_3149_ok
              · exact (by omega : 3150 = i) ▸ st_3150_ok
          · 
            by_cases h31 : i < 3152
            · exact (by omega : 3151 = i) ▸ st_3151_ok
            · 
              by_cases h32 : i < 3153
              · exact (by omega : 3152 = i) ▸ st_3152_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 3154; omega)
        · 
          by_cases h33 : i < 3157
          · 
            by_cases h34 : i < 3155
            · exact (by omega : 3154 = i) ▸ st_3154_ok
            · 
              by_cases h35 : i < 3156
              · exact (by omega : 3155 = i) ▸ st_3155_ok
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 3157; omega)
          · 
            by_cases h36 : i < 3159
            · 
              by_cases h37 : i < 3158
              · exact (by omega : 3157 = i) ▸ st_3157_ok
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 3159; omega)
            · 
              by_cases h38 : i < 3160
              · exact (by omega : 3159 = i) ▸ st_3159_ok
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 3161; omega)
      · 
        by_cases h39 : i < 3168
        · 
          by_cases h40 : i < 3165
          · 
            by_cases h41 : i < 3162
            · exact (by omega : 3161 = i) ▸ st_3161_ok
            · 
              by_cases h42 : i < 3164
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 3164; omega)
              · exact (by omega : 3164 = i) ▸ st_3164_ok
          · 
            by_cases h43 : i < 3166
            · exact (by omega : 3165 = i) ▸ st_3165_ok
            · 
              by_cases h44 : i < 3167
              · exact (by omega : 3166 = i) ▸ st_3166_ok
              · exact (by omega : 3167 = i) ▸ st_3167_ok
        · 
          by_cases h45 : i < 3171
          · 
            by_cases h46 : i < 3169
            · exact (by omega : 3168 = i) ▸ st_3168_ok
            · 
              by_cases h47 : i < 3170
              · exact (by omega : 3169 = i) ▸ st_3169_ok
              · exact (by omega : 3170 = i) ▸ st_3170_ok
          · 
            by_cases h48 : i < 3173
            · 
              by_cases h49 : i < 3172
              · exact (by omega : 3171 = i) ▸ st_3171_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 3173; omega)
            · 
              by_cases h50 : i < 3174
              · exact (by omega : 3173 = i) ▸ st_3173_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 3175; omega)
  · 
    by_cases h51 : i < 3202
    · 
      by_cases h52 : i < 3188
      · 
        by_cases h53 : i < 3181
        · 
          by_cases h54 : i < 3178
          · 
            by_cases h55 : i < 3176
            · exact (by omega : 3175 = i) ▸ st_3175_ok
            · 
              by_cases h56 : i < 3177
              · exact (by omega : 3176 = i) ▸ st_3176_ok
              · exact (by omega : 3177 = i) ▸ st_3177_ok
          · 
            by_cases h57 : i < 3179
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 3179; omega)
            · 
              by_cases h58 : i < 3180
              · exact (by omega : 3179 = i) ▸ st_3179_ok
              · exact (by omega : 3180 = i) ▸ st_3180_ok
        · 
          by_cases h59 : i < 3184
          · 
            by_cases h60 : i < 3182
            · exact (by omega : 3181 = i) ▸ st_3181_ok
            · 
              by_cases h61 : i < 3183
              · exact (by omega : 3182 = i) ▸ st_3182_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 3184; omega)
          · 
            by_cases h62 : i < 3186
            · 
              by_cases h63 : i < 3185
              · exact (by omega : 3184 = i) ▸ st_3184_ok
              · exact (by omega : 3185 = i) ▸ st_3185_ok
            · 
              by_cases h64 : i < 3187
              · exact (by omega : 3186 = i) ▸ st_3186_ok
              · exact (by omega : 3187 = i) ▸ st_3187_ok
      · 
        by_cases h65 : i < 3194
        · 
          by_cases h66 : i < 3191
          · 
            by_cases h67 : i < 3189
            · exact (by omega : 3188 = i) ▸ st_3188_ok
            · 
              by_cases h68 : i < 3190
              · exact (by omega : 3189 = i) ▸ st_3189_ok
              · exact (by omega : 3190 = i) ▸ st_3190_ok
          · 
            by_cases h69 : i < 3192
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 3192; omega)
            · 
              by_cases h70 : i < 3193
              · exact (by omega : 3192 = i) ▸ st_3192_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 3194; omega)
        · 
          by_cases h71 : i < 3197
          · 
            by_cases h72 : i < 3195
            · exact (by omega : 3194 = i) ▸ st_3194_ok
            · 
              by_cases h73 : i < 3196
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 3196; omega)
              · exact (by omega : 3196 = i) ▸ st_3196_ok
          · 
            by_cases h74 : i < 3199
            · 
              by_cases h75 : i < 3198
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 3198; omega)
              · exact (by omega : 3198 = i) ▸ st_3198_ok
            · 
              by_cases h76 : i < 3201
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 3201; omega)
              · exact (by omega : 3201 = i) ▸ st_3201_ok
    · 
      by_cases h77 : i < 3215
      · 
        by_cases h78 : i < 3208
        · 
          by_cases h79 : i < 3205
          · 
            by_cases h80 : i < 3203
            · exact (by omega : 3202 = i) ▸ st_3202_ok
            · 
              by_cases h81 : i < 3204
              · exact (by omega : 3203 = i) ▸ st_3203_ok
              · exact (by omega : 3204 = i) ▸ st_3204_ok
          · 
            by_cases h82 : i < 3206
            · exact (by omega : 3205 = i) ▸ st_3205_ok
            · 
              by_cases h83 : i < 3207
              · exact (by omega : 3206 = i) ▸ st_3206_ok
              · exact (by omega : 3207 = i) ▸ st_3207_ok
        · 
          by_cases h84 : i < 3211
          · 
            by_cases h85 : i < 3209
            · exact (by omega : 3208 = i) ▸ st_3208_ok
            · 
              by_cases h86 : i < 3210
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 3210; omega)
              · exact (by omega : 3210 = i) ▸ st_3210_ok
          · 
            by_cases h87 : i < 3213
            · 
              by_cases h88 : i < 3212
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 3212; omega)
              · exact (by omega : 3212 = i) ▸ st_3212_ok
            · 
              by_cases h89 : i < 3214
              · exact (by omega : 3213 = i) ▸ st_3213_ok
              · exact (by omega : 3214 = i) ▸ st_3214_ok
      · 
        by_cases h90 : i < 3221
        · 
          by_cases h91 : i < 3218
          · 
            by_cases h92 : i < 3216
            · exact (by omega : 3215 = i) ▸ st_3215_ok
            · 
              by_cases h93 : i < 3217
              · exact (by omega : 3216 = i) ▸ st_3216_ok
              · exact (by omega : 3217 = i) ▸ st_3217_ok
          · 
            by_cases h94 : i < 3219
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 3219; omega)
            · 
              by_cases h95 : i < 3220
              · exact (by omega : 3219 = i) ▸ st_3219_ok
              · exact (by omega : 3220 = i) ▸ st_3220_ok
        · 
          by_cases h96 : i < 3224
          · 
            by_cases h97 : i < 3222
            · exact (by omega : 3221 = i) ▸ st_3221_ok
            · 
              by_cases h98 : i < 3223
              · exact (by omega : 3222 = i) ▸ st_3222_ok
              · exact (by omega : 3223 = i) ▸ st_3223_ok
          · 
            by_cases h99 : i < 3226
            · 
              by_cases h100 : i < 3225
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 3225; omega)
              · exact (by omega : 3225 = i) ▸ st_3225_ok
            · 
              by_cases h101 : i < 3227
              · exact (by omega : 3226 = i) ▸ st_3226_ok
              · exact (by omega : 3227 = i) ▸ st_3227_ok

end SigmaS10P35

end XYXAvoid
