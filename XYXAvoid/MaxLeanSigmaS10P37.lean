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
# Pure-Kernel `W_sigma` Verification Part 37 for `S10` (states 3326..3465)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P37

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

private def st_3326 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d0_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl st_3326 A0 0 F 1 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3686 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3688 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl st_3326 (A0.setP 0 0) 1 T 4 d1_tl = true := rfl
private def d2 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3685 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3687 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d2_ok : checkDesubTree certSigmaS10Tbl st_3326 ((A0.setP 0 0).setS 1 3) d2 = true := rfl
private def d1_l3 : List DesubTree := d2 :: d1_tl
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl st_3326 (A0.setP 0 0) 1 T 3 d1_l3 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DG 3 0)
private theorem d3_ok : checkDesubTree certSigmaS10Tbl st_3326 ((A0.setP 0 0).setS 1 2) d3 = true := rfl
private def d1_l2 : List DesubTree := d3 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl st_3326 (A0.setP 0 0) 1 T 2 d1_l2 = true := checkDesubChildren_cons_of d3_ok d1_l3_ok
private def d4 : DesubTree := (DG 3 0)
private theorem d4_ok : checkDesubTree certSigmaS10Tbl st_3326 ((A0.setP 0 0).setS 1 1) d4 = true := rfl
private def d1_l1 : List DesubTree := d4 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl st_3326 (A0.setP 0 0) 1 T 1 d1_l1 = true := checkDesubChildren_cons_of d4_ok d1_l2_ok
private def d5 : DesubTree := (DG 3 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl st_3326 ((A0.setP 0 0).setS 1 0) d5 = true := rfl
private def d1_l0 : List DesubTree := d5 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl st_3326 (A0.setP 0 0) 1 T 0 d1_l0 = true := checkDesubChildren_cons_of d5_ok d1_l1_ok
private def d1 : DesubTree := BS 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl st_3326 (A0.setP 0 0) d1 = true := checkDesubTree_branchS_of rfl d1_l0_ok
private def d0_l0 : List DesubTree := d1 :: d0_tl
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl st_3326 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl st_3326 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private theorem st_3326_ok : ∃ st mv, certSigmaS10Tbl.get 3326 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3326) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_3327 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d6_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d6_tl_ok : checkDesubChildren certSigmaS10Tbl st_3327 A0 0 F 1 d6_tl = true := rfl
private def d7_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 751 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 752 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d7_tl_ok : checkDesubChildren certSigmaS10Tbl st_3327 (A0.setP 0 0) 0 T 4 d7_tl = true := rfl
private def d8 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 749 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 750 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d8_ok : checkDesubTree certSigmaS10Tbl st_3327 ((A0.setP 0 0).setS 0 3) d8 = true := rfl
private def d7_l3 : List DesubTree := d8 :: d7_tl
private theorem d7_l3_ok : checkDesubChildren certSigmaS10Tbl st_3327 (A0.setP 0 0) 0 T 3 d7_l3 = true := checkDesubChildren_cons_of d8_ok d7_tl_ok
private def d9 : DesubTree := (DL 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl st_3327 ((A0.setP 0 0).setS 0 2) d9 = true := rfl
private def d7_l2 : List DesubTree := d9 :: d7_l3
private theorem d7_l2_ok : checkDesubChildren certSigmaS10Tbl st_3327 (A0.setP 0 0) 0 T 2 d7_l2 = true := checkDesubChildren_cons_of d9_ok d7_l3_ok
private def d10 : DesubTree := (DL 0)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl st_3327 ((A0.setP 0 0).setS 0 1) d10 = true := rfl
private def d7_l1 : List DesubTree := d10 :: d7_l2
private theorem d7_l1_ok : checkDesubChildren certSigmaS10Tbl st_3327 (A0.setP 0 0) 0 T 1 d7_l1 = true := checkDesubChildren_cons_of d10_ok d7_l2_ok
private def d11 : DesubTree := (DL 0)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl st_3327 ((A0.setP 0 0).setS 0 0) d11 = true := rfl
private def d7_l0 : List DesubTree := d11 :: d7_l1
private theorem d7_l0_ok : checkDesubChildren certSigmaS10Tbl st_3327 (A0.setP 0 0) 0 T 0 d7_l0 = true := checkDesubChildren_cons_of d11_ok d7_l1_ok
private def d7 : DesubTree := BS 0 d7_l0
private theorem d7_ok : checkDesubTree certSigmaS10Tbl st_3327 (A0.setP 0 0) d7 = true := checkDesubTree_branchS_of rfl d7_l0_ok
private def d6_l0 : List DesubTree := d7 :: d6_tl
private theorem d6_l0_ok : checkDesubChildren certSigmaS10Tbl st_3327 A0 0 F 0 d6_l0 = true := checkDesubChildren_cons_of d7_ok d6_tl_ok
private def d6 : DesubTree := BP 0 d6_l0
private theorem d6_ok : checkDesubTree certSigmaS10Tbl st_3327 A0 d6 = true := checkDesubTree_branchP_of rfl d6_l0_ok
private theorem st_3327_ok : ∃ st mv, certSigmaS10Tbl.get 3327 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3327) (mv := MD d6) rfl (checkSigmaMove_desub_of rfl d6_ok)

private def st_3328 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d12_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d12_tl_ok : checkDesubChildren certSigmaS10Tbl st_3328 A0 0 F 1 d12_tl = true := rfl
private def d13_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3691 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3692 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d13_tl_ok : checkDesubChildren certSigmaS10Tbl st_3328 (A0.setP 0 0) 0 T 4 d13_tl = true := rfl
private def d14 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3689 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3690 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d14_ok : checkDesubTree certSigmaS10Tbl st_3328 ((A0.setP 0 0).setS 0 3) d14 = true := rfl
private def d13_l3 : List DesubTree := d14 :: d13_tl
private theorem d13_l3_ok : checkDesubChildren certSigmaS10Tbl st_3328 (A0.setP 0 0) 0 T 3 d13_l3 = true := checkDesubChildren_cons_of d14_ok d13_tl_ok
private def d15 : DesubTree := (DL 0)
private theorem d15_ok : checkDesubTree certSigmaS10Tbl st_3328 ((A0.setP 0 0).setS 0 2) d15 = true := rfl
private def d13_l2 : List DesubTree := d15 :: d13_l3
private theorem d13_l2_ok : checkDesubChildren certSigmaS10Tbl st_3328 (A0.setP 0 0) 0 T 2 d13_l2 = true := checkDesubChildren_cons_of d15_ok d13_l3_ok
private def d16 : DesubTree := (DL 0)
private theorem d16_ok : checkDesubTree certSigmaS10Tbl st_3328 ((A0.setP 0 0).setS 0 1) d16 = true := rfl
private def d13_l1 : List DesubTree := d16 :: d13_l2
private theorem d13_l1_ok : checkDesubChildren certSigmaS10Tbl st_3328 (A0.setP 0 0) 0 T 1 d13_l1 = true := checkDesubChildren_cons_of d16_ok d13_l2_ok
private def d17 : DesubTree := (DL 0)
private theorem d17_ok : checkDesubTree certSigmaS10Tbl st_3328 ((A0.setP 0 0).setS 0 0) d17 = true := rfl
private def d13_l0 : List DesubTree := d17 :: d13_l1
private theorem d13_l0_ok : checkDesubChildren certSigmaS10Tbl st_3328 (A0.setP 0 0) 0 T 0 d13_l0 = true := checkDesubChildren_cons_of d17_ok d13_l1_ok
private def d13 : DesubTree := BS 0 d13_l0
private theorem d13_ok : checkDesubTree certSigmaS10Tbl st_3328 (A0.setP 0 0) d13 = true := checkDesubTree_branchS_of rfl d13_l0_ok
private def d12_l0 : List DesubTree := d13 :: d12_tl
private theorem d12_l0_ok : checkDesubChildren certSigmaS10Tbl st_3328 A0 0 F 0 d12_l0 = true := checkDesubChildren_cons_of d13_ok d12_tl_ok
private def d12 : DesubTree := BP 0 d12_l0
private theorem d12_ok : checkDesubTree certSigmaS10Tbl st_3328 A0 d12 = true := checkDesubTree_branchP_of rfl d12_l0_ok
private theorem st_3328_ok : ∃ st mv, certSigmaS10Tbl.get 3328 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3328) (mv := MD d12) rfl (checkSigmaMove_desub_of rfl d12_ok)

private def sl0 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3693 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3694 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 3329 sl0 = true := rfl

private def st_3330 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d18_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS10Tbl st_3330 A0 0 F 1 d18_tl = true := rfl
private def d19_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1439 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS10Tbl st_3330 (A0.setP 0 0) 1 T 4 d19_tl = true := rfl
private def d20 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1434 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d20_ok : checkDesubTree certSigmaS10Tbl st_3330 ((A0.setP 0 0).setS 1 3) d20 = true := rfl
private def d19_l3 : List DesubTree := d20 :: d19_tl
private theorem d19_l3_ok : checkDesubChildren certSigmaS10Tbl st_3330 (A0.setP 0 0) 1 T 3 d19_l3 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DG 3 0)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl st_3330 ((A0.setP 0 0).setS 1 2) d21 = true := rfl
private def d19_l2 : List DesubTree := d21 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS10Tbl st_3330 (A0.setP 0 0) 1 T 2 d19_l2 = true := checkDesubChildren_cons_of d21_ok d19_l3_ok
private def d22 : DesubTree := (DG 3 0)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl st_3330 ((A0.setP 0 0).setS 1 1) d22 = true := rfl
private def d19_l1 : List DesubTree := d22 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS10Tbl st_3330 (A0.setP 0 0) 1 T 1 d19_l1 = true := checkDesubChildren_cons_of d22_ok d19_l2_ok
private def d23 : DesubTree := (DG 3 0)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl st_3330 ((A0.setP 0 0).setS 1 0) d23 = true := rfl
private def d19_l0 : List DesubTree := d23 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS10Tbl st_3330 (A0.setP 0 0) 1 T 0 d19_l0 = true := checkDesubChildren_cons_of d23_ok d19_l1_ok
private def d19 : DesubTree := BS 1 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS10Tbl st_3330 (A0.setP 0 0) d19 = true := checkDesubTree_branchS_of rfl d19_l0_ok
private def d18_l0 : List DesubTree := d19 :: d18_tl
private theorem d18_l0_ok : checkDesubChildren certSigmaS10Tbl st_3330 A0 0 F 0 d18_l0 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d18 : DesubTree := BP 0 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS10Tbl st_3330 A0 d18 = true := checkDesubTree_branchP_of rfl d18_l0_ok
private theorem st_3330_ok : ∃ st mv, certSigmaS10Tbl.get 3330 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3330) (mv := MD d18) rfl (checkSigmaMove_desub_of rfl d18_ok)

private def sl1 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3697 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3698 0 0 0 0 [0,2,1,4,3])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3699 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2342 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 3331 sl1 = true := rfl

private def st_3333 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d24_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d24_tl_ok : checkDesubChildren certSigmaS10Tbl st_3333 A0 0 F 1 d24_tl = true := rfl
private def d25_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d25_tl_ok : checkDesubChildren certSigmaS10Tbl st_3333 (A0.setP 0 0) 1 T 6 d25_tl = true := rfl
private def d26_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d26_tl_ok : checkDesubChildren certSigmaS10Tbl st_3333 ((A0.setP 0 0).setS 1 5) 2 F 1 d26_tl = true := rfl
private def d27_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 978 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d27_tl_ok : checkDesubChildren certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d27_tl = true := rfl
private def d28 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 939 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 952 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d28_ok : checkDesubTree certSigmaS10Tbl st_3333 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d28 = true := rfl
private def d27_l3 : List DesubTree := d28 :: d27_tl
private theorem d27_l3_ok : checkDesubChildren certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d27_l3 = true := checkDesubChildren_cons_of d28_ok d27_tl_ok
private def d29 : DesubTree := (DL 0)
private theorem d29_ok : checkDesubTree certSigmaS10Tbl st_3333 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d29 = true := rfl
private def d27_l2 : List DesubTree := d29 :: d27_l3
private theorem d27_l2_ok : checkDesubChildren certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d27_l2 = true := checkDesubChildren_cons_of d29_ok d27_l3_ok
private def d30 : DesubTree := (DL 0)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl st_3333 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d30 = true := rfl
private def d27_l1 : List DesubTree := d30 :: d27_l2
private theorem d27_l1_ok : checkDesubChildren certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d27_l1 = true := checkDesubChildren_cons_of d30_ok d27_l2_ok
private def d31 : DesubTree := (DL 0)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl st_3333 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d31 = true := rfl
private def d27_l0 : List DesubTree := d31 :: d27_l1
private theorem d27_l0_ok : checkDesubChildren certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d27_l0 = true := checkDesubChildren_cons_of d31_ok d27_l1_ok
private def d27 : DesubTree := BS 0 d27_l0
private theorem d27_ok : checkDesubTree certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 5).setP 2 0) d27 = true := checkDesubTree_branchS_of rfl d27_l0_ok
private def d26_l0 : List DesubTree := d27 :: d26_tl
private theorem d26_l0_ok : checkDesubChildren certSigmaS10Tbl st_3333 ((A0.setP 0 0).setS 1 5) 2 F 0 d26_l0 = true := checkDesubChildren_cons_of d27_ok d26_tl_ok
private def d26 : DesubTree := BP 2 d26_l0
private theorem d26_ok : checkDesubTree certSigmaS10Tbl st_3333 ((A0.setP 0 0).setS 1 5) d26 = true := checkDesubTree_branchP_of rfl d26_l0_ok
private def d25_l5 : List DesubTree := d26 :: d25_tl
private theorem d25_l5_ok : checkDesubChildren certSigmaS10Tbl st_3333 (A0.setP 0 0) 1 T 5 d25_l5 = true := checkDesubChildren_cons_of d26_ok d25_tl_ok
private def d32 : DesubTree := (DG 2 0)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl st_3333 ((A0.setP 0 0).setS 1 4) d32 = true := rfl
private def d25_l4 : List DesubTree := d32 :: d25_l5
private theorem d25_l4_ok : checkDesubChildren certSigmaS10Tbl st_3333 (A0.setP 0 0) 1 T 4 d25_l4 = true := checkDesubChildren_cons_of d32_ok d25_l5_ok
private def d33_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d33_tl_ok : checkDesubChildren certSigmaS10Tbl st_3333 ((A0.setP 0 0).setS 1 3) 2 F 1 d33_tl = true := rfl
private def d34_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 965 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3702 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d34_tl_ok : checkDesubChildren certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d34_tl = true := rfl
private def d35 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 3701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d35_ok : checkDesubTree certSigmaS10Tbl st_3333 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d35 = true := rfl
private def d34_l3 : List DesubTree := d35 :: d34_tl
private theorem d34_l3_ok : checkDesubChildren certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d34_l3 = true := checkDesubChildren_cons_of d35_ok d34_tl_ok
private def d36 : DesubTree := (DL 0)
private theorem d36_ok : checkDesubTree certSigmaS10Tbl st_3333 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d36 = true := rfl
private def d34_l2 : List DesubTree := d36 :: d34_l3
private theorem d34_l2_ok : checkDesubChildren certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d34_l2 = true := checkDesubChildren_cons_of d36_ok d34_l3_ok
private def d37 : DesubTree := (DL 0)
private theorem d37_ok : checkDesubTree certSigmaS10Tbl st_3333 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d37 = true := rfl
private def d34_l1 : List DesubTree := d37 :: d34_l2
private theorem d34_l1_ok : checkDesubChildren certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d34_l1 = true := checkDesubChildren_cons_of d37_ok d34_l2_ok
private def d38 : DesubTree := (DL 0)
private theorem d38_ok : checkDesubTree certSigmaS10Tbl st_3333 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d38 = true := rfl
private def d34_l0 : List DesubTree := d38 :: d34_l1
private theorem d34_l0_ok : checkDesubChildren certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d34_l0 = true := checkDesubChildren_cons_of d38_ok d34_l1_ok
private def d34 : DesubTree := BS 0 d34_l0
private theorem d34_ok : checkDesubTree certSigmaS10Tbl st_3333 (((A0.setP 0 0).setS 1 3).setP 2 0) d34 = true := checkDesubTree_branchS_of rfl d34_l0_ok
private def d33_l0 : List DesubTree := d34 :: d33_tl
private theorem d33_l0_ok : checkDesubChildren certSigmaS10Tbl st_3333 ((A0.setP 0 0).setS 1 3) 2 F 0 d33_l0 = true := checkDesubChildren_cons_of d34_ok d33_tl_ok
private def d33 : DesubTree := BP 2 d33_l0
private theorem d33_ok : checkDesubTree certSigmaS10Tbl st_3333 ((A0.setP 0 0).setS 1 3) d33 = true := checkDesubTree_branchP_of rfl d33_l0_ok
private def d25_l3 : List DesubTree := d33 :: d25_l4
private theorem d25_l3_ok : checkDesubChildren certSigmaS10Tbl st_3333 (A0.setP 0 0) 1 T 3 d25_l3 = true := checkDesubChildren_cons_of d33_ok d25_l4_ok
private def d39 : DesubTree := (DG 2 0)
private theorem d39_ok : checkDesubTree certSigmaS10Tbl st_3333 ((A0.setP 0 0).setS 1 2) d39 = true := rfl
private def d25_l2 : List DesubTree := d39 :: d25_l3
private theorem d25_l2_ok : checkDesubChildren certSigmaS10Tbl st_3333 (A0.setP 0 0) 1 T 2 d25_l2 = true := checkDesubChildren_cons_of d39_ok d25_l3_ok
private def d40 : DesubTree := (DG 2 0)
private theorem d40_ok : checkDesubTree certSigmaS10Tbl st_3333 ((A0.setP 0 0).setS 1 1) d40 = true := rfl
private def d25_l1 : List DesubTree := d40 :: d25_l2
private theorem d25_l1_ok : checkDesubChildren certSigmaS10Tbl st_3333 (A0.setP 0 0) 1 T 1 d25_l1 = true := checkDesubChildren_cons_of d40_ok d25_l2_ok
private def d41 : DesubTree := (DG 2 0)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl st_3333 ((A0.setP 0 0).setS 1 0) d41 = true := rfl
private def d25_l0 : List DesubTree := d41 :: d25_l1
private theorem d25_l0_ok : checkDesubChildren certSigmaS10Tbl st_3333 (A0.setP 0 0) 1 T 0 d25_l0 = true := checkDesubChildren_cons_of d41_ok d25_l1_ok
private def d25 : DesubTree := BS 1 d25_l0
private theorem d25_ok : checkDesubTree certSigmaS10Tbl st_3333 (A0.setP 0 0) d25 = true := checkDesubTree_branchS_of rfl d25_l0_ok
private def d24_l0 : List DesubTree := d25 :: d24_tl
private theorem d24_l0_ok : checkDesubChildren certSigmaS10Tbl st_3333 A0 0 F 0 d24_l0 = true := checkDesubChildren_cons_of d25_ok d24_tl_ok
private def d24 : DesubTree := BP 0 d24_l0
private theorem d24_ok : checkDesubTree certSigmaS10Tbl st_3333 A0 d24 = true := checkDesubTree_branchP_of rfl d24_l0_ok
private theorem st_3333_ok : ∃ st mv, certSigmaS10Tbl.get 3333 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3333) (mv := MD d24) rfl (checkSigmaMove_desub_of rfl d24_ok)

private def st_3334 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d42_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d42_tl_ok : checkDesubChildren certSigmaS10Tbl st_3334 A0 0 F 1 d42_tl = true := rfl
private def d43_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3704 1 0 0 0 [5,6,7,8,1,0,4,3,2])),(DG 4 0),(DN (SW 3705 0 1 0 0 [1,0,3,2,4,6,5,8,7])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)]
private theorem d43_tl_ok : checkDesubChildren certSigmaS10Tbl st_3334 (A0.setP 0 0) 0 T 4 d43_tl = true := rfl
private def d44 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1339 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3703 0 1 0 0 [0,1,2,3,4,6,5,8,7])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d44_ok : checkDesubTree certSigmaS10Tbl st_3334 ((A0.setP 0 0).setS 0 3) d44 = true := rfl
private def d43_l3 : List DesubTree := d44 :: d43_tl
private theorem d43_l3_ok : checkDesubChildren certSigmaS10Tbl st_3334 (A0.setP 0 0) 0 T 3 d43_l3 = true := checkDesubChildren_cons_of d44_ok d43_tl_ok
private def d45 : DesubTree := (DL 0)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl st_3334 ((A0.setP 0 0).setS 0 2) d45 = true := rfl
private def d43_l2 : List DesubTree := d45 :: d43_l3
private theorem d43_l2_ok : checkDesubChildren certSigmaS10Tbl st_3334 (A0.setP 0 0) 0 T 2 d43_l2 = true := checkDesubChildren_cons_of d45_ok d43_l3_ok
private def d46 : DesubTree := (DL 0)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl st_3334 ((A0.setP 0 0).setS 0 1) d46 = true := rfl
private def d43_l1 : List DesubTree := d46 :: d43_l2
private theorem d43_l1_ok : checkDesubChildren certSigmaS10Tbl st_3334 (A0.setP 0 0) 0 T 1 d43_l1 = true := checkDesubChildren_cons_of d46_ok d43_l2_ok
private def d47 : DesubTree := (DL 0)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl st_3334 ((A0.setP 0 0).setS 0 0) d47 = true := rfl
private def d43_l0 : List DesubTree := d47 :: d43_l1
private theorem d43_l0_ok : checkDesubChildren certSigmaS10Tbl st_3334 (A0.setP 0 0) 0 T 0 d43_l0 = true := checkDesubChildren_cons_of d47_ok d43_l1_ok
private def d43 : DesubTree := BS 0 d43_l0
private theorem d43_ok : checkDesubTree certSigmaS10Tbl st_3334 (A0.setP 0 0) d43 = true := checkDesubTree_branchS_of rfl d43_l0_ok
private def d42_l0 : List DesubTree := d43 :: d42_tl
private theorem d42_l0_ok : checkDesubChildren certSigmaS10Tbl st_3334 A0 0 F 0 d42_l0 = true := checkDesubChildren_cons_of d43_ok d42_tl_ok
private def d42 : DesubTree := BP 0 d42_l0
private theorem d42_ok : checkDesubTree certSigmaS10Tbl st_3334 A0 d42 = true := checkDesubTree_branchP_of rfl d42_l0_ok
private theorem st_3334_ok : ∃ st mv, certSigmaS10Tbl.get 3334 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3334) (mv := MD d42) rfl (checkSigmaMove_desub_of rfl d42_ok)

private def st_3335 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d48_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d48_tl_ok : checkDesubChildren certSigmaS10Tbl st_3335 A0 0 F 1 d48_tl = true := rfl
private def d49_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3711 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1329 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d49_tl_ok : checkDesubChildren certSigmaS10Tbl st_3335 (A0.setP 0 0) 1 T 4 d49_tl = true := rfl
private def d50 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3710 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3712 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d50_ok : checkDesubTree certSigmaS10Tbl st_3335 ((A0.setP 0 0).setS 1 3) d50 = true := rfl
private def d49_l3 : List DesubTree := d50 :: d49_tl
private theorem d49_l3_ok : checkDesubChildren certSigmaS10Tbl st_3335 (A0.setP 0 0) 1 T 3 d49_l3 = true := checkDesubChildren_cons_of d50_ok d49_tl_ok
private def d51 : DesubTree := (DG 3 0)
private theorem d51_ok : checkDesubTree certSigmaS10Tbl st_3335 ((A0.setP 0 0).setS 1 2) d51 = true := rfl
private def d49_l2 : List DesubTree := d51 :: d49_l3
private theorem d49_l2_ok : checkDesubChildren certSigmaS10Tbl st_3335 (A0.setP 0 0) 1 T 2 d49_l2 = true := checkDesubChildren_cons_of d51_ok d49_l3_ok
private def d52 : DesubTree := (DG 3 0)
private theorem d52_ok : checkDesubTree certSigmaS10Tbl st_3335 ((A0.setP 0 0).setS 1 1) d52 = true := rfl
private def d49_l1 : List DesubTree := d52 :: d49_l2
private theorem d49_l1_ok : checkDesubChildren certSigmaS10Tbl st_3335 (A0.setP 0 0) 1 T 1 d49_l1 = true := checkDesubChildren_cons_of d52_ok d49_l2_ok
private def d53 : DesubTree := (DG 3 0)
private theorem d53_ok : checkDesubTree certSigmaS10Tbl st_3335 ((A0.setP 0 0).setS 1 0) d53 = true := rfl
private def d49_l0 : List DesubTree := d53 :: d49_l1
private theorem d49_l0_ok : checkDesubChildren certSigmaS10Tbl st_3335 (A0.setP 0 0) 1 T 0 d49_l0 = true := checkDesubChildren_cons_of d53_ok d49_l1_ok
private def d49 : DesubTree := BS 1 d49_l0
private theorem d49_ok : checkDesubTree certSigmaS10Tbl st_3335 (A0.setP 0 0) d49 = true := checkDesubTree_branchS_of rfl d49_l0_ok
private def d48_l0 : List DesubTree := d49 :: d48_tl
private theorem d48_l0_ok : checkDesubChildren certSigmaS10Tbl st_3335 A0 0 F 0 d48_l0 = true := checkDesubChildren_cons_of d49_ok d48_tl_ok
private def d48 : DesubTree := BP 0 d48_l0
private theorem d48_ok : checkDesubTree certSigmaS10Tbl st_3335 A0 d48 = true := checkDesubTree_branchP_of rfl d48_l0_ok
private theorem st_3335_ok : ∃ st mv, certSigmaS10Tbl.get 3335 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3335) (mv := MD d48) rfl (checkSigmaMove_desub_of rfl d48_ok)

private def sl2 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3713 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3714 0 0 0 0 [1,0,2,4,3])),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 3336 sl2 = true := rfl

private def st_3337 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d54_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d54_tl_ok : checkDesubChildren certSigmaS10Tbl st_3337 A0 0 F 1 d54_tl = true := rfl
private def d55_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3709 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d55_tl_ok : checkDesubChildren certSigmaS10Tbl st_3337 (A0.setP 0 0) 1 T 4 d55_tl = true := rfl
private def d56 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3708 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d56_ok : checkDesubTree certSigmaS10Tbl st_3337 ((A0.setP 0 0).setS 1 3) d56 = true := rfl
private def d55_l3 : List DesubTree := d56 :: d55_tl
private theorem d55_l3_ok : checkDesubChildren certSigmaS10Tbl st_3337 (A0.setP 0 0) 1 T 3 d55_l3 = true := checkDesubChildren_cons_of d56_ok d55_tl_ok
private def d57 : DesubTree := (DG 3 0)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl st_3337 ((A0.setP 0 0).setS 1 2) d57 = true := rfl
private def d55_l2 : List DesubTree := d57 :: d55_l3
private theorem d55_l2_ok : checkDesubChildren certSigmaS10Tbl st_3337 (A0.setP 0 0) 1 T 2 d55_l2 = true := checkDesubChildren_cons_of d57_ok d55_l3_ok
private def d58 : DesubTree := (DG 3 0)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl st_3337 ((A0.setP 0 0).setS 1 1) d58 = true := rfl
private def d55_l1 : List DesubTree := d58 :: d55_l2
private theorem d55_l1_ok : checkDesubChildren certSigmaS10Tbl st_3337 (A0.setP 0 0) 1 T 1 d55_l1 = true := checkDesubChildren_cons_of d58_ok d55_l2_ok
private def d59 : DesubTree := (DG 3 0)
private theorem d59_ok : checkDesubTree certSigmaS10Tbl st_3337 ((A0.setP 0 0).setS 1 0) d59 = true := rfl
private def d55_l0 : List DesubTree := d59 :: d55_l1
private theorem d55_l0_ok : checkDesubChildren certSigmaS10Tbl st_3337 (A0.setP 0 0) 1 T 0 d55_l0 = true := checkDesubChildren_cons_of d59_ok d55_l1_ok
private def d55 : DesubTree := BS 1 d55_l0
private theorem d55_ok : checkDesubTree certSigmaS10Tbl st_3337 (A0.setP 0 0) d55 = true := checkDesubTree_branchS_of rfl d55_l0_ok
private def d54_l0 : List DesubTree := d55 :: d54_tl
private theorem d54_l0_ok : checkDesubChildren certSigmaS10Tbl st_3337 A0 0 F 0 d54_l0 = true := checkDesubChildren_cons_of d55_ok d54_tl_ok
private def d54 : DesubTree := BP 0 d54_l0
private theorem d54_ok : checkDesubTree certSigmaS10Tbl st_3337 A0 d54 = true := checkDesubTree_branchP_of rfl d54_l0_ok
private theorem st_3337_ok : ∃ st mv, certSigmaS10Tbl.get 3337 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3337) (mv := MD d54) rfl (checkSigmaMove_desub_of rfl d54_ok)

private def st_3338 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d60_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d60_tl_ok : checkDesubChildren certSigmaS10Tbl st_3338 A0 0 T 6 d60_tl = true := rfl
private def d61_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d61_tl_ok : checkDesubChildren certSigmaS10Tbl st_3338 (A0.setS 0 5) 1 F 1 d61_tl = true := rfl
private def d62_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DL 7),(DG 6 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(BP 2 [(DN (SW 757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d62_tl_ok : checkDesubChildren certSigmaS10Tbl st_3338 ((A0.setS 0 5).setP 1 0) 2 T 0 d62_tl = true := rfl
private def d62 : DesubTree := BS 2 d62_tl
private theorem d62_ok : checkDesubTree certSigmaS10Tbl st_3338 ((A0.setS 0 5).setP 1 0) d62 = true := checkDesubTree_branchS_of rfl d62_tl_ok
private def d61_l0 : List DesubTree := d62 :: d61_tl
private theorem d61_l0_ok : checkDesubChildren certSigmaS10Tbl st_3338 (A0.setS 0 5) 1 F 0 d61_l0 = true := checkDesubChildren_cons_of d62_ok d61_tl_ok
private def d61 : DesubTree := BP 1 d61_l0
private theorem d61_ok : checkDesubTree certSigmaS10Tbl st_3338 (A0.setS 0 5) d61 = true := checkDesubTree_branchP_of rfl d61_l0_ok
private def d60_l5 : List DesubTree := d61 :: d60_tl
private theorem d60_l5_ok : checkDesubChildren certSigmaS10Tbl st_3338 A0 0 T 5 d60_l5 = true := checkDesubChildren_cons_of d61_ok d60_tl_ok
private def d63 : DesubTree := (DL 0)
private theorem d63_ok : checkDesubTree certSigmaS10Tbl st_3338 (A0.setS 0 4) d63 = true := rfl
private def d60_l4 : List DesubTree := d63 :: d60_l5
private theorem d60_l4_ok : checkDesubChildren certSigmaS10Tbl st_3338 A0 0 T 4 d60_l4 = true := checkDesubChildren_cons_of d63_ok d60_l5_ok
private def d64 : DesubTree := (DL 0)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl st_3338 (A0.setS 0 3) d64 = true := rfl
private def d60_l3 : List DesubTree := d64 :: d60_l4
private theorem d60_l3_ok : checkDesubChildren certSigmaS10Tbl st_3338 A0 0 T 3 d60_l3 = true := checkDesubChildren_cons_of d64_ok d60_l4_ok
private def d65 : DesubTree := (DL 0)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl st_3338 (A0.setS 0 2) d65 = true := rfl
private def d60_l2 : List DesubTree := d65 :: d60_l3
private theorem d60_l2_ok : checkDesubChildren certSigmaS10Tbl st_3338 A0 0 T 2 d60_l2 = true := checkDesubChildren_cons_of d65_ok d60_l3_ok
private def d66 : DesubTree := (DL 0)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl st_3338 (A0.setS 0 1) d66 = true := rfl
private def d60_l1 : List DesubTree := d66 :: d60_l2
private theorem d60_l1_ok : checkDesubChildren certSigmaS10Tbl st_3338 A0 0 T 1 d60_l1 = true := checkDesubChildren_cons_of d66_ok d60_l2_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl st_3338 (A0.setS 0 0) d67 = true := rfl
private def d60_l0 : List DesubTree := d67 :: d60_l1
private theorem d60_l0_ok : checkDesubChildren certSigmaS10Tbl st_3338 A0 0 T 0 d60_l0 = true := checkDesubChildren_cons_of d67_ok d60_l1_ok
private def d60 : DesubTree := BS 0 d60_l0
private theorem d60_ok : checkDesubTree certSigmaS10Tbl st_3338 A0 d60 = true := checkDesubTree_branchS_of rfl d60_l0_ok
private theorem st_3338_ok : ∃ st mv, certSigmaS10Tbl.get 3338 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3338) (mv := MD d60) rfl (checkSigmaMove_desub_of rfl d60_ok)

private def st_3339 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d68_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DN (SW 758 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d68_tl_ok : checkDesubChildren certSigmaS10Tbl st_3339 A0 0 T 0 d68_tl = true := rfl
private def d68 : DesubTree := BS 0 d68_tl
private theorem d68_ok : checkDesubTree certSigmaS10Tbl st_3339 A0 d68 = true := checkDesubTree_branchS_of rfl d68_tl_ok
private theorem st_3339_ok : ∃ st mv, certSigmaS10Tbl.get 3339 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3339) (mv := MD d68) rfl (checkSigmaMove_desub_of rfl d68_ok)

private def st_3340 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d69_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DN (SW 759 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d69_tl_ok : checkDesubChildren certSigmaS10Tbl st_3340 A0 0 T 0 d69_tl = true := rfl
private def d69 : DesubTree := BS 0 d69_tl
private theorem d69_ok : checkDesubTree certSigmaS10Tbl st_3340 A0 d69 = true := checkDesubTree_branchS_of rfl d69_tl_ok
private theorem st_3340_ok : ∃ st mv, certSigmaS10Tbl.get 3340 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3340) (mv := MD d69) rfl (checkSigmaMove_desub_of rfl d69_ok)

private def st_3341 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 15)
private def d70_tl : List DesubTree := [(DR 0)]
private theorem d70_tl_ok : checkDesubChildren certSigmaS10Tbl st_3341 A0 0 F 8 d70_tl = true := rfl
private def d71_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d71_tl_ok : checkDesubChildren certSigmaS10Tbl st_3341 (A0.setP 0 7) 1 T 7 d71_tl = true := rfl
private def d72_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d72_tl_ok : checkDesubChildren certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 6) 3 F 5 d72_tl = true := rfl
private def d73_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d73_tl_ok : checkDesubChildren certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 7 d73_tl = true := rfl
private def d74_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 678 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]
private theorem d74_tl_ok : checkDesubChildren certSigmaS10Tbl st_3341 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 6) 1 F 0 d74_tl = true := rfl
private def d74 : DesubTree := BP 1 d74_tl
private theorem d74_ok : checkDesubTree certSigmaS10Tbl st_3341 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 6) d74 = true := checkDesubTree_branchP_of rfl d74_tl_ok
private def d73_l6 : List DesubTree := d74 :: d73_tl
private theorem d73_l6_ok : checkDesubChildren certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 6 d73_l6 = true := checkDesubChildren_cons_of d74_ok d73_tl_ok
private def d75 : DesubTree := (DG 1 0)
private theorem d75_ok : checkDesubTree certSigmaS10Tbl st_3341 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 5) d75 = true := rfl
private def d73_l5 : List DesubTree := d75 :: d73_l6
private theorem d73_l5_ok : checkDesubChildren certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 5 d73_l5 = true := checkDesubChildren_cons_of d75_ok d73_l6_ok
private def d76 : DesubTree := (DG 1 0)
private theorem d76_ok : checkDesubTree certSigmaS10Tbl st_3341 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 4) d76 = true := rfl
private def d73_l4 : List DesubTree := d76 :: d73_l5
private theorem d73_l4_ok : checkDesubChildren certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 4 d73_l4 = true := checkDesubChildren_cons_of d76_ok d73_l5_ok
private def d77 : DesubTree := (DG 1 0)
private theorem d77_ok : checkDesubTree certSigmaS10Tbl st_3341 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 3) d77 = true := rfl
private def d73_l3 : List DesubTree := d77 :: d73_l4
private theorem d73_l3_ok : checkDesubChildren certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 3 d73_l3 = true := checkDesubChildren_cons_of d77_ok d73_l4_ok
private def d78 : DesubTree := (DG 1 0)
private theorem d78_ok : checkDesubTree certSigmaS10Tbl st_3341 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 2) d78 = true := rfl
private def d73_l2 : List DesubTree := d78 :: d73_l3
private theorem d73_l2_ok : checkDesubChildren certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 2 d73_l2 = true := checkDesubChildren_cons_of d78_ok d73_l3_ok
private def d79 : DesubTree := (DG 1 0)
private theorem d79_ok : checkDesubTree certSigmaS10Tbl st_3341 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 1) d79 = true := rfl
private def d73_l1 : List DesubTree := d79 :: d73_l2
private theorem d73_l1_ok : checkDesubChildren certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 1 d73_l1 = true := checkDesubChildren_cons_of d79_ok d73_l2_ok
private def d80 : DesubTree := (DG 1 0)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl st_3341 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 0) d80 = true := rfl
private def d73_l0 : List DesubTree := d80 :: d73_l1
private theorem d73_l0_ok : checkDesubChildren certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 0 d73_l0 = true := checkDesubChildren_cons_of d80_ok d73_l1_ok
private def d73 : DesubTree := BS 2 d73_l0
private theorem d73_ok : checkDesubTree certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 4) d73 = true := checkDesubTree_branchS_of rfl d73_l0_ok
private def d72_l4 : List DesubTree := d73 :: d72_tl
private theorem d72_l4_ok : checkDesubChildren certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 6) 3 F 4 d72_l4 = true := checkDesubChildren_cons_of d73_ok d72_tl_ok
private def d81 : DesubTree := (DG 5 1)
private theorem d81_ok : checkDesubTree certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 3) d81 = true := rfl
private def d72_l3 : List DesubTree := d81 :: d72_l4
private theorem d72_l3_ok : checkDesubChildren certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 6) 3 F 3 d72_l3 = true := checkDesubChildren_cons_of d81_ok d72_l4_ok
private def d82 : DesubTree := (DG 5 1)
private theorem d82_ok : checkDesubTree certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 2) d82 = true := rfl
private def d72_l2 : List DesubTree := d82 :: d72_l3
private theorem d72_l2_ok : checkDesubChildren certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 6) 3 F 2 d72_l2 = true := checkDesubChildren_cons_of d82_ok d72_l3_ok
private def d83 : DesubTree := (DG 5 1)
private theorem d83_ok : checkDesubTree certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 1) d83 = true := rfl
private def d72_l1 : List DesubTree := d83 :: d72_l2
private theorem d72_l1_ok : checkDesubChildren certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 6) 3 F 1 d72_l1 = true := checkDesubChildren_cons_of d83_ok d72_l2_ok
private def d84 : DesubTree := (DG 5 1)
private theorem d84_ok : checkDesubTree certSigmaS10Tbl st_3341 (((A0.setP 0 7).setS 1 6).setP 3 0) d84 = true := rfl
private def d72_l0 : List DesubTree := d84 :: d72_l1
private theorem d72_l0_ok : checkDesubChildren certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 6) 3 F 0 d72_l0 = true := checkDesubChildren_cons_of d84_ok d72_l1_ok
private def d72 : DesubTree := BP 3 d72_l0
private theorem d72_ok : checkDesubTree certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 6) d72 = true := checkDesubTree_branchP_of rfl d72_l0_ok
private def d71_l6 : List DesubTree := d72 :: d71_tl
private theorem d71_l6_ok : checkDesubChildren certSigmaS10Tbl st_3341 (A0.setP 0 7) 1 T 6 d71_l6 = true := checkDesubChildren_cons_of d72_ok d71_tl_ok
private def d85 : DesubTree := (DG 0 0)
private theorem d85_ok : checkDesubTree certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 5) d85 = true := rfl
private def d71_l5 : List DesubTree := d85 :: d71_l6
private theorem d71_l5_ok : checkDesubChildren certSigmaS10Tbl st_3341 (A0.setP 0 7) 1 T 5 d71_l5 = true := checkDesubChildren_cons_of d85_ok d71_l6_ok
private def d86 : DesubTree := (DG 0 0)
private theorem d86_ok : checkDesubTree certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 4) d86 = true := rfl
private def d71_l4 : List DesubTree := d86 :: d71_l5
private theorem d71_l4_ok : checkDesubChildren certSigmaS10Tbl st_3341 (A0.setP 0 7) 1 T 4 d71_l4 = true := checkDesubChildren_cons_of d86_ok d71_l5_ok
private def d87 : DesubTree := (DG 0 0)
private theorem d87_ok : checkDesubTree certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 3) d87 = true := rfl
private def d71_l3 : List DesubTree := d87 :: d71_l4
private theorem d71_l3_ok : checkDesubChildren certSigmaS10Tbl st_3341 (A0.setP 0 7) 1 T 3 d71_l3 = true := checkDesubChildren_cons_of d87_ok d71_l4_ok
private def d88 : DesubTree := (DG 0 0)
private theorem d88_ok : checkDesubTree certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 2) d88 = true := rfl
private def d71_l2 : List DesubTree := d88 :: d71_l3
private theorem d71_l2_ok : checkDesubChildren certSigmaS10Tbl st_3341 (A0.setP 0 7) 1 T 2 d71_l2 = true := checkDesubChildren_cons_of d88_ok d71_l3_ok
private def d89 : DesubTree := (DG 0 0)
private theorem d89_ok : checkDesubTree certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 1) d89 = true := rfl
private def d71_l1 : List DesubTree := d89 :: d71_l2
private theorem d71_l1_ok : checkDesubChildren certSigmaS10Tbl st_3341 (A0.setP 0 7) 1 T 1 d71_l1 = true := checkDesubChildren_cons_of d89_ok d71_l2_ok
private def d90 : DesubTree := (DG 0 0)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl st_3341 ((A0.setP 0 7).setS 1 0) d90 = true := rfl
private def d71_l0 : List DesubTree := d90 :: d71_l1
private theorem d71_l0_ok : checkDesubChildren certSigmaS10Tbl st_3341 (A0.setP 0 7) 1 T 0 d71_l0 = true := checkDesubChildren_cons_of d90_ok d71_l1_ok
private def d71 : DesubTree := BS 1 d71_l0
private theorem d71_ok : checkDesubTree certSigmaS10Tbl st_3341 (A0.setP 0 7) d71 = true := checkDesubTree_branchS_of rfl d71_l0_ok
private def d70_l7 : List DesubTree := d71 :: d70_tl
private theorem d70_l7_ok : checkDesubChildren certSigmaS10Tbl st_3341 A0 0 F 7 d70_l7 = true := checkDesubChildren_cons_of d71_ok d70_tl_ok
private def d91 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d91_ok : checkDesubTree certSigmaS10Tbl st_3341 (A0.setP 0 6) d91 = true := rfl
private def d70_l6 : List DesubTree := d91 :: d70_l7
private theorem d70_l6_ok : checkDesubChildren certSigmaS10Tbl st_3341 A0 0 F 6 d70_l6 = true := checkDesubChildren_cons_of d91_ok d70_l7_ok
private def d92 : DesubTree := (DR 0)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl st_3341 (A0.setP 0 5) d92 = true := rfl
private def d70_l5 : List DesubTree := d92 :: d70_l6
private theorem d70_l5_ok : checkDesubChildren certSigmaS10Tbl st_3341 A0 0 F 5 d70_l5 = true := checkDesubChildren_cons_of d92_ok d70_l6_ok
private def d93 : DesubTree := (DR 0)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl st_3341 (A0.setP 0 4) d93 = true := rfl
private def d70_l4 : List DesubTree := d93 :: d70_l5
private theorem d70_l4_ok : checkDesubChildren certSigmaS10Tbl st_3341 A0 0 F 4 d70_l4 = true := checkDesubChildren_cons_of d93_ok d70_l5_ok
private def d94 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0)])
private theorem d94_ok : checkDesubTree certSigmaS10Tbl st_3341 (A0.setP 0 3) d94 = true := rfl
private def d70_l3 : List DesubTree := d94 :: d70_l4
private theorem d70_l3_ok : checkDesubChildren certSigmaS10Tbl st_3341 A0 0 F 3 d70_l3 = true := checkDesubChildren_cons_of d94_ok d70_l4_ok
private def d95 : DesubTree := (DR 0)
private theorem d95_ok : checkDesubTree certSigmaS10Tbl st_3341 (A0.setP 0 2) d95 = true := rfl
private def d70_l2 : List DesubTree := d95 :: d70_l3
private theorem d70_l2_ok : checkDesubChildren certSigmaS10Tbl st_3341 A0 0 F 2 d70_l2 = true := checkDesubChildren_cons_of d95_ok d70_l3_ok
private def d96 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d96_ok : checkDesubTree certSigmaS10Tbl st_3341 (A0.setP 0 1) d96 = true := rfl
private def d70_l1 : List DesubTree := d96 :: d70_l2
private theorem d70_l1_ok : checkDesubChildren certSigmaS10Tbl st_3341 A0 0 F 1 d70_l1 = true := checkDesubChildren_cons_of d96_ok d70_l2_ok
private def d97 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d97_ok : checkDesubTree certSigmaS10Tbl st_3341 (A0.setP 0 0) d97 = true := rfl
private def d70_l0 : List DesubTree := d97 :: d70_l1
private theorem d70_l0_ok : checkDesubChildren certSigmaS10Tbl st_3341 A0 0 F 0 d70_l0 = true := checkDesubChildren_cons_of d97_ok d70_l1_ok
private def d70 : DesubTree := BP 0 d70_l0
private theorem d70_ok : checkDesubTree certSigmaS10Tbl st_3341 A0 d70 = true := checkDesubTree_branchP_of rfl d70_l0_ok
private theorem st_3341_ok : ∃ st mv, certSigmaS10Tbl.get 3341 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3341) (mv := MD d70) rfl (checkSigmaMove_desub_of rfl d70_ok)

private def st_3342 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 7)
private def d98_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d98_tl_ok : checkDesubChildren certSigmaS10Tbl st_3342 A0 0 T 7 d98_tl = true := rfl
private def d99_tl : List DesubTree := [(DG 3 1)]
private theorem d99_tl_ok : checkDesubChildren certSigmaS10Tbl st_3342 (A0.setS 0 6) 2 F 8 d99_tl = true := rfl
private def d100_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 715 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d100_tl_ok : checkDesubChildren certSigmaS10Tbl st_3342 ((A0.setS 0 6).setP 2 7) 1 T 0 d100_tl = true := rfl
private def d100 : DesubTree := BS 1 d100_tl
private theorem d100_ok : checkDesubTree certSigmaS10Tbl st_3342 ((A0.setS 0 6).setP 2 7) d100 = true := checkDesubTree_branchS_of rfl d100_tl_ok
private def d99_l7 : List DesubTree := d100 :: d99_tl
private theorem d99_l7_ok : checkDesubChildren certSigmaS10Tbl st_3342 (A0.setS 0 6) 2 F 7 d99_l7 = true := checkDesubChildren_cons_of d100_ok d99_tl_ok
private def d101 : DesubTree := (DG 3 1)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl st_3342 ((A0.setS 0 6).setP 2 6) d101 = true := rfl
private def d99_l6 : List DesubTree := d101 :: d99_l7
private theorem d99_l6_ok : checkDesubChildren certSigmaS10Tbl st_3342 (A0.setS 0 6) 2 F 6 d99_l6 = true := checkDesubChildren_cons_of d101_ok d99_l7_ok
private def d102 : DesubTree := (DG 3 1)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl st_3342 ((A0.setS 0 6).setP 2 5) d102 = true := rfl
private def d99_l5 : List DesubTree := d102 :: d99_l6
private theorem d99_l5_ok : checkDesubChildren certSigmaS10Tbl st_3342 (A0.setS 0 6) 2 F 5 d99_l5 = true := checkDesubChildren_cons_of d102_ok d99_l6_ok
private def d103 : DesubTree := (DG 3 1)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl st_3342 ((A0.setS 0 6).setP 2 4) d103 = true := rfl
private def d99_l4 : List DesubTree := d103 :: d99_l5
private theorem d99_l4_ok : checkDesubChildren certSigmaS10Tbl st_3342 (A0.setS 0 6) 2 F 4 d99_l4 = true := checkDesubChildren_cons_of d103_ok d99_l5_ok
private def d104 : DesubTree := (DG 3 1)
private theorem d104_ok : checkDesubTree certSigmaS10Tbl st_3342 ((A0.setS 0 6).setP 2 3) d104 = true := rfl
private def d99_l3 : List DesubTree := d104 :: d99_l4
private theorem d99_l3_ok : checkDesubChildren certSigmaS10Tbl st_3342 (A0.setS 0 6) 2 F 3 d99_l3 = true := checkDesubChildren_cons_of d104_ok d99_l4_ok
private def d105 : DesubTree := (DG 3 1)
private theorem d105_ok : checkDesubTree certSigmaS10Tbl st_3342 ((A0.setS 0 6).setP 2 2) d105 = true := rfl
private def d99_l2 : List DesubTree := d105 :: d99_l3
private theorem d99_l2_ok : checkDesubChildren certSigmaS10Tbl st_3342 (A0.setS 0 6) 2 F 2 d99_l2 = true := checkDesubChildren_cons_of d105_ok d99_l3_ok
private def d106 : DesubTree := (DG 3 1)
private theorem d106_ok : checkDesubTree certSigmaS10Tbl st_3342 ((A0.setS 0 6).setP 2 1) d106 = true := rfl
private def d99_l1 : List DesubTree := d106 :: d99_l2
private theorem d99_l1_ok : checkDesubChildren certSigmaS10Tbl st_3342 (A0.setS 0 6) 2 F 1 d99_l1 = true := checkDesubChildren_cons_of d106_ok d99_l2_ok
private def d107 : DesubTree := (DG 3 1)
private theorem d107_ok : checkDesubTree certSigmaS10Tbl st_3342 ((A0.setS 0 6).setP 2 0) d107 = true := rfl
private def d99_l0 : List DesubTree := d107 :: d99_l1
private theorem d99_l0_ok : checkDesubChildren certSigmaS10Tbl st_3342 (A0.setS 0 6) 2 F 0 d99_l0 = true := checkDesubChildren_cons_of d107_ok d99_l1_ok
private def d99 : DesubTree := BP 2 d99_l0
private theorem d99_ok : checkDesubTree certSigmaS10Tbl st_3342 (A0.setS 0 6) d99 = true := checkDesubTree_branchP_of rfl d99_l0_ok
private def d98_l6 : List DesubTree := d99 :: d98_tl
private theorem d98_l6_ok : checkDesubChildren certSigmaS10Tbl st_3342 A0 0 T 6 d98_l6 = true := checkDesubChildren_cons_of d99_ok d98_tl_ok
private def d108 : DesubTree := (DL 0)
private theorem d108_ok : checkDesubTree certSigmaS10Tbl st_3342 (A0.setS 0 5) d108 = true := rfl
private def d98_l5 : List DesubTree := d108 :: d98_l6
private theorem d98_l5_ok : checkDesubChildren certSigmaS10Tbl st_3342 A0 0 T 5 d98_l5 = true := checkDesubChildren_cons_of d108_ok d98_l6_ok
private def d109 : DesubTree := (DL 0)
private theorem d109_ok : checkDesubTree certSigmaS10Tbl st_3342 (A0.setS 0 4) d109 = true := rfl
private def d98_l4 : List DesubTree := d109 :: d98_l5
private theorem d98_l4_ok : checkDesubChildren certSigmaS10Tbl st_3342 A0 0 T 4 d98_l4 = true := checkDesubChildren_cons_of d109_ok d98_l5_ok
private def d110 : DesubTree := (DL 0)
private theorem d110_ok : checkDesubTree certSigmaS10Tbl st_3342 (A0.setS 0 3) d110 = true := rfl
private def d98_l3 : List DesubTree := d110 :: d98_l4
private theorem d98_l3_ok : checkDesubChildren certSigmaS10Tbl st_3342 A0 0 T 3 d98_l3 = true := checkDesubChildren_cons_of d110_ok d98_l4_ok
private def d111 : DesubTree := (DL 0)
private theorem d111_ok : checkDesubTree certSigmaS10Tbl st_3342 (A0.setS 0 2) d111 = true := rfl
private def d98_l2 : List DesubTree := d111 :: d98_l3
private theorem d98_l2_ok : checkDesubChildren certSigmaS10Tbl st_3342 A0 0 T 2 d98_l2 = true := checkDesubChildren_cons_of d111_ok d98_l3_ok
private def d112 : DesubTree := (DL 0)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl st_3342 (A0.setS 0 1) d112 = true := rfl
private def d98_l1 : List DesubTree := d112 :: d98_l2
private theorem d98_l1_ok : checkDesubChildren certSigmaS10Tbl st_3342 A0 0 T 1 d98_l1 = true := checkDesubChildren_cons_of d112_ok d98_l2_ok
private def d113 : DesubTree := (DL 0)
private theorem d113_ok : checkDesubTree certSigmaS10Tbl st_3342 (A0.setS 0 0) d113 = true := rfl
private def d98_l0 : List DesubTree := d113 :: d98_l1
private theorem d98_l0_ok : checkDesubChildren certSigmaS10Tbl st_3342 A0 0 T 0 d98_l0 = true := checkDesubChildren_cons_of d113_ok d98_l1_ok
private def d98 : DesubTree := BS 0 d98_l0
private theorem d98_ok : checkDesubTree certSigmaS10Tbl st_3342 A0 d98 = true := checkDesubTree_branchS_of rfl d98_l0_ok
private theorem st_3342_ok : ∃ st mv, certSigmaS10Tbl.get 3342 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3342) (mv := MD d98) rfl (checkSigmaMove_desub_of rfl d98_ok)

private def st_3343 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 7)
private def d114_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d114_tl_ok : checkDesubChildren certSigmaS10Tbl st_3343 A0 0 T 7 d114_tl = true := rfl
private def d115_tl : List DesubTree := [(DG 3 1)]
private theorem d115_tl_ok : checkDesubChildren certSigmaS10Tbl st_3343 (A0.setS 0 6) 2 F 8 d115_tl = true := rfl
private def d116_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d116_tl_ok : checkDesubChildren certSigmaS10Tbl st_3343 ((A0.setS 0 6).setP 2 7) 1 T 0 d116_tl = true := rfl
private def d116 : DesubTree := BS 1 d116_tl
private theorem d116_ok : checkDesubTree certSigmaS10Tbl st_3343 ((A0.setS 0 6).setP 2 7) d116 = true := checkDesubTree_branchS_of rfl d116_tl_ok
private def d115_l7 : List DesubTree := d116 :: d115_tl
private theorem d115_l7_ok : checkDesubChildren certSigmaS10Tbl st_3343 (A0.setS 0 6) 2 F 7 d115_l7 = true := checkDesubChildren_cons_of d116_ok d115_tl_ok
private def d117 : DesubTree := (DG 3 1)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl st_3343 ((A0.setS 0 6).setP 2 6) d117 = true := rfl
private def d115_l6 : List DesubTree := d117 :: d115_l7
private theorem d115_l6_ok : checkDesubChildren certSigmaS10Tbl st_3343 (A0.setS 0 6) 2 F 6 d115_l6 = true := checkDesubChildren_cons_of d117_ok d115_l7_ok
private def d118 : DesubTree := (DG 3 1)
private theorem d118_ok : checkDesubTree certSigmaS10Tbl st_3343 ((A0.setS 0 6).setP 2 5) d118 = true := rfl
private def d115_l5 : List DesubTree := d118 :: d115_l6
private theorem d115_l5_ok : checkDesubChildren certSigmaS10Tbl st_3343 (A0.setS 0 6) 2 F 5 d115_l5 = true := checkDesubChildren_cons_of d118_ok d115_l6_ok
private def d119 : DesubTree := (DG 3 1)
private theorem d119_ok : checkDesubTree certSigmaS10Tbl st_3343 ((A0.setS 0 6).setP 2 4) d119 = true := rfl
private def d115_l4 : List DesubTree := d119 :: d115_l5
private theorem d115_l4_ok : checkDesubChildren certSigmaS10Tbl st_3343 (A0.setS 0 6) 2 F 4 d115_l4 = true := checkDesubChildren_cons_of d119_ok d115_l5_ok
private def d120 : DesubTree := (DG 3 1)
private theorem d120_ok : checkDesubTree certSigmaS10Tbl st_3343 ((A0.setS 0 6).setP 2 3) d120 = true := rfl
private def d115_l3 : List DesubTree := d120 :: d115_l4
private theorem d115_l3_ok : checkDesubChildren certSigmaS10Tbl st_3343 (A0.setS 0 6) 2 F 3 d115_l3 = true := checkDesubChildren_cons_of d120_ok d115_l4_ok
private def d121 : DesubTree := (DG 3 1)
private theorem d121_ok : checkDesubTree certSigmaS10Tbl st_3343 ((A0.setS 0 6).setP 2 2) d121 = true := rfl
private def d115_l2 : List DesubTree := d121 :: d115_l3
private theorem d115_l2_ok : checkDesubChildren certSigmaS10Tbl st_3343 (A0.setS 0 6) 2 F 2 d115_l2 = true := checkDesubChildren_cons_of d121_ok d115_l3_ok
private def d122 : DesubTree := (DG 3 1)
private theorem d122_ok : checkDesubTree certSigmaS10Tbl st_3343 ((A0.setS 0 6).setP 2 1) d122 = true := rfl
private def d115_l1 : List DesubTree := d122 :: d115_l2
private theorem d115_l1_ok : checkDesubChildren certSigmaS10Tbl st_3343 (A0.setS 0 6) 2 F 1 d115_l1 = true := checkDesubChildren_cons_of d122_ok d115_l2_ok
private def d123 : DesubTree := (DG 3 1)
private theorem d123_ok : checkDesubTree certSigmaS10Tbl st_3343 ((A0.setS 0 6).setP 2 0) d123 = true := rfl
private def d115_l0 : List DesubTree := d123 :: d115_l1
private theorem d115_l0_ok : checkDesubChildren certSigmaS10Tbl st_3343 (A0.setS 0 6) 2 F 0 d115_l0 = true := checkDesubChildren_cons_of d123_ok d115_l1_ok
private def d115 : DesubTree := BP 2 d115_l0
private theorem d115_ok : checkDesubTree certSigmaS10Tbl st_3343 (A0.setS 0 6) d115 = true := checkDesubTree_branchP_of rfl d115_l0_ok
private def d114_l6 : List DesubTree := d115 :: d114_tl
private theorem d114_l6_ok : checkDesubChildren certSigmaS10Tbl st_3343 A0 0 T 6 d114_l6 = true := checkDesubChildren_cons_of d115_ok d114_tl_ok
private def d124 : DesubTree := (DL 0)
private theorem d124_ok : checkDesubTree certSigmaS10Tbl st_3343 (A0.setS 0 5) d124 = true := rfl
private def d114_l5 : List DesubTree := d124 :: d114_l6
private theorem d114_l5_ok : checkDesubChildren certSigmaS10Tbl st_3343 A0 0 T 5 d114_l5 = true := checkDesubChildren_cons_of d124_ok d114_l6_ok
private def d125 : DesubTree := (DL 0)
private theorem d125_ok : checkDesubTree certSigmaS10Tbl st_3343 (A0.setS 0 4) d125 = true := rfl
private def d114_l4 : List DesubTree := d125 :: d114_l5
private theorem d114_l4_ok : checkDesubChildren certSigmaS10Tbl st_3343 A0 0 T 4 d114_l4 = true := checkDesubChildren_cons_of d125_ok d114_l5_ok
private def d126 : DesubTree := (DL 0)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl st_3343 (A0.setS 0 3) d126 = true := rfl
private def d114_l3 : List DesubTree := d126 :: d114_l4
private theorem d114_l3_ok : checkDesubChildren certSigmaS10Tbl st_3343 A0 0 T 3 d114_l3 = true := checkDesubChildren_cons_of d126_ok d114_l4_ok
private def d127 : DesubTree := (DL 0)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl st_3343 (A0.setS 0 2) d127 = true := rfl
private def d114_l2 : List DesubTree := d127 :: d114_l3
private theorem d114_l2_ok : checkDesubChildren certSigmaS10Tbl st_3343 A0 0 T 2 d114_l2 = true := checkDesubChildren_cons_of d127_ok d114_l3_ok
private def d128 : DesubTree := (DL 0)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl st_3343 (A0.setS 0 1) d128 = true := rfl
private def d114_l1 : List DesubTree := d128 :: d114_l2
private theorem d114_l1_ok : checkDesubChildren certSigmaS10Tbl st_3343 A0 0 T 1 d114_l1 = true := checkDesubChildren_cons_of d128_ok d114_l2_ok
private def d129 : DesubTree := (DL 0)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl st_3343 (A0.setS 0 0) d129 = true := rfl
private def d114_l0 : List DesubTree := d129 :: d114_l1
private theorem d114_l0_ok : checkDesubChildren certSigmaS10Tbl st_3343 A0 0 T 0 d114_l0 = true := checkDesubChildren_cons_of d129_ok d114_l1_ok
private def d114 : DesubTree := BS 0 d114_l0
private theorem d114_ok : checkDesubTree certSigmaS10Tbl st_3343 A0 d114 = true := checkDesubTree_branchS_of rfl d114_l0_ok
private theorem st_3343_ok : ∃ st mv, certSigmaS10Tbl.get 3343 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3343) (mv := MD d114) rfl (checkSigmaMove_desub_of rfl d114_ok)

private def st_3344 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F])] 7)
private def d130_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d130_tl_ok : checkDesubChildren certSigmaS10Tbl st_3344 A0 0 T 7 d130_tl = true := rfl
private def d131_tl : List DesubTree := [(DG 3 1)]
private theorem d131_tl_ok : checkDesubChildren certSigmaS10Tbl st_3344 (A0.setS 0 6) 2 F 8 d131_tl = true := rfl
private def d132_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 720 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d132_tl_ok : checkDesubChildren certSigmaS10Tbl st_3344 ((A0.setS 0 6).setP 2 7) 1 T 0 d132_tl = true := rfl
private def d132 : DesubTree := BS 1 d132_tl
private theorem d132_ok : checkDesubTree certSigmaS10Tbl st_3344 ((A0.setS 0 6).setP 2 7) d132 = true := checkDesubTree_branchS_of rfl d132_tl_ok
private def d131_l7 : List DesubTree := d132 :: d131_tl
private theorem d131_l7_ok : checkDesubChildren certSigmaS10Tbl st_3344 (A0.setS 0 6) 2 F 7 d131_l7 = true := checkDesubChildren_cons_of d132_ok d131_tl_ok
private def d133 : DesubTree := (DG 3 1)
private theorem d133_ok : checkDesubTree certSigmaS10Tbl st_3344 ((A0.setS 0 6).setP 2 6) d133 = true := rfl
private def d131_l6 : List DesubTree := d133 :: d131_l7
private theorem d131_l6_ok : checkDesubChildren certSigmaS10Tbl st_3344 (A0.setS 0 6) 2 F 6 d131_l6 = true := checkDesubChildren_cons_of d133_ok d131_l7_ok
private def d134 : DesubTree := (DG 3 1)
private theorem d134_ok : checkDesubTree certSigmaS10Tbl st_3344 ((A0.setS 0 6).setP 2 5) d134 = true := rfl
private def d131_l5 : List DesubTree := d134 :: d131_l6
private theorem d131_l5_ok : checkDesubChildren certSigmaS10Tbl st_3344 (A0.setS 0 6) 2 F 5 d131_l5 = true := checkDesubChildren_cons_of d134_ok d131_l6_ok
private def d135 : DesubTree := (DG 3 1)
private theorem d135_ok : checkDesubTree certSigmaS10Tbl st_3344 ((A0.setS 0 6).setP 2 4) d135 = true := rfl
private def d131_l4 : List DesubTree := d135 :: d131_l5
private theorem d131_l4_ok : checkDesubChildren certSigmaS10Tbl st_3344 (A0.setS 0 6) 2 F 4 d131_l4 = true := checkDesubChildren_cons_of d135_ok d131_l5_ok
private def d136 : DesubTree := (DG 3 1)
private theorem d136_ok : checkDesubTree certSigmaS10Tbl st_3344 ((A0.setS 0 6).setP 2 3) d136 = true := rfl
private def d131_l3 : List DesubTree := d136 :: d131_l4
private theorem d131_l3_ok : checkDesubChildren certSigmaS10Tbl st_3344 (A0.setS 0 6) 2 F 3 d131_l3 = true := checkDesubChildren_cons_of d136_ok d131_l4_ok
private def d137 : DesubTree := (DG 3 1)
private theorem d137_ok : checkDesubTree certSigmaS10Tbl st_3344 ((A0.setS 0 6).setP 2 2) d137 = true := rfl
private def d131_l2 : List DesubTree := d137 :: d131_l3
private theorem d131_l2_ok : checkDesubChildren certSigmaS10Tbl st_3344 (A0.setS 0 6) 2 F 2 d131_l2 = true := checkDesubChildren_cons_of d137_ok d131_l3_ok
private def d138 : DesubTree := (DG 3 1)
private theorem d138_ok : checkDesubTree certSigmaS10Tbl st_3344 ((A0.setS 0 6).setP 2 1) d138 = true := rfl
private def d131_l1 : List DesubTree := d138 :: d131_l2
private theorem d131_l1_ok : checkDesubChildren certSigmaS10Tbl st_3344 (A0.setS 0 6) 2 F 1 d131_l1 = true := checkDesubChildren_cons_of d138_ok d131_l2_ok
private def d139 : DesubTree := (DG 3 1)
private theorem d139_ok : checkDesubTree certSigmaS10Tbl st_3344 ((A0.setS 0 6).setP 2 0) d139 = true := rfl
private def d131_l0 : List DesubTree := d139 :: d131_l1
private theorem d131_l0_ok : checkDesubChildren certSigmaS10Tbl st_3344 (A0.setS 0 6) 2 F 0 d131_l0 = true := checkDesubChildren_cons_of d139_ok d131_l1_ok
private def d131 : DesubTree := BP 2 d131_l0
private theorem d131_ok : checkDesubTree certSigmaS10Tbl st_3344 (A0.setS 0 6) d131 = true := checkDesubTree_branchP_of rfl d131_l0_ok
private def d130_l6 : List DesubTree := d131 :: d130_tl
private theorem d130_l6_ok : checkDesubChildren certSigmaS10Tbl st_3344 A0 0 T 6 d130_l6 = true := checkDesubChildren_cons_of d131_ok d130_tl_ok
private def d140 : DesubTree := (DL 0)
private theorem d140_ok : checkDesubTree certSigmaS10Tbl st_3344 (A0.setS 0 5) d140 = true := rfl
private def d130_l5 : List DesubTree := d140 :: d130_l6
private theorem d130_l5_ok : checkDesubChildren certSigmaS10Tbl st_3344 A0 0 T 5 d130_l5 = true := checkDesubChildren_cons_of d140_ok d130_l6_ok
private def d141 : DesubTree := (DL 0)
private theorem d141_ok : checkDesubTree certSigmaS10Tbl st_3344 (A0.setS 0 4) d141 = true := rfl
private def d130_l4 : List DesubTree := d141 :: d130_l5
private theorem d130_l4_ok : checkDesubChildren certSigmaS10Tbl st_3344 A0 0 T 4 d130_l4 = true := checkDesubChildren_cons_of d141_ok d130_l5_ok
private def d142 : DesubTree := (DL 0)
private theorem d142_ok : checkDesubTree certSigmaS10Tbl st_3344 (A0.setS 0 3) d142 = true := rfl
private def d130_l3 : List DesubTree := d142 :: d130_l4
private theorem d130_l3_ok : checkDesubChildren certSigmaS10Tbl st_3344 A0 0 T 3 d130_l3 = true := checkDesubChildren_cons_of d142_ok d130_l4_ok
private def d143 : DesubTree := (DL 0)
private theorem d143_ok : checkDesubTree certSigmaS10Tbl st_3344 (A0.setS 0 2) d143 = true := rfl
private def d130_l2 : List DesubTree := d143 :: d130_l3
private theorem d130_l2_ok : checkDesubChildren certSigmaS10Tbl st_3344 A0 0 T 2 d130_l2 = true := checkDesubChildren_cons_of d143_ok d130_l3_ok
private def d144 : DesubTree := (DL 0)
private theorem d144_ok : checkDesubTree certSigmaS10Tbl st_3344 (A0.setS 0 1) d144 = true := rfl
private def d130_l1 : List DesubTree := d144 :: d130_l2
private theorem d130_l1_ok : checkDesubChildren certSigmaS10Tbl st_3344 A0 0 T 1 d130_l1 = true := checkDesubChildren_cons_of d144_ok d130_l2_ok
private def d145 : DesubTree := (DL 0)
private theorem d145_ok : checkDesubTree certSigmaS10Tbl st_3344 (A0.setS 0 0) d145 = true := rfl
private def d130_l0 : List DesubTree := d145 :: d130_l1
private theorem d130_l0_ok : checkDesubChildren certSigmaS10Tbl st_3344 A0 0 T 0 d130_l0 = true := checkDesubChildren_cons_of d145_ok d130_l1_ok
private def d130 : DesubTree := BS 0 d130_l0
private theorem d130_ok : checkDesubTree certSigmaS10Tbl st_3344 A0 d130 = true := checkDesubTree_branchS_of rfl d130_l0_ok
private theorem st_3344_ok : ∃ st mv, certSigmaS10Tbl.get 3344 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3344) (mv := MD d130) rfl (checkSigmaMove_desub_of rfl d130_ok)

private def st_3345 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d146_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d146_tl_ok : checkDesubChildren certSigmaS10Tbl st_3345 A0 0 T 7 d146_tl = true := rfl
private def d147_tl : List DesubTree := [(DG 2 1)]
private theorem d147_tl_ok : checkDesubChildren certSigmaS10Tbl st_3345 (A0.setS 0 6) 1 F 8 d147_tl = true := rfl
private def d148_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3729 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d148_tl_ok : checkDesubChildren certSigmaS10Tbl st_3345 ((A0.setS 0 6).setP 1 7) 2 T 0 d148_tl = true := rfl
private def d148 : DesubTree := BS 2 d148_tl
private theorem d148_ok : checkDesubTree certSigmaS10Tbl st_3345 ((A0.setS 0 6).setP 1 7) d148 = true := checkDesubTree_branchS_of rfl d148_tl_ok
private def d147_l7 : List DesubTree := d148 :: d147_tl
private theorem d147_l7_ok : checkDesubChildren certSigmaS10Tbl st_3345 (A0.setS 0 6) 1 F 7 d147_l7 = true := checkDesubChildren_cons_of d148_ok d147_tl_ok
private def d149 : DesubTree := (DG 2 1)
private theorem d149_ok : checkDesubTree certSigmaS10Tbl st_3345 ((A0.setS 0 6).setP 1 6) d149 = true := rfl
private def d147_l6 : List DesubTree := d149 :: d147_l7
private theorem d147_l6_ok : checkDesubChildren certSigmaS10Tbl st_3345 (A0.setS 0 6) 1 F 6 d147_l6 = true := checkDesubChildren_cons_of d149_ok d147_l7_ok
private def d150 : DesubTree := (DG 2 1)
private theorem d150_ok : checkDesubTree certSigmaS10Tbl st_3345 ((A0.setS 0 6).setP 1 5) d150 = true := rfl
private def d147_l5 : List DesubTree := d150 :: d147_l6
private theorem d147_l5_ok : checkDesubChildren certSigmaS10Tbl st_3345 (A0.setS 0 6) 1 F 5 d147_l5 = true := checkDesubChildren_cons_of d150_ok d147_l6_ok
private def d151 : DesubTree := (DG 2 1)
private theorem d151_ok : checkDesubTree certSigmaS10Tbl st_3345 ((A0.setS 0 6).setP 1 4) d151 = true := rfl
private def d147_l4 : List DesubTree := d151 :: d147_l5
private theorem d147_l4_ok : checkDesubChildren certSigmaS10Tbl st_3345 (A0.setS 0 6) 1 F 4 d147_l4 = true := checkDesubChildren_cons_of d151_ok d147_l5_ok
private def d152 : DesubTree := (DG 2 1)
private theorem d152_ok : checkDesubTree certSigmaS10Tbl st_3345 ((A0.setS 0 6).setP 1 3) d152 = true := rfl
private def d147_l3 : List DesubTree := d152 :: d147_l4
private theorem d147_l3_ok : checkDesubChildren certSigmaS10Tbl st_3345 (A0.setS 0 6) 1 F 3 d147_l3 = true := checkDesubChildren_cons_of d152_ok d147_l4_ok
private def d153 : DesubTree := (DG 2 1)
private theorem d153_ok : checkDesubTree certSigmaS10Tbl st_3345 ((A0.setS 0 6).setP 1 2) d153 = true := rfl
private def d147_l2 : List DesubTree := d153 :: d147_l3
private theorem d147_l2_ok : checkDesubChildren certSigmaS10Tbl st_3345 (A0.setS 0 6) 1 F 2 d147_l2 = true := checkDesubChildren_cons_of d153_ok d147_l3_ok
private def d154 : DesubTree := (DG 2 1)
private theorem d154_ok : checkDesubTree certSigmaS10Tbl st_3345 ((A0.setS 0 6).setP 1 1) d154 = true := rfl
private def d147_l1 : List DesubTree := d154 :: d147_l2
private theorem d147_l1_ok : checkDesubChildren certSigmaS10Tbl st_3345 (A0.setS 0 6) 1 F 1 d147_l1 = true := checkDesubChildren_cons_of d154_ok d147_l2_ok
private def d155 : DesubTree := (DG 2 1)
private theorem d155_ok : checkDesubTree certSigmaS10Tbl st_3345 ((A0.setS 0 6).setP 1 0) d155 = true := rfl
private def d147_l0 : List DesubTree := d155 :: d147_l1
private theorem d147_l0_ok : checkDesubChildren certSigmaS10Tbl st_3345 (A0.setS 0 6) 1 F 0 d147_l0 = true := checkDesubChildren_cons_of d155_ok d147_l1_ok
private def d147 : DesubTree := BP 1 d147_l0
private theorem d147_ok : checkDesubTree certSigmaS10Tbl st_3345 (A0.setS 0 6) d147 = true := checkDesubTree_branchP_of rfl d147_l0_ok
private def d146_l6 : List DesubTree := d147 :: d146_tl
private theorem d146_l6_ok : checkDesubChildren certSigmaS10Tbl st_3345 A0 0 T 6 d146_l6 = true := checkDesubChildren_cons_of d147_ok d146_tl_ok
private def d156 : DesubTree := (DL 0)
private theorem d156_ok : checkDesubTree certSigmaS10Tbl st_3345 (A0.setS 0 5) d156 = true := rfl
private def d146_l5 : List DesubTree := d156 :: d146_l6
private theorem d146_l5_ok : checkDesubChildren certSigmaS10Tbl st_3345 A0 0 T 5 d146_l5 = true := checkDesubChildren_cons_of d156_ok d146_l6_ok
private def d157 : DesubTree := (DL 0)
private theorem d157_ok : checkDesubTree certSigmaS10Tbl st_3345 (A0.setS 0 4) d157 = true := rfl
private def d146_l4 : List DesubTree := d157 :: d146_l5
private theorem d146_l4_ok : checkDesubChildren certSigmaS10Tbl st_3345 A0 0 T 4 d146_l4 = true := checkDesubChildren_cons_of d157_ok d146_l5_ok
private def d158 : DesubTree := (DL 0)
private theorem d158_ok : checkDesubTree certSigmaS10Tbl st_3345 (A0.setS 0 3) d158 = true := rfl
private def d146_l3 : List DesubTree := d158 :: d146_l4
private theorem d146_l3_ok : checkDesubChildren certSigmaS10Tbl st_3345 A0 0 T 3 d146_l3 = true := checkDesubChildren_cons_of d158_ok d146_l4_ok
private def d159 : DesubTree := (DL 0)
private theorem d159_ok : checkDesubTree certSigmaS10Tbl st_3345 (A0.setS 0 2) d159 = true := rfl
private def d146_l2 : List DesubTree := d159 :: d146_l3
private theorem d146_l2_ok : checkDesubChildren certSigmaS10Tbl st_3345 A0 0 T 2 d146_l2 = true := checkDesubChildren_cons_of d159_ok d146_l3_ok
private def d160 : DesubTree := (DL 0)
private theorem d160_ok : checkDesubTree certSigmaS10Tbl st_3345 (A0.setS 0 1) d160 = true := rfl
private def d146_l1 : List DesubTree := d160 :: d146_l2
private theorem d146_l1_ok : checkDesubChildren certSigmaS10Tbl st_3345 A0 0 T 1 d146_l1 = true := checkDesubChildren_cons_of d160_ok d146_l2_ok
private def d161 : DesubTree := (DL 0)
private theorem d161_ok : checkDesubTree certSigmaS10Tbl st_3345 (A0.setS 0 0) d161 = true := rfl
private def d146_l0 : List DesubTree := d161 :: d146_l1
private theorem d146_l0_ok : checkDesubChildren certSigmaS10Tbl st_3345 A0 0 T 0 d146_l0 = true := checkDesubChildren_cons_of d161_ok d146_l1_ok
private def d146 : DesubTree := BS 0 d146_l0
private theorem d146_ok : checkDesubTree certSigmaS10Tbl st_3345 A0 d146 = true := checkDesubTree_branchS_of rfl d146_l0_ok
private theorem st_3345_ok : ∃ st mv, certSigmaS10Tbl.get 3345 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3345) (mv := MD d146) rfl (checkSigmaMove_desub_of rfl d146_ok)

private def st_3346 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 3)
private def d162_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3722 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d162_tl_ok : checkDesubChildren certSigmaS10Tbl st_3346 A0 0 T 0 d162_tl = true := rfl
private def d162 : DesubTree := BS 0 d162_tl
private theorem d162_ok : checkDesubTree certSigmaS10Tbl st_3346 A0 d162 = true := checkDesubTree_branchS_of rfl d162_tl_ok
private theorem st_3346_ok : ∃ st mv, certSigmaS10Tbl.get 3346 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3346) (mv := MD d162) rfl (checkSigmaMove_desub_of rfl d162_ok)

private def st_3347 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d163_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3735 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d163_tl_ok : checkDesubChildren certSigmaS10Tbl st_3347 A0 0 T 0 d163_tl = true := rfl
private def d163 : DesubTree := BS 0 d163_tl
private theorem d163_ok : checkDesubTree certSigmaS10Tbl st_3347 A0 d163 = true := checkDesubTree_branchS_of rfl d163_tl_ok
private theorem st_3347_ok : ∃ st mv, certSigmaS10Tbl.get 3347 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3347) (mv := MD d163) rfl (checkSigmaMove_desub_of rfl d163_ok)

private def st_3348 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d164_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d164_tl_ok : checkDesubChildren certSigmaS10Tbl st_3348 A0 0 T 7 d164_tl = true := rfl
private def d165_tl : List DesubTree := [(DG 2 1)]
private theorem d165_tl_ok : checkDesubChildren certSigmaS10Tbl st_3348 (A0.setS 0 6) 1 F 8 d165_tl = true := rfl
private def d166_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 727 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d166_tl_ok : checkDesubChildren certSigmaS10Tbl st_3348 ((A0.setS 0 6).setP 1 7) 2 T 0 d166_tl = true := rfl
private def d166 : DesubTree := BS 2 d166_tl
private theorem d166_ok : checkDesubTree certSigmaS10Tbl st_3348 ((A0.setS 0 6).setP 1 7) d166 = true := checkDesubTree_branchS_of rfl d166_tl_ok
private def d165_l7 : List DesubTree := d166 :: d165_tl
private theorem d165_l7_ok : checkDesubChildren certSigmaS10Tbl st_3348 (A0.setS 0 6) 1 F 7 d165_l7 = true := checkDesubChildren_cons_of d166_ok d165_tl_ok
private def d167 : DesubTree := (DG 2 1)
private theorem d167_ok : checkDesubTree certSigmaS10Tbl st_3348 ((A0.setS 0 6).setP 1 6) d167 = true := rfl
private def d165_l6 : List DesubTree := d167 :: d165_l7
private theorem d165_l6_ok : checkDesubChildren certSigmaS10Tbl st_3348 (A0.setS 0 6) 1 F 6 d165_l6 = true := checkDesubChildren_cons_of d167_ok d165_l7_ok
private def d168 : DesubTree := (DG 2 1)
private theorem d168_ok : checkDesubTree certSigmaS10Tbl st_3348 ((A0.setS 0 6).setP 1 5) d168 = true := rfl
private def d165_l5 : List DesubTree := d168 :: d165_l6
private theorem d165_l5_ok : checkDesubChildren certSigmaS10Tbl st_3348 (A0.setS 0 6) 1 F 5 d165_l5 = true := checkDesubChildren_cons_of d168_ok d165_l6_ok
private def d169 : DesubTree := (DG 2 1)
private theorem d169_ok : checkDesubTree certSigmaS10Tbl st_3348 ((A0.setS 0 6).setP 1 4) d169 = true := rfl
private def d165_l4 : List DesubTree := d169 :: d165_l5
private theorem d165_l4_ok : checkDesubChildren certSigmaS10Tbl st_3348 (A0.setS 0 6) 1 F 4 d165_l4 = true := checkDesubChildren_cons_of d169_ok d165_l5_ok
private def d170 : DesubTree := (DG 2 1)
private theorem d170_ok : checkDesubTree certSigmaS10Tbl st_3348 ((A0.setS 0 6).setP 1 3) d170 = true := rfl
private def d165_l3 : List DesubTree := d170 :: d165_l4
private theorem d165_l3_ok : checkDesubChildren certSigmaS10Tbl st_3348 (A0.setS 0 6) 1 F 3 d165_l3 = true := checkDesubChildren_cons_of d170_ok d165_l4_ok
private def d171 : DesubTree := (DG 2 1)
private theorem d171_ok : checkDesubTree certSigmaS10Tbl st_3348 ((A0.setS 0 6).setP 1 2) d171 = true := rfl
private def d165_l2 : List DesubTree := d171 :: d165_l3
private theorem d165_l2_ok : checkDesubChildren certSigmaS10Tbl st_3348 (A0.setS 0 6) 1 F 2 d165_l2 = true := checkDesubChildren_cons_of d171_ok d165_l3_ok
private def d172 : DesubTree := (DG 2 1)
private theorem d172_ok : checkDesubTree certSigmaS10Tbl st_3348 ((A0.setS 0 6).setP 1 1) d172 = true := rfl
private def d165_l1 : List DesubTree := d172 :: d165_l2
private theorem d165_l1_ok : checkDesubChildren certSigmaS10Tbl st_3348 (A0.setS 0 6) 1 F 1 d165_l1 = true := checkDesubChildren_cons_of d172_ok d165_l2_ok
private def d173 : DesubTree := (DG 2 1)
private theorem d173_ok : checkDesubTree certSigmaS10Tbl st_3348 ((A0.setS 0 6).setP 1 0) d173 = true := rfl
private def d165_l0 : List DesubTree := d173 :: d165_l1
private theorem d165_l0_ok : checkDesubChildren certSigmaS10Tbl st_3348 (A0.setS 0 6) 1 F 0 d165_l0 = true := checkDesubChildren_cons_of d173_ok d165_l1_ok
private def d165 : DesubTree := BP 1 d165_l0
private theorem d165_ok : checkDesubTree certSigmaS10Tbl st_3348 (A0.setS 0 6) d165 = true := checkDesubTree_branchP_of rfl d165_l0_ok
private def d164_l6 : List DesubTree := d165 :: d164_tl
private theorem d164_l6_ok : checkDesubChildren certSigmaS10Tbl st_3348 A0 0 T 6 d164_l6 = true := checkDesubChildren_cons_of d165_ok d164_tl_ok
private def d174 : DesubTree := (DL 0)
private theorem d174_ok : checkDesubTree certSigmaS10Tbl st_3348 (A0.setS 0 5) d174 = true := rfl
private def d164_l5 : List DesubTree := d174 :: d164_l6
private theorem d164_l5_ok : checkDesubChildren certSigmaS10Tbl st_3348 A0 0 T 5 d164_l5 = true := checkDesubChildren_cons_of d174_ok d164_l6_ok
private def d175 : DesubTree := (DL 0)
private theorem d175_ok : checkDesubTree certSigmaS10Tbl st_3348 (A0.setS 0 4) d175 = true := rfl
private def d164_l4 : List DesubTree := d175 :: d164_l5
private theorem d164_l4_ok : checkDesubChildren certSigmaS10Tbl st_3348 A0 0 T 4 d164_l4 = true := checkDesubChildren_cons_of d175_ok d164_l5_ok
private def d176 : DesubTree := (DL 0)
private theorem d176_ok : checkDesubTree certSigmaS10Tbl st_3348 (A0.setS 0 3) d176 = true := rfl
private def d164_l3 : List DesubTree := d176 :: d164_l4
private theorem d164_l3_ok : checkDesubChildren certSigmaS10Tbl st_3348 A0 0 T 3 d164_l3 = true := checkDesubChildren_cons_of d176_ok d164_l4_ok
private def d177 : DesubTree := (DL 0)
private theorem d177_ok : checkDesubTree certSigmaS10Tbl st_3348 (A0.setS 0 2) d177 = true := rfl
private def d164_l2 : List DesubTree := d177 :: d164_l3
private theorem d164_l2_ok : checkDesubChildren certSigmaS10Tbl st_3348 A0 0 T 2 d164_l2 = true := checkDesubChildren_cons_of d177_ok d164_l3_ok
private def d178 : DesubTree := (DL 0)
private theorem d178_ok : checkDesubTree certSigmaS10Tbl st_3348 (A0.setS 0 1) d178 = true := rfl
private def d164_l1 : List DesubTree := d178 :: d164_l2
private theorem d164_l1_ok : checkDesubChildren certSigmaS10Tbl st_3348 A0 0 T 1 d164_l1 = true := checkDesubChildren_cons_of d178_ok d164_l2_ok
private def d179 : DesubTree := (DL 0)
private theorem d179_ok : checkDesubTree certSigmaS10Tbl st_3348 (A0.setS 0 0) d179 = true := rfl
private def d164_l0 : List DesubTree := d179 :: d164_l1
private theorem d164_l0_ok : checkDesubChildren certSigmaS10Tbl st_3348 A0 0 T 0 d164_l0 = true := checkDesubChildren_cons_of d179_ok d164_l1_ok
private def d164 : DesubTree := BS 0 d164_l0
private theorem d164_ok : checkDesubTree certSigmaS10Tbl st_3348 A0 d164 = true := checkDesubTree_branchS_of rfl d164_l0_ok
private theorem st_3348_ok : ∃ st mv, certSigmaS10Tbl.get 3348 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3348) (mv := MD d164) rfl (checkSigmaMove_desub_of rfl d164_ok)

private def st_3349 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d180_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 719 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d180_tl_ok : checkDesubChildren certSigmaS10Tbl st_3349 A0 0 T 0 d180_tl = true := rfl
private def d180 : DesubTree := BS 0 d180_tl
private theorem d180_ok : checkDesubTree certSigmaS10Tbl st_3349 A0 d180 = true := checkDesubTree_branchS_of rfl d180_tl_ok
private theorem st_3349_ok : ∃ st mv, certSigmaS10Tbl.get 3349 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3349) (mv := MD d180) rfl (checkSigmaMove_desub_of rfl d180_ok)

private def st_3350 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d181_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 721 1 0 0 0 [4,6,7,5,0,3,1,2])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d181_tl_ok : checkDesubChildren certSigmaS10Tbl st_3350 A0 0 T 0 d181_tl = true := rfl
private def d181 : DesubTree := BS 0 d181_tl
private theorem d181_ok : checkDesubTree certSigmaS10Tbl st_3350 A0 d181 = true := checkDesubTree_branchS_of rfl d181_tl_ok
private theorem st_3350_ok : ∃ st mv, certSigmaS10Tbl.get 3350 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3350) (mv := MD d181) rfl (checkSigmaMove_desub_of rfl d181_ok)

private def st_3351 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d182_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d182_tl_ok : checkDesubChildren certSigmaS10Tbl st_3351 A0 0 T 7 d182_tl = true := rfl
private def d183_tl : List DesubTree := [(DG 2 1)]
private theorem d183_tl_ok : checkDesubChildren certSigmaS10Tbl st_3351 (A0.setS 0 6) 1 F 8 d183_tl = true := rfl
private def d184_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1206 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d184_tl_ok : checkDesubChildren certSigmaS10Tbl st_3351 ((A0.setS 0 6).setP 1 7) 2 T 0 d184_tl = true := rfl
private def d184 : DesubTree := BS 2 d184_tl
private theorem d184_ok : checkDesubTree certSigmaS10Tbl st_3351 ((A0.setS 0 6).setP 1 7) d184 = true := checkDesubTree_branchS_of rfl d184_tl_ok
private def d183_l7 : List DesubTree := d184 :: d183_tl
private theorem d183_l7_ok : checkDesubChildren certSigmaS10Tbl st_3351 (A0.setS 0 6) 1 F 7 d183_l7 = true := checkDesubChildren_cons_of d184_ok d183_tl_ok
private def d185 : DesubTree := (DG 2 1)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl st_3351 ((A0.setS 0 6).setP 1 6) d185 = true := rfl
private def d183_l6 : List DesubTree := d185 :: d183_l7
private theorem d183_l6_ok : checkDesubChildren certSigmaS10Tbl st_3351 (A0.setS 0 6) 1 F 6 d183_l6 = true := checkDesubChildren_cons_of d185_ok d183_l7_ok
private def d186 : DesubTree := (DG 2 1)
private theorem d186_ok : checkDesubTree certSigmaS10Tbl st_3351 ((A0.setS 0 6).setP 1 5) d186 = true := rfl
private def d183_l5 : List DesubTree := d186 :: d183_l6
private theorem d183_l5_ok : checkDesubChildren certSigmaS10Tbl st_3351 (A0.setS 0 6) 1 F 5 d183_l5 = true := checkDesubChildren_cons_of d186_ok d183_l6_ok
private def d187 : DesubTree := (DG 2 1)
private theorem d187_ok : checkDesubTree certSigmaS10Tbl st_3351 ((A0.setS 0 6).setP 1 4) d187 = true := rfl
private def d183_l4 : List DesubTree := d187 :: d183_l5
private theorem d183_l4_ok : checkDesubChildren certSigmaS10Tbl st_3351 (A0.setS 0 6) 1 F 4 d183_l4 = true := checkDesubChildren_cons_of d187_ok d183_l5_ok
private def d188 : DesubTree := (DG 2 1)
private theorem d188_ok : checkDesubTree certSigmaS10Tbl st_3351 ((A0.setS 0 6).setP 1 3) d188 = true := rfl
private def d183_l3 : List DesubTree := d188 :: d183_l4
private theorem d183_l3_ok : checkDesubChildren certSigmaS10Tbl st_3351 (A0.setS 0 6) 1 F 3 d183_l3 = true := checkDesubChildren_cons_of d188_ok d183_l4_ok
private def d189 : DesubTree := (DG 2 1)
private theorem d189_ok : checkDesubTree certSigmaS10Tbl st_3351 ((A0.setS 0 6).setP 1 2) d189 = true := rfl
private def d183_l2 : List DesubTree := d189 :: d183_l3
private theorem d183_l2_ok : checkDesubChildren certSigmaS10Tbl st_3351 (A0.setS 0 6) 1 F 2 d183_l2 = true := checkDesubChildren_cons_of d189_ok d183_l3_ok
private def d190 : DesubTree := (DG 2 1)
private theorem d190_ok : checkDesubTree certSigmaS10Tbl st_3351 ((A0.setS 0 6).setP 1 1) d190 = true := rfl
private def d183_l1 : List DesubTree := d190 :: d183_l2
private theorem d183_l1_ok : checkDesubChildren certSigmaS10Tbl st_3351 (A0.setS 0 6) 1 F 1 d183_l1 = true := checkDesubChildren_cons_of d190_ok d183_l2_ok
private def d191 : DesubTree := (DG 2 1)
private theorem d191_ok : checkDesubTree certSigmaS10Tbl st_3351 ((A0.setS 0 6).setP 1 0) d191 = true := rfl
private def d183_l0 : List DesubTree := d191 :: d183_l1
private theorem d183_l0_ok : checkDesubChildren certSigmaS10Tbl st_3351 (A0.setS 0 6) 1 F 0 d183_l0 = true := checkDesubChildren_cons_of d191_ok d183_l1_ok
private def d183 : DesubTree := BP 1 d183_l0
private theorem d183_ok : checkDesubTree certSigmaS10Tbl st_3351 (A0.setS 0 6) d183 = true := checkDesubTree_branchP_of rfl d183_l0_ok
private def d182_l6 : List DesubTree := d183 :: d182_tl
private theorem d182_l6_ok : checkDesubChildren certSigmaS10Tbl st_3351 A0 0 T 6 d182_l6 = true := checkDesubChildren_cons_of d183_ok d182_tl_ok
private def d192 : DesubTree := (DL 0)
private theorem d192_ok : checkDesubTree certSigmaS10Tbl st_3351 (A0.setS 0 5) d192 = true := rfl
private def d182_l5 : List DesubTree := d192 :: d182_l6
private theorem d182_l5_ok : checkDesubChildren certSigmaS10Tbl st_3351 A0 0 T 5 d182_l5 = true := checkDesubChildren_cons_of d192_ok d182_l6_ok
private def d193 : DesubTree := (DL 0)
private theorem d193_ok : checkDesubTree certSigmaS10Tbl st_3351 (A0.setS 0 4) d193 = true := rfl
private def d182_l4 : List DesubTree := d193 :: d182_l5
private theorem d182_l4_ok : checkDesubChildren certSigmaS10Tbl st_3351 A0 0 T 4 d182_l4 = true := checkDesubChildren_cons_of d193_ok d182_l5_ok
private def d194 : DesubTree := (DL 0)
private theorem d194_ok : checkDesubTree certSigmaS10Tbl st_3351 (A0.setS 0 3) d194 = true := rfl
private def d182_l3 : List DesubTree := d194 :: d182_l4
private theorem d182_l3_ok : checkDesubChildren certSigmaS10Tbl st_3351 A0 0 T 3 d182_l3 = true := checkDesubChildren_cons_of d194_ok d182_l4_ok
private def d195 : DesubTree := (DL 0)
private theorem d195_ok : checkDesubTree certSigmaS10Tbl st_3351 (A0.setS 0 2) d195 = true := rfl
private def d182_l2 : List DesubTree := d195 :: d182_l3
private theorem d182_l2_ok : checkDesubChildren certSigmaS10Tbl st_3351 A0 0 T 2 d182_l2 = true := checkDesubChildren_cons_of d195_ok d182_l3_ok
private def d196 : DesubTree := (DL 0)
private theorem d196_ok : checkDesubTree certSigmaS10Tbl st_3351 (A0.setS 0 1) d196 = true := rfl
private def d182_l1 : List DesubTree := d196 :: d182_l2
private theorem d182_l1_ok : checkDesubChildren certSigmaS10Tbl st_3351 A0 0 T 1 d182_l1 = true := checkDesubChildren_cons_of d196_ok d182_l2_ok
private def d197 : DesubTree := (DL 0)
private theorem d197_ok : checkDesubTree certSigmaS10Tbl st_3351 (A0.setS 0 0) d197 = true := rfl
private def d182_l0 : List DesubTree := d197 :: d182_l1
private theorem d182_l0_ok : checkDesubChildren certSigmaS10Tbl st_3351 A0 0 T 0 d182_l0 = true := checkDesubChildren_cons_of d197_ok d182_l1_ok
private def d182 : DesubTree := BS 0 d182_l0
private theorem d182_ok : checkDesubTree certSigmaS10Tbl st_3351 A0 d182 = true := checkDesubTree_branchS_of rfl d182_l0_ok
private theorem st_3351_ok : ∃ st mv, certSigmaS10Tbl.get 3351 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3351) (mv := MD d182) rfl (checkSigmaMove_desub_of rfl d182_ok)

private def st_3352 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 3)
private def d198_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1388 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d198_tl_ok : checkDesubChildren certSigmaS10Tbl st_3352 A0 0 T 0 d198_tl = true := rfl
private def d198 : DesubTree := BS 0 d198_tl
private theorem d198_ok : checkDesubTree certSigmaS10Tbl st_3352 A0 d198 = true := checkDesubTree_branchS_of rfl d198_tl_ok
private theorem st_3352_ok : ∃ st mv, certSigmaS10Tbl.get 3352 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3352) (mv := MD d198) rfl (checkSigmaMove_desub_of rfl d198_ok)

private def st_3353 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d199_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3778 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d199_tl_ok : checkDesubChildren certSigmaS10Tbl st_3353 A0 0 T 0 d199_tl = true := rfl
private def d199 : DesubTree := BS 0 d199_tl
private theorem d199_ok : checkDesubTree certSigmaS10Tbl st_3353 A0 d199 = true := checkDesubTree_branchS_of rfl d199_tl_ok
private theorem st_3353_ok : ∃ st mv, certSigmaS10Tbl.get 3353 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3353) (mv := MD d199) rfl (checkSigmaMove_desub_of rfl d199_ok)

private def st_3354 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d200_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d200_tl_ok : checkDesubChildren certSigmaS10Tbl st_3354 A0 0 T 7 d200_tl = true := rfl
private def d201_tl : List DesubTree := [(DG 2 1)]
private theorem d201_tl_ok : checkDesubChildren certSigmaS10Tbl st_3354 (A0.setS 0 6) 1 F 8 d201_tl = true := rfl
private def d202_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 803 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d202_tl_ok : checkDesubChildren certSigmaS10Tbl st_3354 ((A0.setS 0 6).setP 1 7) 2 T 0 d202_tl = true := rfl
private def d202 : DesubTree := BS 2 d202_tl
private theorem d202_ok : checkDesubTree certSigmaS10Tbl st_3354 ((A0.setS 0 6).setP 1 7) d202 = true := checkDesubTree_branchS_of rfl d202_tl_ok
private def d201_l7 : List DesubTree := d202 :: d201_tl
private theorem d201_l7_ok : checkDesubChildren certSigmaS10Tbl st_3354 (A0.setS 0 6) 1 F 7 d201_l7 = true := checkDesubChildren_cons_of d202_ok d201_tl_ok
private def d203 : DesubTree := (DG 2 1)
private theorem d203_ok : checkDesubTree certSigmaS10Tbl st_3354 ((A0.setS 0 6).setP 1 6) d203 = true := rfl
private def d201_l6 : List DesubTree := d203 :: d201_l7
private theorem d201_l6_ok : checkDesubChildren certSigmaS10Tbl st_3354 (A0.setS 0 6) 1 F 6 d201_l6 = true := checkDesubChildren_cons_of d203_ok d201_l7_ok
private def d204 : DesubTree := (DG 2 1)
private theorem d204_ok : checkDesubTree certSigmaS10Tbl st_3354 ((A0.setS 0 6).setP 1 5) d204 = true := rfl
private def d201_l5 : List DesubTree := d204 :: d201_l6
private theorem d201_l5_ok : checkDesubChildren certSigmaS10Tbl st_3354 (A0.setS 0 6) 1 F 5 d201_l5 = true := checkDesubChildren_cons_of d204_ok d201_l6_ok
private def d205 : DesubTree := (DG 2 1)
private theorem d205_ok : checkDesubTree certSigmaS10Tbl st_3354 ((A0.setS 0 6).setP 1 4) d205 = true := rfl
private def d201_l4 : List DesubTree := d205 :: d201_l5
private theorem d201_l4_ok : checkDesubChildren certSigmaS10Tbl st_3354 (A0.setS 0 6) 1 F 4 d201_l4 = true := checkDesubChildren_cons_of d205_ok d201_l5_ok
private def d206 : DesubTree := (DG 2 1)
private theorem d206_ok : checkDesubTree certSigmaS10Tbl st_3354 ((A0.setS 0 6).setP 1 3) d206 = true := rfl
private def d201_l3 : List DesubTree := d206 :: d201_l4
private theorem d201_l3_ok : checkDesubChildren certSigmaS10Tbl st_3354 (A0.setS 0 6) 1 F 3 d201_l3 = true := checkDesubChildren_cons_of d206_ok d201_l4_ok
private def d207 : DesubTree := (DG 2 1)
private theorem d207_ok : checkDesubTree certSigmaS10Tbl st_3354 ((A0.setS 0 6).setP 1 2) d207 = true := rfl
private def d201_l2 : List DesubTree := d207 :: d201_l3
private theorem d201_l2_ok : checkDesubChildren certSigmaS10Tbl st_3354 (A0.setS 0 6) 1 F 2 d201_l2 = true := checkDesubChildren_cons_of d207_ok d201_l3_ok
private def d208 : DesubTree := (DG 2 1)
private theorem d208_ok : checkDesubTree certSigmaS10Tbl st_3354 ((A0.setS 0 6).setP 1 1) d208 = true := rfl
private def d201_l1 : List DesubTree := d208 :: d201_l2
private theorem d201_l1_ok : checkDesubChildren certSigmaS10Tbl st_3354 (A0.setS 0 6) 1 F 1 d201_l1 = true := checkDesubChildren_cons_of d208_ok d201_l2_ok
private def d209 : DesubTree := (DG 2 1)
private theorem d209_ok : checkDesubTree certSigmaS10Tbl st_3354 ((A0.setS 0 6).setP 1 0) d209 = true := rfl
private def d201_l0 : List DesubTree := d209 :: d201_l1
private theorem d201_l0_ok : checkDesubChildren certSigmaS10Tbl st_3354 (A0.setS 0 6) 1 F 0 d201_l0 = true := checkDesubChildren_cons_of d209_ok d201_l1_ok
private def d201 : DesubTree := BP 1 d201_l0
private theorem d201_ok : checkDesubTree certSigmaS10Tbl st_3354 (A0.setS 0 6) d201 = true := checkDesubTree_branchP_of rfl d201_l0_ok
private def d200_l6 : List DesubTree := d201 :: d200_tl
private theorem d200_l6_ok : checkDesubChildren certSigmaS10Tbl st_3354 A0 0 T 6 d200_l6 = true := checkDesubChildren_cons_of d201_ok d200_tl_ok
private def d210 : DesubTree := (DL 0)
private theorem d210_ok : checkDesubTree certSigmaS10Tbl st_3354 (A0.setS 0 5) d210 = true := rfl
private def d200_l5 : List DesubTree := d210 :: d200_l6
private theorem d200_l5_ok : checkDesubChildren certSigmaS10Tbl st_3354 A0 0 T 5 d200_l5 = true := checkDesubChildren_cons_of d210_ok d200_l6_ok
private def d211 : DesubTree := (DL 0)
private theorem d211_ok : checkDesubTree certSigmaS10Tbl st_3354 (A0.setS 0 4) d211 = true := rfl
private def d200_l4 : List DesubTree := d211 :: d200_l5
private theorem d200_l4_ok : checkDesubChildren certSigmaS10Tbl st_3354 A0 0 T 4 d200_l4 = true := checkDesubChildren_cons_of d211_ok d200_l5_ok
private def d212 : DesubTree := (DL 0)
private theorem d212_ok : checkDesubTree certSigmaS10Tbl st_3354 (A0.setS 0 3) d212 = true := rfl
private def d200_l3 : List DesubTree := d212 :: d200_l4
private theorem d200_l3_ok : checkDesubChildren certSigmaS10Tbl st_3354 A0 0 T 3 d200_l3 = true := checkDesubChildren_cons_of d212_ok d200_l4_ok
private def d213 : DesubTree := (DL 0)
private theorem d213_ok : checkDesubTree certSigmaS10Tbl st_3354 (A0.setS 0 2) d213 = true := rfl
private def d200_l2 : List DesubTree := d213 :: d200_l3
private theorem d200_l2_ok : checkDesubChildren certSigmaS10Tbl st_3354 A0 0 T 2 d200_l2 = true := checkDesubChildren_cons_of d213_ok d200_l3_ok
private def d214 : DesubTree := (DL 0)
private theorem d214_ok : checkDesubTree certSigmaS10Tbl st_3354 (A0.setS 0 1) d214 = true := rfl
private def d200_l1 : List DesubTree := d214 :: d200_l2
private theorem d200_l1_ok : checkDesubChildren certSigmaS10Tbl st_3354 A0 0 T 1 d200_l1 = true := checkDesubChildren_cons_of d214_ok d200_l2_ok
private def d215 : DesubTree := (DL 0)
private theorem d215_ok : checkDesubTree certSigmaS10Tbl st_3354 (A0.setS 0 0) d215 = true := rfl
private def d200_l0 : List DesubTree := d215 :: d200_l1
private theorem d200_l0_ok : checkDesubChildren certSigmaS10Tbl st_3354 A0 0 T 0 d200_l0 = true := checkDesubChildren_cons_of d215_ok d200_l1_ok
private def d200 : DesubTree := BS 0 d200_l0
private theorem d200_ok : checkDesubTree certSigmaS10Tbl st_3354 A0 d200 = true := checkDesubTree_branchS_of rfl d200_l0_ok
private theorem st_3354_ok : ∃ st mv, certSigmaS10Tbl.get 3354 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3354) (mv := MD d200) rfl (checkSigmaMove_desub_of rfl d200_ok)

private def st_3355 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d216_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 809 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d216_tl_ok : checkDesubChildren certSigmaS10Tbl st_3355 A0 0 T 0 d216_tl = true := rfl
private def d216 : DesubTree := BS 0 d216_tl
private theorem d216_ok : checkDesubTree certSigmaS10Tbl st_3355 A0 d216 = true := checkDesubTree_branchS_of rfl d216_tl_ok
private theorem st_3355_ok : ∃ st mv, certSigmaS10Tbl.get 3355 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3355) (mv := MD d216) rfl (checkSigmaMove_desub_of rfl d216_ok)

private def st_3356 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d217_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 810 0 1 0 0 [1,0,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d217_tl_ok : checkDesubChildren certSigmaS10Tbl st_3356 A0 0 T 0 d217_tl = true := rfl
private def d217 : DesubTree := BS 0 d217_tl
private theorem d217_ok : checkDesubTree certSigmaS10Tbl st_3356 A0 d217 = true := checkDesubTree_branchS_of rfl d217_tl_ok
private theorem st_3356_ok : ∃ st mv, certSigmaS10Tbl.get 3356 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3356) (mv := MD d217) rfl (checkSigmaMove_desub_of rfl d217_ok)

private def st_3357 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d218_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3791 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d218_tl_ok : checkDesubChildren certSigmaS10Tbl st_3357 A0 0 T 0 d218_tl = true := rfl
private def d218 : DesubTree := BS 0 d218_tl
private theorem d218_ok : checkDesubTree certSigmaS10Tbl st_3357 A0 d218 = true := checkDesubTree_branchS_of rfl d218_tl_ok
private theorem st_3357_ok : ∃ st mv, certSigmaS10Tbl.get 3357 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3357) (mv := MD d218) rfl (checkSigmaMove_desub_of rfl d218_ok)

private def sl3 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3794 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 3358 sl3 = true := rfl

private def st_3359 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 7)
private def d219_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d219_tl_ok : checkDesubChildren certSigmaS10Tbl st_3359 A0 0 T 7 d219_tl = true := rfl
private def d220_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d220_tl_ok : checkDesubChildren certSigmaS10Tbl st_3359 (A0.setS 0 6) 2 F 5 d220_tl = true := rfl
private def d221_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3772 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d221_tl_ok : checkDesubChildren certSigmaS10Tbl st_3359 ((A0.setS 0 6).setP 2 4) 1 T 0 d221_tl = true := rfl
private def d221 : DesubTree := BS 1 d221_tl
private theorem d221_ok : checkDesubTree certSigmaS10Tbl st_3359 ((A0.setS 0 6).setP 2 4) d221 = true := checkDesubTree_branchS_of rfl d221_tl_ok
private def d220_l4 : List DesubTree := d221 :: d220_tl
private theorem d220_l4_ok : checkDesubChildren certSigmaS10Tbl st_3359 (A0.setS 0 6) 2 F 4 d220_l4 = true := checkDesubChildren_cons_of d221_ok d220_tl_ok
private def d222 : DesubTree := (DG 3 1)
private theorem d222_ok : checkDesubTree certSigmaS10Tbl st_3359 ((A0.setS 0 6).setP 2 3) d222 = true := rfl
private def d220_l3 : List DesubTree := d222 :: d220_l4
private theorem d220_l3_ok : checkDesubChildren certSigmaS10Tbl st_3359 (A0.setS 0 6) 2 F 3 d220_l3 = true := checkDesubChildren_cons_of d222_ok d220_l4_ok
private def d223 : DesubTree := (DG 3 1)
private theorem d223_ok : checkDesubTree certSigmaS10Tbl st_3359 ((A0.setS 0 6).setP 2 2) d223 = true := rfl
private def d220_l2 : List DesubTree := d223 :: d220_l3
private theorem d220_l2_ok : checkDesubChildren certSigmaS10Tbl st_3359 (A0.setS 0 6) 2 F 2 d220_l2 = true := checkDesubChildren_cons_of d223_ok d220_l3_ok
private def d224 : DesubTree := (DG 3 1)
private theorem d224_ok : checkDesubTree certSigmaS10Tbl st_3359 ((A0.setS 0 6).setP 2 1) d224 = true := rfl
private def d220_l1 : List DesubTree := d224 :: d220_l2
private theorem d220_l1_ok : checkDesubChildren certSigmaS10Tbl st_3359 (A0.setS 0 6) 2 F 1 d220_l1 = true := checkDesubChildren_cons_of d224_ok d220_l2_ok
private def d225 : DesubTree := (DG 3 1)
private theorem d225_ok : checkDesubTree certSigmaS10Tbl st_3359 ((A0.setS 0 6).setP 2 0) d225 = true := rfl
private def d220_l0 : List DesubTree := d225 :: d220_l1
private theorem d220_l0_ok : checkDesubChildren certSigmaS10Tbl st_3359 (A0.setS 0 6) 2 F 0 d220_l0 = true := checkDesubChildren_cons_of d225_ok d220_l1_ok
private def d220 : DesubTree := BP 2 d220_l0
private theorem d220_ok : checkDesubTree certSigmaS10Tbl st_3359 (A0.setS 0 6) d220 = true := checkDesubTree_branchP_of rfl d220_l0_ok
private def d219_l6 : List DesubTree := d220 :: d219_tl
private theorem d219_l6_ok : checkDesubChildren certSigmaS10Tbl st_3359 A0 0 T 6 d219_l6 = true := checkDesubChildren_cons_of d220_ok d219_tl_ok
private def d226 : DesubTree := (DL 0)
private theorem d226_ok : checkDesubTree certSigmaS10Tbl st_3359 (A0.setS 0 5) d226 = true := rfl
private def d219_l5 : List DesubTree := d226 :: d219_l6
private theorem d219_l5_ok : checkDesubChildren certSigmaS10Tbl st_3359 A0 0 T 5 d219_l5 = true := checkDesubChildren_cons_of d226_ok d219_l6_ok
private def d227 : DesubTree := (DL 0)
private theorem d227_ok : checkDesubTree certSigmaS10Tbl st_3359 (A0.setS 0 4) d227 = true := rfl
private def d219_l4 : List DesubTree := d227 :: d219_l5
private theorem d219_l4_ok : checkDesubChildren certSigmaS10Tbl st_3359 A0 0 T 4 d219_l4 = true := checkDesubChildren_cons_of d227_ok d219_l5_ok
private def d228 : DesubTree := (DL 0)
private theorem d228_ok : checkDesubTree certSigmaS10Tbl st_3359 (A0.setS 0 3) d228 = true := rfl
private def d219_l3 : List DesubTree := d228 :: d219_l4
private theorem d219_l3_ok : checkDesubChildren certSigmaS10Tbl st_3359 A0 0 T 3 d219_l3 = true := checkDesubChildren_cons_of d228_ok d219_l4_ok
private def d229 : DesubTree := (DL 0)
private theorem d229_ok : checkDesubTree certSigmaS10Tbl st_3359 (A0.setS 0 2) d229 = true := rfl
private def d219_l2 : List DesubTree := d229 :: d219_l3
private theorem d219_l2_ok : checkDesubChildren certSigmaS10Tbl st_3359 A0 0 T 2 d219_l2 = true := checkDesubChildren_cons_of d229_ok d219_l3_ok
private def d230 : DesubTree := (DL 0)
private theorem d230_ok : checkDesubTree certSigmaS10Tbl st_3359 (A0.setS 0 1) d230 = true := rfl
private def d219_l1 : List DesubTree := d230 :: d219_l2
private theorem d219_l1_ok : checkDesubChildren certSigmaS10Tbl st_3359 A0 0 T 1 d219_l1 = true := checkDesubChildren_cons_of d230_ok d219_l2_ok
private def d231 : DesubTree := (DL 0)
private theorem d231_ok : checkDesubTree certSigmaS10Tbl st_3359 (A0.setS 0 0) d231 = true := rfl
private def d219_l0 : List DesubTree := d231 :: d219_l1
private theorem d219_l0_ok : checkDesubChildren certSigmaS10Tbl st_3359 A0 0 T 0 d219_l0 = true := checkDesubChildren_cons_of d231_ok d219_l1_ok
private def d219 : DesubTree := BS 0 d219_l0
private theorem d219_ok : checkDesubTree certSigmaS10Tbl st_3359 A0 d219 = true := checkDesubTree_branchS_of rfl d219_l0_ok
private theorem st_3359_ok : ∃ st mv, certSigmaS10Tbl.get 3359 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3359) (mv := MD d219) rfl (checkSigmaMove_desub_of rfl d219_ok)

private def st_3360 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 3)
private def d232_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3752 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d232_tl_ok : checkDesubChildren certSigmaS10Tbl st_3360 A0 0 T 0 d232_tl = true := rfl
private def d232 : DesubTree := BS 0 d232_tl
private theorem d232_ok : checkDesubTree certSigmaS10Tbl st_3360 A0 d232 = true := checkDesubTree_branchS_of rfl d232_tl_ok
private theorem st_3360_ok : ∃ st mv, certSigmaS10Tbl.get 3360 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3360) (mv := MD d232) rfl (checkSigmaMove_desub_of rfl d232_ok)

private def st_3361 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d233_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3782 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d233_tl_ok : checkDesubChildren certSigmaS10Tbl st_3361 A0 0 T 0 d233_tl = true := rfl
private def d233 : DesubTree := BS 0 d233_tl
private theorem d233_ok : checkDesubTree certSigmaS10Tbl st_3361 A0 d233 = true := checkDesubTree_branchS_of rfl d233_tl_ok
private theorem st_3361_ok : ∃ st mv, certSigmaS10Tbl.get 3361 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3361) (mv := MD d233) rfl (checkSigmaMove_desub_of rfl d233_ok)

private def st_3362 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 7)
private def d234_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d234_tl_ok : checkDesubChildren certSigmaS10Tbl st_3362 A0 0 T 7 d234_tl = true := rfl
private def d235_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d235_tl_ok : checkDesubChildren certSigmaS10Tbl st_3362 (A0.setS 0 6) 2 F 5 d235_tl = true := rfl
private def d236_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 804 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d236_tl_ok : checkDesubChildren certSigmaS10Tbl st_3362 ((A0.setS 0 6).setP 2 4) 1 T 0 d236_tl = true := rfl
private def d236 : DesubTree := BS 1 d236_tl
private theorem d236_ok : checkDesubTree certSigmaS10Tbl st_3362 ((A0.setS 0 6).setP 2 4) d236 = true := checkDesubTree_branchS_of rfl d236_tl_ok
private def d235_l4 : List DesubTree := d236 :: d235_tl
private theorem d235_l4_ok : checkDesubChildren certSigmaS10Tbl st_3362 (A0.setS 0 6) 2 F 4 d235_l4 = true := checkDesubChildren_cons_of d236_ok d235_tl_ok
private def d237 : DesubTree := (DG 3 1)
private theorem d237_ok : checkDesubTree certSigmaS10Tbl st_3362 ((A0.setS 0 6).setP 2 3) d237 = true := rfl
private def d235_l3 : List DesubTree := d237 :: d235_l4
private theorem d235_l3_ok : checkDesubChildren certSigmaS10Tbl st_3362 (A0.setS 0 6) 2 F 3 d235_l3 = true := checkDesubChildren_cons_of d237_ok d235_l4_ok
private def d238 : DesubTree := (DG 3 1)
private theorem d238_ok : checkDesubTree certSigmaS10Tbl st_3362 ((A0.setS 0 6).setP 2 2) d238 = true := rfl
private def d235_l2 : List DesubTree := d238 :: d235_l3
private theorem d235_l2_ok : checkDesubChildren certSigmaS10Tbl st_3362 (A0.setS 0 6) 2 F 2 d235_l2 = true := checkDesubChildren_cons_of d238_ok d235_l3_ok
private def d239 : DesubTree := (DG 3 1)
private theorem d239_ok : checkDesubTree certSigmaS10Tbl st_3362 ((A0.setS 0 6).setP 2 1) d239 = true := rfl
private def d235_l1 : List DesubTree := d239 :: d235_l2
private theorem d235_l1_ok : checkDesubChildren certSigmaS10Tbl st_3362 (A0.setS 0 6) 2 F 1 d235_l1 = true := checkDesubChildren_cons_of d239_ok d235_l2_ok
private def d240 : DesubTree := (DG 3 1)
private theorem d240_ok : checkDesubTree certSigmaS10Tbl st_3362 ((A0.setS 0 6).setP 2 0) d240 = true := rfl
private def d235_l0 : List DesubTree := d240 :: d235_l1
private theorem d235_l0_ok : checkDesubChildren certSigmaS10Tbl st_3362 (A0.setS 0 6) 2 F 0 d235_l0 = true := checkDesubChildren_cons_of d240_ok d235_l1_ok
private def d235 : DesubTree := BP 2 d235_l0
private theorem d235_ok : checkDesubTree certSigmaS10Tbl st_3362 (A0.setS 0 6) d235 = true := checkDesubTree_branchP_of rfl d235_l0_ok
private def d234_l6 : List DesubTree := d235 :: d234_tl
private theorem d234_l6_ok : checkDesubChildren certSigmaS10Tbl st_3362 A0 0 T 6 d234_l6 = true := checkDesubChildren_cons_of d235_ok d234_tl_ok
private def d241 : DesubTree := (DL 0)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl st_3362 (A0.setS 0 5) d241 = true := rfl
private def d234_l5 : List DesubTree := d241 :: d234_l6
private theorem d234_l5_ok : checkDesubChildren certSigmaS10Tbl st_3362 A0 0 T 5 d234_l5 = true := checkDesubChildren_cons_of d241_ok d234_l6_ok
private def d242 : DesubTree := (DL 0)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl st_3362 (A0.setS 0 4) d242 = true := rfl
private def d234_l4 : List DesubTree := d242 :: d234_l5
private theorem d234_l4_ok : checkDesubChildren certSigmaS10Tbl st_3362 A0 0 T 4 d234_l4 = true := checkDesubChildren_cons_of d242_ok d234_l5_ok
private def d243 : DesubTree := (DL 0)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl st_3362 (A0.setS 0 3) d243 = true := rfl
private def d234_l3 : List DesubTree := d243 :: d234_l4
private theorem d234_l3_ok : checkDesubChildren certSigmaS10Tbl st_3362 A0 0 T 3 d234_l3 = true := checkDesubChildren_cons_of d243_ok d234_l4_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl st_3362 (A0.setS 0 2) d244 = true := rfl
private def d234_l2 : List DesubTree := d244 :: d234_l3
private theorem d234_l2_ok : checkDesubChildren certSigmaS10Tbl st_3362 A0 0 T 2 d234_l2 = true := checkDesubChildren_cons_of d244_ok d234_l3_ok
private def d245 : DesubTree := (DL 0)
private theorem d245_ok : checkDesubTree certSigmaS10Tbl st_3362 (A0.setS 0 1) d245 = true := rfl
private def d234_l1 : List DesubTree := d245 :: d234_l2
private theorem d234_l1_ok : checkDesubChildren certSigmaS10Tbl st_3362 A0 0 T 1 d234_l1 = true := checkDesubChildren_cons_of d245_ok d234_l2_ok
private def d246 : DesubTree := (DL 0)
private theorem d246_ok : checkDesubTree certSigmaS10Tbl st_3362 (A0.setS 0 0) d246 = true := rfl
private def d234_l0 : List DesubTree := d246 :: d234_l1
private theorem d234_l0_ok : checkDesubChildren certSigmaS10Tbl st_3362 A0 0 T 0 d234_l0 = true := checkDesubChildren_cons_of d246_ok d234_l1_ok
private def d234 : DesubTree := BS 0 d234_l0
private theorem d234_ok : checkDesubTree certSigmaS10Tbl st_3362 A0 d234 = true := checkDesubTree_branchS_of rfl d234_l0_ok
private theorem st_3362_ok : ∃ st mv, certSigmaS10Tbl.get 3362 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3362) (mv := MD d234) rfl (checkSigmaMove_desub_of rfl d234_ok)

private def st_3363 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d247_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 789 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d247_tl_ok : checkDesubChildren certSigmaS10Tbl st_3363 A0 0 T 0 d247_tl = true := rfl
private def d247 : DesubTree := BS 0 d247_tl
private theorem d247_ok : checkDesubTree certSigmaS10Tbl st_3363 A0 d247 = true := checkDesubTree_branchS_of rfl d247_tl_ok
private theorem st_3363_ok : ∃ st mv, certSigmaS10Tbl.get 3363 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3363) (mv := MD d247) rfl (checkSigmaMove_desub_of rfl d247_ok)

private def st_3364 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d248_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 796 0 1 0 0 [1,0,2,3,4,6,5,7,8])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d248_tl_ok : checkDesubChildren certSigmaS10Tbl st_3364 A0 0 T 0 d248_tl = true := rfl
private def d248 : DesubTree := BS 0 d248_tl
private theorem d248_ok : checkDesubTree certSigmaS10Tbl st_3364 A0 d248 = true := checkDesubTree_branchS_of rfl d248_tl_ok
private theorem st_3364_ok : ∃ st mv, certSigmaS10Tbl.get 3364 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3364) (mv := MD d248) rfl (checkSigmaMove_desub_of rfl d248_ok)

private def st_3365 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 15)
private def d249_tl : List DesubTree := [(DR 0)]
private theorem d249_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 A0 0 F 8 d249_tl = true := rfl
private def d250_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d250_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 7) 1 T 7 d250_tl = true := rfl
private def d251_tl : List DesubTree := [(DG 4 1)]
private theorem d251_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 6) 2 F 8 d251_tl = true := rfl
private def d252_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d252_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 7) 3 T 7 d252_tl = true := rfl
private def d253_tl : List DesubTree := [(DG 8 1),(DG 8 1),(DR 3),(DG 8 1),(DR 3),(DR 3),(DG 8 1),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DN (SW 676 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]
private theorem d253_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 3 6) 1 F 0 d253_tl = true := rfl
private def d253 : DesubTree := BP 1 d253_tl
private theorem d253_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 3 6) d253 = true := checkDesubTree_branchP_of rfl d253_tl_ok
private def d252_l6 : List DesubTree := d253 :: d252_tl
private theorem d252_l6_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 7) 3 T 6 d252_l6 = true := checkDesubChildren_cons_of d253_ok d252_tl_ok
private def d254 : DesubTree := (DG 2 0)
private theorem d254_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 3 5) d254 = true := rfl
private def d252_l5 : List DesubTree := d254 :: d252_l6
private theorem d252_l5_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 7) 3 T 5 d252_l5 = true := checkDesubChildren_cons_of d254_ok d252_l6_ok
private def d255 : DesubTree := (DG 2 0)
private theorem d255_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 3 4) d255 = true := rfl
private def d252_l4 : List DesubTree := d255 :: d252_l5
private theorem d252_l4_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 7) 3 T 4 d252_l4 = true := checkDesubChildren_cons_of d255_ok d252_l5_ok
private def d256 : DesubTree := (DG 2 0)
private theorem d256_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 3 3) d256 = true := rfl
private def d252_l3 : List DesubTree := d256 :: d252_l4
private theorem d252_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 7) 3 T 3 d252_l3 = true := checkDesubChildren_cons_of d256_ok d252_l4_ok
private def d257 : DesubTree := (DG 2 0)
private theorem d257_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 3 2) d257 = true := rfl
private def d252_l2 : List DesubTree := d257 :: d252_l3
private theorem d252_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 7) 3 T 2 d252_l2 = true := checkDesubChildren_cons_of d257_ok d252_l3_ok
private def d258 : DesubTree := (DG 2 0)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 3 1) d258 = true := rfl
private def d252_l1 : List DesubTree := d258 :: d252_l2
private theorem d252_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 7) 3 T 1 d252_l1 = true := checkDesubChildren_cons_of d258_ok d252_l2_ok
private def d259 : DesubTree := (DG 2 0)
private theorem d259_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 7).setS 1 6).setP 2 7).setS 3 0) d259 = true := rfl
private def d252_l0 : List DesubTree := d259 :: d252_l1
private theorem d252_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 7) 3 T 0 d252_l0 = true := checkDesubChildren_cons_of d259_ok d252_l1_ok
private def d252 : DesubTree := BS 3 d252_l0
private theorem d252_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 7) d252 = true := checkDesubTree_branchS_of rfl d252_l0_ok
private def d251_l7 : List DesubTree := d252 :: d251_tl
private theorem d251_l7_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 6) 2 F 7 d251_l7 = true := checkDesubChildren_cons_of d252_ok d251_tl_ok
private def d260 : DesubTree := (DG 4 1)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 6) d260 = true := rfl
private def d251_l6 : List DesubTree := d260 :: d251_l7
private theorem d251_l6_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 6) 2 F 6 d251_l6 = true := checkDesubChildren_cons_of d260_ok d251_l7_ok
private def d261 : DesubTree := (DG 4 1)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 5) d261 = true := rfl
private def d251_l5 : List DesubTree := d261 :: d251_l6
private theorem d251_l5_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 6) 2 F 5 d251_l5 = true := checkDesubChildren_cons_of d261_ok d251_l6_ok
private def d262 : DesubTree := (DG 4 1)
private theorem d262_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 4) d262 = true := rfl
private def d251_l4 : List DesubTree := d262 :: d251_l5
private theorem d251_l4_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 6) 2 F 4 d251_l4 = true := checkDesubChildren_cons_of d262_ok d251_l5_ok
private def d263 : DesubTree := (DG 4 1)
private theorem d263_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 3) d263 = true := rfl
private def d251_l3 : List DesubTree := d263 :: d251_l4
private theorem d251_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 6) 2 F 3 d251_l3 = true := checkDesubChildren_cons_of d263_ok d251_l4_ok
private def d264 : DesubTree := (DG 4 1)
private theorem d264_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 2) d264 = true := rfl
private def d251_l2 : List DesubTree := d264 :: d251_l3
private theorem d251_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 6) 2 F 2 d251_l2 = true := checkDesubChildren_cons_of d264_ok d251_l3_ok
private def d265 : DesubTree := (DG 4 1)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 1) d265 = true := rfl
private def d251_l1 : List DesubTree := d265 :: d251_l2
private theorem d251_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 6) 2 F 1 d251_l1 = true := checkDesubChildren_cons_of d265_ok d251_l2_ok
private def d266 : DesubTree := (DG 4 1)
private theorem d266_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 7).setS 1 6).setP 2 0) d266 = true := rfl
private def d251_l0 : List DesubTree := d266 :: d251_l1
private theorem d251_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 6) 2 F 0 d251_l0 = true := checkDesubChildren_cons_of d266_ok d251_l1_ok
private def d251 : DesubTree := BP 2 d251_l0
private theorem d251_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 6) d251 = true := checkDesubTree_branchP_of rfl d251_l0_ok
private def d250_l6 : List DesubTree := d251 :: d250_tl
private theorem d250_l6_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 7) 1 T 6 d250_l6 = true := checkDesubChildren_cons_of d251_ok d250_tl_ok
private def d267 : DesubTree := (DG 0 0)
private theorem d267_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 5) d267 = true := rfl
private def d250_l5 : List DesubTree := d267 :: d250_l6
private theorem d250_l5_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 7) 1 T 5 d250_l5 = true := checkDesubChildren_cons_of d267_ok d250_l6_ok
private def d268 : DesubTree := (DG 0 0)
private theorem d268_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 4) d268 = true := rfl
private def d250_l4 : List DesubTree := d268 :: d250_l5
private theorem d250_l4_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 7) 1 T 4 d250_l4 = true := checkDesubChildren_cons_of d268_ok d250_l5_ok
private def d269 : DesubTree := (DG 0 0)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 3) d269 = true := rfl
private def d250_l3 : List DesubTree := d269 :: d250_l4
private theorem d250_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 7) 1 T 3 d250_l3 = true := checkDesubChildren_cons_of d269_ok d250_l4_ok
private def d270 : DesubTree := (DG 0 0)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 2) d270 = true := rfl
private def d250_l2 : List DesubTree := d270 :: d250_l3
private theorem d250_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 7) 1 T 2 d250_l2 = true := checkDesubChildren_cons_of d270_ok d250_l3_ok
private def d271 : DesubTree := (DG 0 0)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 1) d271 = true := rfl
private def d250_l1 : List DesubTree := d271 :: d250_l2
private theorem d250_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 7) 1 T 1 d250_l1 = true := checkDesubChildren_cons_of d271_ok d250_l2_ok
private def d272 : DesubTree := (DG 0 0)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 7).setS 1 0) d272 = true := rfl
private def d250_l0 : List DesubTree := d272 :: d250_l1
private theorem d250_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 7) 1 T 0 d250_l0 = true := checkDesubChildren_cons_of d272_ok d250_l1_ok
private def d250 : DesubTree := BS 1 d250_l0
private theorem d250_ok : checkDesubTree certSigmaS10Tbl st_3365 (A0.setP 0 7) d250 = true := checkDesubTree_branchS_of rfl d250_l0_ok
private def d249_l7 : List DesubTree := d250 :: d249_tl
private theorem d249_l7_ok : checkDesubChildren certSigmaS10Tbl st_3365 A0 0 F 7 d249_l7 = true := checkDesubChildren_cons_of d250_ok d249_tl_ok
private def d273_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d273_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 6) 1 T 3 d273_tl = true := rfl
private def d274_tl : List DesubTree := [(DG 4 1),(DG 4 1),(BS 3 [(DG 2 0),(DG 2 0),(BP 1 [(DG 8 1),(DG 8 1),(DR 3),(DG 8 1),(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 8 1),(DR 3)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 4 1),(DG 4 1)]
private theorem d274_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 6).setS 1 2) 2 F 4 d274_tl = true := rfl
private def d275 : DesubTree := (DG 4 1)
private theorem d275_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 6).setS 1 2).setP 2 3) d275 = true := rfl
private def d274_l3 : List DesubTree := d275 :: d274_tl
private theorem d274_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 6).setS 1 2) 2 F 3 d274_l3 = true := checkDesubChildren_cons_of d275_ok d274_tl_ok
private def d276 : DesubTree := (DG 4 1)
private theorem d276_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 6).setS 1 2).setP 2 2) d276 = true := rfl
private def d274_l2 : List DesubTree := d276 :: d274_l3
private theorem d274_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 6).setS 1 2) 2 F 2 d274_l2 = true := checkDesubChildren_cons_of d276_ok d274_l3_ok
private def d277 : DesubTree := (DG 4 1)
private theorem d277_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 6).setS 1 2).setP 2 1) d277 = true := rfl
private def d274_l1 : List DesubTree := d277 :: d274_l2
private theorem d274_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 6).setS 1 2) 2 F 1 d274_l1 = true := checkDesubChildren_cons_of d277_ok d274_l2_ok
private def d278 : DesubTree := (DG 4 1)
private theorem d278_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 6).setS 1 2).setP 2 0) d278 = true := rfl
private def d274_l0 : List DesubTree := d278 :: d274_l1
private theorem d274_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 6).setS 1 2) 2 F 0 d274_l0 = true := checkDesubChildren_cons_of d278_ok d274_l1_ok
private def d274 : DesubTree := BP 2 d274_l0
private theorem d274_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 6).setS 1 2) d274 = true := checkDesubTree_branchP_of rfl d274_l0_ok
private def d273_l2 : List DesubTree := d274 :: d273_tl
private theorem d273_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 6) 1 T 2 d273_l2 = true := checkDesubChildren_cons_of d274_ok d273_tl_ok
private def d279 : DesubTree := (DG 0 0)
private theorem d279_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 6).setS 1 1) d279 = true := rfl
private def d273_l1 : List DesubTree := d279 :: d273_l2
private theorem d273_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 6) 1 T 1 d273_l1 = true := checkDesubChildren_cons_of d279_ok d273_l2_ok
private def d280 : DesubTree := (DG 0 0)
private theorem d280_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 6).setS 1 0) d280 = true := rfl
private def d273_l0 : List DesubTree := d280 :: d273_l1
private theorem d273_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 6) 1 T 0 d273_l0 = true := checkDesubChildren_cons_of d280_ok d273_l1_ok
private def d273 : DesubTree := BS 1 d273_l0
private theorem d273_ok : checkDesubTree certSigmaS10Tbl st_3365 (A0.setP 0 6) d273 = true := checkDesubTree_branchS_of rfl d273_l0_ok
private def d249_l6 : List DesubTree := d273 :: d249_l7
private theorem d249_l6_ok : checkDesubChildren certSigmaS10Tbl st_3365 A0 0 F 6 d249_l6 = true := checkDesubChildren_cons_of d273_ok d249_l7_ok
private def d281 : DesubTree := (DR 0)
private theorem d281_ok : checkDesubTree certSigmaS10Tbl st_3365 (A0.setP 0 5) d281 = true := rfl
private def d249_l5 : List DesubTree := d281 :: d249_l6
private theorem d249_l5_ok : checkDesubChildren certSigmaS10Tbl st_3365 A0 0 F 5 d249_l5 = true := checkDesubChildren_cons_of d281_ok d249_l6_ok
private def d282 : DesubTree := (DR 0)
private theorem d282_ok : checkDesubTree certSigmaS10Tbl st_3365 (A0.setP 0 4) d282 = true := rfl
private def d249_l4 : List DesubTree := d282 :: d249_l5
private theorem d249_l4_ok : checkDesubChildren certSigmaS10Tbl st_3365 A0 0 F 4 d249_l4 = true := checkDesubChildren_cons_of d282_ok d249_l5_ok
private def d283_tl : List DesubTree := [(DG 0 0)]
private theorem d283_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 10 d283_tl = true := rfl
private def d284_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d284_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 9) 2 F 4 d284_tl = true := rfl
private def d285 : DesubTree := (BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 8 1),(DG 8 1),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1)]),(DR 3),(DR 3),(DG 8 1),(DG 8 1),(DR 3)]),(DG 2 0)])
private theorem d285_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 3).setS 1 9).setP 2 3) d285 = true := rfl
private def d284_l3 : List DesubTree := d285 :: d284_tl
private theorem d284_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 9) 2 F 3 d284_l3 = true := checkDesubChildren_cons_of d285_ok d284_tl_ok
private def d286 : DesubTree := (DG 4 1)
private theorem d286_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 3).setS 1 9).setP 2 2) d286 = true := rfl
private def d284_l2 : List DesubTree := d286 :: d284_l3
private theorem d284_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 9) 2 F 2 d284_l2 = true := checkDesubChildren_cons_of d286_ok d284_l3_ok
private def d287 : DesubTree := (DG 4 1)
private theorem d287_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 3).setS 1 9).setP 2 1) d287 = true := rfl
private def d284_l1 : List DesubTree := d287 :: d284_l2
private theorem d284_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 9) 2 F 1 d284_l1 = true := checkDesubChildren_cons_of d287_ok d284_l2_ok
private def d288 : DesubTree := (DG 4 1)
private theorem d288_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 3).setS 1 9).setP 2 0) d288 = true := rfl
private def d284_l0 : List DesubTree := d288 :: d284_l1
private theorem d284_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 9) 2 F 0 d284_l0 = true := checkDesubChildren_cons_of d288_ok d284_l1_ok
private def d284 : DesubTree := BP 2 d284_l0
private theorem d284_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 9) d284 = true := checkDesubTree_branchP_of rfl d284_l0_ok
private def d283_l9 : List DesubTree := d284 :: d283_tl
private theorem d283_l9_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 9 d283_l9 = true := checkDesubChildren_cons_of d284_ok d283_tl_ok
private def d289 : DesubTree := (DG 0 0)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 8) d289 = true := rfl
private def d283_l8 : List DesubTree := d289 :: d283_l9
private theorem d283_l8_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 8 d283_l8 = true := checkDesubChildren_cons_of d289_ok d283_l9_ok
private def d290 : DesubTree := (DG 0 0)
private theorem d290_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 7) d290 = true := rfl
private def d283_l7 : List DesubTree := d290 :: d283_l8
private theorem d283_l7_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 7 d283_l7 = true := checkDesubChildren_cons_of d290_ok d283_l8_ok
private def d291 : DesubTree := (DG 0 0)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 6) d291 = true := rfl
private def d283_l6 : List DesubTree := d291 :: d283_l7
private theorem d283_l6_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 6 d283_l6 = true := checkDesubChildren_cons_of d291_ok d283_l7_ok
private def d292 : DesubTree := (DG 0 0)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 5) d292 = true := rfl
private def d283_l5 : List DesubTree := d292 :: d283_l6
private theorem d283_l5_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 5 d283_l5 = true := checkDesubChildren_cons_of d292_ok d283_l6_ok
private def d293 : DesubTree := (DG 0 0)
private theorem d293_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 4) d293 = true := rfl
private def d283_l4 : List DesubTree := d293 :: d283_l5
private theorem d283_l4_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 4 d283_l4 = true := checkDesubChildren_cons_of d293_ok d283_l5_ok
private def d294 : DesubTree := (DG 0 0)
private theorem d294_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 3) d294 = true := rfl
private def d283_l3 : List DesubTree := d294 :: d283_l4
private theorem d283_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 3 d283_l3 = true := checkDesubChildren_cons_of d294_ok d283_l4_ok
private def d295 : DesubTree := (DG 0 0)
private theorem d295_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 2) d295 = true := rfl
private def d283_l2 : List DesubTree := d295 :: d283_l3
private theorem d283_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 2 d283_l2 = true := checkDesubChildren_cons_of d295_ok d283_l3_ok
private def d296 : DesubTree := (DG 0 0)
private theorem d296_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 1) d296 = true := rfl
private def d283_l1 : List DesubTree := d296 :: d283_l2
private theorem d283_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 1 d283_l1 = true := checkDesubChildren_cons_of d296_ok d283_l2_ok
private def d297 : DesubTree := (DG 0 0)
private theorem d297_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 3).setS 1 0) d297 = true := rfl
private def d283_l0 : List DesubTree := d297 :: d283_l1
private theorem d283_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 3) 1 T 0 d283_l0 = true := checkDesubChildren_cons_of d297_ok d283_l1_ok
private def d283 : DesubTree := BS 1 d283_l0
private theorem d283_ok : checkDesubTree certSigmaS10Tbl st_3365 (A0.setP 0 3) d283 = true := checkDesubTree_branchS_of rfl d283_l0_ok
private def d249_l3 : List DesubTree := d283 :: d249_l4
private theorem d249_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 A0 0 F 3 d249_l3 = true := checkDesubChildren_cons_of d283_ok d249_l4_ok
private def d298 : DesubTree := (DR 0)
private theorem d298_ok : checkDesubTree certSigmaS10Tbl st_3365 (A0.setP 0 2) d298 = true := rfl
private def d249_l2 : List DesubTree := d298 :: d249_l3
private theorem d249_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 A0 0 F 2 d249_l2 = true := checkDesubChildren_cons_of d298_ok d249_l3_ok
private def d299_tl : List DesubTree := []
private theorem d299_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 11 d299_tl = true := rfl
private def d300_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d300_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 10) 2 F 2 d300_tl = true := rfl
private def d301_tl : List DesubTree := [(DG 2 0),(BP 1 [(DG 8 1),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 3),(DG 8 1),(DR 3),(DR 3),(DG 8 1),(DG 8 1),(DR 3)])]
private theorem d301_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) 3 T 9 d301_tl = true := rfl
private def d302 : DesubTree := (BP 1 [(DG 8 1),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 3),(DG 8 1),(DR 3),(DR 3),(DG 8 1),(DG 8 1),(DR 3)])
private theorem d302_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 3 8) d302 = true := rfl
private def d301_l8 : List DesubTree := d302 :: d301_tl
private theorem d301_l8_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) 3 T 8 d301_l8 = true := checkDesubChildren_cons_of d302_ok d301_tl_ok
private def d303 : DesubTree := (DG 2 0)
private theorem d303_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 3 7) d303 = true := rfl
private def d301_l7 : List DesubTree := d303 :: d301_l8
private theorem d301_l7_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) 3 T 7 d301_l7 = true := checkDesubChildren_cons_of d303_ok d301_l8_ok
private def d304 : DesubTree := (DG 2 0)
private theorem d304_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 3 6) d304 = true := rfl
private def d301_l6 : List DesubTree := d304 :: d301_l7
private theorem d301_l6_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) 3 T 6 d301_l6 = true := checkDesubChildren_cons_of d304_ok d301_l7_ok
private def d305 : DesubTree := (DG 2 0)
private theorem d305_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 3 5) d305 = true := rfl
private def d301_l5 : List DesubTree := d305 :: d301_l6
private theorem d301_l5_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) 3 T 5 d301_l5 = true := checkDesubChildren_cons_of d305_ok d301_l6_ok
private def d306 : DesubTree := (DG 2 0)
private theorem d306_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 3 4) d306 = true := rfl
private def d301_l4 : List DesubTree := d306 :: d301_l5
private theorem d301_l4_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) 3 T 4 d301_l4 = true := checkDesubChildren_cons_of d306_ok d301_l5_ok
private def d307 : DesubTree := (DG 2 0)
private theorem d307_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 3 3) d307 = true := rfl
private def d301_l3 : List DesubTree := d307 :: d301_l4
private theorem d301_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) 3 T 3 d301_l3 = true := checkDesubChildren_cons_of d307_ok d301_l4_ok
private def d308 : DesubTree := (DG 2 0)
private theorem d308_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 3 2) d308 = true := rfl
private def d301_l2 : List DesubTree := d308 :: d301_l3
private theorem d301_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) 3 T 2 d301_l2 = true := checkDesubChildren_cons_of d308_ok d301_l3_ok
private def d309 : DesubTree := (DG 2 0)
private theorem d309_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 3 1) d309 = true := rfl
private def d301_l1 : List DesubTree := d309 :: d301_l2
private theorem d301_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) 3 T 1 d301_l1 = true := checkDesubChildren_cons_of d309_ok d301_l2_ok
private def d310 : DesubTree := (DG 2 0)
private theorem d310_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 3 0) d310 = true := rfl
private def d301_l0 : List DesubTree := d310 :: d301_l1
private theorem d301_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) 3 T 0 d301_l0 = true := checkDesubChildren_cons_of d310_ok d301_l1_ok
private def d301 : DesubTree := BS 3 d301_l0
private theorem d301_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 1) d301 = true := checkDesubTree_branchS_of rfl d301_l0_ok
private def d300_l1 : List DesubTree := d301 :: d300_tl
private theorem d300_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 10) 2 F 1 d300_l1 = true := checkDesubChildren_cons_of d301_ok d300_tl_ok
private def d311 : DesubTree := (DG 4 1)
private theorem d311_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 10).setP 2 0) d311 = true := rfl
private def d300_l0 : List DesubTree := d311 :: d300_l1
private theorem d300_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 10) 2 F 0 d300_l0 = true := checkDesubChildren_cons_of d311_ok d300_l1_ok
private def d300 : DesubTree := BP 2 d300_l0
private theorem d300_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 10) d300 = true := checkDesubTree_branchP_of rfl d300_l0_ok
private def d299_l10 : List DesubTree := d300 :: d299_tl
private theorem d299_l10_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 10 d299_l10 = true := checkDesubChildren_cons_of d300_ok d299_tl_ok
private def d312 : DesubTree := (DG 0 0)
private theorem d312_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 9) d312 = true := rfl
private def d299_l9 : List DesubTree := d312 :: d299_l10
private theorem d299_l9_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 9 d299_l9 = true := checkDesubChildren_cons_of d312_ok d299_l10_ok
private def d313_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d313_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 8) 2 F 2 d313_tl = true := rfl
private def d314_tl : List DesubTree := [(DG 2 0),(BP 1 [(DG 8 1),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 3),(DG 8 1),(DR 3),(DR 3),(DG 8 1),(DG 8 1),(DR 3)])]
private theorem d314_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) 3 T 9 d314_tl = true := rfl
private def d315 : DesubTree := (BP 1 [(DG 8 1),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 3),(DG 8 1),(DR 3),(DR 3),(DG 8 1),(DG 8 1),(DR 3)])
private theorem d315_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 3 8) d315 = true := rfl
private def d314_l8 : List DesubTree := d315 :: d314_tl
private theorem d314_l8_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) 3 T 8 d314_l8 = true := checkDesubChildren_cons_of d315_ok d314_tl_ok
private def d316 : DesubTree := (DG 2 0)
private theorem d316_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 3 7) d316 = true := rfl
private def d314_l7 : List DesubTree := d316 :: d314_l8
private theorem d314_l7_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) 3 T 7 d314_l7 = true := checkDesubChildren_cons_of d316_ok d314_l8_ok
private def d317 : DesubTree := (DG 2 0)
private theorem d317_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 3 6) d317 = true := rfl
private def d314_l6 : List DesubTree := d317 :: d314_l7
private theorem d314_l6_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) 3 T 6 d314_l6 = true := checkDesubChildren_cons_of d317_ok d314_l7_ok
private def d318 : DesubTree := (DG 2 0)
private theorem d318_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 3 5) d318 = true := rfl
private def d314_l5 : List DesubTree := d318 :: d314_l6
private theorem d314_l5_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) 3 T 5 d314_l5 = true := checkDesubChildren_cons_of d318_ok d314_l6_ok
private def d319 : DesubTree := (DG 2 0)
private theorem d319_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 3 4) d319 = true := rfl
private def d314_l4 : List DesubTree := d319 :: d314_l5
private theorem d314_l4_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) 3 T 4 d314_l4 = true := checkDesubChildren_cons_of d319_ok d314_l5_ok
private def d320 : DesubTree := (DG 2 0)
private theorem d320_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 3 3) d320 = true := rfl
private def d314_l3 : List DesubTree := d320 :: d314_l4
private theorem d314_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) 3 T 3 d314_l3 = true := checkDesubChildren_cons_of d320_ok d314_l4_ok
private def d321 : DesubTree := (DG 2 0)
private theorem d321_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 3 2) d321 = true := rfl
private def d314_l2 : List DesubTree := d321 :: d314_l3
private theorem d314_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) 3 T 2 d314_l2 = true := checkDesubChildren_cons_of d321_ok d314_l3_ok
private def d322 : DesubTree := (DG 2 0)
private theorem d322_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 3 1) d322 = true := rfl
private def d314_l1 : List DesubTree := d322 :: d314_l2
private theorem d314_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) 3 T 1 d314_l1 = true := checkDesubChildren_cons_of d322_ok d314_l2_ok
private def d323 : DesubTree := (DG 2 0)
private theorem d323_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 3 0) d323 = true := rfl
private def d314_l0 : List DesubTree := d323 :: d314_l1
private theorem d314_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) 3 T 0 d314_l0 = true := checkDesubChildren_cons_of d323_ok d314_l1_ok
private def d314 : DesubTree := BS 3 d314_l0
private theorem d314_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 1) d314 = true := checkDesubTree_branchS_of rfl d314_l0_ok
private def d313_l1 : List DesubTree := d314 :: d313_tl
private theorem d313_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 8) 2 F 1 d313_l1 = true := checkDesubChildren_cons_of d314_ok d313_tl_ok
private def d324 : DesubTree := (DG 4 1)
private theorem d324_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 1).setS 1 8).setP 2 0) d324 = true := rfl
private def d313_l0 : List DesubTree := d324 :: d313_l1
private theorem d313_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 8) 2 F 0 d313_l0 = true := checkDesubChildren_cons_of d324_ok d313_l1_ok
private def d313 : DesubTree := BP 2 d313_l0
private theorem d313_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 8) d313 = true := checkDesubTree_branchP_of rfl d313_l0_ok
private def d299_l8 : List DesubTree := d313 :: d299_l9
private theorem d299_l8_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 8 d299_l8 = true := checkDesubChildren_cons_of d313_ok d299_l9_ok
private def d325 : DesubTree := (DG 0 0)
private theorem d325_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 7) d325 = true := rfl
private def d299_l7 : List DesubTree := d325 :: d299_l8
private theorem d299_l7_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 7 d299_l7 = true := checkDesubChildren_cons_of d325_ok d299_l8_ok
private def d326 : DesubTree := (DG 0 0)
private theorem d326_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 6) d326 = true := rfl
private def d299_l6 : List DesubTree := d326 :: d299_l7
private theorem d299_l6_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 6 d299_l6 = true := checkDesubChildren_cons_of d326_ok d299_l7_ok
private def d327 : DesubTree := (DG 0 0)
private theorem d327_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 5) d327 = true := rfl
private def d299_l5 : List DesubTree := d327 :: d299_l6
private theorem d299_l5_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 5 d299_l5 = true := checkDesubChildren_cons_of d327_ok d299_l6_ok
private def d328 : DesubTree := (DG 0 0)
private theorem d328_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 4) d328 = true := rfl
private def d299_l4 : List DesubTree := d328 :: d299_l5
private theorem d299_l4_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 4 d299_l4 = true := checkDesubChildren_cons_of d328_ok d299_l5_ok
private def d329 : DesubTree := (DG 0 0)
private theorem d329_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 3) d329 = true := rfl
private def d299_l3 : List DesubTree := d329 :: d299_l4
private theorem d299_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 3 d299_l3 = true := checkDesubChildren_cons_of d329_ok d299_l4_ok
private def d330 : DesubTree := (DG 0 0)
private theorem d330_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 2) d330 = true := rfl
private def d299_l2 : List DesubTree := d330 :: d299_l3
private theorem d299_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 2 d299_l2 = true := checkDesubChildren_cons_of d330_ok d299_l3_ok
private def d331 : DesubTree := (DG 0 0)
private theorem d331_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 1) d331 = true := rfl
private def d299_l1 : List DesubTree := d331 :: d299_l2
private theorem d299_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 1 d299_l1 = true := checkDesubChildren_cons_of d331_ok d299_l2_ok
private def d332 : DesubTree := (DG 0 0)
private theorem d332_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 1).setS 1 0) d332 = true := rfl
private def d299_l0 : List DesubTree := d332 :: d299_l1
private theorem d299_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 1) 1 T 0 d299_l0 = true := checkDesubChildren_cons_of d332_ok d299_l1_ok
private def d299 : DesubTree := BS 1 d299_l0
private theorem d299_ok : checkDesubTree certSigmaS10Tbl st_3365 (A0.setP 0 1) d299 = true := checkDesubTree_branchS_of rfl d299_l0_ok
private def d249_l1 : List DesubTree := d299 :: d249_l2
private theorem d249_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 A0 0 F 1 d249_l1 = true := checkDesubChildren_cons_of d299_ok d249_l2_ok
private def d333_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d333_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 0) 1 T 6 d333_tl = true := rfl
private def d334_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d334_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 0).setS 1 5) 2 F 1 d334_tl = true := rfl
private def d335_tl : List DesubTree := [(DG 2 0),(BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 8 1),(DR 3),(DG 8 1),(DR 3),(DR 3),(DG 8 1),(DG 8 1),(DR 3)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d335_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 5).setP 2 0) 3 T 4 d335_tl = true := rfl
private def d336 : DesubTree := (BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 8 1),(DR 3),(DG 8 1),(DR 3),(DR 3),(DG 8 1),(DG 8 1),(DR 3)])
private theorem d336_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 3 3) d336 = true := rfl
private def d335_l3 : List DesubTree := d336 :: d335_tl
private theorem d335_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 5).setP 2 0) 3 T 3 d335_l3 = true := checkDesubChildren_cons_of d336_ok d335_tl_ok
private def d337 : DesubTree := (DG 2 0)
private theorem d337_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 3 2) d337 = true := rfl
private def d335_l2 : List DesubTree := d337 :: d335_l3
private theorem d335_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 5).setP 2 0) 3 T 2 d335_l2 = true := checkDesubChildren_cons_of d337_ok d335_l3_ok
private def d338 : DesubTree := (DG 2 0)
private theorem d338_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 3 1) d338 = true := rfl
private def d335_l1 : List DesubTree := d338 :: d335_l2
private theorem d335_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 5).setP 2 0) 3 T 1 d335_l1 = true := checkDesubChildren_cons_of d338_ok d335_l2_ok
private def d339 : DesubTree := (DG 2 0)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 3 0) d339 = true := rfl
private def d335_l0 : List DesubTree := d339 :: d335_l1
private theorem d335_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 5).setP 2 0) 3 T 0 d335_l0 = true := checkDesubChildren_cons_of d339_ok d335_l1_ok
private def d335 : DesubTree := BS 3 d335_l0
private theorem d335_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 5).setP 2 0) d335 = true := checkDesubTree_branchS_of rfl d335_l0_ok
private def d334_l0 : List DesubTree := d335 :: d334_tl
private theorem d334_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 0).setS 1 5) 2 F 0 d334_l0 = true := checkDesubChildren_cons_of d335_ok d334_tl_ok
private def d334 : DesubTree := BP 2 d334_l0
private theorem d334_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 0).setS 1 5) d334 = true := checkDesubTree_branchP_of rfl d334_l0_ok
private def d333_l5 : List DesubTree := d334 :: d333_tl
private theorem d333_l5_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 0) 1 T 5 d333_l5 = true := checkDesubChildren_cons_of d334_ok d333_tl_ok
private def d340 : DesubTree := (DG 0 0)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 0).setS 1 4) d340 = true := rfl
private def d333_l4 : List DesubTree := d340 :: d333_l5
private theorem d333_l4_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 0) 1 T 4 d333_l4 = true := checkDesubChildren_cons_of d340_ok d333_l5_ok
private def d341_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d341_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 0).setS 1 3) 2 F 1 d341_tl = true := rfl
private def d342_tl : List DesubTree := [(DG 2 0),(BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 8 1),(DR 3),(DG 8 1),(DR 3),(DR 3),(DG 8 1),(DG 8 1),(DR 3)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d342_tl_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 3).setP 2 0) 3 T 4 d342_tl = true := rfl
private def d343 : DesubTree := (BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 8 1),(DR 3),(DG 8 1),(DR 3),(DR 3),(DG 8 1),(DG 8 1),(DR 3)])
private theorem d343_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 3 3) d343 = true := rfl
private def d342_l3 : List DesubTree := d343 :: d342_tl
private theorem d342_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 3).setP 2 0) 3 T 3 d342_l3 = true := checkDesubChildren_cons_of d343_ok d342_tl_ok
private def d344 : DesubTree := (DG 2 0)
private theorem d344_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 3 2) d344 = true := rfl
private def d342_l2 : List DesubTree := d344 :: d342_l3
private theorem d342_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 3).setP 2 0) 3 T 2 d342_l2 = true := checkDesubChildren_cons_of d344_ok d342_l3_ok
private def d345 : DesubTree := (DG 2 0)
private theorem d345_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 3 1) d345 = true := rfl
private def d342_l1 : List DesubTree := d345 :: d342_l2
private theorem d342_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 3).setP 2 0) 3 T 1 d342_l1 = true := checkDesubChildren_cons_of d345_ok d342_l2_ok
private def d346 : DesubTree := (DG 2 0)
private theorem d346_ok : checkDesubTree certSigmaS10Tbl st_3365 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 3 0) d346 = true := rfl
private def d342_l0 : List DesubTree := d346 :: d342_l1
private theorem d342_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 3).setP 2 0) 3 T 0 d342_l0 = true := checkDesubChildren_cons_of d346_ok d342_l1_ok
private def d342 : DesubTree := BS 3 d342_l0
private theorem d342_ok : checkDesubTree certSigmaS10Tbl st_3365 (((A0.setP 0 0).setS 1 3).setP 2 0) d342 = true := checkDesubTree_branchS_of rfl d342_l0_ok
private def d341_l0 : List DesubTree := d342 :: d341_tl
private theorem d341_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 ((A0.setP 0 0).setS 1 3) 2 F 0 d341_l0 = true := checkDesubChildren_cons_of d342_ok d341_tl_ok
private def d341 : DesubTree := BP 2 d341_l0
private theorem d341_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 0).setS 1 3) d341 = true := checkDesubTree_branchP_of rfl d341_l0_ok
private def d333_l3 : List DesubTree := d341 :: d333_l4
private theorem d333_l3_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 0) 1 T 3 d333_l3 = true := checkDesubChildren_cons_of d341_ok d333_l4_ok
private def d347 : DesubTree := (DG 0 0)
private theorem d347_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 0).setS 1 2) d347 = true := rfl
private def d333_l2 : List DesubTree := d347 :: d333_l3
private theorem d333_l2_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 0) 1 T 2 d333_l2 = true := checkDesubChildren_cons_of d347_ok d333_l3_ok
private def d348 : DesubTree := (DG 0 0)
private theorem d348_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 0).setS 1 1) d348 = true := rfl
private def d333_l1 : List DesubTree := d348 :: d333_l2
private theorem d333_l1_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 0) 1 T 1 d333_l1 = true := checkDesubChildren_cons_of d348_ok d333_l2_ok
private def d349 : DesubTree := (DG 0 0)
private theorem d349_ok : checkDesubTree certSigmaS10Tbl st_3365 ((A0.setP 0 0).setS 1 0) d349 = true := rfl
private def d333_l0 : List DesubTree := d349 :: d333_l1
private theorem d333_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 (A0.setP 0 0) 1 T 0 d333_l0 = true := checkDesubChildren_cons_of d349_ok d333_l1_ok
private def d333 : DesubTree := BS 1 d333_l0
private theorem d333_ok : checkDesubTree certSigmaS10Tbl st_3365 (A0.setP 0 0) d333 = true := checkDesubTree_branchS_of rfl d333_l0_ok
private def d249_l0 : List DesubTree := d333 :: d249_l1
private theorem d249_l0_ok : checkDesubChildren certSigmaS10Tbl st_3365 A0 0 F 0 d249_l0 = true := checkDesubChildren_cons_of d333_ok d249_l1_ok
private def d249 : DesubTree := BP 0 d249_l0
private theorem d249_ok : checkDesubTree certSigmaS10Tbl st_3365 A0 d249 = true := checkDesubTree_branchP_of rfl d249_l0_ok
private theorem st_3365_ok : ∃ st mv, certSigmaS10Tbl.get 3365 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3365) (mv := MD d249) rfl (checkSigmaMove_desub_of rfl d249_ok)

private def st_3366 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 7)
private def d350_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d350_tl_ok : checkDesubChildren certSigmaS10Tbl st_3366 A0 0 T 7 d350_tl = true := rfl
private def d351_tl : List DesubTree := [(DG 2 1)]
private theorem d351_tl_ok : checkDesubChildren certSigmaS10Tbl st_3366 (A0.setS 0 6) 1 F 8 d351_tl = true := rfl
private def d352_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 781 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d352_tl_ok : checkDesubChildren certSigmaS10Tbl st_3366 ((A0.setS 0 6).setP 1 7) 2 T 0 d352_tl = true := rfl
private def d352 : DesubTree := BS 2 d352_tl
private theorem d352_ok : checkDesubTree certSigmaS10Tbl st_3366 ((A0.setS 0 6).setP 1 7) d352 = true := checkDesubTree_branchS_of rfl d352_tl_ok
private def d351_l7 : List DesubTree := d352 :: d351_tl
private theorem d351_l7_ok : checkDesubChildren certSigmaS10Tbl st_3366 (A0.setS 0 6) 1 F 7 d351_l7 = true := checkDesubChildren_cons_of d352_ok d351_tl_ok
private def d353 : DesubTree := (DG 2 1)
private theorem d353_ok : checkDesubTree certSigmaS10Tbl st_3366 ((A0.setS 0 6).setP 1 6) d353 = true := rfl
private def d351_l6 : List DesubTree := d353 :: d351_l7
private theorem d351_l6_ok : checkDesubChildren certSigmaS10Tbl st_3366 (A0.setS 0 6) 1 F 6 d351_l6 = true := checkDesubChildren_cons_of d353_ok d351_l7_ok
private def d354 : DesubTree := (DG 2 1)
private theorem d354_ok : checkDesubTree certSigmaS10Tbl st_3366 ((A0.setS 0 6).setP 1 5) d354 = true := rfl
private def d351_l5 : List DesubTree := d354 :: d351_l6
private theorem d351_l5_ok : checkDesubChildren certSigmaS10Tbl st_3366 (A0.setS 0 6) 1 F 5 d351_l5 = true := checkDesubChildren_cons_of d354_ok d351_l6_ok
private def d355 : DesubTree := (DG 2 1)
private theorem d355_ok : checkDesubTree certSigmaS10Tbl st_3366 ((A0.setS 0 6).setP 1 4) d355 = true := rfl
private def d351_l4 : List DesubTree := d355 :: d351_l5
private theorem d351_l4_ok : checkDesubChildren certSigmaS10Tbl st_3366 (A0.setS 0 6) 1 F 4 d351_l4 = true := checkDesubChildren_cons_of d355_ok d351_l5_ok
private def d356 : DesubTree := (DG 2 1)
private theorem d356_ok : checkDesubTree certSigmaS10Tbl st_3366 ((A0.setS 0 6).setP 1 3) d356 = true := rfl
private def d351_l3 : List DesubTree := d356 :: d351_l4
private theorem d351_l3_ok : checkDesubChildren certSigmaS10Tbl st_3366 (A0.setS 0 6) 1 F 3 d351_l3 = true := checkDesubChildren_cons_of d356_ok d351_l4_ok
private def d357 : DesubTree := (DG 2 1)
private theorem d357_ok : checkDesubTree certSigmaS10Tbl st_3366 ((A0.setS 0 6).setP 1 2) d357 = true := rfl
private def d351_l2 : List DesubTree := d357 :: d351_l3
private theorem d351_l2_ok : checkDesubChildren certSigmaS10Tbl st_3366 (A0.setS 0 6) 1 F 2 d351_l2 = true := checkDesubChildren_cons_of d357_ok d351_l3_ok
private def d358 : DesubTree := (DG 2 1)
private theorem d358_ok : checkDesubTree certSigmaS10Tbl st_3366 ((A0.setS 0 6).setP 1 1) d358 = true := rfl
private def d351_l1 : List DesubTree := d358 :: d351_l2
private theorem d351_l1_ok : checkDesubChildren certSigmaS10Tbl st_3366 (A0.setS 0 6) 1 F 1 d351_l1 = true := checkDesubChildren_cons_of d358_ok d351_l2_ok
private def d359 : DesubTree := (DG 2 1)
private theorem d359_ok : checkDesubTree certSigmaS10Tbl st_3366 ((A0.setS 0 6).setP 1 0) d359 = true := rfl
private def d351_l0 : List DesubTree := d359 :: d351_l1
private theorem d351_l0_ok : checkDesubChildren certSigmaS10Tbl st_3366 (A0.setS 0 6) 1 F 0 d351_l0 = true := checkDesubChildren_cons_of d359_ok d351_l1_ok
private def d351 : DesubTree := BP 1 d351_l0
private theorem d351_ok : checkDesubTree certSigmaS10Tbl st_3366 (A0.setS 0 6) d351 = true := checkDesubTree_branchP_of rfl d351_l0_ok
private def d350_l6 : List DesubTree := d351 :: d350_tl
private theorem d350_l6_ok : checkDesubChildren certSigmaS10Tbl st_3366 A0 0 T 6 d350_l6 = true := checkDesubChildren_cons_of d351_ok d350_tl_ok
private def d360 : DesubTree := (DL 0)
private theorem d360_ok : checkDesubTree certSigmaS10Tbl st_3366 (A0.setS 0 5) d360 = true := rfl
private def d350_l5 : List DesubTree := d360 :: d350_l6
private theorem d350_l5_ok : checkDesubChildren certSigmaS10Tbl st_3366 A0 0 T 5 d350_l5 = true := checkDesubChildren_cons_of d360_ok d350_l6_ok
private def d361 : DesubTree := (DL 0)
private theorem d361_ok : checkDesubTree certSigmaS10Tbl st_3366 (A0.setS 0 4) d361 = true := rfl
private def d350_l4 : List DesubTree := d361 :: d350_l5
private theorem d350_l4_ok : checkDesubChildren certSigmaS10Tbl st_3366 A0 0 T 4 d350_l4 = true := checkDesubChildren_cons_of d361_ok d350_l5_ok
private def d362 : DesubTree := (DL 0)
private theorem d362_ok : checkDesubTree certSigmaS10Tbl st_3366 (A0.setS 0 3) d362 = true := rfl
private def d350_l3 : List DesubTree := d362 :: d350_l4
private theorem d350_l3_ok : checkDesubChildren certSigmaS10Tbl st_3366 A0 0 T 3 d350_l3 = true := checkDesubChildren_cons_of d362_ok d350_l4_ok
private def d363 : DesubTree := (DL 0)
private theorem d363_ok : checkDesubTree certSigmaS10Tbl st_3366 (A0.setS 0 2) d363 = true := rfl
private def d350_l2 : List DesubTree := d363 :: d350_l3
private theorem d350_l2_ok : checkDesubChildren certSigmaS10Tbl st_3366 A0 0 T 2 d350_l2 = true := checkDesubChildren_cons_of d363_ok d350_l3_ok
private def d364 : DesubTree := (DL 0)
private theorem d364_ok : checkDesubTree certSigmaS10Tbl st_3366 (A0.setS 0 1) d364 = true := rfl
private def d350_l1 : List DesubTree := d364 :: d350_l2
private theorem d350_l1_ok : checkDesubChildren certSigmaS10Tbl st_3366 A0 0 T 1 d350_l1 = true := checkDesubChildren_cons_of d364_ok d350_l2_ok
private def d365 : DesubTree := (DL 0)
private theorem d365_ok : checkDesubTree certSigmaS10Tbl st_3366 (A0.setS 0 0) d365 = true := rfl
private def d350_l0 : List DesubTree := d365 :: d350_l1
private theorem d350_l0_ok : checkDesubChildren certSigmaS10Tbl st_3366 A0 0 T 0 d350_l0 = true := checkDesubChildren_cons_of d365_ok d350_l1_ok
private def d350 : DesubTree := BS 0 d350_l0
private theorem d350_ok : checkDesubTree certSigmaS10Tbl st_3366 A0 d350 = true := checkDesubTree_branchS_of rfl d350_l0_ok
private theorem st_3366_ok : ∃ st mv, certSigmaS10Tbl.get 3366 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3366) (mv := MD d350) rfl (checkSigmaMove_desub_of rfl d350_ok)

private def st_3367 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 7)
private def d366_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d366_tl_ok : checkDesubChildren certSigmaS10Tbl st_3367 A0 0 T 7 d366_tl = true := rfl
private def d367_tl : List DesubTree := [(DG 2 1)]
private theorem d367_tl_ok : checkDesubChildren certSigmaS10Tbl st_3367 (A0.setS 0 6) 1 F 8 d367_tl = true := rfl
private def d368_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3799 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d368_tl_ok : checkDesubChildren certSigmaS10Tbl st_3367 ((A0.setS 0 6).setP 1 7) 2 T 0 d368_tl = true := rfl
private def d368 : DesubTree := BS 2 d368_tl
private theorem d368_ok : checkDesubTree certSigmaS10Tbl st_3367 ((A0.setS 0 6).setP 1 7) d368 = true := checkDesubTree_branchS_of rfl d368_tl_ok
private def d367_l7 : List DesubTree := d368 :: d367_tl
private theorem d367_l7_ok : checkDesubChildren certSigmaS10Tbl st_3367 (A0.setS 0 6) 1 F 7 d367_l7 = true := checkDesubChildren_cons_of d368_ok d367_tl_ok
private def d369 : DesubTree := (DG 2 1)
private theorem d369_ok : checkDesubTree certSigmaS10Tbl st_3367 ((A0.setS 0 6).setP 1 6) d369 = true := rfl
private def d367_l6 : List DesubTree := d369 :: d367_l7
private theorem d367_l6_ok : checkDesubChildren certSigmaS10Tbl st_3367 (A0.setS 0 6) 1 F 6 d367_l6 = true := checkDesubChildren_cons_of d369_ok d367_l7_ok
private def d370 : DesubTree := (DG 2 1)
private theorem d370_ok : checkDesubTree certSigmaS10Tbl st_3367 ((A0.setS 0 6).setP 1 5) d370 = true := rfl
private def d367_l5 : List DesubTree := d370 :: d367_l6
private theorem d367_l5_ok : checkDesubChildren certSigmaS10Tbl st_3367 (A0.setS 0 6) 1 F 5 d367_l5 = true := checkDesubChildren_cons_of d370_ok d367_l6_ok
private def d371 : DesubTree := (DG 2 1)
private theorem d371_ok : checkDesubTree certSigmaS10Tbl st_3367 ((A0.setS 0 6).setP 1 4) d371 = true := rfl
private def d367_l4 : List DesubTree := d371 :: d367_l5
private theorem d367_l4_ok : checkDesubChildren certSigmaS10Tbl st_3367 (A0.setS 0 6) 1 F 4 d367_l4 = true := checkDesubChildren_cons_of d371_ok d367_l5_ok
private def d372 : DesubTree := (DG 2 1)
private theorem d372_ok : checkDesubTree certSigmaS10Tbl st_3367 ((A0.setS 0 6).setP 1 3) d372 = true := rfl
private def d367_l3 : List DesubTree := d372 :: d367_l4
private theorem d367_l3_ok : checkDesubChildren certSigmaS10Tbl st_3367 (A0.setS 0 6) 1 F 3 d367_l3 = true := checkDesubChildren_cons_of d372_ok d367_l4_ok
private def d373 : DesubTree := (DG 2 1)
private theorem d373_ok : checkDesubTree certSigmaS10Tbl st_3367 ((A0.setS 0 6).setP 1 2) d373 = true := rfl
private def d367_l2 : List DesubTree := d373 :: d367_l3
private theorem d367_l2_ok : checkDesubChildren certSigmaS10Tbl st_3367 (A0.setS 0 6) 1 F 2 d367_l2 = true := checkDesubChildren_cons_of d373_ok d367_l3_ok
private def d374 : DesubTree := (DG 2 1)
private theorem d374_ok : checkDesubTree certSigmaS10Tbl st_3367 ((A0.setS 0 6).setP 1 1) d374 = true := rfl
private def d367_l1 : List DesubTree := d374 :: d367_l2
private theorem d367_l1_ok : checkDesubChildren certSigmaS10Tbl st_3367 (A0.setS 0 6) 1 F 1 d367_l1 = true := checkDesubChildren_cons_of d374_ok d367_l2_ok
private def d375 : DesubTree := (DG 2 1)
private theorem d375_ok : checkDesubTree certSigmaS10Tbl st_3367 ((A0.setS 0 6).setP 1 0) d375 = true := rfl
private def d367_l0 : List DesubTree := d375 :: d367_l1
private theorem d367_l0_ok : checkDesubChildren certSigmaS10Tbl st_3367 (A0.setS 0 6) 1 F 0 d367_l0 = true := checkDesubChildren_cons_of d375_ok d367_l1_ok
private def d367 : DesubTree := BP 1 d367_l0
private theorem d367_ok : checkDesubTree certSigmaS10Tbl st_3367 (A0.setS 0 6) d367 = true := checkDesubTree_branchP_of rfl d367_l0_ok
private def d366_l6 : List DesubTree := d367 :: d366_tl
private theorem d366_l6_ok : checkDesubChildren certSigmaS10Tbl st_3367 A0 0 T 6 d366_l6 = true := checkDesubChildren_cons_of d367_ok d366_tl_ok
private def d376 : DesubTree := (DL 0)
private theorem d376_ok : checkDesubTree certSigmaS10Tbl st_3367 (A0.setS 0 5) d376 = true := rfl
private def d366_l5 : List DesubTree := d376 :: d366_l6
private theorem d366_l5_ok : checkDesubChildren certSigmaS10Tbl st_3367 A0 0 T 5 d366_l5 = true := checkDesubChildren_cons_of d376_ok d366_l6_ok
private def d377 : DesubTree := (DL 0)
private theorem d377_ok : checkDesubTree certSigmaS10Tbl st_3367 (A0.setS 0 4) d377 = true := rfl
private def d366_l4 : List DesubTree := d377 :: d366_l5
private theorem d366_l4_ok : checkDesubChildren certSigmaS10Tbl st_3367 A0 0 T 4 d366_l4 = true := checkDesubChildren_cons_of d377_ok d366_l5_ok
private def d378 : DesubTree := (DL 0)
private theorem d378_ok : checkDesubTree certSigmaS10Tbl st_3367 (A0.setS 0 3) d378 = true := rfl
private def d366_l3 : List DesubTree := d378 :: d366_l4
private theorem d366_l3_ok : checkDesubChildren certSigmaS10Tbl st_3367 A0 0 T 3 d366_l3 = true := checkDesubChildren_cons_of d378_ok d366_l4_ok
private def d379 : DesubTree := (DL 0)
private theorem d379_ok : checkDesubTree certSigmaS10Tbl st_3367 (A0.setS 0 2) d379 = true := rfl
private def d366_l2 : List DesubTree := d379 :: d366_l3
private theorem d366_l2_ok : checkDesubChildren certSigmaS10Tbl st_3367 A0 0 T 2 d366_l2 = true := checkDesubChildren_cons_of d379_ok d366_l3_ok
private def d380 : DesubTree := (DL 0)
private theorem d380_ok : checkDesubTree certSigmaS10Tbl st_3367 (A0.setS 0 1) d380 = true := rfl
private def d366_l1 : List DesubTree := d380 :: d366_l2
private theorem d366_l1_ok : checkDesubChildren certSigmaS10Tbl st_3367 A0 0 T 1 d366_l1 = true := checkDesubChildren_cons_of d380_ok d366_l2_ok
private def d381 : DesubTree := (DL 0)
private theorem d381_ok : checkDesubTree certSigmaS10Tbl st_3367 (A0.setS 0 0) d381 = true := rfl
private def d366_l0 : List DesubTree := d381 :: d366_l1
private theorem d366_l0_ok : checkDesubChildren certSigmaS10Tbl st_3367 A0 0 T 0 d366_l0 = true := checkDesubChildren_cons_of d381_ok d366_l1_ok
private def d366 : DesubTree := BS 0 d366_l0
private theorem d366_ok : checkDesubTree certSigmaS10Tbl st_3367 A0 d366 = true := checkDesubTree_branchS_of rfl d366_l0_ok
private theorem st_3367_ok : ∃ st mv, certSigmaS10Tbl.get 3367 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3367) (mv := MD d366) rfl (checkSigmaMove_desub_of rfl d366_ok)

private def st_3368 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F])] 7)
private def d382_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d382_tl_ok : checkDesubChildren certSigmaS10Tbl st_3368 A0 0 T 7 d382_tl = true := rfl
private def d383_tl : List DesubTree := [(DG 2 1)]
private theorem d383_tl_ok : checkDesubChildren certSigmaS10Tbl st_3368 (A0.setS 0 6) 1 F 8 d383_tl = true := rfl
private def d384_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 794 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d384_tl_ok : checkDesubChildren certSigmaS10Tbl st_3368 ((A0.setS 0 6).setP 1 7) 2 T 0 d384_tl = true := rfl
private def d384 : DesubTree := BS 2 d384_tl
private theorem d384_ok : checkDesubTree certSigmaS10Tbl st_3368 ((A0.setS 0 6).setP 1 7) d384 = true := checkDesubTree_branchS_of rfl d384_tl_ok
private def d383_l7 : List DesubTree := d384 :: d383_tl
private theorem d383_l7_ok : checkDesubChildren certSigmaS10Tbl st_3368 (A0.setS 0 6) 1 F 7 d383_l7 = true := checkDesubChildren_cons_of d384_ok d383_tl_ok
private def d385 : DesubTree := (DG 2 1)
private theorem d385_ok : checkDesubTree certSigmaS10Tbl st_3368 ((A0.setS 0 6).setP 1 6) d385 = true := rfl
private def d383_l6 : List DesubTree := d385 :: d383_l7
private theorem d383_l6_ok : checkDesubChildren certSigmaS10Tbl st_3368 (A0.setS 0 6) 1 F 6 d383_l6 = true := checkDesubChildren_cons_of d385_ok d383_l7_ok
private def d386 : DesubTree := (DG 2 1)
private theorem d386_ok : checkDesubTree certSigmaS10Tbl st_3368 ((A0.setS 0 6).setP 1 5) d386 = true := rfl
private def d383_l5 : List DesubTree := d386 :: d383_l6
private theorem d383_l5_ok : checkDesubChildren certSigmaS10Tbl st_3368 (A0.setS 0 6) 1 F 5 d383_l5 = true := checkDesubChildren_cons_of d386_ok d383_l6_ok
private def d387 : DesubTree := (DG 2 1)
private theorem d387_ok : checkDesubTree certSigmaS10Tbl st_3368 ((A0.setS 0 6).setP 1 4) d387 = true := rfl
private def d383_l4 : List DesubTree := d387 :: d383_l5
private theorem d383_l4_ok : checkDesubChildren certSigmaS10Tbl st_3368 (A0.setS 0 6) 1 F 4 d383_l4 = true := checkDesubChildren_cons_of d387_ok d383_l5_ok
private def d388 : DesubTree := (DG 2 1)
private theorem d388_ok : checkDesubTree certSigmaS10Tbl st_3368 ((A0.setS 0 6).setP 1 3) d388 = true := rfl
private def d383_l3 : List DesubTree := d388 :: d383_l4
private theorem d383_l3_ok : checkDesubChildren certSigmaS10Tbl st_3368 (A0.setS 0 6) 1 F 3 d383_l3 = true := checkDesubChildren_cons_of d388_ok d383_l4_ok
private def d389 : DesubTree := (DG 2 1)
private theorem d389_ok : checkDesubTree certSigmaS10Tbl st_3368 ((A0.setS 0 6).setP 1 2) d389 = true := rfl
private def d383_l2 : List DesubTree := d389 :: d383_l3
private theorem d383_l2_ok : checkDesubChildren certSigmaS10Tbl st_3368 (A0.setS 0 6) 1 F 2 d383_l2 = true := checkDesubChildren_cons_of d389_ok d383_l3_ok
private def d390 : DesubTree := (DG 2 1)
private theorem d390_ok : checkDesubTree certSigmaS10Tbl st_3368 ((A0.setS 0 6).setP 1 1) d390 = true := rfl
private def d383_l1 : List DesubTree := d390 :: d383_l2
private theorem d383_l1_ok : checkDesubChildren certSigmaS10Tbl st_3368 (A0.setS 0 6) 1 F 1 d383_l1 = true := checkDesubChildren_cons_of d390_ok d383_l2_ok
private def d391 : DesubTree := (DG 2 1)
private theorem d391_ok : checkDesubTree certSigmaS10Tbl st_3368 ((A0.setS 0 6).setP 1 0) d391 = true := rfl
private def d383_l0 : List DesubTree := d391 :: d383_l1
private theorem d383_l0_ok : checkDesubChildren certSigmaS10Tbl st_3368 (A0.setS 0 6) 1 F 0 d383_l0 = true := checkDesubChildren_cons_of d391_ok d383_l1_ok
private def d383 : DesubTree := BP 1 d383_l0
private theorem d383_ok : checkDesubTree certSigmaS10Tbl st_3368 (A0.setS 0 6) d383 = true := checkDesubTree_branchP_of rfl d383_l0_ok
private def d382_l6 : List DesubTree := d383 :: d382_tl
private theorem d382_l6_ok : checkDesubChildren certSigmaS10Tbl st_3368 A0 0 T 6 d382_l6 = true := checkDesubChildren_cons_of d383_ok d382_tl_ok
private def d392 : DesubTree := (DL 0)
private theorem d392_ok : checkDesubTree certSigmaS10Tbl st_3368 (A0.setS 0 5) d392 = true := rfl
private def d382_l5 : List DesubTree := d392 :: d382_l6
private theorem d382_l5_ok : checkDesubChildren certSigmaS10Tbl st_3368 A0 0 T 5 d382_l5 = true := checkDesubChildren_cons_of d392_ok d382_l6_ok
private def d393 : DesubTree := (DL 0)
private theorem d393_ok : checkDesubTree certSigmaS10Tbl st_3368 (A0.setS 0 4) d393 = true := rfl
private def d382_l4 : List DesubTree := d393 :: d382_l5
private theorem d382_l4_ok : checkDesubChildren certSigmaS10Tbl st_3368 A0 0 T 4 d382_l4 = true := checkDesubChildren_cons_of d393_ok d382_l5_ok
private def d394 : DesubTree := (DL 0)
private theorem d394_ok : checkDesubTree certSigmaS10Tbl st_3368 (A0.setS 0 3) d394 = true := rfl
private def d382_l3 : List DesubTree := d394 :: d382_l4
private theorem d382_l3_ok : checkDesubChildren certSigmaS10Tbl st_3368 A0 0 T 3 d382_l3 = true := checkDesubChildren_cons_of d394_ok d382_l4_ok
private def d395 : DesubTree := (DL 0)
private theorem d395_ok : checkDesubTree certSigmaS10Tbl st_3368 (A0.setS 0 2) d395 = true := rfl
private def d382_l2 : List DesubTree := d395 :: d382_l3
private theorem d382_l2_ok : checkDesubChildren certSigmaS10Tbl st_3368 A0 0 T 2 d382_l2 = true := checkDesubChildren_cons_of d395_ok d382_l3_ok
private def d396 : DesubTree := (DL 0)
private theorem d396_ok : checkDesubTree certSigmaS10Tbl st_3368 (A0.setS 0 1) d396 = true := rfl
private def d382_l1 : List DesubTree := d396 :: d382_l2
private theorem d382_l1_ok : checkDesubChildren certSigmaS10Tbl st_3368 A0 0 T 1 d382_l1 = true := checkDesubChildren_cons_of d396_ok d382_l2_ok
private def d397 : DesubTree := (DL 0)
private theorem d397_ok : checkDesubTree certSigmaS10Tbl st_3368 (A0.setS 0 0) d397 = true := rfl
private def d382_l0 : List DesubTree := d397 :: d382_l1
private theorem d382_l0_ok : checkDesubChildren certSigmaS10Tbl st_3368 A0 0 T 0 d382_l0 = true := checkDesubChildren_cons_of d397_ok d382_l1_ok
private def d382 : DesubTree := BS 0 d382_l0
private theorem d382_ok : checkDesubTree certSigmaS10Tbl st_3368 A0 d382 = true := checkDesubTree_branchS_of rfl d382_l0_ok
private theorem st_3368_ok : ∃ st mv, certSigmaS10Tbl.get 3368 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3368) (mv := MD d382) rfl (checkSigmaMove_desub_of rfl d382_ok)

private def st_3369 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d398_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d398_tl_ok : checkDesubChildren certSigmaS10Tbl st_3369 A0 0 T 7 d398_tl = true := rfl
private def d399_tl : List DesubTree := [(DG 2 1)]
private theorem d399_tl_ok : checkDesubChildren certSigmaS10Tbl st_3369 (A0.setS 0 6) 1 F 8 d399_tl = true := rfl
private def d400_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 3728 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d400_tl_ok : checkDesubChildren certSigmaS10Tbl st_3369 ((A0.setS 0 6).setP 1 7) 2 T 0 d400_tl = true := rfl
private def d400 : DesubTree := BS 2 d400_tl
private theorem d400_ok : checkDesubTree certSigmaS10Tbl st_3369 ((A0.setS 0 6).setP 1 7) d400 = true := checkDesubTree_branchS_of rfl d400_tl_ok
private def d399_l7 : List DesubTree := d400 :: d399_tl
private theorem d399_l7_ok : checkDesubChildren certSigmaS10Tbl st_3369 (A0.setS 0 6) 1 F 7 d399_l7 = true := checkDesubChildren_cons_of d400_ok d399_tl_ok
private def d401 : DesubTree := (DG 2 1)
private theorem d401_ok : checkDesubTree certSigmaS10Tbl st_3369 ((A0.setS 0 6).setP 1 6) d401 = true := rfl
private def d399_l6 : List DesubTree := d401 :: d399_l7
private theorem d399_l6_ok : checkDesubChildren certSigmaS10Tbl st_3369 (A0.setS 0 6) 1 F 6 d399_l6 = true := checkDesubChildren_cons_of d401_ok d399_l7_ok
private def d402 : DesubTree := (DG 2 1)
private theorem d402_ok : checkDesubTree certSigmaS10Tbl st_3369 ((A0.setS 0 6).setP 1 5) d402 = true := rfl
private def d399_l5 : List DesubTree := d402 :: d399_l6
private theorem d399_l5_ok : checkDesubChildren certSigmaS10Tbl st_3369 (A0.setS 0 6) 1 F 5 d399_l5 = true := checkDesubChildren_cons_of d402_ok d399_l6_ok
private def d403 : DesubTree := (DG 2 1)
private theorem d403_ok : checkDesubTree certSigmaS10Tbl st_3369 ((A0.setS 0 6).setP 1 4) d403 = true := rfl
private def d399_l4 : List DesubTree := d403 :: d399_l5
private theorem d399_l4_ok : checkDesubChildren certSigmaS10Tbl st_3369 (A0.setS 0 6) 1 F 4 d399_l4 = true := checkDesubChildren_cons_of d403_ok d399_l5_ok
private def d404 : DesubTree := (DG 2 1)
private theorem d404_ok : checkDesubTree certSigmaS10Tbl st_3369 ((A0.setS 0 6).setP 1 3) d404 = true := rfl
private def d399_l3 : List DesubTree := d404 :: d399_l4
private theorem d399_l3_ok : checkDesubChildren certSigmaS10Tbl st_3369 (A0.setS 0 6) 1 F 3 d399_l3 = true := checkDesubChildren_cons_of d404_ok d399_l4_ok
private def d405 : DesubTree := (DG 2 1)
private theorem d405_ok : checkDesubTree certSigmaS10Tbl st_3369 ((A0.setS 0 6).setP 1 2) d405 = true := rfl
private def d399_l2 : List DesubTree := d405 :: d399_l3
private theorem d399_l2_ok : checkDesubChildren certSigmaS10Tbl st_3369 (A0.setS 0 6) 1 F 2 d399_l2 = true := checkDesubChildren_cons_of d405_ok d399_l3_ok
private def d406 : DesubTree := (DG 2 1)
private theorem d406_ok : checkDesubTree certSigmaS10Tbl st_3369 ((A0.setS 0 6).setP 1 1) d406 = true := rfl
private def d399_l1 : List DesubTree := d406 :: d399_l2
private theorem d399_l1_ok : checkDesubChildren certSigmaS10Tbl st_3369 (A0.setS 0 6) 1 F 1 d399_l1 = true := checkDesubChildren_cons_of d406_ok d399_l2_ok
private def d407 : DesubTree := (DG 2 1)
private theorem d407_ok : checkDesubTree certSigmaS10Tbl st_3369 ((A0.setS 0 6).setP 1 0) d407 = true := rfl
private def d399_l0 : List DesubTree := d407 :: d399_l1
private theorem d399_l0_ok : checkDesubChildren certSigmaS10Tbl st_3369 (A0.setS 0 6) 1 F 0 d399_l0 = true := checkDesubChildren_cons_of d407_ok d399_l1_ok
private def d399 : DesubTree := BP 1 d399_l0
private theorem d399_ok : checkDesubTree certSigmaS10Tbl st_3369 (A0.setS 0 6) d399 = true := checkDesubTree_branchP_of rfl d399_l0_ok
private def d398_l6 : List DesubTree := d399 :: d398_tl
private theorem d398_l6_ok : checkDesubChildren certSigmaS10Tbl st_3369 A0 0 T 6 d398_l6 = true := checkDesubChildren_cons_of d399_ok d398_tl_ok
private def d408 : DesubTree := (DL 0)
private theorem d408_ok : checkDesubTree certSigmaS10Tbl st_3369 (A0.setS 0 5) d408 = true := rfl
private def d398_l5 : List DesubTree := d408 :: d398_l6
private theorem d398_l5_ok : checkDesubChildren certSigmaS10Tbl st_3369 A0 0 T 5 d398_l5 = true := checkDesubChildren_cons_of d408_ok d398_l6_ok
private def d409 : DesubTree := (DL 0)
private theorem d409_ok : checkDesubTree certSigmaS10Tbl st_3369 (A0.setS 0 4) d409 = true := rfl
private def d398_l4 : List DesubTree := d409 :: d398_l5
private theorem d398_l4_ok : checkDesubChildren certSigmaS10Tbl st_3369 A0 0 T 4 d398_l4 = true := checkDesubChildren_cons_of d409_ok d398_l5_ok
private def d410 : DesubTree := (DL 0)
private theorem d410_ok : checkDesubTree certSigmaS10Tbl st_3369 (A0.setS 0 3) d410 = true := rfl
private def d398_l3 : List DesubTree := d410 :: d398_l4
private theorem d398_l3_ok : checkDesubChildren certSigmaS10Tbl st_3369 A0 0 T 3 d398_l3 = true := checkDesubChildren_cons_of d410_ok d398_l4_ok
private def d411 : DesubTree := (DL 0)
private theorem d411_ok : checkDesubTree certSigmaS10Tbl st_3369 (A0.setS 0 2) d411 = true := rfl
private def d398_l2 : List DesubTree := d411 :: d398_l3
private theorem d398_l2_ok : checkDesubChildren certSigmaS10Tbl st_3369 A0 0 T 2 d398_l2 = true := checkDesubChildren_cons_of d411_ok d398_l3_ok
private def d412 : DesubTree := (DL 0)
private theorem d412_ok : checkDesubTree certSigmaS10Tbl st_3369 (A0.setS 0 1) d412 = true := rfl
private def d398_l1 : List DesubTree := d412 :: d398_l2
private theorem d398_l1_ok : checkDesubChildren certSigmaS10Tbl st_3369 A0 0 T 1 d398_l1 = true := checkDesubChildren_cons_of d412_ok d398_l2_ok
private def d413 : DesubTree := (DL 0)
private theorem d413_ok : checkDesubTree certSigmaS10Tbl st_3369 (A0.setS 0 0) d413 = true := rfl
private def d398_l0 : List DesubTree := d413 :: d398_l1
private theorem d398_l0_ok : checkDesubChildren certSigmaS10Tbl st_3369 A0 0 T 0 d398_l0 = true := checkDesubChildren_cons_of d413_ok d398_l1_ok
private def d398 : DesubTree := BS 0 d398_l0
private theorem d398_ok : checkDesubTree certSigmaS10Tbl st_3369 A0 d398 = true := checkDesubTree_branchS_of rfl d398_l0_ok
private theorem st_3369_ok : ∃ st mv, certSigmaS10Tbl.get 3369 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3369) (mv := MD d398) rfl (checkSigmaMove_desub_of rfl d398_ok)

private def st_3370 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 3)
private def d414_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d414_tl_ok : checkDesubChildren certSigmaS10Tbl st_3370 A0 0 T 0 d414_tl = true := rfl
private def d414 : DesubTree := BS 0 d414_tl
private theorem d414_ok : checkDesubTree certSigmaS10Tbl st_3370 A0 d414 = true := checkDesubTree_branchS_of rfl d414_tl_ok
private theorem st_3370_ok : ∃ st mv, certSigmaS10Tbl.get 3370 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3370) (mv := MD d414) rfl (checkSigmaMove_desub_of rfl d414_ok)

private def st_3371 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d415_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3810 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d415_tl_ok : checkDesubChildren certSigmaS10Tbl st_3371 A0 0 T 0 d415_tl = true := rfl
private def d415 : DesubTree := BS 0 d415_tl
private theorem d415_ok : checkDesubTree certSigmaS10Tbl st_3371 A0 d415 = true := checkDesubTree_branchS_of rfl d415_tl_ok
private theorem st_3371_ok : ∃ st mv, certSigmaS10Tbl.get 3371 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3371) (mv := MD d415) rfl (checkSigmaMove_desub_of rfl d415_ok)

private def st_3372 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d416_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d416_tl_ok : checkDesubChildren certSigmaS10Tbl st_3372 A0 0 T 7 d416_tl = true := rfl
private def d417_tl : List DesubTree := [(DG 2 1)]
private theorem d417_tl_ok : checkDesubChildren certSigmaS10Tbl st_3372 (A0.setS 0 6) 1 F 8 d417_tl = true := rfl
private def d418_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 725 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d418_tl_ok : checkDesubChildren certSigmaS10Tbl st_3372 ((A0.setS 0 6).setP 1 7) 2 T 0 d418_tl = true := rfl
private def d418 : DesubTree := BS 2 d418_tl
private theorem d418_ok : checkDesubTree certSigmaS10Tbl st_3372 ((A0.setS 0 6).setP 1 7) d418 = true := checkDesubTree_branchS_of rfl d418_tl_ok
private def d417_l7 : List DesubTree := d418 :: d417_tl
private theorem d417_l7_ok : checkDesubChildren certSigmaS10Tbl st_3372 (A0.setS 0 6) 1 F 7 d417_l7 = true := checkDesubChildren_cons_of d418_ok d417_tl_ok
private def d419 : DesubTree := (DG 2 1)
private theorem d419_ok : checkDesubTree certSigmaS10Tbl st_3372 ((A0.setS 0 6).setP 1 6) d419 = true := rfl
private def d417_l6 : List DesubTree := d419 :: d417_l7
private theorem d417_l6_ok : checkDesubChildren certSigmaS10Tbl st_3372 (A0.setS 0 6) 1 F 6 d417_l6 = true := checkDesubChildren_cons_of d419_ok d417_l7_ok
private def d420 : DesubTree := (DG 2 1)
private theorem d420_ok : checkDesubTree certSigmaS10Tbl st_3372 ((A0.setS 0 6).setP 1 5) d420 = true := rfl
private def d417_l5 : List DesubTree := d420 :: d417_l6
private theorem d417_l5_ok : checkDesubChildren certSigmaS10Tbl st_3372 (A0.setS 0 6) 1 F 5 d417_l5 = true := checkDesubChildren_cons_of d420_ok d417_l6_ok
private def d421 : DesubTree := (DG 2 1)
private theorem d421_ok : checkDesubTree certSigmaS10Tbl st_3372 ((A0.setS 0 6).setP 1 4) d421 = true := rfl
private def d417_l4 : List DesubTree := d421 :: d417_l5
private theorem d417_l4_ok : checkDesubChildren certSigmaS10Tbl st_3372 (A0.setS 0 6) 1 F 4 d417_l4 = true := checkDesubChildren_cons_of d421_ok d417_l5_ok
private def d422 : DesubTree := (DG 2 1)
private theorem d422_ok : checkDesubTree certSigmaS10Tbl st_3372 ((A0.setS 0 6).setP 1 3) d422 = true := rfl
private def d417_l3 : List DesubTree := d422 :: d417_l4
private theorem d417_l3_ok : checkDesubChildren certSigmaS10Tbl st_3372 (A0.setS 0 6) 1 F 3 d417_l3 = true := checkDesubChildren_cons_of d422_ok d417_l4_ok
private def d423 : DesubTree := (DG 2 1)
private theorem d423_ok : checkDesubTree certSigmaS10Tbl st_3372 ((A0.setS 0 6).setP 1 2) d423 = true := rfl
private def d417_l2 : List DesubTree := d423 :: d417_l3
private theorem d417_l2_ok : checkDesubChildren certSigmaS10Tbl st_3372 (A0.setS 0 6) 1 F 2 d417_l2 = true := checkDesubChildren_cons_of d423_ok d417_l3_ok
private def d424 : DesubTree := (DG 2 1)
private theorem d424_ok : checkDesubTree certSigmaS10Tbl st_3372 ((A0.setS 0 6).setP 1 1) d424 = true := rfl
private def d417_l1 : List DesubTree := d424 :: d417_l2
private theorem d417_l1_ok : checkDesubChildren certSigmaS10Tbl st_3372 (A0.setS 0 6) 1 F 1 d417_l1 = true := checkDesubChildren_cons_of d424_ok d417_l2_ok
private def d425 : DesubTree := (DG 2 1)
private theorem d425_ok : checkDesubTree certSigmaS10Tbl st_3372 ((A0.setS 0 6).setP 1 0) d425 = true := rfl
private def d417_l0 : List DesubTree := d425 :: d417_l1
private theorem d417_l0_ok : checkDesubChildren certSigmaS10Tbl st_3372 (A0.setS 0 6) 1 F 0 d417_l0 = true := checkDesubChildren_cons_of d425_ok d417_l1_ok
private def d417 : DesubTree := BP 1 d417_l0
private theorem d417_ok : checkDesubTree certSigmaS10Tbl st_3372 (A0.setS 0 6) d417 = true := checkDesubTree_branchP_of rfl d417_l0_ok
private def d416_l6 : List DesubTree := d417 :: d416_tl
private theorem d416_l6_ok : checkDesubChildren certSigmaS10Tbl st_3372 A0 0 T 6 d416_l6 = true := checkDesubChildren_cons_of d417_ok d416_tl_ok
private def d426 : DesubTree := (DL 0)
private theorem d426_ok : checkDesubTree certSigmaS10Tbl st_3372 (A0.setS 0 5) d426 = true := rfl
private def d416_l5 : List DesubTree := d426 :: d416_l6
private theorem d416_l5_ok : checkDesubChildren certSigmaS10Tbl st_3372 A0 0 T 5 d416_l5 = true := checkDesubChildren_cons_of d426_ok d416_l6_ok
private def d427 : DesubTree := (DL 0)
private theorem d427_ok : checkDesubTree certSigmaS10Tbl st_3372 (A0.setS 0 4) d427 = true := rfl
private def d416_l4 : List DesubTree := d427 :: d416_l5
private theorem d416_l4_ok : checkDesubChildren certSigmaS10Tbl st_3372 A0 0 T 4 d416_l4 = true := checkDesubChildren_cons_of d427_ok d416_l5_ok
private def d428 : DesubTree := (DL 0)
private theorem d428_ok : checkDesubTree certSigmaS10Tbl st_3372 (A0.setS 0 3) d428 = true := rfl
private def d416_l3 : List DesubTree := d428 :: d416_l4
private theorem d416_l3_ok : checkDesubChildren certSigmaS10Tbl st_3372 A0 0 T 3 d416_l3 = true := checkDesubChildren_cons_of d428_ok d416_l4_ok
private def d429 : DesubTree := (DL 0)
private theorem d429_ok : checkDesubTree certSigmaS10Tbl st_3372 (A0.setS 0 2) d429 = true := rfl
private def d416_l2 : List DesubTree := d429 :: d416_l3
private theorem d416_l2_ok : checkDesubChildren certSigmaS10Tbl st_3372 A0 0 T 2 d416_l2 = true := checkDesubChildren_cons_of d429_ok d416_l3_ok
private def d430 : DesubTree := (DL 0)
private theorem d430_ok : checkDesubTree certSigmaS10Tbl st_3372 (A0.setS 0 1) d430 = true := rfl
private def d416_l1 : List DesubTree := d430 :: d416_l2
private theorem d416_l1_ok : checkDesubChildren certSigmaS10Tbl st_3372 A0 0 T 1 d416_l1 = true := checkDesubChildren_cons_of d430_ok d416_l2_ok
private def d431 : DesubTree := (DL 0)
private theorem d431_ok : checkDesubTree certSigmaS10Tbl st_3372 (A0.setS 0 0) d431 = true := rfl
private def d416_l0 : List DesubTree := d431 :: d416_l1
private theorem d416_l0_ok : checkDesubChildren certSigmaS10Tbl st_3372 A0 0 T 0 d416_l0 = true := checkDesubChildren_cons_of d431_ok d416_l1_ok
private def d416 : DesubTree := BS 0 d416_l0
private theorem d416_ok : checkDesubTree certSigmaS10Tbl st_3372 A0 d416 = true := checkDesubTree_branchS_of rfl d416_l0_ok
private theorem st_3372_ok : ∃ st mv, certSigmaS10Tbl.get 3372 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3372) (mv := MD d416) rfl (checkSigmaMove_desub_of rfl d416_ok)

private def st_3373 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d432_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 785 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d432_tl_ok : checkDesubChildren certSigmaS10Tbl st_3373 A0 0 T 0 d432_tl = true := rfl
private def d432 : DesubTree := BS 0 d432_tl
private theorem d432_ok : checkDesubTree certSigmaS10Tbl st_3373 A0 d432 = true := checkDesubTree_branchS_of rfl d432_tl_ok
private theorem st_3373_ok : ∃ st mv, certSigmaS10Tbl.get 3373 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3373) (mv := MD d432) rfl (checkSigmaMove_desub_of rfl d432_ok)

private def st_3374 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d433_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 795 0 1 0 0 [1,0,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d433_tl_ok : checkDesubChildren certSigmaS10Tbl st_3374 A0 0 T 0 d433_tl = true := rfl
private def d433 : DesubTree := BS 0 d433_tl
private theorem d433_ok : checkDesubTree certSigmaS10Tbl st_3374 A0 d433 = true := checkDesubTree_branchS_of rfl d433_tl_ok
private theorem st_3374_ok : ∃ st mv, certSigmaS10Tbl.get 3374 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3374) (mv := MD d433) rfl (checkSigmaMove_desub_of rfl d433_ok)

private def st_3375 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d434_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d434_tl_ok : checkDesubChildren certSigmaS10Tbl st_3375 A0 0 T 7 d434_tl = true := rfl
private def d435_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d435_tl_ok : checkDesubChildren certSigmaS10Tbl st_3375 (A0.setS 0 6) 2 F 5 d435_tl = true := rfl
private def d436_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3730 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d436_tl_ok : checkDesubChildren certSigmaS10Tbl st_3375 ((A0.setS 0 6).setP 2 4) 1 T 0 d436_tl = true := rfl
private def d436 : DesubTree := BS 1 d436_tl
private theorem d436_ok : checkDesubTree certSigmaS10Tbl st_3375 ((A0.setS 0 6).setP 2 4) d436 = true := checkDesubTree_branchS_of rfl d436_tl_ok
private def d435_l4 : List DesubTree := d436 :: d435_tl
private theorem d435_l4_ok : checkDesubChildren certSigmaS10Tbl st_3375 (A0.setS 0 6) 2 F 4 d435_l4 = true := checkDesubChildren_cons_of d436_ok d435_tl_ok
private def d437 : DesubTree := (DG 3 1)
private theorem d437_ok : checkDesubTree certSigmaS10Tbl st_3375 ((A0.setS 0 6).setP 2 3) d437 = true := rfl
private def d435_l3 : List DesubTree := d437 :: d435_l4
private theorem d435_l3_ok : checkDesubChildren certSigmaS10Tbl st_3375 (A0.setS 0 6) 2 F 3 d435_l3 = true := checkDesubChildren_cons_of d437_ok d435_l4_ok
private def d438 : DesubTree := (DG 3 1)
private theorem d438_ok : checkDesubTree certSigmaS10Tbl st_3375 ((A0.setS 0 6).setP 2 2) d438 = true := rfl
private def d435_l2 : List DesubTree := d438 :: d435_l3
private theorem d435_l2_ok : checkDesubChildren certSigmaS10Tbl st_3375 (A0.setS 0 6) 2 F 2 d435_l2 = true := checkDesubChildren_cons_of d438_ok d435_l3_ok
private def d439 : DesubTree := (DG 3 1)
private theorem d439_ok : checkDesubTree certSigmaS10Tbl st_3375 ((A0.setS 0 6).setP 2 1) d439 = true := rfl
private def d435_l1 : List DesubTree := d439 :: d435_l2
private theorem d435_l1_ok : checkDesubChildren certSigmaS10Tbl st_3375 (A0.setS 0 6) 2 F 1 d435_l1 = true := checkDesubChildren_cons_of d439_ok d435_l2_ok
private def d440 : DesubTree := (DG 3 1)
private theorem d440_ok : checkDesubTree certSigmaS10Tbl st_3375 ((A0.setS 0 6).setP 2 0) d440 = true := rfl
private def d435_l0 : List DesubTree := d440 :: d435_l1
private theorem d435_l0_ok : checkDesubChildren certSigmaS10Tbl st_3375 (A0.setS 0 6) 2 F 0 d435_l0 = true := checkDesubChildren_cons_of d440_ok d435_l1_ok
private def d435 : DesubTree := BP 2 d435_l0
private theorem d435_ok : checkDesubTree certSigmaS10Tbl st_3375 (A0.setS 0 6) d435 = true := checkDesubTree_branchP_of rfl d435_l0_ok
private def d434_l6 : List DesubTree := d435 :: d434_tl
private theorem d434_l6_ok : checkDesubChildren certSigmaS10Tbl st_3375 A0 0 T 6 d434_l6 = true := checkDesubChildren_cons_of d435_ok d434_tl_ok
private def d441 : DesubTree := (DL 0)
private theorem d441_ok : checkDesubTree certSigmaS10Tbl st_3375 (A0.setS 0 5) d441 = true := rfl
private def d434_l5 : List DesubTree := d441 :: d434_l6
private theorem d434_l5_ok : checkDesubChildren certSigmaS10Tbl st_3375 A0 0 T 5 d434_l5 = true := checkDesubChildren_cons_of d441_ok d434_l6_ok
private def d442 : DesubTree := (DL 0)
private theorem d442_ok : checkDesubTree certSigmaS10Tbl st_3375 (A0.setS 0 4) d442 = true := rfl
private def d434_l4 : List DesubTree := d442 :: d434_l5
private theorem d434_l4_ok : checkDesubChildren certSigmaS10Tbl st_3375 A0 0 T 4 d434_l4 = true := checkDesubChildren_cons_of d442_ok d434_l5_ok
private def d443 : DesubTree := (DL 0)
private theorem d443_ok : checkDesubTree certSigmaS10Tbl st_3375 (A0.setS 0 3) d443 = true := rfl
private def d434_l3 : List DesubTree := d443 :: d434_l4
private theorem d434_l3_ok : checkDesubChildren certSigmaS10Tbl st_3375 A0 0 T 3 d434_l3 = true := checkDesubChildren_cons_of d443_ok d434_l4_ok
private def d444 : DesubTree := (DL 0)
private theorem d444_ok : checkDesubTree certSigmaS10Tbl st_3375 (A0.setS 0 2) d444 = true := rfl
private def d434_l2 : List DesubTree := d444 :: d434_l3
private theorem d434_l2_ok : checkDesubChildren certSigmaS10Tbl st_3375 A0 0 T 2 d434_l2 = true := checkDesubChildren_cons_of d444_ok d434_l3_ok
private def d445 : DesubTree := (DL 0)
private theorem d445_ok : checkDesubTree certSigmaS10Tbl st_3375 (A0.setS 0 1) d445 = true := rfl
private def d434_l1 : List DesubTree := d445 :: d434_l2
private theorem d434_l1_ok : checkDesubChildren certSigmaS10Tbl st_3375 A0 0 T 1 d434_l1 = true := checkDesubChildren_cons_of d445_ok d434_l2_ok
private def d446 : DesubTree := (DL 0)
private theorem d446_ok : checkDesubTree certSigmaS10Tbl st_3375 (A0.setS 0 0) d446 = true := rfl
private def d434_l0 : List DesubTree := d446 :: d434_l1
private theorem d434_l0_ok : checkDesubChildren certSigmaS10Tbl st_3375 A0 0 T 0 d434_l0 = true := checkDesubChildren_cons_of d446_ok d434_l1_ok
private def d434 : DesubTree := BS 0 d434_l0
private theorem d434_ok : checkDesubTree certSigmaS10Tbl st_3375 A0 d434 = true := checkDesubTree_branchS_of rfl d434_l0_ok
private theorem st_3375_ok : ∃ st mv, certSigmaS10Tbl.get 3375 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3375) (mv := MD d434) rfl (checkSigmaMove_desub_of rfl d434_ok)

private def st_3376 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d447_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d447_tl_ok : checkDesubChildren certSigmaS10Tbl st_3376 A0 0 T 7 d447_tl = true := rfl
private def d448_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d448_tl_ok : checkDesubChildren certSigmaS10Tbl st_3376 (A0.setS 0 6) 2 F 5 d448_tl = true := rfl
private def d449_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 728 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d449_tl_ok : checkDesubChildren certSigmaS10Tbl st_3376 ((A0.setS 0 6).setP 2 4) 1 T 0 d449_tl = true := rfl
private def d449 : DesubTree := BS 1 d449_tl
private theorem d449_ok : checkDesubTree certSigmaS10Tbl st_3376 ((A0.setS 0 6).setP 2 4) d449 = true := checkDesubTree_branchS_of rfl d449_tl_ok
private def d448_l4 : List DesubTree := d449 :: d448_tl
private theorem d448_l4_ok : checkDesubChildren certSigmaS10Tbl st_3376 (A0.setS 0 6) 2 F 4 d448_l4 = true := checkDesubChildren_cons_of d449_ok d448_tl_ok
private def d450 : DesubTree := (DG 3 1)
private theorem d450_ok : checkDesubTree certSigmaS10Tbl st_3376 ((A0.setS 0 6).setP 2 3) d450 = true := rfl
private def d448_l3 : List DesubTree := d450 :: d448_l4
private theorem d448_l3_ok : checkDesubChildren certSigmaS10Tbl st_3376 (A0.setS 0 6) 2 F 3 d448_l3 = true := checkDesubChildren_cons_of d450_ok d448_l4_ok
private def d451 : DesubTree := (DG 3 1)
private theorem d451_ok : checkDesubTree certSigmaS10Tbl st_3376 ((A0.setS 0 6).setP 2 2) d451 = true := rfl
private def d448_l2 : List DesubTree := d451 :: d448_l3
private theorem d448_l2_ok : checkDesubChildren certSigmaS10Tbl st_3376 (A0.setS 0 6) 2 F 2 d448_l2 = true := checkDesubChildren_cons_of d451_ok d448_l3_ok
private def d452 : DesubTree := (DG 3 1)
private theorem d452_ok : checkDesubTree certSigmaS10Tbl st_3376 ((A0.setS 0 6).setP 2 1) d452 = true := rfl
private def d448_l1 : List DesubTree := d452 :: d448_l2
private theorem d448_l1_ok : checkDesubChildren certSigmaS10Tbl st_3376 (A0.setS 0 6) 2 F 1 d448_l1 = true := checkDesubChildren_cons_of d452_ok d448_l2_ok
private def d453 : DesubTree := (DG 3 1)
private theorem d453_ok : checkDesubTree certSigmaS10Tbl st_3376 ((A0.setS 0 6).setP 2 0) d453 = true := rfl
private def d448_l0 : List DesubTree := d453 :: d448_l1
private theorem d448_l0_ok : checkDesubChildren certSigmaS10Tbl st_3376 (A0.setS 0 6) 2 F 0 d448_l0 = true := checkDesubChildren_cons_of d453_ok d448_l1_ok
private def d448 : DesubTree := BP 2 d448_l0
private theorem d448_ok : checkDesubTree certSigmaS10Tbl st_3376 (A0.setS 0 6) d448 = true := checkDesubTree_branchP_of rfl d448_l0_ok
private def d447_l6 : List DesubTree := d448 :: d447_tl
private theorem d447_l6_ok : checkDesubChildren certSigmaS10Tbl st_3376 A0 0 T 6 d447_l6 = true := checkDesubChildren_cons_of d448_ok d447_tl_ok
private def d454 : DesubTree := (DL 0)
private theorem d454_ok : checkDesubTree certSigmaS10Tbl st_3376 (A0.setS 0 5) d454 = true := rfl
private def d447_l5 : List DesubTree := d454 :: d447_l6
private theorem d447_l5_ok : checkDesubChildren certSigmaS10Tbl st_3376 A0 0 T 5 d447_l5 = true := checkDesubChildren_cons_of d454_ok d447_l6_ok
private def d455 : DesubTree := (DL 0)
private theorem d455_ok : checkDesubTree certSigmaS10Tbl st_3376 (A0.setS 0 4) d455 = true := rfl
private def d447_l4 : List DesubTree := d455 :: d447_l5
private theorem d447_l4_ok : checkDesubChildren certSigmaS10Tbl st_3376 A0 0 T 4 d447_l4 = true := checkDesubChildren_cons_of d455_ok d447_l5_ok
private def d456 : DesubTree := (DL 0)
private theorem d456_ok : checkDesubTree certSigmaS10Tbl st_3376 (A0.setS 0 3) d456 = true := rfl
private def d447_l3 : List DesubTree := d456 :: d447_l4
private theorem d447_l3_ok : checkDesubChildren certSigmaS10Tbl st_3376 A0 0 T 3 d447_l3 = true := checkDesubChildren_cons_of d456_ok d447_l4_ok
private def d457 : DesubTree := (DL 0)
private theorem d457_ok : checkDesubTree certSigmaS10Tbl st_3376 (A0.setS 0 2) d457 = true := rfl
private def d447_l2 : List DesubTree := d457 :: d447_l3
private theorem d447_l2_ok : checkDesubChildren certSigmaS10Tbl st_3376 A0 0 T 2 d447_l2 = true := checkDesubChildren_cons_of d457_ok d447_l3_ok
private def d458 : DesubTree := (DL 0)
private theorem d458_ok : checkDesubTree certSigmaS10Tbl st_3376 (A0.setS 0 1) d458 = true := rfl
private def d447_l1 : List DesubTree := d458 :: d447_l2
private theorem d447_l1_ok : checkDesubChildren certSigmaS10Tbl st_3376 A0 0 T 1 d447_l1 = true := checkDesubChildren_cons_of d458_ok d447_l2_ok
private def d459 : DesubTree := (DL 0)
private theorem d459_ok : checkDesubTree certSigmaS10Tbl st_3376 (A0.setS 0 0) d459 = true := rfl
private def d447_l0 : List DesubTree := d459 :: d447_l1
private theorem d447_l0_ok : checkDesubChildren certSigmaS10Tbl st_3376 A0 0 T 0 d447_l0 = true := checkDesubChildren_cons_of d459_ok d447_l1_ok
private def d447 : DesubTree := BS 0 d447_l0
private theorem d447_ok : checkDesubTree certSigmaS10Tbl st_3376 A0 d447 = true := checkDesubTree_branchS_of rfl d447_l0_ok
private theorem st_3376_ok : ∃ st mv, certSigmaS10Tbl.get 3376 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3376) (mv := MD d447) rfl (checkSigmaMove_desub_of rfl d447_ok)

private def st_3377 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d460_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3803 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d460_tl_ok : checkDesubChildren certSigmaS10Tbl st_3377 A0 0 T 0 d460_tl = true := rfl
private def d460 : DesubTree := BS 0 d460_tl
private theorem d460_ok : checkDesubTree certSigmaS10Tbl st_3377 A0 d460 = true := checkDesubTree_branchS_of rfl d460_tl_ok
private theorem st_3377_ok : ∃ st mv, certSigmaS10Tbl.get 3377 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3377) (mv := MD d460) rfl (checkSigmaMove_desub_of rfl d460_ok)

private def st_3378 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d461_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d461_tl_ok : checkDesubChildren certSigmaS10Tbl st_3378 A0 0 T 7 d461_tl = true := rfl
private def d462_tl : List DesubTree := [(DG 2 1)]
private theorem d462_tl_ok : checkDesubChildren certSigmaS10Tbl st_3378 (A0.setS 0 6) 1 F 8 d462_tl = true := rfl
private def d463_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 1180 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d463_tl_ok : checkDesubChildren certSigmaS10Tbl st_3378 ((A0.setS 0 6).setP 1 7) 2 T 0 d463_tl = true := rfl
private def d463 : DesubTree := BS 2 d463_tl
private theorem d463_ok : checkDesubTree certSigmaS10Tbl st_3378 ((A0.setS 0 6).setP 1 7) d463 = true := checkDesubTree_branchS_of rfl d463_tl_ok
private def d462_l7 : List DesubTree := d463 :: d462_tl
private theorem d462_l7_ok : checkDesubChildren certSigmaS10Tbl st_3378 (A0.setS 0 6) 1 F 7 d462_l7 = true := checkDesubChildren_cons_of d463_ok d462_tl_ok
private def d464 : DesubTree := (DG 2 1)
private theorem d464_ok : checkDesubTree certSigmaS10Tbl st_3378 ((A0.setS 0 6).setP 1 6) d464 = true := rfl
private def d462_l6 : List DesubTree := d464 :: d462_l7
private theorem d462_l6_ok : checkDesubChildren certSigmaS10Tbl st_3378 (A0.setS 0 6) 1 F 6 d462_l6 = true := checkDesubChildren_cons_of d464_ok d462_l7_ok
private def d465 : DesubTree := (DG 2 1)
private theorem d465_ok : checkDesubTree certSigmaS10Tbl st_3378 ((A0.setS 0 6).setP 1 5) d465 = true := rfl
private def d462_l5 : List DesubTree := d465 :: d462_l6
private theorem d462_l5_ok : checkDesubChildren certSigmaS10Tbl st_3378 (A0.setS 0 6) 1 F 5 d462_l5 = true := checkDesubChildren_cons_of d465_ok d462_l6_ok
private def d466 : DesubTree := (DG 2 1)
private theorem d466_ok : checkDesubTree certSigmaS10Tbl st_3378 ((A0.setS 0 6).setP 1 4) d466 = true := rfl
private def d462_l4 : List DesubTree := d466 :: d462_l5
private theorem d462_l4_ok : checkDesubChildren certSigmaS10Tbl st_3378 (A0.setS 0 6) 1 F 4 d462_l4 = true := checkDesubChildren_cons_of d466_ok d462_l5_ok
private def d467 : DesubTree := (DG 2 1)
private theorem d467_ok : checkDesubTree certSigmaS10Tbl st_3378 ((A0.setS 0 6).setP 1 3) d467 = true := rfl
private def d462_l3 : List DesubTree := d467 :: d462_l4
private theorem d462_l3_ok : checkDesubChildren certSigmaS10Tbl st_3378 (A0.setS 0 6) 1 F 3 d462_l3 = true := checkDesubChildren_cons_of d467_ok d462_l4_ok
private def d468 : DesubTree := (DG 2 1)
private theorem d468_ok : checkDesubTree certSigmaS10Tbl st_3378 ((A0.setS 0 6).setP 1 2) d468 = true := rfl
private def d462_l2 : List DesubTree := d468 :: d462_l3
private theorem d462_l2_ok : checkDesubChildren certSigmaS10Tbl st_3378 (A0.setS 0 6) 1 F 2 d462_l2 = true := checkDesubChildren_cons_of d468_ok d462_l3_ok
private def d469 : DesubTree := (DG 2 1)
private theorem d469_ok : checkDesubTree certSigmaS10Tbl st_3378 ((A0.setS 0 6).setP 1 1) d469 = true := rfl
private def d462_l1 : List DesubTree := d469 :: d462_l2
private theorem d462_l1_ok : checkDesubChildren certSigmaS10Tbl st_3378 (A0.setS 0 6) 1 F 1 d462_l1 = true := checkDesubChildren_cons_of d469_ok d462_l2_ok
private def d470 : DesubTree := (DG 2 1)
private theorem d470_ok : checkDesubTree certSigmaS10Tbl st_3378 ((A0.setS 0 6).setP 1 0) d470 = true := rfl
private def d462_l0 : List DesubTree := d470 :: d462_l1
private theorem d462_l0_ok : checkDesubChildren certSigmaS10Tbl st_3378 (A0.setS 0 6) 1 F 0 d462_l0 = true := checkDesubChildren_cons_of d470_ok d462_l1_ok
private def d462 : DesubTree := BP 1 d462_l0
private theorem d462_ok : checkDesubTree certSigmaS10Tbl st_3378 (A0.setS 0 6) d462 = true := checkDesubTree_branchP_of rfl d462_l0_ok
private def d461_l6 : List DesubTree := d462 :: d461_tl
private theorem d461_l6_ok : checkDesubChildren certSigmaS10Tbl st_3378 A0 0 T 6 d461_l6 = true := checkDesubChildren_cons_of d462_ok d461_tl_ok
private def d471 : DesubTree := (DL 0)
private theorem d471_ok : checkDesubTree certSigmaS10Tbl st_3378 (A0.setS 0 5) d471 = true := rfl
private def d461_l5 : List DesubTree := d471 :: d461_l6
private theorem d461_l5_ok : checkDesubChildren certSigmaS10Tbl st_3378 A0 0 T 5 d461_l5 = true := checkDesubChildren_cons_of d471_ok d461_l6_ok
private def d472 : DesubTree := (DL 0)
private theorem d472_ok : checkDesubTree certSigmaS10Tbl st_3378 (A0.setS 0 4) d472 = true := rfl
private def d461_l4 : List DesubTree := d472 :: d461_l5
private theorem d461_l4_ok : checkDesubChildren certSigmaS10Tbl st_3378 A0 0 T 4 d461_l4 = true := checkDesubChildren_cons_of d472_ok d461_l5_ok
private def d473 : DesubTree := (DL 0)
private theorem d473_ok : checkDesubTree certSigmaS10Tbl st_3378 (A0.setS 0 3) d473 = true := rfl
private def d461_l3 : List DesubTree := d473 :: d461_l4
private theorem d461_l3_ok : checkDesubChildren certSigmaS10Tbl st_3378 A0 0 T 3 d461_l3 = true := checkDesubChildren_cons_of d473_ok d461_l4_ok
private def d474 : DesubTree := (DL 0)
private theorem d474_ok : checkDesubTree certSigmaS10Tbl st_3378 (A0.setS 0 2) d474 = true := rfl
private def d461_l2 : List DesubTree := d474 :: d461_l3
private theorem d461_l2_ok : checkDesubChildren certSigmaS10Tbl st_3378 A0 0 T 2 d461_l2 = true := checkDesubChildren_cons_of d474_ok d461_l3_ok
private def d475 : DesubTree := (DL 0)
private theorem d475_ok : checkDesubTree certSigmaS10Tbl st_3378 (A0.setS 0 1) d475 = true := rfl
private def d461_l1 : List DesubTree := d475 :: d461_l2
private theorem d461_l1_ok : checkDesubChildren certSigmaS10Tbl st_3378 A0 0 T 1 d461_l1 = true := checkDesubChildren_cons_of d475_ok d461_l2_ok
private def d476 : DesubTree := (DL 0)
private theorem d476_ok : checkDesubTree certSigmaS10Tbl st_3378 (A0.setS 0 0) d476 = true := rfl
private def d461_l0 : List DesubTree := d476 :: d461_l1
private theorem d461_l0_ok : checkDesubChildren certSigmaS10Tbl st_3378 A0 0 T 0 d461_l0 = true := checkDesubChildren_cons_of d476_ok d461_l1_ok
private def d461 : DesubTree := BS 0 d461_l0
private theorem d461_ok : checkDesubTree certSigmaS10Tbl st_3378 A0 d461 = true := checkDesubTree_branchS_of rfl d461_l0_ok
private theorem st_3378_ok : ∃ st mv, certSigmaS10Tbl.get 3378 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3378) (mv := MD d461) rfl (checkSigmaMove_desub_of rfl d461_ok)

private def st_3379 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 3)
private def d477_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1498 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d477_tl_ok : checkDesubChildren certSigmaS10Tbl st_3379 A0 0 T 0 d477_tl = true := rfl
private def d477 : DesubTree := BS 0 d477_tl
private theorem d477_ok : checkDesubTree certSigmaS10Tbl st_3379 A0 d477 = true := checkDesubTree_branchS_of rfl d477_tl_ok
private theorem st_3379_ok : ∃ st mv, certSigmaS10Tbl.get 3379 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3379) (mv := MD d477) rfl (checkSigmaMove_desub_of rfl d477_ok)

private def st_3380 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d478_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3787 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d478_tl_ok : checkDesubChildren certSigmaS10Tbl st_3380 A0 0 T 0 d478_tl = true := rfl
private def d478 : DesubTree := BS 0 d478_tl
private theorem d478_ok : checkDesubTree certSigmaS10Tbl st_3380 A0 d478 = true := checkDesubTree_branchS_of rfl d478_tl_ok
private theorem st_3380_ok : ∃ st mv, certSigmaS10Tbl.get 3380 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3380) (mv := MD d478) rfl (checkSigmaMove_desub_of rfl d478_ok)

private def st_3381 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d479_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d479_tl_ok : checkDesubChildren certSigmaS10Tbl st_3381 A0 0 T 7 d479_tl = true := rfl
private def d480_tl : List DesubTree := [(DG 2 1)]
private theorem d480_tl_ok : checkDesubChildren certSigmaS10Tbl st_3381 (A0.setS 0 6) 1 F 8 d480_tl = true := rfl
private def d481_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 801 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d481_tl_ok : checkDesubChildren certSigmaS10Tbl st_3381 ((A0.setS 0 6).setP 1 7) 2 T 0 d481_tl = true := rfl
private def d481 : DesubTree := BS 2 d481_tl
private theorem d481_ok : checkDesubTree certSigmaS10Tbl st_3381 ((A0.setS 0 6).setP 1 7) d481 = true := checkDesubTree_branchS_of rfl d481_tl_ok
private def d480_l7 : List DesubTree := d481 :: d480_tl
private theorem d480_l7_ok : checkDesubChildren certSigmaS10Tbl st_3381 (A0.setS 0 6) 1 F 7 d480_l7 = true := checkDesubChildren_cons_of d481_ok d480_tl_ok
private def d482 : DesubTree := (DG 2 1)
private theorem d482_ok : checkDesubTree certSigmaS10Tbl st_3381 ((A0.setS 0 6).setP 1 6) d482 = true := rfl
private def d480_l6 : List DesubTree := d482 :: d480_l7
private theorem d480_l6_ok : checkDesubChildren certSigmaS10Tbl st_3381 (A0.setS 0 6) 1 F 6 d480_l6 = true := checkDesubChildren_cons_of d482_ok d480_l7_ok
private def d483 : DesubTree := (DG 2 1)
private theorem d483_ok : checkDesubTree certSigmaS10Tbl st_3381 ((A0.setS 0 6).setP 1 5) d483 = true := rfl
private def d480_l5 : List DesubTree := d483 :: d480_l6
private theorem d480_l5_ok : checkDesubChildren certSigmaS10Tbl st_3381 (A0.setS 0 6) 1 F 5 d480_l5 = true := checkDesubChildren_cons_of d483_ok d480_l6_ok
private def d484 : DesubTree := (DG 2 1)
private theorem d484_ok : checkDesubTree certSigmaS10Tbl st_3381 ((A0.setS 0 6).setP 1 4) d484 = true := rfl
private def d480_l4 : List DesubTree := d484 :: d480_l5
private theorem d480_l4_ok : checkDesubChildren certSigmaS10Tbl st_3381 (A0.setS 0 6) 1 F 4 d480_l4 = true := checkDesubChildren_cons_of d484_ok d480_l5_ok
private def d485 : DesubTree := (DG 2 1)
private theorem d485_ok : checkDesubTree certSigmaS10Tbl st_3381 ((A0.setS 0 6).setP 1 3) d485 = true := rfl
private def d480_l3 : List DesubTree := d485 :: d480_l4
private theorem d480_l3_ok : checkDesubChildren certSigmaS10Tbl st_3381 (A0.setS 0 6) 1 F 3 d480_l3 = true := checkDesubChildren_cons_of d485_ok d480_l4_ok
private def d486 : DesubTree := (DG 2 1)
private theorem d486_ok : checkDesubTree certSigmaS10Tbl st_3381 ((A0.setS 0 6).setP 1 2) d486 = true := rfl
private def d480_l2 : List DesubTree := d486 :: d480_l3
private theorem d480_l2_ok : checkDesubChildren certSigmaS10Tbl st_3381 (A0.setS 0 6) 1 F 2 d480_l2 = true := checkDesubChildren_cons_of d486_ok d480_l3_ok
private def d487 : DesubTree := (DG 2 1)
private theorem d487_ok : checkDesubTree certSigmaS10Tbl st_3381 ((A0.setS 0 6).setP 1 1) d487 = true := rfl
private def d480_l1 : List DesubTree := d487 :: d480_l2
private theorem d480_l1_ok : checkDesubChildren certSigmaS10Tbl st_3381 (A0.setS 0 6) 1 F 1 d480_l1 = true := checkDesubChildren_cons_of d487_ok d480_l2_ok
private def d488 : DesubTree := (DG 2 1)
private theorem d488_ok : checkDesubTree certSigmaS10Tbl st_3381 ((A0.setS 0 6).setP 1 0) d488 = true := rfl
private def d480_l0 : List DesubTree := d488 :: d480_l1
private theorem d480_l0_ok : checkDesubChildren certSigmaS10Tbl st_3381 (A0.setS 0 6) 1 F 0 d480_l0 = true := checkDesubChildren_cons_of d488_ok d480_l1_ok
private def d480 : DesubTree := BP 1 d480_l0
private theorem d480_ok : checkDesubTree certSigmaS10Tbl st_3381 (A0.setS 0 6) d480 = true := checkDesubTree_branchP_of rfl d480_l0_ok
private def d479_l6 : List DesubTree := d480 :: d479_tl
private theorem d479_l6_ok : checkDesubChildren certSigmaS10Tbl st_3381 A0 0 T 6 d479_l6 = true := checkDesubChildren_cons_of d480_ok d479_tl_ok
private def d489 : DesubTree := (DL 0)
private theorem d489_ok : checkDesubTree certSigmaS10Tbl st_3381 (A0.setS 0 5) d489 = true := rfl
private def d479_l5 : List DesubTree := d489 :: d479_l6
private theorem d479_l5_ok : checkDesubChildren certSigmaS10Tbl st_3381 A0 0 T 5 d479_l5 = true := checkDesubChildren_cons_of d489_ok d479_l6_ok
private def d490 : DesubTree := (DL 0)
private theorem d490_ok : checkDesubTree certSigmaS10Tbl st_3381 (A0.setS 0 4) d490 = true := rfl
private def d479_l4 : List DesubTree := d490 :: d479_l5
private theorem d479_l4_ok : checkDesubChildren certSigmaS10Tbl st_3381 A0 0 T 4 d479_l4 = true := checkDesubChildren_cons_of d490_ok d479_l5_ok
private def d491 : DesubTree := (DL 0)
private theorem d491_ok : checkDesubTree certSigmaS10Tbl st_3381 (A0.setS 0 3) d491 = true := rfl
private def d479_l3 : List DesubTree := d491 :: d479_l4
private theorem d479_l3_ok : checkDesubChildren certSigmaS10Tbl st_3381 A0 0 T 3 d479_l3 = true := checkDesubChildren_cons_of d491_ok d479_l4_ok
private def d492 : DesubTree := (DL 0)
private theorem d492_ok : checkDesubTree certSigmaS10Tbl st_3381 (A0.setS 0 2) d492 = true := rfl
private def d479_l2 : List DesubTree := d492 :: d479_l3
private theorem d479_l2_ok : checkDesubChildren certSigmaS10Tbl st_3381 A0 0 T 2 d479_l2 = true := checkDesubChildren_cons_of d492_ok d479_l3_ok
private def d493 : DesubTree := (DL 0)
private theorem d493_ok : checkDesubTree certSigmaS10Tbl st_3381 (A0.setS 0 1) d493 = true := rfl
private def d479_l1 : List DesubTree := d493 :: d479_l2
private theorem d479_l1_ok : checkDesubChildren certSigmaS10Tbl st_3381 A0 0 T 1 d479_l1 = true := checkDesubChildren_cons_of d493_ok d479_l2_ok
private def d494 : DesubTree := (DL 0)
private theorem d494_ok : checkDesubTree certSigmaS10Tbl st_3381 (A0.setS 0 0) d494 = true := rfl
private def d479_l0 : List DesubTree := d494 :: d479_l1
private theorem d479_l0_ok : checkDesubChildren certSigmaS10Tbl st_3381 A0 0 T 0 d479_l0 = true := checkDesubChildren_cons_of d494_ok d479_l1_ok
private def d479 : DesubTree := BS 0 d479_l0
private theorem d479_ok : checkDesubTree certSigmaS10Tbl st_3381 A0 d479 = true := checkDesubTree_branchS_of rfl d479_l0_ok
private theorem st_3381_ok : ∃ st mv, certSigmaS10Tbl.get 3381 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3381) (mv := MD d479) rfl (checkSigmaMove_desub_of rfl d479_ok)

private def st_3382 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d495_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 793 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d495_tl_ok : checkDesubChildren certSigmaS10Tbl st_3382 A0 0 T 0 d495_tl = true := rfl
private def d495 : DesubTree := BS 0 d495_tl
private theorem d495_ok : checkDesubTree certSigmaS10Tbl st_3382 A0 d495 = true := checkDesubTree_branchS_of rfl d495_tl_ok
private theorem st_3382_ok : ∃ st mv, certSigmaS10Tbl.get 3382 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3382) (mv := MD d495) rfl (checkSigmaMove_desub_of rfl d495_ok)

private def st_3383 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [F,T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d496_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 797 0 1 0 0 [1,0,2,3,5,4,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d496_tl_ok : checkDesubChildren certSigmaS10Tbl st_3383 A0 0 T 0 d496_tl = true := rfl
private def d496 : DesubTree := BS 0 d496_tl
private theorem d496_ok : checkDesubTree certSigmaS10Tbl st_3383 A0 d496 = true := checkDesubTree_branchS_of rfl d496_tl_ok
private theorem st_3383_ok : ∃ st mv, certSigmaS10Tbl.get 3383 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3383) (mv := MD d496) rfl (checkSigmaMove_desub_of rfl d496_ok)

private def st_3384 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d497_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DN (SW 3790 1 0 0 0 [4,5,7,8,6,0,1,2,3])),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d497_tl_ok : checkDesubChildren certSigmaS10Tbl st_3384 A0 0 T 0 d497_tl = true := rfl
private def d497 : DesubTree := BS 0 d497_tl
private theorem d497_ok : checkDesubTree certSigmaS10Tbl st_3384 A0 d497 = true := checkDesubTree_branchS_of rfl d497_tl_ok
private theorem st_3384_ok : ∃ st mv, certSigmaS10Tbl.get 3384 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3384) (mv := MD d497) rfl (checkSigmaMove_desub_of rfl d497_ok)

private def sl4 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3764 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 3385 sl4 = true := rfl

private def st_3386 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 15)
private def d498_tl : List DesubTree := [(DR 0)]
private theorem d498_tl_ok : checkDesubChildren certSigmaS10Tbl st_3386 A0 0 F 8 d498_tl = true := rfl
private def d499_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d499_tl_ok : checkDesubChildren certSigmaS10Tbl st_3386 (A0.setP 0 7) 1 T 7 d499_tl = true := rfl
private def d500_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d500_tl_ok : checkDesubChildren certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 6) 2 F 5 d500_tl = true := rfl
private def d501_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d501_tl_ok : checkDesubChildren certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 4) 3 T 7 d501_tl = true := rfl
private def d502_tl : List DesubTree := [(DG 8 1),(DG 8 1),(DR 3),(DG 8 1),(DR 3),(DR 3),(DG 8 1),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DN (SW 673 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]
private theorem d502_tl_ok : checkDesubChildren certSigmaS10Tbl st_3386 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 3 6) 1 F 0 d502_tl = true := rfl
private def d502 : DesubTree := BP 1 d502_tl
private theorem d502_ok : checkDesubTree certSigmaS10Tbl st_3386 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 3 6) d502 = true := checkDesubTree_branchP_of rfl d502_tl_ok
private def d501_l6 : List DesubTree := d502 :: d501_tl
private theorem d501_l6_ok : checkDesubChildren certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 4) 3 T 6 d501_l6 = true := checkDesubChildren_cons_of d502_ok d501_tl_ok
private def d503 : DesubTree := (DG 2 0)
private theorem d503_ok : checkDesubTree certSigmaS10Tbl st_3386 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 3 5) d503 = true := rfl
private def d501_l5 : List DesubTree := d503 :: d501_l6
private theorem d501_l5_ok : checkDesubChildren certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 4) 3 T 5 d501_l5 = true := checkDesubChildren_cons_of d503_ok d501_l6_ok
private def d504 : DesubTree := (DG 2 0)
private theorem d504_ok : checkDesubTree certSigmaS10Tbl st_3386 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 3 4) d504 = true := rfl
private def d501_l4 : List DesubTree := d504 :: d501_l5
private theorem d501_l4_ok : checkDesubChildren certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 4) 3 T 4 d501_l4 = true := checkDesubChildren_cons_of d504_ok d501_l5_ok
private def d505 : DesubTree := (DG 2 0)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl st_3386 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 3 3) d505 = true := rfl
private def d501_l3 : List DesubTree := d505 :: d501_l4
private theorem d501_l3_ok : checkDesubChildren certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 4) 3 T 3 d501_l3 = true := checkDesubChildren_cons_of d505_ok d501_l4_ok
private def d506 : DesubTree := (DG 2 0)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl st_3386 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 3 2) d506 = true := rfl
private def d501_l2 : List DesubTree := d506 :: d501_l3
private theorem d501_l2_ok : checkDesubChildren certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 4) 3 T 2 d501_l2 = true := checkDesubChildren_cons_of d506_ok d501_l3_ok
private def d507 : DesubTree := (DG 2 0)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl st_3386 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 3 1) d507 = true := rfl
private def d501_l1 : List DesubTree := d507 :: d501_l2
private theorem d501_l1_ok : checkDesubChildren certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 4) 3 T 1 d501_l1 = true := checkDesubChildren_cons_of d507_ok d501_l2_ok
private def d508 : DesubTree := (DG 2 0)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl st_3386 ((((A0.setP 0 7).setS 1 6).setP 2 4).setS 3 0) d508 = true := rfl
private def d501_l0 : List DesubTree := d508 :: d501_l1
private theorem d501_l0_ok : checkDesubChildren certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 4) 3 T 0 d501_l0 = true := checkDesubChildren_cons_of d508_ok d501_l1_ok
private def d501 : DesubTree := BS 3 d501_l0
private theorem d501_ok : checkDesubTree certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 4) d501 = true := checkDesubTree_branchS_of rfl d501_l0_ok
private def d500_l4 : List DesubTree := d501 :: d500_tl
private theorem d500_l4_ok : checkDesubChildren certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 6) 2 F 4 d500_l4 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d509 : DesubTree := (DG 4 1)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 3) d509 = true := rfl
private def d500_l3 : List DesubTree := d509 :: d500_l4
private theorem d500_l3_ok : checkDesubChildren certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 6) 2 F 3 d500_l3 = true := checkDesubChildren_cons_of d509_ok d500_l4_ok
private def d510 : DesubTree := (DG 4 1)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 2) d510 = true := rfl
private def d500_l2 : List DesubTree := d510 :: d500_l3
private theorem d500_l2_ok : checkDesubChildren certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 6) 2 F 2 d500_l2 = true := checkDesubChildren_cons_of d510_ok d500_l3_ok
private def d511 : DesubTree := (DG 4 1)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 1) d511 = true := rfl
private def d500_l1 : List DesubTree := d511 :: d500_l2
private theorem d500_l1_ok : checkDesubChildren certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 6) 2 F 1 d500_l1 = true := checkDesubChildren_cons_of d511_ok d500_l2_ok
private def d512 : DesubTree := (DG 4 1)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl st_3386 (((A0.setP 0 7).setS 1 6).setP 2 0) d512 = true := rfl
private def d500_l0 : List DesubTree := d512 :: d500_l1
private theorem d500_l0_ok : checkDesubChildren certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 6) 2 F 0 d500_l0 = true := checkDesubChildren_cons_of d512_ok d500_l1_ok
private def d500 : DesubTree := BP 2 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 6) d500 = true := checkDesubTree_branchP_of rfl d500_l0_ok
private def d499_l6 : List DesubTree := d500 :: d499_tl
private theorem d499_l6_ok : checkDesubChildren certSigmaS10Tbl st_3386 (A0.setP 0 7) 1 T 6 d499_l6 = true := checkDesubChildren_cons_of d500_ok d499_tl_ok
private def d513 : DesubTree := (DG 0 0)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 5) d513 = true := rfl
private def d499_l5 : List DesubTree := d513 :: d499_l6
private theorem d499_l5_ok : checkDesubChildren certSigmaS10Tbl st_3386 (A0.setP 0 7) 1 T 5 d499_l5 = true := checkDesubChildren_cons_of d513_ok d499_l6_ok
private def d514 : DesubTree := (DG 0 0)
private theorem d514_ok : checkDesubTree certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 4) d514 = true := rfl
private def d499_l4 : List DesubTree := d514 :: d499_l5
private theorem d499_l4_ok : checkDesubChildren certSigmaS10Tbl st_3386 (A0.setP 0 7) 1 T 4 d499_l4 = true := checkDesubChildren_cons_of d514_ok d499_l5_ok
private def d515 : DesubTree := (DG 0 0)
private theorem d515_ok : checkDesubTree certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 3) d515 = true := rfl
private def d499_l3 : List DesubTree := d515 :: d499_l4
private theorem d499_l3_ok : checkDesubChildren certSigmaS10Tbl st_3386 (A0.setP 0 7) 1 T 3 d499_l3 = true := checkDesubChildren_cons_of d515_ok d499_l4_ok
private def d516 : DesubTree := (DG 0 0)
private theorem d516_ok : checkDesubTree certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 2) d516 = true := rfl
private def d499_l2 : List DesubTree := d516 :: d499_l3
private theorem d499_l2_ok : checkDesubChildren certSigmaS10Tbl st_3386 (A0.setP 0 7) 1 T 2 d499_l2 = true := checkDesubChildren_cons_of d516_ok d499_l3_ok
private def d517 : DesubTree := (DG 0 0)
private theorem d517_ok : checkDesubTree certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 1) d517 = true := rfl
private def d499_l1 : List DesubTree := d517 :: d499_l2
private theorem d499_l1_ok : checkDesubChildren certSigmaS10Tbl st_3386 (A0.setP 0 7) 1 T 1 d499_l1 = true := checkDesubChildren_cons_of d517_ok d499_l2_ok
private def d518 : DesubTree := (DG 0 0)
private theorem d518_ok : checkDesubTree certSigmaS10Tbl st_3386 ((A0.setP 0 7).setS 1 0) d518 = true := rfl
private def d499_l0 : List DesubTree := d518 :: d499_l1
private theorem d499_l0_ok : checkDesubChildren certSigmaS10Tbl st_3386 (A0.setP 0 7) 1 T 0 d499_l0 = true := checkDesubChildren_cons_of d518_ok d499_l1_ok
private def d499 : DesubTree := BS 1 d499_l0
private theorem d499_ok : checkDesubTree certSigmaS10Tbl st_3386 (A0.setP 0 7) d499 = true := checkDesubTree_branchS_of rfl d499_l0_ok
private def d498_l7 : List DesubTree := d499 :: d498_tl
private theorem d498_l7_ok : checkDesubChildren certSigmaS10Tbl st_3386 A0 0 F 7 d498_l7 = true := checkDesubChildren_cons_of d499_ok d498_tl_ok
private def d519 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d519_ok : checkDesubTree certSigmaS10Tbl st_3386 (A0.setP 0 6) d519 = true := rfl
private def d498_l6 : List DesubTree := d519 :: d498_l7
private theorem d498_l6_ok : checkDesubChildren certSigmaS10Tbl st_3386 A0 0 F 6 d498_l6 = true := checkDesubChildren_cons_of d519_ok d498_l7_ok
private def d520 : DesubTree := (DR 0)
private theorem d520_ok : checkDesubTree certSigmaS10Tbl st_3386 (A0.setP 0 5) d520 = true := rfl
private def d498_l5 : List DesubTree := d520 :: d498_l6
private theorem d498_l5_ok : checkDesubChildren certSigmaS10Tbl st_3386 A0 0 F 5 d498_l5 = true := checkDesubChildren_cons_of d520_ok d498_l6_ok
private def d521 : DesubTree := (DR 0)
private theorem d521_ok : checkDesubTree certSigmaS10Tbl st_3386 (A0.setP 0 4) d521 = true := rfl
private def d498_l4 : List DesubTree := d521 :: d498_l5
private theorem d498_l4_ok : checkDesubChildren certSigmaS10Tbl st_3386 A0 0 F 4 d498_l4 = true := checkDesubChildren_cons_of d521_ok d498_l5_ok
private def d522 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d522_ok : checkDesubTree certSigmaS10Tbl st_3386 (A0.setP 0 3) d522 = true := rfl
private def d498_l3 : List DesubTree := d522 :: d498_l4
private theorem d498_l3_ok : checkDesubChildren certSigmaS10Tbl st_3386 A0 0 F 3 d498_l3 = true := checkDesubChildren_cons_of d522_ok d498_l4_ok
private def d523 : DesubTree := (DR 0)
private theorem d523_ok : checkDesubTree certSigmaS10Tbl st_3386 (A0.setP 0 2) d523 = true := rfl
private def d498_l2 : List DesubTree := d523 :: d498_l3
private theorem d498_l2_ok : checkDesubChildren certSigmaS10Tbl st_3386 A0 0 F 2 d498_l2 = true := checkDesubChildren_cons_of d523_ok d498_l3_ok
private def d524 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d524_ok : checkDesubTree certSigmaS10Tbl st_3386 (A0.setP 0 1) d524 = true := rfl
private def d498_l1 : List DesubTree := d524 :: d498_l2
private theorem d498_l1_ok : checkDesubChildren certSigmaS10Tbl st_3386 A0 0 F 1 d498_l1 = true := checkDesubChildren_cons_of d524_ok d498_l2_ok
private def d525 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d525_ok : checkDesubTree certSigmaS10Tbl st_3386 (A0.setP 0 0) d525 = true := rfl
private def d498_l0 : List DesubTree := d525 :: d498_l1
private theorem d498_l0_ok : checkDesubChildren certSigmaS10Tbl st_3386 A0 0 F 0 d498_l0 = true := checkDesubChildren_cons_of d525_ok d498_l1_ok
private def d498 : DesubTree := BP 0 d498_l0
private theorem d498_ok : checkDesubTree certSigmaS10Tbl st_3386 A0 d498 = true := checkDesubTree_branchP_of rfl d498_l0_ok
private theorem st_3386_ok : ∃ st mv, certSigmaS10Tbl.get 3386 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3386) (mv := MD d498) rfl (checkSigmaMove_desub_of rfl d498_ok)

private def st_3387 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d526_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d526_tl_ok : checkDesubChildren certSigmaS10Tbl st_3387 A0 0 T 7 d526_tl = true := rfl
private def d527_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d527_tl_ok : checkDesubChildren certSigmaS10Tbl st_3387 (A0.setS 0 6) 1 F 5 d527_tl = true := rfl
private def d528_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 3771 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d528_tl_ok : checkDesubChildren certSigmaS10Tbl st_3387 ((A0.setS 0 6).setP 1 4) 2 T 0 d528_tl = true := rfl
private def d528 : DesubTree := BS 2 d528_tl
private theorem d528_ok : checkDesubTree certSigmaS10Tbl st_3387 ((A0.setS 0 6).setP 1 4) d528 = true := checkDesubTree_branchS_of rfl d528_tl_ok
private def d527_l4 : List DesubTree := d528 :: d527_tl
private theorem d527_l4_ok : checkDesubChildren certSigmaS10Tbl st_3387 (A0.setS 0 6) 1 F 4 d527_l4 = true := checkDesubChildren_cons_of d528_ok d527_tl_ok
private def d529 : DesubTree := (DG 2 1)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl st_3387 ((A0.setS 0 6).setP 1 3) d529 = true := rfl
private def d527_l3 : List DesubTree := d529 :: d527_l4
private theorem d527_l3_ok : checkDesubChildren certSigmaS10Tbl st_3387 (A0.setS 0 6) 1 F 3 d527_l3 = true := checkDesubChildren_cons_of d529_ok d527_l4_ok
private def d530 : DesubTree := (DG 2 1)
private theorem d530_ok : checkDesubTree certSigmaS10Tbl st_3387 ((A0.setS 0 6).setP 1 2) d530 = true := rfl
private def d527_l2 : List DesubTree := d530 :: d527_l3
private theorem d527_l2_ok : checkDesubChildren certSigmaS10Tbl st_3387 (A0.setS 0 6) 1 F 2 d527_l2 = true := checkDesubChildren_cons_of d530_ok d527_l3_ok
private def d531 : DesubTree := (DG 2 1)
private theorem d531_ok : checkDesubTree certSigmaS10Tbl st_3387 ((A0.setS 0 6).setP 1 1) d531 = true := rfl
private def d527_l1 : List DesubTree := d531 :: d527_l2
private theorem d527_l1_ok : checkDesubChildren certSigmaS10Tbl st_3387 (A0.setS 0 6) 1 F 1 d527_l1 = true := checkDesubChildren_cons_of d531_ok d527_l2_ok
private def d532 : DesubTree := (DG 2 1)
private theorem d532_ok : checkDesubTree certSigmaS10Tbl st_3387 ((A0.setS 0 6).setP 1 0) d532 = true := rfl
private def d527_l0 : List DesubTree := d532 :: d527_l1
private theorem d527_l0_ok : checkDesubChildren certSigmaS10Tbl st_3387 (A0.setS 0 6) 1 F 0 d527_l0 = true := checkDesubChildren_cons_of d532_ok d527_l1_ok
private def d527 : DesubTree := BP 1 d527_l0
private theorem d527_ok : checkDesubTree certSigmaS10Tbl st_3387 (A0.setS 0 6) d527 = true := checkDesubTree_branchP_of rfl d527_l0_ok
private def d526_l6 : List DesubTree := d527 :: d526_tl
private theorem d526_l6_ok : checkDesubChildren certSigmaS10Tbl st_3387 A0 0 T 6 d526_l6 = true := checkDesubChildren_cons_of d527_ok d526_tl_ok
private def d533 : DesubTree := (DL 0)
private theorem d533_ok : checkDesubTree certSigmaS10Tbl st_3387 (A0.setS 0 5) d533 = true := rfl
private def d526_l5 : List DesubTree := d533 :: d526_l6
private theorem d526_l5_ok : checkDesubChildren certSigmaS10Tbl st_3387 A0 0 T 5 d526_l5 = true := checkDesubChildren_cons_of d533_ok d526_l6_ok
private def d534 : DesubTree := (DL 0)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl st_3387 (A0.setS 0 4) d534 = true := rfl
private def d526_l4 : List DesubTree := d534 :: d526_l5
private theorem d526_l4_ok : checkDesubChildren certSigmaS10Tbl st_3387 A0 0 T 4 d526_l4 = true := checkDesubChildren_cons_of d534_ok d526_l5_ok
private def d535 : DesubTree := (DL 0)
private theorem d535_ok : checkDesubTree certSigmaS10Tbl st_3387 (A0.setS 0 3) d535 = true := rfl
private def d526_l3 : List DesubTree := d535 :: d526_l4
private theorem d526_l3_ok : checkDesubChildren certSigmaS10Tbl st_3387 A0 0 T 3 d526_l3 = true := checkDesubChildren_cons_of d535_ok d526_l4_ok
private def d536 : DesubTree := (DL 0)
private theorem d536_ok : checkDesubTree certSigmaS10Tbl st_3387 (A0.setS 0 2) d536 = true := rfl
private def d526_l2 : List DesubTree := d536 :: d526_l3
private theorem d526_l2_ok : checkDesubChildren certSigmaS10Tbl st_3387 A0 0 T 2 d526_l2 = true := checkDesubChildren_cons_of d536_ok d526_l3_ok
private def d537 : DesubTree := (DL 0)
private theorem d537_ok : checkDesubTree certSigmaS10Tbl st_3387 (A0.setS 0 1) d537 = true := rfl
private def d526_l1 : List DesubTree := d537 :: d526_l2
private theorem d526_l1_ok : checkDesubChildren certSigmaS10Tbl st_3387 A0 0 T 1 d526_l1 = true := checkDesubChildren_cons_of d537_ok d526_l2_ok
private def d538 : DesubTree := (DL 0)
private theorem d538_ok : checkDesubTree certSigmaS10Tbl st_3387 (A0.setS 0 0) d538 = true := rfl
private def d526_l0 : List DesubTree := d538 :: d526_l1
private theorem d526_l0_ok : checkDesubChildren certSigmaS10Tbl st_3387 A0 0 T 0 d526_l0 = true := checkDesubChildren_cons_of d538_ok d526_l1_ok
private def d526 : DesubTree := BS 0 d526_l0
private theorem d526_ok : checkDesubTree certSigmaS10Tbl st_3387 A0 d526 = true := checkDesubTree_branchS_of rfl d526_l0_ok
private theorem st_3387_ok : ∃ st mv, certSigmaS10Tbl.get 3387 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3387) (mv := MD d526) rfl (checkSigmaMove_desub_of rfl d526_ok)

private def st_3388 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d539_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d539_tl_ok : checkDesubChildren certSigmaS10Tbl st_3388 A0 0 T 7 d539_tl = true := rfl
private def d540_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d540_tl_ok : checkDesubChildren certSigmaS10Tbl st_3388 (A0.setS 0 6) 1 F 5 d540_tl = true := rfl
private def d541_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 800 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d541_tl_ok : checkDesubChildren certSigmaS10Tbl st_3388 ((A0.setS 0 6).setP 1 4) 2 T 0 d541_tl = true := rfl
private def d541 : DesubTree := BS 2 d541_tl
private theorem d541_ok : checkDesubTree certSigmaS10Tbl st_3388 ((A0.setS 0 6).setP 1 4) d541 = true := checkDesubTree_branchS_of rfl d541_tl_ok
private def d540_l4 : List DesubTree := d541 :: d540_tl
private theorem d540_l4_ok : checkDesubChildren certSigmaS10Tbl st_3388 (A0.setS 0 6) 1 F 4 d540_l4 = true := checkDesubChildren_cons_of d541_ok d540_tl_ok
private def d542 : DesubTree := (DG 2 1)
private theorem d542_ok : checkDesubTree certSigmaS10Tbl st_3388 ((A0.setS 0 6).setP 1 3) d542 = true := rfl
private def d540_l3 : List DesubTree := d542 :: d540_l4
private theorem d540_l3_ok : checkDesubChildren certSigmaS10Tbl st_3388 (A0.setS 0 6) 1 F 3 d540_l3 = true := checkDesubChildren_cons_of d542_ok d540_l4_ok
private def d543 : DesubTree := (DG 2 1)
private theorem d543_ok : checkDesubTree certSigmaS10Tbl st_3388 ((A0.setS 0 6).setP 1 2) d543 = true := rfl
private def d540_l2 : List DesubTree := d543 :: d540_l3
private theorem d540_l2_ok : checkDesubChildren certSigmaS10Tbl st_3388 (A0.setS 0 6) 1 F 2 d540_l2 = true := checkDesubChildren_cons_of d543_ok d540_l3_ok
private def d544 : DesubTree := (DG 2 1)
private theorem d544_ok : checkDesubTree certSigmaS10Tbl st_3388 ((A0.setS 0 6).setP 1 1) d544 = true := rfl
private def d540_l1 : List DesubTree := d544 :: d540_l2
private theorem d540_l1_ok : checkDesubChildren certSigmaS10Tbl st_3388 (A0.setS 0 6) 1 F 1 d540_l1 = true := checkDesubChildren_cons_of d544_ok d540_l2_ok
private def d545 : DesubTree := (DG 2 1)
private theorem d545_ok : checkDesubTree certSigmaS10Tbl st_3388 ((A0.setS 0 6).setP 1 0) d545 = true := rfl
private def d540_l0 : List DesubTree := d545 :: d540_l1
private theorem d540_l0_ok : checkDesubChildren certSigmaS10Tbl st_3388 (A0.setS 0 6) 1 F 0 d540_l0 = true := checkDesubChildren_cons_of d545_ok d540_l1_ok
private def d540 : DesubTree := BP 1 d540_l0
private theorem d540_ok : checkDesubTree certSigmaS10Tbl st_3388 (A0.setS 0 6) d540 = true := checkDesubTree_branchP_of rfl d540_l0_ok
private def d539_l6 : List DesubTree := d540 :: d539_tl
private theorem d539_l6_ok : checkDesubChildren certSigmaS10Tbl st_3388 A0 0 T 6 d539_l6 = true := checkDesubChildren_cons_of d540_ok d539_tl_ok
private def d546 : DesubTree := (DL 0)
private theorem d546_ok : checkDesubTree certSigmaS10Tbl st_3388 (A0.setS 0 5) d546 = true := rfl
private def d539_l5 : List DesubTree := d546 :: d539_l6
private theorem d539_l5_ok : checkDesubChildren certSigmaS10Tbl st_3388 A0 0 T 5 d539_l5 = true := checkDesubChildren_cons_of d546_ok d539_l6_ok
private def d547 : DesubTree := (DL 0)
private theorem d547_ok : checkDesubTree certSigmaS10Tbl st_3388 (A0.setS 0 4) d547 = true := rfl
private def d539_l4 : List DesubTree := d547 :: d539_l5
private theorem d539_l4_ok : checkDesubChildren certSigmaS10Tbl st_3388 A0 0 T 4 d539_l4 = true := checkDesubChildren_cons_of d547_ok d539_l5_ok
private def d548 : DesubTree := (DL 0)
private theorem d548_ok : checkDesubTree certSigmaS10Tbl st_3388 (A0.setS 0 3) d548 = true := rfl
private def d539_l3 : List DesubTree := d548 :: d539_l4
private theorem d539_l3_ok : checkDesubChildren certSigmaS10Tbl st_3388 A0 0 T 3 d539_l3 = true := checkDesubChildren_cons_of d548_ok d539_l4_ok
private def d549 : DesubTree := (DL 0)
private theorem d549_ok : checkDesubTree certSigmaS10Tbl st_3388 (A0.setS 0 2) d549 = true := rfl
private def d539_l2 : List DesubTree := d549 :: d539_l3
private theorem d539_l2_ok : checkDesubChildren certSigmaS10Tbl st_3388 A0 0 T 2 d539_l2 = true := checkDesubChildren_cons_of d549_ok d539_l3_ok
private def d550 : DesubTree := (DL 0)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl st_3388 (A0.setS 0 1) d550 = true := rfl
private def d539_l1 : List DesubTree := d550 :: d539_l2
private theorem d539_l1_ok : checkDesubChildren certSigmaS10Tbl st_3388 A0 0 T 1 d539_l1 = true := checkDesubChildren_cons_of d550_ok d539_l2_ok
private def d551 : DesubTree := (DL 0)
private theorem d551_ok : checkDesubTree certSigmaS10Tbl st_3388 (A0.setS 0 0) d551 = true := rfl
private def d539_l0 : List DesubTree := d551 :: d539_l1
private theorem d539_l0_ok : checkDesubChildren certSigmaS10Tbl st_3388 A0 0 T 0 d539_l0 = true := checkDesubChildren_cons_of d551_ok d539_l1_ok
private def d539 : DesubTree := BS 0 d539_l0
private theorem d539_ok : checkDesubTree certSigmaS10Tbl st_3388 A0 d539 = true := checkDesubTree_branchS_of rfl d539_l0_ok
private theorem st_3388_ok : ∃ st mv, certSigmaS10Tbl.get 3388 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3388) (mv := MD d539) rfl (checkSigmaMove_desub_of rfl d539_ok)

private def st_3389 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d552_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d552_tl_ok : checkDesubChildren certSigmaS10Tbl st_3389 A0 0 T 7 d552_tl = true := rfl
private def d553_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d553_tl_ok : checkDesubChildren certSigmaS10Tbl st_3389 (A0.setS 0 6) 2 F 5 d553_tl = true := rfl
private def d554_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 1141 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d554_tl_ok : checkDesubChildren certSigmaS10Tbl st_3389 ((A0.setS 0 6).setP 2 4) 1 T 0 d554_tl = true := rfl
private def d554 : DesubTree := BS 1 d554_tl
private theorem d554_ok : checkDesubTree certSigmaS10Tbl st_3389 ((A0.setS 0 6).setP 2 4) d554 = true := checkDesubTree_branchS_of rfl d554_tl_ok
private def d553_l4 : List DesubTree := d554 :: d553_tl
private theorem d553_l4_ok : checkDesubChildren certSigmaS10Tbl st_3389 (A0.setS 0 6) 2 F 4 d553_l4 = true := checkDesubChildren_cons_of d554_ok d553_tl_ok
private def d555 : DesubTree := (DG 3 1)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl st_3389 ((A0.setS 0 6).setP 2 3) d555 = true := rfl
private def d553_l3 : List DesubTree := d555 :: d553_l4
private theorem d553_l3_ok : checkDesubChildren certSigmaS10Tbl st_3389 (A0.setS 0 6) 2 F 3 d553_l3 = true := checkDesubChildren_cons_of d555_ok d553_l4_ok
private def d556 : DesubTree := (DG 3 1)
private theorem d556_ok : checkDesubTree certSigmaS10Tbl st_3389 ((A0.setS 0 6).setP 2 2) d556 = true := rfl
private def d553_l2 : List DesubTree := d556 :: d553_l3
private theorem d553_l2_ok : checkDesubChildren certSigmaS10Tbl st_3389 (A0.setS 0 6) 2 F 2 d553_l2 = true := checkDesubChildren_cons_of d556_ok d553_l3_ok
private def d557 : DesubTree := (DG 3 1)
private theorem d557_ok : checkDesubTree certSigmaS10Tbl st_3389 ((A0.setS 0 6).setP 2 1) d557 = true := rfl
private def d553_l1 : List DesubTree := d557 :: d553_l2
private theorem d553_l1_ok : checkDesubChildren certSigmaS10Tbl st_3389 (A0.setS 0 6) 2 F 1 d553_l1 = true := checkDesubChildren_cons_of d557_ok d553_l2_ok
private def d558 : DesubTree := (DG 3 1)
private theorem d558_ok : checkDesubTree certSigmaS10Tbl st_3389 ((A0.setS 0 6).setP 2 0) d558 = true := rfl
private def d553_l0 : List DesubTree := d558 :: d553_l1
private theorem d553_l0_ok : checkDesubChildren certSigmaS10Tbl st_3389 (A0.setS 0 6) 2 F 0 d553_l0 = true := checkDesubChildren_cons_of d558_ok d553_l1_ok
private def d553 : DesubTree := BP 2 d553_l0
private theorem d553_ok : checkDesubTree certSigmaS10Tbl st_3389 (A0.setS 0 6) d553 = true := checkDesubTree_branchP_of rfl d553_l0_ok
private def d552_l6 : List DesubTree := d553 :: d552_tl
private theorem d552_l6_ok : checkDesubChildren certSigmaS10Tbl st_3389 A0 0 T 6 d552_l6 = true := checkDesubChildren_cons_of d553_ok d552_tl_ok
private def d559 : DesubTree := (DL 0)
private theorem d559_ok : checkDesubTree certSigmaS10Tbl st_3389 (A0.setS 0 5) d559 = true := rfl
private def d552_l5 : List DesubTree := d559 :: d552_l6
private theorem d552_l5_ok : checkDesubChildren certSigmaS10Tbl st_3389 A0 0 T 5 d552_l5 = true := checkDesubChildren_cons_of d559_ok d552_l6_ok
private def d560 : DesubTree := (DL 0)
private theorem d560_ok : checkDesubTree certSigmaS10Tbl st_3389 (A0.setS 0 4) d560 = true := rfl
private def d552_l4 : List DesubTree := d560 :: d552_l5
private theorem d552_l4_ok : checkDesubChildren certSigmaS10Tbl st_3389 A0 0 T 4 d552_l4 = true := checkDesubChildren_cons_of d560_ok d552_l5_ok
private def d561 : DesubTree := (DL 0)
private theorem d561_ok : checkDesubTree certSigmaS10Tbl st_3389 (A0.setS 0 3) d561 = true := rfl
private def d552_l3 : List DesubTree := d561 :: d552_l4
private theorem d552_l3_ok : checkDesubChildren certSigmaS10Tbl st_3389 A0 0 T 3 d552_l3 = true := checkDesubChildren_cons_of d561_ok d552_l4_ok
private def d562 : DesubTree := (DL 0)
private theorem d562_ok : checkDesubTree certSigmaS10Tbl st_3389 (A0.setS 0 2) d562 = true := rfl
private def d552_l2 : List DesubTree := d562 :: d552_l3
private theorem d552_l2_ok : checkDesubChildren certSigmaS10Tbl st_3389 A0 0 T 2 d552_l2 = true := checkDesubChildren_cons_of d562_ok d552_l3_ok
private def d563 : DesubTree := (DL 0)
private theorem d563_ok : checkDesubTree certSigmaS10Tbl st_3389 (A0.setS 0 1) d563 = true := rfl
private def d552_l1 : List DesubTree := d563 :: d552_l2
private theorem d552_l1_ok : checkDesubChildren certSigmaS10Tbl st_3389 A0 0 T 1 d552_l1 = true := checkDesubChildren_cons_of d563_ok d552_l2_ok
private def d564 : DesubTree := (DL 0)
private theorem d564_ok : checkDesubTree certSigmaS10Tbl st_3389 (A0.setS 0 0) d564 = true := rfl
private def d552_l0 : List DesubTree := d564 :: d552_l1
private theorem d552_l0_ok : checkDesubChildren certSigmaS10Tbl st_3389 A0 0 T 0 d552_l0 = true := checkDesubChildren_cons_of d564_ok d552_l1_ok
private def d552 : DesubTree := BS 0 d552_l0
private theorem d552_ok : checkDesubTree certSigmaS10Tbl st_3389 A0 d552 = true := checkDesubTree_branchS_of rfl d552_l0_ok
private theorem st_3389_ok : ∃ st mv, certSigmaS10Tbl.get 3389 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3389) (mv := MD d552) rfl (checkSigmaMove_desub_of rfl d552_ok)

private def st_3390 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d565_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d565_tl_ok : checkDesubChildren certSigmaS10Tbl st_3390 A0 0 T 7 d565_tl = true := rfl
private def d566_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d566_tl_ok : checkDesubChildren certSigmaS10Tbl st_3390 (A0.setS 0 6) 2 F 5 d566_tl = true := rfl
private def d567_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 726 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS10Tbl st_3390 ((A0.setS 0 6).setP 2 4) 1 T 0 d567_tl = true := rfl
private def d567 : DesubTree := BS 1 d567_tl
private theorem d567_ok : checkDesubTree certSigmaS10Tbl st_3390 ((A0.setS 0 6).setP 2 4) d567 = true := checkDesubTree_branchS_of rfl d567_tl_ok
private def d566_l4 : List DesubTree := d567 :: d566_tl
private theorem d566_l4_ok : checkDesubChildren certSigmaS10Tbl st_3390 (A0.setS 0 6) 2 F 4 d566_l4 = true := checkDesubChildren_cons_of d567_ok d566_tl_ok
private def d568 : DesubTree := (DG 3 1)
private theorem d568_ok : checkDesubTree certSigmaS10Tbl st_3390 ((A0.setS 0 6).setP 2 3) d568 = true := rfl
private def d566_l3 : List DesubTree := d568 :: d566_l4
private theorem d566_l3_ok : checkDesubChildren certSigmaS10Tbl st_3390 (A0.setS 0 6) 2 F 3 d566_l3 = true := checkDesubChildren_cons_of d568_ok d566_l4_ok
private def d569 : DesubTree := (DG 3 1)
private theorem d569_ok : checkDesubTree certSigmaS10Tbl st_3390 ((A0.setS 0 6).setP 2 2) d569 = true := rfl
private def d566_l2 : List DesubTree := d569 :: d566_l3
private theorem d566_l2_ok : checkDesubChildren certSigmaS10Tbl st_3390 (A0.setS 0 6) 2 F 2 d566_l2 = true := checkDesubChildren_cons_of d569_ok d566_l3_ok
private def d570 : DesubTree := (DG 3 1)
private theorem d570_ok : checkDesubTree certSigmaS10Tbl st_3390 ((A0.setS 0 6).setP 2 1) d570 = true := rfl
private def d566_l1 : List DesubTree := d570 :: d566_l2
private theorem d566_l1_ok : checkDesubChildren certSigmaS10Tbl st_3390 (A0.setS 0 6) 2 F 1 d566_l1 = true := checkDesubChildren_cons_of d570_ok d566_l2_ok
private def d571 : DesubTree := (DG 3 1)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl st_3390 ((A0.setS 0 6).setP 2 0) d571 = true := rfl
private def d566_l0 : List DesubTree := d571 :: d566_l1
private theorem d566_l0_ok : checkDesubChildren certSigmaS10Tbl st_3390 (A0.setS 0 6) 2 F 0 d566_l0 = true := checkDesubChildren_cons_of d571_ok d566_l1_ok
private def d566 : DesubTree := BP 2 d566_l0
private theorem d566_ok : checkDesubTree certSigmaS10Tbl st_3390 (A0.setS 0 6) d566 = true := checkDesubTree_branchP_of rfl d566_l0_ok
private def d565_l6 : List DesubTree := d566 :: d565_tl
private theorem d565_l6_ok : checkDesubChildren certSigmaS10Tbl st_3390 A0 0 T 6 d565_l6 = true := checkDesubChildren_cons_of d566_ok d565_tl_ok
private def d572 : DesubTree := (DL 0)
private theorem d572_ok : checkDesubTree certSigmaS10Tbl st_3390 (A0.setS 0 5) d572 = true := rfl
private def d565_l5 : List DesubTree := d572 :: d565_l6
private theorem d565_l5_ok : checkDesubChildren certSigmaS10Tbl st_3390 A0 0 T 5 d565_l5 = true := checkDesubChildren_cons_of d572_ok d565_l6_ok
private def d573 : DesubTree := (DL 0)
private theorem d573_ok : checkDesubTree certSigmaS10Tbl st_3390 (A0.setS 0 4) d573 = true := rfl
private def d565_l4 : List DesubTree := d573 :: d565_l5
private theorem d565_l4_ok : checkDesubChildren certSigmaS10Tbl st_3390 A0 0 T 4 d565_l4 = true := checkDesubChildren_cons_of d573_ok d565_l5_ok
private def d574 : DesubTree := (DL 0)
private theorem d574_ok : checkDesubTree certSigmaS10Tbl st_3390 (A0.setS 0 3) d574 = true := rfl
private def d565_l3 : List DesubTree := d574 :: d565_l4
private theorem d565_l3_ok : checkDesubChildren certSigmaS10Tbl st_3390 A0 0 T 3 d565_l3 = true := checkDesubChildren_cons_of d574_ok d565_l4_ok
private def d575 : DesubTree := (DL 0)
private theorem d575_ok : checkDesubTree certSigmaS10Tbl st_3390 (A0.setS 0 2) d575 = true := rfl
private def d565_l2 : List DesubTree := d575 :: d565_l3
private theorem d565_l2_ok : checkDesubChildren certSigmaS10Tbl st_3390 A0 0 T 2 d565_l2 = true := checkDesubChildren_cons_of d575_ok d565_l3_ok
private def d576 : DesubTree := (DL 0)
private theorem d576_ok : checkDesubTree certSigmaS10Tbl st_3390 (A0.setS 0 1) d576 = true := rfl
private def d565_l1 : List DesubTree := d576 :: d565_l2
private theorem d565_l1_ok : checkDesubChildren certSigmaS10Tbl st_3390 A0 0 T 1 d565_l1 = true := checkDesubChildren_cons_of d576_ok d565_l2_ok
private def d577 : DesubTree := (DL 0)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl st_3390 (A0.setS 0 0) d577 = true := rfl
private def d565_l0 : List DesubTree := d577 :: d565_l1
private theorem d565_l0_ok : checkDesubChildren certSigmaS10Tbl st_3390 A0 0 T 0 d565_l0 = true := checkDesubChildren_cons_of d577_ok d565_l1_ok
private def d565 : DesubTree := BS 0 d565_l0
private theorem d565_ok : checkDesubTree certSigmaS10Tbl st_3390 A0 d565 = true := checkDesubTree_branchS_of rfl d565_l0_ok
private theorem st_3390_ok : ∃ st mv, certSigmaS10Tbl.get 3390 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3390) (mv := MD d565) rfl (checkSigmaMove_desub_of rfl d565_ok)

private def st_3391 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d578_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d578_tl_ok : checkDesubChildren certSigmaS10Tbl st_3391 A0 0 T 7 d578_tl = true := rfl
private def d579_tl : List DesubTree := [(DG 2 1)]
private theorem d579_tl_ok : checkDesubChildren certSigmaS10Tbl st_3391 (A0.setS 0 6) 1 F 8 d579_tl = true := rfl
private def d580_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 779 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d580_tl_ok : checkDesubChildren certSigmaS10Tbl st_3391 ((A0.setS 0 6).setP 1 7) 2 T 0 d580_tl = true := rfl
private def d580 : DesubTree := BS 2 d580_tl
private theorem d580_ok : checkDesubTree certSigmaS10Tbl st_3391 ((A0.setS 0 6).setP 1 7) d580 = true := checkDesubTree_branchS_of rfl d580_tl_ok
private def d579_l7 : List DesubTree := d580 :: d579_tl
private theorem d579_l7_ok : checkDesubChildren certSigmaS10Tbl st_3391 (A0.setS 0 6) 1 F 7 d579_l7 = true := checkDesubChildren_cons_of d580_ok d579_tl_ok
private def d581 : DesubTree := (DG 2 1)
private theorem d581_ok : checkDesubTree certSigmaS10Tbl st_3391 ((A0.setS 0 6).setP 1 6) d581 = true := rfl
private def d579_l6 : List DesubTree := d581 :: d579_l7
private theorem d579_l6_ok : checkDesubChildren certSigmaS10Tbl st_3391 (A0.setS 0 6) 1 F 6 d579_l6 = true := checkDesubChildren_cons_of d581_ok d579_l7_ok
private def d582 : DesubTree := (DG 2 1)
private theorem d582_ok : checkDesubTree certSigmaS10Tbl st_3391 ((A0.setS 0 6).setP 1 5) d582 = true := rfl
private def d579_l5 : List DesubTree := d582 :: d579_l6
private theorem d579_l5_ok : checkDesubChildren certSigmaS10Tbl st_3391 (A0.setS 0 6) 1 F 5 d579_l5 = true := checkDesubChildren_cons_of d582_ok d579_l6_ok
private def d583 : DesubTree := (DG 2 1)
private theorem d583_ok : checkDesubTree certSigmaS10Tbl st_3391 ((A0.setS 0 6).setP 1 4) d583 = true := rfl
private def d579_l4 : List DesubTree := d583 :: d579_l5
private theorem d579_l4_ok : checkDesubChildren certSigmaS10Tbl st_3391 (A0.setS 0 6) 1 F 4 d579_l4 = true := checkDesubChildren_cons_of d583_ok d579_l5_ok
private def d584 : DesubTree := (DG 2 1)
private theorem d584_ok : checkDesubTree certSigmaS10Tbl st_3391 ((A0.setS 0 6).setP 1 3) d584 = true := rfl
private def d579_l3 : List DesubTree := d584 :: d579_l4
private theorem d579_l3_ok : checkDesubChildren certSigmaS10Tbl st_3391 (A0.setS 0 6) 1 F 3 d579_l3 = true := checkDesubChildren_cons_of d584_ok d579_l4_ok
private def d585 : DesubTree := (DG 2 1)
private theorem d585_ok : checkDesubTree certSigmaS10Tbl st_3391 ((A0.setS 0 6).setP 1 2) d585 = true := rfl
private def d579_l2 : List DesubTree := d585 :: d579_l3
private theorem d579_l2_ok : checkDesubChildren certSigmaS10Tbl st_3391 (A0.setS 0 6) 1 F 2 d579_l2 = true := checkDesubChildren_cons_of d585_ok d579_l3_ok
private def d586 : DesubTree := (DG 2 1)
private theorem d586_ok : checkDesubTree certSigmaS10Tbl st_3391 ((A0.setS 0 6).setP 1 1) d586 = true := rfl
private def d579_l1 : List DesubTree := d586 :: d579_l2
private theorem d579_l1_ok : checkDesubChildren certSigmaS10Tbl st_3391 (A0.setS 0 6) 1 F 1 d579_l1 = true := checkDesubChildren_cons_of d586_ok d579_l2_ok
private def d587 : DesubTree := (DG 2 1)
private theorem d587_ok : checkDesubTree certSigmaS10Tbl st_3391 ((A0.setS 0 6).setP 1 0) d587 = true := rfl
private def d579_l0 : List DesubTree := d587 :: d579_l1
private theorem d579_l0_ok : checkDesubChildren certSigmaS10Tbl st_3391 (A0.setS 0 6) 1 F 0 d579_l0 = true := checkDesubChildren_cons_of d587_ok d579_l1_ok
private def d579 : DesubTree := BP 1 d579_l0
private theorem d579_ok : checkDesubTree certSigmaS10Tbl st_3391 (A0.setS 0 6) d579 = true := checkDesubTree_branchP_of rfl d579_l0_ok
private def d578_l6 : List DesubTree := d579 :: d578_tl
private theorem d578_l6_ok : checkDesubChildren certSigmaS10Tbl st_3391 A0 0 T 6 d578_l6 = true := checkDesubChildren_cons_of d579_ok d578_tl_ok
private def d588 : DesubTree := (DL 0)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl st_3391 (A0.setS 0 5) d588 = true := rfl
private def d578_l5 : List DesubTree := d588 :: d578_l6
private theorem d578_l5_ok : checkDesubChildren certSigmaS10Tbl st_3391 A0 0 T 5 d578_l5 = true := checkDesubChildren_cons_of d588_ok d578_l6_ok
private def d589 : DesubTree := (DL 0)
private theorem d589_ok : checkDesubTree certSigmaS10Tbl st_3391 (A0.setS 0 4) d589 = true := rfl
private def d578_l4 : List DesubTree := d589 :: d578_l5
private theorem d578_l4_ok : checkDesubChildren certSigmaS10Tbl st_3391 A0 0 T 4 d578_l4 = true := checkDesubChildren_cons_of d589_ok d578_l5_ok
private def d590 : DesubTree := (DL 0)
private theorem d590_ok : checkDesubTree certSigmaS10Tbl st_3391 (A0.setS 0 3) d590 = true := rfl
private def d578_l3 : List DesubTree := d590 :: d578_l4
private theorem d578_l3_ok : checkDesubChildren certSigmaS10Tbl st_3391 A0 0 T 3 d578_l3 = true := checkDesubChildren_cons_of d590_ok d578_l4_ok
private def d591 : DesubTree := (DL 0)
private theorem d591_ok : checkDesubTree certSigmaS10Tbl st_3391 (A0.setS 0 2) d591 = true := rfl
private def d578_l2 : List DesubTree := d591 :: d578_l3
private theorem d578_l2_ok : checkDesubChildren certSigmaS10Tbl st_3391 A0 0 T 2 d578_l2 = true := checkDesubChildren_cons_of d591_ok d578_l3_ok
private def d592 : DesubTree := (DL 0)
private theorem d592_ok : checkDesubTree certSigmaS10Tbl st_3391 (A0.setS 0 1) d592 = true := rfl
private def d578_l1 : List DesubTree := d592 :: d578_l2
private theorem d578_l1_ok : checkDesubChildren certSigmaS10Tbl st_3391 A0 0 T 1 d578_l1 = true := checkDesubChildren_cons_of d592_ok d578_l2_ok
private def d593 : DesubTree := (DL 0)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl st_3391 (A0.setS 0 0) d593 = true := rfl
private def d578_l0 : List DesubTree := d593 :: d578_l1
private theorem d578_l0_ok : checkDesubChildren certSigmaS10Tbl st_3391 A0 0 T 0 d578_l0 = true := checkDesubChildren_cons_of d593_ok d578_l1_ok
private def d578 : DesubTree := BS 0 d578_l0
private theorem d578_ok : checkDesubTree certSigmaS10Tbl st_3391 A0 d578 = true := checkDesubTree_branchS_of rfl d578_l0_ok
private theorem st_3391_ok : ∃ st mv, certSigmaS10Tbl.get 3391 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3391) (mv := MD d578) rfl (checkSigmaMove_desub_of rfl d578_ok)

private def st_3392 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T])] 3)
private def d594_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 791 1 0 0 0 [4,5,7,6,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d594_tl_ok : checkDesubChildren certSigmaS10Tbl st_3392 A0 0 T 0 d594_tl = true := rfl
private def d594 : DesubTree := BS 0 d594_tl
private theorem d594_ok : checkDesubTree certSigmaS10Tbl st_3392 A0 d594 = true := checkDesubTree_branchS_of rfl d594_tl_ok
private theorem st_3392_ok : ∃ st mv, certSigmaS10Tbl.get 3392 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3392) (mv := MD d594) rfl (checkSigmaMove_desub_of rfl d594_ok)

private def st_3393 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T])] 3)
private def d595_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1490 1 0 0 0 [4,5,7,6,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d595_tl_ok : checkDesubChildren certSigmaS10Tbl st_3393 A0 0 T 0 d595_tl = true := rfl
private def d595 : DesubTree := BS 0 d595_tl
private theorem d595_ok : checkDesubTree certSigmaS10Tbl st_3393 A0 d595 = true := checkDesubTree_branchS_of rfl d595_tl_ok
private theorem st_3393_ok : ∃ st mv, certSigmaS10Tbl.get 3393 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3393) (mv := MD d595) rfl (checkSigmaMove_desub_of rfl d595_ok)

private def st_3394 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d596_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 788 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d596_tl_ok : checkDesubChildren certSigmaS10Tbl st_3394 A0 0 T 0 d596_tl = true := rfl
private def d596 : DesubTree := BS 0 d596_tl
private theorem d596_ok : checkDesubTree certSigmaS10Tbl st_3394 A0 d596 = true := checkDesubTree_branchS_of rfl d596_tl_ok
private theorem st_3394_ok : ∃ st mv, certSigmaS10Tbl.get 3394 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3394) (mv := MD d596) rfl (checkSigmaMove_desub_of rfl d596_ok)

private def st_3395 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d597_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1380 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d597_tl_ok : checkDesubChildren certSigmaS10Tbl st_3395 A0 0 T 0 d597_tl = true := rfl
private def d597 : DesubTree := BS 0 d597_tl
private theorem d597_ok : checkDesubTree certSigmaS10Tbl st_3395 A0 d597 = true := checkDesubTree_branchS_of rfl d597_tl_ok
private theorem st_3395_ok : ∃ st mv, certSigmaS10Tbl.get 3395 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3395) (mv := MD d597) rfl (checkSigmaMove_desub_of rfl d597_ok)

private def st_3396 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d598_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d598_tl_ok : checkDesubChildren certSigmaS10Tbl st_3396 A0 0 T 7 d598_tl = true := rfl
private def d599_tl : List DesubTree := [(DG 2 1)]
private theorem d599_tl_ok : checkDesubChildren certSigmaS10Tbl st_3396 (A0.setS 0 6) 1 F 8 d599_tl = true := rfl
private def d600_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3797 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d600_tl_ok : checkDesubChildren certSigmaS10Tbl st_3396 ((A0.setS 0 6).setP 1 7) 2 T 0 d600_tl = true := rfl
private def d600 : DesubTree := BS 2 d600_tl
private theorem d600_ok : checkDesubTree certSigmaS10Tbl st_3396 ((A0.setS 0 6).setP 1 7) d600 = true := checkDesubTree_branchS_of rfl d600_tl_ok
private def d599_l7 : List DesubTree := d600 :: d599_tl
private theorem d599_l7_ok : checkDesubChildren certSigmaS10Tbl st_3396 (A0.setS 0 6) 1 F 7 d599_l7 = true := checkDesubChildren_cons_of d600_ok d599_tl_ok
private def d601 : DesubTree := (DG 2 1)
private theorem d601_ok : checkDesubTree certSigmaS10Tbl st_3396 ((A0.setS 0 6).setP 1 6) d601 = true := rfl
private def d599_l6 : List DesubTree := d601 :: d599_l7
private theorem d599_l6_ok : checkDesubChildren certSigmaS10Tbl st_3396 (A0.setS 0 6) 1 F 6 d599_l6 = true := checkDesubChildren_cons_of d601_ok d599_l7_ok
private def d602 : DesubTree := (DG 2 1)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl st_3396 ((A0.setS 0 6).setP 1 5) d602 = true := rfl
private def d599_l5 : List DesubTree := d602 :: d599_l6
private theorem d599_l5_ok : checkDesubChildren certSigmaS10Tbl st_3396 (A0.setS 0 6) 1 F 5 d599_l5 = true := checkDesubChildren_cons_of d602_ok d599_l6_ok
private def d603 : DesubTree := (DG 2 1)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl st_3396 ((A0.setS 0 6).setP 1 4) d603 = true := rfl
private def d599_l4 : List DesubTree := d603 :: d599_l5
private theorem d599_l4_ok : checkDesubChildren certSigmaS10Tbl st_3396 (A0.setS 0 6) 1 F 4 d599_l4 = true := checkDesubChildren_cons_of d603_ok d599_l5_ok
private def d604 : DesubTree := (DG 2 1)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl st_3396 ((A0.setS 0 6).setP 1 3) d604 = true := rfl
private def d599_l3 : List DesubTree := d604 :: d599_l4
private theorem d599_l3_ok : checkDesubChildren certSigmaS10Tbl st_3396 (A0.setS 0 6) 1 F 3 d599_l3 = true := checkDesubChildren_cons_of d604_ok d599_l4_ok
private def d605 : DesubTree := (DG 2 1)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl st_3396 ((A0.setS 0 6).setP 1 2) d605 = true := rfl
private def d599_l2 : List DesubTree := d605 :: d599_l3
private theorem d599_l2_ok : checkDesubChildren certSigmaS10Tbl st_3396 (A0.setS 0 6) 1 F 2 d599_l2 = true := checkDesubChildren_cons_of d605_ok d599_l3_ok
private def d606 : DesubTree := (DG 2 1)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl st_3396 ((A0.setS 0 6).setP 1 1) d606 = true := rfl
private def d599_l1 : List DesubTree := d606 :: d599_l2
private theorem d599_l1_ok : checkDesubChildren certSigmaS10Tbl st_3396 (A0.setS 0 6) 1 F 1 d599_l1 = true := checkDesubChildren_cons_of d606_ok d599_l2_ok
private def d607 : DesubTree := (DG 2 1)
private theorem d607_ok : checkDesubTree certSigmaS10Tbl st_3396 ((A0.setS 0 6).setP 1 0) d607 = true := rfl
private def d599_l0 : List DesubTree := d607 :: d599_l1
private theorem d599_l0_ok : checkDesubChildren certSigmaS10Tbl st_3396 (A0.setS 0 6) 1 F 0 d599_l0 = true := checkDesubChildren_cons_of d607_ok d599_l1_ok
private def d599 : DesubTree := BP 1 d599_l0
private theorem d599_ok : checkDesubTree certSigmaS10Tbl st_3396 (A0.setS 0 6) d599 = true := checkDesubTree_branchP_of rfl d599_l0_ok
private def d598_l6 : List DesubTree := d599 :: d598_tl
private theorem d598_l6_ok : checkDesubChildren certSigmaS10Tbl st_3396 A0 0 T 6 d598_l6 = true := checkDesubChildren_cons_of d599_ok d598_tl_ok
private def d608 : DesubTree := (DL 0)
private theorem d608_ok : checkDesubTree certSigmaS10Tbl st_3396 (A0.setS 0 5) d608 = true := rfl
private def d598_l5 : List DesubTree := d608 :: d598_l6
private theorem d598_l5_ok : checkDesubChildren certSigmaS10Tbl st_3396 A0 0 T 5 d598_l5 = true := checkDesubChildren_cons_of d608_ok d598_l6_ok
private def d609 : DesubTree := (DL 0)
private theorem d609_ok : checkDesubTree certSigmaS10Tbl st_3396 (A0.setS 0 4) d609 = true := rfl
private def d598_l4 : List DesubTree := d609 :: d598_l5
private theorem d598_l4_ok : checkDesubChildren certSigmaS10Tbl st_3396 A0 0 T 4 d598_l4 = true := checkDesubChildren_cons_of d609_ok d598_l5_ok
private def d610 : DesubTree := (DL 0)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl st_3396 (A0.setS 0 3) d610 = true := rfl
private def d598_l3 : List DesubTree := d610 :: d598_l4
private theorem d598_l3_ok : checkDesubChildren certSigmaS10Tbl st_3396 A0 0 T 3 d598_l3 = true := checkDesubChildren_cons_of d610_ok d598_l4_ok
private def d611 : DesubTree := (DL 0)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl st_3396 (A0.setS 0 2) d611 = true := rfl
private def d598_l2 : List DesubTree := d611 :: d598_l3
private theorem d598_l2_ok : checkDesubChildren certSigmaS10Tbl st_3396 A0 0 T 2 d598_l2 = true := checkDesubChildren_cons_of d611_ok d598_l3_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl st_3396 (A0.setS 0 1) d612 = true := rfl
private def d598_l1 : List DesubTree := d612 :: d598_l2
private theorem d598_l1_ok : checkDesubChildren certSigmaS10Tbl st_3396 A0 0 T 1 d598_l1 = true := checkDesubChildren_cons_of d612_ok d598_l2_ok
private def d613 : DesubTree := (DL 0)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl st_3396 (A0.setS 0 0) d613 = true := rfl
private def d598_l0 : List DesubTree := d613 :: d598_l1
private theorem d598_l0_ok : checkDesubChildren certSigmaS10Tbl st_3396 A0 0 T 0 d598_l0 = true := checkDesubChildren_cons_of d613_ok d598_l1_ok
private def d598 : DesubTree := BS 0 d598_l0
private theorem d598_ok : checkDesubTree certSigmaS10Tbl st_3396 A0 d598 = true := checkDesubTree_branchS_of rfl d598_l0_ok
private theorem st_3396_ok : ∃ st mv, certSigmaS10Tbl.get 3396 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3396) (mv := MD d598) rfl (checkSigmaMove_desub_of rfl d598_ok)

private def st_3397 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d614_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3802 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d614_tl_ok : checkDesubChildren certSigmaS10Tbl st_3397 A0 0 T 0 d614_tl = true := rfl
private def d614 : DesubTree := BS 0 d614_tl
private theorem d614_ok : checkDesubTree certSigmaS10Tbl st_3397 A0 d614 = true := checkDesubTree_branchS_of rfl d614_tl_ok
private theorem st_3397_ok : ∃ st mv, certSigmaS10Tbl.get 3397 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3397) (mv := MD d614) rfl (checkSigmaMove_desub_of rfl d614_ok)

private def st_3398 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d615_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3781 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d615_tl_ok : checkDesubChildren certSigmaS10Tbl st_3398 A0 0 T 0 d615_tl = true := rfl
private def d615 : DesubTree := BS 0 d615_tl
private theorem d615_ok : checkDesubTree certSigmaS10Tbl st_3398 A0 d615 = true := checkDesubTree_branchS_of rfl d615_tl_ok
private theorem st_3398_ok : ∃ st mv, certSigmaS10Tbl.get 3398 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3398) (mv := MD d615) rfl (checkSigmaMove_desub_of rfl d615_ok)

private def st_3399 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d616_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3786 1 0 0 0 [4,5,7,6,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d616_tl_ok : checkDesubChildren certSigmaS10Tbl st_3399 A0 0 T 0 d616_tl = true := rfl
private def d616 : DesubTree := BS 0 d616_tl
private theorem d616_ok : checkDesubTree certSigmaS10Tbl st_3399 A0 d616 = true := checkDesubTree_branchS_of rfl d616_tl_ok
private theorem st_3399_ok : ∃ st mv, certSigmaS10Tbl.get 3399 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3399) (mv := MD d616) rfl (checkSigmaMove_desub_of rfl d616_ok)

private def st_3400 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d617_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d617_tl_ok : checkDesubChildren certSigmaS10Tbl st_3400 A0 0 T 7 d617_tl = true := rfl
private def d618_tl : List DesubTree := [(DG 2 1)]
private theorem d618_tl_ok : checkDesubChildren certSigmaS10Tbl st_3400 (A0.setS 0 6) 1 F 8 d618_tl = true := rfl
private def d619_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 711 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d619_tl_ok : checkDesubChildren certSigmaS10Tbl st_3400 ((A0.setS 0 6).setP 1 7) 2 T 0 d619_tl = true := rfl
private def d619 : DesubTree := BS 2 d619_tl
private theorem d619_ok : checkDesubTree certSigmaS10Tbl st_3400 ((A0.setS 0 6).setP 1 7) d619 = true := checkDesubTree_branchS_of rfl d619_tl_ok
private def d618_l7 : List DesubTree := d619 :: d618_tl
private theorem d618_l7_ok : checkDesubChildren certSigmaS10Tbl st_3400 (A0.setS 0 6) 1 F 7 d618_l7 = true := checkDesubChildren_cons_of d619_ok d618_tl_ok
private def d620 : DesubTree := (DG 2 1)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl st_3400 ((A0.setS 0 6).setP 1 6) d620 = true := rfl
private def d618_l6 : List DesubTree := d620 :: d618_l7
private theorem d618_l6_ok : checkDesubChildren certSigmaS10Tbl st_3400 (A0.setS 0 6) 1 F 6 d618_l6 = true := checkDesubChildren_cons_of d620_ok d618_l7_ok
private def d621 : DesubTree := (DG 2 1)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl st_3400 ((A0.setS 0 6).setP 1 5) d621 = true := rfl
private def d618_l5 : List DesubTree := d621 :: d618_l6
private theorem d618_l5_ok : checkDesubChildren certSigmaS10Tbl st_3400 (A0.setS 0 6) 1 F 5 d618_l5 = true := checkDesubChildren_cons_of d621_ok d618_l6_ok
private def d622 : DesubTree := (DG 2 1)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl st_3400 ((A0.setS 0 6).setP 1 4) d622 = true := rfl
private def d618_l4 : List DesubTree := d622 :: d618_l5
private theorem d618_l4_ok : checkDesubChildren certSigmaS10Tbl st_3400 (A0.setS 0 6) 1 F 4 d618_l4 = true := checkDesubChildren_cons_of d622_ok d618_l5_ok
private def d623 : DesubTree := (DG 2 1)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl st_3400 ((A0.setS 0 6).setP 1 3) d623 = true := rfl
private def d618_l3 : List DesubTree := d623 :: d618_l4
private theorem d618_l3_ok : checkDesubChildren certSigmaS10Tbl st_3400 (A0.setS 0 6) 1 F 3 d618_l3 = true := checkDesubChildren_cons_of d623_ok d618_l4_ok
private def d624 : DesubTree := (DG 2 1)
private theorem d624_ok : checkDesubTree certSigmaS10Tbl st_3400 ((A0.setS 0 6).setP 1 2) d624 = true := rfl
private def d618_l2 : List DesubTree := d624 :: d618_l3
private theorem d618_l2_ok : checkDesubChildren certSigmaS10Tbl st_3400 (A0.setS 0 6) 1 F 2 d618_l2 = true := checkDesubChildren_cons_of d624_ok d618_l3_ok
private def d625 : DesubTree := (DG 2 1)
private theorem d625_ok : checkDesubTree certSigmaS10Tbl st_3400 ((A0.setS 0 6).setP 1 1) d625 = true := rfl
private def d618_l1 : List DesubTree := d625 :: d618_l2
private theorem d618_l1_ok : checkDesubChildren certSigmaS10Tbl st_3400 (A0.setS 0 6) 1 F 1 d618_l1 = true := checkDesubChildren_cons_of d625_ok d618_l2_ok
private def d626 : DesubTree := (DG 2 1)
private theorem d626_ok : checkDesubTree certSigmaS10Tbl st_3400 ((A0.setS 0 6).setP 1 0) d626 = true := rfl
private def d618_l0 : List DesubTree := d626 :: d618_l1
private theorem d618_l0_ok : checkDesubChildren certSigmaS10Tbl st_3400 (A0.setS 0 6) 1 F 0 d618_l0 = true := checkDesubChildren_cons_of d626_ok d618_l1_ok
private def d618 : DesubTree := BP 1 d618_l0
private theorem d618_ok : checkDesubTree certSigmaS10Tbl st_3400 (A0.setS 0 6) d618 = true := checkDesubTree_branchP_of rfl d618_l0_ok
private def d617_l6 : List DesubTree := d618 :: d617_tl
private theorem d617_l6_ok : checkDesubChildren certSigmaS10Tbl st_3400 A0 0 T 6 d617_l6 = true := checkDesubChildren_cons_of d618_ok d617_tl_ok
private def d627 : DesubTree := (DL 0)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl st_3400 (A0.setS 0 5) d627 = true := rfl
private def d617_l5 : List DesubTree := d627 :: d617_l6
private theorem d617_l5_ok : checkDesubChildren certSigmaS10Tbl st_3400 A0 0 T 5 d617_l5 = true := checkDesubChildren_cons_of d627_ok d617_l6_ok
private def d628 : DesubTree := (DL 0)
private theorem d628_ok : checkDesubTree certSigmaS10Tbl st_3400 (A0.setS 0 4) d628 = true := rfl
private def d617_l4 : List DesubTree := d628 :: d617_l5
private theorem d617_l4_ok : checkDesubChildren certSigmaS10Tbl st_3400 A0 0 T 4 d617_l4 = true := checkDesubChildren_cons_of d628_ok d617_l5_ok
private def d629 : DesubTree := (DL 0)
private theorem d629_ok : checkDesubTree certSigmaS10Tbl st_3400 (A0.setS 0 3) d629 = true := rfl
private def d617_l3 : List DesubTree := d629 :: d617_l4
private theorem d617_l3_ok : checkDesubChildren certSigmaS10Tbl st_3400 A0 0 T 3 d617_l3 = true := checkDesubChildren_cons_of d629_ok d617_l4_ok
private def d630 : DesubTree := (DL 0)
private theorem d630_ok : checkDesubTree certSigmaS10Tbl st_3400 (A0.setS 0 2) d630 = true := rfl
private def d617_l2 : List DesubTree := d630 :: d617_l3
private theorem d617_l2_ok : checkDesubChildren certSigmaS10Tbl st_3400 A0 0 T 2 d617_l2 = true := checkDesubChildren_cons_of d630_ok d617_l3_ok
private def d631 : DesubTree := (DL 0)
private theorem d631_ok : checkDesubTree certSigmaS10Tbl st_3400 (A0.setS 0 1) d631 = true := rfl
private def d617_l1 : List DesubTree := d631 :: d617_l2
private theorem d617_l1_ok : checkDesubChildren certSigmaS10Tbl st_3400 A0 0 T 1 d617_l1 = true := checkDesubChildren_cons_of d631_ok d617_l2_ok
private def d632 : DesubTree := (DL 0)
private theorem d632_ok : checkDesubTree certSigmaS10Tbl st_3400 (A0.setS 0 0) d632 = true := rfl
private def d617_l0 : List DesubTree := d632 :: d617_l1
private theorem d617_l0_ok : checkDesubChildren certSigmaS10Tbl st_3400 A0 0 T 0 d617_l0 = true := checkDesubChildren_cons_of d632_ok d617_l1_ok
private def d617 : DesubTree := BS 0 d617_l0
private theorem d617_ok : checkDesubTree certSigmaS10Tbl st_3400 A0 d617 = true := checkDesubTree_branchS_of rfl d617_l0_ok
private theorem st_3400_ok : ∃ st mv, certSigmaS10Tbl.get 3400 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3400) (mv := MD d617) rfl (checkSigmaMove_desub_of rfl d617_ok)

private def st_3401 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d633_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 717 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d633_tl_ok : checkDesubChildren certSigmaS10Tbl st_3401 A0 0 T 0 d633_tl = true := rfl
private def d633 : DesubTree := BS 0 d633_tl
private theorem d633_ok : checkDesubTree certSigmaS10Tbl st_3401 A0 d633 = true := checkDesubTree_branchS_of rfl d633_tl_ok
private theorem st_3401_ok : ∃ st mv, certSigmaS10Tbl.get 3401 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3401) (mv := MD d633) rfl (checkSigmaMove_desub_of rfl d633_ok)

private def st_3402 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 3)
private def d634_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1372 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d634_tl_ok : checkDesubChildren certSigmaS10Tbl st_3402 A0 0 T 0 d634_tl = true := rfl
private def d634 : DesubTree := BS 0 d634_tl
private theorem d634_ok : checkDesubTree certSigmaS10Tbl st_3402 A0 d634 = true := checkDesubTree_branchS_of rfl d634_tl_ok
private theorem st_3402_ok : ∃ st mv, certSigmaS10Tbl.get 3402 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3402) (mv := MD d634) rfl (checkSigmaMove_desub_of rfl d634_ok)

private def st_3403 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d635_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3804 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d635_tl_ok : checkDesubChildren certSigmaS10Tbl st_3403 A0 0 T 0 d635_tl = true := rfl
private def d635 : DesubTree := BS 0 d635_tl
private theorem d635_ok : checkDesubTree certSigmaS10Tbl st_3403 A0 d635 = true := checkDesubTree_branchS_of rfl d635_tl_ok
private theorem st_3403_ok : ∃ st mv, certSigmaS10Tbl.get 3403 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3403) (mv := MD d635) rfl (checkSigmaMove_desub_of rfl d635_ok)

private def sl5 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3806 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3769 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 3404 sl5 = true := rfl

private def st_3406 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d636_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d636_tl_ok : checkDesubChildren certSigmaS10Tbl st_3406 A0 0 T 7 d636_tl = true := rfl
private def d637_tl : List DesubTree := [(DG 2 1)]
private theorem d637_tl_ok : checkDesubChildren certSigmaS10Tbl st_3406 (A0.setS 0 6) 1 F 8 d637_tl = true := rfl
private def d638_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 3739 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d638_tl_ok : checkDesubChildren certSigmaS10Tbl st_3406 ((A0.setS 0 6).setP 1 7) 2 T 0 d638_tl = true := rfl
private def d638 : DesubTree := BS 2 d638_tl
private theorem d638_ok : checkDesubTree certSigmaS10Tbl st_3406 ((A0.setS 0 6).setP 1 7) d638 = true := checkDesubTree_branchS_of rfl d638_tl_ok
private def d637_l7 : List DesubTree := d638 :: d637_tl
private theorem d637_l7_ok : checkDesubChildren certSigmaS10Tbl st_3406 (A0.setS 0 6) 1 F 7 d637_l7 = true := checkDesubChildren_cons_of d638_ok d637_tl_ok
private def d639 : DesubTree := (DG 2 1)
private theorem d639_ok : checkDesubTree certSigmaS10Tbl st_3406 ((A0.setS 0 6).setP 1 6) d639 = true := rfl
private def d637_l6 : List DesubTree := d639 :: d637_l7
private theorem d637_l6_ok : checkDesubChildren certSigmaS10Tbl st_3406 (A0.setS 0 6) 1 F 6 d637_l6 = true := checkDesubChildren_cons_of d639_ok d637_l7_ok
private def d640 : DesubTree := (DG 2 1)
private theorem d640_ok : checkDesubTree certSigmaS10Tbl st_3406 ((A0.setS 0 6).setP 1 5) d640 = true := rfl
private def d637_l5 : List DesubTree := d640 :: d637_l6
private theorem d637_l5_ok : checkDesubChildren certSigmaS10Tbl st_3406 (A0.setS 0 6) 1 F 5 d637_l5 = true := checkDesubChildren_cons_of d640_ok d637_l6_ok
private def d641 : DesubTree := (DG 2 1)
private theorem d641_ok : checkDesubTree certSigmaS10Tbl st_3406 ((A0.setS 0 6).setP 1 4) d641 = true := rfl
private def d637_l4 : List DesubTree := d641 :: d637_l5
private theorem d637_l4_ok : checkDesubChildren certSigmaS10Tbl st_3406 (A0.setS 0 6) 1 F 4 d637_l4 = true := checkDesubChildren_cons_of d641_ok d637_l5_ok
private def d642 : DesubTree := (DG 2 1)
private theorem d642_ok : checkDesubTree certSigmaS10Tbl st_3406 ((A0.setS 0 6).setP 1 3) d642 = true := rfl
private def d637_l3 : List DesubTree := d642 :: d637_l4
private theorem d637_l3_ok : checkDesubChildren certSigmaS10Tbl st_3406 (A0.setS 0 6) 1 F 3 d637_l3 = true := checkDesubChildren_cons_of d642_ok d637_l4_ok
private def d643 : DesubTree := (DG 2 1)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl st_3406 ((A0.setS 0 6).setP 1 2) d643 = true := rfl
private def d637_l2 : List DesubTree := d643 :: d637_l3
private theorem d637_l2_ok : checkDesubChildren certSigmaS10Tbl st_3406 (A0.setS 0 6) 1 F 2 d637_l2 = true := checkDesubChildren_cons_of d643_ok d637_l3_ok
private def d644 : DesubTree := (DG 2 1)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl st_3406 ((A0.setS 0 6).setP 1 1) d644 = true := rfl
private def d637_l1 : List DesubTree := d644 :: d637_l2
private theorem d637_l1_ok : checkDesubChildren certSigmaS10Tbl st_3406 (A0.setS 0 6) 1 F 1 d637_l1 = true := checkDesubChildren_cons_of d644_ok d637_l2_ok
private def d645 : DesubTree := (DG 2 1)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl st_3406 ((A0.setS 0 6).setP 1 0) d645 = true := rfl
private def d637_l0 : List DesubTree := d645 :: d637_l1
private theorem d637_l0_ok : checkDesubChildren certSigmaS10Tbl st_3406 (A0.setS 0 6) 1 F 0 d637_l0 = true := checkDesubChildren_cons_of d645_ok d637_l1_ok
private def d637 : DesubTree := BP 1 d637_l0
private theorem d637_ok : checkDesubTree certSigmaS10Tbl st_3406 (A0.setS 0 6) d637 = true := checkDesubTree_branchP_of rfl d637_l0_ok
private def d636_l6 : List DesubTree := d637 :: d636_tl
private theorem d636_l6_ok : checkDesubChildren certSigmaS10Tbl st_3406 A0 0 T 6 d636_l6 = true := checkDesubChildren_cons_of d637_ok d636_tl_ok
private def d646 : DesubTree := (DL 0)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl st_3406 (A0.setS 0 5) d646 = true := rfl
private def d636_l5 : List DesubTree := d646 :: d636_l6
private theorem d636_l5_ok : checkDesubChildren certSigmaS10Tbl st_3406 A0 0 T 5 d636_l5 = true := checkDesubChildren_cons_of d646_ok d636_l6_ok
private def d647 : DesubTree := (DL 0)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl st_3406 (A0.setS 0 4) d647 = true := rfl
private def d636_l4 : List DesubTree := d647 :: d636_l5
private theorem d636_l4_ok : checkDesubChildren certSigmaS10Tbl st_3406 A0 0 T 4 d636_l4 = true := checkDesubChildren_cons_of d647_ok d636_l5_ok
private def d648 : DesubTree := (DL 0)
private theorem d648_ok : checkDesubTree certSigmaS10Tbl st_3406 (A0.setS 0 3) d648 = true := rfl
private def d636_l3 : List DesubTree := d648 :: d636_l4
private theorem d636_l3_ok : checkDesubChildren certSigmaS10Tbl st_3406 A0 0 T 3 d636_l3 = true := checkDesubChildren_cons_of d648_ok d636_l4_ok
private def d649 : DesubTree := (DL 0)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl st_3406 (A0.setS 0 2) d649 = true := rfl
private def d636_l2 : List DesubTree := d649 :: d636_l3
private theorem d636_l2_ok : checkDesubChildren certSigmaS10Tbl st_3406 A0 0 T 2 d636_l2 = true := checkDesubChildren_cons_of d649_ok d636_l3_ok
private def d650 : DesubTree := (DL 0)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl st_3406 (A0.setS 0 1) d650 = true := rfl
private def d636_l1 : List DesubTree := d650 :: d636_l2
private theorem d636_l1_ok : checkDesubChildren certSigmaS10Tbl st_3406 A0 0 T 1 d636_l1 = true := checkDesubChildren_cons_of d650_ok d636_l2_ok
private def d651 : DesubTree := (DL 0)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl st_3406 (A0.setS 0 0) d651 = true := rfl
private def d636_l0 : List DesubTree := d651 :: d636_l1
private theorem d636_l0_ok : checkDesubChildren certSigmaS10Tbl st_3406 A0 0 T 0 d636_l0 = true := checkDesubChildren_cons_of d651_ok d636_l1_ok
private def d636 : DesubTree := BS 0 d636_l0
private theorem d636_ok : checkDesubTree certSigmaS10Tbl st_3406 A0 d636 = true := checkDesubTree_branchS_of rfl d636_l0_ok
private theorem st_3406_ok : ∃ st mv, certSigmaS10Tbl.get 3406 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3406) (mv := MD d636) rfl (checkSigmaMove_desub_of rfl d636_ok)

private def st_3407 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d652_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DN (SW 3780 1 0 0 0 [4,5,7,8,6,0,1,2,3])),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d652_tl_ok : checkDesubChildren certSigmaS10Tbl st_3407 A0 0 T 0 d652_tl = true := rfl
private def d652 : DesubTree := BS 0 d652_tl
private theorem d652_ok : checkDesubTree certSigmaS10Tbl st_3407 A0 d652 = true := checkDesubTree_branchS_of rfl d652_tl_ok
private theorem st_3407_ok : ∃ st mv, certSigmaS10Tbl.get 3407 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3407) (mv := MD d652) rfl (checkSigmaMove_desub_of rfl d652_ok)

private def st_3408 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d653_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3749 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d653_tl_ok : checkDesubChildren certSigmaS10Tbl st_3408 A0 0 T 0 d653_tl = true := rfl
private def d653 : DesubTree := BS 0 d653_tl
private theorem d653_ok : checkDesubTree certSigmaS10Tbl st_3408 A0 d653 = true := checkDesubTree_branchS_of rfl d653_tl_ok
private theorem st_3408_ok : ∃ st mv, certSigmaS10Tbl.get 3408 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3408) (mv := MD d653) rfl (checkSigmaMove_desub_of rfl d653_ok)

private def sl6 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2352 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 3409 sl6 = true := rfl

private def st_3410 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d654_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3734 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d654_tl_ok : checkDesubChildren certSigmaS10Tbl st_3410 A0 0 T 0 d654_tl = true := rfl
private def d654 : DesubTree := BS 0 d654_tl
private theorem d654_ok : checkDesubTree certSigmaS10Tbl st_3410 A0 d654 = true := checkDesubTree_branchS_of rfl d654_tl_ok
private theorem st_3410_ok : ∃ st mv, certSigmaS10Tbl.get 3410 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3410) (mv := MD d654) rfl (checkSigmaMove_desub_of rfl d654_ok)

private def sl7 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3754 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 3411 sl7 = true := rfl

private def st_3412 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 15)
private def d655_tl : List DesubTree := [(DR 0)]
private theorem d655_tl_ok : checkDesubChildren certSigmaS10Tbl st_3412 A0 0 F 8 d655_tl = true := rfl
private def d656_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d656_tl_ok : checkDesubChildren certSigmaS10Tbl st_3412 (A0.setP 0 7) 1 T 7 d656_tl = true := rfl
private def d657_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d657_tl_ok : checkDesubChildren certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 6) 3 F 5 d657_tl = true := rfl
private def d658_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d658_tl_ok : checkDesubChildren certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 7 d658_tl = true := rfl
private def d659_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 677 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]
private theorem d659_tl_ok : checkDesubChildren certSigmaS10Tbl st_3412 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 6) 1 F 0 d659_tl = true := rfl
private def d659 : DesubTree := BP 1 d659_tl
private theorem d659_ok : checkDesubTree certSigmaS10Tbl st_3412 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 6) d659 = true := checkDesubTree_branchP_of rfl d659_tl_ok
private def d658_l6 : List DesubTree := d659 :: d658_tl
private theorem d658_l6_ok : checkDesubChildren certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 6 d658_l6 = true := checkDesubChildren_cons_of d659_ok d658_tl_ok
private def d660 : DesubTree := (DG 1 0)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl st_3412 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 5) d660 = true := rfl
private def d658_l5 : List DesubTree := d660 :: d658_l6
private theorem d658_l5_ok : checkDesubChildren certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 5 d658_l5 = true := checkDesubChildren_cons_of d660_ok d658_l6_ok
private def d661 : DesubTree := (DG 1 0)
private theorem d661_ok : checkDesubTree certSigmaS10Tbl st_3412 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 4) d661 = true := rfl
private def d658_l4 : List DesubTree := d661 :: d658_l5
private theorem d658_l4_ok : checkDesubChildren certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 4 d658_l4 = true := checkDesubChildren_cons_of d661_ok d658_l5_ok
private def d662 : DesubTree := (DG 1 0)
private theorem d662_ok : checkDesubTree certSigmaS10Tbl st_3412 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 3) d662 = true := rfl
private def d658_l3 : List DesubTree := d662 :: d658_l4
private theorem d658_l3_ok : checkDesubChildren certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 3 d658_l3 = true := checkDesubChildren_cons_of d662_ok d658_l4_ok
private def d663 : DesubTree := (DG 1 0)
private theorem d663_ok : checkDesubTree certSigmaS10Tbl st_3412 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 2) d663 = true := rfl
private def d658_l2 : List DesubTree := d663 :: d658_l3
private theorem d658_l2_ok : checkDesubChildren certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 2 d658_l2 = true := checkDesubChildren_cons_of d663_ok d658_l3_ok
private def d664 : DesubTree := (DG 1 0)
private theorem d664_ok : checkDesubTree certSigmaS10Tbl st_3412 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 1) d664 = true := rfl
private def d658_l1 : List DesubTree := d664 :: d658_l2
private theorem d658_l1_ok : checkDesubChildren certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 1 d658_l1 = true := checkDesubChildren_cons_of d664_ok d658_l2_ok
private def d665 : DesubTree := (DG 1 0)
private theorem d665_ok : checkDesubTree certSigmaS10Tbl st_3412 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 0) d665 = true := rfl
private def d658_l0 : List DesubTree := d665 :: d658_l1
private theorem d658_l0_ok : checkDesubChildren certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 0 d658_l0 = true := checkDesubChildren_cons_of d665_ok d658_l1_ok
private def d658 : DesubTree := BS 2 d658_l0
private theorem d658_ok : checkDesubTree certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 4) d658 = true := checkDesubTree_branchS_of rfl d658_l0_ok
private def d657_l4 : List DesubTree := d658 :: d657_tl
private theorem d657_l4_ok : checkDesubChildren certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 6) 3 F 4 d657_l4 = true := checkDesubChildren_cons_of d658_ok d657_tl_ok
private def d666 : DesubTree := (DG 5 1)
private theorem d666_ok : checkDesubTree certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 3) d666 = true := rfl
private def d657_l3 : List DesubTree := d666 :: d657_l4
private theorem d657_l3_ok : checkDesubChildren certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 6) 3 F 3 d657_l3 = true := checkDesubChildren_cons_of d666_ok d657_l4_ok
private def d667 : DesubTree := (DG 5 1)
private theorem d667_ok : checkDesubTree certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 2) d667 = true := rfl
private def d657_l2 : List DesubTree := d667 :: d657_l3
private theorem d657_l2_ok : checkDesubChildren certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 6) 3 F 2 d657_l2 = true := checkDesubChildren_cons_of d667_ok d657_l3_ok
private def d668 : DesubTree := (DG 5 1)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 1) d668 = true := rfl
private def d657_l1 : List DesubTree := d668 :: d657_l2
private theorem d657_l1_ok : checkDesubChildren certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 6) 3 F 1 d657_l1 = true := checkDesubChildren_cons_of d668_ok d657_l2_ok
private def d669 : DesubTree := (DG 5 1)
private theorem d669_ok : checkDesubTree certSigmaS10Tbl st_3412 (((A0.setP 0 7).setS 1 6).setP 3 0) d669 = true := rfl
private def d657_l0 : List DesubTree := d669 :: d657_l1
private theorem d657_l0_ok : checkDesubChildren certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 6) 3 F 0 d657_l0 = true := checkDesubChildren_cons_of d669_ok d657_l1_ok
private def d657 : DesubTree := BP 3 d657_l0
private theorem d657_ok : checkDesubTree certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 6) d657 = true := checkDesubTree_branchP_of rfl d657_l0_ok
private def d656_l6 : List DesubTree := d657 :: d656_tl
private theorem d656_l6_ok : checkDesubChildren certSigmaS10Tbl st_3412 (A0.setP 0 7) 1 T 6 d656_l6 = true := checkDesubChildren_cons_of d657_ok d656_tl_ok
private def d670 : DesubTree := (DG 0 0)
private theorem d670_ok : checkDesubTree certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 5) d670 = true := rfl
private def d656_l5 : List DesubTree := d670 :: d656_l6
private theorem d656_l5_ok : checkDesubChildren certSigmaS10Tbl st_3412 (A0.setP 0 7) 1 T 5 d656_l5 = true := checkDesubChildren_cons_of d670_ok d656_l6_ok
private def d671 : DesubTree := (DG 0 0)
private theorem d671_ok : checkDesubTree certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 4) d671 = true := rfl
private def d656_l4 : List DesubTree := d671 :: d656_l5
private theorem d656_l4_ok : checkDesubChildren certSigmaS10Tbl st_3412 (A0.setP 0 7) 1 T 4 d656_l4 = true := checkDesubChildren_cons_of d671_ok d656_l5_ok
private def d672 : DesubTree := (DG 0 0)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 3) d672 = true := rfl
private def d656_l3 : List DesubTree := d672 :: d656_l4
private theorem d656_l3_ok : checkDesubChildren certSigmaS10Tbl st_3412 (A0.setP 0 7) 1 T 3 d656_l3 = true := checkDesubChildren_cons_of d672_ok d656_l4_ok
private def d673 : DesubTree := (DG 0 0)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 2) d673 = true := rfl
private def d656_l2 : List DesubTree := d673 :: d656_l3
private theorem d656_l2_ok : checkDesubChildren certSigmaS10Tbl st_3412 (A0.setP 0 7) 1 T 2 d656_l2 = true := checkDesubChildren_cons_of d673_ok d656_l3_ok
private def d674 : DesubTree := (DG 0 0)
private theorem d674_ok : checkDesubTree certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 1) d674 = true := rfl
private def d656_l1 : List DesubTree := d674 :: d656_l2
private theorem d656_l1_ok : checkDesubChildren certSigmaS10Tbl st_3412 (A0.setP 0 7) 1 T 1 d656_l1 = true := checkDesubChildren_cons_of d674_ok d656_l2_ok
private def d675 : DesubTree := (DG 0 0)
private theorem d675_ok : checkDesubTree certSigmaS10Tbl st_3412 ((A0.setP 0 7).setS 1 0) d675 = true := rfl
private def d656_l0 : List DesubTree := d675 :: d656_l1
private theorem d656_l0_ok : checkDesubChildren certSigmaS10Tbl st_3412 (A0.setP 0 7) 1 T 0 d656_l0 = true := checkDesubChildren_cons_of d675_ok d656_l1_ok
private def d656 : DesubTree := BS 1 d656_l0
private theorem d656_ok : checkDesubTree certSigmaS10Tbl st_3412 (A0.setP 0 7) d656 = true := checkDesubTree_branchS_of rfl d656_l0_ok
private def d655_l7 : List DesubTree := d656 :: d655_tl
private theorem d655_l7_ok : checkDesubChildren certSigmaS10Tbl st_3412 A0 0 F 7 d655_l7 = true := checkDesubChildren_cons_of d656_ok d655_tl_ok
private def d676 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d676_ok : checkDesubTree certSigmaS10Tbl st_3412 (A0.setP 0 6) d676 = true := rfl
private def d655_l6 : List DesubTree := d676 :: d655_l7
private theorem d655_l6_ok : checkDesubChildren certSigmaS10Tbl st_3412 A0 0 F 6 d655_l6 = true := checkDesubChildren_cons_of d676_ok d655_l7_ok
private def d677 : DesubTree := (DR 0)
private theorem d677_ok : checkDesubTree certSigmaS10Tbl st_3412 (A0.setP 0 5) d677 = true := rfl
private def d655_l5 : List DesubTree := d677 :: d655_l6
private theorem d655_l5_ok : checkDesubChildren certSigmaS10Tbl st_3412 A0 0 F 5 d655_l5 = true := checkDesubChildren_cons_of d677_ok d655_l6_ok
private def d678 : DesubTree := (DR 0)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl st_3412 (A0.setP 0 4) d678 = true := rfl
private def d655_l4 : List DesubTree := d678 :: d655_l5
private theorem d655_l4_ok : checkDesubChildren certSigmaS10Tbl st_3412 A0 0 F 4 d655_l4 = true := checkDesubChildren_cons_of d678_ok d655_l5_ok
private def d679 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0)])
private theorem d679_ok : checkDesubTree certSigmaS10Tbl st_3412 (A0.setP 0 3) d679 = true := rfl
private def d655_l3 : List DesubTree := d679 :: d655_l4
private theorem d655_l3_ok : checkDesubChildren certSigmaS10Tbl st_3412 A0 0 F 3 d655_l3 = true := checkDesubChildren_cons_of d679_ok d655_l4_ok
private def d680 : DesubTree := (DR 0)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl st_3412 (A0.setP 0 2) d680 = true := rfl
private def d655_l2 : List DesubTree := d680 :: d655_l3
private theorem d655_l2_ok : checkDesubChildren certSigmaS10Tbl st_3412 A0 0 F 2 d655_l2 = true := checkDesubChildren_cons_of d680_ok d655_l3_ok
private def d681 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d681_ok : checkDesubTree certSigmaS10Tbl st_3412 (A0.setP 0 1) d681 = true := rfl
private def d655_l1 : List DesubTree := d681 :: d655_l2
private theorem d655_l1_ok : checkDesubChildren certSigmaS10Tbl st_3412 A0 0 F 1 d655_l1 = true := checkDesubChildren_cons_of d681_ok d655_l2_ok
private def d682 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d682_ok : checkDesubTree certSigmaS10Tbl st_3412 (A0.setP 0 0) d682 = true := rfl
private def d655_l0 : List DesubTree := d682 :: d655_l1
private theorem d655_l0_ok : checkDesubChildren certSigmaS10Tbl st_3412 A0 0 F 0 d655_l0 = true := checkDesubChildren_cons_of d682_ok d655_l1_ok
private def d655 : DesubTree := BP 0 d655_l0
private theorem d655_ok : checkDesubTree certSigmaS10Tbl st_3412 A0 d655 = true := checkDesubTree_branchP_of rfl d655_l0_ok
private theorem st_3412_ok : ∃ st mv, certSigmaS10Tbl.get 3412 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3412) (mv := MD d655) rfl (checkSigmaMove_desub_of rfl d655_ok)

private def st_3413 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d683_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d683_tl_ok : checkDesubChildren certSigmaS10Tbl st_3413 A0 0 T 7 d683_tl = true := rfl
private def d684_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d684_tl_ok : checkDesubChildren certSigmaS10Tbl st_3413 (A0.setS 0 6) 1 F 5 d684_tl = true := rfl
private def d685_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1193 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d685_tl_ok : checkDesubChildren certSigmaS10Tbl st_3413 ((A0.setS 0 6).setP 1 4) 2 T 0 d685_tl = true := rfl
private def d685 : DesubTree := BS 2 d685_tl
private theorem d685_ok : checkDesubTree certSigmaS10Tbl st_3413 ((A0.setS 0 6).setP 1 4) d685 = true := checkDesubTree_branchS_of rfl d685_tl_ok
private def d684_l4 : List DesubTree := d685 :: d684_tl
private theorem d684_l4_ok : checkDesubChildren certSigmaS10Tbl st_3413 (A0.setS 0 6) 1 F 4 d684_l4 = true := checkDesubChildren_cons_of d685_ok d684_tl_ok
private def d686 : DesubTree := (DG 2 1)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl st_3413 ((A0.setS 0 6).setP 1 3) d686 = true := rfl
private def d684_l3 : List DesubTree := d686 :: d684_l4
private theorem d684_l3_ok : checkDesubChildren certSigmaS10Tbl st_3413 (A0.setS 0 6) 1 F 3 d684_l3 = true := checkDesubChildren_cons_of d686_ok d684_l4_ok
private def d687 : DesubTree := (DG 2 1)
private theorem d687_ok : checkDesubTree certSigmaS10Tbl st_3413 ((A0.setS 0 6).setP 1 2) d687 = true := rfl
private def d684_l2 : List DesubTree := d687 :: d684_l3
private theorem d684_l2_ok : checkDesubChildren certSigmaS10Tbl st_3413 (A0.setS 0 6) 1 F 2 d684_l2 = true := checkDesubChildren_cons_of d687_ok d684_l3_ok
private def d688 : DesubTree := (DG 2 1)
private theorem d688_ok : checkDesubTree certSigmaS10Tbl st_3413 ((A0.setS 0 6).setP 1 1) d688 = true := rfl
private def d684_l1 : List DesubTree := d688 :: d684_l2
private theorem d684_l1_ok : checkDesubChildren certSigmaS10Tbl st_3413 (A0.setS 0 6) 1 F 1 d684_l1 = true := checkDesubChildren_cons_of d688_ok d684_l2_ok
private def d689 : DesubTree := (DG 2 1)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl st_3413 ((A0.setS 0 6).setP 1 0) d689 = true := rfl
private def d684_l0 : List DesubTree := d689 :: d684_l1
private theorem d684_l0_ok : checkDesubChildren certSigmaS10Tbl st_3413 (A0.setS 0 6) 1 F 0 d684_l0 = true := checkDesubChildren_cons_of d689_ok d684_l1_ok
private def d684 : DesubTree := BP 1 d684_l0
private theorem d684_ok : checkDesubTree certSigmaS10Tbl st_3413 (A0.setS 0 6) d684 = true := checkDesubTree_branchP_of rfl d684_l0_ok
private def d683_l6 : List DesubTree := d684 :: d683_tl
private theorem d683_l6_ok : checkDesubChildren certSigmaS10Tbl st_3413 A0 0 T 6 d683_l6 = true := checkDesubChildren_cons_of d684_ok d683_tl_ok
private def d690 : DesubTree := (DL 0)
private theorem d690_ok : checkDesubTree certSigmaS10Tbl st_3413 (A0.setS 0 5) d690 = true := rfl
private def d683_l5 : List DesubTree := d690 :: d683_l6
private theorem d683_l5_ok : checkDesubChildren certSigmaS10Tbl st_3413 A0 0 T 5 d683_l5 = true := checkDesubChildren_cons_of d690_ok d683_l6_ok
private def d691 : DesubTree := (DL 0)
private theorem d691_ok : checkDesubTree certSigmaS10Tbl st_3413 (A0.setS 0 4) d691 = true := rfl
private def d683_l4 : List DesubTree := d691 :: d683_l5
private theorem d683_l4_ok : checkDesubChildren certSigmaS10Tbl st_3413 A0 0 T 4 d683_l4 = true := checkDesubChildren_cons_of d691_ok d683_l5_ok
private def d692 : DesubTree := (DL 0)
private theorem d692_ok : checkDesubTree certSigmaS10Tbl st_3413 (A0.setS 0 3) d692 = true := rfl
private def d683_l3 : List DesubTree := d692 :: d683_l4
private theorem d683_l3_ok : checkDesubChildren certSigmaS10Tbl st_3413 A0 0 T 3 d683_l3 = true := checkDesubChildren_cons_of d692_ok d683_l4_ok
private def d693 : DesubTree := (DL 0)
private theorem d693_ok : checkDesubTree certSigmaS10Tbl st_3413 (A0.setS 0 2) d693 = true := rfl
private def d683_l2 : List DesubTree := d693 :: d683_l3
private theorem d683_l2_ok : checkDesubChildren certSigmaS10Tbl st_3413 A0 0 T 2 d683_l2 = true := checkDesubChildren_cons_of d693_ok d683_l3_ok
private def d694 : DesubTree := (DL 0)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl st_3413 (A0.setS 0 1) d694 = true := rfl
private def d683_l1 : List DesubTree := d694 :: d683_l2
private theorem d683_l1_ok : checkDesubChildren certSigmaS10Tbl st_3413 A0 0 T 1 d683_l1 = true := checkDesubChildren_cons_of d694_ok d683_l2_ok
private def d695 : DesubTree := (DL 0)
private theorem d695_ok : checkDesubTree certSigmaS10Tbl st_3413 (A0.setS 0 0) d695 = true := rfl
private def d683_l0 : List DesubTree := d695 :: d683_l1
private theorem d683_l0_ok : checkDesubChildren certSigmaS10Tbl st_3413 A0 0 T 0 d683_l0 = true := checkDesubChildren_cons_of d695_ok d683_l1_ok
private def d683 : DesubTree := BS 0 d683_l0
private theorem d683_ok : checkDesubTree certSigmaS10Tbl st_3413 A0 d683 = true := checkDesubTree_branchS_of rfl d683_l0_ok
private theorem st_3413_ok : ∃ st mv, certSigmaS10Tbl.get 3413 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3413) (mv := MD d683) rfl (checkSigmaMove_desub_of rfl d683_ok)

private def st_3414 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d696_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d696_tl_ok : checkDesubChildren certSigmaS10Tbl st_3414 A0 0 T 7 d696_tl = true := rfl
private def d697_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d697_tl_ok : checkDesubChildren certSigmaS10Tbl st_3414 (A0.setS 0 6) 1 F 5 d697_tl = true := rfl
private def d698_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 802 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d698_tl_ok : checkDesubChildren certSigmaS10Tbl st_3414 ((A0.setS 0 6).setP 1 4) 2 T 0 d698_tl = true := rfl
private def d698 : DesubTree := BS 2 d698_tl
private theorem d698_ok : checkDesubTree certSigmaS10Tbl st_3414 ((A0.setS 0 6).setP 1 4) d698 = true := checkDesubTree_branchS_of rfl d698_tl_ok
private def d697_l4 : List DesubTree := d698 :: d697_tl
private theorem d697_l4_ok : checkDesubChildren certSigmaS10Tbl st_3414 (A0.setS 0 6) 1 F 4 d697_l4 = true := checkDesubChildren_cons_of d698_ok d697_tl_ok
private def d699 : DesubTree := (DG 2 1)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl st_3414 ((A0.setS 0 6).setP 1 3) d699 = true := rfl
private def d697_l3 : List DesubTree := d699 :: d697_l4
private theorem d697_l3_ok : checkDesubChildren certSigmaS10Tbl st_3414 (A0.setS 0 6) 1 F 3 d697_l3 = true := checkDesubChildren_cons_of d699_ok d697_l4_ok
private def d700 : DesubTree := (DG 2 1)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl st_3414 ((A0.setS 0 6).setP 1 2) d700 = true := rfl
private def d697_l2 : List DesubTree := d700 :: d697_l3
private theorem d697_l2_ok : checkDesubChildren certSigmaS10Tbl st_3414 (A0.setS 0 6) 1 F 2 d697_l2 = true := checkDesubChildren_cons_of d700_ok d697_l3_ok
private def d701 : DesubTree := (DG 2 1)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl st_3414 ((A0.setS 0 6).setP 1 1) d701 = true := rfl
private def d697_l1 : List DesubTree := d701 :: d697_l2
private theorem d697_l1_ok : checkDesubChildren certSigmaS10Tbl st_3414 (A0.setS 0 6) 1 F 1 d697_l1 = true := checkDesubChildren_cons_of d701_ok d697_l2_ok
private def d702 : DesubTree := (DG 2 1)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl st_3414 ((A0.setS 0 6).setP 1 0) d702 = true := rfl
private def d697_l0 : List DesubTree := d702 :: d697_l1
private theorem d697_l0_ok : checkDesubChildren certSigmaS10Tbl st_3414 (A0.setS 0 6) 1 F 0 d697_l0 = true := checkDesubChildren_cons_of d702_ok d697_l1_ok
private def d697 : DesubTree := BP 1 d697_l0
private theorem d697_ok : checkDesubTree certSigmaS10Tbl st_3414 (A0.setS 0 6) d697 = true := checkDesubTree_branchP_of rfl d697_l0_ok
private def d696_l6 : List DesubTree := d697 :: d696_tl
private theorem d696_l6_ok : checkDesubChildren certSigmaS10Tbl st_3414 A0 0 T 6 d696_l6 = true := checkDesubChildren_cons_of d697_ok d696_tl_ok
private def d703 : DesubTree := (DL 0)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl st_3414 (A0.setS 0 5) d703 = true := rfl
private def d696_l5 : List DesubTree := d703 :: d696_l6
private theorem d696_l5_ok : checkDesubChildren certSigmaS10Tbl st_3414 A0 0 T 5 d696_l5 = true := checkDesubChildren_cons_of d703_ok d696_l6_ok
private def d704 : DesubTree := (DL 0)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl st_3414 (A0.setS 0 4) d704 = true := rfl
private def d696_l4 : List DesubTree := d704 :: d696_l5
private theorem d696_l4_ok : checkDesubChildren certSigmaS10Tbl st_3414 A0 0 T 4 d696_l4 = true := checkDesubChildren_cons_of d704_ok d696_l5_ok
private def d705 : DesubTree := (DL 0)
private theorem d705_ok : checkDesubTree certSigmaS10Tbl st_3414 (A0.setS 0 3) d705 = true := rfl
private def d696_l3 : List DesubTree := d705 :: d696_l4
private theorem d696_l3_ok : checkDesubChildren certSigmaS10Tbl st_3414 A0 0 T 3 d696_l3 = true := checkDesubChildren_cons_of d705_ok d696_l4_ok
private def d706 : DesubTree := (DL 0)
private theorem d706_ok : checkDesubTree certSigmaS10Tbl st_3414 (A0.setS 0 2) d706 = true := rfl
private def d696_l2 : List DesubTree := d706 :: d696_l3
private theorem d696_l2_ok : checkDesubChildren certSigmaS10Tbl st_3414 A0 0 T 2 d696_l2 = true := checkDesubChildren_cons_of d706_ok d696_l3_ok
private def d707 : DesubTree := (DL 0)
private theorem d707_ok : checkDesubTree certSigmaS10Tbl st_3414 (A0.setS 0 1) d707 = true := rfl
private def d696_l1 : List DesubTree := d707 :: d696_l2
private theorem d696_l1_ok : checkDesubChildren certSigmaS10Tbl st_3414 A0 0 T 1 d696_l1 = true := checkDesubChildren_cons_of d707_ok d696_l2_ok
private def d708 : DesubTree := (DL 0)
private theorem d708_ok : checkDesubTree certSigmaS10Tbl st_3414 (A0.setS 0 0) d708 = true := rfl
private def d696_l0 : List DesubTree := d708 :: d696_l1
private theorem d696_l0_ok : checkDesubChildren certSigmaS10Tbl st_3414 A0 0 T 0 d696_l0 = true := checkDesubChildren_cons_of d708_ok d696_l1_ok
private def d696 : DesubTree := BS 0 d696_l0
private theorem d696_ok : checkDesubTree certSigmaS10Tbl st_3414 A0 d696 = true := checkDesubTree_branchS_of rfl d696_l0_ok
private theorem st_3414_ok : ∃ st mv, certSigmaS10Tbl.get 3414 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3414) (mv := MD d696) rfl (checkSigmaMove_desub_of rfl d696_ok)

private def st_3415 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d709_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d709_tl_ok : checkDesubChildren certSigmaS10Tbl st_3415 A0 0 T 7 d709_tl = true := rfl
private def d710_tl : List DesubTree := [(DG 2 1)]
private theorem d710_tl_ok : checkDesubChildren certSigmaS10Tbl st_3415 (A0.setS 0 6) 1 F 8 d710_tl = true := rfl
private def d711_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 713 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d711_tl_ok : checkDesubChildren certSigmaS10Tbl st_3415 ((A0.setS 0 6).setP 1 7) 2 T 0 d711_tl = true := rfl
private def d711 : DesubTree := BS 2 d711_tl
private theorem d711_ok : checkDesubTree certSigmaS10Tbl st_3415 ((A0.setS 0 6).setP 1 7) d711 = true := checkDesubTree_branchS_of rfl d711_tl_ok
private def d710_l7 : List DesubTree := d711 :: d710_tl
private theorem d710_l7_ok : checkDesubChildren certSigmaS10Tbl st_3415 (A0.setS 0 6) 1 F 7 d710_l7 = true := checkDesubChildren_cons_of d711_ok d710_tl_ok
private def d712 : DesubTree := (DG 2 1)
private theorem d712_ok : checkDesubTree certSigmaS10Tbl st_3415 ((A0.setS 0 6).setP 1 6) d712 = true := rfl
private def d710_l6 : List DesubTree := d712 :: d710_l7
private theorem d710_l6_ok : checkDesubChildren certSigmaS10Tbl st_3415 (A0.setS 0 6) 1 F 6 d710_l6 = true := checkDesubChildren_cons_of d712_ok d710_l7_ok
private def d713 : DesubTree := (DG 2 1)
private theorem d713_ok : checkDesubTree certSigmaS10Tbl st_3415 ((A0.setS 0 6).setP 1 5) d713 = true := rfl
private def d710_l5 : List DesubTree := d713 :: d710_l6
private theorem d710_l5_ok : checkDesubChildren certSigmaS10Tbl st_3415 (A0.setS 0 6) 1 F 5 d710_l5 = true := checkDesubChildren_cons_of d713_ok d710_l6_ok
private def d714 : DesubTree := (DG 2 1)
private theorem d714_ok : checkDesubTree certSigmaS10Tbl st_3415 ((A0.setS 0 6).setP 1 4) d714 = true := rfl
private def d710_l4 : List DesubTree := d714 :: d710_l5
private theorem d710_l4_ok : checkDesubChildren certSigmaS10Tbl st_3415 (A0.setS 0 6) 1 F 4 d710_l4 = true := checkDesubChildren_cons_of d714_ok d710_l5_ok
private def d715 : DesubTree := (DG 2 1)
private theorem d715_ok : checkDesubTree certSigmaS10Tbl st_3415 ((A0.setS 0 6).setP 1 3) d715 = true := rfl
private def d710_l3 : List DesubTree := d715 :: d710_l4
private theorem d710_l3_ok : checkDesubChildren certSigmaS10Tbl st_3415 (A0.setS 0 6) 1 F 3 d710_l3 = true := checkDesubChildren_cons_of d715_ok d710_l4_ok
private def d716 : DesubTree := (DG 2 1)
private theorem d716_ok : checkDesubTree certSigmaS10Tbl st_3415 ((A0.setS 0 6).setP 1 2) d716 = true := rfl
private def d710_l2 : List DesubTree := d716 :: d710_l3
private theorem d710_l2_ok : checkDesubChildren certSigmaS10Tbl st_3415 (A0.setS 0 6) 1 F 2 d710_l2 = true := checkDesubChildren_cons_of d716_ok d710_l3_ok
private def d717 : DesubTree := (DG 2 1)
private theorem d717_ok : checkDesubTree certSigmaS10Tbl st_3415 ((A0.setS 0 6).setP 1 1) d717 = true := rfl
private def d710_l1 : List DesubTree := d717 :: d710_l2
private theorem d710_l1_ok : checkDesubChildren certSigmaS10Tbl st_3415 (A0.setS 0 6) 1 F 1 d710_l1 = true := checkDesubChildren_cons_of d717_ok d710_l2_ok
private def d718 : DesubTree := (DG 2 1)
private theorem d718_ok : checkDesubTree certSigmaS10Tbl st_3415 ((A0.setS 0 6).setP 1 0) d718 = true := rfl
private def d710_l0 : List DesubTree := d718 :: d710_l1
private theorem d710_l0_ok : checkDesubChildren certSigmaS10Tbl st_3415 (A0.setS 0 6) 1 F 0 d710_l0 = true := checkDesubChildren_cons_of d718_ok d710_l1_ok
private def d710 : DesubTree := BP 1 d710_l0
private theorem d710_ok : checkDesubTree certSigmaS10Tbl st_3415 (A0.setS 0 6) d710 = true := checkDesubTree_branchP_of rfl d710_l0_ok
private def d709_l6 : List DesubTree := d710 :: d709_tl
private theorem d709_l6_ok : checkDesubChildren certSigmaS10Tbl st_3415 A0 0 T 6 d709_l6 = true := checkDesubChildren_cons_of d710_ok d709_tl_ok
private def d719 : DesubTree := (DL 0)
private theorem d719_ok : checkDesubTree certSigmaS10Tbl st_3415 (A0.setS 0 5) d719 = true := rfl
private def d709_l5 : List DesubTree := d719 :: d709_l6
private theorem d709_l5_ok : checkDesubChildren certSigmaS10Tbl st_3415 A0 0 T 5 d709_l5 = true := checkDesubChildren_cons_of d719_ok d709_l6_ok
private def d720 : DesubTree := (DL 0)
private theorem d720_ok : checkDesubTree certSigmaS10Tbl st_3415 (A0.setS 0 4) d720 = true := rfl
private def d709_l4 : List DesubTree := d720 :: d709_l5
private theorem d709_l4_ok : checkDesubChildren certSigmaS10Tbl st_3415 A0 0 T 4 d709_l4 = true := checkDesubChildren_cons_of d720_ok d709_l5_ok
private def d721 : DesubTree := (DL 0)
private theorem d721_ok : checkDesubTree certSigmaS10Tbl st_3415 (A0.setS 0 3) d721 = true := rfl
private def d709_l3 : List DesubTree := d721 :: d709_l4
private theorem d709_l3_ok : checkDesubChildren certSigmaS10Tbl st_3415 A0 0 T 3 d709_l3 = true := checkDesubChildren_cons_of d721_ok d709_l4_ok
private def d722 : DesubTree := (DL 0)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl st_3415 (A0.setS 0 2) d722 = true := rfl
private def d709_l2 : List DesubTree := d722 :: d709_l3
private theorem d709_l2_ok : checkDesubChildren certSigmaS10Tbl st_3415 A0 0 T 2 d709_l2 = true := checkDesubChildren_cons_of d722_ok d709_l3_ok
private def d723 : DesubTree := (DL 0)
private theorem d723_ok : checkDesubTree certSigmaS10Tbl st_3415 (A0.setS 0 1) d723 = true := rfl
private def d709_l1 : List DesubTree := d723 :: d709_l2
private theorem d709_l1_ok : checkDesubChildren certSigmaS10Tbl st_3415 A0 0 T 1 d709_l1 = true := checkDesubChildren_cons_of d723_ok d709_l2_ok
private def d724 : DesubTree := (DL 0)
private theorem d724_ok : checkDesubTree certSigmaS10Tbl st_3415 (A0.setS 0 0) d724 = true := rfl
private def d709_l0 : List DesubTree := d724 :: d709_l1
private theorem d709_l0_ok : checkDesubChildren certSigmaS10Tbl st_3415 A0 0 T 0 d709_l0 = true := checkDesubChildren_cons_of d724_ok d709_l1_ok
private def d709 : DesubTree := BS 0 d709_l0
private theorem d709_ok : checkDesubTree certSigmaS10Tbl st_3415 A0 d709 = true := checkDesubTree_branchS_of rfl d709_l0_ok
private theorem st_3415_ok : ∃ st mv, certSigmaS10Tbl.get 3415 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3415) (mv := MD d709) rfl (checkSigmaMove_desub_of rfl d709_ok)

private def st_3416 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d725_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 807 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d725_tl_ok : checkDesubChildren certSigmaS10Tbl st_3416 A0 0 T 0 d725_tl = true := rfl
private def d725 : DesubTree := BS 0 d725_tl
private theorem d725_ok : checkDesubTree certSigmaS10Tbl st_3416 A0 d725 = true := checkDesubTree_branchS_of rfl d725_tl_ok
private theorem st_3416_ok : ∃ st mv, certSigmaS10Tbl.get 3416 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3416) (mv := MD d725) rfl (checkSigmaMove_desub_of rfl d725_ok)

private def st_3417 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 3)
private def d726_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3774 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d726_tl_ok : checkDesubChildren certSigmaS10Tbl st_3417 A0 0 T 0 d726_tl = true := rfl
private def d726 : DesubTree := BS 0 d726_tl
private theorem d726_ok : checkDesubTree certSigmaS10Tbl st_3417 A0 d726 = true := checkDesubTree_branchS_of rfl d726_tl_ok
private theorem st_3417_ok : ∃ st mv, certSigmaS10Tbl.get 3417 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3417) (mv := MD d726) rfl (checkSigmaMove_desub_of rfl d726_ok)

private def st_3418 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d727_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3725 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d727_tl_ok : checkDesubChildren certSigmaS10Tbl st_3418 A0 0 T 0 d727_tl = true := rfl
private def d727 : DesubTree := BS 0 d727_tl
private theorem d727_ok : checkDesubTree certSigmaS10Tbl st_3418 A0 d727 = true := checkDesubTree_branchS_of rfl d727_tl_ok
private theorem st_3418_ok : ∃ st mv, certSigmaS10Tbl.get 3418 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3418) (mv := MD d727) rfl (checkSigmaMove_desub_of rfl d727_ok)

private def sl8 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3784 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 3419 sl8 = true := rfl

private def st_3420 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d728_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d728_tl_ok : checkDesubChildren certSigmaS10Tbl st_3420 A0 0 T 7 d728_tl = true := rfl
private def d729_tl : List DesubTree := [(DG 2 1)]
private theorem d729_tl_ok : checkDesubChildren certSigmaS10Tbl st_3420 (A0.setS 0 6) 1 F 8 d729_tl = true := rfl
private def d730_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3741 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d730_tl_ok : checkDesubChildren certSigmaS10Tbl st_3420 ((A0.setS 0 6).setP 1 7) 2 T 0 d730_tl = true := rfl
private def d730 : DesubTree := BS 2 d730_tl
private theorem d730_ok : checkDesubTree certSigmaS10Tbl st_3420 ((A0.setS 0 6).setP 1 7) d730 = true := checkDesubTree_branchS_of rfl d730_tl_ok
private def d729_l7 : List DesubTree := d730 :: d729_tl
private theorem d729_l7_ok : checkDesubChildren certSigmaS10Tbl st_3420 (A0.setS 0 6) 1 F 7 d729_l7 = true := checkDesubChildren_cons_of d730_ok d729_tl_ok
private def d731 : DesubTree := (DG 2 1)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl st_3420 ((A0.setS 0 6).setP 1 6) d731 = true := rfl
private def d729_l6 : List DesubTree := d731 :: d729_l7
private theorem d729_l6_ok : checkDesubChildren certSigmaS10Tbl st_3420 (A0.setS 0 6) 1 F 6 d729_l6 = true := checkDesubChildren_cons_of d731_ok d729_l7_ok
private def d732 : DesubTree := (DG 2 1)
private theorem d732_ok : checkDesubTree certSigmaS10Tbl st_3420 ((A0.setS 0 6).setP 1 5) d732 = true := rfl
private def d729_l5 : List DesubTree := d732 :: d729_l6
private theorem d729_l5_ok : checkDesubChildren certSigmaS10Tbl st_3420 (A0.setS 0 6) 1 F 5 d729_l5 = true := checkDesubChildren_cons_of d732_ok d729_l6_ok
private def d733 : DesubTree := (DG 2 1)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl st_3420 ((A0.setS 0 6).setP 1 4) d733 = true := rfl
private def d729_l4 : List DesubTree := d733 :: d729_l5
private theorem d729_l4_ok : checkDesubChildren certSigmaS10Tbl st_3420 (A0.setS 0 6) 1 F 4 d729_l4 = true := checkDesubChildren_cons_of d733_ok d729_l5_ok
private def d734 : DesubTree := (DG 2 1)
private theorem d734_ok : checkDesubTree certSigmaS10Tbl st_3420 ((A0.setS 0 6).setP 1 3) d734 = true := rfl
private def d729_l3 : List DesubTree := d734 :: d729_l4
private theorem d729_l3_ok : checkDesubChildren certSigmaS10Tbl st_3420 (A0.setS 0 6) 1 F 3 d729_l3 = true := checkDesubChildren_cons_of d734_ok d729_l4_ok
private def d735 : DesubTree := (DG 2 1)
private theorem d735_ok : checkDesubTree certSigmaS10Tbl st_3420 ((A0.setS 0 6).setP 1 2) d735 = true := rfl
private def d729_l2 : List DesubTree := d735 :: d729_l3
private theorem d729_l2_ok : checkDesubChildren certSigmaS10Tbl st_3420 (A0.setS 0 6) 1 F 2 d729_l2 = true := checkDesubChildren_cons_of d735_ok d729_l3_ok
private def d736 : DesubTree := (DG 2 1)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl st_3420 ((A0.setS 0 6).setP 1 1) d736 = true := rfl
private def d729_l1 : List DesubTree := d736 :: d729_l2
private theorem d729_l1_ok : checkDesubChildren certSigmaS10Tbl st_3420 (A0.setS 0 6) 1 F 1 d729_l1 = true := checkDesubChildren_cons_of d736_ok d729_l2_ok
private def d737 : DesubTree := (DG 2 1)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl st_3420 ((A0.setS 0 6).setP 1 0) d737 = true := rfl
private def d729_l0 : List DesubTree := d737 :: d729_l1
private theorem d729_l0_ok : checkDesubChildren certSigmaS10Tbl st_3420 (A0.setS 0 6) 1 F 0 d729_l0 = true := checkDesubChildren_cons_of d737_ok d729_l1_ok
private def d729 : DesubTree := BP 1 d729_l0
private theorem d729_ok : checkDesubTree certSigmaS10Tbl st_3420 (A0.setS 0 6) d729 = true := checkDesubTree_branchP_of rfl d729_l0_ok
private def d728_l6 : List DesubTree := d729 :: d728_tl
private theorem d728_l6_ok : checkDesubChildren certSigmaS10Tbl st_3420 A0 0 T 6 d728_l6 = true := checkDesubChildren_cons_of d729_ok d728_tl_ok
private def d738 : DesubTree := (DL 0)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl st_3420 (A0.setS 0 5) d738 = true := rfl
private def d728_l5 : List DesubTree := d738 :: d728_l6
private theorem d728_l5_ok : checkDesubChildren certSigmaS10Tbl st_3420 A0 0 T 5 d728_l5 = true := checkDesubChildren_cons_of d738_ok d728_l6_ok
private def d739 : DesubTree := (DL 0)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl st_3420 (A0.setS 0 4) d739 = true := rfl
private def d728_l4 : List DesubTree := d739 :: d728_l5
private theorem d728_l4_ok : checkDesubChildren certSigmaS10Tbl st_3420 A0 0 T 4 d728_l4 = true := checkDesubChildren_cons_of d739_ok d728_l5_ok
private def d740 : DesubTree := (DL 0)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl st_3420 (A0.setS 0 3) d740 = true := rfl
private def d728_l3 : List DesubTree := d740 :: d728_l4
private theorem d728_l3_ok : checkDesubChildren certSigmaS10Tbl st_3420 A0 0 T 3 d728_l3 = true := checkDesubChildren_cons_of d740_ok d728_l4_ok
private def d741 : DesubTree := (DL 0)
private theorem d741_ok : checkDesubTree certSigmaS10Tbl st_3420 (A0.setS 0 2) d741 = true := rfl
private def d728_l2 : List DesubTree := d741 :: d728_l3
private theorem d728_l2_ok : checkDesubChildren certSigmaS10Tbl st_3420 A0 0 T 2 d728_l2 = true := checkDesubChildren_cons_of d741_ok d728_l3_ok
private def d742 : DesubTree := (DL 0)
private theorem d742_ok : checkDesubTree certSigmaS10Tbl st_3420 (A0.setS 0 1) d742 = true := rfl
private def d728_l1 : List DesubTree := d742 :: d728_l2
private theorem d728_l1_ok : checkDesubChildren certSigmaS10Tbl st_3420 A0 0 T 1 d728_l1 = true := checkDesubChildren_cons_of d742_ok d728_l2_ok
private def d743 : DesubTree := (DL 0)
private theorem d743_ok : checkDesubTree certSigmaS10Tbl st_3420 (A0.setS 0 0) d743 = true := rfl
private def d728_l0 : List DesubTree := d743 :: d728_l1
private theorem d728_l0_ok : checkDesubChildren certSigmaS10Tbl st_3420 A0 0 T 0 d728_l0 = true := checkDesubChildren_cons_of d743_ok d728_l1_ok
private def d728 : DesubTree := BS 0 d728_l0
private theorem d728_ok : checkDesubTree certSigmaS10Tbl st_3420 A0 d728 = true := checkDesubTree_branchS_of rfl d728_l0_ok
private theorem st_3420_ok : ∃ st mv, certSigmaS10Tbl.get 3420 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3420) (mv := MD d728) rfl (checkSigmaMove_desub_of rfl d728_ok)

private def st_3421 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d744_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3776 1 0 0 0 [4,5,7,6,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d744_tl_ok : checkDesubChildren certSigmaS10Tbl st_3421 A0 0 T 0 d744_tl = true := rfl
private def d744 : DesubTree := BS 0 d744_tl
private theorem d744_ok : checkDesubTree certSigmaS10Tbl st_3421 A0 d744 = true := checkDesubTree_branchS_of rfl d744_tl_ok
private theorem st_3421_ok : ∃ st mv, certSigmaS10Tbl.get 3421 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3421) (mv := MD d744) rfl (checkSigmaMove_desub_of rfl d744_ok)

private def st_3422 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T])] 15)
private def d745_tl : List DesubTree := [(DR 0)]
private theorem d745_tl_ok : checkDesubChildren certSigmaS10Tbl st_3422 A0 0 F 8 d745_tl = true := rfl
private def d746_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d746_tl_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 7) 2 T 7 d746_tl = true := rfl
private def d747_tl : List DesubTree := [(DR 3)]
private theorem d747_tl_ok : checkDesubChildren certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 6) 1 F 8 d747_tl = true := rfl
private def d748_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d748_tl_ok : checkDesubChildren certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 7) 3 T 7 d748_tl = true := rfl
private def d749_tl : List DesubTree := [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DN (SW 675 2 3 0 1 [7,5,6,8,9,1,2,0,3,4])),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 7 0),(DR 5),(DR 5),(DG 7 0)]
private theorem d749_tl_ok : checkDesubChildren certSigmaS10Tbl st_3422 ((((A0.setP 0 7).setS 2 6).setP 1 7).setS 3 6) 2 F 0 d749_tl = true := rfl
private def d749 : DesubTree := BP 2 d749_tl
private theorem d749_ok : checkDesubTree certSigmaS10Tbl st_3422 ((((A0.setP 0 7).setS 2 6).setP 1 7).setS 3 6) d749 = true := checkDesubTree_branchP_of rfl d749_tl_ok
private def d748_l6 : List DesubTree := d749 :: d748_tl
private theorem d748_l6_ok : checkDesubChildren certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 7) 3 T 6 d748_l6 = true := checkDesubChildren_cons_of d749_ok d748_tl_ok
private def d750 : DesubTree := (DG 2 0)
private theorem d750_ok : checkDesubTree certSigmaS10Tbl st_3422 ((((A0.setP 0 7).setS 2 6).setP 1 7).setS 3 5) d750 = true := rfl
private def d748_l5 : List DesubTree := d750 :: d748_l6
private theorem d748_l5_ok : checkDesubChildren certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 7) 3 T 5 d748_l5 = true := checkDesubChildren_cons_of d750_ok d748_l6_ok
private def d751 : DesubTree := (DG 2 0)
private theorem d751_ok : checkDesubTree certSigmaS10Tbl st_3422 ((((A0.setP 0 7).setS 2 6).setP 1 7).setS 3 4) d751 = true := rfl
private def d748_l4 : List DesubTree := d751 :: d748_l5
private theorem d748_l4_ok : checkDesubChildren certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 7) 3 T 4 d748_l4 = true := checkDesubChildren_cons_of d751_ok d748_l5_ok
private def d752 : DesubTree := (DG 2 0)
private theorem d752_ok : checkDesubTree certSigmaS10Tbl st_3422 ((((A0.setP 0 7).setS 2 6).setP 1 7).setS 3 3) d752 = true := rfl
private def d748_l3 : List DesubTree := d752 :: d748_l4
private theorem d748_l3_ok : checkDesubChildren certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 7) 3 T 3 d748_l3 = true := checkDesubChildren_cons_of d752_ok d748_l4_ok
private def d753 : DesubTree := (DG 2 0)
private theorem d753_ok : checkDesubTree certSigmaS10Tbl st_3422 ((((A0.setP 0 7).setS 2 6).setP 1 7).setS 3 2) d753 = true := rfl
private def d748_l2 : List DesubTree := d753 :: d748_l3
private theorem d748_l2_ok : checkDesubChildren certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 7) 3 T 2 d748_l2 = true := checkDesubChildren_cons_of d753_ok d748_l3_ok
private def d754 : DesubTree := (DG 2 0)
private theorem d754_ok : checkDesubTree certSigmaS10Tbl st_3422 ((((A0.setP 0 7).setS 2 6).setP 1 7).setS 3 1) d754 = true := rfl
private def d748_l1 : List DesubTree := d754 :: d748_l2
private theorem d748_l1_ok : checkDesubChildren certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 7) 3 T 1 d748_l1 = true := checkDesubChildren_cons_of d754_ok d748_l2_ok
private def d755 : DesubTree := (DG 2 0)
private theorem d755_ok : checkDesubTree certSigmaS10Tbl st_3422 ((((A0.setP 0 7).setS 2 6).setP 1 7).setS 3 0) d755 = true := rfl
private def d748_l0 : List DesubTree := d755 :: d748_l1
private theorem d748_l0_ok : checkDesubChildren certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 7) 3 T 0 d748_l0 = true := checkDesubChildren_cons_of d755_ok d748_l1_ok
private def d748 : DesubTree := BS 3 d748_l0
private theorem d748_ok : checkDesubTree certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 7) d748 = true := checkDesubTree_branchS_of rfl d748_l0_ok
private def d747_l7 : List DesubTree := d748 :: d747_tl
private theorem d747_l7_ok : checkDesubChildren certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 6) 1 F 7 d747_l7 = true := checkDesubChildren_cons_of d748_ok d747_tl_ok
private def d756 : DesubTree := (DG 3 0)
private theorem d756_ok : checkDesubTree certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 6) d756 = true := rfl
private def d747_l6 : List DesubTree := d756 :: d747_l7
private theorem d747_l6_ok : checkDesubChildren certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 6) 1 F 6 d747_l6 = true := checkDesubChildren_cons_of d756_ok d747_l7_ok
private def d757 : DesubTree := (DR 3)
private theorem d757_ok : checkDesubTree certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 5) d757 = true := rfl
private def d747_l5 : List DesubTree := d757 :: d747_l6
private theorem d747_l5_ok : checkDesubChildren certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 6) 1 F 5 d747_l5 = true := checkDesubChildren_cons_of d757_ok d747_l6_ok
private def d758 : DesubTree := (DR 3)
private theorem d758_ok : checkDesubTree certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 4) d758 = true := rfl
private def d747_l4 : List DesubTree := d758 :: d747_l5
private theorem d747_l4_ok : checkDesubChildren certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 6) 1 F 4 d747_l4 = true := checkDesubChildren_cons_of d758_ok d747_l5_ok
private def d759 : DesubTree := (DG 3 0)
private theorem d759_ok : checkDesubTree certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 3) d759 = true := rfl
private def d747_l3 : List DesubTree := d759 :: d747_l4
private theorem d747_l3_ok : checkDesubChildren certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 6) 1 F 3 d747_l3 = true := checkDesubChildren_cons_of d759_ok d747_l4_ok
private def d760 : DesubTree := (DR 3)
private theorem d760_ok : checkDesubTree certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 2) d760 = true := rfl
private def d747_l2 : List DesubTree := d760 :: d747_l3
private theorem d747_l2_ok : checkDesubChildren certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 6) 1 F 2 d747_l2 = true := checkDesubChildren_cons_of d760_ok d747_l3_ok
private def d761 : DesubTree := (DG 3 0)
private theorem d761_ok : checkDesubTree certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 1) d761 = true := rfl
private def d747_l1 : List DesubTree := d761 :: d747_l2
private theorem d747_l1_ok : checkDesubChildren certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 6) 1 F 1 d747_l1 = true := checkDesubChildren_cons_of d761_ok d747_l2_ok
private def d762 : DesubTree := (DG 3 0)
private theorem d762_ok : checkDesubTree certSigmaS10Tbl st_3422 (((A0.setP 0 7).setS 2 6).setP 1 0) d762 = true := rfl
private def d747_l0 : List DesubTree := d762 :: d747_l1
private theorem d747_l0_ok : checkDesubChildren certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 6) 1 F 0 d747_l0 = true := checkDesubChildren_cons_of d762_ok d747_l1_ok
private def d747 : DesubTree := BP 1 d747_l0
private theorem d747_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 6) d747 = true := checkDesubTree_branchP_of rfl d747_l0_ok
private def d746_l6 : List DesubTree := d747 :: d746_tl
private theorem d746_l6_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 7) 2 T 6 d746_l6 = true := checkDesubChildren_cons_of d747_ok d746_tl_ok
private def d763 : DesubTree := (DG 1 0)
private theorem d763_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 5) d763 = true := rfl
private def d746_l5 : List DesubTree := d763 :: d746_l6
private theorem d746_l5_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 7) 2 T 5 d746_l5 = true := checkDesubChildren_cons_of d763_ok d746_l6_ok
private def d764 : DesubTree := (DG 1 0)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 4) d764 = true := rfl
private def d746_l4 : List DesubTree := d764 :: d746_l5
private theorem d746_l4_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 7) 2 T 4 d746_l4 = true := checkDesubChildren_cons_of d764_ok d746_l5_ok
private def d765 : DesubTree := (DG 1 0)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 3) d765 = true := rfl
private def d746_l3 : List DesubTree := d765 :: d746_l4
private theorem d746_l3_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 7) 2 T 3 d746_l3 = true := checkDesubChildren_cons_of d765_ok d746_l4_ok
private def d766 : DesubTree := (DG 1 0)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 2) d766 = true := rfl
private def d746_l2 : List DesubTree := d766 :: d746_l3
private theorem d746_l2_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 7) 2 T 2 d746_l2 = true := checkDesubChildren_cons_of d766_ok d746_l3_ok
private def d767 : DesubTree := (DG 1 0)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 1) d767 = true := rfl
private def d746_l1 : List DesubTree := d767 :: d746_l2
private theorem d746_l1_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 7) 2 T 1 d746_l1 = true := checkDesubChildren_cons_of d767_ok d746_l2_ok
private def d768 : DesubTree := (DG 1 0)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 7).setS 2 0) d768 = true := rfl
private def d746_l0 : List DesubTree := d768 :: d746_l1
private theorem d746_l0_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 7) 2 T 0 d746_l0 = true := checkDesubChildren_cons_of d768_ok d746_l1_ok
private def d746 : DesubTree := BS 2 d746_l0
private theorem d746_ok : checkDesubTree certSigmaS10Tbl st_3422 (A0.setP 0 7) d746 = true := checkDesubTree_branchS_of rfl d746_l0_ok
private def d745_l7 : List DesubTree := d746 :: d745_tl
private theorem d745_l7_ok : checkDesubChildren certSigmaS10Tbl st_3422 A0 0 F 7 d745_l7 = true := checkDesubChildren_cons_of d746_ok d745_tl_ok
private def d769 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 3 0),(DG 3 0),(DR 3),(DG 3 0),(DR 3),(DR 3),(BS 3 [(DG 2 0),(DG 2 0),(BP 2 [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(DG 7 0),(DG 7 0),(DR 5),(DR 5),(DG 7 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d769_ok : checkDesubTree certSigmaS10Tbl st_3422 (A0.setP 0 6) d769 = true := rfl
private def d745_l6 : List DesubTree := d769 :: d745_l7
private theorem d745_l6_ok : checkDesubChildren certSigmaS10Tbl st_3422 A0 0 F 6 d745_l6 = true := checkDesubChildren_cons_of d769_ok d745_l7_ok
private def d770 : DesubTree := (DR 0)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl st_3422 (A0.setP 0 5) d770 = true := rfl
private def d745_l5 : List DesubTree := d770 :: d745_l6
private theorem d745_l5_ok : checkDesubChildren certSigmaS10Tbl st_3422 A0 0 F 5 d745_l5 = true := checkDesubChildren_cons_of d770_ok d745_l6_ok
private def d771 : DesubTree := (DR 0)
private theorem d771_ok : checkDesubTree certSigmaS10Tbl st_3422 (A0.setP 0 4) d771 = true := rfl
private def d745_l4 : List DesubTree := d771 :: d745_l5
private theorem d745_l4_ok : checkDesubChildren certSigmaS10Tbl st_3422 A0 0 F 4 d745_l4 = true := checkDesubChildren_cons_of d771_ok d745_l5_ok
private def d772 : DesubTree := (BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 3 0),(DG 3 0),(DR 3),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(DG 7 0),(DG 7 0),(DR 5),(DR 5),(DG 7 0)]),(DG 2 0)]),(DR 3),(DR 3),(DG 3 0),(DG 3 0),(DR 3)]),(DG 1 0)])
private theorem d772_ok : checkDesubTree certSigmaS10Tbl st_3422 (A0.setP 0 3) d772 = true := rfl
private def d745_l3 : List DesubTree := d772 :: d745_l4
private theorem d745_l3_ok : checkDesubChildren certSigmaS10Tbl st_3422 A0 0 F 3 d745_l3 = true := checkDesubChildren_cons_of d772_ok d745_l4_ok
private def d773 : DesubTree := (DR 0)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl st_3422 (A0.setP 0 2) d773 = true := rfl
private def d745_l2 : List DesubTree := d773 :: d745_l3
private theorem d745_l2_ok : checkDesubChildren certSigmaS10Tbl st_3422 A0 0 F 2 d745_l2 = true := checkDesubChildren_cons_of d773_ok d745_l3_ok
private def d774_tl : List DesubTree := [(DG 1 0),(BP 1 [(DG 3 0),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(DG 7 0),(DG 7 0),(DR 5),(DR 5),(DG 7 0)]),(DG 2 0),(BP 2 [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(DG 7 0),(DG 7 0),(DR 5),(DR 5),(DG 7 0)])]),(DR 3),(DG 3 0),(DR 3),(DR 3),(DG 3 0),(DG 3 0),(DR 3)])]
private theorem d774_tl_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 1) 2 T 9 d774_tl = true := rfl
private def d775 : DesubTree := (BP 1 [(DG 3 0),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(DG 7 0),(DG 7 0),(DR 5),(DR 5),(DG 7 0)]),(DG 2 0),(BP 2 [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(DG 7 0),(DG 7 0),(DR 5),(DR 5),(DG 7 0)])]),(DR 3),(DG 3 0),(DR 3),(DR 3),(DG 3 0),(DG 3 0),(DR 3)])
private theorem d775_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 1).setS 2 8) d775 = true := rfl
private def d774_l8 : List DesubTree := d775 :: d774_tl
private theorem d774_l8_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 1) 2 T 8 d774_l8 = true := checkDesubChildren_cons_of d775_ok d774_tl_ok
private def d776 : DesubTree := (DG 1 0)
private theorem d776_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 1).setS 2 7) d776 = true := rfl
private def d774_l7 : List DesubTree := d776 :: d774_l8
private theorem d774_l7_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 1) 2 T 7 d774_l7 = true := checkDesubChildren_cons_of d776_ok d774_l8_ok
private def d777 : DesubTree := (DG 1 0)
private theorem d777_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 1).setS 2 6) d777 = true := rfl
private def d774_l6 : List DesubTree := d777 :: d774_l7
private theorem d774_l6_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 1) 2 T 6 d774_l6 = true := checkDesubChildren_cons_of d777_ok d774_l7_ok
private def d778 : DesubTree := (DG 1 0)
private theorem d778_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 1).setS 2 5) d778 = true := rfl
private def d774_l5 : List DesubTree := d778 :: d774_l6
private theorem d774_l5_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 1) 2 T 5 d774_l5 = true := checkDesubChildren_cons_of d778_ok d774_l6_ok
private def d779 : DesubTree := (DG 1 0)
private theorem d779_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 1).setS 2 4) d779 = true := rfl
private def d774_l4 : List DesubTree := d779 :: d774_l5
private theorem d774_l4_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 1) 2 T 4 d774_l4 = true := checkDesubChildren_cons_of d779_ok d774_l5_ok
private def d780 : DesubTree := (DG 1 0)
private theorem d780_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 1).setS 2 3) d780 = true := rfl
private def d774_l3 : List DesubTree := d780 :: d774_l4
private theorem d774_l3_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 1) 2 T 3 d774_l3 = true := checkDesubChildren_cons_of d780_ok d774_l4_ok
private def d781 : DesubTree := (DG 1 0)
private theorem d781_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 1).setS 2 2) d781 = true := rfl
private def d774_l2 : List DesubTree := d781 :: d774_l3
private theorem d774_l2_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 1) 2 T 2 d774_l2 = true := checkDesubChildren_cons_of d781_ok d774_l3_ok
private def d782 : DesubTree := (DG 1 0)
private theorem d782_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 1).setS 2 1) d782 = true := rfl
private def d774_l1 : List DesubTree := d782 :: d774_l2
private theorem d774_l1_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 1) 2 T 1 d774_l1 = true := checkDesubChildren_cons_of d782_ok d774_l2_ok
private def d783 : DesubTree := (DG 1 0)
private theorem d783_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 1).setS 2 0) d783 = true := rfl
private def d774_l0 : List DesubTree := d783 :: d774_l1
private theorem d774_l0_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 1) 2 T 0 d774_l0 = true := checkDesubChildren_cons_of d783_ok d774_l1_ok
private def d774 : DesubTree := BS 2 d774_l0
private theorem d774_ok : checkDesubTree certSigmaS10Tbl st_3422 (A0.setP 0 1) d774 = true := checkDesubTree_branchS_of rfl d774_l0_ok
private def d745_l1 : List DesubTree := d774 :: d745_l2
private theorem d745_l1_ok : checkDesubChildren certSigmaS10Tbl st_3422 A0 0 F 1 d745_l1 = true := checkDesubChildren_cons_of d774_ok d745_l2_ok
private def d784_tl : List DesubTree := [(DG 1 0),(BP 1 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(DG 7 0),(DG 7 0),(DR 5),(DR 5),(DG 7 0)]),(DG 2 0),(BP 2 [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(DG 7 0),(DG 7 0),(DR 5),(DR 5),(DG 7 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 0),(DR 3),(DG 3 0),(DR 3),(DR 3),(DG 3 0),(DG 3 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d784_tl_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 0) 2 T 4 d784_tl = true := rfl
private def d785 : DesubTree := (BP 1 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(DG 7 0),(DG 7 0),(DR 5),(DR 5),(DG 7 0)]),(DG 2 0),(BP 2 [(DR 5),(DR 5),(DG 7 0),(DG 7 0),(DG 7 0),(DG 7 0),(DR 5),(DR 5),(DG 7 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 0),(DR 3),(DG 3 0),(DR 3),(DR 3),(DG 3 0),(DG 3 0),(DR 3)])
private theorem d785_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 0).setS 2 3) d785 = true := rfl
private def d784_l3 : List DesubTree := d785 :: d784_tl
private theorem d784_l3_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 0) 2 T 3 d784_l3 = true := checkDesubChildren_cons_of d785_ok d784_tl_ok
private def d786 : DesubTree := (DG 1 0)
private theorem d786_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 0).setS 2 2) d786 = true := rfl
private def d784_l2 : List DesubTree := d786 :: d784_l3
private theorem d784_l2_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 0) 2 T 2 d784_l2 = true := checkDesubChildren_cons_of d786_ok d784_l3_ok
private def d787 : DesubTree := (DG 1 0)
private theorem d787_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 0).setS 2 1) d787 = true := rfl
private def d784_l1 : List DesubTree := d787 :: d784_l2
private theorem d784_l1_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 0) 2 T 1 d784_l1 = true := checkDesubChildren_cons_of d787_ok d784_l2_ok
private def d788 : DesubTree := (DG 1 0)
private theorem d788_ok : checkDesubTree certSigmaS10Tbl st_3422 ((A0.setP 0 0).setS 2 0) d788 = true := rfl
private def d784_l0 : List DesubTree := d788 :: d784_l1
private theorem d784_l0_ok : checkDesubChildren certSigmaS10Tbl st_3422 (A0.setP 0 0) 2 T 0 d784_l0 = true := checkDesubChildren_cons_of d788_ok d784_l1_ok
private def d784 : DesubTree := BS 2 d784_l0
private theorem d784_ok : checkDesubTree certSigmaS10Tbl st_3422 (A0.setP 0 0) d784 = true := checkDesubTree_branchS_of rfl d784_l0_ok
private def d745_l0 : List DesubTree := d784 :: d745_l1
private theorem d745_l0_ok : checkDesubChildren certSigmaS10Tbl st_3422 A0 0 F 0 d745_l0 = true := checkDesubChildren_cons_of d784_ok d745_l1_ok
private def d745 : DesubTree := BP 0 d745_l0
private theorem d745_ok : checkDesubTree certSigmaS10Tbl st_3422 A0 d745 = true := checkDesubTree_branchP_of rfl d745_l0_ok
private theorem st_3422_ok : ∃ st mv, certSigmaS10Tbl.get 3422 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3422) (mv := MD d745) rfl (checkSigmaMove_desub_of rfl d745_ok)

private def st_3423 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d789_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d789_tl_ok : checkDesubChildren certSigmaS10Tbl st_3423 A0 0 T 7 d789_tl = true := rfl
private def d790_tl : List DesubTree := [(DG 2 1)]
private theorem d790_tl_ok : checkDesubChildren certSigmaS10Tbl st_3423 (A0.setS 0 6) 1 F 8 d790_tl = true := rfl
private def d791_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3727 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d791_tl_ok : checkDesubChildren certSigmaS10Tbl st_3423 ((A0.setS 0 6).setP 1 7) 2 T 0 d791_tl = true := rfl
private def d791 : DesubTree := BS 2 d791_tl
private theorem d791_ok : checkDesubTree certSigmaS10Tbl st_3423 ((A0.setS 0 6).setP 1 7) d791 = true := checkDesubTree_branchS_of rfl d791_tl_ok
private def d790_l7 : List DesubTree := d791 :: d790_tl
private theorem d790_l7_ok : checkDesubChildren certSigmaS10Tbl st_3423 (A0.setS 0 6) 1 F 7 d790_l7 = true := checkDesubChildren_cons_of d791_ok d790_tl_ok
private def d792 : DesubTree := (DG 2 1)
private theorem d792_ok : checkDesubTree certSigmaS10Tbl st_3423 ((A0.setS 0 6).setP 1 6) d792 = true := rfl
private def d790_l6 : List DesubTree := d792 :: d790_l7
private theorem d790_l6_ok : checkDesubChildren certSigmaS10Tbl st_3423 (A0.setS 0 6) 1 F 6 d790_l6 = true := checkDesubChildren_cons_of d792_ok d790_l7_ok
private def d793 : DesubTree := (DG 2 1)
private theorem d793_ok : checkDesubTree certSigmaS10Tbl st_3423 ((A0.setS 0 6).setP 1 5) d793 = true := rfl
private def d790_l5 : List DesubTree := d793 :: d790_l6
private theorem d790_l5_ok : checkDesubChildren certSigmaS10Tbl st_3423 (A0.setS 0 6) 1 F 5 d790_l5 = true := checkDesubChildren_cons_of d793_ok d790_l6_ok
private def d794 : DesubTree := (DG 2 1)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl st_3423 ((A0.setS 0 6).setP 1 4) d794 = true := rfl
private def d790_l4 : List DesubTree := d794 :: d790_l5
private theorem d790_l4_ok : checkDesubChildren certSigmaS10Tbl st_3423 (A0.setS 0 6) 1 F 4 d790_l4 = true := checkDesubChildren_cons_of d794_ok d790_l5_ok
private def d795 : DesubTree := (DG 2 1)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl st_3423 ((A0.setS 0 6).setP 1 3) d795 = true := rfl
private def d790_l3 : List DesubTree := d795 :: d790_l4
private theorem d790_l3_ok : checkDesubChildren certSigmaS10Tbl st_3423 (A0.setS 0 6) 1 F 3 d790_l3 = true := checkDesubChildren_cons_of d795_ok d790_l4_ok
private def d796 : DesubTree := (DG 2 1)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl st_3423 ((A0.setS 0 6).setP 1 2) d796 = true := rfl
private def d790_l2 : List DesubTree := d796 :: d790_l3
private theorem d790_l2_ok : checkDesubChildren certSigmaS10Tbl st_3423 (A0.setS 0 6) 1 F 2 d790_l2 = true := checkDesubChildren_cons_of d796_ok d790_l3_ok
private def d797 : DesubTree := (DG 2 1)
private theorem d797_ok : checkDesubTree certSigmaS10Tbl st_3423 ((A0.setS 0 6).setP 1 1) d797 = true := rfl
private def d790_l1 : List DesubTree := d797 :: d790_l2
private theorem d790_l1_ok : checkDesubChildren certSigmaS10Tbl st_3423 (A0.setS 0 6) 1 F 1 d790_l1 = true := checkDesubChildren_cons_of d797_ok d790_l2_ok
private def d798 : DesubTree := (DG 2 1)
private theorem d798_ok : checkDesubTree certSigmaS10Tbl st_3423 ((A0.setS 0 6).setP 1 0) d798 = true := rfl
private def d790_l0 : List DesubTree := d798 :: d790_l1
private theorem d790_l0_ok : checkDesubChildren certSigmaS10Tbl st_3423 (A0.setS 0 6) 1 F 0 d790_l0 = true := checkDesubChildren_cons_of d798_ok d790_l1_ok
private def d790 : DesubTree := BP 1 d790_l0
private theorem d790_ok : checkDesubTree certSigmaS10Tbl st_3423 (A0.setS 0 6) d790 = true := checkDesubTree_branchP_of rfl d790_l0_ok
private def d789_l6 : List DesubTree := d790 :: d789_tl
private theorem d789_l6_ok : checkDesubChildren certSigmaS10Tbl st_3423 A0 0 T 6 d789_l6 = true := checkDesubChildren_cons_of d790_ok d789_tl_ok
private def d799 : DesubTree := (DL 0)
private theorem d799_ok : checkDesubTree certSigmaS10Tbl st_3423 (A0.setS 0 5) d799 = true := rfl
private def d789_l5 : List DesubTree := d799 :: d789_l6
private theorem d789_l5_ok : checkDesubChildren certSigmaS10Tbl st_3423 A0 0 T 5 d789_l5 = true := checkDesubChildren_cons_of d799_ok d789_l6_ok
private def d800 : DesubTree := (DL 0)
private theorem d800_ok : checkDesubTree certSigmaS10Tbl st_3423 (A0.setS 0 4) d800 = true := rfl
private def d789_l4 : List DesubTree := d800 :: d789_l5
private theorem d789_l4_ok : checkDesubChildren certSigmaS10Tbl st_3423 A0 0 T 4 d789_l4 = true := checkDesubChildren_cons_of d800_ok d789_l5_ok
private def d801 : DesubTree := (DL 0)
private theorem d801_ok : checkDesubTree certSigmaS10Tbl st_3423 (A0.setS 0 3) d801 = true := rfl
private def d789_l3 : List DesubTree := d801 :: d789_l4
private theorem d789_l3_ok : checkDesubChildren certSigmaS10Tbl st_3423 A0 0 T 3 d789_l3 = true := checkDesubChildren_cons_of d801_ok d789_l4_ok
private def d802 : DesubTree := (DL 0)
private theorem d802_ok : checkDesubTree certSigmaS10Tbl st_3423 (A0.setS 0 2) d802 = true := rfl
private def d789_l2 : List DesubTree := d802 :: d789_l3
private theorem d789_l2_ok : checkDesubChildren certSigmaS10Tbl st_3423 A0 0 T 2 d789_l2 = true := checkDesubChildren_cons_of d802_ok d789_l3_ok
private def d803 : DesubTree := (DL 0)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl st_3423 (A0.setS 0 1) d803 = true := rfl
private def d789_l1 : List DesubTree := d803 :: d789_l2
private theorem d789_l1_ok : checkDesubChildren certSigmaS10Tbl st_3423 A0 0 T 1 d789_l1 = true := checkDesubChildren_cons_of d803_ok d789_l2_ok
private def d804 : DesubTree := (DL 0)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl st_3423 (A0.setS 0 0) d804 = true := rfl
private def d789_l0 : List DesubTree := d804 :: d789_l1
private theorem d789_l0_ok : checkDesubChildren certSigmaS10Tbl st_3423 A0 0 T 0 d789_l0 = true := checkDesubChildren_cons_of d804_ok d789_l1_ok
private def d789 : DesubTree := BS 0 d789_l0
private theorem d789_ok : checkDesubTree certSigmaS10Tbl st_3423 A0 d789 = true := checkDesubTree_branchS_of rfl d789_l0_ok
private theorem st_3423_ok : ∃ st mv, certSigmaS10Tbl.get 3423 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3423) (mv := MD d789) rfl (checkSigmaMove_desub_of rfl d789_ok)

private def st_3424 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d805_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d805_tl_ok : checkDesubChildren certSigmaS10Tbl st_3424 A0 0 T 7 d805_tl = true := rfl
private def d806_tl : List DesubTree := [(DG 2 1)]
private theorem d806_tl_ok : checkDesubChildren certSigmaS10Tbl st_3424 (A0.setS 0 6) 1 F 8 d806_tl = true := rfl
private def d807_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 723 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d807_tl_ok : checkDesubChildren certSigmaS10Tbl st_3424 ((A0.setS 0 6).setP 1 7) 2 T 0 d807_tl = true := rfl
private def d807 : DesubTree := BS 2 d807_tl
private theorem d807_ok : checkDesubTree certSigmaS10Tbl st_3424 ((A0.setS 0 6).setP 1 7) d807 = true := checkDesubTree_branchS_of rfl d807_tl_ok
private def d806_l7 : List DesubTree := d807 :: d806_tl
private theorem d806_l7_ok : checkDesubChildren certSigmaS10Tbl st_3424 (A0.setS 0 6) 1 F 7 d806_l7 = true := checkDesubChildren_cons_of d807_ok d806_tl_ok
private def d808 : DesubTree := (DG 2 1)
private theorem d808_ok : checkDesubTree certSigmaS10Tbl st_3424 ((A0.setS 0 6).setP 1 6) d808 = true := rfl
private def d806_l6 : List DesubTree := d808 :: d806_l7
private theorem d806_l6_ok : checkDesubChildren certSigmaS10Tbl st_3424 (A0.setS 0 6) 1 F 6 d806_l6 = true := checkDesubChildren_cons_of d808_ok d806_l7_ok
private def d809 : DesubTree := (DG 2 1)
private theorem d809_ok : checkDesubTree certSigmaS10Tbl st_3424 ((A0.setS 0 6).setP 1 5) d809 = true := rfl
private def d806_l5 : List DesubTree := d809 :: d806_l6
private theorem d806_l5_ok : checkDesubChildren certSigmaS10Tbl st_3424 (A0.setS 0 6) 1 F 5 d806_l5 = true := checkDesubChildren_cons_of d809_ok d806_l6_ok
private def d810 : DesubTree := (DG 2 1)
private theorem d810_ok : checkDesubTree certSigmaS10Tbl st_3424 ((A0.setS 0 6).setP 1 4) d810 = true := rfl
private def d806_l4 : List DesubTree := d810 :: d806_l5
private theorem d806_l4_ok : checkDesubChildren certSigmaS10Tbl st_3424 (A0.setS 0 6) 1 F 4 d806_l4 = true := checkDesubChildren_cons_of d810_ok d806_l5_ok
private def d811 : DesubTree := (DG 2 1)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl st_3424 ((A0.setS 0 6).setP 1 3) d811 = true := rfl
private def d806_l3 : List DesubTree := d811 :: d806_l4
private theorem d806_l3_ok : checkDesubChildren certSigmaS10Tbl st_3424 (A0.setS 0 6) 1 F 3 d806_l3 = true := checkDesubChildren_cons_of d811_ok d806_l4_ok
private def d812 : DesubTree := (DG 2 1)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl st_3424 ((A0.setS 0 6).setP 1 2) d812 = true := rfl
private def d806_l2 : List DesubTree := d812 :: d806_l3
private theorem d806_l2_ok : checkDesubChildren certSigmaS10Tbl st_3424 (A0.setS 0 6) 1 F 2 d806_l2 = true := checkDesubChildren_cons_of d812_ok d806_l3_ok
private def d813 : DesubTree := (DG 2 1)
private theorem d813_ok : checkDesubTree certSigmaS10Tbl st_3424 ((A0.setS 0 6).setP 1 1) d813 = true := rfl
private def d806_l1 : List DesubTree := d813 :: d806_l2
private theorem d806_l1_ok : checkDesubChildren certSigmaS10Tbl st_3424 (A0.setS 0 6) 1 F 1 d806_l1 = true := checkDesubChildren_cons_of d813_ok d806_l2_ok
private def d814 : DesubTree := (DG 2 1)
private theorem d814_ok : checkDesubTree certSigmaS10Tbl st_3424 ((A0.setS 0 6).setP 1 0) d814 = true := rfl
private def d806_l0 : List DesubTree := d814 :: d806_l1
private theorem d806_l0_ok : checkDesubChildren certSigmaS10Tbl st_3424 (A0.setS 0 6) 1 F 0 d806_l0 = true := checkDesubChildren_cons_of d814_ok d806_l1_ok
private def d806 : DesubTree := BP 1 d806_l0
private theorem d806_ok : checkDesubTree certSigmaS10Tbl st_3424 (A0.setS 0 6) d806 = true := checkDesubTree_branchP_of rfl d806_l0_ok
private def d805_l6 : List DesubTree := d806 :: d805_tl
private theorem d805_l6_ok : checkDesubChildren certSigmaS10Tbl st_3424 A0 0 T 6 d805_l6 = true := checkDesubChildren_cons_of d806_ok d805_tl_ok
private def d815 : DesubTree := (DL 0)
private theorem d815_ok : checkDesubTree certSigmaS10Tbl st_3424 (A0.setS 0 5) d815 = true := rfl
private def d805_l5 : List DesubTree := d815 :: d805_l6
private theorem d805_l5_ok : checkDesubChildren certSigmaS10Tbl st_3424 A0 0 T 5 d805_l5 = true := checkDesubChildren_cons_of d815_ok d805_l6_ok
private def d816 : DesubTree := (DL 0)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl st_3424 (A0.setS 0 4) d816 = true := rfl
private def d805_l4 : List DesubTree := d816 :: d805_l5
private theorem d805_l4_ok : checkDesubChildren certSigmaS10Tbl st_3424 A0 0 T 4 d805_l4 = true := checkDesubChildren_cons_of d816_ok d805_l5_ok
private def d817 : DesubTree := (DL 0)
private theorem d817_ok : checkDesubTree certSigmaS10Tbl st_3424 (A0.setS 0 3) d817 = true := rfl
private def d805_l3 : List DesubTree := d817 :: d805_l4
private theorem d805_l3_ok : checkDesubChildren certSigmaS10Tbl st_3424 A0 0 T 3 d805_l3 = true := checkDesubChildren_cons_of d817_ok d805_l4_ok
private def d818 : DesubTree := (DL 0)
private theorem d818_ok : checkDesubTree certSigmaS10Tbl st_3424 (A0.setS 0 2) d818 = true := rfl
private def d805_l2 : List DesubTree := d818 :: d805_l3
private theorem d805_l2_ok : checkDesubChildren certSigmaS10Tbl st_3424 A0 0 T 2 d805_l2 = true := checkDesubChildren_cons_of d818_ok d805_l3_ok
private def d819 : DesubTree := (DL 0)
private theorem d819_ok : checkDesubTree certSigmaS10Tbl st_3424 (A0.setS 0 1) d819 = true := rfl
private def d805_l1 : List DesubTree := d819 :: d805_l2
private theorem d805_l1_ok : checkDesubChildren certSigmaS10Tbl st_3424 A0 0 T 1 d805_l1 = true := checkDesubChildren_cons_of d819_ok d805_l2_ok
private def d820 : DesubTree := (DL 0)
private theorem d820_ok : checkDesubTree certSigmaS10Tbl st_3424 (A0.setS 0 0) d820 = true := rfl
private def d805_l0 : List DesubTree := d820 :: d805_l1
private theorem d805_l0_ok : checkDesubChildren certSigmaS10Tbl st_3424 A0 0 T 0 d805_l0 = true := checkDesubChildren_cons_of d820_ok d805_l1_ok
private def d805 : DesubTree := BS 0 d805_l0
private theorem d805_ok : checkDesubTree certSigmaS10Tbl st_3424 A0 d805 = true := checkDesubTree_branchS_of rfl d805_l0_ok
private theorem st_3424_ok : ∃ st mv, certSigmaS10Tbl.get 3424 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3424) (mv := MD d805) rfl (checkSigmaMove_desub_of rfl d805_ok)

private def st_3425 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d821_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d821_tl_ok : checkDesubChildren certSigmaS10Tbl st_3425 A0 0 T 7 d821_tl = true := rfl
private def d822_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d822_tl_ok : checkDesubChildren certSigmaS10Tbl st_3425 (A0.setS 0 6) 1 F 5 d822_tl = true := rfl
private def d823_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(BS 2 [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1167 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]),(DL 3),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d823_tl_ok : checkDesubChildren certSigmaS10Tbl st_3425 ((A0.setS 0 6).setP 1 4) 2 F 0 d823_tl = true := rfl
private def d823 : DesubTree := BP 2 d823_tl
private theorem d823_ok : checkDesubTree certSigmaS10Tbl st_3425 ((A0.setS 0 6).setP 1 4) d823 = true := checkDesubTree_branchP_of rfl d823_tl_ok
private def d822_l4 : List DesubTree := d823 :: d822_tl
private theorem d822_l4_ok : checkDesubChildren certSigmaS10Tbl st_3425 (A0.setS 0 6) 1 F 4 d822_l4 = true := checkDesubChildren_cons_of d823_ok d822_tl_ok
private def d824 : DesubTree := (DG 1 1)
private theorem d824_ok : checkDesubTree certSigmaS10Tbl st_3425 ((A0.setS 0 6).setP 1 3) d824 = true := rfl
private def d822_l3 : List DesubTree := d824 :: d822_l4
private theorem d822_l3_ok : checkDesubChildren certSigmaS10Tbl st_3425 (A0.setS 0 6) 1 F 3 d822_l3 = true := checkDesubChildren_cons_of d824_ok d822_l4_ok
private def d825 : DesubTree := (DG 1 1)
private theorem d825_ok : checkDesubTree certSigmaS10Tbl st_3425 ((A0.setS 0 6).setP 1 2) d825 = true := rfl
private def d822_l2 : List DesubTree := d825 :: d822_l3
private theorem d822_l2_ok : checkDesubChildren certSigmaS10Tbl st_3425 (A0.setS 0 6) 1 F 2 d822_l2 = true := checkDesubChildren_cons_of d825_ok d822_l3_ok
private def d826 : DesubTree := (DG 1 1)
private theorem d826_ok : checkDesubTree certSigmaS10Tbl st_3425 ((A0.setS 0 6).setP 1 1) d826 = true := rfl
private def d822_l1 : List DesubTree := d826 :: d822_l2
private theorem d822_l1_ok : checkDesubChildren certSigmaS10Tbl st_3425 (A0.setS 0 6) 1 F 1 d822_l1 = true := checkDesubChildren_cons_of d826_ok d822_l2_ok
private def d827 : DesubTree := (DG 1 1)
private theorem d827_ok : checkDesubTree certSigmaS10Tbl st_3425 ((A0.setS 0 6).setP 1 0) d827 = true := rfl
private def d822_l0 : List DesubTree := d827 :: d822_l1
private theorem d822_l0_ok : checkDesubChildren certSigmaS10Tbl st_3425 (A0.setS 0 6) 1 F 0 d822_l0 = true := checkDesubChildren_cons_of d827_ok d822_l1_ok
private def d822 : DesubTree := BP 1 d822_l0
private theorem d822_ok : checkDesubTree certSigmaS10Tbl st_3425 (A0.setS 0 6) d822 = true := checkDesubTree_branchP_of rfl d822_l0_ok
private def d821_l6 : List DesubTree := d822 :: d821_tl
private theorem d821_l6_ok : checkDesubChildren certSigmaS10Tbl st_3425 A0 0 T 6 d821_l6 = true := checkDesubChildren_cons_of d822_ok d821_tl_ok
private def d828 : DesubTree := (DL 0)
private theorem d828_ok : checkDesubTree certSigmaS10Tbl st_3425 (A0.setS 0 5) d828 = true := rfl
private def d821_l5 : List DesubTree := d828 :: d821_l6
private theorem d821_l5_ok : checkDesubChildren certSigmaS10Tbl st_3425 A0 0 T 5 d821_l5 = true := checkDesubChildren_cons_of d828_ok d821_l6_ok
private def d829 : DesubTree := (DL 0)
private theorem d829_ok : checkDesubTree certSigmaS10Tbl st_3425 (A0.setS 0 4) d829 = true := rfl
private def d821_l4 : List DesubTree := d829 :: d821_l5
private theorem d821_l4_ok : checkDesubChildren certSigmaS10Tbl st_3425 A0 0 T 4 d821_l4 = true := checkDesubChildren_cons_of d829_ok d821_l5_ok
private def d830 : DesubTree := (DL 0)
private theorem d830_ok : checkDesubTree certSigmaS10Tbl st_3425 (A0.setS 0 3) d830 = true := rfl
private def d821_l3 : List DesubTree := d830 :: d821_l4
private theorem d821_l3_ok : checkDesubChildren certSigmaS10Tbl st_3425 A0 0 T 3 d821_l3 = true := checkDesubChildren_cons_of d830_ok d821_l4_ok
private def d831 : DesubTree := (DL 0)
private theorem d831_ok : checkDesubTree certSigmaS10Tbl st_3425 (A0.setS 0 2) d831 = true := rfl
private def d821_l2 : List DesubTree := d831 :: d821_l3
private theorem d821_l2_ok : checkDesubChildren certSigmaS10Tbl st_3425 A0 0 T 2 d821_l2 = true := checkDesubChildren_cons_of d831_ok d821_l3_ok
private def d832 : DesubTree := (DL 0)
private theorem d832_ok : checkDesubTree certSigmaS10Tbl st_3425 (A0.setS 0 1) d832 = true := rfl
private def d821_l1 : List DesubTree := d832 :: d821_l2
private theorem d821_l1_ok : checkDesubChildren certSigmaS10Tbl st_3425 A0 0 T 1 d821_l1 = true := checkDesubChildren_cons_of d832_ok d821_l2_ok
private def d833 : DesubTree := (DL 0)
private theorem d833_ok : checkDesubTree certSigmaS10Tbl st_3425 (A0.setS 0 0) d833 = true := rfl
private def d821_l0 : List DesubTree := d833 :: d821_l1
private theorem d821_l0_ok : checkDesubChildren certSigmaS10Tbl st_3425 A0 0 T 0 d821_l0 = true := checkDesubChildren_cons_of d833_ok d821_l1_ok
private def d821 : DesubTree := BS 0 d821_l0
private theorem d821_ok : checkDesubTree certSigmaS10Tbl st_3425 A0 d821 = true := checkDesubTree_branchS_of rfl d821_l0_ok
private theorem st_3425_ok : ∃ st mv, certSigmaS10Tbl.get 3425 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3425) (mv := MD d821) rfl (checkSigmaMove_desub_of rfl d821_ok)

private def st_3426 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d834_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d834_tl_ok : checkDesubChildren certSigmaS10Tbl st_3426 A0 0 T 7 d834_tl = true := rfl
private def d835_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d835_tl_ok : checkDesubChildren certSigmaS10Tbl st_3426 (A0.setS 0 6) 1 F 5 d835_tl = true := rfl
private def d836_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(BS 2 [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 799 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]),(DL 3),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d836_tl_ok : checkDesubChildren certSigmaS10Tbl st_3426 ((A0.setS 0 6).setP 1 4) 2 F 0 d836_tl = true := rfl
private def d836 : DesubTree := BP 2 d836_tl
private theorem d836_ok : checkDesubTree certSigmaS10Tbl st_3426 ((A0.setS 0 6).setP 1 4) d836 = true := checkDesubTree_branchP_of rfl d836_tl_ok
private def d835_l4 : List DesubTree := d836 :: d835_tl
private theorem d835_l4_ok : checkDesubChildren certSigmaS10Tbl st_3426 (A0.setS 0 6) 1 F 4 d835_l4 = true := checkDesubChildren_cons_of d836_ok d835_tl_ok
private def d837 : DesubTree := (DG 1 1)
private theorem d837_ok : checkDesubTree certSigmaS10Tbl st_3426 ((A0.setS 0 6).setP 1 3) d837 = true := rfl
private def d835_l3 : List DesubTree := d837 :: d835_l4
private theorem d835_l3_ok : checkDesubChildren certSigmaS10Tbl st_3426 (A0.setS 0 6) 1 F 3 d835_l3 = true := checkDesubChildren_cons_of d837_ok d835_l4_ok
private def d838 : DesubTree := (DG 1 1)
private theorem d838_ok : checkDesubTree certSigmaS10Tbl st_3426 ((A0.setS 0 6).setP 1 2) d838 = true := rfl
private def d835_l2 : List DesubTree := d838 :: d835_l3
private theorem d835_l2_ok : checkDesubChildren certSigmaS10Tbl st_3426 (A0.setS 0 6) 1 F 2 d835_l2 = true := checkDesubChildren_cons_of d838_ok d835_l3_ok
private def d839 : DesubTree := (DG 1 1)
private theorem d839_ok : checkDesubTree certSigmaS10Tbl st_3426 ((A0.setS 0 6).setP 1 1) d839 = true := rfl
private def d835_l1 : List DesubTree := d839 :: d835_l2
private theorem d835_l1_ok : checkDesubChildren certSigmaS10Tbl st_3426 (A0.setS 0 6) 1 F 1 d835_l1 = true := checkDesubChildren_cons_of d839_ok d835_l2_ok
private def d840 : DesubTree := (DG 1 1)
private theorem d840_ok : checkDesubTree certSigmaS10Tbl st_3426 ((A0.setS 0 6).setP 1 0) d840 = true := rfl
private def d835_l0 : List DesubTree := d840 :: d835_l1
private theorem d835_l0_ok : checkDesubChildren certSigmaS10Tbl st_3426 (A0.setS 0 6) 1 F 0 d835_l0 = true := checkDesubChildren_cons_of d840_ok d835_l1_ok
private def d835 : DesubTree := BP 1 d835_l0
private theorem d835_ok : checkDesubTree certSigmaS10Tbl st_3426 (A0.setS 0 6) d835 = true := checkDesubTree_branchP_of rfl d835_l0_ok
private def d834_l6 : List DesubTree := d835 :: d834_tl
private theorem d834_l6_ok : checkDesubChildren certSigmaS10Tbl st_3426 A0 0 T 6 d834_l6 = true := checkDesubChildren_cons_of d835_ok d834_tl_ok
private def d841 : DesubTree := (DL 0)
private theorem d841_ok : checkDesubTree certSigmaS10Tbl st_3426 (A0.setS 0 5) d841 = true := rfl
private def d834_l5 : List DesubTree := d841 :: d834_l6
private theorem d834_l5_ok : checkDesubChildren certSigmaS10Tbl st_3426 A0 0 T 5 d834_l5 = true := checkDesubChildren_cons_of d841_ok d834_l6_ok
private def d842 : DesubTree := (DL 0)
private theorem d842_ok : checkDesubTree certSigmaS10Tbl st_3426 (A0.setS 0 4) d842 = true := rfl
private def d834_l4 : List DesubTree := d842 :: d834_l5
private theorem d834_l4_ok : checkDesubChildren certSigmaS10Tbl st_3426 A0 0 T 4 d834_l4 = true := checkDesubChildren_cons_of d842_ok d834_l5_ok
private def d843 : DesubTree := (DL 0)
private theorem d843_ok : checkDesubTree certSigmaS10Tbl st_3426 (A0.setS 0 3) d843 = true := rfl
private def d834_l3 : List DesubTree := d843 :: d834_l4
private theorem d834_l3_ok : checkDesubChildren certSigmaS10Tbl st_3426 A0 0 T 3 d834_l3 = true := checkDesubChildren_cons_of d843_ok d834_l4_ok
private def d844 : DesubTree := (DL 0)
private theorem d844_ok : checkDesubTree certSigmaS10Tbl st_3426 (A0.setS 0 2) d844 = true := rfl
private def d834_l2 : List DesubTree := d844 :: d834_l3
private theorem d834_l2_ok : checkDesubChildren certSigmaS10Tbl st_3426 A0 0 T 2 d834_l2 = true := checkDesubChildren_cons_of d844_ok d834_l3_ok
private def d845 : DesubTree := (DL 0)
private theorem d845_ok : checkDesubTree certSigmaS10Tbl st_3426 (A0.setS 0 1) d845 = true := rfl
private def d834_l1 : List DesubTree := d845 :: d834_l2
private theorem d834_l1_ok : checkDesubChildren certSigmaS10Tbl st_3426 A0 0 T 1 d834_l1 = true := checkDesubChildren_cons_of d845_ok d834_l2_ok
private def d846 : DesubTree := (DL 0)
private theorem d846_ok : checkDesubTree certSigmaS10Tbl st_3426 (A0.setS 0 0) d846 = true := rfl
private def d834_l0 : List DesubTree := d846 :: d834_l1
private theorem d834_l0_ok : checkDesubChildren certSigmaS10Tbl st_3426 A0 0 T 0 d834_l0 = true := checkDesubChildren_cons_of d846_ok d834_l1_ok
private def d834 : DesubTree := BS 0 d834_l0
private theorem d834_ok : checkDesubTree certSigmaS10Tbl st_3426 A0 d834 = true := checkDesubTree_branchS_of rfl d834_l0_ok
private theorem st_3426_ok : ∃ st mv, certSigmaS10Tbl.get 3426 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3426) (mv := MD d834) rfl (checkSigmaMove_desub_of rfl d834_ok)

private def st_3427 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d847_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3789 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d847_tl_ok : checkDesubChildren certSigmaS10Tbl st_3427 A0 0 T 0 d847_tl = true := rfl
private def d847 : DesubTree := BS 0 d847_tl
private theorem d847_ok : checkDesubTree certSigmaS10Tbl st_3427 A0 d847 = true := checkDesubTree_branchS_of rfl d847_tl_ok
private theorem st_3427_ok : ∃ st mv, certSigmaS10Tbl.get 3427 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3427) (mv := MD d847) rfl (checkSigmaMove_desub_of rfl d847_ok)

private def st_3428 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d848_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d848_tl_ok : checkDesubChildren certSigmaS10Tbl st_3428 A0 0 T 7 d848_tl = true := rfl
private def d849_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d849_tl_ok : checkDesubChildren certSigmaS10Tbl st_3428 (A0.setS 0 6) 2 F 5 d849_tl = true := rfl
private def d850_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 714 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d850_tl_ok : checkDesubChildren certSigmaS10Tbl st_3428 ((A0.setS 0 6).setP 2 4) 1 T 0 d850_tl = true := rfl
private def d850 : DesubTree := BS 1 d850_tl
private theorem d850_ok : checkDesubTree certSigmaS10Tbl st_3428 ((A0.setS 0 6).setP 2 4) d850 = true := checkDesubTree_branchS_of rfl d850_tl_ok
private def d849_l4 : List DesubTree := d850 :: d849_tl
private theorem d849_l4_ok : checkDesubChildren certSigmaS10Tbl st_3428 (A0.setS 0 6) 2 F 4 d849_l4 = true := checkDesubChildren_cons_of d850_ok d849_tl_ok
private def d851 : DesubTree := (DG 3 1)
private theorem d851_ok : checkDesubTree certSigmaS10Tbl st_3428 ((A0.setS 0 6).setP 2 3) d851 = true := rfl
private def d849_l3 : List DesubTree := d851 :: d849_l4
private theorem d849_l3_ok : checkDesubChildren certSigmaS10Tbl st_3428 (A0.setS 0 6) 2 F 3 d849_l3 = true := checkDesubChildren_cons_of d851_ok d849_l4_ok
private def d852 : DesubTree := (DG 3 1)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl st_3428 ((A0.setS 0 6).setP 2 2) d852 = true := rfl
private def d849_l2 : List DesubTree := d852 :: d849_l3
private theorem d849_l2_ok : checkDesubChildren certSigmaS10Tbl st_3428 (A0.setS 0 6) 2 F 2 d849_l2 = true := checkDesubChildren_cons_of d852_ok d849_l3_ok
private def d853 : DesubTree := (DG 3 1)
private theorem d853_ok : checkDesubTree certSigmaS10Tbl st_3428 ((A0.setS 0 6).setP 2 1) d853 = true := rfl
private def d849_l1 : List DesubTree := d853 :: d849_l2
private theorem d849_l1_ok : checkDesubChildren certSigmaS10Tbl st_3428 (A0.setS 0 6) 2 F 1 d849_l1 = true := checkDesubChildren_cons_of d853_ok d849_l2_ok
private def d854 : DesubTree := (DG 3 1)
private theorem d854_ok : checkDesubTree certSigmaS10Tbl st_3428 ((A0.setS 0 6).setP 2 0) d854 = true := rfl
private def d849_l0 : List DesubTree := d854 :: d849_l1
private theorem d849_l0_ok : checkDesubChildren certSigmaS10Tbl st_3428 (A0.setS 0 6) 2 F 0 d849_l0 = true := checkDesubChildren_cons_of d854_ok d849_l1_ok
private def d849 : DesubTree := BP 2 d849_l0
private theorem d849_ok : checkDesubTree certSigmaS10Tbl st_3428 (A0.setS 0 6) d849 = true := checkDesubTree_branchP_of rfl d849_l0_ok
private def d848_l6 : List DesubTree := d849 :: d848_tl
private theorem d848_l6_ok : checkDesubChildren certSigmaS10Tbl st_3428 A0 0 T 6 d848_l6 = true := checkDesubChildren_cons_of d849_ok d848_tl_ok
private def d855 : DesubTree := (DL 0)
private theorem d855_ok : checkDesubTree certSigmaS10Tbl st_3428 (A0.setS 0 5) d855 = true := rfl
private def d848_l5 : List DesubTree := d855 :: d848_l6
private theorem d848_l5_ok : checkDesubChildren certSigmaS10Tbl st_3428 A0 0 T 5 d848_l5 = true := checkDesubChildren_cons_of d855_ok d848_l6_ok
private def d856 : DesubTree := (DL 0)
private theorem d856_ok : checkDesubTree certSigmaS10Tbl st_3428 (A0.setS 0 4) d856 = true := rfl
private def d848_l4 : List DesubTree := d856 :: d848_l5
private theorem d848_l4_ok : checkDesubChildren certSigmaS10Tbl st_3428 A0 0 T 4 d848_l4 = true := checkDesubChildren_cons_of d856_ok d848_l5_ok
private def d857 : DesubTree := (DL 0)
private theorem d857_ok : checkDesubTree certSigmaS10Tbl st_3428 (A0.setS 0 3) d857 = true := rfl
private def d848_l3 : List DesubTree := d857 :: d848_l4
private theorem d848_l3_ok : checkDesubChildren certSigmaS10Tbl st_3428 A0 0 T 3 d848_l3 = true := checkDesubChildren_cons_of d857_ok d848_l4_ok
private def d858 : DesubTree := (DL 0)
private theorem d858_ok : checkDesubTree certSigmaS10Tbl st_3428 (A0.setS 0 2) d858 = true := rfl
private def d848_l2 : List DesubTree := d858 :: d848_l3
private theorem d848_l2_ok : checkDesubChildren certSigmaS10Tbl st_3428 A0 0 T 2 d848_l2 = true := checkDesubChildren_cons_of d858_ok d848_l3_ok
private def d859 : DesubTree := (DL 0)
private theorem d859_ok : checkDesubTree certSigmaS10Tbl st_3428 (A0.setS 0 1) d859 = true := rfl
private def d848_l1 : List DesubTree := d859 :: d848_l2
private theorem d848_l1_ok : checkDesubChildren certSigmaS10Tbl st_3428 A0 0 T 1 d848_l1 = true := checkDesubChildren_cons_of d859_ok d848_l2_ok
private def d860 : DesubTree := (DL 0)
private theorem d860_ok : checkDesubTree certSigmaS10Tbl st_3428 (A0.setS 0 0) d860 = true := rfl
private def d848_l0 : List DesubTree := d860 :: d848_l1
private theorem d848_l0_ok : checkDesubChildren certSigmaS10Tbl st_3428 A0 0 T 0 d848_l0 = true := checkDesubChildren_cons_of d860_ok d848_l1_ok
private def d848 : DesubTree := BS 0 d848_l0
private theorem d848_ok : checkDesubTree certSigmaS10Tbl st_3428 A0 d848 = true := checkDesubTree_branchS_of rfl d848_l0_ok
private theorem st_3428_ok : ∃ st mv, certSigmaS10Tbl.get 3428 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3428) (mv := MD d848) rfl (checkSigmaMove_desub_of rfl d848_ok)

private def st_3429 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d861_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 718 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d861_tl_ok : checkDesubChildren certSigmaS10Tbl st_3429 A0 0 T 0 d861_tl = true := rfl
private def d861 : DesubTree := BS 0 d861_tl
private theorem d861_ok : checkDesubTree certSigmaS10Tbl st_3429 A0 d861 = true := checkDesubTree_branchS_of rfl d861_tl_ok
private theorem st_3429_ok : ∃ st mv, certSigmaS10Tbl.get 3429 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3429) (mv := MD d861) rfl (checkSigmaMove_desub_of rfl d861_ok)

private def st_3430 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d862_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3721 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d862_tl_ok : checkDesubChildren certSigmaS10Tbl st_3430 A0 0 T 0 d862_tl = true := rfl
private def d862 : DesubTree := BS 0 d862_tl
private theorem d862_ok : checkDesubTree certSigmaS10Tbl st_3430 A0 d862 = true := checkDesubTree_branchS_of rfl d862_tl_ok
private theorem st_3430_ok : ∃ st mv, certSigmaS10Tbl.get 3430 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3430) (mv := MD d862) rfl (checkSigmaMove_desub_of rfl d862_ok)

private def st_3431 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d863_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 808 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d863_tl_ok : checkDesubChildren certSigmaS10Tbl st_3431 A0 0 T 0 d863_tl = true := rfl
private def d863 : DesubTree := BS 0 d863_tl
private theorem d863_ok : checkDesubTree certSigmaS10Tbl st_3431 A0 d863 = true := checkDesubTree_branchS_of rfl d863_tl_ok
private theorem st_3431_ok : ∃ st mv, certSigmaS10Tbl.get 3431 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3431) (mv := MD d863) rfl (checkSigmaMove_desub_of rfl d863_ok)

private def sl9 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3793 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 3432 sl9 = true := rfl

private def st_3433 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d864_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1384 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d864_tl_ok : checkDesubChildren certSigmaS10Tbl st_3433 A0 0 T 0 d864_tl = true := rfl
private def d864 : DesubTree := BS 0 d864_tl
private theorem d864_ok : checkDesubTree certSigmaS10Tbl st_3433 A0 d864 = true := checkDesubTree_branchS_of rfl d864_tl_ok
private theorem st_3433_ok : ∃ st mv, certSigmaS10Tbl.get 3433 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3433) (mv := MD d864) rfl (checkSigmaMove_desub_of rfl d864_ok)

private def st_3434 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d865_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d865_tl_ok : checkDesubChildren certSigmaS10Tbl st_3434 A0 0 T 7 d865_tl = true := rfl
private def d866_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d866_tl_ok : checkDesubChildren certSigmaS10Tbl st_3434 (A0.setS 0 6) 2 F 5 d866_tl = true := rfl
private def d867_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3742 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d867_tl_ok : checkDesubChildren certSigmaS10Tbl st_3434 ((A0.setS 0 6).setP 2 4) 1 T 0 d867_tl = true := rfl
private def d867 : DesubTree := BS 1 d867_tl
private theorem d867_ok : checkDesubTree certSigmaS10Tbl st_3434 ((A0.setS 0 6).setP 2 4) d867 = true := checkDesubTree_branchS_of rfl d867_tl_ok
private def d866_l4 : List DesubTree := d867 :: d866_tl
private theorem d866_l4_ok : checkDesubChildren certSigmaS10Tbl st_3434 (A0.setS 0 6) 2 F 4 d866_l4 = true := checkDesubChildren_cons_of d867_ok d866_tl_ok
private def d868 : DesubTree := (DG 3 1)
private theorem d868_ok : checkDesubTree certSigmaS10Tbl st_3434 ((A0.setS 0 6).setP 2 3) d868 = true := rfl
private def d866_l3 : List DesubTree := d868 :: d866_l4
private theorem d866_l3_ok : checkDesubChildren certSigmaS10Tbl st_3434 (A0.setS 0 6) 2 F 3 d866_l3 = true := checkDesubChildren_cons_of d868_ok d866_l4_ok
private def d869 : DesubTree := (DG 3 1)
private theorem d869_ok : checkDesubTree certSigmaS10Tbl st_3434 ((A0.setS 0 6).setP 2 2) d869 = true := rfl
private def d866_l2 : List DesubTree := d869 :: d866_l3
private theorem d866_l2_ok : checkDesubChildren certSigmaS10Tbl st_3434 (A0.setS 0 6) 2 F 2 d866_l2 = true := checkDesubChildren_cons_of d869_ok d866_l3_ok
private def d870 : DesubTree := (DG 3 1)
private theorem d870_ok : checkDesubTree certSigmaS10Tbl st_3434 ((A0.setS 0 6).setP 2 1) d870 = true := rfl
private def d866_l1 : List DesubTree := d870 :: d866_l2
private theorem d866_l1_ok : checkDesubChildren certSigmaS10Tbl st_3434 (A0.setS 0 6) 2 F 1 d866_l1 = true := checkDesubChildren_cons_of d870_ok d866_l2_ok
private def d871 : DesubTree := (DG 3 1)
private theorem d871_ok : checkDesubTree certSigmaS10Tbl st_3434 ((A0.setS 0 6).setP 2 0) d871 = true := rfl
private def d866_l0 : List DesubTree := d871 :: d866_l1
private theorem d866_l0_ok : checkDesubChildren certSigmaS10Tbl st_3434 (A0.setS 0 6) 2 F 0 d866_l0 = true := checkDesubChildren_cons_of d871_ok d866_l1_ok
private def d866 : DesubTree := BP 2 d866_l0
private theorem d866_ok : checkDesubTree certSigmaS10Tbl st_3434 (A0.setS 0 6) d866 = true := checkDesubTree_branchP_of rfl d866_l0_ok
private def d865_l6 : List DesubTree := d866 :: d865_tl
private theorem d865_l6_ok : checkDesubChildren certSigmaS10Tbl st_3434 A0 0 T 6 d865_l6 = true := checkDesubChildren_cons_of d866_ok d865_tl_ok
private def d872 : DesubTree := (DL 0)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl st_3434 (A0.setS 0 5) d872 = true := rfl
private def d865_l5 : List DesubTree := d872 :: d865_l6
private theorem d865_l5_ok : checkDesubChildren certSigmaS10Tbl st_3434 A0 0 T 5 d865_l5 = true := checkDesubChildren_cons_of d872_ok d865_l6_ok
private def d873 : DesubTree := (DL 0)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl st_3434 (A0.setS 0 4) d873 = true := rfl
private def d865_l4 : List DesubTree := d873 :: d865_l5
private theorem d865_l4_ok : checkDesubChildren certSigmaS10Tbl st_3434 A0 0 T 4 d865_l4 = true := checkDesubChildren_cons_of d873_ok d865_l5_ok
private def d874 : DesubTree := (DL 0)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl st_3434 (A0.setS 0 3) d874 = true := rfl
private def d865_l3 : List DesubTree := d874 :: d865_l4
private theorem d865_l3_ok : checkDesubChildren certSigmaS10Tbl st_3434 A0 0 T 3 d865_l3 = true := checkDesubChildren_cons_of d874_ok d865_l4_ok
private def d875 : DesubTree := (DL 0)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl st_3434 (A0.setS 0 2) d875 = true := rfl
private def d865_l2 : List DesubTree := d875 :: d865_l3
private theorem d865_l2_ok : checkDesubChildren certSigmaS10Tbl st_3434 A0 0 T 2 d865_l2 = true := checkDesubChildren_cons_of d875_ok d865_l3_ok
private def d876 : DesubTree := (DL 0)
private theorem d876_ok : checkDesubTree certSigmaS10Tbl st_3434 (A0.setS 0 1) d876 = true := rfl
private def d865_l1 : List DesubTree := d876 :: d865_l2
private theorem d865_l1_ok : checkDesubChildren certSigmaS10Tbl st_3434 A0 0 T 1 d865_l1 = true := checkDesubChildren_cons_of d876_ok d865_l2_ok
private def d877 : DesubTree := (DL 0)
private theorem d877_ok : checkDesubTree certSigmaS10Tbl st_3434 (A0.setS 0 0) d877 = true := rfl
private def d865_l0 : List DesubTree := d877 :: d865_l1
private theorem d865_l0_ok : checkDesubChildren certSigmaS10Tbl st_3434 A0 0 T 0 d865_l0 = true := checkDesubChildren_cons_of d877_ok d865_l1_ok
private def d865 : DesubTree := BS 0 d865_l0
private theorem d865_ok : checkDesubTree certSigmaS10Tbl st_3434 A0 d865 = true := checkDesubTree_branchS_of rfl d865_l0_ok
private theorem st_3434_ok : ∃ st mv, certSigmaS10Tbl.get 3434 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3434) (mv := MD d865) rfl (checkSigmaMove_desub_of rfl d865_ok)

private def st_3435 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d878_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3733 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d878_tl_ok : checkDesubChildren certSigmaS10Tbl st_3435 A0 0 T 0 d878_tl = true := rfl
private def d878 : DesubTree := BS 0 d878_tl
private theorem d878_ok : checkDesubTree certSigmaS10Tbl st_3435 A0 d878 = true := checkDesubTree_branchS_of rfl d878_tl_ok
private theorem st_3435_ok : ∃ st mv, certSigmaS10Tbl.get 3435 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3435) (mv := MD d878) rfl (checkSigmaMove_desub_of rfl d878_ok)

private def st_3436 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d879_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3777 1 0 0 0 [4,6,7,5,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d879_tl_ok : checkDesubChildren certSigmaS10Tbl st_3436 A0 0 T 0 d879_tl = true := rfl
private def d879 : DesubTree := BS 0 d879_tl
private theorem d879_ok : checkDesubTree certSigmaS10Tbl st_3436 A0 d879 = true := checkDesubTree_branchS_of rfl d879_tl_ok
private theorem st_3436_ok : ∃ st mv, certSigmaS10Tbl.get 3436 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3436) (mv := MD d879) rfl (checkSigmaMove_desub_of rfl d879_ok)

private def st_3437 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 7)
private def d880_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d880_tl_ok : checkDesubChildren certSigmaS10Tbl st_3437 A0 0 T 7 d880_tl = true := rfl
private def d881_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d881_tl_ok : checkDesubChildren certSigmaS10Tbl st_3437 (A0.setS 0 6) 2 F 5 d881_tl = true := rfl
private def d882_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 780 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d882_tl_ok : checkDesubChildren certSigmaS10Tbl st_3437 ((A0.setS 0 6).setP 2 4) 1 T 0 d882_tl = true := rfl
private def d882 : DesubTree := BS 1 d882_tl
private theorem d882_ok : checkDesubTree certSigmaS10Tbl st_3437 ((A0.setS 0 6).setP 2 4) d882 = true := checkDesubTree_branchS_of rfl d882_tl_ok
private def d881_l4 : List DesubTree := d882 :: d881_tl
private theorem d881_l4_ok : checkDesubChildren certSigmaS10Tbl st_3437 (A0.setS 0 6) 2 F 4 d881_l4 = true := checkDesubChildren_cons_of d882_ok d881_tl_ok
private def d883 : DesubTree := (DG 3 1)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl st_3437 ((A0.setS 0 6).setP 2 3) d883 = true := rfl
private def d881_l3 : List DesubTree := d883 :: d881_l4
private theorem d881_l3_ok : checkDesubChildren certSigmaS10Tbl st_3437 (A0.setS 0 6) 2 F 3 d881_l3 = true := checkDesubChildren_cons_of d883_ok d881_l4_ok
private def d884 : DesubTree := (DG 3 1)
private theorem d884_ok : checkDesubTree certSigmaS10Tbl st_3437 ((A0.setS 0 6).setP 2 2) d884 = true := rfl
private def d881_l2 : List DesubTree := d884 :: d881_l3
private theorem d881_l2_ok : checkDesubChildren certSigmaS10Tbl st_3437 (A0.setS 0 6) 2 F 2 d881_l2 = true := checkDesubChildren_cons_of d884_ok d881_l3_ok
private def d885 : DesubTree := (DG 3 1)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl st_3437 ((A0.setS 0 6).setP 2 1) d885 = true := rfl
private def d881_l1 : List DesubTree := d885 :: d881_l2
private theorem d881_l1_ok : checkDesubChildren certSigmaS10Tbl st_3437 (A0.setS 0 6) 2 F 1 d881_l1 = true := checkDesubChildren_cons_of d885_ok d881_l2_ok
private def d886 : DesubTree := (DG 3 1)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl st_3437 ((A0.setS 0 6).setP 2 0) d886 = true := rfl
private def d881_l0 : List DesubTree := d886 :: d881_l1
private theorem d881_l0_ok : checkDesubChildren certSigmaS10Tbl st_3437 (A0.setS 0 6) 2 F 0 d881_l0 = true := checkDesubChildren_cons_of d886_ok d881_l1_ok
private def d881 : DesubTree := BP 2 d881_l0
private theorem d881_ok : checkDesubTree certSigmaS10Tbl st_3437 (A0.setS 0 6) d881 = true := checkDesubTree_branchP_of rfl d881_l0_ok
private def d880_l6 : List DesubTree := d881 :: d880_tl
private theorem d880_l6_ok : checkDesubChildren certSigmaS10Tbl st_3437 A0 0 T 6 d880_l6 = true := checkDesubChildren_cons_of d881_ok d880_tl_ok
private def d887 : DesubTree := (DL 0)
private theorem d887_ok : checkDesubTree certSigmaS10Tbl st_3437 (A0.setS 0 5) d887 = true := rfl
private def d880_l5 : List DesubTree := d887 :: d880_l6
private theorem d880_l5_ok : checkDesubChildren certSigmaS10Tbl st_3437 A0 0 T 5 d880_l5 = true := checkDesubChildren_cons_of d887_ok d880_l6_ok
private def d888 : DesubTree := (DL 0)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl st_3437 (A0.setS 0 4) d888 = true := rfl
private def d880_l4 : List DesubTree := d888 :: d880_l5
private theorem d880_l4_ok : checkDesubChildren certSigmaS10Tbl st_3437 A0 0 T 4 d880_l4 = true := checkDesubChildren_cons_of d888_ok d880_l5_ok
private def d889 : DesubTree := (DL 0)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl st_3437 (A0.setS 0 3) d889 = true := rfl
private def d880_l3 : List DesubTree := d889 :: d880_l4
private theorem d880_l3_ok : checkDesubChildren certSigmaS10Tbl st_3437 A0 0 T 3 d880_l3 = true := checkDesubChildren_cons_of d889_ok d880_l4_ok
private def d890 : DesubTree := (DL 0)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl st_3437 (A0.setS 0 2) d890 = true := rfl
private def d880_l2 : List DesubTree := d890 :: d880_l3
private theorem d880_l2_ok : checkDesubChildren certSigmaS10Tbl st_3437 A0 0 T 2 d880_l2 = true := checkDesubChildren_cons_of d890_ok d880_l3_ok
private def d891 : DesubTree := (DL 0)
private theorem d891_ok : checkDesubTree certSigmaS10Tbl st_3437 (A0.setS 0 1) d891 = true := rfl
private def d880_l1 : List DesubTree := d891 :: d880_l2
private theorem d880_l1_ok : checkDesubChildren certSigmaS10Tbl st_3437 A0 0 T 1 d880_l1 = true := checkDesubChildren_cons_of d891_ok d880_l2_ok
private def d892 : DesubTree := (DL 0)
private theorem d892_ok : checkDesubTree certSigmaS10Tbl st_3437 (A0.setS 0 0) d892 = true := rfl
private def d880_l0 : List DesubTree := d892 :: d880_l1
private theorem d880_l0_ok : checkDesubChildren certSigmaS10Tbl st_3437 A0 0 T 0 d880_l0 = true := checkDesubChildren_cons_of d892_ok d880_l1_ok
private def d880 : DesubTree := BS 0 d880_l0
private theorem d880_ok : checkDesubTree certSigmaS10Tbl st_3437 A0 d880 = true := checkDesubTree_branchS_of rfl d880_l0_ok
private theorem st_3437_ok : ∃ st mv, certSigmaS10Tbl.get 3437 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3437) (mv := MD d880) rfl (checkSigmaMove_desub_of rfl d880_ok)

private def st_3438 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d893_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 783 1 0 0 0 [4,5,7,6,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d893_tl_ok : checkDesubChildren certSigmaS10Tbl st_3438 A0 0 T 0 d893_tl = true := rfl
private def d893 : DesubTree := BS 0 d893_tl
private theorem d893_ok : checkDesubTree certSigmaS10Tbl st_3438 A0 d893 = true := checkDesubTree_branchS_of rfl d893_tl_ok
private theorem st_3438_ok : ∃ st mv, certSigmaS10Tbl.get 3438 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3438) (mv := MD d893) rfl (checkSigmaMove_desub_of rfl d893_ok)

private def st_3439 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d894_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3745 1 0 0 0 [4,5,7,6,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d894_tl_ok : checkDesubChildren certSigmaS10Tbl st_3439 A0 0 T 0 d894_tl = true := rfl
private def d894 : DesubTree := BS 0 d894_tl
private theorem d894_ok : checkDesubTree certSigmaS10Tbl st_3439 A0 d894 = true := checkDesubTree_branchS_of rfl d894_tl_ok
private theorem st_3439_ok : ∃ st mv, certSigmaS10Tbl.get 3439 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3439) (mv := MD d894) rfl (checkSigmaMove_desub_of rfl d894_ok)

private def st_3440 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d895_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 792 1 0 0 0 [4,5,7,6,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d895_tl_ok : checkDesubChildren certSigmaS10Tbl st_3440 A0 0 T 0 d895_tl = true := rfl
private def d895 : DesubTree := BS 0 d895_tl
private theorem d895_ok : checkDesubTree certSigmaS10Tbl st_3440 A0 d895 = true := checkDesubTree_branchS_of rfl d895_tl_ok
private theorem st_3440_ok : ∃ st mv, certSigmaS10Tbl.get 3440 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3440) (mv := MD d895) rfl (checkSigmaMove_desub_of rfl d895_ok)

private def sl10 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3763 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 3441 sl10 = true := rfl

private def st_3442 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d896_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1494 1 0 0 0 [4,5,7,6,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d896_tl_ok : checkDesubChildren certSigmaS10Tbl st_3442 A0 0 T 0 d896_tl = true := rfl
private def d896 : DesubTree := BS 0 d896_tl
private theorem d896_ok : checkDesubTree certSigmaS10Tbl st_3442 A0 d896 = true := checkDesubTree_branchS_of rfl d896_tl_ok
private theorem st_3442_ok : ∃ st mv, certSigmaS10Tbl.get 3442 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3442) (mv := MD d896) rfl (checkSigmaMove_desub_of rfl d896_ok)

private def st_3443 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d897_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3758 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d897_tl_ok : checkDesubChildren certSigmaS10Tbl st_3443 A0 0 T 0 d897_tl = true := rfl
private def d897 : DesubTree := BS 0 d897_tl
private theorem d897_ok : checkDesubTree certSigmaS10Tbl st_3443 A0 d897 = true := checkDesubTree_branchS_of rfl d897_tl_ok
private theorem st_3443_ok : ∃ st mv, certSigmaS10Tbl.get 3443 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3443) (mv := MD d897) rfl (checkSigmaMove_desub_of rfl d897_ok)

private def sl11 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3760 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2343 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 3444 sl11 = true := rfl

private def st_3446 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T])] 7)
private def d898_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d898_tl_ok : checkDesubChildren certSigmaS10Tbl st_3446 A0 0 T 7 d898_tl = true := rfl
private def d899_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d899_tl_ok : checkDesubChildren certSigmaS10Tbl st_3446 (A0.setS 0 6) 2 F 5 d899_tl = true := rfl
private def d900_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3798 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d900_tl_ok : checkDesubChildren certSigmaS10Tbl st_3446 ((A0.setS 0 6).setP 2 4) 1 T 0 d900_tl = true := rfl
private def d900 : DesubTree := BS 1 d900_tl
private theorem d900_ok : checkDesubTree certSigmaS10Tbl st_3446 ((A0.setS 0 6).setP 2 4) d900 = true := checkDesubTree_branchS_of rfl d900_tl_ok
private def d899_l4 : List DesubTree := d900 :: d899_tl
private theorem d899_l4_ok : checkDesubChildren certSigmaS10Tbl st_3446 (A0.setS 0 6) 2 F 4 d899_l4 = true := checkDesubChildren_cons_of d900_ok d899_tl_ok
private def d901 : DesubTree := (DG 3 1)
private theorem d901_ok : checkDesubTree certSigmaS10Tbl st_3446 ((A0.setS 0 6).setP 2 3) d901 = true := rfl
private def d899_l3 : List DesubTree := d901 :: d899_l4
private theorem d899_l3_ok : checkDesubChildren certSigmaS10Tbl st_3446 (A0.setS 0 6) 2 F 3 d899_l3 = true := checkDesubChildren_cons_of d901_ok d899_l4_ok
private def d902 : DesubTree := (DG 3 1)
private theorem d902_ok : checkDesubTree certSigmaS10Tbl st_3446 ((A0.setS 0 6).setP 2 2) d902 = true := rfl
private def d899_l2 : List DesubTree := d902 :: d899_l3
private theorem d899_l2_ok : checkDesubChildren certSigmaS10Tbl st_3446 (A0.setS 0 6) 2 F 2 d899_l2 = true := checkDesubChildren_cons_of d902_ok d899_l3_ok
private def d903 : DesubTree := (DG 3 1)
private theorem d903_ok : checkDesubTree certSigmaS10Tbl st_3446 ((A0.setS 0 6).setP 2 1) d903 = true := rfl
private def d899_l1 : List DesubTree := d903 :: d899_l2
private theorem d899_l1_ok : checkDesubChildren certSigmaS10Tbl st_3446 (A0.setS 0 6) 2 F 1 d899_l1 = true := checkDesubChildren_cons_of d903_ok d899_l2_ok
private def d904 : DesubTree := (DG 3 1)
private theorem d904_ok : checkDesubTree certSigmaS10Tbl st_3446 ((A0.setS 0 6).setP 2 0) d904 = true := rfl
private def d899_l0 : List DesubTree := d904 :: d899_l1
private theorem d899_l0_ok : checkDesubChildren certSigmaS10Tbl st_3446 (A0.setS 0 6) 2 F 0 d899_l0 = true := checkDesubChildren_cons_of d904_ok d899_l1_ok
private def d899 : DesubTree := BP 2 d899_l0
private theorem d899_ok : checkDesubTree certSigmaS10Tbl st_3446 (A0.setS 0 6) d899 = true := checkDesubTree_branchP_of rfl d899_l0_ok
private def d898_l6 : List DesubTree := d899 :: d898_tl
private theorem d898_l6_ok : checkDesubChildren certSigmaS10Tbl st_3446 A0 0 T 6 d898_l6 = true := checkDesubChildren_cons_of d899_ok d898_tl_ok
private def d905 : DesubTree := (DL 0)
private theorem d905_ok : checkDesubTree certSigmaS10Tbl st_3446 (A0.setS 0 5) d905 = true := rfl
private def d898_l5 : List DesubTree := d905 :: d898_l6
private theorem d898_l5_ok : checkDesubChildren certSigmaS10Tbl st_3446 A0 0 T 5 d898_l5 = true := checkDesubChildren_cons_of d905_ok d898_l6_ok
private def d906 : DesubTree := (DL 0)
private theorem d906_ok : checkDesubTree certSigmaS10Tbl st_3446 (A0.setS 0 4) d906 = true := rfl
private def d898_l4 : List DesubTree := d906 :: d898_l5
private theorem d898_l4_ok : checkDesubChildren certSigmaS10Tbl st_3446 A0 0 T 4 d898_l4 = true := checkDesubChildren_cons_of d906_ok d898_l5_ok
private def d907 : DesubTree := (DL 0)
private theorem d907_ok : checkDesubTree certSigmaS10Tbl st_3446 (A0.setS 0 3) d907 = true := rfl
private def d898_l3 : List DesubTree := d907 :: d898_l4
private theorem d898_l3_ok : checkDesubChildren certSigmaS10Tbl st_3446 A0 0 T 3 d898_l3 = true := checkDesubChildren_cons_of d907_ok d898_l4_ok
private def d908 : DesubTree := (DL 0)
private theorem d908_ok : checkDesubTree certSigmaS10Tbl st_3446 (A0.setS 0 2) d908 = true := rfl
private def d898_l2 : List DesubTree := d908 :: d898_l3
private theorem d898_l2_ok : checkDesubChildren certSigmaS10Tbl st_3446 A0 0 T 2 d898_l2 = true := checkDesubChildren_cons_of d908_ok d898_l3_ok
private def d909 : DesubTree := (DL 0)
private theorem d909_ok : checkDesubTree certSigmaS10Tbl st_3446 (A0.setS 0 1) d909 = true := rfl
private def d898_l1 : List DesubTree := d909 :: d898_l2
private theorem d898_l1_ok : checkDesubChildren certSigmaS10Tbl st_3446 A0 0 T 1 d898_l1 = true := checkDesubChildren_cons_of d909_ok d898_l2_ok
private def d910 : DesubTree := (DL 0)
private theorem d910_ok : checkDesubTree certSigmaS10Tbl st_3446 (A0.setS 0 0) d910 = true := rfl
private def d898_l0 : List DesubTree := d910 :: d898_l1
private theorem d898_l0_ok : checkDesubChildren certSigmaS10Tbl st_3446 A0 0 T 0 d898_l0 = true := checkDesubChildren_cons_of d910_ok d898_l1_ok
private def d898 : DesubTree := BS 0 d898_l0
private theorem d898_ok : checkDesubTree certSigmaS10Tbl st_3446 A0 d898 = true := checkDesubTree_branchS_of rfl d898_l0_ok
private theorem st_3446_ok : ∃ st mv, certSigmaS10Tbl.get 3446 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3446) (mv := MD d898) rfl (checkSigmaMove_desub_of rfl d898_ok)

private def st_3447 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d911_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3808 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d911_tl_ok : checkDesubChildren certSigmaS10Tbl st_3447 A0 0 T 0 d911_tl = true := rfl
private def d911 : DesubTree := BS 0 d911_tl
private theorem d911_ok : checkDesubTree certSigmaS10Tbl st_3447 A0 d911 = true := checkDesubTree_branchS_of rfl d911_tl_ok
private theorem st_3447_ok : ∃ st mv, certSigmaS10Tbl.get 3447 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3447) (mv := MD d911) rfl (checkSigmaMove_desub_of rfl d911_ok)

private def st_3448 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d912_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2163 1 0 0 0 [4,5,7,6,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d912_tl_ok : checkDesubChildren certSigmaS10Tbl st_3448 A0 0 T 0 d912_tl = true := rfl
private def d912 : DesubTree := BS 0 d912_tl
private theorem d912_ok : checkDesubTree certSigmaS10Tbl st_3448 A0 d912 = true := checkDesubTree_branchS_of rfl d912_tl_ok
private theorem st_3448_ok : ∃ st mv, certSigmaS10Tbl.get 3448 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3448) (mv := MD d912) rfl (checkSigmaMove_desub_of rfl d912_ok)

private def st_3449 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 15)
private def d913_tl : List DesubTree := [(DR 0)]
private theorem d913_tl_ok : checkDesubChildren certSigmaS10Tbl st_3449 A0 0 F 8 d913_tl = true := rfl
private def d914_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d914_tl_ok : checkDesubChildren certSigmaS10Tbl st_3449 (A0.setP 0 7) 1 T 7 d914_tl = true := rfl
private def d915_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d915_tl_ok : checkDesubChildren certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 6) 3 F 5 d915_tl = true := rfl
private def d916_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d916_tl_ok : checkDesubChildren certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 7 d916_tl = true := rfl
private def d917_tl : List DesubTree := [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 672 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]
private theorem d917_tl_ok : checkDesubChildren certSigmaS10Tbl st_3449 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 6) 1 F 0 d917_tl = true := rfl
private def d917 : DesubTree := BP 1 d917_tl
private theorem d917_ok : checkDesubTree certSigmaS10Tbl st_3449 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 6) d917 = true := checkDesubTree_branchP_of rfl d917_tl_ok
private def d916_l6 : List DesubTree := d917 :: d916_tl
private theorem d916_l6_ok : checkDesubChildren certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 6 d916_l6 = true := checkDesubChildren_cons_of d917_ok d916_tl_ok
private def d918 : DesubTree := (DG 1 0)
private theorem d918_ok : checkDesubTree certSigmaS10Tbl st_3449 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 5) d918 = true := rfl
private def d916_l5 : List DesubTree := d918 :: d916_l6
private theorem d916_l5_ok : checkDesubChildren certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 5 d916_l5 = true := checkDesubChildren_cons_of d918_ok d916_l6_ok
private def d919 : DesubTree := (DG 1 0)
private theorem d919_ok : checkDesubTree certSigmaS10Tbl st_3449 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 4) d919 = true := rfl
private def d916_l4 : List DesubTree := d919 :: d916_l5
private theorem d916_l4_ok : checkDesubChildren certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 4 d916_l4 = true := checkDesubChildren_cons_of d919_ok d916_l5_ok
private def d920 : DesubTree := (DG 1 0)
private theorem d920_ok : checkDesubTree certSigmaS10Tbl st_3449 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 3) d920 = true := rfl
private def d916_l3 : List DesubTree := d920 :: d916_l4
private theorem d916_l3_ok : checkDesubChildren certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 3 d916_l3 = true := checkDesubChildren_cons_of d920_ok d916_l4_ok
private def d921 : DesubTree := (DG 1 0)
private theorem d921_ok : checkDesubTree certSigmaS10Tbl st_3449 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 2) d921 = true := rfl
private def d916_l2 : List DesubTree := d921 :: d916_l3
private theorem d916_l2_ok : checkDesubChildren certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 2 d916_l2 = true := checkDesubChildren_cons_of d921_ok d916_l3_ok
private def d922 : DesubTree := (DG 1 0)
private theorem d922_ok : checkDesubTree certSigmaS10Tbl st_3449 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 1) d922 = true := rfl
private def d916_l1 : List DesubTree := d922 :: d916_l2
private theorem d916_l1_ok : checkDesubChildren certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 1 d916_l1 = true := checkDesubChildren_cons_of d922_ok d916_l2_ok
private def d923 : DesubTree := (DG 1 0)
private theorem d923_ok : checkDesubTree certSigmaS10Tbl st_3449 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 0) d923 = true := rfl
private def d916_l0 : List DesubTree := d923 :: d916_l1
private theorem d916_l0_ok : checkDesubChildren certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 0 d916_l0 = true := checkDesubChildren_cons_of d923_ok d916_l1_ok
private def d916 : DesubTree := BS 2 d916_l0
private theorem d916_ok : checkDesubTree certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 4) d916 = true := checkDesubTree_branchS_of rfl d916_l0_ok
private def d915_l4 : List DesubTree := d916 :: d915_tl
private theorem d915_l4_ok : checkDesubChildren certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 6) 3 F 4 d915_l4 = true := checkDesubChildren_cons_of d916_ok d915_tl_ok
private def d924 : DesubTree := (DG 5 1)
private theorem d924_ok : checkDesubTree certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 3) d924 = true := rfl
private def d915_l3 : List DesubTree := d924 :: d915_l4
private theorem d915_l3_ok : checkDesubChildren certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 6) 3 F 3 d915_l3 = true := checkDesubChildren_cons_of d924_ok d915_l4_ok
private def d925 : DesubTree := (DG 5 1)
private theorem d925_ok : checkDesubTree certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 2) d925 = true := rfl
private def d915_l2 : List DesubTree := d925 :: d915_l3
private theorem d915_l2_ok : checkDesubChildren certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 6) 3 F 2 d915_l2 = true := checkDesubChildren_cons_of d925_ok d915_l3_ok
private def d926 : DesubTree := (DG 5 1)
private theorem d926_ok : checkDesubTree certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 1) d926 = true := rfl
private def d915_l1 : List DesubTree := d926 :: d915_l2
private theorem d915_l1_ok : checkDesubChildren certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 6) 3 F 1 d915_l1 = true := checkDesubChildren_cons_of d926_ok d915_l2_ok
private def d927 : DesubTree := (DG 5 1)
private theorem d927_ok : checkDesubTree certSigmaS10Tbl st_3449 (((A0.setP 0 7).setS 1 6).setP 3 0) d927 = true := rfl
private def d915_l0 : List DesubTree := d927 :: d915_l1
private theorem d915_l0_ok : checkDesubChildren certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 6) 3 F 0 d915_l0 = true := checkDesubChildren_cons_of d927_ok d915_l1_ok
private def d915 : DesubTree := BP 3 d915_l0
private theorem d915_ok : checkDesubTree certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 6) d915 = true := checkDesubTree_branchP_of rfl d915_l0_ok
private def d914_l6 : List DesubTree := d915 :: d914_tl
private theorem d914_l6_ok : checkDesubChildren certSigmaS10Tbl st_3449 (A0.setP 0 7) 1 T 6 d914_l6 = true := checkDesubChildren_cons_of d915_ok d914_tl_ok
private def d928 : DesubTree := (DG 0 0)
private theorem d928_ok : checkDesubTree certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 5) d928 = true := rfl
private def d914_l5 : List DesubTree := d928 :: d914_l6
private theorem d914_l5_ok : checkDesubChildren certSigmaS10Tbl st_3449 (A0.setP 0 7) 1 T 5 d914_l5 = true := checkDesubChildren_cons_of d928_ok d914_l6_ok
private def d929 : DesubTree := (DG 0 0)
private theorem d929_ok : checkDesubTree certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 4) d929 = true := rfl
private def d914_l4 : List DesubTree := d929 :: d914_l5
private theorem d914_l4_ok : checkDesubChildren certSigmaS10Tbl st_3449 (A0.setP 0 7) 1 T 4 d914_l4 = true := checkDesubChildren_cons_of d929_ok d914_l5_ok
private def d930 : DesubTree := (DG 0 0)
private theorem d930_ok : checkDesubTree certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 3) d930 = true := rfl
private def d914_l3 : List DesubTree := d930 :: d914_l4
private theorem d914_l3_ok : checkDesubChildren certSigmaS10Tbl st_3449 (A0.setP 0 7) 1 T 3 d914_l3 = true := checkDesubChildren_cons_of d930_ok d914_l4_ok
private def d931 : DesubTree := (DG 0 0)
private theorem d931_ok : checkDesubTree certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 2) d931 = true := rfl
private def d914_l2 : List DesubTree := d931 :: d914_l3
private theorem d914_l2_ok : checkDesubChildren certSigmaS10Tbl st_3449 (A0.setP 0 7) 1 T 2 d914_l2 = true := checkDesubChildren_cons_of d931_ok d914_l3_ok
private def d932 : DesubTree := (DG 0 0)
private theorem d932_ok : checkDesubTree certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 1) d932 = true := rfl
private def d914_l1 : List DesubTree := d932 :: d914_l2
private theorem d914_l1_ok : checkDesubChildren certSigmaS10Tbl st_3449 (A0.setP 0 7) 1 T 1 d914_l1 = true := checkDesubChildren_cons_of d932_ok d914_l2_ok
private def d933 : DesubTree := (DG 0 0)
private theorem d933_ok : checkDesubTree certSigmaS10Tbl st_3449 ((A0.setP 0 7).setS 1 0) d933 = true := rfl
private def d914_l0 : List DesubTree := d933 :: d914_l1
private theorem d914_l0_ok : checkDesubChildren certSigmaS10Tbl st_3449 (A0.setP 0 7) 1 T 0 d914_l0 = true := checkDesubChildren_cons_of d933_ok d914_l1_ok
private def d914 : DesubTree := BS 1 d914_l0
private theorem d914_ok : checkDesubTree certSigmaS10Tbl st_3449 (A0.setP 0 7) d914 = true := checkDesubTree_branchS_of rfl d914_l0_ok
private def d913_l7 : List DesubTree := d914 :: d913_tl
private theorem d913_l7_ok : checkDesubChildren certSigmaS10Tbl st_3449 A0 0 F 7 d913_l7 = true := checkDesubChildren_cons_of d914_ok d913_tl_ok
private def d934 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d934_ok : checkDesubTree certSigmaS10Tbl st_3449 (A0.setP 0 6) d934 = true := rfl
private def d913_l6 : List DesubTree := d934 :: d913_l7
private theorem d913_l6_ok : checkDesubChildren certSigmaS10Tbl st_3449 A0 0 F 6 d913_l6 = true := checkDesubChildren_cons_of d934_ok d913_l7_ok
private def d935 : DesubTree := (DR 0)
private theorem d935_ok : checkDesubTree certSigmaS10Tbl st_3449 (A0.setP 0 5) d935 = true := rfl
private def d913_l5 : List DesubTree := d935 :: d913_l6
private theorem d913_l5_ok : checkDesubChildren certSigmaS10Tbl st_3449 A0 0 F 5 d913_l5 = true := checkDesubChildren_cons_of d935_ok d913_l6_ok
private def d936 : DesubTree := (DR 0)
private theorem d936_ok : checkDesubTree certSigmaS10Tbl st_3449 (A0.setP 0 4) d936 = true := rfl
private def d913_l4 : List DesubTree := d936 :: d913_l5
private theorem d913_l4_ok : checkDesubChildren certSigmaS10Tbl st_3449 A0 0 F 4 d913_l4 = true := checkDesubChildren_cons_of d936_ok d913_l5_ok
private def d937 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0)])
private theorem d937_ok : checkDesubTree certSigmaS10Tbl st_3449 (A0.setP 0 3) d937 = true := rfl
private def d913_l3 : List DesubTree := d937 :: d913_l4
private theorem d913_l3_ok : checkDesubChildren certSigmaS10Tbl st_3449 A0 0 F 3 d913_l3 = true := checkDesubChildren_cons_of d937_ok d913_l4_ok
private def d938 : DesubTree := (DR 0)
private theorem d938_ok : checkDesubTree certSigmaS10Tbl st_3449 (A0.setP 0 2) d938 = true := rfl
private def d913_l2 : List DesubTree := d938 :: d913_l3
private theorem d913_l2_ok : checkDesubChildren certSigmaS10Tbl st_3449 A0 0 F 2 d913_l2 = true := checkDesubChildren_cons_of d938_ok d913_l3_ok
private def d939 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)])])
private theorem d939_ok : checkDesubTree certSigmaS10Tbl st_3449 (A0.setP 0 1) d939 = true := rfl
private def d913_l1 : List DesubTree := d939 :: d913_l2
private theorem d913_l1_ok : checkDesubChildren certSigmaS10Tbl st_3449 A0 0 F 1 d913_l1 = true := checkDesubChildren_cons_of d939_ok d913_l2_ok
private def d940 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(BP 3 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d940_ok : checkDesubTree certSigmaS10Tbl st_3449 (A0.setP 0 0) d940 = true := rfl
private def d913_l0 : List DesubTree := d940 :: d913_l1
private theorem d913_l0_ok : checkDesubChildren certSigmaS10Tbl st_3449 A0 0 F 0 d913_l0 = true := checkDesubChildren_cons_of d940_ok d913_l1_ok
private def d913 : DesubTree := BP 0 d913_l0
private theorem d913_ok : checkDesubTree certSigmaS10Tbl st_3449 A0 d913 = true := checkDesubTree_branchP_of rfl d913_l0_ok
private theorem st_3449_ok : ∃ st mv, certSigmaS10Tbl.get 3449 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3449) (mv := MD d913) rfl (checkSigmaMove_desub_of rfl d913_ok)

private def st_3450 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d941_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d941_tl_ok : checkDesubChildren certSigmaS10Tbl st_3450 A0 0 T 7 d941_tl = true := rfl
private def d942_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d942_tl_ok : checkDesubChildren certSigmaS10Tbl st_3450 (A0.setS 0 6) 1 F 5 d942_tl = true := rfl
private def d943_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d943_tl_ok : checkDesubChildren certSigmaS10Tbl st_3450 ((A0.setS 0 6).setP 1 4) 2 T 0 d943_tl = true := rfl
private def d943 : DesubTree := BS 2 d943_tl
private theorem d943_ok : checkDesubTree certSigmaS10Tbl st_3450 ((A0.setS 0 6).setP 1 4) d943 = true := checkDesubTree_branchS_of rfl d943_tl_ok
private def d942_l4 : List DesubTree := d943 :: d942_tl
private theorem d942_l4_ok : checkDesubChildren certSigmaS10Tbl st_3450 (A0.setS 0 6) 1 F 4 d942_l4 = true := checkDesubChildren_cons_of d943_ok d942_tl_ok
private def d944 : DesubTree := (DG 2 1)
private theorem d944_ok : checkDesubTree certSigmaS10Tbl st_3450 ((A0.setS 0 6).setP 1 3) d944 = true := rfl
private def d942_l3 : List DesubTree := d944 :: d942_l4
private theorem d942_l3_ok : checkDesubChildren certSigmaS10Tbl st_3450 (A0.setS 0 6) 1 F 3 d942_l3 = true := checkDesubChildren_cons_of d944_ok d942_l4_ok
private def d945 : DesubTree := (DG 2 1)
private theorem d945_ok : checkDesubTree certSigmaS10Tbl st_3450 ((A0.setS 0 6).setP 1 2) d945 = true := rfl
private def d942_l2 : List DesubTree := d945 :: d942_l3
private theorem d942_l2_ok : checkDesubChildren certSigmaS10Tbl st_3450 (A0.setS 0 6) 1 F 2 d942_l2 = true := checkDesubChildren_cons_of d945_ok d942_l3_ok
private def d946 : DesubTree := (DG 2 1)
private theorem d946_ok : checkDesubTree certSigmaS10Tbl st_3450 ((A0.setS 0 6).setP 1 1) d946 = true := rfl
private def d942_l1 : List DesubTree := d946 :: d942_l2
private theorem d942_l1_ok : checkDesubChildren certSigmaS10Tbl st_3450 (A0.setS 0 6) 1 F 1 d942_l1 = true := checkDesubChildren_cons_of d946_ok d942_l2_ok
private def d947 : DesubTree := (DG 2 1)
private theorem d947_ok : checkDesubTree certSigmaS10Tbl st_3450 ((A0.setS 0 6).setP 1 0) d947 = true := rfl
private def d942_l0 : List DesubTree := d947 :: d942_l1
private theorem d942_l0_ok : checkDesubChildren certSigmaS10Tbl st_3450 (A0.setS 0 6) 1 F 0 d942_l0 = true := checkDesubChildren_cons_of d947_ok d942_l1_ok
private def d942 : DesubTree := BP 1 d942_l0
private theorem d942_ok : checkDesubTree certSigmaS10Tbl st_3450 (A0.setS 0 6) d942 = true := checkDesubTree_branchP_of rfl d942_l0_ok
private def d941_l6 : List DesubTree := d942 :: d941_tl
private theorem d941_l6_ok : checkDesubChildren certSigmaS10Tbl st_3450 A0 0 T 6 d941_l6 = true := checkDesubChildren_cons_of d942_ok d941_tl_ok
private def d948 : DesubTree := (DL 0)
private theorem d948_ok : checkDesubTree certSigmaS10Tbl st_3450 (A0.setS 0 5) d948 = true := rfl
private def d941_l5 : List DesubTree := d948 :: d941_l6
private theorem d941_l5_ok : checkDesubChildren certSigmaS10Tbl st_3450 A0 0 T 5 d941_l5 = true := checkDesubChildren_cons_of d948_ok d941_l6_ok
private def d949 : DesubTree := (DL 0)
private theorem d949_ok : checkDesubTree certSigmaS10Tbl st_3450 (A0.setS 0 4) d949 = true := rfl
private def d941_l4 : List DesubTree := d949 :: d941_l5
private theorem d941_l4_ok : checkDesubChildren certSigmaS10Tbl st_3450 A0 0 T 4 d941_l4 = true := checkDesubChildren_cons_of d949_ok d941_l5_ok
private def d950 : DesubTree := (DL 0)
private theorem d950_ok : checkDesubTree certSigmaS10Tbl st_3450 (A0.setS 0 3) d950 = true := rfl
private def d941_l3 : List DesubTree := d950 :: d941_l4
private theorem d941_l3_ok : checkDesubChildren certSigmaS10Tbl st_3450 A0 0 T 3 d941_l3 = true := checkDesubChildren_cons_of d950_ok d941_l4_ok
private def d951 : DesubTree := (DL 0)
private theorem d951_ok : checkDesubTree certSigmaS10Tbl st_3450 (A0.setS 0 2) d951 = true := rfl
private def d941_l2 : List DesubTree := d951 :: d941_l3
private theorem d941_l2_ok : checkDesubChildren certSigmaS10Tbl st_3450 A0 0 T 2 d941_l2 = true := checkDesubChildren_cons_of d951_ok d941_l3_ok
private def d952 : DesubTree := (DL 0)
private theorem d952_ok : checkDesubTree certSigmaS10Tbl st_3450 (A0.setS 0 1) d952 = true := rfl
private def d941_l1 : List DesubTree := d952 :: d941_l2
private theorem d941_l1_ok : checkDesubChildren certSigmaS10Tbl st_3450 A0 0 T 1 d941_l1 = true := checkDesubChildren_cons_of d952_ok d941_l2_ok
private def d953 : DesubTree := (DL 0)
private theorem d953_ok : checkDesubTree certSigmaS10Tbl st_3450 (A0.setS 0 0) d953 = true := rfl
private def d941_l0 : List DesubTree := d953 :: d941_l1
private theorem d941_l0_ok : checkDesubChildren certSigmaS10Tbl st_3450 A0 0 T 0 d941_l0 = true := checkDesubChildren_cons_of d953_ok d941_l1_ok
private def d941 : DesubTree := BS 0 d941_l0
private theorem d941_ok : checkDesubTree certSigmaS10Tbl st_3450 A0 d941 = true := checkDesubTree_branchS_of rfl d941_l0_ok
private theorem st_3450_ok : ∃ st mv, certSigmaS10Tbl.get 3450 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3450) (mv := MD d941) rfl (checkSigmaMove_desub_of rfl d941_ok)

private def st_3451 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d954_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d954_tl_ok : checkDesubChildren certSigmaS10Tbl st_3451 A0 0 T 7 d954_tl = true := rfl
private def d955_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d955_tl_ok : checkDesubChildren certSigmaS10Tbl st_3451 (A0.setS 0 6) 1 F 5 d955_tl = true := rfl
private def d956_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 798 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d956_tl_ok : checkDesubChildren certSigmaS10Tbl st_3451 ((A0.setS 0 6).setP 1 4) 2 T 0 d956_tl = true := rfl
private def d956 : DesubTree := BS 2 d956_tl
private theorem d956_ok : checkDesubTree certSigmaS10Tbl st_3451 ((A0.setS 0 6).setP 1 4) d956 = true := checkDesubTree_branchS_of rfl d956_tl_ok
private def d955_l4 : List DesubTree := d956 :: d955_tl
private theorem d955_l4_ok : checkDesubChildren certSigmaS10Tbl st_3451 (A0.setS 0 6) 1 F 4 d955_l4 = true := checkDesubChildren_cons_of d956_ok d955_tl_ok
private def d957 : DesubTree := (DG 2 1)
private theorem d957_ok : checkDesubTree certSigmaS10Tbl st_3451 ((A0.setS 0 6).setP 1 3) d957 = true := rfl
private def d955_l3 : List DesubTree := d957 :: d955_l4
private theorem d955_l3_ok : checkDesubChildren certSigmaS10Tbl st_3451 (A0.setS 0 6) 1 F 3 d955_l3 = true := checkDesubChildren_cons_of d957_ok d955_l4_ok
private def d958 : DesubTree := (DG 2 1)
private theorem d958_ok : checkDesubTree certSigmaS10Tbl st_3451 ((A0.setS 0 6).setP 1 2) d958 = true := rfl
private def d955_l2 : List DesubTree := d958 :: d955_l3
private theorem d955_l2_ok : checkDesubChildren certSigmaS10Tbl st_3451 (A0.setS 0 6) 1 F 2 d955_l2 = true := checkDesubChildren_cons_of d958_ok d955_l3_ok
private def d959 : DesubTree := (DG 2 1)
private theorem d959_ok : checkDesubTree certSigmaS10Tbl st_3451 ((A0.setS 0 6).setP 1 1) d959 = true := rfl
private def d955_l1 : List DesubTree := d959 :: d955_l2
private theorem d955_l1_ok : checkDesubChildren certSigmaS10Tbl st_3451 (A0.setS 0 6) 1 F 1 d955_l1 = true := checkDesubChildren_cons_of d959_ok d955_l2_ok
private def d960 : DesubTree := (DG 2 1)
private theorem d960_ok : checkDesubTree certSigmaS10Tbl st_3451 ((A0.setS 0 6).setP 1 0) d960 = true := rfl
private def d955_l0 : List DesubTree := d960 :: d955_l1
private theorem d955_l0_ok : checkDesubChildren certSigmaS10Tbl st_3451 (A0.setS 0 6) 1 F 0 d955_l0 = true := checkDesubChildren_cons_of d960_ok d955_l1_ok
private def d955 : DesubTree := BP 1 d955_l0
private theorem d955_ok : checkDesubTree certSigmaS10Tbl st_3451 (A0.setS 0 6) d955 = true := checkDesubTree_branchP_of rfl d955_l0_ok
private def d954_l6 : List DesubTree := d955 :: d954_tl
private theorem d954_l6_ok : checkDesubChildren certSigmaS10Tbl st_3451 A0 0 T 6 d954_l6 = true := checkDesubChildren_cons_of d955_ok d954_tl_ok
private def d961 : DesubTree := (DL 0)
private theorem d961_ok : checkDesubTree certSigmaS10Tbl st_3451 (A0.setS 0 5) d961 = true := rfl
private def d954_l5 : List DesubTree := d961 :: d954_l6
private theorem d954_l5_ok : checkDesubChildren certSigmaS10Tbl st_3451 A0 0 T 5 d954_l5 = true := checkDesubChildren_cons_of d961_ok d954_l6_ok
private def d962 : DesubTree := (DL 0)
private theorem d962_ok : checkDesubTree certSigmaS10Tbl st_3451 (A0.setS 0 4) d962 = true := rfl
private def d954_l4 : List DesubTree := d962 :: d954_l5
private theorem d954_l4_ok : checkDesubChildren certSigmaS10Tbl st_3451 A0 0 T 4 d954_l4 = true := checkDesubChildren_cons_of d962_ok d954_l5_ok
private def d963 : DesubTree := (DL 0)
private theorem d963_ok : checkDesubTree certSigmaS10Tbl st_3451 (A0.setS 0 3) d963 = true := rfl
private def d954_l3 : List DesubTree := d963 :: d954_l4
private theorem d954_l3_ok : checkDesubChildren certSigmaS10Tbl st_3451 A0 0 T 3 d954_l3 = true := checkDesubChildren_cons_of d963_ok d954_l4_ok
private def d964 : DesubTree := (DL 0)
private theorem d964_ok : checkDesubTree certSigmaS10Tbl st_3451 (A0.setS 0 2) d964 = true := rfl
private def d954_l2 : List DesubTree := d964 :: d954_l3
private theorem d954_l2_ok : checkDesubChildren certSigmaS10Tbl st_3451 A0 0 T 2 d954_l2 = true := checkDesubChildren_cons_of d964_ok d954_l3_ok
private def d965 : DesubTree := (DL 0)
private theorem d965_ok : checkDesubTree certSigmaS10Tbl st_3451 (A0.setS 0 1) d965 = true := rfl
private def d954_l1 : List DesubTree := d965 :: d954_l2
private theorem d954_l1_ok : checkDesubChildren certSigmaS10Tbl st_3451 A0 0 T 1 d954_l1 = true := checkDesubChildren_cons_of d965_ok d954_l2_ok
private def d966 : DesubTree := (DL 0)
private theorem d966_ok : checkDesubTree certSigmaS10Tbl st_3451 (A0.setS 0 0) d966 = true := rfl
private def d954_l0 : List DesubTree := d966 :: d954_l1
private theorem d954_l0_ok : checkDesubChildren certSigmaS10Tbl st_3451 A0 0 T 0 d954_l0 = true := checkDesubChildren_cons_of d966_ok d954_l1_ok
private def d954 : DesubTree := BS 0 d954_l0
private theorem d954_ok : checkDesubTree certSigmaS10Tbl st_3451 A0 d954 = true := checkDesubTree_branchS_of rfl d954_l0_ok
private theorem st_3451_ok : ∃ st mv, certSigmaS10Tbl.get 3451 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3451) (mv := MD d954) rfl (checkSigmaMove_desub_of rfl d954_ok)

private def st_3452 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d967_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d967_tl_ok : checkDesubChildren certSigmaS10Tbl st_3452 A0 0 T 7 d967_tl = true := rfl
private def d968_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d968_tl_ok : checkDesubChildren certSigmaS10Tbl st_3452 (A0.setS 0 6) 2 F 5 d968_tl = true := rfl
private def d969_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 712 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d969_tl_ok : checkDesubChildren certSigmaS10Tbl st_3452 ((A0.setS 0 6).setP 2 4) 1 T 0 d969_tl = true := rfl
private def d969 : DesubTree := BS 1 d969_tl
private theorem d969_ok : checkDesubTree certSigmaS10Tbl st_3452 ((A0.setS 0 6).setP 2 4) d969 = true := checkDesubTree_branchS_of rfl d969_tl_ok
private def d968_l4 : List DesubTree := d969 :: d968_tl
private theorem d968_l4_ok : checkDesubChildren certSigmaS10Tbl st_3452 (A0.setS 0 6) 2 F 4 d968_l4 = true := checkDesubChildren_cons_of d969_ok d968_tl_ok
private def d970 : DesubTree := (DG 3 1)
private theorem d970_ok : checkDesubTree certSigmaS10Tbl st_3452 ((A0.setS 0 6).setP 2 3) d970 = true := rfl
private def d968_l3 : List DesubTree := d970 :: d968_l4
private theorem d968_l3_ok : checkDesubChildren certSigmaS10Tbl st_3452 (A0.setS 0 6) 2 F 3 d968_l3 = true := checkDesubChildren_cons_of d970_ok d968_l4_ok
private def d971 : DesubTree := (DG 3 1)
private theorem d971_ok : checkDesubTree certSigmaS10Tbl st_3452 ((A0.setS 0 6).setP 2 2) d971 = true := rfl
private def d968_l2 : List DesubTree := d971 :: d968_l3
private theorem d968_l2_ok : checkDesubChildren certSigmaS10Tbl st_3452 (A0.setS 0 6) 2 F 2 d968_l2 = true := checkDesubChildren_cons_of d971_ok d968_l3_ok
private def d972 : DesubTree := (DG 3 1)
private theorem d972_ok : checkDesubTree certSigmaS10Tbl st_3452 ((A0.setS 0 6).setP 2 1) d972 = true := rfl
private def d968_l1 : List DesubTree := d972 :: d968_l2
private theorem d968_l1_ok : checkDesubChildren certSigmaS10Tbl st_3452 (A0.setS 0 6) 2 F 1 d968_l1 = true := checkDesubChildren_cons_of d972_ok d968_l2_ok
private def d973 : DesubTree := (DG 3 1)
private theorem d973_ok : checkDesubTree certSigmaS10Tbl st_3452 ((A0.setS 0 6).setP 2 0) d973 = true := rfl
private def d968_l0 : List DesubTree := d973 :: d968_l1
private theorem d968_l0_ok : checkDesubChildren certSigmaS10Tbl st_3452 (A0.setS 0 6) 2 F 0 d968_l0 = true := checkDesubChildren_cons_of d973_ok d968_l1_ok
private def d968 : DesubTree := BP 2 d968_l0
private theorem d968_ok : checkDesubTree certSigmaS10Tbl st_3452 (A0.setS 0 6) d968 = true := checkDesubTree_branchP_of rfl d968_l0_ok
private def d967_l6 : List DesubTree := d968 :: d967_tl
private theorem d967_l6_ok : checkDesubChildren certSigmaS10Tbl st_3452 A0 0 T 6 d967_l6 = true := checkDesubChildren_cons_of d968_ok d967_tl_ok
private def d974 : DesubTree := (DL 0)
private theorem d974_ok : checkDesubTree certSigmaS10Tbl st_3452 (A0.setS 0 5) d974 = true := rfl
private def d967_l5 : List DesubTree := d974 :: d967_l6
private theorem d967_l5_ok : checkDesubChildren certSigmaS10Tbl st_3452 A0 0 T 5 d967_l5 = true := checkDesubChildren_cons_of d974_ok d967_l6_ok
private def d975 : DesubTree := (DL 0)
private theorem d975_ok : checkDesubTree certSigmaS10Tbl st_3452 (A0.setS 0 4) d975 = true := rfl
private def d967_l4 : List DesubTree := d975 :: d967_l5
private theorem d967_l4_ok : checkDesubChildren certSigmaS10Tbl st_3452 A0 0 T 4 d967_l4 = true := checkDesubChildren_cons_of d975_ok d967_l5_ok
private def d976 : DesubTree := (DL 0)
private theorem d976_ok : checkDesubTree certSigmaS10Tbl st_3452 (A0.setS 0 3) d976 = true := rfl
private def d967_l3 : List DesubTree := d976 :: d967_l4
private theorem d967_l3_ok : checkDesubChildren certSigmaS10Tbl st_3452 A0 0 T 3 d967_l3 = true := checkDesubChildren_cons_of d976_ok d967_l4_ok
private def d977 : DesubTree := (DL 0)
private theorem d977_ok : checkDesubTree certSigmaS10Tbl st_3452 (A0.setS 0 2) d977 = true := rfl
private def d967_l2 : List DesubTree := d977 :: d967_l3
private theorem d967_l2_ok : checkDesubChildren certSigmaS10Tbl st_3452 A0 0 T 2 d967_l2 = true := checkDesubChildren_cons_of d977_ok d967_l3_ok
private def d978 : DesubTree := (DL 0)
private theorem d978_ok : checkDesubTree certSigmaS10Tbl st_3452 (A0.setS 0 1) d978 = true := rfl
private def d967_l1 : List DesubTree := d978 :: d967_l2
private theorem d967_l1_ok : checkDesubChildren certSigmaS10Tbl st_3452 A0 0 T 1 d967_l1 = true := checkDesubChildren_cons_of d978_ok d967_l2_ok
private def d979 : DesubTree := (DL 0)
private theorem d979_ok : checkDesubTree certSigmaS10Tbl st_3452 (A0.setS 0 0) d979 = true := rfl
private def d967_l0 : List DesubTree := d979 :: d967_l1
private theorem d967_l0_ok : checkDesubChildren certSigmaS10Tbl st_3452 A0 0 T 0 d967_l0 = true := checkDesubChildren_cons_of d979_ok d967_l1_ok
private def d967 : DesubTree := BS 0 d967_l0
private theorem d967_ok : checkDesubTree certSigmaS10Tbl st_3452 A0 d967 = true := checkDesubTree_branchS_of rfl d967_l0_ok
private theorem st_3452_ok : ∃ st mv, certSigmaS10Tbl.get 3452 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3452) (mv := MD d967) rfl (checkSigmaMove_desub_of rfl d967_ok)

private def st_3453 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d980_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 806 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d980_tl_ok : checkDesubChildren certSigmaS10Tbl st_3453 A0 0 T 0 d980_tl = true := rfl
private def d980 : DesubTree := BS 0 d980_tl
private theorem d980_ok : checkDesubTree certSigmaS10Tbl st_3453 A0 d980 = true := checkDesubTree_branchS_of rfl d980_tl_ok
private theorem st_3453_ok : ∃ st mv, certSigmaS10Tbl.get 3453 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3453) (mv := MD d980) rfl (checkSigmaMove_desub_of rfl d980_ok)

private def st_3454 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d981_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d981_tl_ok : checkDesubChildren certSigmaS10Tbl st_3454 A0 0 T 0 d981_tl = true := rfl
private def d981 : DesubTree := BS 0 d981_tl
private theorem d981_ok : checkDesubTree certSigmaS10Tbl st_3454 A0 d981 = true := checkDesubTree_branchS_of rfl d981_tl_ok
private theorem st_3454_ok : ∃ st mv, certSigmaS10Tbl.get 3454 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3454) (mv := MD d981) rfl (checkSigmaMove_desub_of rfl d981_ok)

private def st_3455 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d982_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d982_tl_ok : checkDesubChildren certSigmaS10Tbl st_3455 A0 0 T 7 d982_tl = true := rfl
private def d983_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d983_tl_ok : checkDesubChildren certSigmaS10Tbl st_3455 (A0.setS 0 6) 2 F 5 d983_tl = true := rfl
private def d984_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3740 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d984_tl_ok : checkDesubChildren certSigmaS10Tbl st_3455 ((A0.setS 0 6).setP 2 4) 1 T 0 d984_tl = true := rfl
private def d984 : DesubTree := BS 1 d984_tl
private theorem d984_ok : checkDesubTree certSigmaS10Tbl st_3455 ((A0.setS 0 6).setP 2 4) d984 = true := checkDesubTree_branchS_of rfl d984_tl_ok
private def d983_l4 : List DesubTree := d984 :: d983_tl
private theorem d983_l4_ok : checkDesubChildren certSigmaS10Tbl st_3455 (A0.setS 0 6) 2 F 4 d983_l4 = true := checkDesubChildren_cons_of d984_ok d983_tl_ok
private def d985 : DesubTree := (DG 3 1)
private theorem d985_ok : checkDesubTree certSigmaS10Tbl st_3455 ((A0.setS 0 6).setP 2 3) d985 = true := rfl
private def d983_l3 : List DesubTree := d985 :: d983_l4
private theorem d983_l3_ok : checkDesubChildren certSigmaS10Tbl st_3455 (A0.setS 0 6) 2 F 3 d983_l3 = true := checkDesubChildren_cons_of d985_ok d983_l4_ok
private def d986 : DesubTree := (DG 3 1)
private theorem d986_ok : checkDesubTree certSigmaS10Tbl st_3455 ((A0.setS 0 6).setP 2 2) d986 = true := rfl
private def d983_l2 : List DesubTree := d986 :: d983_l3
private theorem d983_l2_ok : checkDesubChildren certSigmaS10Tbl st_3455 (A0.setS 0 6) 2 F 2 d983_l2 = true := checkDesubChildren_cons_of d986_ok d983_l3_ok
private def d987 : DesubTree := (DG 3 1)
private theorem d987_ok : checkDesubTree certSigmaS10Tbl st_3455 ((A0.setS 0 6).setP 2 1) d987 = true := rfl
private def d983_l1 : List DesubTree := d987 :: d983_l2
private theorem d983_l1_ok : checkDesubChildren certSigmaS10Tbl st_3455 (A0.setS 0 6) 2 F 1 d983_l1 = true := checkDesubChildren_cons_of d987_ok d983_l2_ok
private def d988 : DesubTree := (DG 3 1)
private theorem d988_ok : checkDesubTree certSigmaS10Tbl st_3455 ((A0.setS 0 6).setP 2 0) d988 = true := rfl
private def d983_l0 : List DesubTree := d988 :: d983_l1
private theorem d983_l0_ok : checkDesubChildren certSigmaS10Tbl st_3455 (A0.setS 0 6) 2 F 0 d983_l0 = true := checkDesubChildren_cons_of d988_ok d983_l1_ok
private def d983 : DesubTree := BP 2 d983_l0
private theorem d983_ok : checkDesubTree certSigmaS10Tbl st_3455 (A0.setS 0 6) d983 = true := checkDesubTree_branchP_of rfl d983_l0_ok
private def d982_l6 : List DesubTree := d983 :: d982_tl
private theorem d982_l6_ok : checkDesubChildren certSigmaS10Tbl st_3455 A0 0 T 6 d982_l6 = true := checkDesubChildren_cons_of d983_ok d982_tl_ok
private def d989 : DesubTree := (DL 0)
private theorem d989_ok : checkDesubTree certSigmaS10Tbl st_3455 (A0.setS 0 5) d989 = true := rfl
private def d982_l5 : List DesubTree := d989 :: d982_l6
private theorem d982_l5_ok : checkDesubChildren certSigmaS10Tbl st_3455 A0 0 T 5 d982_l5 = true := checkDesubChildren_cons_of d989_ok d982_l6_ok
private def d990 : DesubTree := (DL 0)
private theorem d990_ok : checkDesubTree certSigmaS10Tbl st_3455 (A0.setS 0 4) d990 = true := rfl
private def d982_l4 : List DesubTree := d990 :: d982_l5
private theorem d982_l4_ok : checkDesubChildren certSigmaS10Tbl st_3455 A0 0 T 4 d982_l4 = true := checkDesubChildren_cons_of d990_ok d982_l5_ok
private def d991 : DesubTree := (DL 0)
private theorem d991_ok : checkDesubTree certSigmaS10Tbl st_3455 (A0.setS 0 3) d991 = true := rfl
private def d982_l3 : List DesubTree := d991 :: d982_l4
private theorem d982_l3_ok : checkDesubChildren certSigmaS10Tbl st_3455 A0 0 T 3 d982_l3 = true := checkDesubChildren_cons_of d991_ok d982_l4_ok
private def d992 : DesubTree := (DL 0)
private theorem d992_ok : checkDesubTree certSigmaS10Tbl st_3455 (A0.setS 0 2) d992 = true := rfl
private def d982_l2 : List DesubTree := d992 :: d982_l3
private theorem d982_l2_ok : checkDesubChildren certSigmaS10Tbl st_3455 A0 0 T 2 d982_l2 = true := checkDesubChildren_cons_of d992_ok d982_l3_ok
private def d993 : DesubTree := (DL 0)
private theorem d993_ok : checkDesubTree certSigmaS10Tbl st_3455 (A0.setS 0 1) d993 = true := rfl
private def d982_l1 : List DesubTree := d993 :: d982_l2
private theorem d982_l1_ok : checkDesubChildren certSigmaS10Tbl st_3455 A0 0 T 1 d982_l1 = true := checkDesubChildren_cons_of d993_ok d982_l2_ok
private def d994 : DesubTree := (DL 0)
private theorem d994_ok : checkDesubTree certSigmaS10Tbl st_3455 (A0.setS 0 0) d994 = true := rfl
private def d982_l0 : List DesubTree := d994 :: d982_l1
private theorem d982_l0_ok : checkDesubChildren certSigmaS10Tbl st_3455 A0 0 T 0 d982_l0 = true := checkDesubChildren_cons_of d994_ok d982_l1_ok
private def d982 : DesubTree := BS 0 d982_l0
private theorem d982_ok : checkDesubTree certSigmaS10Tbl st_3455 A0 d982 = true := checkDesubTree_branchS_of rfl d982_l0_ok
private theorem st_3455_ok : ∃ st mv, certSigmaS10Tbl.get 3455 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3455) (mv := MD d982) rfl (checkSigmaMove_desub_of rfl d982_ok)

private def st_3456 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d995_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3775 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d995_tl_ok : checkDesubChildren certSigmaS10Tbl st_3456 A0 0 T 0 d995_tl = true := rfl
private def d995 : DesubTree := BS 0 d995_tl
private theorem d995_ok : checkDesubTree certSigmaS10Tbl st_3456 A0 d995 = true := checkDesubTree_branchS_of rfl d995_tl_ok
private theorem st_3456_ok : ∃ st mv, certSigmaS10Tbl.get 3456 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3456) (mv := MD d995) rfl (checkSigmaMove_desub_of rfl d995_ok)

private def st_3457 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d996_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d996_tl_ok : checkDesubChildren certSigmaS10Tbl st_3457 A0 0 T 7 d996_tl = true := rfl
private def d997_tl : List DesubTree := [(DG 2 1)]
private theorem d997_tl_ok : checkDesubChildren certSigmaS10Tbl st_3457 (A0.setS 0 6) 1 F 8 d997_tl = true := rfl
private def d998_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 709 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d998_tl_ok : checkDesubChildren certSigmaS10Tbl st_3457 ((A0.setS 0 6).setP 1 7) 2 T 0 d998_tl = true := rfl
private def d998 : DesubTree := BS 2 d998_tl
private theorem d998_ok : checkDesubTree certSigmaS10Tbl st_3457 ((A0.setS 0 6).setP 1 7) d998 = true := checkDesubTree_branchS_of rfl d998_tl_ok
private def d997_l7 : List DesubTree := d998 :: d997_tl
private theorem d997_l7_ok : checkDesubChildren certSigmaS10Tbl st_3457 (A0.setS 0 6) 1 F 7 d997_l7 = true := checkDesubChildren_cons_of d998_ok d997_tl_ok
private def d999 : DesubTree := (DG 2 1)
private theorem d999_ok : checkDesubTree certSigmaS10Tbl st_3457 ((A0.setS 0 6).setP 1 6) d999 = true := rfl
private def d997_l6 : List DesubTree := d999 :: d997_l7
private theorem d997_l6_ok : checkDesubChildren certSigmaS10Tbl st_3457 (A0.setS 0 6) 1 F 6 d997_l6 = true := checkDesubChildren_cons_of d999_ok d997_l7_ok
private def d1000 : DesubTree := (DG 2 1)
private theorem d1000_ok : checkDesubTree certSigmaS10Tbl st_3457 ((A0.setS 0 6).setP 1 5) d1000 = true := rfl
private def d997_l5 : List DesubTree := d1000 :: d997_l6
private theorem d997_l5_ok : checkDesubChildren certSigmaS10Tbl st_3457 (A0.setS 0 6) 1 F 5 d997_l5 = true := checkDesubChildren_cons_of d1000_ok d997_l6_ok
private def d1001 : DesubTree := (DG 2 1)
private theorem d1001_ok : checkDesubTree certSigmaS10Tbl st_3457 ((A0.setS 0 6).setP 1 4) d1001 = true := rfl
private def d997_l4 : List DesubTree := d1001 :: d997_l5
private theorem d997_l4_ok : checkDesubChildren certSigmaS10Tbl st_3457 (A0.setS 0 6) 1 F 4 d997_l4 = true := checkDesubChildren_cons_of d1001_ok d997_l5_ok
private def d1002 : DesubTree := (DG 2 1)
private theorem d1002_ok : checkDesubTree certSigmaS10Tbl st_3457 ((A0.setS 0 6).setP 1 3) d1002 = true := rfl
private def d997_l3 : List DesubTree := d1002 :: d997_l4
private theorem d997_l3_ok : checkDesubChildren certSigmaS10Tbl st_3457 (A0.setS 0 6) 1 F 3 d997_l3 = true := checkDesubChildren_cons_of d1002_ok d997_l4_ok
private def d1003 : DesubTree := (DG 2 1)
private theorem d1003_ok : checkDesubTree certSigmaS10Tbl st_3457 ((A0.setS 0 6).setP 1 2) d1003 = true := rfl
private def d997_l2 : List DesubTree := d1003 :: d997_l3
private theorem d997_l2_ok : checkDesubChildren certSigmaS10Tbl st_3457 (A0.setS 0 6) 1 F 2 d997_l2 = true := checkDesubChildren_cons_of d1003_ok d997_l3_ok
private def d1004 : DesubTree := (DG 2 1)
private theorem d1004_ok : checkDesubTree certSigmaS10Tbl st_3457 ((A0.setS 0 6).setP 1 1) d1004 = true := rfl
private def d997_l1 : List DesubTree := d1004 :: d997_l2
private theorem d997_l1_ok : checkDesubChildren certSigmaS10Tbl st_3457 (A0.setS 0 6) 1 F 1 d997_l1 = true := checkDesubChildren_cons_of d1004_ok d997_l2_ok
private def d1005 : DesubTree := (DG 2 1)
private theorem d1005_ok : checkDesubTree certSigmaS10Tbl st_3457 ((A0.setS 0 6).setP 1 0) d1005 = true := rfl
private def d997_l0 : List DesubTree := d1005 :: d997_l1
private theorem d997_l0_ok : checkDesubChildren certSigmaS10Tbl st_3457 (A0.setS 0 6) 1 F 0 d997_l0 = true := checkDesubChildren_cons_of d1005_ok d997_l1_ok
private def d997 : DesubTree := BP 1 d997_l0
private theorem d997_ok : checkDesubTree certSigmaS10Tbl st_3457 (A0.setS 0 6) d997 = true := checkDesubTree_branchP_of rfl d997_l0_ok
private def d996_l6 : List DesubTree := d997 :: d996_tl
private theorem d996_l6_ok : checkDesubChildren certSigmaS10Tbl st_3457 A0 0 T 6 d996_l6 = true := checkDesubChildren_cons_of d997_ok d996_tl_ok
private def d1006 : DesubTree := (DL 0)
private theorem d1006_ok : checkDesubTree certSigmaS10Tbl st_3457 (A0.setS 0 5) d1006 = true := rfl
private def d996_l5 : List DesubTree := d1006 :: d996_l6
private theorem d996_l5_ok : checkDesubChildren certSigmaS10Tbl st_3457 A0 0 T 5 d996_l5 = true := checkDesubChildren_cons_of d1006_ok d996_l6_ok
private def d1007 : DesubTree := (DL 0)
private theorem d1007_ok : checkDesubTree certSigmaS10Tbl st_3457 (A0.setS 0 4) d1007 = true := rfl
private def d996_l4 : List DesubTree := d1007 :: d996_l5
private theorem d996_l4_ok : checkDesubChildren certSigmaS10Tbl st_3457 A0 0 T 4 d996_l4 = true := checkDesubChildren_cons_of d1007_ok d996_l5_ok
private def d1008 : DesubTree := (DL 0)
private theorem d1008_ok : checkDesubTree certSigmaS10Tbl st_3457 (A0.setS 0 3) d1008 = true := rfl
private def d996_l3 : List DesubTree := d1008 :: d996_l4
private theorem d996_l3_ok : checkDesubChildren certSigmaS10Tbl st_3457 A0 0 T 3 d996_l3 = true := checkDesubChildren_cons_of d1008_ok d996_l4_ok
private def d1009 : DesubTree := (DL 0)
private theorem d1009_ok : checkDesubTree certSigmaS10Tbl st_3457 (A0.setS 0 2) d1009 = true := rfl
private def d996_l2 : List DesubTree := d1009 :: d996_l3
private theorem d996_l2_ok : checkDesubChildren certSigmaS10Tbl st_3457 A0 0 T 2 d996_l2 = true := checkDesubChildren_cons_of d1009_ok d996_l3_ok
private def d1010 : DesubTree := (DL 0)
private theorem d1010_ok : checkDesubTree certSigmaS10Tbl st_3457 (A0.setS 0 1) d1010 = true := rfl
private def d996_l1 : List DesubTree := d1010 :: d996_l2
private theorem d996_l1_ok : checkDesubChildren certSigmaS10Tbl st_3457 A0 0 T 1 d996_l1 = true := checkDesubChildren_cons_of d1010_ok d996_l2_ok
private def d1011 : DesubTree := (DL 0)
private theorem d1011_ok : checkDesubTree certSigmaS10Tbl st_3457 (A0.setS 0 0) d1011 = true := rfl
private def d996_l0 : List DesubTree := d1011 :: d996_l1
private theorem d996_l0_ok : checkDesubChildren certSigmaS10Tbl st_3457 A0 0 T 0 d996_l0 = true := checkDesubChildren_cons_of d1011_ok d996_l1_ok
private def d996 : DesubTree := BS 0 d996_l0
private theorem d996_ok : checkDesubTree certSigmaS10Tbl st_3457 A0 d996 = true := checkDesubTree_branchS_of rfl d996_l0_ok
private theorem st_3457_ok : ∃ st mv, certSigmaS10Tbl.get 3457 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3457) (mv := MD d996) rfl (checkSigmaMove_desub_of rfl d996_ok)

private def st_3458 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d1012_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 786 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1012_tl_ok : checkDesubChildren certSigmaS10Tbl st_3458 A0 0 T 0 d1012_tl = true := rfl
private def d1012 : DesubTree := BS 0 d1012_tl
private theorem d1012_ok : checkDesubTree certSigmaS10Tbl st_3458 A0 d1012 = true := checkDesubTree_branchS_of rfl d1012_tl_ok
private theorem st_3458_ok : ∃ st mv, certSigmaS10Tbl.get 3458 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3458) (mv := MD d1012) rfl (checkSigmaMove_desub_of rfl d1012_ok)

private def st_3459 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d1013_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3750 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1013_tl_ok : checkDesubChildren certSigmaS10Tbl st_3459 A0 0 T 0 d1013_tl = true := rfl
private def d1013 : DesubTree := BS 0 d1013_tl
private theorem d1013_ok : checkDesubTree certSigmaS10Tbl st_3459 A0 d1013 = true := checkDesubTree_branchS_of rfl d1013_tl_ok
private theorem st_3459_ok : ∃ st mv, certSigmaS10Tbl.get 3459 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3459) (mv := MD d1013) rfl (checkSigmaMove_desub_of rfl d1013_ok)

private def st_3460 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d1014_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3724 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1014_tl_ok : checkDesubChildren certSigmaS10Tbl st_3460 A0 0 T 0 d1014_tl = true := rfl
private def d1014 : DesubTree := BS 0 d1014_tl
private theorem d1014_ok : checkDesubTree certSigmaS10Tbl st_3460 A0 d1014 = true := checkDesubTree_branchS_of rfl d1014_tl_ok
private theorem st_3460_ok : ∃ st mv, certSigmaS10Tbl.get 3460 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3460) (mv := MD d1014) rfl (checkSigmaMove_desub_of rfl d1014_ok)

private def sl12 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3753 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 3461 sl12 = true := rfl

private def st_3462 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d1015_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1015_tl_ok : checkDesubChildren certSigmaS10Tbl st_3462 A0 0 T 7 d1015_tl = true := rfl
private def d1016_tl : List DesubTree := [(DG 2 1)]
private theorem d1016_tl_ok : checkDesubChildren certSigmaS10Tbl st_3462 (A0.setS 0 6) 1 F 8 d1016_tl = true := rfl
private def d1017_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3737 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d1017_tl_ok : checkDesubChildren certSigmaS10Tbl st_3462 ((A0.setS 0 6).setP 1 7) 2 T 0 d1017_tl = true := rfl
private def d1017 : DesubTree := BS 2 d1017_tl
private theorem d1017_ok : checkDesubTree certSigmaS10Tbl st_3462 ((A0.setS 0 6).setP 1 7) d1017 = true := checkDesubTree_branchS_of rfl d1017_tl_ok
private def d1016_l7 : List DesubTree := d1017 :: d1016_tl
private theorem d1016_l7_ok : checkDesubChildren certSigmaS10Tbl st_3462 (A0.setS 0 6) 1 F 7 d1016_l7 = true := checkDesubChildren_cons_of d1017_ok d1016_tl_ok
private def d1018 : DesubTree := (DG 2 1)
private theorem d1018_ok : checkDesubTree certSigmaS10Tbl st_3462 ((A0.setS 0 6).setP 1 6) d1018 = true := rfl
private def d1016_l6 : List DesubTree := d1018 :: d1016_l7
private theorem d1016_l6_ok : checkDesubChildren certSigmaS10Tbl st_3462 (A0.setS 0 6) 1 F 6 d1016_l6 = true := checkDesubChildren_cons_of d1018_ok d1016_l7_ok
private def d1019 : DesubTree := (DG 2 1)
private theorem d1019_ok : checkDesubTree certSigmaS10Tbl st_3462 ((A0.setS 0 6).setP 1 5) d1019 = true := rfl
private def d1016_l5 : List DesubTree := d1019 :: d1016_l6
private theorem d1016_l5_ok : checkDesubChildren certSigmaS10Tbl st_3462 (A0.setS 0 6) 1 F 5 d1016_l5 = true := checkDesubChildren_cons_of d1019_ok d1016_l6_ok
private def d1020 : DesubTree := (DG 2 1)
private theorem d1020_ok : checkDesubTree certSigmaS10Tbl st_3462 ((A0.setS 0 6).setP 1 4) d1020 = true := rfl
private def d1016_l4 : List DesubTree := d1020 :: d1016_l5
private theorem d1016_l4_ok : checkDesubChildren certSigmaS10Tbl st_3462 (A0.setS 0 6) 1 F 4 d1016_l4 = true := checkDesubChildren_cons_of d1020_ok d1016_l5_ok
private def d1021 : DesubTree := (DG 2 1)
private theorem d1021_ok : checkDesubTree certSigmaS10Tbl st_3462 ((A0.setS 0 6).setP 1 3) d1021 = true := rfl
private def d1016_l3 : List DesubTree := d1021 :: d1016_l4
private theorem d1016_l3_ok : checkDesubChildren certSigmaS10Tbl st_3462 (A0.setS 0 6) 1 F 3 d1016_l3 = true := checkDesubChildren_cons_of d1021_ok d1016_l4_ok
private def d1022 : DesubTree := (DG 2 1)
private theorem d1022_ok : checkDesubTree certSigmaS10Tbl st_3462 ((A0.setS 0 6).setP 1 2) d1022 = true := rfl
private def d1016_l2 : List DesubTree := d1022 :: d1016_l3
private theorem d1016_l2_ok : checkDesubChildren certSigmaS10Tbl st_3462 (A0.setS 0 6) 1 F 2 d1016_l2 = true := checkDesubChildren_cons_of d1022_ok d1016_l3_ok
private def d1023 : DesubTree := (DG 2 1)
private theorem d1023_ok : checkDesubTree certSigmaS10Tbl st_3462 ((A0.setS 0 6).setP 1 1) d1023 = true := rfl
private def d1016_l1 : List DesubTree := d1023 :: d1016_l2
private theorem d1016_l1_ok : checkDesubChildren certSigmaS10Tbl st_3462 (A0.setS 0 6) 1 F 1 d1016_l1 = true := checkDesubChildren_cons_of d1023_ok d1016_l2_ok
private def d1024 : DesubTree := (DG 2 1)
private theorem d1024_ok : checkDesubTree certSigmaS10Tbl st_3462 ((A0.setS 0 6).setP 1 0) d1024 = true := rfl
private def d1016_l0 : List DesubTree := d1024 :: d1016_l1
private theorem d1016_l0_ok : checkDesubChildren certSigmaS10Tbl st_3462 (A0.setS 0 6) 1 F 0 d1016_l0 = true := checkDesubChildren_cons_of d1024_ok d1016_l1_ok
private def d1016 : DesubTree := BP 1 d1016_l0
private theorem d1016_ok : checkDesubTree certSigmaS10Tbl st_3462 (A0.setS 0 6) d1016 = true := checkDesubTree_branchP_of rfl d1016_l0_ok
private def d1015_l6 : List DesubTree := d1016 :: d1015_tl
private theorem d1015_l6_ok : checkDesubChildren certSigmaS10Tbl st_3462 A0 0 T 6 d1015_l6 = true := checkDesubChildren_cons_of d1016_ok d1015_tl_ok
private def d1025 : DesubTree := (DL 0)
private theorem d1025_ok : checkDesubTree certSigmaS10Tbl st_3462 (A0.setS 0 5) d1025 = true := rfl
private def d1015_l5 : List DesubTree := d1025 :: d1015_l6
private theorem d1015_l5_ok : checkDesubChildren certSigmaS10Tbl st_3462 A0 0 T 5 d1015_l5 = true := checkDesubChildren_cons_of d1025_ok d1015_l6_ok
private def d1026 : DesubTree := (DL 0)
private theorem d1026_ok : checkDesubTree certSigmaS10Tbl st_3462 (A0.setS 0 4) d1026 = true := rfl
private def d1015_l4 : List DesubTree := d1026 :: d1015_l5
private theorem d1015_l4_ok : checkDesubChildren certSigmaS10Tbl st_3462 A0 0 T 4 d1015_l4 = true := checkDesubChildren_cons_of d1026_ok d1015_l5_ok
private def d1027 : DesubTree := (DL 0)
private theorem d1027_ok : checkDesubTree certSigmaS10Tbl st_3462 (A0.setS 0 3) d1027 = true := rfl
private def d1015_l3 : List DesubTree := d1027 :: d1015_l4
private theorem d1015_l3_ok : checkDesubChildren certSigmaS10Tbl st_3462 A0 0 T 3 d1015_l3 = true := checkDesubChildren_cons_of d1027_ok d1015_l4_ok
private def d1028 : DesubTree := (DL 0)
private theorem d1028_ok : checkDesubTree certSigmaS10Tbl st_3462 (A0.setS 0 2) d1028 = true := rfl
private def d1015_l2 : List DesubTree := d1028 :: d1015_l3
private theorem d1015_l2_ok : checkDesubChildren certSigmaS10Tbl st_3462 A0 0 T 2 d1015_l2 = true := checkDesubChildren_cons_of d1028_ok d1015_l3_ok
private def d1029 : DesubTree := (DL 0)
private theorem d1029_ok : checkDesubTree certSigmaS10Tbl st_3462 (A0.setS 0 1) d1029 = true := rfl
private def d1015_l1 : List DesubTree := d1029 :: d1015_l2
private theorem d1015_l1_ok : checkDesubChildren certSigmaS10Tbl st_3462 A0 0 T 1 d1015_l1 = true := checkDesubChildren_cons_of d1029_ok d1015_l2_ok
private def d1030 : DesubTree := (DL 0)
private theorem d1030_ok : checkDesubTree certSigmaS10Tbl st_3462 (A0.setS 0 0) d1030 = true := rfl
private def d1015_l0 : List DesubTree := d1030 :: d1015_l1
private theorem d1015_l0_ok : checkDesubChildren certSigmaS10Tbl st_3462 A0 0 T 0 d1015_l0 = true := checkDesubChildren_cons_of d1030_ok d1015_l1_ok
private def d1015 : DesubTree := BS 0 d1015_l0
private theorem d1015_ok : checkDesubTree certSigmaS10Tbl st_3462 A0 d1015 = true := checkDesubTree_branchS_of rfl d1015_l0_ok
private theorem st_3462_ok : ∃ st mv, certSigmaS10Tbl.get 3462 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3462) (mv := MD d1015) rfl (checkSigmaMove_desub_of rfl d1015_ok)

private def st_3463 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d1031_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3779 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1031_tl_ok : checkDesubChildren certSigmaS10Tbl st_3463 A0 0 T 0 d1031_tl = true := rfl
private def d1031 : DesubTree := BS 0 d1031_tl
private theorem d1031_ok : checkDesubTree certSigmaS10Tbl st_3463 A0 d1031 = true := checkDesubTree_branchS_of rfl d1031_tl_ok
private theorem st_3463_ok : ∃ st mv, certSigmaS10Tbl.get 3463 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3463) (mv := MD d1031) rfl (checkSigmaMove_desub_of rfl d1031_ok)

private def st_3464 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d1032_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1376 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1032_tl_ok : checkDesubChildren certSigmaS10Tbl st_3464 A0 0 T 0 d1032_tl = true := rfl
private def d1032 : DesubTree := BS 0 d1032_tl
private theorem d1032_ok : checkDesubTree certSigmaS10Tbl st_3464 A0 d1032 = true := checkDesubTree_branchS_of rfl d1032_tl_ok
private theorem st_3464_ok : ∃ st mv, certSigmaS10Tbl.get 3464 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3464) (mv := MD d1032) rfl (checkSigmaMove_desub_of rfl d1032_ok)

private def sl13 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3783 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 3465 sl13 = true := rfl

theorem sigmaS10P37_ok :
    ∀ i, 3326 ≤ i → i < 3466 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 3395
  · 
    by_cases h1 : i < 3361
    · 
      by_cases h2 : i < 3344
      · 
        by_cases h3 : i < 3335
        · 
          by_cases h4 : i < 3330
          · 
            by_cases h5 : i < 3328
            · 
              by_cases h6 : i < 3327
              · exact (by omega : 3326 = i) ▸ st_3326_ok
              · exact (by omega : 3327 = i) ▸ st_3327_ok
            · 
              by_cases h7 : i < 3329
              · exact (by omega : 3328 = i) ▸ st_3328_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 3330; omega)
          · 
            by_cases h8 : i < 3333
            · 
              by_cases h9 : i < 3331
              · exact (by omega : 3330 = i) ▸ st_3330_ok
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 3333; omega)
            · 
              by_cases h10 : i < 3334
              · exact (by omega : 3333 = i) ▸ st_3333_ok
              · exact (by omega : 3334 = i) ▸ st_3334_ok
        · 
          by_cases h11 : i < 3339
          · 
            by_cases h12 : i < 3337
            · 
              by_cases h13 : i < 3336
              · exact (by omega : 3335 = i) ▸ st_3335_ok
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 3337; omega)
            · 
              by_cases h14 : i < 3338
              · exact (by omega : 3337 = i) ▸ st_3337_ok
              · exact (by omega : 3338 = i) ▸ st_3338_ok
          · 
            by_cases h15 : i < 3341
            · 
              by_cases h16 : i < 3340
              · exact (by omega : 3339 = i) ▸ st_3339_ok
              · exact (by omega : 3340 = i) ▸ st_3340_ok
            · 
              by_cases h17 : i < 3342
              · exact (by omega : 3341 = i) ▸ st_3341_ok
              · 
                by_cases h18 : i < 3343
                · exact (by omega : 3342 = i) ▸ st_3342_ok
                · exact (by omega : 3343 = i) ▸ st_3343_ok
      · 
        by_cases h19 : i < 3352
        · 
          by_cases h20 : i < 3348
          · 
            by_cases h21 : i < 3346
            · 
              by_cases h22 : i < 3345
              · exact (by omega : 3344 = i) ▸ st_3344_ok
              · exact (by omega : 3345 = i) ▸ st_3345_ok
            · 
              by_cases h23 : i < 3347
              · exact (by omega : 3346 = i) ▸ st_3346_ok
              · exact (by omega : 3347 = i) ▸ st_3347_ok
          · 
            by_cases h24 : i < 3350
            · 
              by_cases h25 : i < 3349
              · exact (by omega : 3348 = i) ▸ st_3348_ok
              · exact (by omega : 3349 = i) ▸ st_3349_ok
            · 
              by_cases h26 : i < 3351
              · exact (by omega : 3350 = i) ▸ st_3350_ok
              · exact (by omega : 3351 = i) ▸ st_3351_ok
        · 
          by_cases h27 : i < 3356
          · 
            by_cases h28 : i < 3354
            · 
              by_cases h29 : i < 3353
              · exact (by omega : 3352 = i) ▸ st_3352_ok
              · exact (by omega : 3353 = i) ▸ st_3353_ok
            · 
              by_cases h30 : i < 3355
              · exact (by omega : 3354 = i) ▸ st_3354_ok
              · exact (by omega : 3355 = i) ▸ st_3355_ok
          · 
            by_cases h31 : i < 3358
            · 
              by_cases h32 : i < 3357
              · exact (by omega : 3356 = i) ▸ st_3356_ok
              · exact (by omega : 3357 = i) ▸ st_3357_ok
            · 
              by_cases h33 : i < 3359
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 3359; omega)
              · 
                by_cases h34 : i < 3360
                · exact (by omega : 3359 = i) ▸ st_3359_ok
                · exact (by omega : 3360 = i) ▸ st_3360_ok
    · 
      by_cases h35 : i < 3378
      · 
        by_cases h36 : i < 3369
        · 
          by_cases h37 : i < 3365
          · 
            by_cases h38 : i < 3363
            · 
              by_cases h39 : i < 3362
              · exact (by omega : 3361 = i) ▸ st_3361_ok
              · exact (by omega : 3362 = i) ▸ st_3362_ok
            · 
              by_cases h40 : i < 3364
              · exact (by omega : 3363 = i) ▸ st_3363_ok
              · exact (by omega : 3364 = i) ▸ st_3364_ok
          · 
            by_cases h41 : i < 3367
            · 
              by_cases h42 : i < 3366
              · exact (by omega : 3365 = i) ▸ st_3365_ok
              · exact (by omega : 3366 = i) ▸ st_3366_ok
            · 
              by_cases h43 : i < 3368
              · exact (by omega : 3367 = i) ▸ st_3367_ok
              · exact (by omega : 3368 = i) ▸ st_3368_ok
        · 
          by_cases h44 : i < 3373
          · 
            by_cases h45 : i < 3371
            · 
              by_cases h46 : i < 3370
              · exact (by omega : 3369 = i) ▸ st_3369_ok
              · exact (by omega : 3370 = i) ▸ st_3370_ok
            · 
              by_cases h47 : i < 3372
              · exact (by omega : 3371 = i) ▸ st_3371_ok
              · exact (by omega : 3372 = i) ▸ st_3372_ok
          · 
            by_cases h48 : i < 3375
            · 
              by_cases h49 : i < 3374
              · exact (by omega : 3373 = i) ▸ st_3373_ok
              · exact (by omega : 3374 = i) ▸ st_3374_ok
            · 
              by_cases h50 : i < 3376
              · exact (by omega : 3375 = i) ▸ st_3375_ok
              · 
                by_cases h51 : i < 3377
                · exact (by omega : 3376 = i) ▸ st_3376_ok
                · exact (by omega : 3377 = i) ▸ st_3377_ok
      · 
        by_cases h52 : i < 3386
        · 
          by_cases h53 : i < 3382
          · 
            by_cases h54 : i < 3380
            · 
              by_cases h55 : i < 3379
              · exact (by omega : 3378 = i) ▸ st_3378_ok
              · exact (by omega : 3379 = i) ▸ st_3379_ok
            · 
              by_cases h56 : i < 3381
              · exact (by omega : 3380 = i) ▸ st_3380_ok
              · exact (by omega : 3381 = i) ▸ st_3381_ok
          · 
            by_cases h57 : i < 3384
            · 
              by_cases h58 : i < 3383
              · exact (by omega : 3382 = i) ▸ st_3382_ok
              · exact (by omega : 3383 = i) ▸ st_3383_ok
            · 
              by_cases h59 : i < 3385
              · exact (by omega : 3384 = i) ▸ st_3384_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 3386; omega)
        · 
          by_cases h60 : i < 3390
          · 
            by_cases h61 : i < 3388
            · 
              by_cases h62 : i < 3387
              · exact (by omega : 3386 = i) ▸ st_3386_ok
              · exact (by omega : 3387 = i) ▸ st_3387_ok
            · 
              by_cases h63 : i < 3389
              · exact (by omega : 3388 = i) ▸ st_3388_ok
              · exact (by omega : 3389 = i) ▸ st_3389_ok
          · 
            by_cases h64 : i < 3392
            · 
              by_cases h65 : i < 3391
              · exact (by omega : 3390 = i) ▸ st_3390_ok
              · exact (by omega : 3391 = i) ▸ st_3391_ok
            · 
              by_cases h66 : i < 3393
              · exact (by omega : 3392 = i) ▸ st_3392_ok
              · 
                by_cases h67 : i < 3394
                · exact (by omega : 3393 = i) ▸ st_3393_ok
                · exact (by omega : 3394 = i) ▸ st_3394_ok
  · 
    by_cases h68 : i < 3430
    · 
      by_cases h69 : i < 3413
      · 
        by_cases h70 : i < 3403
        · 
          by_cases h71 : i < 3399
          · 
            by_cases h72 : i < 3397
            · 
              by_cases h73 : i < 3396
              · exact (by omega : 3395 = i) ▸ st_3395_ok
              · exact (by omega : 3396 = i) ▸ st_3396_ok
            · 
              by_cases h74 : i < 3398
              · exact (by omega : 3397 = i) ▸ st_3397_ok
              · exact (by omega : 3398 = i) ▸ st_3398_ok
          · 
            by_cases h75 : i < 3401
            · 
              by_cases h76 : i < 3400
              · exact (by omega : 3399 = i) ▸ st_3399_ok
              · exact (by omega : 3400 = i) ▸ st_3400_ok
            · 
              by_cases h77 : i < 3402
              · exact (by omega : 3401 = i) ▸ st_3401_ok
              · exact (by omega : 3402 = i) ▸ st_3402_ok
        · 
          by_cases h78 : i < 3408
          · 
            by_cases h79 : i < 3406
            · 
              by_cases h80 : i < 3404
              · exact (by omega : 3403 = i) ▸ st_3403_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 3406; omega)
            · 
              by_cases h81 : i < 3407
              · exact (by omega : 3406 = i) ▸ st_3406_ok
              · exact (by omega : 3407 = i) ▸ st_3407_ok
          · 
            by_cases h82 : i < 3410
            · 
              by_cases h83 : i < 3409
              · exact (by omega : 3408 = i) ▸ st_3408_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 3410; omega)
            · 
              by_cases h84 : i < 3411
              · exact (by omega : 3410 = i) ▸ st_3410_ok
              · 
                by_cases h85 : i < 3412
                · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 3412; omega)
                · exact (by omega : 3412 = i) ▸ st_3412_ok
      · 
        by_cases h86 : i < 3421
        · 
          by_cases h87 : i < 3417
          · 
            by_cases h88 : i < 3415
            · 
              by_cases h89 : i < 3414
              · exact (by omega : 3413 = i) ▸ st_3413_ok
              · exact (by omega : 3414 = i) ▸ st_3414_ok
            · 
              by_cases h90 : i < 3416
              · exact (by omega : 3415 = i) ▸ st_3415_ok
              · exact (by omega : 3416 = i) ▸ st_3416_ok
          · 
            by_cases h91 : i < 3419
            · 
              by_cases h92 : i < 3418
              · exact (by omega : 3417 = i) ▸ st_3417_ok
              · exact (by omega : 3418 = i) ▸ st_3418_ok
            · 
              by_cases h93 : i < 3420
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 3420; omega)
              · exact (by omega : 3420 = i) ▸ st_3420_ok
        · 
          by_cases h94 : i < 3425
          · 
            by_cases h95 : i < 3423
            · 
              by_cases h96 : i < 3422
              · exact (by omega : 3421 = i) ▸ st_3421_ok
              · exact (by omega : 3422 = i) ▸ st_3422_ok
            · 
              by_cases h97 : i < 3424
              · exact (by omega : 3423 = i) ▸ st_3423_ok
              · exact (by omega : 3424 = i) ▸ st_3424_ok
          · 
            by_cases h98 : i < 3427
            · 
              by_cases h99 : i < 3426
              · exact (by omega : 3425 = i) ▸ st_3425_ok
              · exact (by omega : 3426 = i) ▸ st_3426_ok
            · 
              by_cases h100 : i < 3428
              · exact (by omega : 3427 = i) ▸ st_3427_ok
              · 
                by_cases h101 : i < 3429
                · exact (by omega : 3428 = i) ▸ st_3428_ok
                · exact (by omega : 3429 = i) ▸ st_3429_ok
    · 
      by_cases h102 : i < 3448
      · 
        by_cases h103 : i < 3438
        · 
          by_cases h104 : i < 3434
          · 
            by_cases h105 : i < 3432
            · 
              by_cases h106 : i < 3431
              · exact (by omega : 3430 = i) ▸ st_3430_ok
              · exact (by omega : 3431 = i) ▸ st_3431_ok
            · 
              by_cases h107 : i < 3433
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 3433; omega)
              · exact (by omega : 3433 = i) ▸ st_3433_ok
          · 
            by_cases h108 : i < 3436
            · 
              by_cases h109 : i < 3435
              · exact (by omega : 3434 = i) ▸ st_3434_ok
              · exact (by omega : 3435 = i) ▸ st_3435_ok
            · 
              by_cases h110 : i < 3437
              · exact (by omega : 3436 = i) ▸ st_3436_ok
              · exact (by omega : 3437 = i) ▸ st_3437_ok
        · 
          by_cases h111 : i < 3442
          · 
            by_cases h112 : i < 3440
            · 
              by_cases h113 : i < 3439
              · exact (by omega : 3438 = i) ▸ st_3438_ok
              · exact (by omega : 3439 = i) ▸ st_3439_ok
            · 
              by_cases h114 : i < 3441
              · exact (by omega : 3440 = i) ▸ st_3440_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 3442; omega)
          · 
            by_cases h115 : i < 3444
            · 
              by_cases h116 : i < 3443
              · exact (by omega : 3442 = i) ▸ st_3442_ok
              · exact (by omega : 3443 = i) ▸ st_3443_ok
            · 
              by_cases h117 : i < 3446
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 3446; omega)
              · 
                by_cases h118 : i < 3447
                · exact (by omega : 3446 = i) ▸ st_3446_ok
                · exact (by omega : 3447 = i) ▸ st_3447_ok
      · 
        by_cases h119 : i < 3457
        · 
          by_cases h120 : i < 3452
          · 
            by_cases h121 : i < 3450
            · 
              by_cases h122 : i < 3449
              · exact (by omega : 3448 = i) ▸ st_3448_ok
              · exact (by omega : 3449 = i) ▸ st_3449_ok
            · 
              by_cases h123 : i < 3451
              · exact (by omega : 3450 = i) ▸ st_3450_ok
              · exact (by omega : 3451 = i) ▸ st_3451_ok
          · 
            by_cases h124 : i < 3454
            · 
              by_cases h125 : i < 3453
              · exact (by omega : 3452 = i) ▸ st_3452_ok
              · exact (by omega : 3453 = i) ▸ st_3453_ok
            · 
              by_cases h126 : i < 3455
              · exact (by omega : 3454 = i) ▸ st_3454_ok
              · 
                by_cases h127 : i < 3456
                · exact (by omega : 3455 = i) ▸ st_3455_ok
                · exact (by omega : 3456 = i) ▸ st_3456_ok
        · 
          by_cases h128 : i < 3461
          · 
            by_cases h129 : i < 3459
            · 
              by_cases h130 : i < 3458
              · exact (by omega : 3457 = i) ▸ st_3457_ok
              · exact (by omega : 3458 = i) ▸ st_3458_ok
            · 
              by_cases h131 : i < 3460
              · exact (by omega : 3459 = i) ▸ st_3459_ok
              · exact (by omega : 3460 = i) ▸ st_3460_ok
          · 
            by_cases h132 : i < 3463
            · 
              by_cases h133 : i < 3462
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 3462; omega)
              · exact (by omega : 3462 = i) ▸ st_3462_ok
            · 
              by_cases h134 : i < 3464
              · exact (by omega : 3463 = i) ▸ st_3463_ok
              · 
                by_cases h135 : i < 3465
                · exact (by omega : 3464 = i) ▸ st_3464_ok
                · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 3466; omega)

end SigmaS10P37

end XYXAvoid
