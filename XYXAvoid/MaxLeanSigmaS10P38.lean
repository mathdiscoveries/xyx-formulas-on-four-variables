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
# Pure-Kernel `W_sigma` Verification Part 38 for `S10` (states 3466..3573)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P38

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

private def st_3466 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d0_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl st_3466 A0 0 T 7 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl st_3466 (A0.setS 0 6) 1 F 5 d1_tl = true := rfl
private def d2_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 778 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d2_tl_ok : checkDesubChildren certSigmaS10Tbl st_3466 ((A0.setS 0 6).setP 1 4) 2 T 0 d2_tl = true := rfl
private def d2 : DesubTree := BS 2 d2_tl
private theorem d2_ok : checkDesubTree certSigmaS10Tbl st_3466 ((A0.setS 0 6).setP 1 4) d2 = true := checkDesubTree_branchS_of rfl d2_tl_ok
private def d1_l4 : List DesubTree := d2 :: d1_tl
private theorem d1_l4_ok : checkDesubChildren certSigmaS10Tbl st_3466 (A0.setS 0 6) 1 F 4 d1_l4 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DG 2 1)
private theorem d3_ok : checkDesubTree certSigmaS10Tbl st_3466 ((A0.setS 0 6).setP 1 3) d3 = true := rfl
private def d1_l3 : List DesubTree := d3 :: d1_l4
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl st_3466 (A0.setS 0 6) 1 F 3 d1_l3 = true := checkDesubChildren_cons_of d3_ok d1_l4_ok
private def d4 : DesubTree := (DG 2 1)
private theorem d4_ok : checkDesubTree certSigmaS10Tbl st_3466 ((A0.setS 0 6).setP 1 2) d4 = true := rfl
private def d1_l2 : List DesubTree := d4 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl st_3466 (A0.setS 0 6) 1 F 2 d1_l2 = true := checkDesubChildren_cons_of d4_ok d1_l3_ok
private def d5 : DesubTree := (DG 2 1)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl st_3466 ((A0.setS 0 6).setP 1 1) d5 = true := rfl
private def d1_l1 : List DesubTree := d5 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl st_3466 (A0.setS 0 6) 1 F 1 d1_l1 = true := checkDesubChildren_cons_of d5_ok d1_l2_ok
private def d6 : DesubTree := (DG 2 1)
private theorem d6_ok : checkDesubTree certSigmaS10Tbl st_3466 ((A0.setS 0 6).setP 1 0) d6 = true := rfl
private def d1_l0 : List DesubTree := d6 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl st_3466 (A0.setS 0 6) 1 F 0 d1_l0 = true := checkDesubChildren_cons_of d6_ok d1_l1_ok
private def d1 : DesubTree := BP 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl st_3466 (A0.setS 0 6) d1 = true := checkDesubTree_branchP_of rfl d1_l0_ok
private def d0_l6 : List DesubTree := d1 :: d0_tl
private theorem d0_l6_ok : checkDesubChildren certSigmaS10Tbl st_3466 A0 0 T 6 d0_l6 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d7 : DesubTree := (DL 0)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl st_3466 (A0.setS 0 5) d7 = true := rfl
private def d0_l5 : List DesubTree := d7 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS10Tbl st_3466 A0 0 T 5 d0_l5 = true := checkDesubChildren_cons_of d7_ok d0_l6_ok
private def d8 : DesubTree := (DL 0)
private theorem d8_ok : checkDesubTree certSigmaS10Tbl st_3466 (A0.setS 0 4) d8 = true := rfl
private def d0_l4 : List DesubTree := d8 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS10Tbl st_3466 A0 0 T 4 d0_l4 = true := checkDesubChildren_cons_of d8_ok d0_l5_ok
private def d9 : DesubTree := (DL 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl st_3466 (A0.setS 0 3) d9 = true := rfl
private def d0_l3 : List DesubTree := d9 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS10Tbl st_3466 A0 0 T 3 d0_l3 = true := checkDesubChildren_cons_of d9_ok d0_l4_ok
private def d10 : DesubTree := (DL 0)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl st_3466 (A0.setS 0 2) d10 = true := rfl
private def d0_l2 : List DesubTree := d10 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS10Tbl st_3466 A0 0 T 2 d0_l2 = true := checkDesubChildren_cons_of d10_ok d0_l3_ok
private def d11 : DesubTree := (DL 0)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl st_3466 (A0.setS 0 1) d11 = true := rfl
private def d0_l1 : List DesubTree := d11 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl st_3466 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d11_ok d0_l2_ok
private def d12 : DesubTree := (DL 0)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl st_3466 (A0.setS 0 0) d12 = true := rfl
private def d0_l0 : List DesubTree := d12 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl st_3466 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d12_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl st_3466 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private theorem st_3466_ok : ∃ st mv, certSigmaS10Tbl.get 3466 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3466) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_3467 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d13_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 790 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d13_tl_ok : checkDesubChildren certSigmaS10Tbl st_3467 A0 0 T 0 d13_tl = true := rfl
private def d13 : DesubTree := BS 0 d13_tl
private theorem d13_ok : checkDesubTree certSigmaS10Tbl st_3467 A0 d13 = true := checkDesubTree_branchS_of rfl d13_tl_ok
private theorem st_3467_ok : ∃ st mv, certSigmaS10Tbl.get 3467 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3467) (mv := MD d13) rfl (checkSigmaMove_desub_of rfl d13_ok)

private def st_3468 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d14_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3761 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d14_tl_ok : checkDesubChildren certSigmaS10Tbl st_3468 A0 0 T 0 d14_tl = true := rfl
private def d14 : DesubTree := BS 0 d14_tl
private theorem d14_ok : checkDesubTree certSigmaS10Tbl st_3468 A0 d14 = true := checkDesubTree_branchS_of rfl d14_tl_ok
private theorem st_3468_ok : ∃ st mv, certSigmaS10Tbl.get 3468 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3468) (mv := MD d14) rfl (checkSigmaMove_desub_of rfl d14_ok)

private def st_3469 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d15_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1486 1 0 0 0 [4,5,7,6,0,3,1,2])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d15_tl_ok : checkDesubChildren certSigmaS10Tbl st_3469 A0 0 T 0 d15_tl = true := rfl
private def d15 : DesubTree := BS 0 d15_tl
private theorem d15_ok : checkDesubTree certSigmaS10Tbl st_3469 A0 d15 = true := checkDesubTree_branchS_of rfl d15_tl_ok
private theorem st_3469_ok : ∃ st mv, certSigmaS10Tbl.get 3469 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3469) (mv := MD d15) rfl (checkSigmaMove_desub_of rfl d15_ok)

private def sl0 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3762 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 3470 sl0 = true := rfl

private def st_3471 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d16_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3757 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d16_tl_ok : checkDesubChildren certSigmaS10Tbl st_3471 A0 0 T 0 d16_tl = true := rfl
private def d16 : DesubTree := BS 0 d16_tl
private theorem d16_ok : checkDesubTree certSigmaS10Tbl st_3471 A0 d16 = true := checkDesubTree_branchS_of rfl d16_tl_ok
private theorem st_3471_ok : ∃ st mv, certSigmaS10Tbl.get 3471 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3471) (mv := MD d16) rfl (checkSigmaMove_desub_of rfl d16_ok)

private def st_3472 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d17_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d17_tl_ok : checkDesubChildren certSigmaS10Tbl st_3472 A0 0 T 7 d17_tl = true := rfl
private def d18_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS10Tbl st_3472 (A0.setS 0 6) 1 F 5 d18_tl = true := rfl
private def d19_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1128 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS10Tbl st_3472 ((A0.setS 0 6).setP 1 4) 2 T 0 d19_tl = true := rfl
private def d19 : DesubTree := BS 2 d19_tl
private theorem d19_ok : checkDesubTree certSigmaS10Tbl st_3472 ((A0.setS 0 6).setP 1 4) d19 = true := checkDesubTree_branchS_of rfl d19_tl_ok
private def d18_l4 : List DesubTree := d19 :: d18_tl
private theorem d18_l4_ok : checkDesubChildren certSigmaS10Tbl st_3472 (A0.setS 0 6) 1 F 4 d18_l4 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d20 : DesubTree := (DG 2 1)
private theorem d20_ok : checkDesubTree certSigmaS10Tbl st_3472 ((A0.setS 0 6).setP 1 3) d20 = true := rfl
private def d18_l3 : List DesubTree := d20 :: d18_l4
private theorem d18_l3_ok : checkDesubChildren certSigmaS10Tbl st_3472 (A0.setS 0 6) 1 F 3 d18_l3 = true := checkDesubChildren_cons_of d20_ok d18_l4_ok
private def d21 : DesubTree := (DG 2 1)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl st_3472 ((A0.setS 0 6).setP 1 2) d21 = true := rfl
private def d18_l2 : List DesubTree := d21 :: d18_l3
private theorem d18_l2_ok : checkDesubChildren certSigmaS10Tbl st_3472 (A0.setS 0 6) 1 F 2 d18_l2 = true := checkDesubChildren_cons_of d21_ok d18_l3_ok
private def d22 : DesubTree := (DG 2 1)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl st_3472 ((A0.setS 0 6).setP 1 1) d22 = true := rfl
private def d18_l1 : List DesubTree := d22 :: d18_l2
private theorem d18_l1_ok : checkDesubChildren certSigmaS10Tbl st_3472 (A0.setS 0 6) 1 F 1 d18_l1 = true := checkDesubChildren_cons_of d22_ok d18_l2_ok
private def d23 : DesubTree := (DG 2 1)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl st_3472 ((A0.setS 0 6).setP 1 0) d23 = true := rfl
private def d18_l0 : List DesubTree := d23 :: d18_l1
private theorem d18_l0_ok : checkDesubChildren certSigmaS10Tbl st_3472 (A0.setS 0 6) 1 F 0 d18_l0 = true := checkDesubChildren_cons_of d23_ok d18_l1_ok
private def d18 : DesubTree := BP 1 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS10Tbl st_3472 (A0.setS 0 6) d18 = true := checkDesubTree_branchP_of rfl d18_l0_ok
private def d17_l6 : List DesubTree := d18 :: d17_tl
private theorem d17_l6_ok : checkDesubChildren certSigmaS10Tbl st_3472 A0 0 T 6 d17_l6 = true := checkDesubChildren_cons_of d18_ok d17_tl_ok
private def d24 : DesubTree := (DL 0)
private theorem d24_ok : checkDesubTree certSigmaS10Tbl st_3472 (A0.setS 0 5) d24 = true := rfl
private def d17_l5 : List DesubTree := d24 :: d17_l6
private theorem d17_l5_ok : checkDesubChildren certSigmaS10Tbl st_3472 A0 0 T 5 d17_l5 = true := checkDesubChildren_cons_of d24_ok d17_l6_ok
private def d25 : DesubTree := (DL 0)
private theorem d25_ok : checkDesubTree certSigmaS10Tbl st_3472 (A0.setS 0 4) d25 = true := rfl
private def d17_l4 : List DesubTree := d25 :: d17_l5
private theorem d17_l4_ok : checkDesubChildren certSigmaS10Tbl st_3472 A0 0 T 4 d17_l4 = true := checkDesubChildren_cons_of d25_ok d17_l5_ok
private def d26 : DesubTree := (DL 0)
private theorem d26_ok : checkDesubTree certSigmaS10Tbl st_3472 (A0.setS 0 3) d26 = true := rfl
private def d17_l3 : List DesubTree := d26 :: d17_l4
private theorem d17_l3_ok : checkDesubChildren certSigmaS10Tbl st_3472 A0 0 T 3 d17_l3 = true := checkDesubChildren_cons_of d26_ok d17_l4_ok
private def d27 : DesubTree := (DL 0)
private theorem d27_ok : checkDesubTree certSigmaS10Tbl st_3472 (A0.setS 0 2) d27 = true := rfl
private def d17_l2 : List DesubTree := d27 :: d17_l3
private theorem d17_l2_ok : checkDesubChildren certSigmaS10Tbl st_3472 A0 0 T 2 d17_l2 = true := checkDesubChildren_cons_of d27_ok d17_l3_ok
private def d28 : DesubTree := (DL 0)
private theorem d28_ok : checkDesubTree certSigmaS10Tbl st_3472 (A0.setS 0 1) d28 = true := rfl
private def d17_l1 : List DesubTree := d28 :: d17_l2
private theorem d17_l1_ok : checkDesubChildren certSigmaS10Tbl st_3472 A0 0 T 1 d17_l1 = true := checkDesubChildren_cons_of d28_ok d17_l2_ok
private def d29 : DesubTree := (DL 0)
private theorem d29_ok : checkDesubTree certSigmaS10Tbl st_3472 (A0.setS 0 0) d29 = true := rfl
private def d17_l0 : List DesubTree := d29 :: d17_l1
private theorem d17_l0_ok : checkDesubChildren certSigmaS10Tbl st_3472 A0 0 T 0 d17_l0 = true := checkDesubChildren_cons_of d29_ok d17_l1_ok
private def d17 : DesubTree := BS 0 d17_l0
private theorem d17_ok : checkDesubTree certSigmaS10Tbl st_3472 A0 d17 = true := checkDesubTree_branchS_of rfl d17_l0_ok
private theorem st_3472_ok : ∃ st mv, certSigmaS10Tbl.get 3472 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3472) (mv := MD d17) rfl (checkSigmaMove_desub_of rfl d17_ok)

private def st_3473 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d30_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1364 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d30_tl_ok : checkDesubChildren certSigmaS10Tbl st_3473 A0 0 T 0 d30_tl = true := rfl
private def d30 : DesubTree := BS 0 d30_tl
private theorem d30_ok : checkDesubTree certSigmaS10Tbl st_3473 A0 d30 = true := checkDesubTree_branchS_of rfl d30_tl_ok
private theorem st_3473_ok : ∃ st mv, certSigmaS10Tbl.get 3473 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3473) (mv := MD d30) rfl (checkSigmaMove_desub_of rfl d30_ok)

private def st_3474 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d31_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3785 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d31_tl_ok : checkDesubChildren certSigmaS10Tbl st_3474 A0 0 T 0 d31_tl = true := rfl
private def d31 : DesubTree := BS 0 d31_tl
private theorem d31_ok : checkDesubTree certSigmaS10Tbl st_3474 A0 d31 = true := checkDesubTree_branchS_of rfl d31_tl_ok
private theorem st_3474_ok : ∃ st mv, certSigmaS10Tbl.get 3474 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3474) (mv := MD d31) rfl (checkSigmaMove_desub_of rfl d31_ok)

private def sl1 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3768 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3788 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 3475 sl1 = true := rfl

private def st_3477 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 15)
private def d32_tl : List DesubTree := [(DR 0)]
private theorem d32_tl_ok : checkDesubChildren certSigmaS10Tbl st_3477 A0 0 F 8 d32_tl = true := rfl
private def d33_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d33_tl_ok : checkDesubChildren certSigmaS10Tbl st_3477 (A0.setP 0 7) 1 T 7 d33_tl = true := rfl
private def d34_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d34_tl_ok : checkDesubChildren certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 6) 3 F 5 d34_tl = true := rfl
private def d35_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d35_tl_ok : checkDesubChildren certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 7 d35_tl = true := rfl
private def d36_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DR 2),(DG 5 1),(DR 2),(DR 2),(DG 5 1),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 674 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 2)]
private theorem d36_tl_ok : checkDesubChildren certSigmaS10Tbl st_3477 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 6) 1 F 0 d36_tl = true := rfl
private def d36 : DesubTree := BP 1 d36_tl
private theorem d36_ok : checkDesubTree certSigmaS10Tbl st_3477 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 6) d36 = true := checkDesubTree_branchP_of rfl d36_tl_ok
private def d35_l6 : List DesubTree := d36 :: d35_tl
private theorem d35_l6_ok : checkDesubChildren certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 6 d35_l6 = true := checkDesubChildren_cons_of d36_ok d35_tl_ok
private def d37 : DesubTree := (DG 1 0)
private theorem d37_ok : checkDesubTree certSigmaS10Tbl st_3477 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 5) d37 = true := rfl
private def d35_l5 : List DesubTree := d37 :: d35_l6
private theorem d35_l5_ok : checkDesubChildren certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 5 d35_l5 = true := checkDesubChildren_cons_of d37_ok d35_l6_ok
private def d38 : DesubTree := (DG 1 0)
private theorem d38_ok : checkDesubTree certSigmaS10Tbl st_3477 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 4) d38 = true := rfl
private def d35_l4 : List DesubTree := d38 :: d35_l5
private theorem d35_l4_ok : checkDesubChildren certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 4 d35_l4 = true := checkDesubChildren_cons_of d38_ok d35_l5_ok
private def d39 : DesubTree := (DG 1 0)
private theorem d39_ok : checkDesubTree certSigmaS10Tbl st_3477 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 3) d39 = true := rfl
private def d35_l3 : List DesubTree := d39 :: d35_l4
private theorem d35_l3_ok : checkDesubChildren certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 3 d35_l3 = true := checkDesubChildren_cons_of d39_ok d35_l4_ok
private def d40 : DesubTree := (DG 1 0)
private theorem d40_ok : checkDesubTree certSigmaS10Tbl st_3477 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 2) d40 = true := rfl
private def d35_l2 : List DesubTree := d40 :: d35_l3
private theorem d35_l2_ok : checkDesubChildren certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 2 d35_l2 = true := checkDesubChildren_cons_of d40_ok d35_l3_ok
private def d41 : DesubTree := (DG 1 0)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl st_3477 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 1) d41 = true := rfl
private def d35_l1 : List DesubTree := d41 :: d35_l2
private theorem d35_l1_ok : checkDesubChildren certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 1 d35_l1 = true := checkDesubChildren_cons_of d41_ok d35_l2_ok
private def d42 : DesubTree := (DG 1 0)
private theorem d42_ok : checkDesubTree certSigmaS10Tbl st_3477 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 0) d42 = true := rfl
private def d35_l0 : List DesubTree := d42 :: d35_l1
private theorem d35_l0_ok : checkDesubChildren certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 0 d35_l0 = true := checkDesubChildren_cons_of d42_ok d35_l1_ok
private def d35 : DesubTree := BS 2 d35_l0
private theorem d35_ok : checkDesubTree certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 4) d35 = true := checkDesubTree_branchS_of rfl d35_l0_ok
private def d34_l4 : List DesubTree := d35 :: d34_tl
private theorem d34_l4_ok : checkDesubChildren certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 6) 3 F 4 d34_l4 = true := checkDesubChildren_cons_of d35_ok d34_tl_ok
private def d43 : DesubTree := (DG 3 1)
private theorem d43_ok : checkDesubTree certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 3) d43 = true := rfl
private def d34_l3 : List DesubTree := d43 :: d34_l4
private theorem d34_l3_ok : checkDesubChildren certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 6) 3 F 3 d34_l3 = true := checkDesubChildren_cons_of d43_ok d34_l4_ok
private def d44 : DesubTree := (DG 3 1)
private theorem d44_ok : checkDesubTree certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 2) d44 = true := rfl
private def d34_l2 : List DesubTree := d44 :: d34_l3
private theorem d34_l2_ok : checkDesubChildren certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 6) 3 F 2 d34_l2 = true := checkDesubChildren_cons_of d44_ok d34_l3_ok
private def d45 : DesubTree := (DG 3 1)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 1) d45 = true := rfl
private def d34_l1 : List DesubTree := d45 :: d34_l2
private theorem d34_l1_ok : checkDesubChildren certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 6) 3 F 1 d34_l1 = true := checkDesubChildren_cons_of d45_ok d34_l2_ok
private def d46 : DesubTree := (DG 3 1)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl st_3477 (((A0.setP 0 7).setS 1 6).setP 3 0) d46 = true := rfl
private def d34_l0 : List DesubTree := d46 :: d34_l1
private theorem d34_l0_ok : checkDesubChildren certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 6) 3 F 0 d34_l0 = true := checkDesubChildren_cons_of d46_ok d34_l1_ok
private def d34 : DesubTree := BP 3 d34_l0
private theorem d34_ok : checkDesubTree certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 6) d34 = true := checkDesubTree_branchP_of rfl d34_l0_ok
private def d33_l6 : List DesubTree := d34 :: d33_tl
private theorem d33_l6_ok : checkDesubChildren certSigmaS10Tbl st_3477 (A0.setP 0 7) 1 T 6 d33_l6 = true := checkDesubChildren_cons_of d34_ok d33_tl_ok
private def d47 : DesubTree := (DG 0 0)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 5) d47 = true := rfl
private def d33_l5 : List DesubTree := d47 :: d33_l6
private theorem d33_l5_ok : checkDesubChildren certSigmaS10Tbl st_3477 (A0.setP 0 7) 1 T 5 d33_l5 = true := checkDesubChildren_cons_of d47_ok d33_l6_ok
private def d48 : DesubTree := (DG 0 0)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 4) d48 = true := rfl
private def d33_l4 : List DesubTree := d48 :: d33_l5
private theorem d33_l4_ok : checkDesubChildren certSigmaS10Tbl st_3477 (A0.setP 0 7) 1 T 4 d33_l4 = true := checkDesubChildren_cons_of d48_ok d33_l5_ok
private def d49 : DesubTree := (DG 0 0)
private theorem d49_ok : checkDesubTree certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 3) d49 = true := rfl
private def d33_l3 : List DesubTree := d49 :: d33_l4
private theorem d33_l3_ok : checkDesubChildren certSigmaS10Tbl st_3477 (A0.setP 0 7) 1 T 3 d33_l3 = true := checkDesubChildren_cons_of d49_ok d33_l4_ok
private def d50 : DesubTree := (DG 0 0)
private theorem d50_ok : checkDesubTree certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 2) d50 = true := rfl
private def d33_l2 : List DesubTree := d50 :: d33_l3
private theorem d33_l2_ok : checkDesubChildren certSigmaS10Tbl st_3477 (A0.setP 0 7) 1 T 2 d33_l2 = true := checkDesubChildren_cons_of d50_ok d33_l3_ok
private def d51 : DesubTree := (DG 0 0)
private theorem d51_ok : checkDesubTree certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 1) d51 = true := rfl
private def d33_l1 : List DesubTree := d51 :: d33_l2
private theorem d33_l1_ok : checkDesubChildren certSigmaS10Tbl st_3477 (A0.setP 0 7) 1 T 1 d33_l1 = true := checkDesubChildren_cons_of d51_ok d33_l2_ok
private def d52 : DesubTree := (DG 0 0)
private theorem d52_ok : checkDesubTree certSigmaS10Tbl st_3477 ((A0.setP 0 7).setS 1 0) d52 = true := rfl
private def d33_l0 : List DesubTree := d52 :: d33_l1
private theorem d33_l0_ok : checkDesubChildren certSigmaS10Tbl st_3477 (A0.setP 0 7) 1 T 0 d33_l0 = true := checkDesubChildren_cons_of d52_ok d33_l1_ok
private def d33 : DesubTree := BS 1 d33_l0
private theorem d33_ok : checkDesubTree certSigmaS10Tbl st_3477 (A0.setP 0 7) d33 = true := checkDesubTree_branchS_of rfl d33_l0_ok
private def d32_l7 : List DesubTree := d33 :: d32_tl
private theorem d32_l7_ok : checkDesubChildren certSigmaS10Tbl st_3477 A0 0 F 7 d32_l7 = true := checkDesubChildren_cons_of d33_ok d32_tl_ok
private def d53 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 3 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d53_ok : checkDesubTree certSigmaS10Tbl st_3477 (A0.setP 0 6) d53 = true := rfl
private def d32_l6 : List DesubTree := d53 :: d32_l7
private theorem d32_l6_ok : checkDesubChildren certSigmaS10Tbl st_3477 A0 0 F 6 d32_l6 = true := checkDesubChildren_cons_of d53_ok d32_l7_ok
private def d54 : DesubTree := (DR 0)
private theorem d54_ok : checkDesubTree certSigmaS10Tbl st_3477 (A0.setP 0 5) d54 = true := rfl
private def d32_l5 : List DesubTree := d54 :: d32_l6
private theorem d32_l5_ok : checkDesubChildren certSigmaS10Tbl st_3477 A0 0 F 5 d32_l5 = true := checkDesubChildren_cons_of d54_ok d32_l6_ok
private def d55 : DesubTree := (DR 0)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl st_3477 (A0.setP 0 4) d55 = true := rfl
private def d32_l4 : List DesubTree := d55 :: d32_l5
private theorem d32_l4_ok : checkDesubChildren certSigmaS10Tbl st_3477 A0 0 F 4 d32_l4 = true := checkDesubChildren_cons_of d55_ok d32_l5_ok
private def d56 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0)])
private theorem d56_ok : checkDesubTree certSigmaS10Tbl st_3477 (A0.setP 0 3) d56 = true := rfl
private def d32_l3 : List DesubTree := d56 :: d32_l4
private theorem d32_l3_ok : checkDesubChildren certSigmaS10Tbl st_3477 A0 0 F 3 d32_l3 = true := checkDesubChildren_cons_of d56_ok d32_l4_ok
private def d57 : DesubTree := (DR 0)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl st_3477 (A0.setP 0 2) d57 = true := rfl
private def d32_l2 : List DesubTree := d57 :: d32_l3
private theorem d32_l2_ok : checkDesubChildren certSigmaS10Tbl st_3477 A0 0 F 2 d32_l2 = true := checkDesubChildren_cons_of d57_ok d32_l3_ok
private def d58 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(BP 3 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])])
private theorem d58_ok : checkDesubTree certSigmaS10Tbl st_3477 (A0.setP 0 1) d58 = true := rfl
private def d32_l1 : List DesubTree := d58 :: d32_l2
private theorem d32_l1_ok : checkDesubChildren certSigmaS10Tbl st_3477 A0 0 F 1 d32_l1 = true := checkDesubChildren_cons_of d58_ok d32_l2_ok
private def d59 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(BP 3 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d59_ok : checkDesubTree certSigmaS10Tbl st_3477 (A0.setP 0 0) d59 = true := rfl
private def d32_l0 : List DesubTree := d59 :: d32_l1
private theorem d32_l0_ok : checkDesubChildren certSigmaS10Tbl st_3477 A0 0 F 0 d32_l0 = true := checkDesubChildren_cons_of d59_ok d32_l1_ok
private def d32 : DesubTree := BP 0 d32_l0
private theorem d32_ok : checkDesubTree certSigmaS10Tbl st_3477 A0 d32 = true := checkDesubTree_branchP_of rfl d32_l0_ok
private theorem st_3477_ok : ∃ st mv, certSigmaS10Tbl.get 3477 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3477) (mv := MD d32) rfl (checkSigmaMove_desub_of rfl d32_ok)

private def st_3478 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d60_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d60_tl_ok : checkDesubChildren certSigmaS10Tbl st_3478 A0 0 T 7 d60_tl = true := rfl
private def d61_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d61_tl_ok : checkDesubChildren certSigmaS10Tbl st_3478 (A0.setS 0 6) 1 F 5 d61_tl = true := rfl
private def d62_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 1154 2 1 0 0 [6,9,8,7,5,4,3,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d62_tl_ok : checkDesubChildren certSigmaS10Tbl st_3478 ((A0.setS 0 6).setP 1 4) 2 T 0 d62_tl = true := rfl
private def d62 : DesubTree := BS 2 d62_tl
private theorem d62_ok : checkDesubTree certSigmaS10Tbl st_3478 ((A0.setS 0 6).setP 1 4) d62 = true := checkDesubTree_branchS_of rfl d62_tl_ok
private def d61_l4 : List DesubTree := d62 :: d61_tl
private theorem d61_l4_ok : checkDesubChildren certSigmaS10Tbl st_3478 (A0.setS 0 6) 1 F 4 d61_l4 = true := checkDesubChildren_cons_of d62_ok d61_tl_ok
private def d63 : DesubTree := (DG 2 1)
private theorem d63_ok : checkDesubTree certSigmaS10Tbl st_3478 ((A0.setS 0 6).setP 1 3) d63 = true := rfl
private def d61_l3 : List DesubTree := d63 :: d61_l4
private theorem d61_l3_ok : checkDesubChildren certSigmaS10Tbl st_3478 (A0.setS 0 6) 1 F 3 d61_l3 = true := checkDesubChildren_cons_of d63_ok d61_l4_ok
private def d64 : DesubTree := (DG 2 1)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl st_3478 ((A0.setS 0 6).setP 1 2) d64 = true := rfl
private def d61_l2 : List DesubTree := d64 :: d61_l3
private theorem d61_l2_ok : checkDesubChildren certSigmaS10Tbl st_3478 (A0.setS 0 6) 1 F 2 d61_l2 = true := checkDesubChildren_cons_of d64_ok d61_l3_ok
private def d65 : DesubTree := (DG 2 1)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl st_3478 ((A0.setS 0 6).setP 1 1) d65 = true := rfl
private def d61_l1 : List DesubTree := d65 :: d61_l2
private theorem d61_l1_ok : checkDesubChildren certSigmaS10Tbl st_3478 (A0.setS 0 6) 1 F 1 d61_l1 = true := checkDesubChildren_cons_of d65_ok d61_l2_ok
private def d66 : DesubTree := (DG 2 1)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl st_3478 ((A0.setS 0 6).setP 1 0) d66 = true := rfl
private def d61_l0 : List DesubTree := d66 :: d61_l1
private theorem d61_l0_ok : checkDesubChildren certSigmaS10Tbl st_3478 (A0.setS 0 6) 1 F 0 d61_l0 = true := checkDesubChildren_cons_of d66_ok d61_l1_ok
private def d61 : DesubTree := BP 1 d61_l0
private theorem d61_ok : checkDesubTree certSigmaS10Tbl st_3478 (A0.setS 0 6) d61 = true := checkDesubTree_branchP_of rfl d61_l0_ok
private def d60_l6 : List DesubTree := d61 :: d60_tl
private theorem d60_l6_ok : checkDesubChildren certSigmaS10Tbl st_3478 A0 0 T 6 d60_l6 = true := checkDesubChildren_cons_of d61_ok d60_tl_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl st_3478 (A0.setS 0 5) d67 = true := rfl
private def d60_l5 : List DesubTree := d67 :: d60_l6
private theorem d60_l5_ok : checkDesubChildren certSigmaS10Tbl st_3478 A0 0 T 5 d60_l5 = true := checkDesubChildren_cons_of d67_ok d60_l6_ok
private def d68 : DesubTree := (DL 0)
private theorem d68_ok : checkDesubTree certSigmaS10Tbl st_3478 (A0.setS 0 4) d68 = true := rfl
private def d60_l4 : List DesubTree := d68 :: d60_l5
private theorem d60_l4_ok : checkDesubChildren certSigmaS10Tbl st_3478 A0 0 T 4 d60_l4 = true := checkDesubChildren_cons_of d68_ok d60_l5_ok
private def d69 : DesubTree := (DL 0)
private theorem d69_ok : checkDesubTree certSigmaS10Tbl st_3478 (A0.setS 0 3) d69 = true := rfl
private def d60_l3 : List DesubTree := d69 :: d60_l4
private theorem d60_l3_ok : checkDesubChildren certSigmaS10Tbl st_3478 A0 0 T 3 d60_l3 = true := checkDesubChildren_cons_of d69_ok d60_l4_ok
private def d70 : DesubTree := (DL 0)
private theorem d70_ok : checkDesubTree certSigmaS10Tbl st_3478 (A0.setS 0 2) d70 = true := rfl
private def d60_l2 : List DesubTree := d70 :: d60_l3
private theorem d60_l2_ok : checkDesubChildren certSigmaS10Tbl st_3478 A0 0 T 2 d60_l2 = true := checkDesubChildren_cons_of d70_ok d60_l3_ok
private def d71 : DesubTree := (DL 0)
private theorem d71_ok : checkDesubTree certSigmaS10Tbl st_3478 (A0.setS 0 1) d71 = true := rfl
private def d60_l1 : List DesubTree := d71 :: d60_l2
private theorem d60_l1_ok : checkDesubChildren certSigmaS10Tbl st_3478 A0 0 T 1 d60_l1 = true := checkDesubChildren_cons_of d71_ok d60_l2_ok
private def d72 : DesubTree := (DL 0)
private theorem d72_ok : checkDesubTree certSigmaS10Tbl st_3478 (A0.setS 0 0) d72 = true := rfl
private def d60_l0 : List DesubTree := d72 :: d60_l1
private theorem d60_l0_ok : checkDesubChildren certSigmaS10Tbl st_3478 A0 0 T 0 d60_l0 = true := checkDesubChildren_cons_of d72_ok d60_l1_ok
private def d60 : DesubTree := BS 0 d60_l0
private theorem d60_ok : checkDesubTree certSigmaS10Tbl st_3478 A0 d60 = true := checkDesubTree_branchS_of rfl d60_l0_ok
private theorem st_3478_ok : ∃ st mv, certSigmaS10Tbl.get 3478 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3478) (mv := MD d60) rfl (checkSigmaMove_desub_of rfl d60_ok)

private def st_3479 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d73_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d73_tl_ok : checkDesubChildren certSigmaS10Tbl st_3479 A0 0 T 7 d73_tl = true := rfl
private def d74_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d74_tl_ok : checkDesubChildren certSigmaS10Tbl st_3479 (A0.setS 0 6) 1 F 5 d74_tl = true := rfl
private def d75_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 724 2 1 0 0 [6,9,8,7,5,4,3,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d75_tl_ok : checkDesubChildren certSigmaS10Tbl st_3479 ((A0.setS 0 6).setP 1 4) 2 T 0 d75_tl = true := rfl
private def d75 : DesubTree := BS 2 d75_tl
private theorem d75_ok : checkDesubTree certSigmaS10Tbl st_3479 ((A0.setS 0 6).setP 1 4) d75 = true := checkDesubTree_branchS_of rfl d75_tl_ok
private def d74_l4 : List DesubTree := d75 :: d74_tl
private theorem d74_l4_ok : checkDesubChildren certSigmaS10Tbl st_3479 (A0.setS 0 6) 1 F 4 d74_l4 = true := checkDesubChildren_cons_of d75_ok d74_tl_ok
private def d76 : DesubTree := (DG 2 1)
private theorem d76_ok : checkDesubTree certSigmaS10Tbl st_3479 ((A0.setS 0 6).setP 1 3) d76 = true := rfl
private def d74_l3 : List DesubTree := d76 :: d74_l4
private theorem d74_l3_ok : checkDesubChildren certSigmaS10Tbl st_3479 (A0.setS 0 6) 1 F 3 d74_l3 = true := checkDesubChildren_cons_of d76_ok d74_l4_ok
private def d77 : DesubTree := (DG 2 1)
private theorem d77_ok : checkDesubTree certSigmaS10Tbl st_3479 ((A0.setS 0 6).setP 1 2) d77 = true := rfl
private def d74_l2 : List DesubTree := d77 :: d74_l3
private theorem d74_l2_ok : checkDesubChildren certSigmaS10Tbl st_3479 (A0.setS 0 6) 1 F 2 d74_l2 = true := checkDesubChildren_cons_of d77_ok d74_l3_ok
private def d78 : DesubTree := (DG 2 1)
private theorem d78_ok : checkDesubTree certSigmaS10Tbl st_3479 ((A0.setS 0 6).setP 1 1) d78 = true := rfl
private def d74_l1 : List DesubTree := d78 :: d74_l2
private theorem d74_l1_ok : checkDesubChildren certSigmaS10Tbl st_3479 (A0.setS 0 6) 1 F 1 d74_l1 = true := checkDesubChildren_cons_of d78_ok d74_l2_ok
private def d79 : DesubTree := (DG 2 1)
private theorem d79_ok : checkDesubTree certSigmaS10Tbl st_3479 ((A0.setS 0 6).setP 1 0) d79 = true := rfl
private def d74_l0 : List DesubTree := d79 :: d74_l1
private theorem d74_l0_ok : checkDesubChildren certSigmaS10Tbl st_3479 (A0.setS 0 6) 1 F 0 d74_l0 = true := checkDesubChildren_cons_of d79_ok d74_l1_ok
private def d74 : DesubTree := BP 1 d74_l0
private theorem d74_ok : checkDesubTree certSigmaS10Tbl st_3479 (A0.setS 0 6) d74 = true := checkDesubTree_branchP_of rfl d74_l0_ok
private def d73_l6 : List DesubTree := d74 :: d73_tl
private theorem d73_l6_ok : checkDesubChildren certSigmaS10Tbl st_3479 A0 0 T 6 d73_l6 = true := checkDesubChildren_cons_of d74_ok d73_tl_ok
private def d80 : DesubTree := (DL 0)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl st_3479 (A0.setS 0 5) d80 = true := rfl
private def d73_l5 : List DesubTree := d80 :: d73_l6
private theorem d73_l5_ok : checkDesubChildren certSigmaS10Tbl st_3479 A0 0 T 5 d73_l5 = true := checkDesubChildren_cons_of d80_ok d73_l6_ok
private def d81 : DesubTree := (DL 0)
private theorem d81_ok : checkDesubTree certSigmaS10Tbl st_3479 (A0.setS 0 4) d81 = true := rfl
private def d73_l4 : List DesubTree := d81 :: d73_l5
private theorem d73_l4_ok : checkDesubChildren certSigmaS10Tbl st_3479 A0 0 T 4 d73_l4 = true := checkDesubChildren_cons_of d81_ok d73_l5_ok
private def d82 : DesubTree := (DL 0)
private theorem d82_ok : checkDesubTree certSigmaS10Tbl st_3479 (A0.setS 0 3) d82 = true := rfl
private def d73_l3 : List DesubTree := d82 :: d73_l4
private theorem d73_l3_ok : checkDesubChildren certSigmaS10Tbl st_3479 A0 0 T 3 d73_l3 = true := checkDesubChildren_cons_of d82_ok d73_l4_ok
private def d83 : DesubTree := (DL 0)
private theorem d83_ok : checkDesubTree certSigmaS10Tbl st_3479 (A0.setS 0 2) d83 = true := rfl
private def d73_l2 : List DesubTree := d83 :: d73_l3
private theorem d73_l2_ok : checkDesubChildren certSigmaS10Tbl st_3479 A0 0 T 2 d73_l2 = true := checkDesubChildren_cons_of d83_ok d73_l3_ok
private def d84 : DesubTree := (DL 0)
private theorem d84_ok : checkDesubTree certSigmaS10Tbl st_3479 (A0.setS 0 1) d84 = true := rfl
private def d73_l1 : List DesubTree := d84 :: d73_l2
private theorem d73_l1_ok : checkDesubChildren certSigmaS10Tbl st_3479 A0 0 T 1 d73_l1 = true := checkDesubChildren_cons_of d84_ok d73_l2_ok
private def d85 : DesubTree := (DL 0)
private theorem d85_ok : checkDesubTree certSigmaS10Tbl st_3479 (A0.setS 0 0) d85 = true := rfl
private def d73_l0 : List DesubTree := d85 :: d73_l1
private theorem d73_l0_ok : checkDesubChildren certSigmaS10Tbl st_3479 A0 0 T 0 d73_l0 = true := checkDesubChildren_cons_of d85_ok d73_l1_ok
private def d73 : DesubTree := BS 0 d73_l0
private theorem d73_ok : checkDesubTree certSigmaS10Tbl st_3479 A0 d73 = true := checkDesubTree_branchS_of rfl d73_l0_ok
private theorem st_3479_ok : ∃ st mv, certSigmaS10Tbl.get 3479 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3479) (mv := MD d73) rfl (checkSigmaMove_desub_of rfl d73_ok)

private def st_3480 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d86_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d86_tl_ok : checkDesubChildren certSigmaS10Tbl st_3480 A0 0 T 7 d86_tl = true := rfl
private def d87_tl : List DesubTree := [(DG 2 1)]
private theorem d87_tl_ok : checkDesubChildren certSigmaS10Tbl st_3480 (A0.setS 0 6) 1 F 8 d87_tl = true := rfl
private def d88_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 777 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d88_tl_ok : checkDesubChildren certSigmaS10Tbl st_3480 ((A0.setS 0 6).setP 1 7) 2 T 0 d88_tl = true := rfl
private def d88 : DesubTree := BS 2 d88_tl
private theorem d88_ok : checkDesubTree certSigmaS10Tbl st_3480 ((A0.setS 0 6).setP 1 7) d88 = true := checkDesubTree_branchS_of rfl d88_tl_ok
private def d87_l7 : List DesubTree := d88 :: d87_tl
private theorem d87_l7_ok : checkDesubChildren certSigmaS10Tbl st_3480 (A0.setS 0 6) 1 F 7 d87_l7 = true := checkDesubChildren_cons_of d88_ok d87_tl_ok
private def d89 : DesubTree := (DG 2 1)
private theorem d89_ok : checkDesubTree certSigmaS10Tbl st_3480 ((A0.setS 0 6).setP 1 6) d89 = true := rfl
private def d87_l6 : List DesubTree := d89 :: d87_l7
private theorem d87_l6_ok : checkDesubChildren certSigmaS10Tbl st_3480 (A0.setS 0 6) 1 F 6 d87_l6 = true := checkDesubChildren_cons_of d89_ok d87_l7_ok
private def d90 : DesubTree := (DG 2 1)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl st_3480 ((A0.setS 0 6).setP 1 5) d90 = true := rfl
private def d87_l5 : List DesubTree := d90 :: d87_l6
private theorem d87_l5_ok : checkDesubChildren certSigmaS10Tbl st_3480 (A0.setS 0 6) 1 F 5 d87_l5 = true := checkDesubChildren_cons_of d90_ok d87_l6_ok
private def d91 : DesubTree := (DG 2 1)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl st_3480 ((A0.setS 0 6).setP 1 4) d91 = true := rfl
private def d87_l4 : List DesubTree := d91 :: d87_l5
private theorem d87_l4_ok : checkDesubChildren certSigmaS10Tbl st_3480 (A0.setS 0 6) 1 F 4 d87_l4 = true := checkDesubChildren_cons_of d91_ok d87_l5_ok
private def d92 : DesubTree := (DG 2 1)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl st_3480 ((A0.setS 0 6).setP 1 3) d92 = true := rfl
private def d87_l3 : List DesubTree := d92 :: d87_l4
private theorem d87_l3_ok : checkDesubChildren certSigmaS10Tbl st_3480 (A0.setS 0 6) 1 F 3 d87_l3 = true := checkDesubChildren_cons_of d92_ok d87_l4_ok
private def d93 : DesubTree := (DG 2 1)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl st_3480 ((A0.setS 0 6).setP 1 2) d93 = true := rfl
private def d87_l2 : List DesubTree := d93 :: d87_l3
private theorem d87_l2_ok : checkDesubChildren certSigmaS10Tbl st_3480 (A0.setS 0 6) 1 F 2 d87_l2 = true := checkDesubChildren_cons_of d93_ok d87_l3_ok
private def d94 : DesubTree := (DG 2 1)
private theorem d94_ok : checkDesubTree certSigmaS10Tbl st_3480 ((A0.setS 0 6).setP 1 1) d94 = true := rfl
private def d87_l1 : List DesubTree := d94 :: d87_l2
private theorem d87_l1_ok : checkDesubChildren certSigmaS10Tbl st_3480 (A0.setS 0 6) 1 F 1 d87_l1 = true := checkDesubChildren_cons_of d94_ok d87_l2_ok
private def d95 : DesubTree := (DG 2 1)
private theorem d95_ok : checkDesubTree certSigmaS10Tbl st_3480 ((A0.setS 0 6).setP 1 0) d95 = true := rfl
private def d87_l0 : List DesubTree := d95 :: d87_l1
private theorem d87_l0_ok : checkDesubChildren certSigmaS10Tbl st_3480 (A0.setS 0 6) 1 F 0 d87_l0 = true := checkDesubChildren_cons_of d95_ok d87_l1_ok
private def d87 : DesubTree := BP 1 d87_l0
private theorem d87_ok : checkDesubTree certSigmaS10Tbl st_3480 (A0.setS 0 6) d87 = true := checkDesubTree_branchP_of rfl d87_l0_ok
private def d86_l6 : List DesubTree := d87 :: d86_tl
private theorem d86_l6_ok : checkDesubChildren certSigmaS10Tbl st_3480 A0 0 T 6 d86_l6 = true := checkDesubChildren_cons_of d87_ok d86_tl_ok
private def d96 : DesubTree := (DL 0)
private theorem d96_ok : checkDesubTree certSigmaS10Tbl st_3480 (A0.setS 0 5) d96 = true := rfl
private def d86_l5 : List DesubTree := d96 :: d86_l6
private theorem d86_l5_ok : checkDesubChildren certSigmaS10Tbl st_3480 A0 0 T 5 d86_l5 = true := checkDesubChildren_cons_of d96_ok d86_l6_ok
private def d97 : DesubTree := (DL 0)
private theorem d97_ok : checkDesubTree certSigmaS10Tbl st_3480 (A0.setS 0 4) d97 = true := rfl
private def d86_l4 : List DesubTree := d97 :: d86_l5
private theorem d86_l4_ok : checkDesubChildren certSigmaS10Tbl st_3480 A0 0 T 4 d86_l4 = true := checkDesubChildren_cons_of d97_ok d86_l5_ok
private def d98 : DesubTree := (DL 0)
private theorem d98_ok : checkDesubTree certSigmaS10Tbl st_3480 (A0.setS 0 3) d98 = true := rfl
private def d86_l3 : List DesubTree := d98 :: d86_l4
private theorem d86_l3_ok : checkDesubChildren certSigmaS10Tbl st_3480 A0 0 T 3 d86_l3 = true := checkDesubChildren_cons_of d98_ok d86_l4_ok
private def d99 : DesubTree := (DL 0)
private theorem d99_ok : checkDesubTree certSigmaS10Tbl st_3480 (A0.setS 0 2) d99 = true := rfl
private def d86_l2 : List DesubTree := d99 :: d86_l3
private theorem d86_l2_ok : checkDesubChildren certSigmaS10Tbl st_3480 A0 0 T 2 d86_l2 = true := checkDesubChildren_cons_of d99_ok d86_l3_ok
private def d100 : DesubTree := (DL 0)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl st_3480 (A0.setS 0 1) d100 = true := rfl
private def d86_l1 : List DesubTree := d100 :: d86_l2
private theorem d86_l1_ok : checkDesubChildren certSigmaS10Tbl st_3480 A0 0 T 1 d86_l1 = true := checkDesubChildren_cons_of d100_ok d86_l2_ok
private def d101 : DesubTree := (DL 0)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl st_3480 (A0.setS 0 0) d101 = true := rfl
private def d86_l0 : List DesubTree := d101 :: d86_l1
private theorem d86_l0_ok : checkDesubChildren certSigmaS10Tbl st_3480 A0 0 T 0 d86_l0 = true := checkDesubChildren_cons_of d101_ok d86_l1_ok
private def d86 : DesubTree := BS 0 d86_l0
private theorem d86_ok : checkDesubTree certSigmaS10Tbl st_3480 A0 d86 = true := checkDesubTree_branchS_of rfl d86_l0_ok
private theorem st_3480_ok : ∃ st mv, certSigmaS10Tbl.get 3480 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3480) (mv := MD d86) rfl (checkSigmaMove_desub_of rfl d86_ok)

private def st_3481 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d102_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 784 1 0 0 0 [4,6,7,5,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d102_tl_ok : checkDesubChildren certSigmaS10Tbl st_3481 A0 0 T 0 d102_tl = true := rfl
private def d102 : DesubTree := BS 0 d102_tl
private theorem d102_ok : checkDesubTree certSigmaS10Tbl st_3481 A0 d102 = true := checkDesubTree_branchS_of rfl d102_tl_ok
private theorem st_3481_ok : ∃ st mv, certSigmaS10Tbl.get 3481 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3481) (mv := MD d102) rfl (checkSigmaMove_desub_of rfl d102_ok)

private def st_3482 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d103_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1482 1 0 0 0 [4,6,7,5,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d103_tl_ok : checkDesubChildren certSigmaS10Tbl st_3482 A0 0 T 0 d103_tl = true := rfl
private def d103 : DesubTree := BS 0 d103_tl
private theorem d103_ok : checkDesubTree certSigmaS10Tbl st_3482 A0 d103 = true := checkDesubTree_branchS_of rfl d103_tl_ok
private theorem st_3482_ok : ∃ st mv, certSigmaS10Tbl.get 3482 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3482) (mv := MD d103) rfl (checkSigmaMove_desub_of rfl d103_ok)

private def st_3483 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d104_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DN (SW 787 1 0 0 0 [4,5,7,8,6,0,1,2,3])),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d104_tl_ok : checkDesubChildren certSigmaS10Tbl st_3483 A0 0 T 0 d104_tl = true := rfl
private def d104 : DesubTree := BS 0 d104_tl
private theorem d104_ok : checkDesubTree certSigmaS10Tbl st_3483 A0 d104 = true := checkDesubTree_branchS_of rfl d104_tl_ok
private theorem st_3483_ok : ∃ st mv, certSigmaS10Tbl.get 3483 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3483) (mv := MD d104) rfl (checkSigmaMove_desub_of rfl d104_ok)

private def st_3484 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d105_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DN (SW 3751 1 0 0 0 [4,5,7,8,6,0,1,2,3])),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d105_tl_ok : checkDesubChildren certSigmaS10Tbl st_3484 A0 0 T 0 d105_tl = true := rfl
private def d105 : DesubTree := BS 0 d105_tl
private theorem d105_ok : checkDesubTree certSigmaS10Tbl st_3484 A0 d105 = true := checkDesubTree_branchS_of rfl d105_tl_ok
private theorem st_3484_ok : ∃ st mv, certSigmaS10Tbl.get 3484 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3484) (mv := MD d105) rfl (checkSigmaMove_desub_of rfl d105_ok)

private def st_3485 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 3)
private def d106_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3765 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d106_tl_ok : checkDesubChildren certSigmaS10Tbl st_3485 A0 0 T 0 d106_tl = true := rfl
private def d106 : DesubTree := BS 0 d106_tl
private theorem d106_ok : checkDesubTree certSigmaS10Tbl st_3485 A0 d106 = true := checkDesubTree_branchS_of rfl d106_tl_ok
private theorem st_3485_ok : ∃ st mv, certSigmaS10Tbl.get 3485 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3485) (mv := MD d106) rfl (checkSigmaMove_desub_of rfl d106_ok)

private def sl2 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3767 0 0 0 0 [0,1,2,3,4])),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 3486 sl2 = true := rfl

private def st_3487 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d107_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d107_tl_ok : checkDesubChildren certSigmaS10Tbl st_3487 A0 0 T 7 d107_tl = true := rfl
private def d108_tl : List DesubTree := [(DG 2 1)]
private theorem d108_tl_ok : checkDesubChildren certSigmaS10Tbl st_3487 (A0.setS 0 6) 1 F 8 d108_tl = true := rfl
private def d109_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 3796 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d109_tl_ok : checkDesubChildren certSigmaS10Tbl st_3487 ((A0.setS 0 6).setP 1 7) 2 T 0 d109_tl = true := rfl
private def d109 : DesubTree := BS 2 d109_tl
private theorem d109_ok : checkDesubTree certSigmaS10Tbl st_3487 ((A0.setS 0 6).setP 1 7) d109 = true := checkDesubTree_branchS_of rfl d109_tl_ok
private def d108_l7 : List DesubTree := d109 :: d108_tl
private theorem d108_l7_ok : checkDesubChildren certSigmaS10Tbl st_3487 (A0.setS 0 6) 1 F 7 d108_l7 = true := checkDesubChildren_cons_of d109_ok d108_tl_ok
private def d110 : DesubTree := (DG 2 1)
private theorem d110_ok : checkDesubTree certSigmaS10Tbl st_3487 ((A0.setS 0 6).setP 1 6) d110 = true := rfl
private def d108_l6 : List DesubTree := d110 :: d108_l7
private theorem d108_l6_ok : checkDesubChildren certSigmaS10Tbl st_3487 (A0.setS 0 6) 1 F 6 d108_l6 = true := checkDesubChildren_cons_of d110_ok d108_l7_ok
private def d111 : DesubTree := (DG 2 1)
private theorem d111_ok : checkDesubTree certSigmaS10Tbl st_3487 ((A0.setS 0 6).setP 1 5) d111 = true := rfl
private def d108_l5 : List DesubTree := d111 :: d108_l6
private theorem d108_l5_ok : checkDesubChildren certSigmaS10Tbl st_3487 (A0.setS 0 6) 1 F 5 d108_l5 = true := checkDesubChildren_cons_of d111_ok d108_l6_ok
private def d112 : DesubTree := (DG 2 1)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl st_3487 ((A0.setS 0 6).setP 1 4) d112 = true := rfl
private def d108_l4 : List DesubTree := d112 :: d108_l5
private theorem d108_l4_ok : checkDesubChildren certSigmaS10Tbl st_3487 (A0.setS 0 6) 1 F 4 d108_l4 = true := checkDesubChildren_cons_of d112_ok d108_l5_ok
private def d113 : DesubTree := (DG 2 1)
private theorem d113_ok : checkDesubTree certSigmaS10Tbl st_3487 ((A0.setS 0 6).setP 1 3) d113 = true := rfl
private def d108_l3 : List DesubTree := d113 :: d108_l4
private theorem d108_l3_ok : checkDesubChildren certSigmaS10Tbl st_3487 (A0.setS 0 6) 1 F 3 d108_l3 = true := checkDesubChildren_cons_of d113_ok d108_l4_ok
private def d114 : DesubTree := (DG 2 1)
private theorem d114_ok : checkDesubTree certSigmaS10Tbl st_3487 ((A0.setS 0 6).setP 1 2) d114 = true := rfl
private def d108_l2 : List DesubTree := d114 :: d108_l3
private theorem d108_l2_ok : checkDesubChildren certSigmaS10Tbl st_3487 (A0.setS 0 6) 1 F 2 d108_l2 = true := checkDesubChildren_cons_of d114_ok d108_l3_ok
private def d115 : DesubTree := (DG 2 1)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl st_3487 ((A0.setS 0 6).setP 1 1) d115 = true := rfl
private def d108_l1 : List DesubTree := d115 :: d108_l2
private theorem d108_l1_ok : checkDesubChildren certSigmaS10Tbl st_3487 (A0.setS 0 6) 1 F 1 d108_l1 = true := checkDesubChildren_cons_of d115_ok d108_l2_ok
private def d116 : DesubTree := (DG 2 1)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl st_3487 ((A0.setS 0 6).setP 1 0) d116 = true := rfl
private def d108_l0 : List DesubTree := d116 :: d108_l1
private theorem d108_l0_ok : checkDesubChildren certSigmaS10Tbl st_3487 (A0.setS 0 6) 1 F 0 d108_l0 = true := checkDesubChildren_cons_of d116_ok d108_l1_ok
private def d108 : DesubTree := BP 1 d108_l0
private theorem d108_ok : checkDesubTree certSigmaS10Tbl st_3487 (A0.setS 0 6) d108 = true := checkDesubTree_branchP_of rfl d108_l0_ok
private def d107_l6 : List DesubTree := d108 :: d107_tl
private theorem d107_l6_ok : checkDesubChildren certSigmaS10Tbl st_3487 A0 0 T 6 d107_l6 = true := checkDesubChildren_cons_of d108_ok d107_tl_ok
private def d117 : DesubTree := (DL 0)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl st_3487 (A0.setS 0 5) d117 = true := rfl
private def d107_l5 : List DesubTree := d117 :: d107_l6
private theorem d107_l5_ok : checkDesubChildren certSigmaS10Tbl st_3487 A0 0 T 5 d107_l5 = true := checkDesubChildren_cons_of d117_ok d107_l6_ok
private def d118 : DesubTree := (DL 0)
private theorem d118_ok : checkDesubTree certSigmaS10Tbl st_3487 (A0.setS 0 4) d118 = true := rfl
private def d107_l4 : List DesubTree := d118 :: d107_l5
private theorem d107_l4_ok : checkDesubChildren certSigmaS10Tbl st_3487 A0 0 T 4 d107_l4 = true := checkDesubChildren_cons_of d118_ok d107_l5_ok
private def d119 : DesubTree := (DL 0)
private theorem d119_ok : checkDesubTree certSigmaS10Tbl st_3487 (A0.setS 0 3) d119 = true := rfl
private def d107_l3 : List DesubTree := d119 :: d107_l4
private theorem d107_l3_ok : checkDesubChildren certSigmaS10Tbl st_3487 A0 0 T 3 d107_l3 = true := checkDesubChildren_cons_of d119_ok d107_l4_ok
private def d120 : DesubTree := (DL 0)
private theorem d120_ok : checkDesubTree certSigmaS10Tbl st_3487 (A0.setS 0 2) d120 = true := rfl
private def d107_l2 : List DesubTree := d120 :: d107_l3
private theorem d107_l2_ok : checkDesubChildren certSigmaS10Tbl st_3487 A0 0 T 2 d107_l2 = true := checkDesubChildren_cons_of d120_ok d107_l3_ok
private def d121 : DesubTree := (DL 0)
private theorem d121_ok : checkDesubTree certSigmaS10Tbl st_3487 (A0.setS 0 1) d121 = true := rfl
private def d107_l1 : List DesubTree := d121 :: d107_l2
private theorem d107_l1_ok : checkDesubChildren certSigmaS10Tbl st_3487 A0 0 T 1 d107_l1 = true := checkDesubChildren_cons_of d121_ok d107_l2_ok
private def d122 : DesubTree := (DL 0)
private theorem d122_ok : checkDesubTree certSigmaS10Tbl st_3487 (A0.setS 0 0) d122 = true := rfl
private def d107_l0 : List DesubTree := d122 :: d107_l1
private theorem d107_l0_ok : checkDesubChildren certSigmaS10Tbl st_3487 A0 0 T 0 d107_l0 = true := checkDesubChildren_cons_of d122_ok d107_l1_ok
private def d107 : DesubTree := BS 0 d107_l0
private theorem d107_ok : checkDesubTree certSigmaS10Tbl st_3487 A0 d107 = true := checkDesubTree_branchS_of rfl d107_l0_ok
private theorem st_3487_ok : ∃ st mv, certSigmaS10Tbl.get 3487 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3487) (mv := MD d107) rfl (checkSigmaMove_desub_of rfl d107_ok)

private def st_3488 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d123_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DN (SW 3801 1 0 0 0 [4,5,7,8,6,0,1,2,3])),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d123_tl_ok : checkDesubChildren certSigmaS10Tbl st_3488 A0 0 T 0 d123_tl = true := rfl
private def d123 : DesubTree := BS 0 d123_tl
private theorem d123_ok : checkDesubTree certSigmaS10Tbl st_3488 A0 d123 = true := checkDesubTree_branchS_of rfl d123_tl_ok
private theorem st_3488_ok : ∃ st mv, certSigmaS10Tbl.get 3488 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3488) (mv := MD d123) rfl (checkSigmaMove_desub_of rfl d123_ok)

private def st_3489 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d124_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3809 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d124_tl_ok : checkDesubChildren certSigmaS10Tbl st_3489 A0 0 T 0 d124_tl = true := rfl
private def d124 : DesubTree := BS 0 d124_tl
private theorem d124_ok : checkDesubTree certSigmaS10Tbl st_3489 A0 d124 = true := checkDesubTree_branchS_of rfl d124_tl_ok
private theorem st_3489_ok : ∃ st mv, certSigmaS10Tbl.get 3489 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3489) (mv := MD d124) rfl (checkSigmaMove_desub_of rfl d124_ok)

private def st_3490 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 15)
private def d125_tl : List DesubTree := [(DR 0)]
private theorem d125_tl_ok : checkDesubChildren certSigmaS10Tbl st_3490 A0 0 F 8 d125_tl = true := rfl
private def d126_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d126_tl_ok : checkDesubChildren certSigmaS10Tbl st_3490 (A0.setP 0 7) 1 T 7 d126_tl = true := rfl
private def d127_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d127_tl_ok : checkDesubChildren certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 6) 3 F 5 d127_tl = true := rfl
private def d128_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d128_tl_ok : checkDesubChildren certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 7 d128_tl = true := rfl
private def d129_tl : List DesubTree := [(DR 2),(DR 2),(DG 3 0),(DG 3 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 671 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 3 0),(DR 2),(DR 2),(DG 3 0)]
private theorem d129_tl_ok : checkDesubChildren certSigmaS10Tbl st_3490 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 6) 1 F 0 d129_tl = true := rfl
private def d129 : DesubTree := BP 1 d129_tl
private theorem d129_ok : checkDesubTree certSigmaS10Tbl st_3490 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 6) d129 = true := checkDesubTree_branchP_of rfl d129_tl_ok
private def d128_l6 : List DesubTree := d129 :: d128_tl
private theorem d128_l6_ok : checkDesubChildren certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 6 d128_l6 = true := checkDesubChildren_cons_of d129_ok d128_tl_ok
private def d130 : DesubTree := (DG 1 0)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl st_3490 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 5) d130 = true := rfl
private def d128_l5 : List DesubTree := d130 :: d128_l6
private theorem d128_l5_ok : checkDesubChildren certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 5 d128_l5 = true := checkDesubChildren_cons_of d130_ok d128_l6_ok
private def d131 : DesubTree := (DG 1 0)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl st_3490 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 4) d131 = true := rfl
private def d128_l4 : List DesubTree := d131 :: d128_l5
private theorem d128_l4_ok : checkDesubChildren certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 4 d128_l4 = true := checkDesubChildren_cons_of d131_ok d128_l5_ok
private def d132 : DesubTree := (DG 1 0)
private theorem d132_ok : checkDesubTree certSigmaS10Tbl st_3490 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 3) d132 = true := rfl
private def d128_l3 : List DesubTree := d132 :: d128_l4
private theorem d128_l3_ok : checkDesubChildren certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 3 d128_l3 = true := checkDesubChildren_cons_of d132_ok d128_l4_ok
private def d133 : DesubTree := (DG 1 0)
private theorem d133_ok : checkDesubTree certSigmaS10Tbl st_3490 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 2) d133 = true := rfl
private def d128_l2 : List DesubTree := d133 :: d128_l3
private theorem d128_l2_ok : checkDesubChildren certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 2 d128_l2 = true := checkDesubChildren_cons_of d133_ok d128_l3_ok
private def d134 : DesubTree := (DG 1 0)
private theorem d134_ok : checkDesubTree certSigmaS10Tbl st_3490 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 1) d134 = true := rfl
private def d128_l1 : List DesubTree := d134 :: d128_l2
private theorem d128_l1_ok : checkDesubChildren certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 1 d128_l1 = true := checkDesubChildren_cons_of d134_ok d128_l2_ok
private def d135 : DesubTree := (DG 1 0)
private theorem d135_ok : checkDesubTree certSigmaS10Tbl st_3490 ((((A0.setP 0 7).setS 1 6).setP 3 4).setS 2 0) d135 = true := rfl
private def d128_l0 : List DesubTree := d135 :: d128_l1
private theorem d128_l0_ok : checkDesubChildren certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 4) 2 T 0 d128_l0 = true := checkDesubChildren_cons_of d135_ok d128_l1_ok
private def d128 : DesubTree := BS 2 d128_l0
private theorem d128_ok : checkDesubTree certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 4) d128 = true := checkDesubTree_branchS_of rfl d128_l0_ok
private def d127_l4 : List DesubTree := d128 :: d127_tl
private theorem d127_l4_ok : checkDesubChildren certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 6) 3 F 4 d127_l4 = true := checkDesubChildren_cons_of d128_ok d127_tl_ok
private def d136 : DesubTree := (DG 4 1)
private theorem d136_ok : checkDesubTree certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 3) d136 = true := rfl
private def d127_l3 : List DesubTree := d136 :: d127_l4
private theorem d127_l3_ok : checkDesubChildren certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 6) 3 F 3 d127_l3 = true := checkDesubChildren_cons_of d136_ok d127_l4_ok
private def d137 : DesubTree := (DG 4 1)
private theorem d137_ok : checkDesubTree certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 2) d137 = true := rfl
private def d127_l2 : List DesubTree := d137 :: d127_l3
private theorem d127_l2_ok : checkDesubChildren certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 6) 3 F 2 d127_l2 = true := checkDesubChildren_cons_of d137_ok d127_l3_ok
private def d138 : DesubTree := (DG 4 1)
private theorem d138_ok : checkDesubTree certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 1) d138 = true := rfl
private def d127_l1 : List DesubTree := d138 :: d127_l2
private theorem d127_l1_ok : checkDesubChildren certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 6) 3 F 1 d127_l1 = true := checkDesubChildren_cons_of d138_ok d127_l2_ok
private def d139 : DesubTree := (DG 4 1)
private theorem d139_ok : checkDesubTree certSigmaS10Tbl st_3490 (((A0.setP 0 7).setS 1 6).setP 3 0) d139 = true := rfl
private def d127_l0 : List DesubTree := d139 :: d127_l1
private theorem d127_l0_ok : checkDesubChildren certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 6) 3 F 0 d127_l0 = true := checkDesubChildren_cons_of d139_ok d127_l1_ok
private def d127 : DesubTree := BP 3 d127_l0
private theorem d127_ok : checkDesubTree certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 6) d127 = true := checkDesubTree_branchP_of rfl d127_l0_ok
private def d126_l6 : List DesubTree := d127 :: d126_tl
private theorem d126_l6_ok : checkDesubChildren certSigmaS10Tbl st_3490 (A0.setP 0 7) 1 T 6 d126_l6 = true := checkDesubChildren_cons_of d127_ok d126_tl_ok
private def d140 : DesubTree := (DG 0 0)
private theorem d140_ok : checkDesubTree certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 5) d140 = true := rfl
private def d126_l5 : List DesubTree := d140 :: d126_l6
private theorem d126_l5_ok : checkDesubChildren certSigmaS10Tbl st_3490 (A0.setP 0 7) 1 T 5 d126_l5 = true := checkDesubChildren_cons_of d140_ok d126_l6_ok
private def d141 : DesubTree := (DG 0 0)
private theorem d141_ok : checkDesubTree certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 4) d141 = true := rfl
private def d126_l4 : List DesubTree := d141 :: d126_l5
private theorem d126_l4_ok : checkDesubChildren certSigmaS10Tbl st_3490 (A0.setP 0 7) 1 T 4 d126_l4 = true := checkDesubChildren_cons_of d141_ok d126_l5_ok
private def d142 : DesubTree := (DG 0 0)
private theorem d142_ok : checkDesubTree certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 3) d142 = true := rfl
private def d126_l3 : List DesubTree := d142 :: d126_l4
private theorem d126_l3_ok : checkDesubChildren certSigmaS10Tbl st_3490 (A0.setP 0 7) 1 T 3 d126_l3 = true := checkDesubChildren_cons_of d142_ok d126_l4_ok
private def d143 : DesubTree := (DG 0 0)
private theorem d143_ok : checkDesubTree certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 2) d143 = true := rfl
private def d126_l2 : List DesubTree := d143 :: d126_l3
private theorem d126_l2_ok : checkDesubChildren certSigmaS10Tbl st_3490 (A0.setP 0 7) 1 T 2 d126_l2 = true := checkDesubChildren_cons_of d143_ok d126_l3_ok
private def d144 : DesubTree := (DG 0 0)
private theorem d144_ok : checkDesubTree certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 1) d144 = true := rfl
private def d126_l1 : List DesubTree := d144 :: d126_l2
private theorem d126_l1_ok : checkDesubChildren certSigmaS10Tbl st_3490 (A0.setP 0 7) 1 T 1 d126_l1 = true := checkDesubChildren_cons_of d144_ok d126_l2_ok
private def d145 : DesubTree := (DG 0 0)
private theorem d145_ok : checkDesubTree certSigmaS10Tbl st_3490 ((A0.setP 0 7).setS 1 0) d145 = true := rfl
private def d126_l0 : List DesubTree := d145 :: d126_l1
private theorem d126_l0_ok : checkDesubChildren certSigmaS10Tbl st_3490 (A0.setP 0 7) 1 T 0 d126_l0 = true := checkDesubChildren_cons_of d145_ok d126_l1_ok
private def d126 : DesubTree := BS 1 d126_l0
private theorem d126_ok : checkDesubTree certSigmaS10Tbl st_3490 (A0.setP 0 7) d126 = true := checkDesubTree_branchS_of rfl d126_l0_ok
private def d125_l7 : List DesubTree := d126 :: d125_tl
private theorem d125_l7_ok : checkDesubChildren certSigmaS10Tbl st_3490 A0 0 F 7 d125_l7 = true := checkDesubChildren_cons_of d126_ok d125_tl_ok
private def d146 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 3 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d146_ok : checkDesubTree certSigmaS10Tbl st_3490 (A0.setP 0 6) d146 = true := rfl
private def d125_l6 : List DesubTree := d146 :: d125_l7
private theorem d125_l6_ok : checkDesubChildren certSigmaS10Tbl st_3490 A0 0 F 6 d125_l6 = true := checkDesubChildren_cons_of d146_ok d125_l7_ok
private def d147 : DesubTree := (DR 0)
private theorem d147_ok : checkDesubTree certSigmaS10Tbl st_3490 (A0.setP 0 5) d147 = true := rfl
private def d125_l5 : List DesubTree := d147 :: d125_l6
private theorem d125_l5_ok : checkDesubChildren certSigmaS10Tbl st_3490 A0 0 F 5 d125_l5 = true := checkDesubChildren_cons_of d147_ok d125_l6_ok
private def d148 : DesubTree := (DR 0)
private theorem d148_ok : checkDesubTree certSigmaS10Tbl st_3490 (A0.setP 0 4) d148 = true := rfl
private def d125_l4 : List DesubTree := d148 :: d125_l5
private theorem d125_l4_ok : checkDesubChildren certSigmaS10Tbl st_3490 A0 0 F 4 d125_l4 = true := checkDesubChildren_cons_of d148_ok d125_l5_ok
private def d149 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d149_ok : checkDesubTree certSigmaS10Tbl st_3490 (A0.setP 0 3) d149 = true := rfl
private def d125_l3 : List DesubTree := d149 :: d125_l4
private theorem d125_l3_ok : checkDesubChildren certSigmaS10Tbl st_3490 A0 0 F 3 d125_l3 = true := checkDesubChildren_cons_of d149_ok d125_l4_ok
private def d150 : DesubTree := (DR 0)
private theorem d150_ok : checkDesubTree certSigmaS10Tbl st_3490 (A0.setP 0 2) d150 = true := rfl
private def d125_l2 : List DesubTree := d150 :: d125_l3
private theorem d125_l2_ok : checkDesubChildren certSigmaS10Tbl st_3490 A0 0 F 2 d125_l2 = true := checkDesubChildren_cons_of d150_ok d125_l3_ok
private def d151 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 3 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])])
private theorem d151_ok : checkDesubTree certSigmaS10Tbl st_3490 (A0.setP 0 1) d151 = true := rfl
private def d125_l1 : List DesubTree := d151 :: d125_l2
private theorem d125_l1_ok : checkDesubChildren certSigmaS10Tbl st_3490 A0 0 F 1 d125_l1 = true := checkDesubChildren_cons_of d151_ok d125_l2_ok
private def d152 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 3 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 3 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d152_ok : checkDesubTree certSigmaS10Tbl st_3490 (A0.setP 0 0) d152 = true := rfl
private def d125_l0 : List DesubTree := d152 :: d125_l1
private theorem d125_l0_ok : checkDesubChildren certSigmaS10Tbl st_3490 A0 0 F 0 d125_l0 = true := checkDesubChildren_cons_of d152_ok d125_l1_ok
private def d125 : DesubTree := BP 0 d125_l0
private theorem d125_ok : checkDesubTree certSigmaS10Tbl st_3490 A0 d125 = true := checkDesubTree_branchP_of rfl d125_l0_ok
private theorem st_3490_ok : ∃ st mv, certSigmaS10Tbl.get 3490 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3490) (mv := MD d125) rfl (checkSigmaMove_desub_of rfl d125_ok)

private def st_3491 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d153_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d153_tl_ok : checkDesubChildren certSigmaS10Tbl st_3491 A0 0 T 7 d153_tl = true := rfl
private def d154_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d154_tl_ok : checkDesubChildren certSigmaS10Tbl st_3491 (A0.setS 0 6) 2 F 5 d154_tl = true := rfl
private def d155_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3726 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d155_tl_ok : checkDesubChildren certSigmaS10Tbl st_3491 ((A0.setS 0 6).setP 2 4) 1 T 0 d155_tl = true := rfl
private def d155 : DesubTree := BS 1 d155_tl
private theorem d155_ok : checkDesubTree certSigmaS10Tbl st_3491 ((A0.setS 0 6).setP 2 4) d155 = true := checkDesubTree_branchS_of rfl d155_tl_ok
private def d154_l4 : List DesubTree := d155 :: d154_tl
private theorem d154_l4_ok : checkDesubChildren certSigmaS10Tbl st_3491 (A0.setS 0 6) 2 F 4 d154_l4 = true := checkDesubChildren_cons_of d155_ok d154_tl_ok
private def d156 : DesubTree := (DG 3 1)
private theorem d156_ok : checkDesubTree certSigmaS10Tbl st_3491 ((A0.setS 0 6).setP 2 3) d156 = true := rfl
private def d154_l3 : List DesubTree := d156 :: d154_l4
private theorem d154_l3_ok : checkDesubChildren certSigmaS10Tbl st_3491 (A0.setS 0 6) 2 F 3 d154_l3 = true := checkDesubChildren_cons_of d156_ok d154_l4_ok
private def d157 : DesubTree := (DG 3 1)
private theorem d157_ok : checkDesubTree certSigmaS10Tbl st_3491 ((A0.setS 0 6).setP 2 2) d157 = true := rfl
private def d154_l2 : List DesubTree := d157 :: d154_l3
private theorem d154_l2_ok : checkDesubChildren certSigmaS10Tbl st_3491 (A0.setS 0 6) 2 F 2 d154_l2 = true := checkDesubChildren_cons_of d157_ok d154_l3_ok
private def d158 : DesubTree := (DG 3 1)
private theorem d158_ok : checkDesubTree certSigmaS10Tbl st_3491 ((A0.setS 0 6).setP 2 1) d158 = true := rfl
private def d154_l1 : List DesubTree := d158 :: d154_l2
private theorem d154_l1_ok : checkDesubChildren certSigmaS10Tbl st_3491 (A0.setS 0 6) 2 F 1 d154_l1 = true := checkDesubChildren_cons_of d158_ok d154_l2_ok
private def d159 : DesubTree := (DG 3 1)
private theorem d159_ok : checkDesubTree certSigmaS10Tbl st_3491 ((A0.setS 0 6).setP 2 0) d159 = true := rfl
private def d154_l0 : List DesubTree := d159 :: d154_l1
private theorem d154_l0_ok : checkDesubChildren certSigmaS10Tbl st_3491 (A0.setS 0 6) 2 F 0 d154_l0 = true := checkDesubChildren_cons_of d159_ok d154_l1_ok
private def d154 : DesubTree := BP 2 d154_l0
private theorem d154_ok : checkDesubTree certSigmaS10Tbl st_3491 (A0.setS 0 6) d154 = true := checkDesubTree_branchP_of rfl d154_l0_ok
private def d153_l6 : List DesubTree := d154 :: d153_tl
private theorem d153_l6_ok : checkDesubChildren certSigmaS10Tbl st_3491 A0 0 T 6 d153_l6 = true := checkDesubChildren_cons_of d154_ok d153_tl_ok
private def d160 : DesubTree := (DL 0)
private theorem d160_ok : checkDesubTree certSigmaS10Tbl st_3491 (A0.setS 0 5) d160 = true := rfl
private def d153_l5 : List DesubTree := d160 :: d153_l6
private theorem d153_l5_ok : checkDesubChildren certSigmaS10Tbl st_3491 A0 0 T 5 d153_l5 = true := checkDesubChildren_cons_of d160_ok d153_l6_ok
private def d161 : DesubTree := (DL 0)
private theorem d161_ok : checkDesubTree certSigmaS10Tbl st_3491 (A0.setS 0 4) d161 = true := rfl
private def d153_l4 : List DesubTree := d161 :: d153_l5
private theorem d153_l4_ok : checkDesubChildren certSigmaS10Tbl st_3491 A0 0 T 4 d153_l4 = true := checkDesubChildren_cons_of d161_ok d153_l5_ok
private def d162 : DesubTree := (DL 0)
private theorem d162_ok : checkDesubTree certSigmaS10Tbl st_3491 (A0.setS 0 3) d162 = true := rfl
private def d153_l3 : List DesubTree := d162 :: d153_l4
private theorem d153_l3_ok : checkDesubChildren certSigmaS10Tbl st_3491 A0 0 T 3 d153_l3 = true := checkDesubChildren_cons_of d162_ok d153_l4_ok
private def d163 : DesubTree := (DL 0)
private theorem d163_ok : checkDesubTree certSigmaS10Tbl st_3491 (A0.setS 0 2) d163 = true := rfl
private def d153_l2 : List DesubTree := d163 :: d153_l3
private theorem d153_l2_ok : checkDesubChildren certSigmaS10Tbl st_3491 A0 0 T 2 d153_l2 = true := checkDesubChildren_cons_of d163_ok d153_l3_ok
private def d164 : DesubTree := (DL 0)
private theorem d164_ok : checkDesubTree certSigmaS10Tbl st_3491 (A0.setS 0 1) d164 = true := rfl
private def d153_l1 : List DesubTree := d164 :: d153_l2
private theorem d153_l1_ok : checkDesubChildren certSigmaS10Tbl st_3491 A0 0 T 1 d153_l1 = true := checkDesubChildren_cons_of d164_ok d153_l2_ok
private def d165 : DesubTree := (DL 0)
private theorem d165_ok : checkDesubTree certSigmaS10Tbl st_3491 (A0.setS 0 0) d165 = true := rfl
private def d153_l0 : List DesubTree := d165 :: d153_l1
private theorem d153_l0_ok : checkDesubChildren certSigmaS10Tbl st_3491 A0 0 T 0 d153_l0 = true := checkDesubChildren_cons_of d165_ok d153_l1_ok
private def d153 : DesubTree := BS 0 d153_l0
private theorem d153_ok : checkDesubTree certSigmaS10Tbl st_3491 A0 d153 = true := checkDesubTree_branchS_of rfl d153_l0_ok
private theorem st_3491_ok : ∃ st mv, certSigmaS10Tbl.get 3491 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3491) (mv := MD d153) rfl (checkSigmaMove_desub_of rfl d153_ok)

private def st_3492 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 7)
private def d166_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d166_tl_ok : checkDesubChildren certSigmaS10Tbl st_3492 A0 0 T 7 d166_tl = true := rfl
private def d167_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d167_tl_ok : checkDesubChildren certSigmaS10Tbl st_3492 (A0.setS 0 6) 2 F 5 d167_tl = true := rfl
private def d168_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d168_tl_ok : checkDesubChildren certSigmaS10Tbl st_3492 ((A0.setS 0 6).setP 2 4) 1 T 0 d168_tl = true := rfl
private def d168 : DesubTree := BS 1 d168_tl
private theorem d168_ok : checkDesubTree certSigmaS10Tbl st_3492 ((A0.setS 0 6).setP 2 4) d168 = true := checkDesubTree_branchS_of rfl d168_tl_ok
private def d167_l4 : List DesubTree := d168 :: d167_tl
private theorem d167_l4_ok : checkDesubChildren certSigmaS10Tbl st_3492 (A0.setS 0 6) 2 F 4 d167_l4 = true := checkDesubChildren_cons_of d168_ok d167_tl_ok
private def d169 : DesubTree := (DG 3 1)
private theorem d169_ok : checkDesubTree certSigmaS10Tbl st_3492 ((A0.setS 0 6).setP 2 3) d169 = true := rfl
private def d167_l3 : List DesubTree := d169 :: d167_l4
private theorem d167_l3_ok : checkDesubChildren certSigmaS10Tbl st_3492 (A0.setS 0 6) 2 F 3 d167_l3 = true := checkDesubChildren_cons_of d169_ok d167_l4_ok
private def d170 : DesubTree := (DG 3 1)
private theorem d170_ok : checkDesubTree certSigmaS10Tbl st_3492 ((A0.setS 0 6).setP 2 2) d170 = true := rfl
private def d167_l2 : List DesubTree := d170 :: d167_l3
private theorem d167_l2_ok : checkDesubChildren certSigmaS10Tbl st_3492 (A0.setS 0 6) 2 F 2 d167_l2 = true := checkDesubChildren_cons_of d170_ok d167_l3_ok
private def d171 : DesubTree := (DG 3 1)
private theorem d171_ok : checkDesubTree certSigmaS10Tbl st_3492 ((A0.setS 0 6).setP 2 1) d171 = true := rfl
private def d167_l1 : List DesubTree := d171 :: d167_l2
private theorem d167_l1_ok : checkDesubChildren certSigmaS10Tbl st_3492 (A0.setS 0 6) 2 F 1 d167_l1 = true := checkDesubChildren_cons_of d171_ok d167_l2_ok
private def d172 : DesubTree := (DG 3 1)
private theorem d172_ok : checkDesubTree certSigmaS10Tbl st_3492 ((A0.setS 0 6).setP 2 0) d172 = true := rfl
private def d167_l0 : List DesubTree := d172 :: d167_l1
private theorem d167_l0_ok : checkDesubChildren certSigmaS10Tbl st_3492 (A0.setS 0 6) 2 F 0 d167_l0 = true := checkDesubChildren_cons_of d172_ok d167_l1_ok
private def d167 : DesubTree := BP 2 d167_l0
private theorem d167_ok : checkDesubTree certSigmaS10Tbl st_3492 (A0.setS 0 6) d167 = true := checkDesubTree_branchP_of rfl d167_l0_ok
private def d166_l6 : List DesubTree := d167 :: d166_tl
private theorem d166_l6_ok : checkDesubChildren certSigmaS10Tbl st_3492 A0 0 T 6 d166_l6 = true := checkDesubChildren_cons_of d167_ok d166_tl_ok
private def d173 : DesubTree := (DL 0)
private theorem d173_ok : checkDesubTree certSigmaS10Tbl st_3492 (A0.setS 0 5) d173 = true := rfl
private def d166_l5 : List DesubTree := d173 :: d166_l6
private theorem d166_l5_ok : checkDesubChildren certSigmaS10Tbl st_3492 A0 0 T 5 d166_l5 = true := checkDesubChildren_cons_of d173_ok d166_l6_ok
private def d174 : DesubTree := (DL 0)
private theorem d174_ok : checkDesubTree certSigmaS10Tbl st_3492 (A0.setS 0 4) d174 = true := rfl
private def d166_l4 : List DesubTree := d174 :: d166_l5
private theorem d166_l4_ok : checkDesubChildren certSigmaS10Tbl st_3492 A0 0 T 4 d166_l4 = true := checkDesubChildren_cons_of d174_ok d166_l5_ok
private def d175 : DesubTree := (DL 0)
private theorem d175_ok : checkDesubTree certSigmaS10Tbl st_3492 (A0.setS 0 3) d175 = true := rfl
private def d166_l3 : List DesubTree := d175 :: d166_l4
private theorem d166_l3_ok : checkDesubChildren certSigmaS10Tbl st_3492 A0 0 T 3 d166_l3 = true := checkDesubChildren_cons_of d175_ok d166_l4_ok
private def d176 : DesubTree := (DL 0)
private theorem d176_ok : checkDesubTree certSigmaS10Tbl st_3492 (A0.setS 0 2) d176 = true := rfl
private def d166_l2 : List DesubTree := d176 :: d166_l3
private theorem d166_l2_ok : checkDesubChildren certSigmaS10Tbl st_3492 A0 0 T 2 d166_l2 = true := checkDesubChildren_cons_of d176_ok d166_l3_ok
private def d177 : DesubTree := (DL 0)
private theorem d177_ok : checkDesubTree certSigmaS10Tbl st_3492 (A0.setS 0 1) d177 = true := rfl
private def d166_l1 : List DesubTree := d177 :: d166_l2
private theorem d166_l1_ok : checkDesubChildren certSigmaS10Tbl st_3492 A0 0 T 1 d166_l1 = true := checkDesubChildren_cons_of d177_ok d166_l2_ok
private def d178 : DesubTree := (DL 0)
private theorem d178_ok : checkDesubTree certSigmaS10Tbl st_3492 (A0.setS 0 0) d178 = true := rfl
private def d166_l0 : List DesubTree := d178 :: d166_l1
private theorem d166_l0_ok : checkDesubChildren certSigmaS10Tbl st_3492 A0 0 T 0 d166_l0 = true := checkDesubChildren_cons_of d178_ok d166_l1_ok
private def d166 : DesubTree := BS 0 d166_l0
private theorem d166_ok : checkDesubTree certSigmaS10Tbl st_3492 A0 d166 = true := checkDesubTree_branchS_of rfl d166_l0_ok
private theorem st_3492_ok : ∃ st mv, certSigmaS10Tbl.get 3492 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3492) (mv := MD d166) rfl (checkSigmaMove_desub_of rfl d166_ok)

private def st_3493 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d179_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d179_tl_ok : checkDesubChildren certSigmaS10Tbl st_3493 A0 0 T 7 d179_tl = true := rfl
private def d180_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d180_tl_ok : checkDesubChildren certSigmaS10Tbl st_3493 (A0.setS 0 6) 1 F 5 d180_tl = true := rfl
private def d181_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(BS 2 [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 775 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]),(DL 3),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d181_tl_ok : checkDesubChildren certSigmaS10Tbl st_3493 ((A0.setS 0 6).setP 1 4) 2 F 0 d181_tl = true := rfl
private def d181 : DesubTree := BP 2 d181_tl
private theorem d181_ok : checkDesubTree certSigmaS10Tbl st_3493 ((A0.setS 0 6).setP 1 4) d181 = true := checkDesubTree_branchP_of rfl d181_tl_ok
private def d180_l4 : List DesubTree := d181 :: d180_tl
private theorem d180_l4_ok : checkDesubChildren certSigmaS10Tbl st_3493 (A0.setS 0 6) 1 F 4 d180_l4 = true := checkDesubChildren_cons_of d181_ok d180_tl_ok
private def d182 : DesubTree := (DG 1 1)
private theorem d182_ok : checkDesubTree certSigmaS10Tbl st_3493 ((A0.setS 0 6).setP 1 3) d182 = true := rfl
private def d180_l3 : List DesubTree := d182 :: d180_l4
private theorem d180_l3_ok : checkDesubChildren certSigmaS10Tbl st_3493 (A0.setS 0 6) 1 F 3 d180_l3 = true := checkDesubChildren_cons_of d182_ok d180_l4_ok
private def d183 : DesubTree := (DG 1 1)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl st_3493 ((A0.setS 0 6).setP 1 2) d183 = true := rfl
private def d180_l2 : List DesubTree := d183 :: d180_l3
private theorem d180_l2_ok : checkDesubChildren certSigmaS10Tbl st_3493 (A0.setS 0 6) 1 F 2 d180_l2 = true := checkDesubChildren_cons_of d183_ok d180_l3_ok
private def d184 : DesubTree := (DG 1 1)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl st_3493 ((A0.setS 0 6).setP 1 1) d184 = true := rfl
private def d180_l1 : List DesubTree := d184 :: d180_l2
private theorem d180_l1_ok : checkDesubChildren certSigmaS10Tbl st_3493 (A0.setS 0 6) 1 F 1 d180_l1 = true := checkDesubChildren_cons_of d184_ok d180_l2_ok
private def d185 : DesubTree := (DG 1 1)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl st_3493 ((A0.setS 0 6).setP 1 0) d185 = true := rfl
private def d180_l0 : List DesubTree := d185 :: d180_l1
private theorem d180_l0_ok : checkDesubChildren certSigmaS10Tbl st_3493 (A0.setS 0 6) 1 F 0 d180_l0 = true := checkDesubChildren_cons_of d185_ok d180_l1_ok
private def d180 : DesubTree := BP 1 d180_l0
private theorem d180_ok : checkDesubTree certSigmaS10Tbl st_3493 (A0.setS 0 6) d180 = true := checkDesubTree_branchP_of rfl d180_l0_ok
private def d179_l6 : List DesubTree := d180 :: d179_tl
private theorem d179_l6_ok : checkDesubChildren certSigmaS10Tbl st_3493 A0 0 T 6 d179_l6 = true := checkDesubChildren_cons_of d180_ok d179_tl_ok
private def d186 : DesubTree := (DL 0)
private theorem d186_ok : checkDesubTree certSigmaS10Tbl st_3493 (A0.setS 0 5) d186 = true := rfl
private def d179_l5 : List DesubTree := d186 :: d179_l6
private theorem d179_l5_ok : checkDesubChildren certSigmaS10Tbl st_3493 A0 0 T 5 d179_l5 = true := checkDesubChildren_cons_of d186_ok d179_l6_ok
private def d187 : DesubTree := (DL 0)
private theorem d187_ok : checkDesubTree certSigmaS10Tbl st_3493 (A0.setS 0 4) d187 = true := rfl
private def d179_l4 : List DesubTree := d187 :: d179_l5
private theorem d179_l4_ok : checkDesubChildren certSigmaS10Tbl st_3493 A0 0 T 4 d179_l4 = true := checkDesubChildren_cons_of d187_ok d179_l5_ok
private def d188 : DesubTree := (DL 0)
private theorem d188_ok : checkDesubTree certSigmaS10Tbl st_3493 (A0.setS 0 3) d188 = true := rfl
private def d179_l3 : List DesubTree := d188 :: d179_l4
private theorem d179_l3_ok : checkDesubChildren certSigmaS10Tbl st_3493 A0 0 T 3 d179_l3 = true := checkDesubChildren_cons_of d188_ok d179_l4_ok
private def d189 : DesubTree := (DL 0)
private theorem d189_ok : checkDesubTree certSigmaS10Tbl st_3493 (A0.setS 0 2) d189 = true := rfl
private def d179_l2 : List DesubTree := d189 :: d179_l3
private theorem d179_l2_ok : checkDesubChildren certSigmaS10Tbl st_3493 A0 0 T 2 d179_l2 = true := checkDesubChildren_cons_of d189_ok d179_l3_ok
private def d190 : DesubTree := (DL 0)
private theorem d190_ok : checkDesubTree certSigmaS10Tbl st_3493 (A0.setS 0 1) d190 = true := rfl
private def d179_l1 : List DesubTree := d190 :: d179_l2
private theorem d179_l1_ok : checkDesubChildren certSigmaS10Tbl st_3493 A0 0 T 1 d179_l1 = true := checkDesubChildren_cons_of d190_ok d179_l2_ok
private def d191 : DesubTree := (DL 0)
private theorem d191_ok : checkDesubTree certSigmaS10Tbl st_3493 (A0.setS 0 0) d191 = true := rfl
private def d179_l0 : List DesubTree := d191 :: d179_l1
private theorem d179_l0_ok : checkDesubChildren certSigmaS10Tbl st_3493 A0 0 T 0 d179_l0 = true := checkDesubChildren_cons_of d191_ok d179_l1_ok
private def d179 : DesubTree := BS 0 d179_l0
private theorem d179_ok : checkDesubTree certSigmaS10Tbl st_3493 A0 d179 = true := checkDesubTree_branchS_of rfl d179_l0_ok
private theorem st_3493_ok : ∃ st mv, certSigmaS10Tbl.get 3493 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3493) (mv := MD d179) rfl (checkSigmaMove_desub_of rfl d179_ok)

private def st_3494 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d192_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d192_tl_ok : checkDesubChildren certSigmaS10Tbl st_3494 A0 0 T 7 d192_tl = true := rfl
private def d193_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d193_tl_ok : checkDesubChildren certSigmaS10Tbl st_3494 (A0.setS 0 6) 1 F 5 d193_tl = true := rfl
private def d194_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(BS 2 [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1112 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]),(DL 3),(DL 3),(DL 3),(DL 3)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d194_tl_ok : checkDesubChildren certSigmaS10Tbl st_3494 ((A0.setS 0 6).setP 1 4) 2 F 0 d194_tl = true := rfl
private def d194 : DesubTree := BP 2 d194_tl
private theorem d194_ok : checkDesubTree certSigmaS10Tbl st_3494 ((A0.setS 0 6).setP 1 4) d194 = true := checkDesubTree_branchP_of rfl d194_tl_ok
private def d193_l4 : List DesubTree := d194 :: d193_tl
private theorem d193_l4_ok : checkDesubChildren certSigmaS10Tbl st_3494 (A0.setS 0 6) 1 F 4 d193_l4 = true := checkDesubChildren_cons_of d194_ok d193_tl_ok
private def d195 : DesubTree := (DG 1 1)
private theorem d195_ok : checkDesubTree certSigmaS10Tbl st_3494 ((A0.setS 0 6).setP 1 3) d195 = true := rfl
private def d193_l3 : List DesubTree := d195 :: d193_l4
private theorem d193_l3_ok : checkDesubChildren certSigmaS10Tbl st_3494 (A0.setS 0 6) 1 F 3 d193_l3 = true := checkDesubChildren_cons_of d195_ok d193_l4_ok
private def d196 : DesubTree := (DG 1 1)
private theorem d196_ok : checkDesubTree certSigmaS10Tbl st_3494 ((A0.setS 0 6).setP 1 2) d196 = true := rfl
private def d193_l2 : List DesubTree := d196 :: d193_l3
private theorem d193_l2_ok : checkDesubChildren certSigmaS10Tbl st_3494 (A0.setS 0 6) 1 F 2 d193_l2 = true := checkDesubChildren_cons_of d196_ok d193_l3_ok
private def d197 : DesubTree := (DG 1 1)
private theorem d197_ok : checkDesubTree certSigmaS10Tbl st_3494 ((A0.setS 0 6).setP 1 1) d197 = true := rfl
private def d193_l1 : List DesubTree := d197 :: d193_l2
private theorem d193_l1_ok : checkDesubChildren certSigmaS10Tbl st_3494 (A0.setS 0 6) 1 F 1 d193_l1 = true := checkDesubChildren_cons_of d197_ok d193_l2_ok
private def d198 : DesubTree := (DG 1 1)
private theorem d198_ok : checkDesubTree certSigmaS10Tbl st_3494 ((A0.setS 0 6).setP 1 0) d198 = true := rfl
private def d193_l0 : List DesubTree := d198 :: d193_l1
private theorem d193_l0_ok : checkDesubChildren certSigmaS10Tbl st_3494 (A0.setS 0 6) 1 F 0 d193_l0 = true := checkDesubChildren_cons_of d198_ok d193_l1_ok
private def d193 : DesubTree := BP 1 d193_l0
private theorem d193_ok : checkDesubTree certSigmaS10Tbl st_3494 (A0.setS 0 6) d193 = true := checkDesubTree_branchP_of rfl d193_l0_ok
private def d192_l6 : List DesubTree := d193 :: d192_tl
private theorem d192_l6_ok : checkDesubChildren certSigmaS10Tbl st_3494 A0 0 T 6 d192_l6 = true := checkDesubChildren_cons_of d193_ok d192_tl_ok
private def d199 : DesubTree := (DL 0)
private theorem d199_ok : checkDesubTree certSigmaS10Tbl st_3494 (A0.setS 0 5) d199 = true := rfl
private def d192_l5 : List DesubTree := d199 :: d192_l6
private theorem d192_l5_ok : checkDesubChildren certSigmaS10Tbl st_3494 A0 0 T 5 d192_l5 = true := checkDesubChildren_cons_of d199_ok d192_l6_ok
private def d200 : DesubTree := (DL 0)
private theorem d200_ok : checkDesubTree certSigmaS10Tbl st_3494 (A0.setS 0 4) d200 = true := rfl
private def d192_l4 : List DesubTree := d200 :: d192_l5
private theorem d192_l4_ok : checkDesubChildren certSigmaS10Tbl st_3494 A0 0 T 4 d192_l4 = true := checkDesubChildren_cons_of d200_ok d192_l5_ok
private def d201 : DesubTree := (DL 0)
private theorem d201_ok : checkDesubTree certSigmaS10Tbl st_3494 (A0.setS 0 3) d201 = true := rfl
private def d192_l3 : List DesubTree := d201 :: d192_l4
private theorem d192_l3_ok : checkDesubChildren certSigmaS10Tbl st_3494 A0 0 T 3 d192_l3 = true := checkDesubChildren_cons_of d201_ok d192_l4_ok
private def d202 : DesubTree := (DL 0)
private theorem d202_ok : checkDesubTree certSigmaS10Tbl st_3494 (A0.setS 0 2) d202 = true := rfl
private def d192_l2 : List DesubTree := d202 :: d192_l3
private theorem d192_l2_ok : checkDesubChildren certSigmaS10Tbl st_3494 A0 0 T 2 d192_l2 = true := checkDesubChildren_cons_of d202_ok d192_l3_ok
private def d203 : DesubTree := (DL 0)
private theorem d203_ok : checkDesubTree certSigmaS10Tbl st_3494 (A0.setS 0 1) d203 = true := rfl
private def d192_l1 : List DesubTree := d203 :: d192_l2
private theorem d192_l1_ok : checkDesubChildren certSigmaS10Tbl st_3494 A0 0 T 1 d192_l1 = true := checkDesubChildren_cons_of d203_ok d192_l2_ok
private def d204 : DesubTree := (DL 0)
private theorem d204_ok : checkDesubTree certSigmaS10Tbl st_3494 (A0.setS 0 0) d204 = true := rfl
private def d192_l0 : List DesubTree := d204 :: d192_l1
private theorem d192_l0_ok : checkDesubChildren certSigmaS10Tbl st_3494 A0 0 T 0 d192_l0 = true := checkDesubChildren_cons_of d204_ok d192_l1_ok
private def d192 : DesubTree := BS 0 d192_l0
private theorem d192_ok : checkDesubTree certSigmaS10Tbl st_3494 A0 d192 = true := checkDesubTree_branchS_of rfl d192_l0_ok
private theorem st_3494_ok : ∃ st mv, certSigmaS10Tbl.get 3494 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3494) (mv := MD d192) rfl (checkSigmaMove_desub_of rfl d192_ok)

private def st_3495 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d205_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3800 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d205_tl_ok : checkDesubChildren certSigmaS10Tbl st_3495 A0 0 T 0 d205_tl = true := rfl
private def d205 : DesubTree := BS 0 d205_tl
private theorem d205_ok : checkDesubTree certSigmaS10Tbl st_3495 A0 d205 = true := checkDesubTree_branchS_of rfl d205_tl_ok
private theorem st_3495_ok : ∃ st mv, certSigmaS10Tbl.get 3495 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3495) (mv := MD d205) rfl (checkSigmaMove_desub_of rfl d205_ok)

private def st_3496 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d206_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d206_tl_ok : checkDesubChildren certSigmaS10Tbl st_3496 A0 0 T 7 d206_tl = true := rfl
private def d207_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d207_tl_ok : checkDesubChildren certSigmaS10Tbl st_3496 (A0.setS 0 6) 1 F 5 d207_tl = true := rfl
private def d208_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 710 2 1 0 0 [6,9,8,7,5,4,3,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d208_tl_ok : checkDesubChildren certSigmaS10Tbl st_3496 ((A0.setS 0 6).setP 1 4) 2 T 0 d208_tl = true := rfl
private def d208 : DesubTree := BS 2 d208_tl
private theorem d208_ok : checkDesubTree certSigmaS10Tbl st_3496 ((A0.setS 0 6).setP 1 4) d208 = true := checkDesubTree_branchS_of rfl d208_tl_ok
private def d207_l4 : List DesubTree := d208 :: d207_tl
private theorem d207_l4_ok : checkDesubChildren certSigmaS10Tbl st_3496 (A0.setS 0 6) 1 F 4 d207_l4 = true := checkDesubChildren_cons_of d208_ok d207_tl_ok
private def d209 : DesubTree := (DG 2 1)
private theorem d209_ok : checkDesubTree certSigmaS10Tbl st_3496 ((A0.setS 0 6).setP 1 3) d209 = true := rfl
private def d207_l3 : List DesubTree := d209 :: d207_l4
private theorem d207_l3_ok : checkDesubChildren certSigmaS10Tbl st_3496 (A0.setS 0 6) 1 F 3 d207_l3 = true := checkDesubChildren_cons_of d209_ok d207_l4_ok
private def d210 : DesubTree := (DG 2 1)
private theorem d210_ok : checkDesubTree certSigmaS10Tbl st_3496 ((A0.setS 0 6).setP 1 2) d210 = true := rfl
private def d207_l2 : List DesubTree := d210 :: d207_l3
private theorem d207_l2_ok : checkDesubChildren certSigmaS10Tbl st_3496 (A0.setS 0 6) 1 F 2 d207_l2 = true := checkDesubChildren_cons_of d210_ok d207_l3_ok
private def d211 : DesubTree := (DG 2 1)
private theorem d211_ok : checkDesubTree certSigmaS10Tbl st_3496 ((A0.setS 0 6).setP 1 1) d211 = true := rfl
private def d207_l1 : List DesubTree := d211 :: d207_l2
private theorem d207_l1_ok : checkDesubChildren certSigmaS10Tbl st_3496 (A0.setS 0 6) 1 F 1 d207_l1 = true := checkDesubChildren_cons_of d211_ok d207_l2_ok
private def d212 : DesubTree := (DG 2 1)
private theorem d212_ok : checkDesubTree certSigmaS10Tbl st_3496 ((A0.setS 0 6).setP 1 0) d212 = true := rfl
private def d207_l0 : List DesubTree := d212 :: d207_l1
private theorem d207_l0_ok : checkDesubChildren certSigmaS10Tbl st_3496 (A0.setS 0 6) 1 F 0 d207_l0 = true := checkDesubChildren_cons_of d212_ok d207_l1_ok
private def d207 : DesubTree := BP 1 d207_l0
private theorem d207_ok : checkDesubTree certSigmaS10Tbl st_3496 (A0.setS 0 6) d207 = true := checkDesubTree_branchP_of rfl d207_l0_ok
private def d206_l6 : List DesubTree := d207 :: d206_tl
private theorem d206_l6_ok : checkDesubChildren certSigmaS10Tbl st_3496 A0 0 T 6 d206_l6 = true := checkDesubChildren_cons_of d207_ok d206_tl_ok
private def d213 : DesubTree := (DL 0)
private theorem d213_ok : checkDesubTree certSigmaS10Tbl st_3496 (A0.setS 0 5) d213 = true := rfl
private def d206_l5 : List DesubTree := d213 :: d206_l6
private theorem d206_l5_ok : checkDesubChildren certSigmaS10Tbl st_3496 A0 0 T 5 d206_l5 = true := checkDesubChildren_cons_of d213_ok d206_l6_ok
private def d214 : DesubTree := (DL 0)
private theorem d214_ok : checkDesubTree certSigmaS10Tbl st_3496 (A0.setS 0 4) d214 = true := rfl
private def d206_l4 : List DesubTree := d214 :: d206_l5
private theorem d206_l4_ok : checkDesubChildren certSigmaS10Tbl st_3496 A0 0 T 4 d206_l4 = true := checkDesubChildren_cons_of d214_ok d206_l5_ok
private def d215 : DesubTree := (DL 0)
private theorem d215_ok : checkDesubTree certSigmaS10Tbl st_3496 (A0.setS 0 3) d215 = true := rfl
private def d206_l3 : List DesubTree := d215 :: d206_l4
private theorem d206_l3_ok : checkDesubChildren certSigmaS10Tbl st_3496 A0 0 T 3 d206_l3 = true := checkDesubChildren_cons_of d215_ok d206_l4_ok
private def d216 : DesubTree := (DL 0)
private theorem d216_ok : checkDesubTree certSigmaS10Tbl st_3496 (A0.setS 0 2) d216 = true := rfl
private def d206_l2 : List DesubTree := d216 :: d206_l3
private theorem d206_l2_ok : checkDesubChildren certSigmaS10Tbl st_3496 A0 0 T 2 d206_l2 = true := checkDesubChildren_cons_of d216_ok d206_l3_ok
private def d217 : DesubTree := (DL 0)
private theorem d217_ok : checkDesubTree certSigmaS10Tbl st_3496 (A0.setS 0 1) d217 = true := rfl
private def d206_l1 : List DesubTree := d217 :: d206_l2
private theorem d206_l1_ok : checkDesubChildren certSigmaS10Tbl st_3496 A0 0 T 1 d206_l1 = true := checkDesubChildren_cons_of d217_ok d206_l2_ok
private def d218 : DesubTree := (DL 0)
private theorem d218_ok : checkDesubTree certSigmaS10Tbl st_3496 (A0.setS 0 0) d218 = true := rfl
private def d206_l0 : List DesubTree := d218 :: d206_l1
private theorem d206_l0_ok : checkDesubChildren certSigmaS10Tbl st_3496 A0 0 T 0 d206_l0 = true := checkDesubChildren_cons_of d218_ok d206_l1_ok
private def d206 : DesubTree := BS 0 d206_l0
private theorem d206_ok : checkDesubTree certSigmaS10Tbl st_3496 A0 d206 = true := checkDesubTree_branchS_of rfl d206_l0_ok
private theorem st_3496_ok : ∃ st mv, certSigmaS10Tbl.get 3496 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3496) (mv := MD d206) rfl (checkSigmaMove_desub_of rfl d206_ok)

private def st_3497 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d219_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 716 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d219_tl_ok : checkDesubChildren certSigmaS10Tbl st_3497 A0 0 T 0 d219_tl = true := rfl
private def d219 : DesubTree := BS 0 d219_tl
private theorem d219_ok : checkDesubTree certSigmaS10Tbl st_3497 A0 d219 = true := checkDesubTree_branchS_of rfl d219_tl_ok
private theorem st_3497_ok : ∃ st mv, certSigmaS10Tbl.get 3497 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3497) (mv := MD d219) rfl (checkSigmaMove_desub_of rfl d219_ok)

private def st_3498 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d220_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3720 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d220_tl_ok : checkDesubChildren certSigmaS10Tbl st_3498 A0 0 T 0 d220_tl = true := rfl
private def d220 : DesubTree := BS 0 d220_tl
private theorem d220_ok : checkDesubTree certSigmaS10Tbl st_3498 A0 d220 = true := checkDesubTree_branchS_of rfl d220_tl_ok
private theorem st_3498_ok : ∃ st mv, certSigmaS10Tbl.get 3498 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3498) (mv := MD d220) rfl (checkSigmaMove_desub_of rfl d220_ok)

private def st_3499 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d221_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1368 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d221_tl_ok : checkDesubChildren certSigmaS10Tbl st_3499 A0 0 T 0 d221_tl = true := rfl
private def d221 : DesubTree := BS 0 d221_tl
private theorem d221_ok : checkDesubTree certSigmaS10Tbl st_3499 A0 d221 = true := checkDesubTree_branchS_of rfl d221_tl_ok
private theorem st_3499_ok : ∃ st mv, certSigmaS10Tbl.get 3499 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3499) (mv := MD d221) rfl (checkSigmaMove_desub_of rfl d221_ok)

private def sl3 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3805 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 3500 sl3 = true := rfl

private def st_3501 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d222_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d222_tl_ok : checkDesubChildren certSigmaS10Tbl st_3501 A0 0 T 7 d222_tl = true := rfl
private def d223_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d223_tl_ok : checkDesubChildren certSigmaS10Tbl st_3501 (A0.setS 0 6) 1 F 5 d223_tl = true := rfl
private def d224_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 3738 2 1 0 0 [6,9,8,7,5,4,3,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d224_tl_ok : checkDesubChildren certSigmaS10Tbl st_3501 ((A0.setS 0 6).setP 1 4) 2 T 0 d224_tl = true := rfl
private def d224 : DesubTree := BS 2 d224_tl
private theorem d224_ok : checkDesubTree certSigmaS10Tbl st_3501 ((A0.setS 0 6).setP 1 4) d224 = true := checkDesubTree_branchS_of rfl d224_tl_ok
private def d223_l4 : List DesubTree := d224 :: d223_tl
private theorem d223_l4_ok : checkDesubChildren certSigmaS10Tbl st_3501 (A0.setS 0 6) 1 F 4 d223_l4 = true := checkDesubChildren_cons_of d224_ok d223_tl_ok
private def d225 : DesubTree := (DG 2 1)
private theorem d225_ok : checkDesubTree certSigmaS10Tbl st_3501 ((A0.setS 0 6).setP 1 3) d225 = true := rfl
private def d223_l3 : List DesubTree := d225 :: d223_l4
private theorem d223_l3_ok : checkDesubChildren certSigmaS10Tbl st_3501 (A0.setS 0 6) 1 F 3 d223_l3 = true := checkDesubChildren_cons_of d225_ok d223_l4_ok
private def d226 : DesubTree := (DG 2 1)
private theorem d226_ok : checkDesubTree certSigmaS10Tbl st_3501 ((A0.setS 0 6).setP 1 2) d226 = true := rfl
private def d223_l2 : List DesubTree := d226 :: d223_l3
private theorem d223_l2_ok : checkDesubChildren certSigmaS10Tbl st_3501 (A0.setS 0 6) 1 F 2 d223_l2 = true := checkDesubChildren_cons_of d226_ok d223_l3_ok
private def d227 : DesubTree := (DG 2 1)
private theorem d227_ok : checkDesubTree certSigmaS10Tbl st_3501 ((A0.setS 0 6).setP 1 1) d227 = true := rfl
private def d223_l1 : List DesubTree := d227 :: d223_l2
private theorem d223_l1_ok : checkDesubChildren certSigmaS10Tbl st_3501 (A0.setS 0 6) 1 F 1 d223_l1 = true := checkDesubChildren_cons_of d227_ok d223_l2_ok
private def d228 : DesubTree := (DG 2 1)
private theorem d228_ok : checkDesubTree certSigmaS10Tbl st_3501 ((A0.setS 0 6).setP 1 0) d228 = true := rfl
private def d223_l0 : List DesubTree := d228 :: d223_l1
private theorem d223_l0_ok : checkDesubChildren certSigmaS10Tbl st_3501 (A0.setS 0 6) 1 F 0 d223_l0 = true := checkDesubChildren_cons_of d228_ok d223_l1_ok
private def d223 : DesubTree := BP 1 d223_l0
private theorem d223_ok : checkDesubTree certSigmaS10Tbl st_3501 (A0.setS 0 6) d223 = true := checkDesubTree_branchP_of rfl d223_l0_ok
private def d222_l6 : List DesubTree := d223 :: d222_tl
private theorem d222_l6_ok : checkDesubChildren certSigmaS10Tbl st_3501 A0 0 T 6 d222_l6 = true := checkDesubChildren_cons_of d223_ok d222_tl_ok
private def d229 : DesubTree := (DL 0)
private theorem d229_ok : checkDesubTree certSigmaS10Tbl st_3501 (A0.setS 0 5) d229 = true := rfl
private def d222_l5 : List DesubTree := d229 :: d222_l6
private theorem d222_l5_ok : checkDesubChildren certSigmaS10Tbl st_3501 A0 0 T 5 d222_l5 = true := checkDesubChildren_cons_of d229_ok d222_l6_ok
private def d230 : DesubTree := (DL 0)
private theorem d230_ok : checkDesubTree certSigmaS10Tbl st_3501 (A0.setS 0 4) d230 = true := rfl
private def d222_l4 : List DesubTree := d230 :: d222_l5
private theorem d222_l4_ok : checkDesubChildren certSigmaS10Tbl st_3501 A0 0 T 4 d222_l4 = true := checkDesubChildren_cons_of d230_ok d222_l5_ok
private def d231 : DesubTree := (DL 0)
private theorem d231_ok : checkDesubTree certSigmaS10Tbl st_3501 (A0.setS 0 3) d231 = true := rfl
private def d222_l3 : List DesubTree := d231 :: d222_l4
private theorem d222_l3_ok : checkDesubChildren certSigmaS10Tbl st_3501 A0 0 T 3 d222_l3 = true := checkDesubChildren_cons_of d231_ok d222_l4_ok
private def d232 : DesubTree := (DL 0)
private theorem d232_ok : checkDesubTree certSigmaS10Tbl st_3501 (A0.setS 0 2) d232 = true := rfl
private def d222_l2 : List DesubTree := d232 :: d222_l3
private theorem d222_l2_ok : checkDesubChildren certSigmaS10Tbl st_3501 A0 0 T 2 d222_l2 = true := checkDesubChildren_cons_of d232_ok d222_l3_ok
private def d233 : DesubTree := (DL 0)
private theorem d233_ok : checkDesubTree certSigmaS10Tbl st_3501 (A0.setS 0 1) d233 = true := rfl
private def d222_l1 : List DesubTree := d233 :: d222_l2
private theorem d222_l1_ok : checkDesubChildren certSigmaS10Tbl st_3501 A0 0 T 1 d222_l1 = true := checkDesubChildren_cons_of d233_ok d222_l2_ok
private def d234 : DesubTree := (DL 0)
private theorem d234_ok : checkDesubTree certSigmaS10Tbl st_3501 (A0.setS 0 0) d234 = true := rfl
private def d222_l0 : List DesubTree := d234 :: d222_l1
private theorem d222_l0_ok : checkDesubChildren certSigmaS10Tbl st_3501 A0 0 T 0 d222_l0 = true := checkDesubChildren_cons_of d234_ok d222_l1_ok
private def d222 : DesubTree := BS 0 d222_l0
private theorem d222_ok : checkDesubTree certSigmaS10Tbl st_3501 A0 d222 = true := checkDesubTree_branchS_of rfl d222_l0_ok
private theorem st_3501_ok : ∃ st mv, certSigmaS10Tbl.get 3501 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3501) (mv := MD d222) rfl (checkSigmaMove_desub_of rfl d222_ok)

private def st_3502 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d235_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3748 1 0 0 0 [4,6,7,5,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d235_tl_ok : checkDesubChildren certSigmaS10Tbl st_3502 A0 0 T 0 d235_tl = true := rfl
private def d235 : DesubTree := BS 0 d235_tl
private theorem d235_ok : checkDesubTree certSigmaS10Tbl st_3502 A0 d235 = true := checkDesubTree_branchS_of rfl d235_tl_ok
private theorem st_3502_ok : ∃ st mv, certSigmaS10Tbl.get 3502 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3502) (mv := MD d235) rfl (checkSigmaMove_desub_of rfl d235_ok)

private def st_3503 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d236_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3732 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d236_tl_ok : checkDesubChildren certSigmaS10Tbl st_3503 A0 0 T 0 d236_tl = true := rfl
private def d236 : DesubTree := BS 0 d236_tl
private theorem d236_ok : checkDesubTree certSigmaS10Tbl st_3503 A0 d236 = true := checkDesubTree_branchS_of rfl d236_tl_ok
private theorem st_3503_ok : ∃ st mv, certSigmaS10Tbl.get 3503 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3503) (mv := MD d236) rfl (checkSigmaMove_desub_of rfl d236_ok)

private def st_3504 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d237_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d237_tl_ok : checkDesubChildren certSigmaS10Tbl st_3504 A0 0 T 7 d237_tl = true := rfl
private def d238_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d238_tl_ok : checkDesubChildren certSigmaS10Tbl st_3504 (A0.setS 0 6) 1 F 5 d238_tl = true := rfl
private def d239_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 776 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d239_tl_ok : checkDesubChildren certSigmaS10Tbl st_3504 ((A0.setS 0 6).setP 1 4) 2 T 0 d239_tl = true := rfl
private def d239 : DesubTree := BS 2 d239_tl
private theorem d239_ok : checkDesubTree certSigmaS10Tbl st_3504 ((A0.setS 0 6).setP 1 4) d239 = true := checkDesubTree_branchS_of rfl d239_tl_ok
private def d238_l4 : List DesubTree := d239 :: d238_tl
private theorem d238_l4_ok : checkDesubChildren certSigmaS10Tbl st_3504 (A0.setS 0 6) 1 F 4 d238_l4 = true := checkDesubChildren_cons_of d239_ok d238_tl_ok
private def d240 : DesubTree := (DG 2 1)
private theorem d240_ok : checkDesubTree certSigmaS10Tbl st_3504 ((A0.setS 0 6).setP 1 3) d240 = true := rfl
private def d238_l3 : List DesubTree := d240 :: d238_l4
private theorem d238_l3_ok : checkDesubChildren certSigmaS10Tbl st_3504 (A0.setS 0 6) 1 F 3 d238_l3 = true := checkDesubChildren_cons_of d240_ok d238_l4_ok
private def d241 : DesubTree := (DG 2 1)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl st_3504 ((A0.setS 0 6).setP 1 2) d241 = true := rfl
private def d238_l2 : List DesubTree := d241 :: d238_l3
private theorem d238_l2_ok : checkDesubChildren certSigmaS10Tbl st_3504 (A0.setS 0 6) 1 F 2 d238_l2 = true := checkDesubChildren_cons_of d241_ok d238_l3_ok
private def d242 : DesubTree := (DG 2 1)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl st_3504 ((A0.setS 0 6).setP 1 1) d242 = true := rfl
private def d238_l1 : List DesubTree := d242 :: d238_l2
private theorem d238_l1_ok : checkDesubChildren certSigmaS10Tbl st_3504 (A0.setS 0 6) 1 F 1 d238_l1 = true := checkDesubChildren_cons_of d242_ok d238_l2_ok
private def d243 : DesubTree := (DG 2 1)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl st_3504 ((A0.setS 0 6).setP 1 0) d243 = true := rfl
private def d238_l0 : List DesubTree := d243 :: d238_l1
private theorem d238_l0_ok : checkDesubChildren certSigmaS10Tbl st_3504 (A0.setS 0 6) 1 F 0 d238_l0 = true := checkDesubChildren_cons_of d243_ok d238_l1_ok
private def d238 : DesubTree := BP 1 d238_l0
private theorem d238_ok : checkDesubTree certSigmaS10Tbl st_3504 (A0.setS 0 6) d238 = true := checkDesubTree_branchP_of rfl d238_l0_ok
private def d237_l6 : List DesubTree := d238 :: d237_tl
private theorem d237_l6_ok : checkDesubChildren certSigmaS10Tbl st_3504 A0 0 T 6 d237_l6 = true := checkDesubChildren_cons_of d238_ok d237_tl_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl st_3504 (A0.setS 0 5) d244 = true := rfl
private def d237_l5 : List DesubTree := d244 :: d237_l6
private theorem d237_l5_ok : checkDesubChildren certSigmaS10Tbl st_3504 A0 0 T 5 d237_l5 = true := checkDesubChildren_cons_of d244_ok d237_l6_ok
private def d245 : DesubTree := (DL 0)
private theorem d245_ok : checkDesubTree certSigmaS10Tbl st_3504 (A0.setS 0 4) d245 = true := rfl
private def d237_l4 : List DesubTree := d245 :: d237_l5
private theorem d237_l4_ok : checkDesubChildren certSigmaS10Tbl st_3504 A0 0 T 4 d237_l4 = true := checkDesubChildren_cons_of d245_ok d237_l5_ok
private def d246 : DesubTree := (DL 0)
private theorem d246_ok : checkDesubTree certSigmaS10Tbl st_3504 (A0.setS 0 3) d246 = true := rfl
private def d237_l3 : List DesubTree := d246 :: d237_l4
private theorem d237_l3_ok : checkDesubChildren certSigmaS10Tbl st_3504 A0 0 T 3 d237_l3 = true := checkDesubChildren_cons_of d246_ok d237_l4_ok
private def d247 : DesubTree := (DL 0)
private theorem d247_ok : checkDesubTree certSigmaS10Tbl st_3504 (A0.setS 0 2) d247 = true := rfl
private def d237_l2 : List DesubTree := d247 :: d237_l3
private theorem d237_l2_ok : checkDesubChildren certSigmaS10Tbl st_3504 A0 0 T 2 d237_l2 = true := checkDesubChildren_cons_of d247_ok d237_l3_ok
private def d248 : DesubTree := (DL 0)
private theorem d248_ok : checkDesubTree certSigmaS10Tbl st_3504 (A0.setS 0 1) d248 = true := rfl
private def d237_l1 : List DesubTree := d248 :: d237_l2
private theorem d237_l1_ok : checkDesubChildren certSigmaS10Tbl st_3504 A0 0 T 1 d237_l1 = true := checkDesubChildren_cons_of d248_ok d237_l2_ok
private def d249 : DesubTree := (DL 0)
private theorem d249_ok : checkDesubTree certSigmaS10Tbl st_3504 (A0.setS 0 0) d249 = true := rfl
private def d237_l0 : List DesubTree := d249 :: d237_l1
private theorem d237_l0_ok : checkDesubChildren certSigmaS10Tbl st_3504 A0 0 T 0 d237_l0 = true := checkDesubChildren_cons_of d249_ok d237_l1_ok
private def d237 : DesubTree := BS 0 d237_l0
private theorem d237_ok : checkDesubTree certSigmaS10Tbl st_3504 A0 d237 = true := checkDesubTree_branchS_of rfl d237_l0_ok
private theorem st_3504_ok : ∃ st mv, certSigmaS10Tbl.get 3504 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3504) (mv := MD d237) rfl (checkSigmaMove_desub_of rfl d237_ok)

private def st_3505 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d250_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 782 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d250_tl_ok : checkDesubChildren certSigmaS10Tbl st_3505 A0 0 T 0 d250_tl = true := rfl
private def d250 : DesubTree := BS 0 d250_tl
private theorem d250_ok : checkDesubTree certSigmaS10Tbl st_3505 A0 d250 = true := checkDesubTree_branchS_of rfl d250_tl_ok
private theorem st_3505_ok : ∃ st mv, certSigmaS10Tbl.get 3505 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3505) (mv := MD d250) rfl (checkSigmaMove_desub_of rfl d250_ok)

private def st_3506 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T])] 3)
private def d251_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3744 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d251_tl_ok : checkDesubChildren certSigmaS10Tbl st_3506 A0 0 T 0 d251_tl = true := rfl
private def d251 : DesubTree := BS 0 d251_tl
private theorem d251_ok : checkDesubTree certSigmaS10Tbl st_3506 A0 d251 = true := checkDesubTree_branchS_of rfl d251_tl_ok
private theorem st_3506_ok : ∃ st mv, certSigmaS10Tbl.get 3506 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3506) (mv := MD d251) rfl (checkSigmaMove_desub_of rfl d251_ok)

private def st_3507 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d252_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1478 1 0 0 0 [4,5,7,6,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d252_tl_ok : checkDesubChildren certSigmaS10Tbl st_3507 A0 0 T 0 d252_tl = true := rfl
private def d252 : DesubTree := BS 0 d252_tl
private theorem d252_ok : checkDesubTree certSigmaS10Tbl st_3507 A0 d252 = true := checkDesubTree_branchS_of rfl d252_tl_ok
private theorem st_3507_ok : ∃ st mv, certSigmaS10Tbl.get 3507 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3507) (mv := MD d252) rfl (checkSigmaMove_desub_of rfl d252_ok)

private def sl4 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3766 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 3508 sl4 = true := rfl

private def st_3509 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d253_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DN (SW 3756 1 0 0 0 [4,5,7,8,6,0,1,2,3])),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d253_tl_ok : checkDesubChildren certSigmaS10Tbl st_3509 A0 0 T 0 d253_tl = true := rfl
private def d253 : DesubTree := BS 0 d253_tl
private theorem d253_ok : checkDesubTree certSigmaS10Tbl st_3509 A0 d253 = true := checkDesubTree_branchS_of rfl d253_tl_ok
private theorem st_3509_ok : ∃ st mv, certSigmaS10Tbl.get 3509 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3509) (mv := MD d253) rfl (checkSigmaMove_desub_of rfl d253_ok)

private def st_3510 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d254_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d254_tl_ok : checkDesubChildren certSigmaS10Tbl st_3510 A0 0 T 7 d254_tl = true := rfl
private def d255_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d255_tl_ok : checkDesubChildren certSigmaS10Tbl st_3510 (A0.setS 0 6) 1 F 5 d255_tl = true := rfl
private def d256_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 3795 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d256_tl_ok : checkDesubChildren certSigmaS10Tbl st_3510 ((A0.setS 0 6).setP 1 4) 2 T 0 d256_tl = true := rfl
private def d256 : DesubTree := BS 2 d256_tl
private theorem d256_ok : checkDesubTree certSigmaS10Tbl st_3510 ((A0.setS 0 6).setP 1 4) d256 = true := checkDesubTree_branchS_of rfl d256_tl_ok
private def d255_l4 : List DesubTree := d256 :: d255_tl
private theorem d255_l4_ok : checkDesubChildren certSigmaS10Tbl st_3510 (A0.setS 0 6) 1 F 4 d255_l4 = true := checkDesubChildren_cons_of d256_ok d255_tl_ok
private def d257 : DesubTree := (DG 2 1)
private theorem d257_ok : checkDesubTree certSigmaS10Tbl st_3510 ((A0.setS 0 6).setP 1 3) d257 = true := rfl
private def d255_l3 : List DesubTree := d257 :: d255_l4
private theorem d255_l3_ok : checkDesubChildren certSigmaS10Tbl st_3510 (A0.setS 0 6) 1 F 3 d255_l3 = true := checkDesubChildren_cons_of d257_ok d255_l4_ok
private def d258 : DesubTree := (DG 2 1)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl st_3510 ((A0.setS 0 6).setP 1 2) d258 = true := rfl
private def d255_l2 : List DesubTree := d258 :: d255_l3
private theorem d255_l2_ok : checkDesubChildren certSigmaS10Tbl st_3510 (A0.setS 0 6) 1 F 2 d255_l2 = true := checkDesubChildren_cons_of d258_ok d255_l3_ok
private def d259 : DesubTree := (DG 2 1)
private theorem d259_ok : checkDesubTree certSigmaS10Tbl st_3510 ((A0.setS 0 6).setP 1 1) d259 = true := rfl
private def d255_l1 : List DesubTree := d259 :: d255_l2
private theorem d255_l1_ok : checkDesubChildren certSigmaS10Tbl st_3510 (A0.setS 0 6) 1 F 1 d255_l1 = true := checkDesubChildren_cons_of d259_ok d255_l2_ok
private def d260 : DesubTree := (DG 2 1)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl st_3510 ((A0.setS 0 6).setP 1 0) d260 = true := rfl
private def d255_l0 : List DesubTree := d260 :: d255_l1
private theorem d255_l0_ok : checkDesubChildren certSigmaS10Tbl st_3510 (A0.setS 0 6) 1 F 0 d255_l0 = true := checkDesubChildren_cons_of d260_ok d255_l1_ok
private def d255 : DesubTree := BP 1 d255_l0
private theorem d255_ok : checkDesubTree certSigmaS10Tbl st_3510 (A0.setS 0 6) d255 = true := checkDesubTree_branchP_of rfl d255_l0_ok
private def d254_l6 : List DesubTree := d255 :: d254_tl
private theorem d254_l6_ok : checkDesubChildren certSigmaS10Tbl st_3510 A0 0 T 6 d254_l6 = true := checkDesubChildren_cons_of d255_ok d254_tl_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl st_3510 (A0.setS 0 5) d261 = true := rfl
private def d254_l5 : List DesubTree := d261 :: d254_l6
private theorem d254_l5_ok : checkDesubChildren certSigmaS10Tbl st_3510 A0 0 T 5 d254_l5 = true := checkDesubChildren_cons_of d261_ok d254_l6_ok
private def d262 : DesubTree := (DL 0)
private theorem d262_ok : checkDesubTree certSigmaS10Tbl st_3510 (A0.setS 0 4) d262 = true := rfl
private def d254_l4 : List DesubTree := d262 :: d254_l5
private theorem d254_l4_ok : checkDesubChildren certSigmaS10Tbl st_3510 A0 0 T 4 d254_l4 = true := checkDesubChildren_cons_of d262_ok d254_l5_ok
private def d263 : DesubTree := (DL 0)
private theorem d263_ok : checkDesubTree certSigmaS10Tbl st_3510 (A0.setS 0 3) d263 = true := rfl
private def d254_l3 : List DesubTree := d263 :: d254_l4
private theorem d254_l3_ok : checkDesubChildren certSigmaS10Tbl st_3510 A0 0 T 3 d254_l3 = true := checkDesubChildren_cons_of d263_ok d254_l4_ok
private def d264 : DesubTree := (DL 0)
private theorem d264_ok : checkDesubTree certSigmaS10Tbl st_3510 (A0.setS 0 2) d264 = true := rfl
private def d254_l2 : List DesubTree := d264 :: d254_l3
private theorem d254_l2_ok : checkDesubChildren certSigmaS10Tbl st_3510 A0 0 T 2 d254_l2 = true := checkDesubChildren_cons_of d264_ok d254_l3_ok
private def d265 : DesubTree := (DL 0)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl st_3510 (A0.setS 0 1) d265 = true := rfl
private def d254_l1 : List DesubTree := d265 :: d254_l2
private theorem d254_l1_ok : checkDesubChildren certSigmaS10Tbl st_3510 A0 0 T 1 d254_l1 = true := checkDesubChildren_cons_of d265_ok d254_l2_ok
private def d266 : DesubTree := (DL 0)
private theorem d266_ok : checkDesubTree certSigmaS10Tbl st_3510 (A0.setS 0 0) d266 = true := rfl
private def d254_l0 : List DesubTree := d266 :: d254_l1
private theorem d254_l0_ok : checkDesubChildren certSigmaS10Tbl st_3510 A0 0 T 0 d254_l0 = true := checkDesubChildren_cons_of d266_ok d254_l1_ok
private def d254 : DesubTree := BS 0 d254_l0
private theorem d254_ok : checkDesubTree certSigmaS10Tbl st_3510 A0 d254 = true := checkDesubTree_branchS_of rfl d254_l0_ok
private theorem st_3510_ok : ∃ st mv, certSigmaS10Tbl.get 3510 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3510) (mv := MD d254) rfl (checkSigmaMove_desub_of rfl d254_ok)

private def st_3511 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T])] 3)
private def d267_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1474 1 0 0 0 [4,5,7,6,0,1,3,2])),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d267_tl_ok : checkDesubChildren certSigmaS10Tbl st_3511 A0 0 T 0 d267_tl = true := rfl
private def d267 : DesubTree := BS 0 d267_tl
private theorem d267_ok : checkDesubTree certSigmaS10Tbl st_3511 A0 d267 = true := checkDesubTree_branchS_of rfl d267_tl_ok
private theorem st_3511_ok : ∃ st mv, certSigmaS10Tbl.get 3511 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3511) (mv := MD d267) rfl (checkSigmaMove_desub_of rfl d267_ok)

private def st_3512 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d268_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3807 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d268_tl_ok : checkDesubChildren certSigmaS10Tbl st_3512 A0 0 T 0 d268_tl = true := rfl
private def d268 : DesubTree := BS 0 d268_tl
private theorem d268_ok : checkDesubTree certSigmaS10Tbl st_3512 A0 d268 = true := checkDesubTree_branchS_of rfl d268_tl_ok
private theorem st_3512_ok : ∃ st mv, certSigmaS10Tbl.get 3512 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3512) (mv := MD d268) rfl (checkSigmaMove_desub_of rfl d268_ok)

private def sl5 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3759 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 3513 sl5 = true := rfl

private def st_3514 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 15)
private def d269_tl : List DesubTree := []
private theorem d269_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 A0 0 F 9 d269_tl = true := rfl
private def d270_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d270_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 8) 1 T 1 d270_tl = true := rfl
private def d271_tl : List DesubTree := []
private theorem d271_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) 3 F 9 d271_tl = true := rfl
private def d272_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d272_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 8) 2 T 1 d272_tl = true := rfl
private def d273_tl : List DesubTree := []
private theorem d273_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) 1 F 9 d273_tl = true := rfl
private def d274_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d274_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 8) 0 T 1 d274_tl = true := rfl
private def d275 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 678 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 679 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d275_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 8).setS 0 0) d275 = true := rfl
private def d274_l0 : List DesubTree := d275 :: d274_tl
private theorem d274_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 8) 0 T 0 d274_l0 = true := checkDesubChildren_cons_of d275_ok d274_tl_ok
private def d274 : DesubTree := BS 0 d274_l0
private theorem d274_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 8) d274 = true := checkDesubTree_branchS_of rfl d274_l0_ok
private def d273_l8 : List DesubTree := d274 :: d273_tl
private theorem d273_l8_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) 1 F 8 d273_l8 = true := checkDesubChildren_cons_of d274_ok d273_tl_ok
private def d276 : DesubTree := (DR 3)
private theorem d276_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 7) d276 = true := rfl
private def d273_l7 : List DesubTree := d276 :: d273_l8
private theorem d273_l7_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) 1 F 7 d273_l7 = true := checkDesubChildren_cons_of d276_ok d273_l8_ok
private def d277 : DesubTree := (DR 3)
private theorem d277_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 6) d277 = true := rfl
private def d273_l6 : List DesubTree := d277 :: d273_l7
private theorem d273_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) 1 F 6 d273_l6 = true := checkDesubChildren_cons_of d277_ok d273_l7_ok
private def d278_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d278_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 5) 0 T 1 d278_tl = true := rfl
private def d279 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 675 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 676 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d279_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 5).setS 0 0) d279 = true := rfl
private def d278_l0 : List DesubTree := d279 :: d278_tl
private theorem d278_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 5) 0 T 0 d278_l0 = true := checkDesubChildren_cons_of d279_ok d278_tl_ok
private def d278 : DesubTree := BS 0 d278_l0
private theorem d278_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 5) d278 = true := checkDesubTree_branchS_of rfl d278_l0_ok
private def d273_l5 : List DesubTree := d278 :: d273_l6
private theorem d273_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) 1 F 5 d273_l5 = true := checkDesubChildren_cons_of d278_ok d273_l6_ok
private def d280 : DesubTree := (DG 4 0)
private theorem d280_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 4) d280 = true := rfl
private def d273_l4 : List DesubTree := d280 :: d273_l5
private theorem d273_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) 1 F 4 d273_l4 = true := checkDesubChildren_cons_of d280_ok d273_l5_ok
private def d281 : DesubTree := (DG 4 0)
private theorem d281_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 3) d281 = true := rfl
private def d273_l3 : List DesubTree := d281 :: d273_l4
private theorem d273_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) 1 F 3 d273_l3 = true := checkDesubChildren_cons_of d281_ok d273_l4_ok
private def d282 : DesubTree := (DG 4 0)
private theorem d282_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 2) d282 = true := rfl
private def d273_l2 : List DesubTree := d282 :: d273_l3
private theorem d273_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) 1 F 2 d273_l2 = true := checkDesubChildren_cons_of d282_ok d273_l3_ok
private def d283 : DesubTree := (DR 3)
private theorem d283_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 1) d283 = true := rfl
private def d273_l1 : List DesubTree := d283 :: d273_l2
private theorem d273_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) 1 F 1 d273_l1 = true := checkDesubChildren_cons_of d283_ok d273_l2_ok
private def d284 : DesubTree := (DR 3)
private theorem d284_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0).setP 1 0) d284 = true := rfl
private def d273_l0 : List DesubTree := d284 :: d273_l1
private theorem d273_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) 1 F 0 d273_l0 = true := checkDesubChildren_cons_of d284_ok d273_l1_ok
private def d273 : DesubTree := BP 1 d273_l0
private theorem d273_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 8).setS 2 0) d273 = true := checkDesubTree_branchP_of rfl d273_l0_ok
private def d272_l0 : List DesubTree := d273 :: d272_tl
private theorem d272_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 8) 2 T 0 d272_l0 = true := checkDesubChildren_cons_of d273_ok d272_tl_ok
private def d272 : DesubTree := BS 2 d272_l0
private theorem d272_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 8) d272 = true := checkDesubTree_branchS_of rfl d272_l0_ok
private def d271_l8 : List DesubTree := d272 :: d271_tl
private theorem d271_l8_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) 3 F 8 d271_l8 = true := checkDesubChildren_cons_of d272_ok d271_tl_ok
private def d285 : DesubTree := (DG 5 1)
private theorem d285_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 7) d285 = true := rfl
private def d271_l7 : List DesubTree := d285 :: d271_l8
private theorem d271_l7_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) 3 F 7 d271_l7 = true := checkDesubChildren_cons_of d285_ok d271_l8_ok
private def d286 : DesubTree := (DG 5 1)
private theorem d286_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 6) d286 = true := rfl
private def d271_l6 : List DesubTree := d286 :: d271_l7
private theorem d271_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) 3 F 6 d271_l6 = true := checkDesubChildren_cons_of d286_ok d271_l7_ok
private def d287_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d287_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 5) 2 T 1 d287_tl = true := rfl
private def d288_tl : List DesubTree := []
private theorem d288_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) 1 F 9 d288_tl = true := rfl
private def d289_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d289_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 8) 0 T 1 d289_tl = true := rfl
private def d290 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 677 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 678 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d290_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 8).setS 0 0) d290 = true := rfl
private def d289_l0 : List DesubTree := d290 :: d289_tl
private theorem d289_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 8) 0 T 0 d289_l0 = true := checkDesubChildren_cons_of d290_ok d289_tl_ok
private def d289 : DesubTree := BS 0 d289_l0
private theorem d289_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 8) d289 = true := checkDesubTree_branchS_of rfl d289_l0_ok
private def d288_l8 : List DesubTree := d289 :: d288_tl
private theorem d288_l8_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) 1 F 8 d288_l8 = true := checkDesubChildren_cons_of d289_ok d288_tl_ok
private def d291 : DesubTree := (DR 3)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 7) d291 = true := rfl
private def d288_l7 : List DesubTree := d291 :: d288_l8
private theorem d288_l7_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) 1 F 7 d288_l7 = true := checkDesubChildren_cons_of d291_ok d288_l8_ok
private def d292 : DesubTree := (DR 3)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 6) d292 = true := rfl
private def d288_l6 : List DesubTree := d292 :: d288_l7
private theorem d288_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) 1 F 6 d288_l6 = true := checkDesubChildren_cons_of d292_ok d288_l7_ok
private def d293_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d293_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 5) 0 T 1 d293_tl = true := rfl
private def d294 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 672 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 673 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d294_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 5).setS 0 0) d294 = true := rfl
private def d293_l0 : List DesubTree := d294 :: d293_tl
private theorem d293_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 5) 0 T 0 d293_l0 = true := checkDesubChildren_cons_of d294_ok d293_tl_ok
private def d293 : DesubTree := BS 0 d293_l0
private theorem d293_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 5) d293 = true := checkDesubTree_branchS_of rfl d293_l0_ok
private def d288_l5 : List DesubTree := d293 :: d288_l6
private theorem d288_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) 1 F 5 d288_l5 = true := checkDesubChildren_cons_of d293_ok d288_l6_ok
private def d295 : DesubTree := (DG 4 0)
private theorem d295_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 4) d295 = true := rfl
private def d288_l4 : List DesubTree := d295 :: d288_l5
private theorem d288_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) 1 F 4 d288_l4 = true := checkDesubChildren_cons_of d295_ok d288_l5_ok
private def d296 : DesubTree := (DG 4 0)
private theorem d296_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 3) d296 = true := rfl
private def d288_l3 : List DesubTree := d296 :: d288_l4
private theorem d288_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) 1 F 3 d288_l3 = true := checkDesubChildren_cons_of d296_ok d288_l4_ok
private def d297 : DesubTree := (DG 4 0)
private theorem d297_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 2) d297 = true := rfl
private def d288_l2 : List DesubTree := d297 :: d288_l3
private theorem d288_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) 1 F 2 d288_l2 = true := checkDesubChildren_cons_of d297_ok d288_l3_ok
private def d298 : DesubTree := (DR 3)
private theorem d298_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 1) d298 = true := rfl
private def d288_l1 : List DesubTree := d298 :: d288_l2
private theorem d288_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) 1 F 1 d288_l1 = true := checkDesubChildren_cons_of d298_ok d288_l2_ok
private def d299 : DesubTree := (DR 3)
private theorem d299_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0).setP 1 0) d299 = true := rfl
private def d288_l0 : List DesubTree := d299 :: d288_l1
private theorem d288_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) 1 F 0 d288_l0 = true := checkDesubChildren_cons_of d299_ok d288_l1_ok
private def d288 : DesubTree := BP 1 d288_l0
private theorem d288_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 8).setS 1 0).setP 3 5).setS 2 0) d288 = true := checkDesubTree_branchP_of rfl d288_l0_ok
private def d287_l0 : List DesubTree := d288 :: d287_tl
private theorem d287_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 5) 2 T 0 d287_l0 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d287 : DesubTree := BS 2 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 5) d287 = true := checkDesubTree_branchS_of rfl d287_l0_ok
private def d271_l5 : List DesubTree := d287 :: d271_l6
private theorem d271_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) 3 F 5 d271_l5 = true := checkDesubChildren_cons_of d287_ok d271_l6_ok
private def d300 : DesubTree := (DG 5 1)
private theorem d300_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 4) d300 = true := rfl
private def d271_l4 : List DesubTree := d300 :: d271_l5
private theorem d271_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) 3 F 4 d271_l4 = true := checkDesubChildren_cons_of d300_ok d271_l5_ok
private def d301 : DesubTree := (DG 5 1)
private theorem d301_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 3) d301 = true := rfl
private def d271_l3 : List DesubTree := d301 :: d271_l4
private theorem d271_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) 3 F 3 d271_l3 = true := checkDesubChildren_cons_of d301_ok d271_l4_ok
private def d302 : DesubTree := (DG 5 1)
private theorem d302_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 2) d302 = true := rfl
private def d271_l2 : List DesubTree := d302 :: d271_l3
private theorem d271_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) 3 F 2 d271_l2 = true := checkDesubChildren_cons_of d302_ok d271_l3_ok
private def d303 : DesubTree := (DG 5 1)
private theorem d303_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 1) d303 = true := rfl
private def d271_l1 : List DesubTree := d303 :: d271_l2
private theorem d271_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) 3 F 1 d271_l1 = true := checkDesubChildren_cons_of d303_ok d271_l2_ok
private def d304 : DesubTree := (DG 5 1)
private theorem d304_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 8).setS 1 0).setP 3 0) d304 = true := rfl
private def d271_l0 : List DesubTree := d304 :: d271_l1
private theorem d271_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) 3 F 0 d271_l0 = true := checkDesubChildren_cons_of d304_ok d271_l1_ok
private def d271 : DesubTree := BP 3 d271_l0
private theorem d271_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 8).setS 1 0) d271 = true := checkDesubTree_branchP_of rfl d271_l0_ok
private def d270_l0 : List DesubTree := d271 :: d270_tl
private theorem d270_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 8) 1 T 0 d270_l0 = true := checkDesubChildren_cons_of d271_ok d270_tl_ok
private def d270 : DesubTree := BS 1 d270_l0
private theorem d270_ok : checkDesubTree certSigmaS10Tbl st_3514 (A0.setP 0 8) d270 = true := checkDesubTree_branchS_of rfl d270_l0_ok
private def d269_l8 : List DesubTree := d270 :: d269_tl
private theorem d269_l8_ok : checkDesubChildren certSigmaS10Tbl st_3514 A0 0 F 8 d269_l8 = true := checkDesubChildren_cons_of d270_ok d269_tl_ok
private def d305 : DesubTree := (DR 0)
private theorem d305_ok : checkDesubTree certSigmaS10Tbl st_3514 (A0.setP 0 7) d305 = true := rfl
private def d269_l7 : List DesubTree := d305 :: d269_l8
private theorem d269_l7_ok : checkDesubChildren certSigmaS10Tbl st_3514 A0 0 F 7 d269_l7 = true := checkDesubChildren_cons_of d305_ok d269_l8_ok
private def d306 : DesubTree := (DR 0)
private theorem d306_ok : checkDesubTree certSigmaS10Tbl st_3514 (A0.setP 0 6) d306 = true := rfl
private def d269_l6 : List DesubTree := d306 :: d269_l7
private theorem d269_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 A0 0 F 6 d269_l6 = true := checkDesubChildren_cons_of d306_ok d269_l7_ok
private def d307_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d307_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 5) 1 T 1 d307_tl = true := rfl
private def d308_tl : List DesubTree := []
private theorem d308_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) 3 F 9 d308_tl = true := rfl
private def d309_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d309_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 8) 2 T 1 d309_tl = true := rfl
private def d310_tl : List DesubTree := []
private theorem d310_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) 1 F 9 d310_tl = true := rfl
private def d311_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d311_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 8) 0 T 1 d311_tl = true := rfl
private def d312 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 673 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 676 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d312_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 8).setS 0 0) d312 = true := rfl
private def d311_l0 : List DesubTree := d312 :: d311_tl
private theorem d311_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 8) 0 T 0 d311_l0 = true := checkDesubChildren_cons_of d312_ok d311_tl_ok
private def d311 : DesubTree := BS 0 d311_l0
private theorem d311_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 8) d311 = true := checkDesubTree_branchS_of rfl d311_l0_ok
private def d310_l8 : List DesubTree := d311 :: d310_tl
private theorem d310_l8_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) 1 F 8 d310_l8 = true := checkDesubChildren_cons_of d311_ok d310_tl_ok
private def d313 : DesubTree := (DR 3)
private theorem d313_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 7) d313 = true := rfl
private def d310_l7 : List DesubTree := d313 :: d310_l8
private theorem d310_l7_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) 1 F 7 d310_l7 = true := checkDesubChildren_cons_of d313_ok d310_l8_ok
private def d314 : DesubTree := (DR 3)
private theorem d314_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 6) d314 = true := rfl
private def d310_l6 : List DesubTree := d314 :: d310_l7
private theorem d310_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) 1 F 6 d310_l6 = true := checkDesubChildren_cons_of d314_ok d310_l7_ok
private def d315_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d315_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 5) 0 T 1 d315_tl = true := rfl
private def d316 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 671 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 674 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d316_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 5).setS 0 0) d316 = true := rfl
private def d315_l0 : List DesubTree := d316 :: d315_tl
private theorem d315_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 5) 0 T 0 d315_l0 = true := checkDesubChildren_cons_of d316_ok d315_tl_ok
private def d315 : DesubTree := BS 0 d315_l0
private theorem d315_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 5) d315 = true := checkDesubTree_branchS_of rfl d315_l0_ok
private def d310_l5 : List DesubTree := d315 :: d310_l6
private theorem d310_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) 1 F 5 d310_l5 = true := checkDesubChildren_cons_of d315_ok d310_l6_ok
private def d317 : DesubTree := (DG 4 0)
private theorem d317_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 4) d317 = true := rfl
private def d310_l4 : List DesubTree := d317 :: d310_l5
private theorem d310_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) 1 F 4 d310_l4 = true := checkDesubChildren_cons_of d317_ok d310_l5_ok
private def d318 : DesubTree := (DG 4 0)
private theorem d318_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 3) d318 = true := rfl
private def d310_l3 : List DesubTree := d318 :: d310_l4
private theorem d310_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) 1 F 3 d310_l3 = true := checkDesubChildren_cons_of d318_ok d310_l4_ok
private def d319 : DesubTree := (DG 4 0)
private theorem d319_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 2) d319 = true := rfl
private def d310_l2 : List DesubTree := d319 :: d310_l3
private theorem d310_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) 1 F 2 d310_l2 = true := checkDesubChildren_cons_of d319_ok d310_l3_ok
private def d320 : DesubTree := (DR 3)
private theorem d320_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 1) d320 = true := rfl
private def d310_l1 : List DesubTree := d320 :: d310_l2
private theorem d310_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) 1 F 1 d310_l1 = true := checkDesubChildren_cons_of d320_ok d310_l2_ok
private def d321 : DesubTree := (DR 3)
private theorem d321_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0).setP 1 0) d321 = true := rfl
private def d310_l0 : List DesubTree := d321 :: d310_l1
private theorem d310_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) 1 F 0 d310_l0 = true := checkDesubChildren_cons_of d321_ok d310_l1_ok
private def d310 : DesubTree := BP 1 d310_l0
private theorem d310_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 8).setS 2 0) d310 = true := checkDesubTree_branchP_of rfl d310_l0_ok
private def d309_l0 : List DesubTree := d310 :: d309_tl
private theorem d309_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 8) 2 T 0 d309_l0 = true := checkDesubChildren_cons_of d310_ok d309_tl_ok
private def d309 : DesubTree := BS 2 d309_l0
private theorem d309_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 8) d309 = true := checkDesubTree_branchS_of rfl d309_l0_ok
private def d308_l8 : List DesubTree := d309 :: d308_tl
private theorem d308_l8_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) 3 F 8 d308_l8 = true := checkDesubChildren_cons_of d309_ok d308_tl_ok
private def d322 : DesubTree := (DG 5 1)
private theorem d322_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 7) d322 = true := rfl
private def d308_l7 : List DesubTree := d322 :: d308_l8
private theorem d308_l7_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) 3 F 7 d308_l7 = true := checkDesubChildren_cons_of d322_ok d308_l8_ok
private def d323 : DesubTree := (DG 5 1)
private theorem d323_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 6) d323 = true := rfl
private def d308_l6 : List DesubTree := d323 :: d308_l7
private theorem d308_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) 3 F 6 d308_l6 = true := checkDesubChildren_cons_of d323_ok d308_l7_ok
private def d324_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d324_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 5) 2 T 1 d324_tl = true := rfl
private def d325_tl : List DesubTree := []
private theorem d325_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) 1 F 9 d325_tl = true := rfl
private def d326_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d326_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 8) 0 T 1 d326_tl = true := rfl
private def d327 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 672 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 675 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d327_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 8).setS 0 0) d327 = true := rfl
private def d326_l0 : List DesubTree := d327 :: d326_tl
private theorem d326_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 8) 0 T 0 d326_l0 = true := checkDesubChildren_cons_of d327_ok d326_tl_ok
private def d326 : DesubTree := BS 0 d326_l0
private theorem d326_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 8) d326 = true := checkDesubTree_branchS_of rfl d326_l0_ok
private def d325_l8 : List DesubTree := d326 :: d325_tl
private theorem d325_l8_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) 1 F 8 d325_l8 = true := checkDesubChildren_cons_of d326_ok d325_tl_ok
private def d328 : DesubTree := (DR 3)
private theorem d328_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 7) d328 = true := rfl
private def d325_l7 : List DesubTree := d328 :: d325_l8
private theorem d325_l7_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) 1 F 7 d325_l7 = true := checkDesubChildren_cons_of d328_ok d325_l8_ok
private def d329 : DesubTree := (DR 3)
private theorem d329_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 6) d329 = true := rfl
private def d325_l6 : List DesubTree := d329 :: d325_l7
private theorem d325_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) 1 F 6 d325_l6 = true := checkDesubChildren_cons_of d329_ok d325_l7_ok
private def d330_tl : List DesubTree := [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d330_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 5) 0 T 1 d330_tl = true := rfl
private def d331 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 670 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(BS 3 [(DN (SW 671 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d331_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 5).setS 0 0) d331 = true := rfl
private def d330_l0 : List DesubTree := d331 :: d330_tl
private theorem d330_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 5) 0 T 0 d330_l0 = true := checkDesubChildren_cons_of d331_ok d330_tl_ok
private def d330 : DesubTree := BS 0 d330_l0
private theorem d330_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 5) d330 = true := checkDesubTree_branchS_of rfl d330_l0_ok
private def d325_l5 : List DesubTree := d330 :: d325_l6
private theorem d325_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) 1 F 5 d325_l5 = true := checkDesubChildren_cons_of d330_ok d325_l6_ok
private def d332 : DesubTree := (DG 4 0)
private theorem d332_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 4) d332 = true := rfl
private def d325_l4 : List DesubTree := d332 :: d325_l5
private theorem d325_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) 1 F 4 d325_l4 = true := checkDesubChildren_cons_of d332_ok d325_l5_ok
private def d333 : DesubTree := (DG 4 0)
private theorem d333_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 3) d333 = true := rfl
private def d325_l3 : List DesubTree := d333 :: d325_l4
private theorem d325_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) 1 F 3 d325_l3 = true := checkDesubChildren_cons_of d333_ok d325_l4_ok
private def d334 : DesubTree := (DG 4 0)
private theorem d334_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 2) d334 = true := rfl
private def d325_l2 : List DesubTree := d334 :: d325_l3
private theorem d325_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) 1 F 2 d325_l2 = true := checkDesubChildren_cons_of d334_ok d325_l3_ok
private def d335 : DesubTree := (DR 3)
private theorem d335_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 1) d335 = true := rfl
private def d325_l1 : List DesubTree := d335 :: d325_l2
private theorem d325_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) 1 F 1 d325_l1 = true := checkDesubChildren_cons_of d335_ok d325_l2_ok
private def d336 : DesubTree := (DR 3)
private theorem d336_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0).setP 1 0) d336 = true := rfl
private def d325_l0 : List DesubTree := d336 :: d325_l1
private theorem d325_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) 1 F 0 d325_l0 = true := checkDesubChildren_cons_of d336_ok d325_l1_ok
private def d325 : DesubTree := BP 1 d325_l0
private theorem d325_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 5).setS 1 0).setP 3 5).setS 2 0) d325 = true := checkDesubTree_branchP_of rfl d325_l0_ok
private def d324_l0 : List DesubTree := d325 :: d324_tl
private theorem d324_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 5) 2 T 0 d324_l0 = true := checkDesubChildren_cons_of d325_ok d324_tl_ok
private def d324 : DesubTree := BS 2 d324_l0
private theorem d324_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 5) d324 = true := checkDesubTree_branchS_of rfl d324_l0_ok
private def d308_l5 : List DesubTree := d324 :: d308_l6
private theorem d308_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) 3 F 5 d308_l5 = true := checkDesubChildren_cons_of d324_ok d308_l6_ok
private def d337 : DesubTree := (DG 5 1)
private theorem d337_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 4) d337 = true := rfl
private def d308_l4 : List DesubTree := d337 :: d308_l5
private theorem d308_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) 3 F 4 d308_l4 = true := checkDesubChildren_cons_of d337_ok d308_l5_ok
private def d338 : DesubTree := (DG 5 1)
private theorem d338_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 3) d338 = true := rfl
private def d308_l3 : List DesubTree := d338 :: d308_l4
private theorem d308_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) 3 F 3 d308_l3 = true := checkDesubChildren_cons_of d338_ok d308_l4_ok
private def d339 : DesubTree := (DG 5 1)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 2) d339 = true := rfl
private def d308_l2 : List DesubTree := d339 :: d308_l3
private theorem d308_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) 3 F 2 d308_l2 = true := checkDesubChildren_cons_of d339_ok d308_l3_ok
private def d340 : DesubTree := (DG 5 1)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 1) d340 = true := rfl
private def d308_l1 : List DesubTree := d340 :: d308_l2
private theorem d308_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) 3 F 1 d308_l1 = true := checkDesubChildren_cons_of d340_ok d308_l2_ok
private def d341 : DesubTree := (DG 5 1)
private theorem d341_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 5).setS 1 0).setP 3 0) d341 = true := rfl
private def d308_l0 : List DesubTree := d341 :: d308_l1
private theorem d308_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) 3 F 0 d308_l0 = true := checkDesubChildren_cons_of d341_ok d308_l1_ok
private def d308 : DesubTree := BP 3 d308_l0
private theorem d308_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 5).setS 1 0) d308 = true := checkDesubTree_branchP_of rfl d308_l0_ok
private def d307_l0 : List DesubTree := d308 :: d307_tl
private theorem d307_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 5) 1 T 0 d307_l0 = true := checkDesubChildren_cons_of d308_ok d307_tl_ok
private def d307 : DesubTree := BS 1 d307_l0
private theorem d307_ok : checkDesubTree certSigmaS10Tbl st_3514 (A0.setP 0 5) d307 = true := checkDesubTree_branchS_of rfl d307_l0_ok
private def d269_l5 : List DesubTree := d307 :: d269_l6
private theorem d269_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 A0 0 F 5 d269_l5 = true := checkDesubChildren_cons_of d307_ok d269_l6_ok
private def d342_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d342_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 4) 1 T 7 d342_tl = true := rfl
private def d343_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d343_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 6) 3 F 5 d343_tl = true := rfl
private def d344_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d344_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 4) 2 T 7 d344_tl = true := rfl
private def d345_tl : List DesubTree := [(DR 3),(DR 3),(DG 4 0),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 670 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]
private theorem d345_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 4).setS 1 6).setP 3 4).setS 2 6) 1 F 0 d345_tl = true := rfl
private def d345 : DesubTree := BP 1 d345_tl
private theorem d345_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 4).setS 1 6).setP 3 4).setS 2 6) d345 = true := checkDesubTree_branchP_of rfl d345_tl_ok
private def d344_l6 : List DesubTree := d345 :: d344_tl
private theorem d344_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 4) 2 T 6 d344_l6 = true := checkDesubChildren_cons_of d345_ok d344_tl_ok
private def d346 : DesubTree := (DG 1 0)
private theorem d346_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 4).setS 1 6).setP 3 4).setS 2 5) d346 = true := rfl
private def d344_l5 : List DesubTree := d346 :: d344_l6
private theorem d344_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 4) 2 T 5 d344_l5 = true := checkDesubChildren_cons_of d346_ok d344_l6_ok
private def d347 : DesubTree := (DG 1 0)
private theorem d347_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 4).setS 1 6).setP 3 4).setS 2 4) d347 = true := rfl
private def d344_l4 : List DesubTree := d347 :: d344_l5
private theorem d344_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 4) 2 T 4 d344_l4 = true := checkDesubChildren_cons_of d347_ok d344_l5_ok
private def d348 : DesubTree := (DG 1 0)
private theorem d348_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 4).setS 1 6).setP 3 4).setS 2 3) d348 = true := rfl
private def d344_l3 : List DesubTree := d348 :: d344_l4
private theorem d344_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 4) 2 T 3 d344_l3 = true := checkDesubChildren_cons_of d348_ok d344_l4_ok
private def d349 : DesubTree := (DG 1 0)
private theorem d349_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 4).setS 1 6).setP 3 4).setS 2 2) d349 = true := rfl
private def d344_l2 : List DesubTree := d349 :: d344_l3
private theorem d344_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 4) 2 T 2 d344_l2 = true := checkDesubChildren_cons_of d349_ok d344_l3_ok
private def d350 : DesubTree := (DG 1 0)
private theorem d350_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 4).setS 1 6).setP 3 4).setS 2 1) d350 = true := rfl
private def d344_l1 : List DesubTree := d350 :: d344_l2
private theorem d344_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 4) 2 T 1 d344_l1 = true := checkDesubChildren_cons_of d350_ok d344_l2_ok
private def d351 : DesubTree := (DG 1 0)
private theorem d351_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 4).setS 1 6).setP 3 4).setS 2 0) d351 = true := rfl
private def d344_l0 : List DesubTree := d351 :: d344_l1
private theorem d344_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 4) 2 T 0 d344_l0 = true := checkDesubChildren_cons_of d351_ok d344_l1_ok
private def d344 : DesubTree := BS 2 d344_l0
private theorem d344_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 4) d344 = true := checkDesubTree_branchS_of rfl d344_l0_ok
private def d343_l4 : List DesubTree := d344 :: d343_tl
private theorem d343_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 6) 3 F 4 d343_l4 = true := checkDesubChildren_cons_of d344_ok d343_tl_ok
private def d352 : DesubTree := (DG 5 1)
private theorem d352_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 3) d352 = true := rfl
private def d343_l3 : List DesubTree := d352 :: d343_l4
private theorem d343_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 6) 3 F 3 d343_l3 = true := checkDesubChildren_cons_of d352_ok d343_l4_ok
private def d353 : DesubTree := (DG 5 1)
private theorem d353_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 2) d353 = true := rfl
private def d343_l2 : List DesubTree := d353 :: d343_l3
private theorem d343_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 6) 3 F 2 d343_l2 = true := checkDesubChildren_cons_of d353_ok d343_l3_ok
private def d354 : DesubTree := (DG 5 1)
private theorem d354_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 1) d354 = true := rfl
private def d343_l1 : List DesubTree := d354 :: d343_l2
private theorem d343_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 6) 3 F 1 d343_l1 = true := checkDesubChildren_cons_of d354_ok d343_l2_ok
private def d355 : DesubTree := (DG 5 1)
private theorem d355_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 4).setS 1 6).setP 3 0) d355 = true := rfl
private def d343_l0 : List DesubTree := d355 :: d343_l1
private theorem d343_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 6) 3 F 0 d343_l0 = true := checkDesubChildren_cons_of d355_ok d343_l1_ok
private def d343 : DesubTree := BP 3 d343_l0
private theorem d343_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 6) d343 = true := checkDesubTree_branchP_of rfl d343_l0_ok
private def d342_l6 : List DesubTree := d343 :: d342_tl
private theorem d342_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 4) 1 T 6 d342_l6 = true := checkDesubChildren_cons_of d343_ok d342_tl_ok
private def d356 : DesubTree := (DG 0 0)
private theorem d356_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 5) d356 = true := rfl
private def d342_l5 : List DesubTree := d356 :: d342_l6
private theorem d342_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 4) 1 T 5 d342_l5 = true := checkDesubChildren_cons_of d356_ok d342_l6_ok
private def d357 : DesubTree := (DG 0 0)
private theorem d357_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 4) d357 = true := rfl
private def d342_l4 : List DesubTree := d357 :: d342_l5
private theorem d342_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 4) 1 T 4 d342_l4 = true := checkDesubChildren_cons_of d357_ok d342_l5_ok
private def d358 : DesubTree := (DG 0 0)
private theorem d358_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 3) d358 = true := rfl
private def d342_l3 : List DesubTree := d358 :: d342_l4
private theorem d342_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 4) 1 T 3 d342_l3 = true := checkDesubChildren_cons_of d358_ok d342_l4_ok
private def d359 : DesubTree := (DG 0 0)
private theorem d359_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 2) d359 = true := rfl
private def d342_l2 : List DesubTree := d359 :: d342_l3
private theorem d342_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 4) 1 T 2 d342_l2 = true := checkDesubChildren_cons_of d359_ok d342_l3_ok
private def d360 : DesubTree := (DG 0 0)
private theorem d360_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 1) d360 = true := rfl
private def d342_l1 : List DesubTree := d360 :: d342_l2
private theorem d342_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 4) 1 T 1 d342_l1 = true := checkDesubChildren_cons_of d360_ok d342_l2_ok
private def d361 : DesubTree := (DG 0 0)
private theorem d361_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 4).setS 1 0) d361 = true := rfl
private def d342_l0 : List DesubTree := d361 :: d342_l1
private theorem d342_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 4) 1 T 0 d342_l0 = true := checkDesubChildren_cons_of d361_ok d342_l1_ok
private def d342 : DesubTree := BS 1 d342_l0
private theorem d342_ok : checkDesubTree certSigmaS10Tbl st_3514 (A0.setP 0 4) d342 = true := checkDesubTree_branchS_of rfl d342_l0_ok
private def d269_l4 : List DesubTree := d342 :: d269_l5
private theorem d269_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 A0 0 F 4 d269_l4 = true := checkDesubChildren_cons_of d342_ok d269_l5_ok
private def d362_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d362_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 3) 1 T 2 d362_tl = true := rfl
private def d363_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d363_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 3).setS 1 1) 3 F 4 d363_tl = true := rfl
private def d364_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d364_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 3).setS 1 1).setP 3 3) 2 T 2 d364_tl = true := rfl
private def d365_tl : List DesubTree := [(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]
private theorem d365_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 3).setS 1 1).setP 3 3).setS 2 1) 1 F 0 d365_tl = true := rfl
private def d365 : DesubTree := BP 1 d365_tl
private theorem d365_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 3).setS 1 1).setP 3 3).setS 2 1) d365 = true := checkDesubTree_branchP_of rfl d365_tl_ok
private def d364_l1 : List DesubTree := d365 :: d364_tl
private theorem d364_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 3).setS 1 1).setP 3 3) 2 T 1 d364_l1 = true := checkDesubChildren_cons_of d365_ok d364_tl_ok
private def d366 : DesubTree := (DG 1 0)
private theorem d366_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 3).setS 1 1).setP 3 3).setS 2 0) d366 = true := rfl
private def d364_l0 : List DesubTree := d366 :: d364_l1
private theorem d364_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 3).setS 1 1).setP 3 3) 2 T 0 d364_l0 = true := checkDesubChildren_cons_of d366_ok d364_l1_ok
private def d364 : DesubTree := BS 2 d364_l0
private theorem d364_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 3).setS 1 1).setP 3 3) d364 = true := checkDesubTree_branchS_of rfl d364_l0_ok
private def d363_l3 : List DesubTree := d364 :: d363_tl
private theorem d363_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 3).setS 1 1) 3 F 3 d363_l3 = true := checkDesubChildren_cons_of d364_ok d363_tl_ok
private def d367 : DesubTree := (DG 5 1)
private theorem d367_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 3).setS 1 1).setP 3 2) d367 = true := rfl
private def d363_l2 : List DesubTree := d367 :: d363_l3
private theorem d363_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 3).setS 1 1) 3 F 2 d363_l2 = true := checkDesubChildren_cons_of d367_ok d363_l3_ok
private def d368 : DesubTree := (DG 5 1)
private theorem d368_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 3).setS 1 1).setP 3 1) d368 = true := rfl
private def d363_l1 : List DesubTree := d368 :: d363_l2
private theorem d363_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 3).setS 1 1) 3 F 1 d363_l1 = true := checkDesubChildren_cons_of d368_ok d363_l2_ok
private def d369 : DesubTree := (DG 5 1)
private theorem d369_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 3).setS 1 1).setP 3 0) d369 = true := rfl
private def d363_l0 : List DesubTree := d369 :: d363_l1
private theorem d363_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 3).setS 1 1) 3 F 0 d363_l0 = true := checkDesubChildren_cons_of d369_ok d363_l1_ok
private def d363 : DesubTree := BP 3 d363_l0
private theorem d363_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 3).setS 1 1) d363 = true := checkDesubTree_branchP_of rfl d363_l0_ok
private def d362_l1 : List DesubTree := d363 :: d362_tl
private theorem d362_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 3) 1 T 1 d362_l1 = true := checkDesubChildren_cons_of d363_ok d362_tl_ok
private def d370 : DesubTree := (DG 0 0)
private theorem d370_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 3).setS 1 0) d370 = true := rfl
private def d362_l0 : List DesubTree := d370 :: d362_l1
private theorem d362_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 3) 1 T 0 d362_l0 = true := checkDesubChildren_cons_of d370_ok d362_l1_ok
private def d362 : DesubTree := BS 1 d362_l0
private theorem d362_ok : checkDesubTree certSigmaS10Tbl st_3514 (A0.setP 0 3) d362 = true := checkDesubTree_branchS_of rfl d362_l0_ok
private def d269_l3 : List DesubTree := d362 :: d269_l4
private theorem d269_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 A0 0 F 3 d269_l3 = true := checkDesubChildren_cons_of d362_ok d269_l4_ok
private def d371_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d371_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 2) 1 T 8 d371_tl = true := rfl
private def d372_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d372_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 7) 3 F 3 d372_tl = true := rfl
private def d373_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d373_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 2) 2 T 8 d373_tl = true := rfl
private def d374_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]
private theorem d374_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7) 1 F 3 d374_tl = true := rfl
private def d375_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 668 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d375_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2) 0 T 5 d375_tl = true := rfl
private def d376 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 665 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 0),(DG 2 0),(DN (SW 666 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d376_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2).setS 0 4) d376 = true := rfl
private def d375_l4 : List DesubTree := d376 :: d375_tl
private theorem d375_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2) 0 T 4 d375_l4 = true := checkDesubChildren_cons_of d376_ok d375_tl_ok
private def d377 : DesubTree := (DG 0 1)
private theorem d377_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2).setS 0 3) d377 = true := rfl
private def d375_l3 : List DesubTree := d377 :: d375_l4
private theorem d375_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2) 0 T 3 d375_l3 = true := checkDesubChildren_cons_of d377_ok d375_l4_ok
private def d378 : DesubTree := (DG 0 1)
private theorem d378_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2).setS 0 2) d378 = true := rfl
private def d375_l2 : List DesubTree := d378 :: d375_l3
private theorem d375_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2) 0 T 2 d375_l2 = true := checkDesubChildren_cons_of d378_ok d375_l3_ok
private def d379 : DesubTree := (DG 0 1)
private theorem d379_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2).setS 0 1) d379 = true := rfl
private def d375_l1 : List DesubTree := d379 :: d375_l2
private theorem d375_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2) 0 T 1 d375_l1 = true := checkDesubChildren_cons_of d379_ok d375_l2_ok
private def d380 : DesubTree := (DG 0 1)
private theorem d380_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2).setS 0 0) d380 = true := rfl
private def d375_l0 : List DesubTree := d380 :: d375_l1
private theorem d375_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2) 0 T 0 d375_l0 = true := checkDesubChildren_cons_of d380_ok d375_l1_ok
private def d375 : DesubTree := BS 0 d375_l0
private theorem d375_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 2) d375 = true := checkDesubTree_branchS_of rfl d375_l0_ok
private def d374_l2 : List DesubTree := d375 :: d374_tl
private theorem d374_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7) 1 F 2 d374_l2 = true := checkDesubChildren_cons_of d375_ok d374_tl_ok
private def d381 : DesubTree := (DR 3)
private theorem d381_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 1) d381 = true := rfl
private def d374_l1 : List DesubTree := d381 :: d374_l2
private theorem d374_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7) 1 F 1 d374_l1 = true := checkDesubChildren_cons_of d381_ok d374_l2_ok
private def d382 : DesubTree := (DR 3)
private theorem d382_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7).setP 1 0) d382 = true := rfl
private def d374_l0 : List DesubTree := d382 :: d374_l1
private theorem d374_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7) 1 F 0 d374_l0 = true := checkDesubChildren_cons_of d382_ok d374_l1_ok
private def d374 : DesubTree := BP 1 d374_l0
private theorem d374_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 7) d374 = true := checkDesubTree_branchP_of rfl d374_l0_ok
private def d373_l7 : List DesubTree := d374 :: d373_tl
private theorem d373_l7_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 2) 2 T 7 d373_l7 = true := checkDesubChildren_cons_of d374_ok d373_tl_ok
private def d383 : DesubTree := (DG 1 0)
private theorem d383_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 6) d383 = true := rfl
private def d373_l6 : List DesubTree := d383 :: d373_l7
private theorem d373_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 2) 2 T 6 d373_l6 = true := checkDesubChildren_cons_of d383_ok d373_l7_ok
private def d384 : DesubTree := (DG 1 0)
private theorem d384_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 5) d384 = true := rfl
private def d373_l5 : List DesubTree := d384 :: d373_l6
private theorem d373_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 2) 2 T 5 d373_l5 = true := checkDesubChildren_cons_of d384_ok d373_l6_ok
private def d385_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]
private theorem d385_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4) 1 F 3 d385_tl = true := rfl
private def d386_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 667 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 0),(DG 2 0),(DN (SW 668 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d386_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2) 0 T 5 d386_tl = true := rfl
private def d387 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DN (SW 663 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d387_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2).setS 0 4) d387 = true := rfl
private def d386_l4 : List DesubTree := d387 :: d386_tl
private theorem d386_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2) 0 T 4 d386_l4 = true := checkDesubChildren_cons_of d387_ok d386_tl_ok
private def d388 : DesubTree := (DG 0 1)
private theorem d388_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2).setS 0 3) d388 = true := rfl
private def d386_l3 : List DesubTree := d388 :: d386_l4
private theorem d386_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2) 0 T 3 d386_l3 = true := checkDesubChildren_cons_of d388_ok d386_l4_ok
private def d389 : DesubTree := (DG 0 1)
private theorem d389_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2).setS 0 2) d389 = true := rfl
private def d386_l2 : List DesubTree := d389 :: d386_l3
private theorem d386_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2) 0 T 2 d386_l2 = true := checkDesubChildren_cons_of d389_ok d386_l3_ok
private def d390 : DesubTree := (DG 0 1)
private theorem d390_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2).setS 0 1) d390 = true := rfl
private def d386_l1 : List DesubTree := d390 :: d386_l2
private theorem d386_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2) 0 T 1 d386_l1 = true := checkDesubChildren_cons_of d390_ok d386_l2_ok
private def d391 : DesubTree := (DG 0 1)
private theorem d391_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2).setS 0 0) d391 = true := rfl
private def d386_l0 : List DesubTree := d391 :: d386_l1
private theorem d386_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2) 0 T 0 d386_l0 = true := checkDesubChildren_cons_of d391_ok d386_l1_ok
private def d386 : DesubTree := BS 0 d386_l0
private theorem d386_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 2) d386 = true := checkDesubTree_branchS_of rfl d386_l0_ok
private def d385_l2 : List DesubTree := d386 :: d385_tl
private theorem d385_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4) 1 F 2 d385_l2 = true := checkDesubChildren_cons_of d386_ok d385_tl_ok
private def d392 : DesubTree := (DR 3)
private theorem d392_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 1) d392 = true := rfl
private def d385_l1 : List DesubTree := d392 :: d385_l2
private theorem d385_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4) 1 F 1 d385_l1 = true := checkDesubChildren_cons_of d392_ok d385_l2_ok
private def d393 : DesubTree := (DR 3)
private theorem d393_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4).setP 1 0) d393 = true := rfl
private def d385_l0 : List DesubTree := d393 :: d385_l1
private theorem d385_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4) 1 F 0 d385_l0 = true := checkDesubChildren_cons_of d393_ok d385_l1_ok
private def d385 : DesubTree := BP 1 d385_l0
private theorem d385_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 4) d385 = true := checkDesubTree_branchP_of rfl d385_l0_ok
private def d373_l4 : List DesubTree := d385 :: d373_l5
private theorem d373_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 2) 2 T 4 d373_l4 = true := checkDesubChildren_cons_of d385_ok d373_l5_ok
private def d394 : DesubTree := (DG 1 0)
private theorem d394_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 3) d394 = true := rfl
private def d373_l3 : List DesubTree := d394 :: d373_l4
private theorem d373_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 2) 2 T 3 d373_l3 = true := checkDesubChildren_cons_of d394_ok d373_l4_ok
private def d395 : DesubTree := (DG 1 0)
private theorem d395_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 2) d395 = true := rfl
private def d373_l2 : List DesubTree := d395 :: d373_l3
private theorem d373_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 2) 2 T 2 d373_l2 = true := checkDesubChildren_cons_of d395_ok d373_l3_ok
private def d396 : DesubTree := (DG 1 0)
private theorem d396_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 1) d396 = true := rfl
private def d373_l1 : List DesubTree := d396 :: d373_l2
private theorem d373_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 2) 2 T 1 d373_l1 = true := checkDesubChildren_cons_of d396_ok d373_l2_ok
private def d397 : DesubTree := (DG 1 0)
private theorem d397_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 7).setP 3 2).setS 2 0) d397 = true := rfl
private def d373_l0 : List DesubTree := d397 :: d373_l1
private theorem d373_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 2) 2 T 0 d373_l0 = true := checkDesubChildren_cons_of d397_ok d373_l1_ok
private def d373 : DesubTree := BS 2 d373_l0
private theorem d373_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 2) d373 = true := checkDesubTree_branchS_of rfl d373_l0_ok
private def d372_l2 : List DesubTree := d373 :: d372_tl
private theorem d372_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 7) 3 F 2 d372_l2 = true := checkDesubChildren_cons_of d373_ok d372_tl_ok
private def d398 : DesubTree := (DG 5 1)
private theorem d398_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 1) d398 = true := rfl
private def d372_l1 : List DesubTree := d398 :: d372_l2
private theorem d372_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 7) 3 F 1 d372_l1 = true := checkDesubChildren_cons_of d398_ok d372_l2_ok
private def d399 : DesubTree := (DG 5 1)
private theorem d399_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 7).setP 3 0) d399 = true := rfl
private def d372_l0 : List DesubTree := d399 :: d372_l1
private theorem d372_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 7) 3 F 0 d372_l0 = true := checkDesubChildren_cons_of d399_ok d372_l1_ok
private def d372 : DesubTree := BP 3 d372_l0
private theorem d372_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 7) d372 = true := checkDesubTree_branchP_of rfl d372_l0_ok
private def d371_l7 : List DesubTree := d372 :: d371_tl
private theorem d371_l7_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 2) 1 T 7 d371_l7 = true := checkDesubChildren_cons_of d372_ok d371_tl_ok
private def d400 : DesubTree := (DG 0 0)
private theorem d400_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 6) d400 = true := rfl
private def d371_l6 : List DesubTree := d400 :: d371_l7
private theorem d371_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 2) 1 T 6 d371_l6 = true := checkDesubChildren_cons_of d400_ok d371_l7_ok
private def d401 : DesubTree := (DG 0 0)
private theorem d401_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 5) d401 = true := rfl
private def d371_l5 : List DesubTree := d401 :: d371_l6
private theorem d371_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 2) 1 T 5 d371_l5 = true := checkDesubChildren_cons_of d401_ok d371_l6_ok
private def d402_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d402_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 4) 3 F 3 d402_tl = true := rfl
private def d403_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d403_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 2) 2 T 8 d403_tl = true := rfl
private def d404_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]
private theorem d404_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7) 1 F 3 d404_tl = true := rfl
private def d405_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 663 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DN (SW 666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d405_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2) 0 T 5 d405_tl = true := rfl
private def d406 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 661 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DG 2 0),(DN (SW 664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d406_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2).setS 0 4) d406 = true := rfl
private def d405_l4 : List DesubTree := d406 :: d405_tl
private theorem d405_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2) 0 T 4 d405_l4 = true := checkDesubChildren_cons_of d406_ok d405_tl_ok
private def d407 : DesubTree := (DG 0 1)
private theorem d407_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2).setS 0 3) d407 = true := rfl
private def d405_l3 : List DesubTree := d407 :: d405_l4
private theorem d405_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2) 0 T 3 d405_l3 = true := checkDesubChildren_cons_of d407_ok d405_l4_ok
private def d408 : DesubTree := (DG 0 1)
private theorem d408_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2).setS 0 2) d408 = true := rfl
private def d405_l2 : List DesubTree := d408 :: d405_l3
private theorem d405_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2) 0 T 2 d405_l2 = true := checkDesubChildren_cons_of d408_ok d405_l3_ok
private def d409 : DesubTree := (DG 0 1)
private theorem d409_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2).setS 0 1) d409 = true := rfl
private def d405_l1 : List DesubTree := d409 :: d405_l2
private theorem d405_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2) 0 T 1 d405_l1 = true := checkDesubChildren_cons_of d409_ok d405_l2_ok
private def d410 : DesubTree := (DG 0 1)
private theorem d410_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2).setS 0 0) d410 = true := rfl
private def d405_l0 : List DesubTree := d410 :: d405_l1
private theorem d405_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2) 0 T 0 d405_l0 = true := checkDesubChildren_cons_of d410_ok d405_l1_ok
private def d405 : DesubTree := BS 0 d405_l0
private theorem d405_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 2) d405 = true := checkDesubTree_branchS_of rfl d405_l0_ok
private def d404_l2 : List DesubTree := d405 :: d404_tl
private theorem d404_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7) 1 F 2 d404_l2 = true := checkDesubChildren_cons_of d405_ok d404_tl_ok
private def d411 : DesubTree := (DR 3)
private theorem d411_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 1) d411 = true := rfl
private def d404_l1 : List DesubTree := d411 :: d404_l2
private theorem d404_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7) 1 F 1 d404_l1 = true := checkDesubChildren_cons_of d411_ok d404_l2_ok
private def d412 : DesubTree := (DR 3)
private theorem d412_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7).setP 1 0) d412 = true := rfl
private def d404_l0 : List DesubTree := d412 :: d404_l1
private theorem d404_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7) 1 F 0 d404_l0 = true := checkDesubChildren_cons_of d412_ok d404_l1_ok
private def d404 : DesubTree := BP 1 d404_l0
private theorem d404_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 7) d404 = true := checkDesubTree_branchP_of rfl d404_l0_ok
private def d403_l7 : List DesubTree := d404 :: d403_tl
private theorem d403_l7_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 2) 2 T 7 d403_l7 = true := checkDesubChildren_cons_of d404_ok d403_tl_ok
private def d413 : DesubTree := (DG 1 0)
private theorem d413_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 6) d413 = true := rfl
private def d403_l6 : List DesubTree := d413 :: d403_l7
private theorem d403_l6_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 2) 2 T 6 d403_l6 = true := checkDesubChildren_cons_of d413_ok d403_l7_ok
private def d414 : DesubTree := (DG 1 0)
private theorem d414_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 5) d414 = true := rfl
private def d403_l5 : List DesubTree := d414 :: d403_l6
private theorem d403_l5_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 2) 2 T 5 d403_l5 = true := checkDesubChildren_cons_of d414_ok d403_l6_ok
private def d415_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]
private theorem d415_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4) 1 F 3 d415_tl = true := rfl
private def d416_tl : List DesubTree := [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DG 2 0),(DN (SW 665 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d416_tl_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2) 0 T 5 d416_tl = true := rfl
private def d417 : DesubTree := (BP 2 [(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d417_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2).setS 0 4) d417 = true := rfl
private def d416_l4 : List DesubTree := d417 :: d416_tl
private theorem d416_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2) 0 T 4 d416_l4 = true := checkDesubChildren_cons_of d417_ok d416_tl_ok
private def d418 : DesubTree := (DG 0 1)
private theorem d418_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2).setS 0 3) d418 = true := rfl
private def d416_l3 : List DesubTree := d418 :: d416_l4
private theorem d416_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2) 0 T 3 d416_l3 = true := checkDesubChildren_cons_of d418_ok d416_l4_ok
private def d419 : DesubTree := (DG 0 1)
private theorem d419_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2).setS 0 2) d419 = true := rfl
private def d416_l2 : List DesubTree := d419 :: d416_l3
private theorem d416_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2) 0 T 2 d416_l2 = true := checkDesubChildren_cons_of d419_ok d416_l3_ok
private def d420 : DesubTree := (DG 0 1)
private theorem d420_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2).setS 0 1) d420 = true := rfl
private def d416_l1 : List DesubTree := d420 :: d416_l2
private theorem d416_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2) 0 T 1 d416_l1 = true := checkDesubChildren_cons_of d420_ok d416_l2_ok
private def d421 : DesubTree := (DG 0 1)
private theorem d421_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2).setS 0 0) d421 = true := rfl
private def d416_l0 : List DesubTree := d421 :: d416_l1
private theorem d416_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2) 0 T 0 d416_l0 = true := checkDesubChildren_cons_of d421_ok d416_l1_ok
private def d416 : DesubTree := BS 0 d416_l0
private theorem d416_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 2) d416 = true := checkDesubTree_branchS_of rfl d416_l0_ok
private def d415_l2 : List DesubTree := d416 :: d415_tl
private theorem d415_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4) 1 F 2 d415_l2 = true := checkDesubChildren_cons_of d416_ok d415_tl_ok
private def d422 : DesubTree := (DR 3)
private theorem d422_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 1) d422 = true := rfl
private def d415_l1 : List DesubTree := d422 :: d415_l2
private theorem d415_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4) 1 F 1 d415_l1 = true := checkDesubChildren_cons_of d422_ok d415_l2_ok
private def d423 : DesubTree := (DR 3)
private theorem d423_ok : checkDesubTree certSigmaS10Tbl st_3514 (((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4).setP 1 0) d423 = true := rfl
private def d415_l0 : List DesubTree := d423 :: d415_l1
private theorem d415_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4) 1 F 0 d415_l0 = true := checkDesubChildren_cons_of d423_ok d415_l1_ok
private def d415 : DesubTree := BP 1 d415_l0
private theorem d415_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 4) d415 = true := checkDesubTree_branchP_of rfl d415_l0_ok
private def d403_l4 : List DesubTree := d415 :: d403_l5
private theorem d403_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 2) 2 T 4 d403_l4 = true := checkDesubChildren_cons_of d415_ok d403_l5_ok
private def d424 : DesubTree := (DG 1 0)
private theorem d424_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 3) d424 = true := rfl
private def d403_l3 : List DesubTree := d424 :: d403_l4
private theorem d403_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 2) 2 T 3 d403_l3 = true := checkDesubChildren_cons_of d424_ok d403_l4_ok
private def d425 : DesubTree := (DG 1 0)
private theorem d425_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 2) d425 = true := rfl
private def d403_l2 : List DesubTree := d425 :: d403_l3
private theorem d403_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 2) 2 T 2 d403_l2 = true := checkDesubChildren_cons_of d425_ok d403_l3_ok
private def d426 : DesubTree := (DG 1 0)
private theorem d426_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 1) d426 = true := rfl
private def d403_l1 : List DesubTree := d426 :: d403_l2
private theorem d403_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 2) 2 T 1 d403_l1 = true := checkDesubChildren_cons_of d426_ok d403_l2_ok
private def d427 : DesubTree := (DG 1 0)
private theorem d427_ok : checkDesubTree certSigmaS10Tbl st_3514 ((((A0.setP 0 2).setS 1 4).setP 3 2).setS 2 0) d427 = true := rfl
private def d403_l0 : List DesubTree := d427 :: d403_l1
private theorem d403_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 2) 2 T 0 d403_l0 = true := checkDesubChildren_cons_of d427_ok d403_l1_ok
private def d403 : DesubTree := BS 2 d403_l0
private theorem d403_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 2) d403 = true := checkDesubTree_branchS_of rfl d403_l0_ok
private def d402_l2 : List DesubTree := d403 :: d402_tl
private theorem d402_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 4) 3 F 2 d402_l2 = true := checkDesubChildren_cons_of d403_ok d402_tl_ok
private def d428 : DesubTree := (DG 5 1)
private theorem d428_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 1) d428 = true := rfl
private def d402_l1 : List DesubTree := d428 :: d402_l2
private theorem d402_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 4) 3 F 1 d402_l1 = true := checkDesubChildren_cons_of d428_ok d402_l2_ok
private def d429 : DesubTree := (DG 5 1)
private theorem d429_ok : checkDesubTree certSigmaS10Tbl st_3514 (((A0.setP 0 2).setS 1 4).setP 3 0) d429 = true := rfl
private def d402_l0 : List DesubTree := d429 :: d402_l1
private theorem d402_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 4) 3 F 0 d402_l0 = true := checkDesubChildren_cons_of d429_ok d402_l1_ok
private def d402 : DesubTree := BP 3 d402_l0
private theorem d402_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 4) d402 = true := checkDesubTree_branchP_of rfl d402_l0_ok
private def d371_l4 : List DesubTree := d402 :: d371_l5
private theorem d371_l4_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 2) 1 T 4 d371_l4 = true := checkDesubChildren_cons_of d402_ok d371_l5_ok
private def d430 : DesubTree := (DG 0 0)
private theorem d430_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 3) d430 = true := rfl
private def d371_l3 : List DesubTree := d430 :: d371_l4
private theorem d371_l3_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 2) 1 T 3 d371_l3 = true := checkDesubChildren_cons_of d430_ok d371_l4_ok
private def d431 : DesubTree := (DG 0 0)
private theorem d431_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 2) d431 = true := rfl
private def d371_l2 : List DesubTree := d431 :: d371_l3
private theorem d371_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 2) 1 T 2 d371_l2 = true := checkDesubChildren_cons_of d431_ok d371_l3_ok
private def d432 : DesubTree := (DG 0 0)
private theorem d432_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 1) d432 = true := rfl
private def d371_l1 : List DesubTree := d432 :: d371_l2
private theorem d371_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 2) 1 T 1 d371_l1 = true := checkDesubChildren_cons_of d432_ok d371_l2_ok
private def d433 : DesubTree := (DG 0 0)
private theorem d433_ok : checkDesubTree certSigmaS10Tbl st_3514 ((A0.setP 0 2).setS 1 0) d433 = true := rfl
private def d371_l0 : List DesubTree := d433 :: d371_l1
private theorem d371_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 (A0.setP 0 2) 1 T 0 d371_l0 = true := checkDesubChildren_cons_of d433_ok d371_l1_ok
private def d371 : DesubTree := BS 1 d371_l0
private theorem d371_ok : checkDesubTree certSigmaS10Tbl st_3514 (A0.setP 0 2) d371 = true := checkDesubTree_branchS_of rfl d371_l0_ok
private def d269_l2 : List DesubTree := d371 :: d269_l3
private theorem d269_l2_ok : checkDesubChildren certSigmaS10Tbl st_3514 A0 0 F 2 d269_l2 = true := checkDesubChildren_cons_of d371_ok d269_l3_ok
private def d434 : DesubTree := (DR 0)
private theorem d434_ok : checkDesubTree certSigmaS10Tbl st_3514 (A0.setP 0 1) d434 = true := rfl
private def d269_l1 : List DesubTree := d434 :: d269_l2
private theorem d269_l1_ok : checkDesubChildren certSigmaS10Tbl st_3514 A0 0 F 1 d269_l1 = true := checkDesubChildren_cons_of d434_ok d269_l2_ok
private def d435 : DesubTree := (DR 0)
private theorem d435_ok : checkDesubTree certSigmaS10Tbl st_3514 (A0.setP 0 0) d435 = true := rfl
private def d269_l0 : List DesubTree := d435 :: d269_l1
private theorem d269_l0_ok : checkDesubChildren certSigmaS10Tbl st_3514 A0 0 F 0 d269_l0 = true := checkDesubChildren_cons_of d435_ok d269_l1_ok
private def d269 : DesubTree := BP 0 d269_l0
private theorem d269_ok : checkDesubTree certSigmaS10Tbl st_3514 A0 d269 = true := checkDesubTree_branchP_of rfl d269_l0_ok
private theorem st_3514_ok : ∃ st mv, certSigmaS10Tbl.get 3514 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3514) (mv := MD d269) rfl (checkSigmaMove_desub_of rfl d269_ok)

private def st_3515 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [1,1] [[T,F,F,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T]] [] [T])] 7)
private def d436_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d436_tl_ok : checkDesubChildren certSigmaS10Tbl st_3515 A0 0 T 2 d436_tl = true := rfl
private def d437_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d437_tl_ok : checkDesubChildren certSigmaS10Tbl st_3515 (A0.setS 0 1) 2 F 4 d437_tl = true := rfl
private def d438_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 680 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d438_tl_ok : checkDesubChildren certSigmaS10Tbl st_3515 ((A0.setS 0 1).setP 2 3) 1 T 0 d438_tl = true := rfl
private def d438 : DesubTree := BS 1 d438_tl
private theorem d438_ok : checkDesubTree certSigmaS10Tbl st_3515 ((A0.setS 0 1).setP 2 3) d438 = true := checkDesubTree_branchS_of rfl d438_tl_ok
private def d437_l3 : List DesubTree := d438 :: d437_tl
private theorem d437_l3_ok : checkDesubChildren certSigmaS10Tbl st_3515 (A0.setS 0 1) 2 F 3 d437_l3 = true := checkDesubChildren_cons_of d438_ok d437_tl_ok
private def d439 : DesubTree := (DG 3 1)
private theorem d439_ok : checkDesubTree certSigmaS10Tbl st_3515 ((A0.setS 0 1).setP 2 2) d439 = true := rfl
private def d437_l2 : List DesubTree := d439 :: d437_l3
private theorem d437_l2_ok : checkDesubChildren certSigmaS10Tbl st_3515 (A0.setS 0 1) 2 F 2 d437_l2 = true := checkDesubChildren_cons_of d439_ok d437_l3_ok
private def d440 : DesubTree := (DG 3 1)
private theorem d440_ok : checkDesubTree certSigmaS10Tbl st_3515 ((A0.setS 0 1).setP 2 1) d440 = true := rfl
private def d437_l1 : List DesubTree := d440 :: d437_l2
private theorem d437_l1_ok : checkDesubChildren certSigmaS10Tbl st_3515 (A0.setS 0 1) 2 F 1 d437_l1 = true := checkDesubChildren_cons_of d440_ok d437_l2_ok
private def d441 : DesubTree := (DG 3 1)
private theorem d441_ok : checkDesubTree certSigmaS10Tbl st_3515 ((A0.setS 0 1).setP 2 0) d441 = true := rfl
private def d437_l0 : List DesubTree := d441 :: d437_l1
private theorem d437_l0_ok : checkDesubChildren certSigmaS10Tbl st_3515 (A0.setS 0 1) 2 F 0 d437_l0 = true := checkDesubChildren_cons_of d441_ok d437_l1_ok
private def d437 : DesubTree := BP 2 d437_l0
private theorem d437_ok : checkDesubTree certSigmaS10Tbl st_3515 (A0.setS 0 1) d437 = true := checkDesubTree_branchP_of rfl d437_l0_ok
private def d436_l1 : List DesubTree := d437 :: d436_tl
private theorem d436_l1_ok : checkDesubChildren certSigmaS10Tbl st_3515 A0 0 T 1 d436_l1 = true := checkDesubChildren_cons_of d437_ok d436_tl_ok
private def d442 : DesubTree := (DL 0)
private theorem d442_ok : checkDesubTree certSigmaS10Tbl st_3515 (A0.setS 0 0) d442 = true := rfl
private def d436_l0 : List DesubTree := d442 :: d436_l1
private theorem d436_l0_ok : checkDesubChildren certSigmaS10Tbl st_3515 A0 0 T 0 d436_l0 = true := checkDesubChildren_cons_of d442_ok d436_l1_ok
private def d436 : DesubTree := BS 0 d436_l0
private theorem d436_ok : checkDesubTree certSigmaS10Tbl st_3515 A0 d436 = true := checkDesubTree_branchS_of rfl d436_l0_ok
private theorem st_3515_ok : ∃ st mv, certSigmaS10Tbl.get 3515 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3515) (mv := MD d436) rfl (checkSigmaMove_desub_of rfl d436_ok)

private def st_3516 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 7)
private def d443_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d443_tl_ok : checkDesubChildren certSigmaS10Tbl st_3516 A0 0 T 2 d443_tl = true := rfl
private def d444_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d444_tl_ok : checkDesubChildren certSigmaS10Tbl st_3516 (A0.setS 0 1) 2 F 4 d444_tl = true := rfl
private def d445_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3636 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS10Tbl st_3516 ((A0.setS 0 1).setP 2 3) 1 T 0 d445_tl = true := rfl
private def d445 : DesubTree := BS 1 d445_tl
private theorem d445_ok : checkDesubTree certSigmaS10Tbl st_3516 ((A0.setS 0 1).setP 2 3) d445 = true := checkDesubTree_branchS_of rfl d445_tl_ok
private def d444_l3 : List DesubTree := d445 :: d444_tl
private theorem d444_l3_ok : checkDesubChildren certSigmaS10Tbl st_3516 (A0.setS 0 1) 2 F 3 d444_l3 = true := checkDesubChildren_cons_of d445_ok d444_tl_ok
private def d446 : DesubTree := (DG 3 1)
private theorem d446_ok : checkDesubTree certSigmaS10Tbl st_3516 ((A0.setS 0 1).setP 2 2) d446 = true := rfl
private def d444_l2 : List DesubTree := d446 :: d444_l3
private theorem d444_l2_ok : checkDesubChildren certSigmaS10Tbl st_3516 (A0.setS 0 1) 2 F 2 d444_l2 = true := checkDesubChildren_cons_of d446_ok d444_l3_ok
private def d447 : DesubTree := (DG 3 1)
private theorem d447_ok : checkDesubTree certSigmaS10Tbl st_3516 ((A0.setS 0 1).setP 2 1) d447 = true := rfl
private def d444_l1 : List DesubTree := d447 :: d444_l2
private theorem d444_l1_ok : checkDesubChildren certSigmaS10Tbl st_3516 (A0.setS 0 1) 2 F 1 d444_l1 = true := checkDesubChildren_cons_of d447_ok d444_l2_ok
private def d448 : DesubTree := (DG 3 1)
private theorem d448_ok : checkDesubTree certSigmaS10Tbl st_3516 ((A0.setS 0 1).setP 2 0) d448 = true := rfl
private def d444_l0 : List DesubTree := d448 :: d444_l1
private theorem d444_l0_ok : checkDesubChildren certSigmaS10Tbl st_3516 (A0.setS 0 1) 2 F 0 d444_l0 = true := checkDesubChildren_cons_of d448_ok d444_l1_ok
private def d444 : DesubTree := BP 2 d444_l0
private theorem d444_ok : checkDesubTree certSigmaS10Tbl st_3516 (A0.setS 0 1) d444 = true := checkDesubTree_branchP_of rfl d444_l0_ok
private def d443_l1 : List DesubTree := d444 :: d443_tl
private theorem d443_l1_ok : checkDesubChildren certSigmaS10Tbl st_3516 A0 0 T 1 d443_l1 = true := checkDesubChildren_cons_of d444_ok d443_tl_ok
private def d449 : DesubTree := (DL 0)
private theorem d449_ok : checkDesubTree certSigmaS10Tbl st_3516 (A0.setS 0 0) d449 = true := rfl
private def d443_l0 : List DesubTree := d449 :: d443_l1
private theorem d443_l0_ok : checkDesubChildren certSigmaS10Tbl st_3516 A0 0 T 0 d443_l0 = true := checkDesubChildren_cons_of d449_ok d443_l1_ok
private def d443 : DesubTree := BS 0 d443_l0
private theorem d443_ok : checkDesubTree certSigmaS10Tbl st_3516 A0 d443 = true := checkDesubTree_branchS_of rfl d443_l0_ok
private theorem st_3516_ok : ∃ st mv, certSigmaS10Tbl.get 3516 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3516) (mv := MD d443) rfl (checkSigmaMove_desub_of rfl d443_ok)

private def st_3517 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T]] [] [T])] 7)
private def d450_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d450_tl_ok : checkDesubChildren certSigmaS10Tbl st_3517 A0 0 T 1 d450_tl = true := rfl
private def d451_tl : List DesubTree := []
private theorem d451_tl_ok : checkDesubChildren certSigmaS10Tbl st_3517 (A0.setS 0 0) 2 F 9 d451_tl = true := rfl
private def d452_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d452_tl_ok : checkDesubChildren certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 8) 1 T 1 d452_tl = true := rfl
private def d453_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 713 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 715 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d453_tl_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 6 d453_tl = true := rfl
private def d454 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 709 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 711 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d454_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 5) d454 = true := rfl
private def d453_l5 : List DesubTree := d454 :: d453_tl
private theorem d453_l5_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 5 d453_l5 = true := checkDesubChildren_cons_of d454_ok d453_tl_ok
private def d455 : DesubTree := (DR 0)
private theorem d455_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 4) d455 = true := rfl
private def d453_l4 : List DesubTree := d455 :: d453_l5
private theorem d453_l4_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 4 d453_l4 = true := checkDesubChildren_cons_of d455_ok d453_l5_ok
private def d456 : DesubTree := (DR 0)
private theorem d456_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 3) d456 = true := rfl
private def d453_l3 : List DesubTree := d456 :: d453_l4
private theorem d453_l3_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 3 d453_l3 = true := checkDesubChildren_cons_of d456_ok d453_l4_ok
private def d457 : DesubTree := (DR 0)
private theorem d457_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 2) d457 = true := rfl
private def d453_l2 : List DesubTree := d457 :: d453_l3
private theorem d453_l2_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 2 d453_l2 = true := checkDesubChildren_cons_of d457_ok d453_l3_ok
private def d458 : DesubTree := (DR 0)
private theorem d458_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 1) d458 = true := rfl
private def d453_l1 : List DesubTree := d458 :: d453_l2
private theorem d453_l1_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 1 d453_l1 = true := checkDesubChildren_cons_of d458_ok d453_l2_ok
private def d459 : DesubTree := (DR 0)
private theorem d459_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 0) d459 = true := rfl
private def d453_l0 : List DesubTree := d459 :: d453_l1
private theorem d453_l0_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 0 d453_l0 = true := checkDesubChildren_cons_of d459_ok d453_l1_ok
private def d453 : DesubTree := BP 0 d453_l0
private theorem d453_ok : checkDesubTree certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 8).setS 1 0) d453 = true := checkDesubTree_branchP_of rfl d453_l0_ok
private def d452_l0 : List DesubTree := d453 :: d452_tl
private theorem d452_l0_ok : checkDesubChildren certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 8) 1 T 0 d452_l0 = true := checkDesubChildren_cons_of d453_ok d452_tl_ok
private def d452 : DesubTree := BS 1 d452_l0
private theorem d452_ok : checkDesubTree certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 8) d452 = true := checkDesubTree_branchS_of rfl d452_l0_ok
private def d451_l8 : List DesubTree := d452 :: d451_tl
private theorem d451_l8_ok : checkDesubChildren certSigmaS10Tbl st_3517 (A0.setS 0 0) 2 F 8 d451_l8 = true := checkDesubChildren_cons_of d452_ok d451_tl_ok
private def d460 : DesubTree := (DG 3 1)
private theorem d460_ok : checkDesubTree certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 7) d460 = true := rfl
private def d451_l7 : List DesubTree := d460 :: d451_l8
private theorem d451_l7_ok : checkDesubChildren certSigmaS10Tbl st_3517 (A0.setS 0 0) 2 F 7 d451_l7 = true := checkDesubChildren_cons_of d460_ok d451_l8_ok
private def d461 : DesubTree := (DG 3 1)
private theorem d461_ok : checkDesubTree certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 6) d461 = true := rfl
private def d451_l6 : List DesubTree := d461 :: d451_l7
private theorem d451_l6_ok : checkDesubChildren certSigmaS10Tbl st_3517 (A0.setS 0 0) 2 F 6 d451_l6 = true := checkDesubChildren_cons_of d461_ok d451_l7_ok
private def d462_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d462_tl_ok : checkDesubChildren certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 5) 1 T 1 d462_tl = true := rfl
private def d463_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 712 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 714 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d463_tl_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 6 d463_tl = true := rfl
private def d464 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 708 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 710 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d464_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 5) d464 = true := rfl
private def d463_l5 : List DesubTree := d464 :: d463_tl
private theorem d463_l5_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 5 d463_l5 = true := checkDesubChildren_cons_of d464_ok d463_tl_ok
private def d465 : DesubTree := (DR 0)
private theorem d465_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 4) d465 = true := rfl
private def d463_l4 : List DesubTree := d465 :: d463_l5
private theorem d463_l4_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 4 d463_l4 = true := checkDesubChildren_cons_of d465_ok d463_l5_ok
private def d466 : DesubTree := (DR 0)
private theorem d466_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 3) d466 = true := rfl
private def d463_l3 : List DesubTree := d466 :: d463_l4
private theorem d463_l3_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 3 d463_l3 = true := checkDesubChildren_cons_of d466_ok d463_l4_ok
private def d467 : DesubTree := (DR 0)
private theorem d467_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 2) d467 = true := rfl
private def d463_l2 : List DesubTree := d467 :: d463_l3
private theorem d463_l2_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 2 d463_l2 = true := checkDesubChildren_cons_of d467_ok d463_l3_ok
private def d468 : DesubTree := (DR 0)
private theorem d468_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 1) d468 = true := rfl
private def d463_l1 : List DesubTree := d468 :: d463_l2
private theorem d463_l1_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 1 d463_l1 = true := checkDesubChildren_cons_of d468_ok d463_l2_ok
private def d469 : DesubTree := (DR 0)
private theorem d469_ok : checkDesubTree certSigmaS10Tbl st_3517 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 0) d469 = true := rfl
private def d463_l0 : List DesubTree := d469 :: d463_l1
private theorem d463_l0_ok : checkDesubChildren certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 0 d463_l0 = true := checkDesubChildren_cons_of d469_ok d463_l1_ok
private def d463 : DesubTree := BP 0 d463_l0
private theorem d463_ok : checkDesubTree certSigmaS10Tbl st_3517 (((A0.setS 0 0).setP 2 5).setS 1 0) d463 = true := checkDesubTree_branchP_of rfl d463_l0_ok
private def d462_l0 : List DesubTree := d463 :: d462_tl
private theorem d462_l0_ok : checkDesubChildren certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 5) 1 T 0 d462_l0 = true := checkDesubChildren_cons_of d463_ok d462_tl_ok
private def d462 : DesubTree := BS 1 d462_l0
private theorem d462_ok : checkDesubTree certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 5) d462 = true := checkDesubTree_branchS_of rfl d462_l0_ok
private def d451_l5 : List DesubTree := d462 :: d451_l6
private theorem d451_l5_ok : checkDesubChildren certSigmaS10Tbl st_3517 (A0.setS 0 0) 2 F 5 d451_l5 = true := checkDesubChildren_cons_of d462_ok d451_l6_ok
private def d470 : DesubTree := (DG 3 1)
private theorem d470_ok : checkDesubTree certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 4) d470 = true := rfl
private def d451_l4 : List DesubTree := d470 :: d451_l5
private theorem d451_l4_ok : checkDesubChildren certSigmaS10Tbl st_3517 (A0.setS 0 0) 2 F 4 d451_l4 = true := checkDesubChildren_cons_of d470_ok d451_l5_ok
private def d471 : DesubTree := (DG 3 1)
private theorem d471_ok : checkDesubTree certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 3) d471 = true := rfl
private def d451_l3 : List DesubTree := d471 :: d451_l4
private theorem d451_l3_ok : checkDesubChildren certSigmaS10Tbl st_3517 (A0.setS 0 0) 2 F 3 d451_l3 = true := checkDesubChildren_cons_of d471_ok d451_l4_ok
private def d472 : DesubTree := (DG 3 1)
private theorem d472_ok : checkDesubTree certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 2) d472 = true := rfl
private def d451_l2 : List DesubTree := d472 :: d451_l3
private theorem d451_l2_ok : checkDesubChildren certSigmaS10Tbl st_3517 (A0.setS 0 0) 2 F 2 d451_l2 = true := checkDesubChildren_cons_of d472_ok d451_l3_ok
private def d473 : DesubTree := (DG 3 1)
private theorem d473_ok : checkDesubTree certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 1) d473 = true := rfl
private def d451_l1 : List DesubTree := d473 :: d451_l2
private theorem d451_l1_ok : checkDesubChildren certSigmaS10Tbl st_3517 (A0.setS 0 0) 2 F 1 d451_l1 = true := checkDesubChildren_cons_of d473_ok d451_l2_ok
private def d474 : DesubTree := (DG 3 1)
private theorem d474_ok : checkDesubTree certSigmaS10Tbl st_3517 ((A0.setS 0 0).setP 2 0) d474 = true := rfl
private def d451_l0 : List DesubTree := d474 :: d451_l1
private theorem d451_l0_ok : checkDesubChildren certSigmaS10Tbl st_3517 (A0.setS 0 0) 2 F 0 d451_l0 = true := checkDesubChildren_cons_of d474_ok d451_l1_ok
private def d451 : DesubTree := BP 2 d451_l0
private theorem d451_ok : checkDesubTree certSigmaS10Tbl st_3517 (A0.setS 0 0) d451 = true := checkDesubTree_branchP_of rfl d451_l0_ok
private def d450_l0 : List DesubTree := d451 :: d450_tl
private theorem d450_l0_ok : checkDesubChildren certSigmaS10Tbl st_3517 A0 0 T 0 d450_l0 = true := checkDesubChildren_cons_of d451_ok d450_tl_ok
private def d450 : DesubTree := BS 0 d450_l0
private theorem d450_ok : checkDesubTree certSigmaS10Tbl st_3517 A0 d450 = true := checkDesubTree_branchS_of rfl d450_l0_ok
private theorem st_3517_ok : ∃ st mv, certSigmaS10Tbl.get 3517 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3517) (mv := MD d450) rfl (checkSigmaMove_desub_of rfl d450_ok)

private def st_3518 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d475_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d475_tl_ok : checkDesubChildren certSigmaS10Tbl st_3518 A0 0 T 1 d475_tl = true := rfl
private def d476_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3721 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 3722 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d476_tl_ok : checkDesubChildren certSigmaS10Tbl st_3518 (A0.setS 0 0) 0 F 6 d476_tl = true := rfl
private def d477 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3720 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 1372 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d477_ok : checkDesubTree certSigmaS10Tbl st_3518 ((A0.setS 0 0).setP 0 5) d477 = true := rfl
private def d476_l5 : List DesubTree := d477 :: d476_tl
private theorem d476_l5_ok : checkDesubChildren certSigmaS10Tbl st_3518 (A0.setS 0 0) 0 F 5 d476_l5 = true := checkDesubChildren_cons_of d477_ok d476_tl_ok
private def d478 : DesubTree := (DR 0)
private theorem d478_ok : checkDesubTree certSigmaS10Tbl st_3518 ((A0.setS 0 0).setP 0 4) d478 = true := rfl
private def d476_l4 : List DesubTree := d478 :: d476_l5
private theorem d476_l4_ok : checkDesubChildren certSigmaS10Tbl st_3518 (A0.setS 0 0) 0 F 4 d476_l4 = true := checkDesubChildren_cons_of d478_ok d476_l5_ok
private def d479 : DesubTree := (DR 0)
private theorem d479_ok : checkDesubTree certSigmaS10Tbl st_3518 ((A0.setS 0 0).setP 0 3) d479 = true := rfl
private def d476_l3 : List DesubTree := d479 :: d476_l4
private theorem d476_l3_ok : checkDesubChildren certSigmaS10Tbl st_3518 (A0.setS 0 0) 0 F 3 d476_l3 = true := checkDesubChildren_cons_of d479_ok d476_l4_ok
private def d480 : DesubTree := (DR 0)
private theorem d480_ok : checkDesubTree certSigmaS10Tbl st_3518 ((A0.setS 0 0).setP 0 2) d480 = true := rfl
private def d476_l2 : List DesubTree := d480 :: d476_l3
private theorem d476_l2_ok : checkDesubChildren certSigmaS10Tbl st_3518 (A0.setS 0 0) 0 F 2 d476_l2 = true := checkDesubChildren_cons_of d480_ok d476_l3_ok
private def d481 : DesubTree := (DR 0)
private theorem d481_ok : checkDesubTree certSigmaS10Tbl st_3518 ((A0.setS 0 0).setP 0 1) d481 = true := rfl
private def d476_l1 : List DesubTree := d481 :: d476_l2
private theorem d476_l1_ok : checkDesubChildren certSigmaS10Tbl st_3518 (A0.setS 0 0) 0 F 1 d476_l1 = true := checkDesubChildren_cons_of d481_ok d476_l2_ok
private def d482 : DesubTree := (DR 0)
private theorem d482_ok : checkDesubTree certSigmaS10Tbl st_3518 ((A0.setS 0 0).setP 0 0) d482 = true := rfl
private def d476_l0 : List DesubTree := d482 :: d476_l1
private theorem d476_l0_ok : checkDesubChildren certSigmaS10Tbl st_3518 (A0.setS 0 0) 0 F 0 d476_l0 = true := checkDesubChildren_cons_of d482_ok d476_l1_ok
private def d476 : DesubTree := BP 0 d476_l0
private theorem d476_ok : checkDesubTree certSigmaS10Tbl st_3518 (A0.setS 0 0) d476 = true := checkDesubTree_branchP_of rfl d476_l0_ok
private def d475_l0 : List DesubTree := d476 :: d475_tl
private theorem d475_l0_ok : checkDesubChildren certSigmaS10Tbl st_3518 A0 0 T 0 d475_l0 = true := checkDesubChildren_cons_of d476_ok d475_tl_ok
private def d475 : DesubTree := BS 0 d475_l0
private theorem d475_ok : checkDesubTree certSigmaS10Tbl st_3518 A0 d475 = true := checkDesubTree_branchS_of rfl d475_l0_ok
private theorem st_3518_ok : ∃ st mv, certSigmaS10Tbl.get 3518 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3518) (mv := MD d475) rfl (checkSigmaMove_desub_of rfl d475_ok)

private def st_3519 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d483_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d483_tl_ok : checkDesubChildren certSigmaS10Tbl st_3519 A0 0 T 1 d483_tl = true := rfl
private def d484_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 718 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 719 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d484_tl_ok : checkDesubChildren certSigmaS10Tbl st_3519 (A0.setS 0 0) 0 F 6 d484_tl = true := rfl
private def d485 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 716 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 717 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d485_ok : checkDesubTree certSigmaS10Tbl st_3519 ((A0.setS 0 0).setP 0 5) d485 = true := rfl
private def d484_l5 : List DesubTree := d485 :: d484_tl
private theorem d484_l5_ok : checkDesubChildren certSigmaS10Tbl st_3519 (A0.setS 0 0) 0 F 5 d484_l5 = true := checkDesubChildren_cons_of d485_ok d484_tl_ok
private def d486 : DesubTree := (DR 0)
private theorem d486_ok : checkDesubTree certSigmaS10Tbl st_3519 ((A0.setS 0 0).setP 0 4) d486 = true := rfl
private def d484_l4 : List DesubTree := d486 :: d484_l5
private theorem d484_l4_ok : checkDesubChildren certSigmaS10Tbl st_3519 (A0.setS 0 0) 0 F 4 d484_l4 = true := checkDesubChildren_cons_of d486_ok d484_l5_ok
private def d487 : DesubTree := (DR 0)
private theorem d487_ok : checkDesubTree certSigmaS10Tbl st_3519 ((A0.setS 0 0).setP 0 3) d487 = true := rfl
private def d484_l3 : List DesubTree := d487 :: d484_l4
private theorem d484_l3_ok : checkDesubChildren certSigmaS10Tbl st_3519 (A0.setS 0 0) 0 F 3 d484_l3 = true := checkDesubChildren_cons_of d487_ok d484_l4_ok
private def d488 : DesubTree := (DR 0)
private theorem d488_ok : checkDesubTree certSigmaS10Tbl st_3519 ((A0.setS 0 0).setP 0 2) d488 = true := rfl
private def d484_l2 : List DesubTree := d488 :: d484_l3
private theorem d484_l2_ok : checkDesubChildren certSigmaS10Tbl st_3519 (A0.setS 0 0) 0 F 2 d484_l2 = true := checkDesubChildren_cons_of d488_ok d484_l3_ok
private def d489 : DesubTree := (DR 0)
private theorem d489_ok : checkDesubTree certSigmaS10Tbl st_3519 ((A0.setS 0 0).setP 0 1) d489 = true := rfl
private def d484_l1 : List DesubTree := d489 :: d484_l2
private theorem d484_l1_ok : checkDesubChildren certSigmaS10Tbl st_3519 (A0.setS 0 0) 0 F 1 d484_l1 = true := checkDesubChildren_cons_of d489_ok d484_l2_ok
private def d490 : DesubTree := (DR 0)
private theorem d490_ok : checkDesubTree certSigmaS10Tbl st_3519 ((A0.setS 0 0).setP 0 0) d490 = true := rfl
private def d484_l0 : List DesubTree := d490 :: d484_l1
private theorem d484_l0_ok : checkDesubChildren certSigmaS10Tbl st_3519 (A0.setS 0 0) 0 F 0 d484_l0 = true := checkDesubChildren_cons_of d490_ok d484_l1_ok
private def d484 : DesubTree := BP 0 d484_l0
private theorem d484_ok : checkDesubTree certSigmaS10Tbl st_3519 (A0.setS 0 0) d484 = true := checkDesubTree_branchP_of rfl d484_l0_ok
private def d483_l0 : List DesubTree := d484 :: d483_tl
private theorem d483_l0_ok : checkDesubChildren certSigmaS10Tbl st_3519 A0 0 T 0 d483_l0 = true := checkDesubChildren_cons_of d484_ok d483_tl_ok
private def d483 : DesubTree := BS 0 d483_l0
private theorem d483_ok : checkDesubTree certSigmaS10Tbl st_3519 A0 d483 = true := checkDesubTree_branchS_of rfl d483_l0_ok
private theorem st_3519_ok : ∃ st mv, certSigmaS10Tbl.get 3519 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3519) (mv := MD d483) rfl (checkSigmaMove_desub_of rfl d483_ok)

private def st_3520 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d491_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d491_tl_ok : checkDesubChildren certSigmaS10Tbl st_3520 A0 0 T 1 d491_tl = true := rfl
private def d492_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1376 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 3725 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d492_tl_ok : checkDesubChildren certSigmaS10Tbl st_3520 (A0.setS 0 0) 0 F 6 d492_tl = true := rfl
private def d493 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3723 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 3724 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d493_ok : checkDesubTree certSigmaS10Tbl st_3520 ((A0.setS 0 0).setP 0 5) d493 = true := rfl
private def d492_l5 : List DesubTree := d493 :: d492_tl
private theorem d492_l5_ok : checkDesubChildren certSigmaS10Tbl st_3520 (A0.setS 0 0) 0 F 5 d492_l5 = true := checkDesubChildren_cons_of d493_ok d492_tl_ok
private def d494 : DesubTree := (DR 0)
private theorem d494_ok : checkDesubTree certSigmaS10Tbl st_3520 ((A0.setS 0 0).setP 0 4) d494 = true := rfl
private def d492_l4 : List DesubTree := d494 :: d492_l5
private theorem d492_l4_ok : checkDesubChildren certSigmaS10Tbl st_3520 (A0.setS 0 0) 0 F 4 d492_l4 = true := checkDesubChildren_cons_of d494_ok d492_l5_ok
private def d495 : DesubTree := (DR 0)
private theorem d495_ok : checkDesubTree certSigmaS10Tbl st_3520 ((A0.setS 0 0).setP 0 3) d495 = true := rfl
private def d492_l3 : List DesubTree := d495 :: d492_l4
private theorem d492_l3_ok : checkDesubChildren certSigmaS10Tbl st_3520 (A0.setS 0 0) 0 F 3 d492_l3 = true := checkDesubChildren_cons_of d495_ok d492_l4_ok
private def d496 : DesubTree := (DR 0)
private theorem d496_ok : checkDesubTree certSigmaS10Tbl st_3520 ((A0.setS 0 0).setP 0 2) d496 = true := rfl
private def d492_l2 : List DesubTree := d496 :: d492_l3
private theorem d492_l2_ok : checkDesubChildren certSigmaS10Tbl st_3520 (A0.setS 0 0) 0 F 2 d492_l2 = true := checkDesubChildren_cons_of d496_ok d492_l3_ok
private def d497 : DesubTree := (DR 0)
private theorem d497_ok : checkDesubTree certSigmaS10Tbl st_3520 ((A0.setS 0 0).setP 0 1) d497 = true := rfl
private def d492_l1 : List DesubTree := d497 :: d492_l2
private theorem d492_l1_ok : checkDesubChildren certSigmaS10Tbl st_3520 (A0.setS 0 0) 0 F 1 d492_l1 = true := checkDesubChildren_cons_of d497_ok d492_l2_ok
private def d498 : DesubTree := (DR 0)
private theorem d498_ok : checkDesubTree certSigmaS10Tbl st_3520 ((A0.setS 0 0).setP 0 0) d498 = true := rfl
private def d492_l0 : List DesubTree := d498 :: d492_l1
private theorem d492_l0_ok : checkDesubChildren certSigmaS10Tbl st_3520 (A0.setS 0 0) 0 F 0 d492_l0 = true := checkDesubChildren_cons_of d498_ok d492_l1_ok
private def d492 : DesubTree := BP 0 d492_l0
private theorem d492_ok : checkDesubTree certSigmaS10Tbl st_3520 (A0.setS 0 0) d492 = true := checkDesubTree_branchP_of rfl d492_l0_ok
private def d491_l0 : List DesubTree := d492 :: d491_tl
private theorem d491_l0_ok : checkDesubChildren certSigmaS10Tbl st_3520 A0 0 T 0 d491_l0 = true := checkDesubChildren_cons_of d492_ok d491_tl_ok
private def d491 : DesubTree := BS 0 d491_l0
private theorem d491_ok : checkDesubTree certSigmaS10Tbl st_3520 A0 d491 = true := checkDesubTree_branchS_of rfl d491_l0_ok
private theorem st_3520_ok : ∃ st mv, certSigmaS10Tbl.get 3520 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3520) (mv := MD d491) rfl (checkSigmaMove_desub_of rfl d491_ok)

private def st_3521 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T])] 7)
private def d499_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d499_tl_ok : checkDesubChildren certSigmaS10Tbl st_3521 A0 0 T 1 d499_tl = true := rfl
private def d500_tl : List DesubTree := []
private theorem d500_tl_ok : checkDesubChildren certSigmaS10Tbl st_3521 (A0.setS 0 0) 2 F 9 d500_tl = true := rfl
private def d501_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DN (SW 3811 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d501_tl_ok : checkDesubChildren certSigmaS10Tbl st_3521 ((A0.setS 0 0).setP 2 8) 1 T 0 d501_tl = true := rfl
private def d501 : DesubTree := BS 1 d501_tl
private theorem d501_ok : checkDesubTree certSigmaS10Tbl st_3521 ((A0.setS 0 0).setP 2 8) d501 = true := checkDesubTree_branchS_of rfl d501_tl_ok
private def d500_l8 : List DesubTree := d501 :: d500_tl
private theorem d500_l8_ok : checkDesubChildren certSigmaS10Tbl st_3521 (A0.setS 0 0) 2 F 8 d500_l8 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d502 : DesubTree := (DG 3 1)
private theorem d502_ok : checkDesubTree certSigmaS10Tbl st_3521 ((A0.setS 0 0).setP 2 7) d502 = true := rfl
private def d500_l7 : List DesubTree := d502 :: d500_l8
private theorem d500_l7_ok : checkDesubChildren certSigmaS10Tbl st_3521 (A0.setS 0 0) 2 F 7 d500_l7 = true := checkDesubChildren_cons_of d502_ok d500_l8_ok
private def d503 : DesubTree := (DG 3 1)
private theorem d503_ok : checkDesubTree certSigmaS10Tbl st_3521 ((A0.setS 0 0).setP 2 6) d503 = true := rfl
private def d500_l6 : List DesubTree := d503 :: d500_l7
private theorem d500_l6_ok : checkDesubChildren certSigmaS10Tbl st_3521 (A0.setS 0 0) 2 F 6 d500_l6 = true := checkDesubChildren_cons_of d503_ok d500_l7_ok
private def d504 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 9 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d504_ok : checkDesubTree certSigmaS10Tbl st_3521 ((A0.setS 0 0).setP 2 5) d504 = true := rfl
private def d500_l5 : List DesubTree := d504 :: d500_l6
private theorem d500_l5_ok : checkDesubChildren certSigmaS10Tbl st_3521 (A0.setS 0 0) 2 F 5 d500_l5 = true := checkDesubChildren_cons_of d504_ok d500_l6_ok
private def d505 : DesubTree := (DG 3 1)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl st_3521 ((A0.setS 0 0).setP 2 4) d505 = true := rfl
private def d500_l4 : List DesubTree := d505 :: d500_l5
private theorem d500_l4_ok : checkDesubChildren certSigmaS10Tbl st_3521 (A0.setS 0 0) 2 F 4 d500_l4 = true := checkDesubChildren_cons_of d505_ok d500_l5_ok
private def d506 : DesubTree := (DG 3 1)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl st_3521 ((A0.setS 0 0).setP 2 3) d506 = true := rfl
private def d500_l3 : List DesubTree := d506 :: d500_l4
private theorem d500_l3_ok : checkDesubChildren certSigmaS10Tbl st_3521 (A0.setS 0 0) 2 F 3 d500_l3 = true := checkDesubChildren_cons_of d506_ok d500_l4_ok
private def d507 : DesubTree := (DG 3 1)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl st_3521 ((A0.setS 0 0).setP 2 2) d507 = true := rfl
private def d500_l2 : List DesubTree := d507 :: d500_l3
private theorem d500_l2_ok : checkDesubChildren certSigmaS10Tbl st_3521 (A0.setS 0 0) 2 F 2 d500_l2 = true := checkDesubChildren_cons_of d507_ok d500_l3_ok
private def d508 : DesubTree := (DG 3 1)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl st_3521 ((A0.setS 0 0).setP 2 1) d508 = true := rfl
private def d500_l1 : List DesubTree := d508 :: d500_l2
private theorem d500_l1_ok : checkDesubChildren certSigmaS10Tbl st_3521 (A0.setS 0 0) 2 F 1 d500_l1 = true := checkDesubChildren_cons_of d508_ok d500_l2_ok
private def d509 : DesubTree := (DG 3 1)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl st_3521 ((A0.setS 0 0).setP 2 0) d509 = true := rfl
private def d500_l0 : List DesubTree := d509 :: d500_l1
private theorem d500_l0_ok : checkDesubChildren certSigmaS10Tbl st_3521 (A0.setS 0 0) 2 F 0 d500_l0 = true := checkDesubChildren_cons_of d509_ok d500_l1_ok
private def d500 : DesubTree := BP 2 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS10Tbl st_3521 (A0.setS 0 0) d500 = true := checkDesubTree_branchP_of rfl d500_l0_ok
private def d499_l0 : List DesubTree := d500 :: d499_tl
private theorem d499_l0_ok : checkDesubChildren certSigmaS10Tbl st_3521 A0 0 T 0 d499_l0 = true := checkDesubChildren_cons_of d500_ok d499_tl_ok
private def d499 : DesubTree := BS 0 d499_l0
private theorem d499_ok : checkDesubTree certSigmaS10Tbl st_3521 A0 d499 = true := checkDesubTree_branchS_of rfl d499_l0_ok
private theorem st_3521_ok : ∃ st mv, certSigmaS10Tbl.get 3521 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3521) (mv := MD d499) rfl (checkSigmaMove_desub_of rfl d499_ok)

private def st_3522 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d510_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 6 0),(DG 3 1),(DG 3 1),(DN (SW 3812 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d510_tl_ok : checkDesubChildren certSigmaS10Tbl st_3522 A0 0 T 0 d510_tl = true := rfl
private def d510 : DesubTree := BS 0 d510_tl
private theorem d510_ok : checkDesubTree certSigmaS10Tbl st_3522 A0 d510 = true := checkDesubTree_branchS_of rfl d510_tl_ok
private theorem st_3522_ok : ∃ st mv, certSigmaS10Tbl.get 3522 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3522) (mv := MD d510) rfl (checkSigmaMove_desub_of rfl d510_ok)

private def st_3523 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 7)
private def d511_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d511_tl_ok : checkDesubChildren certSigmaS10Tbl st_3523 A0 0 T 1 d511_tl = true := rfl
private def d512_tl : List DesubTree := []
private theorem d512_tl_ok : checkDesubChildren certSigmaS10Tbl st_3523 (A0.setS 0 0) 2 F 9 d512_tl = true := rfl
private def d513_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d513_tl_ok : checkDesubChildren certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 8) 1 T 1 d513_tl = true := rfl
private def d514_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3729 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 3731 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d514_tl_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 6 d514_tl = true := rfl
private def d515 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3727 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 3728 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d515_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 5) d515 = true := rfl
private def d514_l5 : List DesubTree := d515 :: d514_tl
private theorem d514_l5_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 5 d514_l5 = true := checkDesubChildren_cons_of d515_ok d514_tl_ok
private def d516 : DesubTree := (DR 0)
private theorem d516_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 4) d516 = true := rfl
private def d514_l4 : List DesubTree := d516 :: d514_l5
private theorem d514_l4_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 4 d514_l4 = true := checkDesubChildren_cons_of d516_ok d514_l5_ok
private def d517 : DesubTree := (DR 0)
private theorem d517_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 3) d517 = true := rfl
private def d514_l3 : List DesubTree := d517 :: d514_l4
private theorem d514_l3_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 3 d514_l3 = true := checkDesubChildren_cons_of d517_ok d514_l4_ok
private def d518 : DesubTree := (DR 0)
private theorem d518_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 2) d518 = true := rfl
private def d514_l2 : List DesubTree := d518 :: d514_l3
private theorem d514_l2_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 2 d514_l2 = true := checkDesubChildren_cons_of d518_ok d514_l3_ok
private def d519 : DesubTree := (DR 0)
private theorem d519_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 1) d519 = true := rfl
private def d514_l1 : List DesubTree := d519 :: d514_l2
private theorem d514_l1_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 1 d514_l1 = true := checkDesubChildren_cons_of d519_ok d514_l2_ok
private def d520 : DesubTree := (DR 0)
private theorem d520_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 0) d520 = true := rfl
private def d514_l0 : List DesubTree := d520 :: d514_l1
private theorem d514_l0_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 0 d514_l0 = true := checkDesubChildren_cons_of d520_ok d514_l1_ok
private def d514 : DesubTree := BP 0 d514_l0
private theorem d514_ok : checkDesubTree certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 8).setS 1 0) d514 = true := checkDesubTree_branchP_of rfl d514_l0_ok
private def d513_l0 : List DesubTree := d514 :: d513_tl
private theorem d513_l0_ok : checkDesubChildren certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 8) 1 T 0 d513_l0 = true := checkDesubChildren_cons_of d514_ok d513_tl_ok
private def d513 : DesubTree := BS 1 d513_l0
private theorem d513_ok : checkDesubTree certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 8) d513 = true := checkDesubTree_branchS_of rfl d513_l0_ok
private def d512_l8 : List DesubTree := d513 :: d512_tl
private theorem d512_l8_ok : checkDesubChildren certSigmaS10Tbl st_3523 (A0.setS 0 0) 2 F 8 d512_l8 = true := checkDesubChildren_cons_of d513_ok d512_tl_ok
private def d521 : DesubTree := (DG 3 1)
private theorem d521_ok : checkDesubTree certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 7) d521 = true := rfl
private def d512_l7 : List DesubTree := d521 :: d512_l8
private theorem d512_l7_ok : checkDesubChildren certSigmaS10Tbl st_3523 (A0.setS 0 0) 2 F 7 d512_l7 = true := checkDesubChildren_cons_of d521_ok d512_l8_ok
private def d522 : DesubTree := (DG 3 1)
private theorem d522_ok : checkDesubTree certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 6) d522 = true := rfl
private def d512_l6 : List DesubTree := d522 :: d512_l7
private theorem d512_l6_ok : checkDesubChildren certSigmaS10Tbl st_3523 (A0.setS 0 0) 2 F 6 d512_l6 = true := checkDesubChildren_cons_of d522_ok d512_l7_ok
private def d523_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d523_tl_ok : checkDesubChildren certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 5) 1 T 1 d523_tl = true := rfl
private def d524_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 1141 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 3730 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d524_tl_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 6 d524_tl = true := rfl
private def d525 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3726 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 1154 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d525_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 5) d525 = true := rfl
private def d524_l5 : List DesubTree := d525 :: d524_tl
private theorem d524_l5_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 5 d524_l5 = true := checkDesubChildren_cons_of d525_ok d524_tl_ok
private def d526 : DesubTree := (DR 0)
private theorem d526_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 4) d526 = true := rfl
private def d524_l4 : List DesubTree := d526 :: d524_l5
private theorem d524_l4_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 4 d524_l4 = true := checkDesubChildren_cons_of d526_ok d524_l5_ok
private def d527 : DesubTree := (DR 0)
private theorem d527_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 3) d527 = true := rfl
private def d524_l3 : List DesubTree := d527 :: d524_l4
private theorem d524_l3_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 3 d524_l3 = true := checkDesubChildren_cons_of d527_ok d524_l4_ok
private def d528 : DesubTree := (DR 0)
private theorem d528_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 2) d528 = true := rfl
private def d524_l2 : List DesubTree := d528 :: d524_l3
private theorem d524_l2_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 2 d524_l2 = true := checkDesubChildren_cons_of d528_ok d524_l3_ok
private def d529 : DesubTree := (DR 0)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 1) d529 = true := rfl
private def d524_l1 : List DesubTree := d529 :: d524_l2
private theorem d524_l1_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 1 d524_l1 = true := checkDesubChildren_cons_of d529_ok d524_l2_ok
private def d530 : DesubTree := (DR 0)
private theorem d530_ok : checkDesubTree certSigmaS10Tbl st_3523 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 0) d530 = true := rfl
private def d524_l0 : List DesubTree := d530 :: d524_l1
private theorem d524_l0_ok : checkDesubChildren certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 0 d524_l0 = true := checkDesubChildren_cons_of d530_ok d524_l1_ok
private def d524 : DesubTree := BP 0 d524_l0
private theorem d524_ok : checkDesubTree certSigmaS10Tbl st_3523 (((A0.setS 0 0).setP 2 5).setS 1 0) d524 = true := checkDesubTree_branchP_of rfl d524_l0_ok
private def d523_l0 : List DesubTree := d524 :: d523_tl
private theorem d523_l0_ok : checkDesubChildren certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 5) 1 T 0 d523_l0 = true := checkDesubChildren_cons_of d524_ok d523_tl_ok
private def d523 : DesubTree := BS 1 d523_l0
private theorem d523_ok : checkDesubTree certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 5) d523 = true := checkDesubTree_branchS_of rfl d523_l0_ok
private def d512_l5 : List DesubTree := d523 :: d512_l6
private theorem d512_l5_ok : checkDesubChildren certSigmaS10Tbl st_3523 (A0.setS 0 0) 2 F 5 d512_l5 = true := checkDesubChildren_cons_of d523_ok d512_l6_ok
private def d531 : DesubTree := (DG 3 1)
private theorem d531_ok : checkDesubTree certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 4) d531 = true := rfl
private def d512_l4 : List DesubTree := d531 :: d512_l5
private theorem d512_l4_ok : checkDesubChildren certSigmaS10Tbl st_3523 (A0.setS 0 0) 2 F 4 d512_l4 = true := checkDesubChildren_cons_of d531_ok d512_l5_ok
private def d532 : DesubTree := (DG 3 1)
private theorem d532_ok : checkDesubTree certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 3) d532 = true := rfl
private def d512_l3 : List DesubTree := d532 :: d512_l4
private theorem d512_l3_ok : checkDesubChildren certSigmaS10Tbl st_3523 (A0.setS 0 0) 2 F 3 d512_l3 = true := checkDesubChildren_cons_of d532_ok d512_l4_ok
private def d533 : DesubTree := (DG 3 1)
private theorem d533_ok : checkDesubTree certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 2) d533 = true := rfl
private def d512_l2 : List DesubTree := d533 :: d512_l3
private theorem d512_l2_ok : checkDesubChildren certSigmaS10Tbl st_3523 (A0.setS 0 0) 2 F 2 d512_l2 = true := checkDesubChildren_cons_of d533_ok d512_l3_ok
private def d534 : DesubTree := (DG 3 1)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 1) d534 = true := rfl
private def d512_l1 : List DesubTree := d534 :: d512_l2
private theorem d512_l1_ok : checkDesubChildren certSigmaS10Tbl st_3523 (A0.setS 0 0) 2 F 1 d512_l1 = true := checkDesubChildren_cons_of d534_ok d512_l2_ok
private def d535 : DesubTree := (DG 3 1)
private theorem d535_ok : checkDesubTree certSigmaS10Tbl st_3523 ((A0.setS 0 0).setP 2 0) d535 = true := rfl
private def d512_l0 : List DesubTree := d535 :: d512_l1
private theorem d512_l0_ok : checkDesubChildren certSigmaS10Tbl st_3523 (A0.setS 0 0) 2 F 0 d512_l0 = true := checkDesubChildren_cons_of d535_ok d512_l1_ok
private def d512 : DesubTree := BP 2 d512_l0
private theorem d512_ok : checkDesubTree certSigmaS10Tbl st_3523 (A0.setS 0 0) d512 = true := checkDesubTree_branchP_of rfl d512_l0_ok
private def d511_l0 : List DesubTree := d512 :: d511_tl
private theorem d511_l0_ok : checkDesubChildren certSigmaS10Tbl st_3523 A0 0 T 0 d511_l0 = true := checkDesubChildren_cons_of d512_ok d511_tl_ok
private def d511 : DesubTree := BS 0 d511_l0
private theorem d511_ok : checkDesubTree certSigmaS10Tbl st_3523 A0 d511 = true := checkDesubTree_branchS_of rfl d511_l0_ok
private theorem st_3523_ok : ∃ st mv, certSigmaS10Tbl.get 3523 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3523) (mv := MD d511) rfl (checkSigmaMove_desub_of rfl d511_ok)

private def st_3524 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d536_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d536_tl_ok : checkDesubChildren certSigmaS10Tbl st_3524 A0 0 T 1 d536_tl = true := rfl
private def d537_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3734 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 3735 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d537_tl_ok : checkDesubChildren certSigmaS10Tbl st_3524 (A0.setS 0 0) 0 F 6 d537_tl = true := rfl
private def d538 : DesubTree := (BS 1 [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3732 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DN (SW 3733 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d538_ok : checkDesubTree certSigmaS10Tbl st_3524 ((A0.setS 0 0).setP 0 5) d538 = true := rfl
private def d537_l5 : List DesubTree := d538 :: d537_tl
private theorem d537_l5_ok : checkDesubChildren certSigmaS10Tbl st_3524 (A0.setS 0 0) 0 F 5 d537_l5 = true := checkDesubChildren_cons_of d538_ok d537_tl_ok
private def d539 : DesubTree := (DR 0)
private theorem d539_ok : checkDesubTree certSigmaS10Tbl st_3524 ((A0.setS 0 0).setP 0 4) d539 = true := rfl
private def d537_l4 : List DesubTree := d539 :: d537_l5
private theorem d537_l4_ok : checkDesubChildren certSigmaS10Tbl st_3524 (A0.setS 0 0) 0 F 4 d537_l4 = true := checkDesubChildren_cons_of d539_ok d537_l5_ok
private def d540 : DesubTree := (DR 0)
private theorem d540_ok : checkDesubTree certSigmaS10Tbl st_3524 ((A0.setS 0 0).setP 0 3) d540 = true := rfl
private def d537_l3 : List DesubTree := d540 :: d537_l4
private theorem d537_l3_ok : checkDesubChildren certSigmaS10Tbl st_3524 (A0.setS 0 0) 0 F 3 d537_l3 = true := checkDesubChildren_cons_of d540_ok d537_l4_ok
private def d541 : DesubTree := (DR 0)
private theorem d541_ok : checkDesubTree certSigmaS10Tbl st_3524 ((A0.setS 0 0).setP 0 2) d541 = true := rfl
private def d537_l2 : List DesubTree := d541 :: d537_l3
private theorem d537_l2_ok : checkDesubChildren certSigmaS10Tbl st_3524 (A0.setS 0 0) 0 F 2 d537_l2 = true := checkDesubChildren_cons_of d541_ok d537_l3_ok
private def d542 : DesubTree := (DR 0)
private theorem d542_ok : checkDesubTree certSigmaS10Tbl st_3524 ((A0.setS 0 0).setP 0 1) d542 = true := rfl
private def d537_l1 : List DesubTree := d542 :: d537_l2
private theorem d537_l1_ok : checkDesubChildren certSigmaS10Tbl st_3524 (A0.setS 0 0) 0 F 1 d537_l1 = true := checkDesubChildren_cons_of d542_ok d537_l2_ok
private def d543 : DesubTree := (DR 0)
private theorem d543_ok : checkDesubTree certSigmaS10Tbl st_3524 ((A0.setS 0 0).setP 0 0) d543 = true := rfl
private def d537_l0 : List DesubTree := d543 :: d537_l1
private theorem d537_l0_ok : checkDesubChildren certSigmaS10Tbl st_3524 (A0.setS 0 0) 0 F 0 d537_l0 = true := checkDesubChildren_cons_of d543_ok d537_l1_ok
private def d537 : DesubTree := BP 0 d537_l0
private theorem d537_ok : checkDesubTree certSigmaS10Tbl st_3524 (A0.setS 0 0) d537 = true := checkDesubTree_branchP_of rfl d537_l0_ok
private def d536_l0 : List DesubTree := d537 :: d536_tl
private theorem d536_l0_ok : checkDesubChildren certSigmaS10Tbl st_3524 A0 0 T 0 d536_l0 = true := checkDesubChildren_cons_of d537_ok d536_tl_ok
private def d536 : DesubTree := BS 0 d536_l0
private theorem d536_ok : checkDesubTree certSigmaS10Tbl st_3524 A0 d536 = true := checkDesubTree_branchS_of rfl d536_l0_ok
private theorem st_3524_ok : ∃ st mv, certSigmaS10Tbl.get 3524 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3524) (mv := MD d536) rfl (checkSigmaMove_desub_of rfl d536_ok)

private def st_3525 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T]] [] [T])] 7)
private def d544_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d544_tl_ok : checkDesubChildren certSigmaS10Tbl st_3525 A0 0 T 1 d544_tl = true := rfl
private def d545_tl : List DesubTree := []
private theorem d545_tl_ok : checkDesubChildren certSigmaS10Tbl st_3525 (A0.setS 0 0) 2 F 9 d545_tl = true := rfl
private def d546_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d546_tl_ok : checkDesubChildren certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 8) 1 T 1 d546_tl = true := rfl
private def d547_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 727 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 729 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d547_tl_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 6 d547_tl = true := rfl
private def d548 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 723 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 725 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d548_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 5) d548 = true := rfl
private def d547_l5 : List DesubTree := d548 :: d547_tl
private theorem d547_l5_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 5 d547_l5 = true := checkDesubChildren_cons_of d548_ok d547_tl_ok
private def d549 : DesubTree := (DR 0)
private theorem d549_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 4) d549 = true := rfl
private def d547_l4 : List DesubTree := d549 :: d547_l5
private theorem d547_l4_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 4 d547_l4 = true := checkDesubChildren_cons_of d549_ok d547_l5_ok
private def d550 : DesubTree := (DR 0)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 3) d550 = true := rfl
private def d547_l3 : List DesubTree := d550 :: d547_l4
private theorem d547_l3_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 3 d547_l3 = true := checkDesubChildren_cons_of d550_ok d547_l4_ok
private def d551 : DesubTree := (DR 0)
private theorem d551_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 2) d551 = true := rfl
private def d547_l2 : List DesubTree := d551 :: d547_l3
private theorem d547_l2_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 2 d547_l2 = true := checkDesubChildren_cons_of d551_ok d547_l3_ok
private def d552 : DesubTree := (DR 0)
private theorem d552_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 1) d552 = true := rfl
private def d547_l1 : List DesubTree := d552 :: d547_l2
private theorem d547_l1_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 1 d547_l1 = true := checkDesubChildren_cons_of d552_ok d547_l2_ok
private def d553 : DesubTree := (DR 0)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 0) d553 = true := rfl
private def d547_l0 : List DesubTree := d553 :: d547_l1
private theorem d547_l0_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 0 d547_l0 = true := checkDesubChildren_cons_of d553_ok d547_l1_ok
private def d547 : DesubTree := BP 0 d547_l0
private theorem d547_ok : checkDesubTree certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 8).setS 1 0) d547 = true := checkDesubTree_branchP_of rfl d547_l0_ok
private def d546_l0 : List DesubTree := d547 :: d546_tl
private theorem d546_l0_ok : checkDesubChildren certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 8) 1 T 0 d546_l0 = true := checkDesubChildren_cons_of d547_ok d546_tl_ok
private def d546 : DesubTree := BS 1 d546_l0
private theorem d546_ok : checkDesubTree certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 8) d546 = true := checkDesubTree_branchS_of rfl d546_l0_ok
private def d545_l8 : List DesubTree := d546 :: d545_tl
private theorem d545_l8_ok : checkDesubChildren certSigmaS10Tbl st_3525 (A0.setS 0 0) 2 F 8 d545_l8 = true := checkDesubChildren_cons_of d546_ok d545_tl_ok
private def d554 : DesubTree := (DG 3 1)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 7) d554 = true := rfl
private def d545_l7 : List DesubTree := d554 :: d545_l8
private theorem d545_l7_ok : checkDesubChildren certSigmaS10Tbl st_3525 (A0.setS 0 0) 2 F 7 d545_l7 = true := checkDesubChildren_cons_of d554_ok d545_l8_ok
private def d555 : DesubTree := (DG 3 1)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 6) d555 = true := rfl
private def d545_l6 : List DesubTree := d555 :: d545_l7
private theorem d545_l6_ok : checkDesubChildren certSigmaS10Tbl st_3525 (A0.setS 0 0) 2 F 6 d545_l6 = true := checkDesubChildren_cons_of d555_ok d545_l7_ok
private def d556_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d556_tl_ok : checkDesubChildren certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 5) 1 T 1 d556_tl = true := rfl
private def d557_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 726 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 728 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d557_tl_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 6 d557_tl = true := rfl
private def d558 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 724 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d558_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 5) d558 = true := rfl
private def d557_l5 : List DesubTree := d558 :: d557_tl
private theorem d557_l5_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 5 d557_l5 = true := checkDesubChildren_cons_of d558_ok d557_tl_ok
private def d559 : DesubTree := (DR 0)
private theorem d559_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 4) d559 = true := rfl
private def d557_l4 : List DesubTree := d559 :: d557_l5
private theorem d557_l4_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 4 d557_l4 = true := checkDesubChildren_cons_of d559_ok d557_l5_ok
private def d560 : DesubTree := (DR 0)
private theorem d560_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 3) d560 = true := rfl
private def d557_l3 : List DesubTree := d560 :: d557_l4
private theorem d557_l3_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 3 d557_l3 = true := checkDesubChildren_cons_of d560_ok d557_l4_ok
private def d561 : DesubTree := (DR 0)
private theorem d561_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 2) d561 = true := rfl
private def d557_l2 : List DesubTree := d561 :: d557_l3
private theorem d557_l2_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 2 d557_l2 = true := checkDesubChildren_cons_of d561_ok d557_l3_ok
private def d562 : DesubTree := (DR 0)
private theorem d562_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 1) d562 = true := rfl
private def d557_l1 : List DesubTree := d562 :: d557_l2
private theorem d557_l1_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 1 d557_l1 = true := checkDesubChildren_cons_of d562_ok d557_l2_ok
private def d563 : DesubTree := (DR 0)
private theorem d563_ok : checkDesubTree certSigmaS10Tbl st_3525 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 0) d563 = true := rfl
private def d557_l0 : List DesubTree := d563 :: d557_l1
private theorem d557_l0_ok : checkDesubChildren certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 0 d557_l0 = true := checkDesubChildren_cons_of d563_ok d557_l1_ok
private def d557 : DesubTree := BP 0 d557_l0
private theorem d557_ok : checkDesubTree certSigmaS10Tbl st_3525 (((A0.setS 0 0).setP 2 5).setS 1 0) d557 = true := checkDesubTree_branchP_of rfl d557_l0_ok
private def d556_l0 : List DesubTree := d557 :: d556_tl
private theorem d556_l0_ok : checkDesubChildren certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 5) 1 T 0 d556_l0 = true := checkDesubChildren_cons_of d557_ok d556_tl_ok
private def d556 : DesubTree := BS 1 d556_l0
private theorem d556_ok : checkDesubTree certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 5) d556 = true := checkDesubTree_branchS_of rfl d556_l0_ok
private def d545_l5 : List DesubTree := d556 :: d545_l6
private theorem d545_l5_ok : checkDesubChildren certSigmaS10Tbl st_3525 (A0.setS 0 0) 2 F 5 d545_l5 = true := checkDesubChildren_cons_of d556_ok d545_l6_ok
private def d564 : DesubTree := (DG 3 1)
private theorem d564_ok : checkDesubTree certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 4) d564 = true := rfl
private def d545_l4 : List DesubTree := d564 :: d545_l5
private theorem d545_l4_ok : checkDesubChildren certSigmaS10Tbl st_3525 (A0.setS 0 0) 2 F 4 d545_l4 = true := checkDesubChildren_cons_of d564_ok d545_l5_ok
private def d565 : DesubTree := (DG 3 1)
private theorem d565_ok : checkDesubTree certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 3) d565 = true := rfl
private def d545_l3 : List DesubTree := d565 :: d545_l4
private theorem d545_l3_ok : checkDesubChildren certSigmaS10Tbl st_3525 (A0.setS 0 0) 2 F 3 d545_l3 = true := checkDesubChildren_cons_of d565_ok d545_l4_ok
private def d566 : DesubTree := (DG 3 1)
private theorem d566_ok : checkDesubTree certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 2) d566 = true := rfl
private def d545_l2 : List DesubTree := d566 :: d545_l3
private theorem d545_l2_ok : checkDesubChildren certSigmaS10Tbl st_3525 (A0.setS 0 0) 2 F 2 d545_l2 = true := checkDesubChildren_cons_of d566_ok d545_l3_ok
private def d567 : DesubTree := (DG 3 1)
private theorem d567_ok : checkDesubTree certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 1) d567 = true := rfl
private def d545_l1 : List DesubTree := d567 :: d545_l2
private theorem d545_l1_ok : checkDesubChildren certSigmaS10Tbl st_3525 (A0.setS 0 0) 2 F 1 d545_l1 = true := checkDesubChildren_cons_of d567_ok d545_l2_ok
private def d568 : DesubTree := (DG 3 1)
private theorem d568_ok : checkDesubTree certSigmaS10Tbl st_3525 ((A0.setS 0 0).setP 2 0) d568 = true := rfl
private def d545_l0 : List DesubTree := d568 :: d545_l1
private theorem d545_l0_ok : checkDesubChildren certSigmaS10Tbl st_3525 (A0.setS 0 0) 2 F 0 d545_l0 = true := checkDesubChildren_cons_of d568_ok d545_l1_ok
private def d545 : DesubTree := BP 2 d545_l0
private theorem d545_ok : checkDesubTree certSigmaS10Tbl st_3525 (A0.setS 0 0) d545 = true := checkDesubTree_branchP_of rfl d545_l0_ok
private def d544_l0 : List DesubTree := d545 :: d544_tl
private theorem d544_l0_ok : checkDesubChildren certSigmaS10Tbl st_3525 A0 0 T 0 d544_l0 = true := checkDesubChildren_cons_of d545_ok d544_tl_ok
private def d544 : DesubTree := BS 0 d544_l0
private theorem d544_ok : checkDesubTree certSigmaS10Tbl st_3525 A0 d544 = true := checkDesubTree_branchS_of rfl d544_l0_ok
private theorem st_3525_ok : ∃ st mv, certSigmaS10Tbl.get 3525 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3525) (mv := MD d544) rfl (checkSigmaMove_desub_of rfl d544_ok)

private def st_3526 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 7)
private def d569_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d569_tl_ok : checkDesubChildren certSigmaS10Tbl st_3526 A0 0 T 1 d569_tl = true := rfl
private def d570_tl : List DesubTree := []
private theorem d570_tl_ok : checkDesubChildren certSigmaS10Tbl st_3526 (A0.setS 0 0) 2 F 9 d570_tl = true := rfl
private def d571_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d571_tl_ok : checkDesubChildren certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 8) 1 T 1 d571_tl = true := rfl
private def d572_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3741 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 3743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d572_tl_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 6 d572_tl = true := rfl
private def d573 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 3739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d573_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 5) d573 = true := rfl
private def d572_l5 : List DesubTree := d573 :: d572_tl
private theorem d572_l5_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 5 d572_l5 = true := checkDesubChildren_cons_of d573_ok d572_tl_ok
private def d574 : DesubTree := (DR 0)
private theorem d574_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 4) d574 = true := rfl
private def d572_l4 : List DesubTree := d574 :: d572_l5
private theorem d572_l4_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 4 d572_l4 = true := checkDesubChildren_cons_of d574_ok d572_l5_ok
private def d575 : DesubTree := (DR 0)
private theorem d575_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 3) d575 = true := rfl
private def d572_l3 : List DesubTree := d575 :: d572_l4
private theorem d572_l3_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 3 d572_l3 = true := checkDesubChildren_cons_of d575_ok d572_l4_ok
private def d576 : DesubTree := (DR 0)
private theorem d576_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 2) d576 = true := rfl
private def d572_l2 : List DesubTree := d576 :: d572_l3
private theorem d572_l2_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 2 d572_l2 = true := checkDesubChildren_cons_of d576_ok d572_l3_ok
private def d577 : DesubTree := (DR 0)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 1) d577 = true := rfl
private def d572_l1 : List DesubTree := d577 :: d572_l2
private theorem d572_l1_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 1 d572_l1 = true := checkDesubChildren_cons_of d577_ok d572_l2_ok
private def d578 : DesubTree := (DR 0)
private theorem d578_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 8).setS 1 0).setP 0 0) d578 = true := rfl
private def d572_l0 : List DesubTree := d578 :: d572_l1
private theorem d572_l0_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 8).setS 1 0) 0 F 0 d572_l0 = true := checkDesubChildren_cons_of d578_ok d572_l1_ok
private def d572 : DesubTree := BP 0 d572_l0
private theorem d572_ok : checkDesubTree certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 8).setS 1 0) d572 = true := checkDesubTree_branchP_of rfl d572_l0_ok
private def d571_l0 : List DesubTree := d572 :: d571_tl
private theorem d571_l0_ok : checkDesubChildren certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 8) 1 T 0 d571_l0 = true := checkDesubChildren_cons_of d572_ok d571_tl_ok
private def d571 : DesubTree := BS 1 d571_l0
private theorem d571_ok : checkDesubTree certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 8) d571 = true := checkDesubTree_branchS_of rfl d571_l0_ok
private def d570_l8 : List DesubTree := d571 :: d570_tl
private theorem d570_l8_ok : checkDesubChildren certSigmaS10Tbl st_3526 (A0.setS 0 0) 2 F 8 d570_l8 = true := checkDesubChildren_cons_of d571_ok d570_tl_ok
private def d579 : DesubTree := (DG 3 1)
private theorem d579_ok : checkDesubTree certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 7) d579 = true := rfl
private def d570_l7 : List DesubTree := d579 :: d570_l8
private theorem d570_l7_ok : checkDesubChildren certSigmaS10Tbl st_3526 (A0.setS 0 0) 2 F 7 d570_l7 = true := checkDesubChildren_cons_of d579_ok d570_l8_ok
private def d580 : DesubTree := (DG 3 1)
private theorem d580_ok : checkDesubTree certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 6) d580 = true := rfl
private def d570_l6 : List DesubTree := d580 :: d570_l7
private theorem d570_l6_ok : checkDesubChildren certSigmaS10Tbl st_3526 (A0.setS 0 0) 2 F 6 d570_l6 = true := checkDesubChildren_cons_of d580_ok d570_l7_ok
private def d581_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d581_tl_ok : checkDesubChildren certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 5) 1 T 1 d581_tl = true := rfl
private def d582_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3740 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 3742 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d582_tl_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 6 d582_tl = true := rfl
private def d583 : DesubTree := (BS 2 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3736 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 3738 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d583_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 5) d583 = true := rfl
private def d582_l5 : List DesubTree := d583 :: d582_tl
private theorem d582_l5_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 5 d582_l5 = true := checkDesubChildren_cons_of d583_ok d582_tl_ok
private def d584 : DesubTree := (DR 0)
private theorem d584_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 4) d584 = true := rfl
private def d582_l4 : List DesubTree := d584 :: d582_l5
private theorem d582_l4_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 4 d582_l4 = true := checkDesubChildren_cons_of d584_ok d582_l5_ok
private def d585 : DesubTree := (DR 0)
private theorem d585_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 3) d585 = true := rfl
private def d582_l3 : List DesubTree := d585 :: d582_l4
private theorem d582_l3_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 3 d582_l3 = true := checkDesubChildren_cons_of d585_ok d582_l4_ok
private def d586 : DesubTree := (DR 0)
private theorem d586_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 2) d586 = true := rfl
private def d582_l2 : List DesubTree := d586 :: d582_l3
private theorem d582_l2_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 2 d582_l2 = true := checkDesubChildren_cons_of d586_ok d582_l3_ok
private def d587 : DesubTree := (DR 0)
private theorem d587_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 1) d587 = true := rfl
private def d582_l1 : List DesubTree := d587 :: d582_l2
private theorem d582_l1_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 1 d582_l1 = true := checkDesubChildren_cons_of d587_ok d582_l2_ok
private def d588 : DesubTree := (DR 0)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl st_3526 ((((A0.setS 0 0).setP 2 5).setS 1 0).setP 0 0) d588 = true := rfl
private def d582_l0 : List DesubTree := d588 :: d582_l1
private theorem d582_l0_ok : checkDesubChildren certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 5).setS 1 0) 0 F 0 d582_l0 = true := checkDesubChildren_cons_of d588_ok d582_l1_ok
private def d582 : DesubTree := BP 0 d582_l0
private theorem d582_ok : checkDesubTree certSigmaS10Tbl st_3526 (((A0.setS 0 0).setP 2 5).setS 1 0) d582 = true := checkDesubTree_branchP_of rfl d582_l0_ok
private def d581_l0 : List DesubTree := d582 :: d581_tl
private theorem d581_l0_ok : checkDesubChildren certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 5) 1 T 0 d581_l0 = true := checkDesubChildren_cons_of d582_ok d581_tl_ok
private def d581 : DesubTree := BS 1 d581_l0
private theorem d581_ok : checkDesubTree certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 5) d581 = true := checkDesubTree_branchS_of rfl d581_l0_ok
private def d570_l5 : List DesubTree := d581 :: d570_l6
private theorem d570_l5_ok : checkDesubChildren certSigmaS10Tbl st_3526 (A0.setS 0 0) 2 F 5 d570_l5 = true := checkDesubChildren_cons_of d581_ok d570_l6_ok
private def d589 : DesubTree := (DG 3 1)
private theorem d589_ok : checkDesubTree certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 4) d589 = true := rfl
private def d570_l4 : List DesubTree := d589 :: d570_l5
private theorem d570_l4_ok : checkDesubChildren certSigmaS10Tbl st_3526 (A0.setS 0 0) 2 F 4 d570_l4 = true := checkDesubChildren_cons_of d589_ok d570_l5_ok
private def d590 : DesubTree := (DG 3 1)
private theorem d590_ok : checkDesubTree certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 3) d590 = true := rfl
private def d570_l3 : List DesubTree := d590 :: d570_l4
private theorem d570_l3_ok : checkDesubChildren certSigmaS10Tbl st_3526 (A0.setS 0 0) 2 F 3 d570_l3 = true := checkDesubChildren_cons_of d590_ok d570_l4_ok
private def d591 : DesubTree := (DG 3 1)
private theorem d591_ok : checkDesubTree certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 2) d591 = true := rfl
private def d570_l2 : List DesubTree := d591 :: d570_l3
private theorem d570_l2_ok : checkDesubChildren certSigmaS10Tbl st_3526 (A0.setS 0 0) 2 F 2 d570_l2 = true := checkDesubChildren_cons_of d591_ok d570_l3_ok
private def d592 : DesubTree := (DG 3 1)
private theorem d592_ok : checkDesubTree certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 1) d592 = true := rfl
private def d570_l1 : List DesubTree := d592 :: d570_l2
private theorem d570_l1_ok : checkDesubChildren certSigmaS10Tbl st_3526 (A0.setS 0 0) 2 F 1 d570_l1 = true := checkDesubChildren_cons_of d592_ok d570_l2_ok
private def d593 : DesubTree := (DG 3 1)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl st_3526 ((A0.setS 0 0).setP 2 0) d593 = true := rfl
private def d570_l0 : List DesubTree := d593 :: d570_l1
private theorem d570_l0_ok : checkDesubChildren certSigmaS10Tbl st_3526 (A0.setS 0 0) 2 F 0 d570_l0 = true := checkDesubChildren_cons_of d593_ok d570_l1_ok
private def d570 : DesubTree := BP 2 d570_l0
private theorem d570_ok : checkDesubTree certSigmaS10Tbl st_3526 (A0.setS 0 0) d570 = true := checkDesubTree_branchP_of rfl d570_l0_ok
private def d569_l0 : List DesubTree := d570 :: d569_tl
private theorem d569_l0_ok : checkDesubChildren certSigmaS10Tbl st_3526 A0 0 T 0 d569_l0 = true := checkDesubChildren_cons_of d570_ok d569_tl_ok
private def d569 : DesubTree := BS 0 d569_l0
private theorem d569_ok : checkDesubTree certSigmaS10Tbl st_3526 A0 d569 = true := checkDesubTree_branchS_of rfl d569_l0_ok
private theorem st_3526_ok : ∃ st mv, certSigmaS10Tbl.get 3526 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3526) (mv := MD d569) rfl (checkSigmaMove_desub_of rfl d569_ok)

private def st_3527 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T])] 7)
private def d594_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d594_tl_ok : checkDesubChildren certSigmaS10Tbl st_3527 A0 0 F 3 d594_tl = true := rfl
private def d595_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d595_tl_ok : checkDesubChildren certSigmaS10Tbl st_3527 (A0.setP 0 2) 2 T 8 d595_tl = true := rfl
private def d596_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d596_tl_ok : checkDesubChildren certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 7) 1 F 3 d596_tl = true := rfl
private def d597_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 691 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d597_tl_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 5 d597_tl = true := rfl
private def d598 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d598_ok : checkDesubTree certSigmaS10Tbl st_3527 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 4) d598 = true := rfl
private def d597_l4 : List DesubTree := d598 :: d597_tl
private theorem d597_l4_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 4 d597_l4 = true := checkDesubChildren_cons_of d598_ok d597_tl_ok
private def d599 : DesubTree := (DL 0)
private theorem d599_ok : checkDesubTree certSigmaS10Tbl st_3527 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 3) d599 = true := rfl
private def d597_l3 : List DesubTree := d599 :: d597_l4
private theorem d597_l3_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 3 d597_l3 = true := checkDesubChildren_cons_of d599_ok d597_l4_ok
private def d600 : DesubTree := (DL 0)
private theorem d600_ok : checkDesubTree certSigmaS10Tbl st_3527 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 2) d600 = true := rfl
private def d597_l2 : List DesubTree := d600 :: d597_l3
private theorem d597_l2_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 2 d597_l2 = true := checkDesubChildren_cons_of d600_ok d597_l3_ok
private def d601 : DesubTree := (DL 0)
private theorem d601_ok : checkDesubTree certSigmaS10Tbl st_3527 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 1) d601 = true := rfl
private def d597_l1 : List DesubTree := d601 :: d597_l2
private theorem d597_l1_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 1 d597_l1 = true := checkDesubChildren_cons_of d601_ok d597_l2_ok
private def d602 : DesubTree := (DG 1 0)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl st_3527 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 0) d602 = true := rfl
private def d597_l0 : List DesubTree := d602 :: d597_l1
private theorem d597_l0_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 0 d597_l0 = true := checkDesubChildren_cons_of d602_ok d597_l1_ok
private def d597 : DesubTree := BS 0 d597_l0
private theorem d597_ok : checkDesubTree certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 7).setP 1 2) d597 = true := checkDesubTree_branchS_of rfl d597_l0_ok
private def d596_l2 : List DesubTree := d597 :: d596_tl
private theorem d596_l2_ok : checkDesubChildren certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 7) 1 F 2 d596_l2 = true := checkDesubChildren_cons_of d597_ok d596_tl_ok
private def d603 : DesubTree := (DR 4)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 7).setP 1 1) d603 = true := rfl
private def d596_l1 : List DesubTree := d603 :: d596_l2
private theorem d596_l1_ok : checkDesubChildren certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 7) 1 F 1 d596_l1 = true := checkDesubChildren_cons_of d603_ok d596_l2_ok
private def d604 : DesubTree := (DR 4)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 7).setP 1 0) d604 = true := rfl
private def d596_l0 : List DesubTree := d604 :: d596_l1
private theorem d596_l0_ok : checkDesubChildren certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 7) 1 F 0 d596_l0 = true := checkDesubChildren_cons_of d604_ok d596_l1_ok
private def d596 : DesubTree := BP 1 d596_l0
private theorem d596_ok : checkDesubTree certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 7) d596 = true := checkDesubTree_branchP_of rfl d596_l0_ok
private def d595_l7 : List DesubTree := d596 :: d595_tl
private theorem d595_l7_ok : checkDesubChildren certSigmaS10Tbl st_3527 (A0.setP 0 2) 2 T 7 d595_l7 = true := checkDesubChildren_cons_of d596_ok d595_tl_ok
private def d605 : DesubTree := (DG 3 0)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 6) d605 = true := rfl
private def d595_l6 : List DesubTree := d605 :: d595_l7
private theorem d595_l6_ok : checkDesubChildren certSigmaS10Tbl st_3527 (A0.setP 0 2) 2 T 6 d595_l6 = true := checkDesubChildren_cons_of d605_ok d595_l7_ok
private def d606 : DesubTree := (DG 3 0)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 5) d606 = true := rfl
private def d595_l5 : List DesubTree := d606 :: d595_l6
private theorem d595_l5_ok : checkDesubChildren certSigmaS10Tbl st_3527 (A0.setP 0 2) 2 T 5 d595_l5 = true := checkDesubChildren_cons_of d606_ok d595_l6_ok
private def d607_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d607_tl_ok : checkDesubChildren certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 4) 1 F 3 d607_tl = true := rfl
private def d608_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 690 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 692 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d608_tl_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 5 d608_tl = true := rfl
private def d609 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 688 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d609_ok : checkDesubTree certSigmaS10Tbl st_3527 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 4) d609 = true := rfl
private def d608_l4 : List DesubTree := d609 :: d608_tl
private theorem d608_l4_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 4 d608_l4 = true := checkDesubChildren_cons_of d609_ok d608_tl_ok
private def d610 : DesubTree := (DL 0)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl st_3527 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 3) d610 = true := rfl
private def d608_l3 : List DesubTree := d610 :: d608_l4
private theorem d608_l3_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 3 d608_l3 = true := checkDesubChildren_cons_of d610_ok d608_l4_ok
private def d611 : DesubTree := (DL 0)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl st_3527 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 2) d611 = true := rfl
private def d608_l2 : List DesubTree := d611 :: d608_l3
private theorem d608_l2_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 2 d608_l2 = true := checkDesubChildren_cons_of d611_ok d608_l3_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl st_3527 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 1) d612 = true := rfl
private def d608_l1 : List DesubTree := d612 :: d608_l2
private theorem d608_l1_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 1 d608_l1 = true := checkDesubChildren_cons_of d612_ok d608_l2_ok
private def d613 : DesubTree := (DG 1 0)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl st_3527 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 0) d613 = true := rfl
private def d608_l0 : List DesubTree := d613 :: d608_l1
private theorem d608_l0_ok : checkDesubChildren certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 0 d608_l0 = true := checkDesubChildren_cons_of d613_ok d608_l1_ok
private def d608 : DesubTree := BS 0 d608_l0
private theorem d608_ok : checkDesubTree certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 4).setP 1 2) d608 = true := checkDesubTree_branchS_of rfl d608_l0_ok
private def d607_l2 : List DesubTree := d608 :: d607_tl
private theorem d607_l2_ok : checkDesubChildren certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 4) 1 F 2 d607_l2 = true := checkDesubChildren_cons_of d608_ok d607_tl_ok
private def d614 : DesubTree := (DR 4)
private theorem d614_ok : checkDesubTree certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 4).setP 1 1) d614 = true := rfl
private def d607_l1 : List DesubTree := d614 :: d607_l2
private theorem d607_l1_ok : checkDesubChildren certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 4) 1 F 1 d607_l1 = true := checkDesubChildren_cons_of d614_ok d607_l2_ok
private def d615 : DesubTree := (DR 4)
private theorem d615_ok : checkDesubTree certSigmaS10Tbl st_3527 (((A0.setP 0 2).setS 2 4).setP 1 0) d615 = true := rfl
private def d607_l0 : List DesubTree := d615 :: d607_l1
private theorem d607_l0_ok : checkDesubChildren certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 4) 1 F 0 d607_l0 = true := checkDesubChildren_cons_of d615_ok d607_l1_ok
private def d607 : DesubTree := BP 1 d607_l0
private theorem d607_ok : checkDesubTree certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 4) d607 = true := checkDesubTree_branchP_of rfl d607_l0_ok
private def d595_l4 : List DesubTree := d607 :: d595_l5
private theorem d595_l4_ok : checkDesubChildren certSigmaS10Tbl st_3527 (A0.setP 0 2) 2 T 4 d595_l4 = true := checkDesubChildren_cons_of d607_ok d595_l5_ok
private def d616 : DesubTree := (DG 3 0)
private theorem d616_ok : checkDesubTree certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 3) d616 = true := rfl
private def d595_l3 : List DesubTree := d616 :: d595_l4
private theorem d595_l3_ok : checkDesubChildren certSigmaS10Tbl st_3527 (A0.setP 0 2) 2 T 3 d595_l3 = true := checkDesubChildren_cons_of d616_ok d595_l4_ok
private def d617 : DesubTree := (DG 3 0)
private theorem d617_ok : checkDesubTree certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 2) d617 = true := rfl
private def d595_l2 : List DesubTree := d617 :: d595_l3
private theorem d595_l2_ok : checkDesubChildren certSigmaS10Tbl st_3527 (A0.setP 0 2) 2 T 2 d595_l2 = true := checkDesubChildren_cons_of d617_ok d595_l3_ok
private def d618 : DesubTree := (DG 3 0)
private theorem d618_ok : checkDesubTree certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 1) d618 = true := rfl
private def d595_l1 : List DesubTree := d618 :: d595_l2
private theorem d595_l1_ok : checkDesubChildren certSigmaS10Tbl st_3527 (A0.setP 0 2) 2 T 1 d595_l1 = true := checkDesubChildren_cons_of d618_ok d595_l2_ok
private def d619 : DesubTree := (DG 3 0)
private theorem d619_ok : checkDesubTree certSigmaS10Tbl st_3527 ((A0.setP 0 2).setS 2 0) d619 = true := rfl
private def d595_l0 : List DesubTree := d619 :: d595_l1
private theorem d595_l0_ok : checkDesubChildren certSigmaS10Tbl st_3527 (A0.setP 0 2) 2 T 0 d595_l0 = true := checkDesubChildren_cons_of d619_ok d595_l1_ok
private def d595 : DesubTree := BS 2 d595_l0
private theorem d595_ok : checkDesubTree certSigmaS10Tbl st_3527 (A0.setP 0 2) d595 = true := checkDesubTree_branchS_of rfl d595_l0_ok
private def d594_l2 : List DesubTree := d595 :: d594_tl
private theorem d594_l2_ok : checkDesubChildren certSigmaS10Tbl st_3527 A0 0 F 2 d594_l2 = true := checkDesubChildren_cons_of d595_ok d594_tl_ok
private def d620 : DesubTree := (DR 0)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl st_3527 (A0.setP 0 1) d620 = true := rfl
private def d594_l1 : List DesubTree := d620 :: d594_l2
private theorem d594_l1_ok : checkDesubChildren certSigmaS10Tbl st_3527 A0 0 F 1 d594_l1 = true := checkDesubChildren_cons_of d620_ok d594_l2_ok
private def d621 : DesubTree := (DR 0)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl st_3527 (A0.setP 0 0) d621 = true := rfl
private def d594_l0 : List DesubTree := d621 :: d594_l1
private theorem d594_l0_ok : checkDesubChildren certSigmaS10Tbl st_3527 A0 0 F 0 d594_l0 = true := checkDesubChildren_cons_of d621_ok d594_l1_ok
private def d594 : DesubTree := BP 0 d594_l0
private theorem d594_ok : checkDesubTree certSigmaS10Tbl st_3527 A0 d594 = true := checkDesubTree_branchP_of rfl d594_l0_ok
private theorem st_3527_ok : ∃ st mv, certSigmaS10Tbl.get 3527 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3527) (mv := MD d594) rfl (checkSigmaMove_desub_of rfl d594_ok)

private def st_3528 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d622_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d622_tl_ok : checkDesubChildren certSigmaS10Tbl st_3528 A0 0 F 3 d622_tl = true := rfl
private def d623_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d623_tl_ok : checkDesubChildren certSigmaS10Tbl st_3528 (A0.setP 0 2) 1 T 5 d623_tl = true := rfl
private def d624 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d624_ok : checkDesubTree certSigmaS10Tbl st_3528 ((A0.setP 0 2).setS 1 4) d624 = true := rfl
private def d623_l4 : List DesubTree := d624 :: d623_tl
private theorem d623_l4_ok : checkDesubChildren certSigmaS10Tbl st_3528 (A0.setP 0 2) 1 T 4 d623_l4 = true := checkDesubChildren_cons_of d624_ok d623_tl_ok
private def d625 : DesubTree := (DG 3 0)
private theorem d625_ok : checkDesubTree certSigmaS10Tbl st_3528 ((A0.setP 0 2).setS 1 3) d625 = true := rfl
private def d623_l3 : List DesubTree := d625 :: d623_l4
private theorem d623_l3_ok : checkDesubChildren certSigmaS10Tbl st_3528 (A0.setP 0 2) 1 T 3 d623_l3 = true := checkDesubChildren_cons_of d625_ok d623_l4_ok
private def d626 : DesubTree := (DG 3 0)
private theorem d626_ok : checkDesubTree certSigmaS10Tbl st_3528 ((A0.setP 0 2).setS 1 2) d626 = true := rfl
private def d623_l2 : List DesubTree := d626 :: d623_l3
private theorem d623_l2_ok : checkDesubChildren certSigmaS10Tbl st_3528 (A0.setP 0 2) 1 T 2 d623_l2 = true := checkDesubChildren_cons_of d626_ok d623_l3_ok
private def d627 : DesubTree := (DG 3 0)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl st_3528 ((A0.setP 0 2).setS 1 1) d627 = true := rfl
private def d623_l1 : List DesubTree := d627 :: d623_l2
private theorem d623_l1_ok : checkDesubChildren certSigmaS10Tbl st_3528 (A0.setP 0 2) 1 T 1 d623_l1 = true := checkDesubChildren_cons_of d627_ok d623_l2_ok
private def d628 : DesubTree := (DG 3 0)
private theorem d628_ok : checkDesubTree certSigmaS10Tbl st_3528 ((A0.setP 0 2).setS 1 0) d628 = true := rfl
private def d623_l0 : List DesubTree := d628 :: d623_l1
private theorem d623_l0_ok : checkDesubChildren certSigmaS10Tbl st_3528 (A0.setP 0 2) 1 T 0 d623_l0 = true := checkDesubChildren_cons_of d628_ok d623_l1_ok
private def d623 : DesubTree := BS 1 d623_l0
private theorem d623_ok : checkDesubTree certSigmaS10Tbl st_3528 (A0.setP 0 2) d623 = true := checkDesubTree_branchS_of rfl d623_l0_ok
private def d622_l2 : List DesubTree := d623 :: d622_tl
private theorem d622_l2_ok : checkDesubChildren certSigmaS10Tbl st_3528 A0 0 F 2 d622_l2 = true := checkDesubChildren_cons_of d623_ok d622_tl_ok
private def d629 : DesubTree := (DR 0)
private theorem d629_ok : checkDesubTree certSigmaS10Tbl st_3528 (A0.setP 0 1) d629 = true := rfl
private def d622_l1 : List DesubTree := d629 :: d622_l2
private theorem d622_l1_ok : checkDesubChildren certSigmaS10Tbl st_3528 A0 0 F 1 d622_l1 = true := checkDesubChildren_cons_of d629_ok d622_l2_ok
private def d630 : DesubTree := (DR 0)
private theorem d630_ok : checkDesubTree certSigmaS10Tbl st_3528 (A0.setP 0 0) d630 = true := rfl
private def d622_l0 : List DesubTree := d630 :: d622_l1
private theorem d622_l0_ok : checkDesubChildren certSigmaS10Tbl st_3528 A0 0 F 0 d622_l0 = true := checkDesubChildren_cons_of d630_ok d622_l1_ok
private def d622 : DesubTree := BP 0 d622_l0
private theorem d622_ok : checkDesubTree certSigmaS10Tbl st_3528 A0 d622 = true := checkDesubTree_branchP_of rfl d622_l0_ok
private theorem st_3528_ok : ∃ st mv, certSigmaS10Tbl.get 3528 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3528) (mv := MD d622) rfl (checkSigmaMove_desub_of rfl d622_ok)

private def st_3529 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d631_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d631_tl_ok : checkDesubChildren certSigmaS10Tbl st_3529 A0 0 F 3 d631_tl = true := rfl
private def d632_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 3631 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1323 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d632_tl_ok : checkDesubChildren certSigmaS10Tbl st_3529 (A0.setP 0 2) 1 T 5 d632_tl = true := rfl
private def d633 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 3630 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 1320 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d633_ok : checkDesubTree certSigmaS10Tbl st_3529 ((A0.setP 0 2).setS 1 4) d633 = true := rfl
private def d632_l4 : List DesubTree := d633 :: d632_tl
private theorem d632_l4_ok : checkDesubChildren certSigmaS10Tbl st_3529 (A0.setP 0 2) 1 T 4 d632_l4 = true := checkDesubChildren_cons_of d633_ok d632_tl_ok
private def d634 : DesubTree := (DG 3 0)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl st_3529 ((A0.setP 0 2).setS 1 3) d634 = true := rfl
private def d632_l3 : List DesubTree := d634 :: d632_l4
private theorem d632_l3_ok : checkDesubChildren certSigmaS10Tbl st_3529 (A0.setP 0 2) 1 T 3 d632_l3 = true := checkDesubChildren_cons_of d634_ok d632_l4_ok
private def d635 : DesubTree := (DG 3 0)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl st_3529 ((A0.setP 0 2).setS 1 2) d635 = true := rfl
private def d632_l2 : List DesubTree := d635 :: d632_l3
private theorem d632_l2_ok : checkDesubChildren certSigmaS10Tbl st_3529 (A0.setP 0 2) 1 T 2 d632_l2 = true := checkDesubChildren_cons_of d635_ok d632_l3_ok
private def d636 : DesubTree := (DG 3 0)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl st_3529 ((A0.setP 0 2).setS 1 1) d636 = true := rfl
private def d632_l1 : List DesubTree := d636 :: d632_l2
private theorem d632_l1_ok : checkDesubChildren certSigmaS10Tbl st_3529 (A0.setP 0 2) 1 T 1 d632_l1 = true := checkDesubChildren_cons_of d636_ok d632_l2_ok
private def d637 : DesubTree := (DG 3 0)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl st_3529 ((A0.setP 0 2).setS 1 0) d637 = true := rfl
private def d632_l0 : List DesubTree := d637 :: d632_l1
private theorem d632_l0_ok : checkDesubChildren certSigmaS10Tbl st_3529 (A0.setP 0 2) 1 T 0 d632_l0 = true := checkDesubChildren_cons_of d637_ok d632_l1_ok
private def d632 : DesubTree := BS 1 d632_l0
private theorem d632_ok : checkDesubTree certSigmaS10Tbl st_3529 (A0.setP 0 2) d632 = true := checkDesubTree_branchS_of rfl d632_l0_ok
private def d631_l2 : List DesubTree := d632 :: d631_tl
private theorem d631_l2_ok : checkDesubChildren certSigmaS10Tbl st_3529 A0 0 F 2 d631_l2 = true := checkDesubChildren_cons_of d632_ok d631_tl_ok
private def d638 : DesubTree := (DR 0)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl st_3529 (A0.setP 0 1) d638 = true := rfl
private def d631_l1 : List DesubTree := d638 :: d631_l2
private theorem d631_l1_ok : checkDesubChildren certSigmaS10Tbl st_3529 A0 0 F 1 d631_l1 = true := checkDesubChildren_cons_of d638_ok d631_l2_ok
private def d639 : DesubTree := (DR 0)
private theorem d639_ok : checkDesubTree certSigmaS10Tbl st_3529 (A0.setP 0 0) d639 = true := rfl
private def d631_l0 : List DesubTree := d639 :: d631_l1
private theorem d631_l0_ok : checkDesubChildren certSigmaS10Tbl st_3529 A0 0 F 0 d631_l0 = true := checkDesubChildren_cons_of d639_ok d631_l1_ok
private def d631 : DesubTree := BP 0 d631_l0
private theorem d631_ok : checkDesubTree certSigmaS10Tbl st_3529 A0 d631 = true := checkDesubTree_branchP_of rfl d631_l0_ok
private theorem st_3529_ok : ∃ st mv, certSigmaS10Tbl.get 3529 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3529) (mv := MD d631) rfl (checkSigmaMove_desub_of rfl d631_ok)

private def st_3530 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d640_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d640_tl_ok : checkDesubChildren certSigmaS10Tbl st_3530 A0 0 F 3 d640_tl = true := rfl
private def d641_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 3638 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3640 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d641_tl_ok : checkDesubChildren certSigmaS10Tbl st_3530 (A0.setP 0 2) 1 T 5 d641_tl = true := rfl
private def d642 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 3637 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 3639 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d642_ok : checkDesubTree certSigmaS10Tbl st_3530 ((A0.setP 0 2).setS 1 4) d642 = true := rfl
private def d641_l4 : List DesubTree := d642 :: d641_tl
private theorem d641_l4_ok : checkDesubChildren certSigmaS10Tbl st_3530 (A0.setP 0 2) 1 T 4 d641_l4 = true := checkDesubChildren_cons_of d642_ok d641_tl_ok
private def d643 : DesubTree := (DG 3 0)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl st_3530 ((A0.setP 0 2).setS 1 3) d643 = true := rfl
private def d641_l3 : List DesubTree := d643 :: d641_l4
private theorem d641_l3_ok : checkDesubChildren certSigmaS10Tbl st_3530 (A0.setP 0 2) 1 T 3 d641_l3 = true := checkDesubChildren_cons_of d643_ok d641_l4_ok
private def d644 : DesubTree := (DG 3 0)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl st_3530 ((A0.setP 0 2).setS 1 2) d644 = true := rfl
private def d641_l2 : List DesubTree := d644 :: d641_l3
private theorem d641_l2_ok : checkDesubChildren certSigmaS10Tbl st_3530 (A0.setP 0 2) 1 T 2 d641_l2 = true := checkDesubChildren_cons_of d644_ok d641_l3_ok
private def d645 : DesubTree := (DG 3 0)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl st_3530 ((A0.setP 0 2).setS 1 1) d645 = true := rfl
private def d641_l1 : List DesubTree := d645 :: d641_l2
private theorem d641_l1_ok : checkDesubChildren certSigmaS10Tbl st_3530 (A0.setP 0 2) 1 T 1 d641_l1 = true := checkDesubChildren_cons_of d645_ok d641_l2_ok
private def d646 : DesubTree := (DG 3 0)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl st_3530 ((A0.setP 0 2).setS 1 0) d646 = true := rfl
private def d641_l0 : List DesubTree := d646 :: d641_l1
private theorem d641_l0_ok : checkDesubChildren certSigmaS10Tbl st_3530 (A0.setP 0 2) 1 T 0 d641_l0 = true := checkDesubChildren_cons_of d646_ok d641_l1_ok
private def d641 : DesubTree := BS 1 d641_l0
private theorem d641_ok : checkDesubTree certSigmaS10Tbl st_3530 (A0.setP 0 2) d641 = true := checkDesubTree_branchS_of rfl d641_l0_ok
private def d640_l2 : List DesubTree := d641 :: d640_tl
private theorem d640_l2_ok : checkDesubChildren certSigmaS10Tbl st_3530 A0 0 F 2 d640_l2 = true := checkDesubChildren_cons_of d641_ok d640_tl_ok
private def d647 : DesubTree := (DR 0)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl st_3530 (A0.setP 0 1) d647 = true := rfl
private def d640_l1 : List DesubTree := d647 :: d640_l2
private theorem d640_l1_ok : checkDesubChildren certSigmaS10Tbl st_3530 A0 0 F 1 d640_l1 = true := checkDesubChildren_cons_of d647_ok d640_l2_ok
private def d648 : DesubTree := (DR 0)
private theorem d648_ok : checkDesubTree certSigmaS10Tbl st_3530 (A0.setP 0 0) d648 = true := rfl
private def d640_l0 : List DesubTree := d648 :: d640_l1
private theorem d640_l0_ok : checkDesubChildren certSigmaS10Tbl st_3530 A0 0 F 0 d640_l0 = true := checkDesubChildren_cons_of d648_ok d640_l1_ok
private def d640 : DesubTree := BP 0 d640_l0
private theorem d640_ok : checkDesubTree certSigmaS10Tbl st_3530 A0 d640 = true := checkDesubTree_branchP_of rfl d640_l0_ok
private theorem st_3530_ok : ∃ st mv, certSigmaS10Tbl.get 3530 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3530) (mv := MD d640) rfl (checkSigmaMove_desub_of rfl d640_ok)

private def st_3531 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T])] 7)
private def d649_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d649_tl_ok : checkDesubChildren certSigmaS10Tbl st_3531 A0 0 T 8 d649_tl = true := rfl
private def d650_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d650_tl_ok : checkDesubChildren certSigmaS10Tbl st_3531 (A0.setS 0 7) 2 F 3 d650_tl = true := rfl
private def d651_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 9 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DN (SW 698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]
private theorem d651_tl_ok : checkDesubChildren certSigmaS10Tbl st_3531 ((A0.setS 0 7).setP 2 2) 1 T 0 d651_tl = true := rfl
private def d651 : DesubTree := BS 1 d651_tl
private theorem d651_ok : checkDesubTree certSigmaS10Tbl st_3531 ((A0.setS 0 7).setP 2 2) d651 = true := checkDesubTree_branchS_of rfl d651_tl_ok
private def d650_l2 : List DesubTree := d651 :: d650_tl
private theorem d650_l2_ok : checkDesubChildren certSigmaS10Tbl st_3531 (A0.setS 0 7) 2 F 2 d650_l2 = true := checkDesubChildren_cons_of d651_ok d650_tl_ok
private def d652 : DesubTree := (DG 3 1)
private theorem d652_ok : checkDesubTree certSigmaS10Tbl st_3531 ((A0.setS 0 7).setP 2 1) d652 = true := rfl
private def d650_l1 : List DesubTree := d652 :: d650_l2
private theorem d650_l1_ok : checkDesubChildren certSigmaS10Tbl st_3531 (A0.setS 0 7) 2 F 1 d650_l1 = true := checkDesubChildren_cons_of d652_ok d650_l2_ok
private def d653 : DesubTree := (DG 3 1)
private theorem d653_ok : checkDesubTree certSigmaS10Tbl st_3531 ((A0.setS 0 7).setP 2 0) d653 = true := rfl
private def d650_l0 : List DesubTree := d653 :: d650_l1
private theorem d650_l0_ok : checkDesubChildren certSigmaS10Tbl st_3531 (A0.setS 0 7) 2 F 0 d650_l0 = true := checkDesubChildren_cons_of d653_ok d650_l1_ok
private def d650 : DesubTree := BP 2 d650_l0
private theorem d650_ok : checkDesubTree certSigmaS10Tbl st_3531 (A0.setS 0 7) d650 = true := checkDesubTree_branchP_of rfl d650_l0_ok
private def d649_l7 : List DesubTree := d650 :: d649_tl
private theorem d649_l7_ok : checkDesubChildren certSigmaS10Tbl st_3531 A0 0 T 7 d649_l7 = true := checkDesubChildren_cons_of d650_ok d649_tl_ok
private def d654 : DesubTree := (DL 0)
private theorem d654_ok : checkDesubTree certSigmaS10Tbl st_3531 (A0.setS 0 6) d654 = true := rfl
private def d649_l6 : List DesubTree := d654 :: d649_l7
private theorem d649_l6_ok : checkDesubChildren certSigmaS10Tbl st_3531 A0 0 T 6 d649_l6 = true := checkDesubChildren_cons_of d654_ok d649_l7_ok
private def d655 : DesubTree := (DL 0)
private theorem d655_ok : checkDesubTree certSigmaS10Tbl st_3531 (A0.setS 0 5) d655 = true := rfl
private def d649_l5 : List DesubTree := d655 :: d649_l6
private theorem d649_l5_ok : checkDesubChildren certSigmaS10Tbl st_3531 A0 0 T 5 d649_l5 = true := checkDesubChildren_cons_of d655_ok d649_l6_ok
private def d656 : DesubTree := (DL 0)
private theorem d656_ok : checkDesubTree certSigmaS10Tbl st_3531 (A0.setS 0 4) d656 = true := rfl
private def d649_l4 : List DesubTree := d656 :: d649_l5
private theorem d649_l4_ok : checkDesubChildren certSigmaS10Tbl st_3531 A0 0 T 4 d649_l4 = true := checkDesubChildren_cons_of d656_ok d649_l5_ok
private def d657 : DesubTree := (DL 0)
private theorem d657_ok : checkDesubTree certSigmaS10Tbl st_3531 (A0.setS 0 3) d657 = true := rfl
private def d649_l3 : List DesubTree := d657 :: d649_l4
private theorem d649_l3_ok : checkDesubChildren certSigmaS10Tbl st_3531 A0 0 T 3 d649_l3 = true := checkDesubChildren_cons_of d657_ok d649_l4_ok
private def d658 : DesubTree := (DL 0)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl st_3531 (A0.setS 0 2) d658 = true := rfl
private def d649_l2 : List DesubTree := d658 :: d649_l3
private theorem d649_l2_ok : checkDesubChildren certSigmaS10Tbl st_3531 A0 0 T 2 d649_l2 = true := checkDesubChildren_cons_of d658_ok d649_l3_ok
private def d659 : DesubTree := (DL 0)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl st_3531 (A0.setS 0 1) d659 = true := rfl
private def d649_l1 : List DesubTree := d659 :: d649_l2
private theorem d649_l1_ok : checkDesubChildren certSigmaS10Tbl st_3531 A0 0 T 1 d649_l1 = true := checkDesubChildren_cons_of d659_ok d649_l2_ok
private def d660 : DesubTree := (DL 0)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl st_3531 (A0.setS 0 0) d660 = true := rfl
private def d649_l0 : List DesubTree := d660 :: d649_l1
private theorem d649_l0_ok : checkDesubChildren certSigmaS10Tbl st_3531 A0 0 T 0 d649_l0 = true := checkDesubChildren_cons_of d660_ok d649_l1_ok
private def d649 : DesubTree := BS 0 d649_l0
private theorem d649_ok : checkDesubTree certSigmaS10Tbl st_3531 A0 d649 = true := checkDesubTree_branchS_of rfl d649_l0_ok
private theorem st_3531_ok : ∃ st mv, certSigmaS10Tbl.get 3531 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3531) (mv := MD d649) rfl (checkSigmaMove_desub_of rfl d649_ok)

private def st_3532 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T])] 3)
private def d661_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DG 3 0),(DN (SW 699 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d661_tl_ok : checkDesubChildren certSigmaS10Tbl st_3532 A0 0 T 0 d661_tl = true := rfl
private def d661 : DesubTree := BS 0 d661_tl
private theorem d661_ok : checkDesubTree certSigmaS10Tbl st_3532 A0 d661 = true := checkDesubTree_branchS_of rfl d661_tl_ok
private theorem st_3532_ok : ∃ st mv, certSigmaS10Tbl.get 3532 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3532) (mv := MD d661) rfl (checkSigmaMove_desub_of rfl d661_ok)

private def st_3533 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 7)
private def d662_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d662_tl_ok : checkDesubChildren certSigmaS10Tbl st_3533 A0 0 F 3 d662_tl = true := rfl
private def d663_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d663_tl_ok : checkDesubChildren certSigmaS10Tbl st_3533 (A0.setP 0 2) 2 T 8 d663_tl = true := rfl
private def d664_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d664_tl_ok : checkDesubChildren certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 7) 1 F 3 d664_tl = true := rfl
private def d665_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3627 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 3629 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d665_tl_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 5 d665_tl = true := rfl
private def d666 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3623 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 3625 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d666_ok : checkDesubTree certSigmaS10Tbl st_3533 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 4) d666 = true := rfl
private def d665_l4 : List DesubTree := d666 :: d665_tl
private theorem d665_l4_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 4 d665_l4 = true := checkDesubChildren_cons_of d666_ok d665_tl_ok
private def d667 : DesubTree := (DL 0)
private theorem d667_ok : checkDesubTree certSigmaS10Tbl st_3533 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 3) d667 = true := rfl
private def d665_l3 : List DesubTree := d667 :: d665_l4
private theorem d665_l3_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 3 d665_l3 = true := checkDesubChildren_cons_of d667_ok d665_l4_ok
private def d668 : DesubTree := (DL 0)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl st_3533 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 2) d668 = true := rfl
private def d665_l2 : List DesubTree := d668 :: d665_l3
private theorem d665_l2_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 2 d665_l2 = true := checkDesubChildren_cons_of d668_ok d665_l3_ok
private def d669 : DesubTree := (DL 0)
private theorem d669_ok : checkDesubTree certSigmaS10Tbl st_3533 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 1) d669 = true := rfl
private def d665_l1 : List DesubTree := d669 :: d665_l2
private theorem d665_l1_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 1 d665_l1 = true := checkDesubChildren_cons_of d669_ok d665_l2_ok
private def d670 : DesubTree := (DL 0)
private theorem d670_ok : checkDesubTree certSigmaS10Tbl st_3533 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 0) d670 = true := rfl
private def d665_l0 : List DesubTree := d670 :: d665_l1
private theorem d665_l0_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 0 d665_l0 = true := checkDesubChildren_cons_of d670_ok d665_l1_ok
private def d665 : DesubTree := BS 0 d665_l0
private theorem d665_ok : checkDesubTree certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 7).setP 1 2) d665 = true := checkDesubTree_branchS_of rfl d665_l0_ok
private def d664_l2 : List DesubTree := d665 :: d664_tl
private theorem d664_l2_ok : checkDesubChildren certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 7) 1 F 2 d664_l2 = true := checkDesubChildren_cons_of d665_ok d664_tl_ok
private def d671 : DesubTree := (DR 4)
private theorem d671_ok : checkDesubTree certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 7).setP 1 1) d671 = true := rfl
private def d664_l1 : List DesubTree := d671 :: d664_l2
private theorem d664_l1_ok : checkDesubChildren certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 7) 1 F 1 d664_l1 = true := checkDesubChildren_cons_of d671_ok d664_l2_ok
private def d672 : DesubTree := (DR 4)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 7).setP 1 0) d672 = true := rfl
private def d664_l0 : List DesubTree := d672 :: d664_l1
private theorem d664_l0_ok : checkDesubChildren certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 7) 1 F 0 d664_l0 = true := checkDesubChildren_cons_of d672_ok d664_l1_ok
private def d664 : DesubTree := BP 1 d664_l0
private theorem d664_ok : checkDesubTree certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 7) d664 = true := checkDesubTree_branchP_of rfl d664_l0_ok
private def d663_l7 : List DesubTree := d664 :: d663_tl
private theorem d663_l7_ok : checkDesubChildren certSigmaS10Tbl st_3533 (A0.setP 0 2) 2 T 7 d663_l7 = true := checkDesubChildren_cons_of d664_ok d663_tl_ok
private def d673 : DesubTree := (DG 3 0)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 6) d673 = true := rfl
private def d663_l6 : List DesubTree := d673 :: d663_l7
private theorem d663_l6_ok : checkDesubChildren certSigmaS10Tbl st_3533 (A0.setP 0 2) 2 T 6 d663_l6 = true := checkDesubChildren_cons_of d673_ok d663_l7_ok
private def d674 : DesubTree := (DG 3 0)
private theorem d674_ok : checkDesubTree certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 5) d674 = true := rfl
private def d663_l5 : List DesubTree := d674 :: d663_l6
private theorem d663_l5_ok : checkDesubChildren certSigmaS10Tbl st_3533 (A0.setP 0 2) 2 T 5 d663_l5 = true := checkDesubChildren_cons_of d674_ok d663_l6_ok
private def d675_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d675_tl_ok : checkDesubChildren certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 4) 1 F 3 d675_tl = true := rfl
private def d676_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3626 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 3628 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d676_tl_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 5 d676_tl = true := rfl
private def d677 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3622 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 3624 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d677_ok : checkDesubTree certSigmaS10Tbl st_3533 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 4) d677 = true := rfl
private def d676_l4 : List DesubTree := d677 :: d676_tl
private theorem d676_l4_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 4 d676_l4 = true := checkDesubChildren_cons_of d677_ok d676_tl_ok
private def d678 : DesubTree := (DL 0)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl st_3533 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 3) d678 = true := rfl
private def d676_l3 : List DesubTree := d678 :: d676_l4
private theorem d676_l3_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 3 d676_l3 = true := checkDesubChildren_cons_of d678_ok d676_l4_ok
private def d679 : DesubTree := (DL 0)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl st_3533 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 2) d679 = true := rfl
private def d676_l2 : List DesubTree := d679 :: d676_l3
private theorem d676_l2_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 2 d676_l2 = true := checkDesubChildren_cons_of d679_ok d676_l3_ok
private def d680 : DesubTree := (DL 0)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl st_3533 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 1) d680 = true := rfl
private def d676_l1 : List DesubTree := d680 :: d676_l2
private theorem d676_l1_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 1 d676_l1 = true := checkDesubChildren_cons_of d680_ok d676_l2_ok
private def d681 : DesubTree := (DL 0)
private theorem d681_ok : checkDesubTree certSigmaS10Tbl st_3533 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 0) d681 = true := rfl
private def d676_l0 : List DesubTree := d681 :: d676_l1
private theorem d676_l0_ok : checkDesubChildren certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 0 d676_l0 = true := checkDesubChildren_cons_of d681_ok d676_l1_ok
private def d676 : DesubTree := BS 0 d676_l0
private theorem d676_ok : checkDesubTree certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 4).setP 1 2) d676 = true := checkDesubTree_branchS_of rfl d676_l0_ok
private def d675_l2 : List DesubTree := d676 :: d675_tl
private theorem d675_l2_ok : checkDesubChildren certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 4) 1 F 2 d675_l2 = true := checkDesubChildren_cons_of d676_ok d675_tl_ok
private def d682 : DesubTree := (DR 4)
private theorem d682_ok : checkDesubTree certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 4).setP 1 1) d682 = true := rfl
private def d675_l1 : List DesubTree := d682 :: d675_l2
private theorem d675_l1_ok : checkDesubChildren certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 4) 1 F 1 d675_l1 = true := checkDesubChildren_cons_of d682_ok d675_l2_ok
private def d683 : DesubTree := (DR 4)
private theorem d683_ok : checkDesubTree certSigmaS10Tbl st_3533 (((A0.setP 0 2).setS 2 4).setP 1 0) d683 = true := rfl
private def d675_l0 : List DesubTree := d683 :: d675_l1
private theorem d675_l0_ok : checkDesubChildren certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 4) 1 F 0 d675_l0 = true := checkDesubChildren_cons_of d683_ok d675_l1_ok
private def d675 : DesubTree := BP 1 d675_l0
private theorem d675_ok : checkDesubTree certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 4) d675 = true := checkDesubTree_branchP_of rfl d675_l0_ok
private def d663_l4 : List DesubTree := d675 :: d663_l5
private theorem d663_l4_ok : checkDesubChildren certSigmaS10Tbl st_3533 (A0.setP 0 2) 2 T 4 d663_l4 = true := checkDesubChildren_cons_of d675_ok d663_l5_ok
private def d684 : DesubTree := (DG 3 0)
private theorem d684_ok : checkDesubTree certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 3) d684 = true := rfl
private def d663_l3 : List DesubTree := d684 :: d663_l4
private theorem d663_l3_ok : checkDesubChildren certSigmaS10Tbl st_3533 (A0.setP 0 2) 2 T 3 d663_l3 = true := checkDesubChildren_cons_of d684_ok d663_l4_ok
private def d685 : DesubTree := (DG 3 0)
private theorem d685_ok : checkDesubTree certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 2) d685 = true := rfl
private def d663_l2 : List DesubTree := d685 :: d663_l3
private theorem d663_l2_ok : checkDesubChildren certSigmaS10Tbl st_3533 (A0.setP 0 2) 2 T 2 d663_l2 = true := checkDesubChildren_cons_of d685_ok d663_l3_ok
private def d686 : DesubTree := (DG 3 0)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 1) d686 = true := rfl
private def d663_l1 : List DesubTree := d686 :: d663_l2
private theorem d663_l1_ok : checkDesubChildren certSigmaS10Tbl st_3533 (A0.setP 0 2) 2 T 1 d663_l1 = true := checkDesubChildren_cons_of d686_ok d663_l2_ok
private def d687 : DesubTree := (DG 3 0)
private theorem d687_ok : checkDesubTree certSigmaS10Tbl st_3533 ((A0.setP 0 2).setS 2 0) d687 = true := rfl
private def d663_l0 : List DesubTree := d687 :: d663_l1
private theorem d663_l0_ok : checkDesubChildren certSigmaS10Tbl st_3533 (A0.setP 0 2) 2 T 0 d663_l0 = true := checkDesubChildren_cons_of d687_ok d663_l1_ok
private def d663 : DesubTree := BS 2 d663_l0
private theorem d663_ok : checkDesubTree certSigmaS10Tbl st_3533 (A0.setP 0 2) d663 = true := checkDesubTree_branchS_of rfl d663_l0_ok
private def d662_l2 : List DesubTree := d663 :: d662_tl
private theorem d662_l2_ok : checkDesubChildren certSigmaS10Tbl st_3533 A0 0 F 2 d662_l2 = true := checkDesubChildren_cons_of d663_ok d662_tl_ok
private def d688 : DesubTree := (DR 0)
private theorem d688_ok : checkDesubTree certSigmaS10Tbl st_3533 (A0.setP 0 1) d688 = true := rfl
private def d662_l1 : List DesubTree := d688 :: d662_l2
private theorem d662_l1_ok : checkDesubChildren certSigmaS10Tbl st_3533 A0 0 F 1 d662_l1 = true := checkDesubChildren_cons_of d688_ok d662_l2_ok
private def d689 : DesubTree := (DR 0)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl st_3533 (A0.setP 0 0) d689 = true := rfl
private def d662_l0 : List DesubTree := d689 :: d662_l1
private theorem d662_l0_ok : checkDesubChildren certSigmaS10Tbl st_3533 A0 0 F 0 d662_l0 = true := checkDesubChildren_cons_of d689_ok d662_l1_ok
private def d662 : DesubTree := BP 0 d662_l0
private theorem d662_ok : checkDesubTree certSigmaS10Tbl st_3533 A0 d662 = true := checkDesubTree_branchP_of rfl d662_l0_ok
private theorem st_3533_ok : ∃ st mv, certSigmaS10Tbl.get 3533 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3533) (mv := MD d662) rfl (checkSigmaMove_desub_of rfl d662_ok)

private def st_3534 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 3)
private def d690_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d690_tl_ok : checkDesubChildren certSigmaS10Tbl st_3534 A0 0 F 3 d690_tl = true := rfl
private def d691_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3634 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 3635 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d691_tl_ok : checkDesubChildren certSigmaS10Tbl st_3534 (A0.setP 0 2) 0 T 5 d691_tl = true := rfl
private def d692 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3632 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DN (SW 3633 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d692_ok : checkDesubTree certSigmaS10Tbl st_3534 ((A0.setP 0 2).setS 0 4) d692 = true := rfl
private def d691_l4 : List DesubTree := d692 :: d691_tl
private theorem d691_l4_ok : checkDesubChildren certSigmaS10Tbl st_3534 (A0.setP 0 2) 0 T 4 d691_l4 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d693 : DesubTree := (DL 0)
private theorem d693_ok : checkDesubTree certSigmaS10Tbl st_3534 ((A0.setP 0 2).setS 0 3) d693 = true := rfl
private def d691_l3 : List DesubTree := d693 :: d691_l4
private theorem d691_l3_ok : checkDesubChildren certSigmaS10Tbl st_3534 (A0.setP 0 2) 0 T 3 d691_l3 = true := checkDesubChildren_cons_of d693_ok d691_l4_ok
private def d694 : DesubTree := (DL 0)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl st_3534 ((A0.setP 0 2).setS 0 2) d694 = true := rfl
private def d691_l2 : List DesubTree := d694 :: d691_l3
private theorem d691_l2_ok : checkDesubChildren certSigmaS10Tbl st_3534 (A0.setP 0 2) 0 T 2 d691_l2 = true := checkDesubChildren_cons_of d694_ok d691_l3_ok
private def d695 : DesubTree := (DL 0)
private theorem d695_ok : checkDesubTree certSigmaS10Tbl st_3534 ((A0.setP 0 2).setS 0 1) d695 = true := rfl
private def d691_l1 : List DesubTree := d695 :: d691_l2
private theorem d691_l1_ok : checkDesubChildren certSigmaS10Tbl st_3534 (A0.setP 0 2) 0 T 1 d691_l1 = true := checkDesubChildren_cons_of d695_ok d691_l2_ok
private def d696 : DesubTree := (DL 0)
private theorem d696_ok : checkDesubTree certSigmaS10Tbl st_3534 ((A0.setP 0 2).setS 0 0) d696 = true := rfl
private def d691_l0 : List DesubTree := d696 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS10Tbl st_3534 (A0.setP 0 2) 0 T 0 d691_l0 = true := checkDesubChildren_cons_of d696_ok d691_l1_ok
private def d691 : DesubTree := BS 0 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS10Tbl st_3534 (A0.setP 0 2) d691 = true := checkDesubTree_branchS_of rfl d691_l0_ok
private def d690_l2 : List DesubTree := d691 :: d690_tl
private theorem d690_l2_ok : checkDesubChildren certSigmaS10Tbl st_3534 A0 0 F 2 d690_l2 = true := checkDesubChildren_cons_of d691_ok d690_tl_ok
private def d697 : DesubTree := (DR 0)
private theorem d697_ok : checkDesubTree certSigmaS10Tbl st_3534 (A0.setP 0 1) d697 = true := rfl
private def d690_l1 : List DesubTree := d697 :: d690_l2
private theorem d690_l1_ok : checkDesubChildren certSigmaS10Tbl st_3534 A0 0 F 1 d690_l1 = true := checkDesubChildren_cons_of d697_ok d690_l2_ok
private def d698 : DesubTree := (DR 0)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl st_3534 (A0.setP 0 0) d698 = true := rfl
private def d690_l0 : List DesubTree := d698 :: d690_l1
private theorem d690_l0_ok : checkDesubChildren certSigmaS10Tbl st_3534 A0 0 F 0 d690_l0 = true := checkDesubChildren_cons_of d698_ok d690_l1_ok
private def d690 : DesubTree := BP 0 d690_l0
private theorem d690_ok : checkDesubTree certSigmaS10Tbl st_3534 A0 d690 = true := checkDesubTree_branchP_of rfl d690_l0_ok
private theorem st_3534_ok : ∃ st mv, certSigmaS10Tbl.get 3534 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3534) (mv := MD d690) rfl (checkSigmaMove_desub_of rfl d690_ok)

private def st_3535 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 7)
private def d699_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d699_tl_ok : checkDesubChildren certSigmaS10Tbl st_3535 A0 0 T 7 d699_tl = true := rfl
private def d700_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d700_tl_ok : checkDesubChildren certSigmaS10Tbl st_3535 (A0.setS 0 6) 2 F 5 d700_tl = true := rfl
private def d701_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 708 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d701_tl_ok : checkDesubChildren certSigmaS10Tbl st_3535 ((A0.setS 0 6).setP 2 4) 1 T 0 d701_tl = true := rfl
private def d701 : DesubTree := BS 1 d701_tl
private theorem d701_ok : checkDesubTree certSigmaS10Tbl st_3535 ((A0.setS 0 6).setP 2 4) d701 = true := checkDesubTree_branchS_of rfl d701_tl_ok
private def d700_l4 : List DesubTree := d701 :: d700_tl
private theorem d700_l4_ok : checkDesubChildren certSigmaS10Tbl st_3535 (A0.setS 0 6) 2 F 4 d700_l4 = true := checkDesubChildren_cons_of d701_ok d700_tl_ok
private def d702 : DesubTree := (DG 3 1)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl st_3535 ((A0.setS 0 6).setP 2 3) d702 = true := rfl
private def d700_l3 : List DesubTree := d702 :: d700_l4
private theorem d700_l3_ok : checkDesubChildren certSigmaS10Tbl st_3535 (A0.setS 0 6) 2 F 3 d700_l3 = true := checkDesubChildren_cons_of d702_ok d700_l4_ok
private def d703 : DesubTree := (DG 3 1)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl st_3535 ((A0.setS 0 6).setP 2 2) d703 = true := rfl
private def d700_l2 : List DesubTree := d703 :: d700_l3
private theorem d700_l2_ok : checkDesubChildren certSigmaS10Tbl st_3535 (A0.setS 0 6) 2 F 2 d700_l2 = true := checkDesubChildren_cons_of d703_ok d700_l3_ok
private def d704 : DesubTree := (DG 3 1)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl st_3535 ((A0.setS 0 6).setP 2 1) d704 = true := rfl
private def d700_l1 : List DesubTree := d704 :: d700_l2
private theorem d700_l1_ok : checkDesubChildren certSigmaS10Tbl st_3535 (A0.setS 0 6) 2 F 1 d700_l1 = true := checkDesubChildren_cons_of d704_ok d700_l2_ok
private def d705 : DesubTree := (DG 3 1)
private theorem d705_ok : checkDesubTree certSigmaS10Tbl st_3535 ((A0.setS 0 6).setP 2 0) d705 = true := rfl
private def d700_l0 : List DesubTree := d705 :: d700_l1
private theorem d700_l0_ok : checkDesubChildren certSigmaS10Tbl st_3535 (A0.setS 0 6) 2 F 0 d700_l0 = true := checkDesubChildren_cons_of d705_ok d700_l1_ok
private def d700 : DesubTree := BP 2 d700_l0
private theorem d700_ok : checkDesubTree certSigmaS10Tbl st_3535 (A0.setS 0 6) d700 = true := checkDesubTree_branchP_of rfl d700_l0_ok
private def d699_l6 : List DesubTree := d700 :: d699_tl
private theorem d699_l6_ok : checkDesubChildren certSigmaS10Tbl st_3535 A0 0 T 6 d699_l6 = true := checkDesubChildren_cons_of d700_ok d699_tl_ok
private def d706 : DesubTree := (DL 0)
private theorem d706_ok : checkDesubTree certSigmaS10Tbl st_3535 (A0.setS 0 5) d706 = true := rfl
private def d699_l5 : List DesubTree := d706 :: d699_l6
private theorem d699_l5_ok : checkDesubChildren certSigmaS10Tbl st_3535 A0 0 T 5 d699_l5 = true := checkDesubChildren_cons_of d706_ok d699_l6_ok
private def d707 : DesubTree := (DL 0)
private theorem d707_ok : checkDesubTree certSigmaS10Tbl st_3535 (A0.setS 0 4) d707 = true := rfl
private def d699_l4 : List DesubTree := d707 :: d699_l5
private theorem d699_l4_ok : checkDesubChildren certSigmaS10Tbl st_3535 A0 0 T 4 d699_l4 = true := checkDesubChildren_cons_of d707_ok d699_l5_ok
private def d708 : DesubTree := (DL 0)
private theorem d708_ok : checkDesubTree certSigmaS10Tbl st_3535 (A0.setS 0 3) d708 = true := rfl
private def d699_l3 : List DesubTree := d708 :: d699_l4
private theorem d699_l3_ok : checkDesubChildren certSigmaS10Tbl st_3535 A0 0 T 3 d699_l3 = true := checkDesubChildren_cons_of d708_ok d699_l4_ok
private def d709 : DesubTree := (DL 0)
private theorem d709_ok : checkDesubTree certSigmaS10Tbl st_3535 (A0.setS 0 2) d709 = true := rfl
private def d699_l2 : List DesubTree := d709 :: d699_l3
private theorem d699_l2_ok : checkDesubChildren certSigmaS10Tbl st_3535 A0 0 T 2 d699_l2 = true := checkDesubChildren_cons_of d709_ok d699_l3_ok
private def d710 : DesubTree := (DL 0)
private theorem d710_ok : checkDesubTree certSigmaS10Tbl st_3535 (A0.setS 0 1) d710 = true := rfl
private def d699_l1 : List DesubTree := d710 :: d699_l2
private theorem d699_l1_ok : checkDesubChildren certSigmaS10Tbl st_3535 A0 0 T 1 d699_l1 = true := checkDesubChildren_cons_of d710_ok d699_l2_ok
private def d711 : DesubTree := (DL 0)
private theorem d711_ok : checkDesubTree certSigmaS10Tbl st_3535 (A0.setS 0 0) d711 = true := rfl
private def d699_l0 : List DesubTree := d711 :: d699_l1
private theorem d699_l0_ok : checkDesubChildren certSigmaS10Tbl st_3535 A0 0 T 0 d699_l0 = true := checkDesubChildren_cons_of d711_ok d699_l1_ok
private def d699 : DesubTree := BS 0 d699_l0
private theorem d699_ok : checkDesubTree certSigmaS10Tbl st_3535 A0 d699 = true := checkDesubTree_branchS_of rfl d699_l0_ok
private theorem st_3535_ok : ∃ st mv, certSigmaS10Tbl.get 3535 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3535) (mv := MD d699) rfl (checkSigmaMove_desub_of rfl d699_ok)

private def st_3536 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 3)
private def d712_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3723 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d712_tl_ok : checkDesubChildren certSigmaS10Tbl st_3536 A0 0 T 0 d712_tl = true := rfl
private def d712 : DesubTree := BS 0 d712_tl
private theorem d712_ok : checkDesubTree certSigmaS10Tbl st_3536 A0 d712 = true := checkDesubTree_branchS_of rfl d712_tl_ok
private theorem st_3536_ok : ∃ st mv, certSigmaS10Tbl.get 3536 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3536) (mv := MD d712) rfl (checkSigmaMove_desub_of rfl d712_ok)

private def st_3537 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T]] [] [T])] 7)
private def d713_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d713_tl_ok : checkDesubChildren certSigmaS10Tbl st_3537 A0 0 F 3 d713_tl = true := rfl
private def d714_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d714_tl_ok : checkDesubChildren certSigmaS10Tbl st_3537 (A0.setP 0 2) 2 T 8 d714_tl = true := rfl
private def d715_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d715_tl_ok : checkDesubChildren certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 7) 1 F 3 d715_tl = true := rfl
private def d716_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 705 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 707 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d716_tl_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 5 d716_tl = true := rfl
private def d717 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d717_ok : checkDesubTree certSigmaS10Tbl st_3537 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 4) d717 = true := rfl
private def d716_l4 : List DesubTree := d717 :: d716_tl
private theorem d716_l4_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 4 d716_l4 = true := checkDesubChildren_cons_of d717_ok d716_tl_ok
private def d718 : DesubTree := (DL 0)
private theorem d718_ok : checkDesubTree certSigmaS10Tbl st_3537 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 3) d718 = true := rfl
private def d716_l3 : List DesubTree := d718 :: d716_l4
private theorem d716_l3_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 3 d716_l3 = true := checkDesubChildren_cons_of d718_ok d716_l4_ok
private def d719 : DesubTree := (DL 0)
private theorem d719_ok : checkDesubTree certSigmaS10Tbl st_3537 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 2) d719 = true := rfl
private def d716_l2 : List DesubTree := d719 :: d716_l3
private theorem d716_l2_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 2 d716_l2 = true := checkDesubChildren_cons_of d719_ok d716_l3_ok
private def d720 : DesubTree := (DL 0)
private theorem d720_ok : checkDesubTree certSigmaS10Tbl st_3537 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 1) d720 = true := rfl
private def d716_l1 : List DesubTree := d720 :: d716_l2
private theorem d716_l1_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 1 d716_l1 = true := checkDesubChildren_cons_of d720_ok d716_l2_ok
private def d721 : DesubTree := (DL 0)
private theorem d721_ok : checkDesubTree certSigmaS10Tbl st_3537 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 0) d721 = true := rfl
private def d716_l0 : List DesubTree := d721 :: d716_l1
private theorem d716_l0_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 0 d716_l0 = true := checkDesubChildren_cons_of d721_ok d716_l1_ok
private def d716 : DesubTree := BS 0 d716_l0
private theorem d716_ok : checkDesubTree certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 7).setP 1 2) d716 = true := checkDesubTree_branchS_of rfl d716_l0_ok
private def d715_l2 : List DesubTree := d716 :: d715_tl
private theorem d715_l2_ok : checkDesubChildren certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 7) 1 F 2 d715_l2 = true := checkDesubChildren_cons_of d716_ok d715_tl_ok
private def d722 : DesubTree := (DR 4)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 7).setP 1 1) d722 = true := rfl
private def d715_l1 : List DesubTree := d722 :: d715_l2
private theorem d715_l1_ok : checkDesubChildren certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 7) 1 F 1 d715_l1 = true := checkDesubChildren_cons_of d722_ok d715_l2_ok
private def d723 : DesubTree := (DR 4)
private theorem d723_ok : checkDesubTree certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 7).setP 1 0) d723 = true := rfl
private def d715_l0 : List DesubTree := d723 :: d715_l1
private theorem d715_l0_ok : checkDesubChildren certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 7) 1 F 0 d715_l0 = true := checkDesubChildren_cons_of d723_ok d715_l1_ok
private def d715 : DesubTree := BP 1 d715_l0
private theorem d715_ok : checkDesubTree certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 7) d715 = true := checkDesubTree_branchP_of rfl d715_l0_ok
private def d714_l7 : List DesubTree := d715 :: d714_tl
private theorem d714_l7_ok : checkDesubChildren certSigmaS10Tbl st_3537 (A0.setP 0 2) 2 T 7 d714_l7 = true := checkDesubChildren_cons_of d715_ok d714_tl_ok
private def d724 : DesubTree := (DG 3 0)
private theorem d724_ok : checkDesubTree certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 6) d724 = true := rfl
private def d714_l6 : List DesubTree := d724 :: d714_l7
private theorem d714_l6_ok : checkDesubChildren certSigmaS10Tbl st_3537 (A0.setP 0 2) 2 T 6 d714_l6 = true := checkDesubChildren_cons_of d724_ok d714_l7_ok
private def d725 : DesubTree := (DG 3 0)
private theorem d725_ok : checkDesubTree certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 5) d725 = true := rfl
private def d714_l5 : List DesubTree := d725 :: d714_l6
private theorem d714_l5_ok : checkDesubChildren certSigmaS10Tbl st_3537 (A0.setP 0 2) 2 T 5 d714_l5 = true := checkDesubChildren_cons_of d725_ok d714_l6_ok
private def d726_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d726_tl_ok : checkDesubChildren certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 4) 1 F 3 d726_tl = true := rfl
private def d727_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 704 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d727_tl_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 5 d727_tl = true := rfl
private def d728 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 702 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d728_ok : checkDesubTree certSigmaS10Tbl st_3537 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 4) d728 = true := rfl
private def d727_l4 : List DesubTree := d728 :: d727_tl
private theorem d727_l4_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 4 d727_l4 = true := checkDesubChildren_cons_of d728_ok d727_tl_ok
private def d729 : DesubTree := (DL 0)
private theorem d729_ok : checkDesubTree certSigmaS10Tbl st_3537 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 3) d729 = true := rfl
private def d727_l3 : List DesubTree := d729 :: d727_l4
private theorem d727_l3_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 3 d727_l3 = true := checkDesubChildren_cons_of d729_ok d727_l4_ok
private def d730 : DesubTree := (DL 0)
private theorem d730_ok : checkDesubTree certSigmaS10Tbl st_3537 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 2) d730 = true := rfl
private def d727_l2 : List DesubTree := d730 :: d727_l3
private theorem d727_l2_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 2 d727_l2 = true := checkDesubChildren_cons_of d730_ok d727_l3_ok
private def d731 : DesubTree := (DL 0)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl st_3537 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 1) d731 = true := rfl
private def d727_l1 : List DesubTree := d731 :: d727_l2
private theorem d727_l1_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 1 d727_l1 = true := checkDesubChildren_cons_of d731_ok d727_l2_ok
private def d732 : DesubTree := (DL 0)
private theorem d732_ok : checkDesubTree certSigmaS10Tbl st_3537 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 0) d732 = true := rfl
private def d727_l0 : List DesubTree := d732 :: d727_l1
private theorem d727_l0_ok : checkDesubChildren certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 0 d727_l0 = true := checkDesubChildren_cons_of d732_ok d727_l1_ok
private def d727 : DesubTree := BS 0 d727_l0
private theorem d727_ok : checkDesubTree certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 4).setP 1 2) d727 = true := checkDesubTree_branchS_of rfl d727_l0_ok
private def d726_l2 : List DesubTree := d727 :: d726_tl
private theorem d726_l2_ok : checkDesubChildren certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 4) 1 F 2 d726_l2 = true := checkDesubChildren_cons_of d727_ok d726_tl_ok
private def d733 : DesubTree := (DR 4)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 4).setP 1 1) d733 = true := rfl
private def d726_l1 : List DesubTree := d733 :: d726_l2
private theorem d726_l1_ok : checkDesubChildren certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 4) 1 F 1 d726_l1 = true := checkDesubChildren_cons_of d733_ok d726_l2_ok
private def d734 : DesubTree := (DR 4)
private theorem d734_ok : checkDesubTree certSigmaS10Tbl st_3537 (((A0.setP 0 2).setS 2 4).setP 1 0) d734 = true := rfl
private def d726_l0 : List DesubTree := d734 :: d726_l1
private theorem d726_l0_ok : checkDesubChildren certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 4) 1 F 0 d726_l0 = true := checkDesubChildren_cons_of d734_ok d726_l1_ok
private def d726 : DesubTree := BP 1 d726_l0
private theorem d726_ok : checkDesubTree certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 4) d726 = true := checkDesubTree_branchP_of rfl d726_l0_ok
private def d714_l4 : List DesubTree := d726 :: d714_l5
private theorem d714_l4_ok : checkDesubChildren certSigmaS10Tbl st_3537 (A0.setP 0 2) 2 T 4 d714_l4 = true := checkDesubChildren_cons_of d726_ok d714_l5_ok
private def d735 : DesubTree := (DG 3 0)
private theorem d735_ok : checkDesubTree certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 3) d735 = true := rfl
private def d714_l3 : List DesubTree := d735 :: d714_l4
private theorem d714_l3_ok : checkDesubChildren certSigmaS10Tbl st_3537 (A0.setP 0 2) 2 T 3 d714_l3 = true := checkDesubChildren_cons_of d735_ok d714_l4_ok
private def d736 : DesubTree := (DG 3 0)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 2) d736 = true := rfl
private def d714_l2 : List DesubTree := d736 :: d714_l3
private theorem d714_l2_ok : checkDesubChildren certSigmaS10Tbl st_3537 (A0.setP 0 2) 2 T 2 d714_l2 = true := checkDesubChildren_cons_of d736_ok d714_l3_ok
private def d737 : DesubTree := (DG 3 0)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 1) d737 = true := rfl
private def d714_l1 : List DesubTree := d737 :: d714_l2
private theorem d714_l1_ok : checkDesubChildren certSigmaS10Tbl st_3537 (A0.setP 0 2) 2 T 1 d714_l1 = true := checkDesubChildren_cons_of d737_ok d714_l2_ok
private def d738 : DesubTree := (DG 3 0)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl st_3537 ((A0.setP 0 2).setS 2 0) d738 = true := rfl
private def d714_l0 : List DesubTree := d738 :: d714_l1
private theorem d714_l0_ok : checkDesubChildren certSigmaS10Tbl st_3537 (A0.setP 0 2) 2 T 0 d714_l0 = true := checkDesubChildren_cons_of d738_ok d714_l1_ok
private def d714 : DesubTree := BS 2 d714_l0
private theorem d714_ok : checkDesubTree certSigmaS10Tbl st_3537 (A0.setP 0 2) d714 = true := checkDesubTree_branchS_of rfl d714_l0_ok
private def d713_l2 : List DesubTree := d714 :: d713_tl
private theorem d713_l2_ok : checkDesubChildren certSigmaS10Tbl st_3537 A0 0 F 2 d713_l2 = true := checkDesubChildren_cons_of d714_ok d713_tl_ok
private def d739 : DesubTree := (DR 0)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl st_3537 (A0.setP 0 1) d739 = true := rfl
private def d713_l1 : List DesubTree := d739 :: d713_l2
private theorem d713_l1_ok : checkDesubChildren certSigmaS10Tbl st_3537 A0 0 F 1 d713_l1 = true := checkDesubChildren_cons_of d739_ok d713_l2_ok
private def d740 : DesubTree := (DR 0)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl st_3537 (A0.setP 0 0) d740 = true := rfl
private def d713_l0 : List DesubTree := d740 :: d713_l1
private theorem d713_l0_ok : checkDesubChildren certSigmaS10Tbl st_3537 A0 0 F 0 d713_l0 = true := checkDesubChildren_cons_of d740_ok d713_l1_ok
private def d713 : DesubTree := BP 0 d713_l0
private theorem d713_ok : checkDesubTree certSigmaS10Tbl st_3537 A0 d713 = true := checkDesubTree_branchP_of rfl d713_l0_ok
private theorem st_3537_ok : ∃ st mv, certSigmaS10Tbl.get 3537 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3537) (mv := MD d713) rfl (checkSigmaMove_desub_of rfl d713_ok)

private def st_3538 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T])] 7)
private def d741_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d741_tl_ok : checkDesubChildren certSigmaS10Tbl st_3538 A0 0 F 3 d741_tl = true := rfl
private def d742_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d742_tl_ok : checkDesubChildren certSigmaS10Tbl st_3538 (A0.setP 0 2) 2 T 8 d742_tl = true := rfl
private def d743_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d743_tl_ok : checkDesubChildren certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 7) 1 F 3 d743_tl = true := rfl
private def d744_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3644 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 3646 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d744_tl_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 5 d744_tl = true := rfl
private def d745 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3642 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 3643 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d745_ok : checkDesubTree certSigmaS10Tbl st_3538 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 4) d745 = true := rfl
private def d744_l4 : List DesubTree := d745 :: d744_tl
private theorem d744_l4_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 4 d744_l4 = true := checkDesubChildren_cons_of d745_ok d744_tl_ok
private def d746 : DesubTree := (DL 0)
private theorem d746_ok : checkDesubTree certSigmaS10Tbl st_3538 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 3) d746 = true := rfl
private def d744_l3 : List DesubTree := d746 :: d744_l4
private theorem d744_l3_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 3 d744_l3 = true := checkDesubChildren_cons_of d746_ok d744_l4_ok
private def d747 : DesubTree := (DL 0)
private theorem d747_ok : checkDesubTree certSigmaS10Tbl st_3538 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 2) d747 = true := rfl
private def d744_l2 : List DesubTree := d747 :: d744_l3
private theorem d744_l2_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 2 d744_l2 = true := checkDesubChildren_cons_of d747_ok d744_l3_ok
private def d748 : DesubTree := (DL 0)
private theorem d748_ok : checkDesubTree certSigmaS10Tbl st_3538 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 1) d748 = true := rfl
private def d744_l1 : List DesubTree := d748 :: d744_l2
private theorem d744_l1_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 1 d744_l1 = true := checkDesubChildren_cons_of d748_ok d744_l2_ok
private def d749 : DesubTree := (DL 0)
private theorem d749_ok : checkDesubTree certSigmaS10Tbl st_3538 ((((A0.setP 0 2).setS 2 7).setP 1 2).setS 0 0) d749 = true := rfl
private def d744_l0 : List DesubTree := d749 :: d744_l1
private theorem d744_l0_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 7).setP 1 2) 0 T 0 d744_l0 = true := checkDesubChildren_cons_of d749_ok d744_l1_ok
private def d744 : DesubTree := BS 0 d744_l0
private theorem d744_ok : checkDesubTree certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 7).setP 1 2) d744 = true := checkDesubTree_branchS_of rfl d744_l0_ok
private def d743_l2 : List DesubTree := d744 :: d743_tl
private theorem d743_l2_ok : checkDesubChildren certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 7) 1 F 2 d743_l2 = true := checkDesubChildren_cons_of d744_ok d743_tl_ok
private def d750 : DesubTree := (DR 4)
private theorem d750_ok : checkDesubTree certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 7).setP 1 1) d750 = true := rfl
private def d743_l1 : List DesubTree := d750 :: d743_l2
private theorem d743_l1_ok : checkDesubChildren certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 7) 1 F 1 d743_l1 = true := checkDesubChildren_cons_of d750_ok d743_l2_ok
private def d751 : DesubTree := (DR 4)
private theorem d751_ok : checkDesubTree certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 7).setP 1 0) d751 = true := rfl
private def d743_l0 : List DesubTree := d751 :: d743_l1
private theorem d743_l0_ok : checkDesubChildren certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 7) 1 F 0 d743_l0 = true := checkDesubChildren_cons_of d751_ok d743_l1_ok
private def d743 : DesubTree := BP 1 d743_l0
private theorem d743_ok : checkDesubTree certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 7) d743 = true := checkDesubTree_branchP_of rfl d743_l0_ok
private def d742_l7 : List DesubTree := d743 :: d742_tl
private theorem d742_l7_ok : checkDesubChildren certSigmaS10Tbl st_3538 (A0.setP 0 2) 2 T 7 d742_l7 = true := checkDesubChildren_cons_of d743_ok d742_tl_ok
private def d752 : DesubTree := (DG 3 0)
private theorem d752_ok : checkDesubTree certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 6) d752 = true := rfl
private def d742_l6 : List DesubTree := d752 :: d742_l7
private theorem d742_l6_ok : checkDesubChildren certSigmaS10Tbl st_3538 (A0.setP 0 2) 2 T 6 d742_l6 = true := checkDesubChildren_cons_of d752_ok d742_l7_ok
private def d753 : DesubTree := (DG 3 0)
private theorem d753_ok : checkDesubTree certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 5) d753 = true := rfl
private def d742_l5 : List DesubTree := d753 :: d742_l6
private theorem d742_l5_ok : checkDesubChildren certSigmaS10Tbl st_3538 (A0.setP 0 2) 2 T 5 d742_l5 = true := checkDesubChildren_cons_of d753_ok d742_l6_ok
private def d754_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d754_tl_ok : checkDesubChildren certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 4) 1 F 3 d754_tl = true := rfl
private def d755_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 913 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DG 2 0),(DN (SW 3645 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d755_tl_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 5 d755_tl = true := rfl
private def d756 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3641 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DN (SW 926 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d756_ok : checkDesubTree certSigmaS10Tbl st_3538 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 4) d756 = true := rfl
private def d755_l4 : List DesubTree := d756 :: d755_tl
private theorem d755_l4_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 4 d755_l4 = true := checkDesubChildren_cons_of d756_ok d755_tl_ok
private def d757 : DesubTree := (DL 0)
private theorem d757_ok : checkDesubTree certSigmaS10Tbl st_3538 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 3) d757 = true := rfl
private def d755_l3 : List DesubTree := d757 :: d755_l4
private theorem d755_l3_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 3 d755_l3 = true := checkDesubChildren_cons_of d757_ok d755_l4_ok
private def d758 : DesubTree := (DL 0)
private theorem d758_ok : checkDesubTree certSigmaS10Tbl st_3538 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 2) d758 = true := rfl
private def d755_l2 : List DesubTree := d758 :: d755_l3
private theorem d755_l2_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 2 d755_l2 = true := checkDesubChildren_cons_of d758_ok d755_l3_ok
private def d759 : DesubTree := (DL 0)
private theorem d759_ok : checkDesubTree certSigmaS10Tbl st_3538 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 1) d759 = true := rfl
private def d755_l1 : List DesubTree := d759 :: d755_l2
private theorem d755_l1_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 1 d755_l1 = true := checkDesubChildren_cons_of d759_ok d755_l2_ok
private def d760 : DesubTree := (DL 0)
private theorem d760_ok : checkDesubTree certSigmaS10Tbl st_3538 ((((A0.setP 0 2).setS 2 4).setP 1 2).setS 0 0) d760 = true := rfl
private def d755_l0 : List DesubTree := d760 :: d755_l1
private theorem d755_l0_ok : checkDesubChildren certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 4).setP 1 2) 0 T 0 d755_l0 = true := checkDesubChildren_cons_of d760_ok d755_l1_ok
private def d755 : DesubTree := BS 0 d755_l0
private theorem d755_ok : checkDesubTree certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 4).setP 1 2) d755 = true := checkDesubTree_branchS_of rfl d755_l0_ok
private def d754_l2 : List DesubTree := d755 :: d754_tl
private theorem d754_l2_ok : checkDesubChildren certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 4) 1 F 2 d754_l2 = true := checkDesubChildren_cons_of d755_ok d754_tl_ok
private def d761 : DesubTree := (DR 4)
private theorem d761_ok : checkDesubTree certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 4).setP 1 1) d761 = true := rfl
private def d754_l1 : List DesubTree := d761 :: d754_l2
private theorem d754_l1_ok : checkDesubChildren certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 4) 1 F 1 d754_l1 = true := checkDesubChildren_cons_of d761_ok d754_l2_ok
private def d762 : DesubTree := (DR 4)
private theorem d762_ok : checkDesubTree certSigmaS10Tbl st_3538 (((A0.setP 0 2).setS 2 4).setP 1 0) d762 = true := rfl
private def d754_l0 : List DesubTree := d762 :: d754_l1
private theorem d754_l0_ok : checkDesubChildren certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 4) 1 F 0 d754_l0 = true := checkDesubChildren_cons_of d762_ok d754_l1_ok
private def d754 : DesubTree := BP 1 d754_l0
private theorem d754_ok : checkDesubTree certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 4) d754 = true := checkDesubTree_branchP_of rfl d754_l0_ok
private def d742_l4 : List DesubTree := d754 :: d742_l5
private theorem d742_l4_ok : checkDesubChildren certSigmaS10Tbl st_3538 (A0.setP 0 2) 2 T 4 d742_l4 = true := checkDesubChildren_cons_of d754_ok d742_l5_ok
private def d763 : DesubTree := (DG 3 0)
private theorem d763_ok : checkDesubTree certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 3) d763 = true := rfl
private def d742_l3 : List DesubTree := d763 :: d742_l4
private theorem d742_l3_ok : checkDesubChildren certSigmaS10Tbl st_3538 (A0.setP 0 2) 2 T 3 d742_l3 = true := checkDesubChildren_cons_of d763_ok d742_l4_ok
private def d764 : DesubTree := (DG 3 0)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 2) d764 = true := rfl
private def d742_l2 : List DesubTree := d764 :: d742_l3
private theorem d742_l2_ok : checkDesubChildren certSigmaS10Tbl st_3538 (A0.setP 0 2) 2 T 2 d742_l2 = true := checkDesubChildren_cons_of d764_ok d742_l3_ok
private def d765 : DesubTree := (DG 3 0)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 1) d765 = true := rfl
private def d742_l1 : List DesubTree := d765 :: d742_l2
private theorem d742_l1_ok : checkDesubChildren certSigmaS10Tbl st_3538 (A0.setP 0 2) 2 T 1 d742_l1 = true := checkDesubChildren_cons_of d765_ok d742_l2_ok
private def d766 : DesubTree := (DG 3 0)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl st_3538 ((A0.setP 0 2).setS 2 0) d766 = true := rfl
private def d742_l0 : List DesubTree := d766 :: d742_l1
private theorem d742_l0_ok : checkDesubChildren certSigmaS10Tbl st_3538 (A0.setP 0 2) 2 T 0 d742_l0 = true := checkDesubChildren_cons_of d766_ok d742_l1_ok
private def d742 : DesubTree := BS 2 d742_l0
private theorem d742_ok : checkDesubTree certSigmaS10Tbl st_3538 (A0.setP 0 2) d742 = true := checkDesubTree_branchS_of rfl d742_l0_ok
private def d741_l2 : List DesubTree := d742 :: d741_tl
private theorem d741_l2_ok : checkDesubChildren certSigmaS10Tbl st_3538 A0 0 F 2 d741_l2 = true := checkDesubChildren_cons_of d742_ok d741_tl_ok
private def d767 : DesubTree := (DR 0)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl st_3538 (A0.setP 0 1) d767 = true := rfl
private def d741_l1 : List DesubTree := d767 :: d741_l2
private theorem d741_l1_ok : checkDesubChildren certSigmaS10Tbl st_3538 A0 0 F 1 d741_l1 = true := checkDesubChildren_cons_of d767_ok d741_l2_ok
private def d768 : DesubTree := (DR 0)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl st_3538 (A0.setP 0 0) d768 = true := rfl
private def d741_l0 : List DesubTree := d768 :: d741_l1
private theorem d741_l0_ok : checkDesubChildren certSigmaS10Tbl st_3538 A0 0 F 0 d741_l0 = true := checkDesubChildren_cons_of d768_ok d741_l1_ok
private def d741 : DesubTree := BP 0 d741_l0
private theorem d741_ok : checkDesubTree certSigmaS10Tbl st_3538 A0 d741 = true := checkDesubTree_branchP_of rfl d741_l0_ok
private theorem st_3538_ok : ∃ st mv, certSigmaS10Tbl.get 3538 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3538) (mv := MD d741) rfl (checkSigmaMove_desub_of rfl d741_ok)

private def st_3539 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 7)
private def d769_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d769_tl_ok : checkDesubChildren certSigmaS10Tbl st_3539 A0 0 T 7 d769_tl = true := rfl
private def d770_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d770_tl_ok : checkDesubChildren certSigmaS10Tbl st_3539 (A0.setS 0 6) 2 F 5 d770_tl = true := rfl
private def d771_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3736 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d771_tl_ok : checkDesubChildren certSigmaS10Tbl st_3539 ((A0.setS 0 6).setP 2 4) 1 T 0 d771_tl = true := rfl
private def d771 : DesubTree := BS 1 d771_tl
private theorem d771_ok : checkDesubTree certSigmaS10Tbl st_3539 ((A0.setS 0 6).setP 2 4) d771 = true := checkDesubTree_branchS_of rfl d771_tl_ok
private def d770_l4 : List DesubTree := d771 :: d770_tl
private theorem d770_l4_ok : checkDesubChildren certSigmaS10Tbl st_3539 (A0.setS 0 6) 2 F 4 d770_l4 = true := checkDesubChildren_cons_of d771_ok d770_tl_ok
private def d772 : DesubTree := (DG 3 1)
private theorem d772_ok : checkDesubTree certSigmaS10Tbl st_3539 ((A0.setS 0 6).setP 2 3) d772 = true := rfl
private def d770_l3 : List DesubTree := d772 :: d770_l4
private theorem d770_l3_ok : checkDesubChildren certSigmaS10Tbl st_3539 (A0.setS 0 6) 2 F 3 d770_l3 = true := checkDesubChildren_cons_of d772_ok d770_l4_ok
private def d773 : DesubTree := (DG 3 1)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl st_3539 ((A0.setS 0 6).setP 2 2) d773 = true := rfl
private def d770_l2 : List DesubTree := d773 :: d770_l3
private theorem d770_l2_ok : checkDesubChildren certSigmaS10Tbl st_3539 (A0.setS 0 6) 2 F 2 d770_l2 = true := checkDesubChildren_cons_of d773_ok d770_l3_ok
private def d774 : DesubTree := (DG 3 1)
private theorem d774_ok : checkDesubTree certSigmaS10Tbl st_3539 ((A0.setS 0 6).setP 2 1) d774 = true := rfl
private def d770_l1 : List DesubTree := d774 :: d770_l2
private theorem d770_l1_ok : checkDesubChildren certSigmaS10Tbl st_3539 (A0.setS 0 6) 2 F 1 d770_l1 = true := checkDesubChildren_cons_of d774_ok d770_l2_ok
private def d775 : DesubTree := (DG 3 1)
private theorem d775_ok : checkDesubTree certSigmaS10Tbl st_3539 ((A0.setS 0 6).setP 2 0) d775 = true := rfl
private def d770_l0 : List DesubTree := d775 :: d770_l1
private theorem d770_l0_ok : checkDesubChildren certSigmaS10Tbl st_3539 (A0.setS 0 6) 2 F 0 d770_l0 = true := checkDesubChildren_cons_of d775_ok d770_l1_ok
private def d770 : DesubTree := BP 2 d770_l0
private theorem d770_ok : checkDesubTree certSigmaS10Tbl st_3539 (A0.setS 0 6) d770 = true := checkDesubTree_branchP_of rfl d770_l0_ok
private def d769_l6 : List DesubTree := d770 :: d769_tl
private theorem d769_l6_ok : checkDesubChildren certSigmaS10Tbl st_3539 A0 0 T 6 d769_l6 = true := checkDesubChildren_cons_of d770_ok d769_tl_ok
private def d776 : DesubTree := (DL 0)
private theorem d776_ok : checkDesubTree certSigmaS10Tbl st_3539 (A0.setS 0 5) d776 = true := rfl
private def d769_l5 : List DesubTree := d776 :: d769_l6
private theorem d769_l5_ok : checkDesubChildren certSigmaS10Tbl st_3539 A0 0 T 5 d769_l5 = true := checkDesubChildren_cons_of d776_ok d769_l6_ok
private def d777 : DesubTree := (DL 0)
private theorem d777_ok : checkDesubTree certSigmaS10Tbl st_3539 (A0.setS 0 4) d777 = true := rfl
private def d769_l4 : List DesubTree := d777 :: d769_l5
private theorem d769_l4_ok : checkDesubChildren certSigmaS10Tbl st_3539 A0 0 T 4 d769_l4 = true := checkDesubChildren_cons_of d777_ok d769_l5_ok
private def d778 : DesubTree := (DL 0)
private theorem d778_ok : checkDesubTree certSigmaS10Tbl st_3539 (A0.setS 0 3) d778 = true := rfl
private def d769_l3 : List DesubTree := d778 :: d769_l4
private theorem d769_l3_ok : checkDesubChildren certSigmaS10Tbl st_3539 A0 0 T 3 d769_l3 = true := checkDesubChildren_cons_of d778_ok d769_l4_ok
private def d779 : DesubTree := (DL 0)
private theorem d779_ok : checkDesubTree certSigmaS10Tbl st_3539 (A0.setS 0 2) d779 = true := rfl
private def d769_l2 : List DesubTree := d779 :: d769_l3
private theorem d769_l2_ok : checkDesubChildren certSigmaS10Tbl st_3539 A0 0 T 2 d769_l2 = true := checkDesubChildren_cons_of d779_ok d769_l3_ok
private def d780 : DesubTree := (DL 0)
private theorem d780_ok : checkDesubTree certSigmaS10Tbl st_3539 (A0.setS 0 1) d780 = true := rfl
private def d769_l1 : List DesubTree := d780 :: d769_l2
private theorem d769_l1_ok : checkDesubChildren certSigmaS10Tbl st_3539 A0 0 T 1 d769_l1 = true := checkDesubChildren_cons_of d780_ok d769_l2_ok
private def d781 : DesubTree := (DL 0)
private theorem d781_ok : checkDesubTree certSigmaS10Tbl st_3539 (A0.setS 0 0) d781 = true := rfl
private def d769_l0 : List DesubTree := d781 :: d769_l1
private theorem d769_l0_ok : checkDesubChildren certSigmaS10Tbl st_3539 A0 0 T 0 d769_l0 = true := checkDesubChildren_cons_of d781_ok d769_l1_ok
private def d769 : DesubTree := BS 0 d769_l0
private theorem d769_ok : checkDesubTree certSigmaS10Tbl st_3539 A0 d769 = true := checkDesubTree_branchS_of rfl d769_l0_ok
private theorem st_3539_ok : ∃ st mv, certSigmaS10Tbl.get 3539 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3539) (mv := MD d769) rfl (checkSigmaMove_desub_of rfl d769_ok)

private def st_3540 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,T] [T,F,F,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,T]] [] [T])] 7)
private def d782_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d782_tl_ok : checkDesubChildren certSigmaS10Tbl st_3540 A0 0 T 2 d782_tl = true := rfl
private def d783_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d783_tl_ok : checkDesubChildren certSigmaS10Tbl st_3540 (A0.setS 0 1) 1 F 4 d783_tl = true := rfl
private def d784_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 730 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d784_tl_ok : checkDesubChildren certSigmaS10Tbl st_3540 ((A0.setS 0 1).setP 1 3) 2 T 0 d784_tl = true := rfl
private def d784 : DesubTree := BS 2 d784_tl
private theorem d784_ok : checkDesubTree certSigmaS10Tbl st_3540 ((A0.setS 0 1).setP 1 3) d784 = true := checkDesubTree_branchS_of rfl d784_tl_ok
private def d783_l3 : List DesubTree := d784 :: d783_tl
private theorem d783_l3_ok : checkDesubChildren certSigmaS10Tbl st_3540 (A0.setS 0 1) 1 F 3 d783_l3 = true := checkDesubChildren_cons_of d784_ok d783_tl_ok
private def d785 : DesubTree := (DG 2 1)
private theorem d785_ok : checkDesubTree certSigmaS10Tbl st_3540 ((A0.setS 0 1).setP 1 2) d785 = true := rfl
private def d783_l2 : List DesubTree := d785 :: d783_l3
private theorem d783_l2_ok : checkDesubChildren certSigmaS10Tbl st_3540 (A0.setS 0 1) 1 F 2 d783_l2 = true := checkDesubChildren_cons_of d785_ok d783_l3_ok
private def d786 : DesubTree := (DG 2 1)
private theorem d786_ok : checkDesubTree certSigmaS10Tbl st_3540 ((A0.setS 0 1).setP 1 1) d786 = true := rfl
private def d783_l1 : List DesubTree := d786 :: d783_l2
private theorem d783_l1_ok : checkDesubChildren certSigmaS10Tbl st_3540 (A0.setS 0 1) 1 F 1 d783_l1 = true := checkDesubChildren_cons_of d786_ok d783_l2_ok
private def d787 : DesubTree := (DG 2 1)
private theorem d787_ok : checkDesubTree certSigmaS10Tbl st_3540 ((A0.setS 0 1).setP 1 0) d787 = true := rfl
private def d783_l0 : List DesubTree := d787 :: d783_l1
private theorem d783_l0_ok : checkDesubChildren certSigmaS10Tbl st_3540 (A0.setS 0 1) 1 F 0 d783_l0 = true := checkDesubChildren_cons_of d787_ok d783_l1_ok
private def d783 : DesubTree := BP 1 d783_l0
private theorem d783_ok : checkDesubTree certSigmaS10Tbl st_3540 (A0.setS 0 1) d783 = true := checkDesubTree_branchP_of rfl d783_l0_ok
private def d782_l1 : List DesubTree := d783 :: d782_tl
private theorem d782_l1_ok : checkDesubChildren certSigmaS10Tbl st_3540 A0 0 T 1 d782_l1 = true := checkDesubChildren_cons_of d783_ok d782_tl_ok
private def d788 : DesubTree := (DL 0)
private theorem d788_ok : checkDesubTree certSigmaS10Tbl st_3540 (A0.setS 0 0) d788 = true := rfl
private def d782_l0 : List DesubTree := d788 :: d782_l1
private theorem d782_l0_ok : checkDesubChildren certSigmaS10Tbl st_3540 A0 0 T 0 d782_l0 = true := checkDesubChildren_cons_of d788_ok d782_l1_ok
private def d782 : DesubTree := BS 0 d782_l0
private theorem d782_ok : checkDesubTree certSigmaS10Tbl st_3540 A0 d782 = true := checkDesubTree_branchS_of rfl d782_l0_ok
private theorem st_3540_ok : ∃ st mv, certSigmaS10Tbl.get 3540 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3540) (mv := MD d782) rfl (checkSigmaMove_desub_of rfl d782_ok)

private def st_3541 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [T])] 7)
private def d789_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d789_tl_ok : checkDesubChildren certSigmaS10Tbl st_3541 A0 0 T 2 d789_tl = true := rfl
private def d790_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d790_tl_ok : checkDesubChildren certSigmaS10Tbl st_3541 (A0.setS 0 1) 1 F 4 d790_tl = true := rfl
private def d791_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d791_tl_ok : checkDesubChildren certSigmaS10Tbl st_3541 ((A0.setS 0 1).setP 1 3) 2 T 0 d791_tl = true := rfl
private def d791 : DesubTree := BS 2 d791_tl
private theorem d791_ok : checkDesubTree certSigmaS10Tbl st_3541 ((A0.setS 0 1).setP 1 3) d791 = true := checkDesubTree_branchS_of rfl d791_tl_ok
private def d790_l3 : List DesubTree := d791 :: d790_tl
private theorem d790_l3_ok : checkDesubChildren certSigmaS10Tbl st_3541 (A0.setS 0 1) 1 F 3 d790_l3 = true := checkDesubChildren_cons_of d791_ok d790_tl_ok
private def d792 : DesubTree := (DG 2 1)
private theorem d792_ok : checkDesubTree certSigmaS10Tbl st_3541 ((A0.setS 0 1).setP 1 2) d792 = true := rfl
private def d790_l2 : List DesubTree := d792 :: d790_l3
private theorem d790_l2_ok : checkDesubChildren certSigmaS10Tbl st_3541 (A0.setS 0 1) 1 F 2 d790_l2 = true := checkDesubChildren_cons_of d792_ok d790_l3_ok
private def d793 : DesubTree := (DG 2 1)
private theorem d793_ok : checkDesubTree certSigmaS10Tbl st_3541 ((A0.setS 0 1).setP 1 1) d793 = true := rfl
private def d790_l1 : List DesubTree := d793 :: d790_l2
private theorem d790_l1_ok : checkDesubChildren certSigmaS10Tbl st_3541 (A0.setS 0 1) 1 F 1 d790_l1 = true := checkDesubChildren_cons_of d793_ok d790_l2_ok
private def d794 : DesubTree := (DG 2 1)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl st_3541 ((A0.setS 0 1).setP 1 0) d794 = true := rfl
private def d790_l0 : List DesubTree := d794 :: d790_l1
private theorem d790_l0_ok : checkDesubChildren certSigmaS10Tbl st_3541 (A0.setS 0 1) 1 F 0 d790_l0 = true := checkDesubChildren_cons_of d794_ok d790_l1_ok
private def d790 : DesubTree := BP 1 d790_l0
private theorem d790_ok : checkDesubTree certSigmaS10Tbl st_3541 (A0.setS 0 1) d790 = true := checkDesubTree_branchP_of rfl d790_l0_ok
private def d789_l1 : List DesubTree := d790 :: d789_tl
private theorem d789_l1_ok : checkDesubChildren certSigmaS10Tbl st_3541 A0 0 T 1 d789_l1 = true := checkDesubChildren_cons_of d790_ok d789_tl_ok
private def d795 : DesubTree := (DL 0)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl st_3541 (A0.setS 0 0) d795 = true := rfl
private def d789_l0 : List DesubTree := d795 :: d789_l1
private theorem d789_l0_ok : checkDesubChildren certSigmaS10Tbl st_3541 A0 0 T 0 d789_l0 = true := checkDesubChildren_cons_of d795_ok d789_l1_ok
private def d789 : DesubTree := BS 0 d789_l0
private theorem d789_ok : checkDesubTree certSigmaS10Tbl st_3541 A0 d789 = true := checkDesubTree_branchS_of rfl d789_l0_ok
private theorem st_3541_ok : ∃ st mv, certSigmaS10Tbl.get 3541 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3541) (mv := MD d789) rfl (checkSigmaMove_desub_of rfl d789_ok)

private def st_3542 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T]] [] [T])] 7)
private def d796_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d796_tl_ok : checkDesubChildren certSigmaS10Tbl st_3542 A0 0 T 1 d796_tl = true := rfl
private def d797_tl : List DesubTree := []
private theorem d797_tl_ok : checkDesubChildren certSigmaS10Tbl st_3542 (A0.setS 0 0) 1 F 9 d797_tl = true := rfl
private def d798_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d798_tl_ok : checkDesubChildren certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 8) 2 T 1 d798_tl = true := rfl
private def d799_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 779 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 781 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d799_tl_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d799_tl = true := rfl
private def d800 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 775 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DN (SW 777 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d800_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d800 = true := rfl
private def d799_l5 : List DesubTree := d800 :: d799_tl
private theorem d799_l5_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d799_l5 = true := checkDesubChildren_cons_of d800_ok d799_tl_ok
private def d801 : DesubTree := (DR 0)
private theorem d801_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d801 = true := rfl
private def d799_l4 : List DesubTree := d801 :: d799_l5
private theorem d799_l4_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d799_l4 = true := checkDesubChildren_cons_of d801_ok d799_l5_ok
private def d802 : DesubTree := (DR 0)
private theorem d802_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d802 = true := rfl
private def d799_l3 : List DesubTree := d802 :: d799_l4
private theorem d799_l3_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d799_l3 = true := checkDesubChildren_cons_of d802_ok d799_l4_ok
private def d803 : DesubTree := (DR 0)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d803 = true := rfl
private def d799_l2 : List DesubTree := d803 :: d799_l3
private theorem d799_l2_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d799_l2 = true := checkDesubChildren_cons_of d803_ok d799_l3_ok
private def d804 : DesubTree := (DR 0)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d804 = true := rfl
private def d799_l1 : List DesubTree := d804 :: d799_l2
private theorem d799_l1_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d799_l1 = true := checkDesubChildren_cons_of d804_ok d799_l2_ok
private def d805 : DesubTree := (DR 0)
private theorem d805_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d805 = true := rfl
private def d799_l0 : List DesubTree := d805 :: d799_l1
private theorem d799_l0_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d799_l0 = true := checkDesubChildren_cons_of d805_ok d799_l1_ok
private def d799 : DesubTree := BP 0 d799_l0
private theorem d799_ok : checkDesubTree certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 8).setS 2 0) d799 = true := checkDesubTree_branchP_of rfl d799_l0_ok
private def d798_l0 : List DesubTree := d799 :: d798_tl
private theorem d798_l0_ok : checkDesubChildren certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 8) 2 T 0 d798_l0 = true := checkDesubChildren_cons_of d799_ok d798_tl_ok
private def d798 : DesubTree := BS 2 d798_l0
private theorem d798_ok : checkDesubTree certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 8) d798 = true := checkDesubTree_branchS_of rfl d798_l0_ok
private def d797_l8 : List DesubTree := d798 :: d797_tl
private theorem d797_l8_ok : checkDesubChildren certSigmaS10Tbl st_3542 (A0.setS 0 0) 1 F 8 d797_l8 = true := checkDesubChildren_cons_of d798_ok d797_tl_ok
private def d806 : DesubTree := (DG 2 1)
private theorem d806_ok : checkDesubTree certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 7) d806 = true := rfl
private def d797_l7 : List DesubTree := d806 :: d797_l8
private theorem d797_l7_ok : checkDesubChildren certSigmaS10Tbl st_3542 (A0.setS 0 0) 1 F 7 d797_l7 = true := checkDesubChildren_cons_of d806_ok d797_l8_ok
private def d807 : DesubTree := (DG 2 1)
private theorem d807_ok : checkDesubTree certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 6) d807 = true := rfl
private def d797_l6 : List DesubTree := d807 :: d797_l7
private theorem d797_l6_ok : checkDesubChildren certSigmaS10Tbl st_3542 (A0.setS 0 0) 1 F 6 d797_l6 = true := checkDesubChildren_cons_of d807_ok d797_l7_ok
private def d808_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d808_tl_ok : checkDesubChildren certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 5) 2 T 1 d808_tl = true := rfl
private def d809_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 778 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 780 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d809_tl_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d809_tl = true := rfl
private def d810 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 774 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DN (SW 776 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d810_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d810 = true := rfl
private def d809_l5 : List DesubTree := d810 :: d809_tl
private theorem d809_l5_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d809_l5 = true := checkDesubChildren_cons_of d810_ok d809_tl_ok
private def d811 : DesubTree := (DR 0)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d811 = true := rfl
private def d809_l4 : List DesubTree := d811 :: d809_l5
private theorem d809_l4_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d809_l4 = true := checkDesubChildren_cons_of d811_ok d809_l5_ok
private def d812 : DesubTree := (DR 0)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d812 = true := rfl
private def d809_l3 : List DesubTree := d812 :: d809_l4
private theorem d809_l3_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d809_l3 = true := checkDesubChildren_cons_of d812_ok d809_l4_ok
private def d813 : DesubTree := (DR 0)
private theorem d813_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d813 = true := rfl
private def d809_l2 : List DesubTree := d813 :: d809_l3
private theorem d809_l2_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d809_l2 = true := checkDesubChildren_cons_of d813_ok d809_l3_ok
private def d814 : DesubTree := (DR 0)
private theorem d814_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d814 = true := rfl
private def d809_l1 : List DesubTree := d814 :: d809_l2
private theorem d809_l1_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d809_l1 = true := checkDesubChildren_cons_of d814_ok d809_l2_ok
private def d815 : DesubTree := (DR 0)
private theorem d815_ok : checkDesubTree certSigmaS10Tbl st_3542 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d815 = true := rfl
private def d809_l0 : List DesubTree := d815 :: d809_l1
private theorem d809_l0_ok : checkDesubChildren certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d809_l0 = true := checkDesubChildren_cons_of d815_ok d809_l1_ok
private def d809 : DesubTree := BP 0 d809_l0
private theorem d809_ok : checkDesubTree certSigmaS10Tbl st_3542 (((A0.setS 0 0).setP 1 5).setS 2 0) d809 = true := checkDesubTree_branchP_of rfl d809_l0_ok
private def d808_l0 : List DesubTree := d809 :: d808_tl
private theorem d808_l0_ok : checkDesubChildren certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 5) 2 T 0 d808_l0 = true := checkDesubChildren_cons_of d809_ok d808_tl_ok
private def d808 : DesubTree := BS 2 d808_l0
private theorem d808_ok : checkDesubTree certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 5) d808 = true := checkDesubTree_branchS_of rfl d808_l0_ok
private def d797_l5 : List DesubTree := d808 :: d797_l6
private theorem d797_l5_ok : checkDesubChildren certSigmaS10Tbl st_3542 (A0.setS 0 0) 1 F 5 d797_l5 = true := checkDesubChildren_cons_of d808_ok d797_l6_ok
private def d816 : DesubTree := (DG 2 1)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 4) d816 = true := rfl
private def d797_l4 : List DesubTree := d816 :: d797_l5
private theorem d797_l4_ok : checkDesubChildren certSigmaS10Tbl st_3542 (A0.setS 0 0) 1 F 4 d797_l4 = true := checkDesubChildren_cons_of d816_ok d797_l5_ok
private def d817 : DesubTree := (DG 2 1)
private theorem d817_ok : checkDesubTree certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 3) d817 = true := rfl
private def d797_l3 : List DesubTree := d817 :: d797_l4
private theorem d797_l3_ok : checkDesubChildren certSigmaS10Tbl st_3542 (A0.setS 0 0) 1 F 3 d797_l3 = true := checkDesubChildren_cons_of d817_ok d797_l4_ok
private def d818 : DesubTree := (DG 2 1)
private theorem d818_ok : checkDesubTree certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 2) d818 = true := rfl
private def d797_l2 : List DesubTree := d818 :: d797_l3
private theorem d797_l2_ok : checkDesubChildren certSigmaS10Tbl st_3542 (A0.setS 0 0) 1 F 2 d797_l2 = true := checkDesubChildren_cons_of d818_ok d797_l3_ok
private def d819 : DesubTree := (DG 2 1)
private theorem d819_ok : checkDesubTree certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 1) d819 = true := rfl
private def d797_l1 : List DesubTree := d819 :: d797_l2
private theorem d797_l1_ok : checkDesubChildren certSigmaS10Tbl st_3542 (A0.setS 0 0) 1 F 1 d797_l1 = true := checkDesubChildren_cons_of d819_ok d797_l2_ok
private def d820 : DesubTree := (DG 2 1)
private theorem d820_ok : checkDesubTree certSigmaS10Tbl st_3542 ((A0.setS 0 0).setP 1 0) d820 = true := rfl
private def d797_l0 : List DesubTree := d820 :: d797_l1
private theorem d797_l0_ok : checkDesubChildren certSigmaS10Tbl st_3542 (A0.setS 0 0) 1 F 0 d797_l0 = true := checkDesubChildren_cons_of d820_ok d797_l1_ok
private def d797 : DesubTree := BP 1 d797_l0
private theorem d797_ok : checkDesubTree certSigmaS10Tbl st_3542 (A0.setS 0 0) d797 = true := checkDesubTree_branchP_of rfl d797_l0_ok
private def d796_l0 : List DesubTree := d797 :: d796_tl
private theorem d796_l0_ok : checkDesubChildren certSigmaS10Tbl st_3542 A0 0 T 0 d796_l0 = true := checkDesubChildren_cons_of d797_ok d796_tl_ok
private def d796 : DesubTree := BS 0 d796_l0
private theorem d796_ok : checkDesubTree certSigmaS10Tbl st_3542 A0 d796 = true := checkDesubTree_branchS_of rfl d796_l0_ok
private theorem st_3542_ok : ∃ st mv, certSigmaS10Tbl.get 3542 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3542) (mv := MD d796) rfl (checkSigmaMove_desub_of rfl d796_ok)

private def st_3543 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d821_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d821_tl_ok : checkDesubChildren certSigmaS10Tbl st_3543 A0 0 T 1 d821_tl = true := rfl
private def d822_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3746 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d822_tl_ok : checkDesubChildren certSigmaS10Tbl st_3543 (A0.setS 0 0) 1 F 6 d822_tl = true := rfl
private def d823 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3744 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1482 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d823_ok : checkDesubTree certSigmaS10Tbl st_3543 ((A0.setS 0 0).setP 1 5) d823 = true := rfl
private def d822_l5 : List DesubTree := d823 :: d822_tl
private theorem d822_l5_ok : checkDesubChildren certSigmaS10Tbl st_3543 (A0.setS 0 0) 1 F 5 d822_l5 = true := checkDesubChildren_cons_of d823_ok d822_tl_ok
private def d824 : DesubTree := (DG 3 1)
private theorem d824_ok : checkDesubTree certSigmaS10Tbl st_3543 ((A0.setS 0 0).setP 1 4) d824 = true := rfl
private def d822_l4 : List DesubTree := d824 :: d822_l5
private theorem d822_l4_ok : checkDesubChildren certSigmaS10Tbl st_3543 (A0.setS 0 0) 1 F 4 d822_l4 = true := checkDesubChildren_cons_of d824_ok d822_l5_ok
private def d825 : DesubTree := (DG 3 1)
private theorem d825_ok : checkDesubTree certSigmaS10Tbl st_3543 ((A0.setS 0 0).setP 1 3) d825 = true := rfl
private def d822_l3 : List DesubTree := d825 :: d822_l4
private theorem d822_l3_ok : checkDesubChildren certSigmaS10Tbl st_3543 (A0.setS 0 0) 1 F 3 d822_l3 = true := checkDesubChildren_cons_of d825_ok d822_l4_ok
private def d826 : DesubTree := (DG 3 1)
private theorem d826_ok : checkDesubTree certSigmaS10Tbl st_3543 ((A0.setS 0 0).setP 1 2) d826 = true := rfl
private def d822_l2 : List DesubTree := d826 :: d822_l3
private theorem d822_l2_ok : checkDesubChildren certSigmaS10Tbl st_3543 (A0.setS 0 0) 1 F 2 d822_l2 = true := checkDesubChildren_cons_of d826_ok d822_l3_ok
private def d827 : DesubTree := (DG 3 1)
private theorem d827_ok : checkDesubTree certSigmaS10Tbl st_3543 ((A0.setS 0 0).setP 1 1) d827 = true := rfl
private def d822_l1 : List DesubTree := d827 :: d822_l2
private theorem d822_l1_ok : checkDesubChildren certSigmaS10Tbl st_3543 (A0.setS 0 0) 1 F 1 d822_l1 = true := checkDesubChildren_cons_of d827_ok d822_l2_ok
private def d828 : DesubTree := (DG 3 1)
private theorem d828_ok : checkDesubTree certSigmaS10Tbl st_3543 ((A0.setS 0 0).setP 1 0) d828 = true := rfl
private def d822_l0 : List DesubTree := d828 :: d822_l1
private theorem d822_l0_ok : checkDesubChildren certSigmaS10Tbl st_3543 (A0.setS 0 0) 1 F 0 d822_l0 = true := checkDesubChildren_cons_of d828_ok d822_l1_ok
private def d822 : DesubTree := BP 1 d822_l0
private theorem d822_ok : checkDesubTree certSigmaS10Tbl st_3543 (A0.setS 0 0) d822 = true := checkDesubTree_branchP_of rfl d822_l0_ok
private def d821_l0 : List DesubTree := d822 :: d821_tl
private theorem d821_l0_ok : checkDesubChildren certSigmaS10Tbl st_3543 A0 0 T 0 d821_l0 = true := checkDesubChildren_cons_of d822_ok d821_tl_ok
private def d821 : DesubTree := BS 0 d821_l0
private theorem d821_ok : checkDesubTree certSigmaS10Tbl st_3543 A0 d821 = true := checkDesubTree_branchS_of rfl d821_l0_ok
private theorem st_3543_ok : ∃ st mv, certSigmaS10Tbl.get 3543 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3543) (mv := MD d821) rfl (checkSigmaMove_desub_of rfl d821_ok)

private def st_3544 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d829_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d829_tl_ok : checkDesubChildren certSigmaS10Tbl st_3544 A0 0 T 1 d829_tl = true := rfl
private def d830_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 783 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 785 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d830_tl_ok : checkDesubChildren certSigmaS10Tbl st_3544 (A0.setS 0 0) 1 F 6 d830_tl = true := rfl
private def d831 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 782 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 784 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d831_ok : checkDesubTree certSigmaS10Tbl st_3544 ((A0.setS 0 0).setP 1 5) d831 = true := rfl
private def d830_l5 : List DesubTree := d831 :: d830_tl
private theorem d830_l5_ok : checkDesubChildren certSigmaS10Tbl st_3544 (A0.setS 0 0) 1 F 5 d830_l5 = true := checkDesubChildren_cons_of d831_ok d830_tl_ok
private def d832 : DesubTree := (DG 3 1)
private theorem d832_ok : checkDesubTree certSigmaS10Tbl st_3544 ((A0.setS 0 0).setP 1 4) d832 = true := rfl
private def d830_l4 : List DesubTree := d832 :: d830_l5
private theorem d830_l4_ok : checkDesubChildren certSigmaS10Tbl st_3544 (A0.setS 0 0) 1 F 4 d830_l4 = true := checkDesubChildren_cons_of d832_ok d830_l5_ok
private def d833 : DesubTree := (DG 3 1)
private theorem d833_ok : checkDesubTree certSigmaS10Tbl st_3544 ((A0.setS 0 0).setP 1 3) d833 = true := rfl
private def d830_l3 : List DesubTree := d833 :: d830_l4
private theorem d830_l3_ok : checkDesubChildren certSigmaS10Tbl st_3544 (A0.setS 0 0) 1 F 3 d830_l3 = true := checkDesubChildren_cons_of d833_ok d830_l4_ok
private def d834 : DesubTree := (DG 3 1)
private theorem d834_ok : checkDesubTree certSigmaS10Tbl st_3544 ((A0.setS 0 0).setP 1 2) d834 = true := rfl
private def d830_l2 : List DesubTree := d834 :: d830_l3
private theorem d830_l2_ok : checkDesubChildren certSigmaS10Tbl st_3544 (A0.setS 0 0) 1 F 2 d830_l2 = true := checkDesubChildren_cons_of d834_ok d830_l3_ok
private def d835 : DesubTree := (DG 3 1)
private theorem d835_ok : checkDesubTree certSigmaS10Tbl st_3544 ((A0.setS 0 0).setP 1 1) d835 = true := rfl
private def d830_l1 : List DesubTree := d835 :: d830_l2
private theorem d830_l1_ok : checkDesubChildren certSigmaS10Tbl st_3544 (A0.setS 0 0) 1 F 1 d830_l1 = true := checkDesubChildren_cons_of d835_ok d830_l2_ok
private def d836 : DesubTree := (DG 3 1)
private theorem d836_ok : checkDesubTree certSigmaS10Tbl st_3544 ((A0.setS 0 0).setP 1 0) d836 = true := rfl
private def d830_l0 : List DesubTree := d836 :: d830_l1
private theorem d830_l0_ok : checkDesubChildren certSigmaS10Tbl st_3544 (A0.setS 0 0) 1 F 0 d830_l0 = true := checkDesubChildren_cons_of d836_ok d830_l1_ok
private def d830 : DesubTree := BP 1 d830_l0
private theorem d830_ok : checkDesubTree certSigmaS10Tbl st_3544 (A0.setS 0 0) d830 = true := checkDesubTree_branchP_of rfl d830_l0_ok
private def d829_l0 : List DesubTree := d830 :: d829_tl
private theorem d829_l0_ok : checkDesubChildren certSigmaS10Tbl st_3544 A0 0 T 0 d829_l0 = true := checkDesubChildren_cons_of d830_ok d829_tl_ok
private def d829 : DesubTree := BS 0 d829_l0
private theorem d829_ok : checkDesubTree certSigmaS10Tbl st_3544 A0 d829 = true := checkDesubTree_branchS_of rfl d829_l0_ok
private theorem st_3544_ok : ∃ st mv, certSigmaS10Tbl.get 3544 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3544) (mv := MD d829) rfl (checkSigmaMove_desub_of rfl d829_ok)

private def st_3545 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d837_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d837_tl_ok : checkDesubChildren certSigmaS10Tbl st_3545 A0 0 T 1 d837_tl = true := rfl
private def d838_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1486 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3749 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d838_tl_ok : checkDesubChildren certSigmaS10Tbl st_3545 (A0.setS 0 0) 1 F 6 d838_tl = true := rfl
private def d839 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3747 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3748 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d839_ok : checkDesubTree certSigmaS10Tbl st_3545 ((A0.setS 0 0).setP 1 5) d839 = true := rfl
private def d838_l5 : List DesubTree := d839 :: d838_tl
private theorem d838_l5_ok : checkDesubChildren certSigmaS10Tbl st_3545 (A0.setS 0 0) 1 F 5 d838_l5 = true := checkDesubChildren_cons_of d839_ok d838_tl_ok
private def d840 : DesubTree := (DG 3 1)
private theorem d840_ok : checkDesubTree certSigmaS10Tbl st_3545 ((A0.setS 0 0).setP 1 4) d840 = true := rfl
private def d838_l4 : List DesubTree := d840 :: d838_l5
private theorem d838_l4_ok : checkDesubChildren certSigmaS10Tbl st_3545 (A0.setS 0 0) 1 F 4 d838_l4 = true := checkDesubChildren_cons_of d840_ok d838_l5_ok
private def d841 : DesubTree := (DG 3 1)
private theorem d841_ok : checkDesubTree certSigmaS10Tbl st_3545 ((A0.setS 0 0).setP 1 3) d841 = true := rfl
private def d838_l3 : List DesubTree := d841 :: d838_l4
private theorem d838_l3_ok : checkDesubChildren certSigmaS10Tbl st_3545 (A0.setS 0 0) 1 F 3 d838_l3 = true := checkDesubChildren_cons_of d841_ok d838_l4_ok
private def d842 : DesubTree := (DG 3 1)
private theorem d842_ok : checkDesubTree certSigmaS10Tbl st_3545 ((A0.setS 0 0).setP 1 2) d842 = true := rfl
private def d838_l2 : List DesubTree := d842 :: d838_l3
private theorem d838_l2_ok : checkDesubChildren certSigmaS10Tbl st_3545 (A0.setS 0 0) 1 F 2 d838_l2 = true := checkDesubChildren_cons_of d842_ok d838_l3_ok
private def d843 : DesubTree := (DG 3 1)
private theorem d843_ok : checkDesubTree certSigmaS10Tbl st_3545 ((A0.setS 0 0).setP 1 1) d843 = true := rfl
private def d838_l1 : List DesubTree := d843 :: d838_l2
private theorem d838_l1_ok : checkDesubChildren certSigmaS10Tbl st_3545 (A0.setS 0 0) 1 F 1 d838_l1 = true := checkDesubChildren_cons_of d843_ok d838_l2_ok
private def d844 : DesubTree := (DG 3 1)
private theorem d844_ok : checkDesubTree certSigmaS10Tbl st_3545 ((A0.setS 0 0).setP 1 0) d844 = true := rfl
private def d838_l0 : List DesubTree := d844 :: d838_l1
private theorem d838_l0_ok : checkDesubChildren certSigmaS10Tbl st_3545 (A0.setS 0 0) 1 F 0 d838_l0 = true := checkDesubChildren_cons_of d844_ok d838_l1_ok
private def d838 : DesubTree := BP 1 d838_l0
private theorem d838_ok : checkDesubTree certSigmaS10Tbl st_3545 (A0.setS 0 0) d838 = true := checkDesubTree_branchP_of rfl d838_l0_ok
private def d837_l0 : List DesubTree := d838 :: d837_tl
private theorem d837_l0_ok : checkDesubChildren certSigmaS10Tbl st_3545 A0 0 T 0 d837_l0 = true := checkDesubChildren_cons_of d838_ok d837_tl_ok
private def d837 : DesubTree := BS 0 d837_l0
private theorem d837_ok : checkDesubTree certSigmaS10Tbl st_3545 A0 d837 = true := checkDesubTree_branchS_of rfl d837_l0_ok
private theorem st_3545_ok : ∃ st mv, certSigmaS10Tbl.get 3545 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3545) (mv := MD d837) rfl (checkSigmaMove_desub_of rfl d837_ok)

private def st_3546 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d845_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d845_tl_ok : checkDesubChildren certSigmaS10Tbl st_3546 A0 0 T 1 d845_tl = true := rfl
private def d846_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 1380 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 3752 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d846_tl_ok : checkDesubChildren certSigmaS10Tbl st_3546 (A0.setS 0 0) 0 F 6 d846_tl = true := rfl
private def d847 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3750 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 3751 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d847_ok : checkDesubTree certSigmaS10Tbl st_3546 ((A0.setS 0 0).setP 0 5) d847 = true := rfl
private def d846_l5 : List DesubTree := d847 :: d846_tl
private theorem d846_l5_ok : checkDesubChildren certSigmaS10Tbl st_3546 (A0.setS 0 0) 0 F 5 d846_l5 = true := checkDesubChildren_cons_of d847_ok d846_tl_ok
private def d848 : DesubTree := (DR 0)
private theorem d848_ok : checkDesubTree certSigmaS10Tbl st_3546 ((A0.setS 0 0).setP 0 4) d848 = true := rfl
private def d846_l4 : List DesubTree := d848 :: d846_l5
private theorem d846_l4_ok : checkDesubChildren certSigmaS10Tbl st_3546 (A0.setS 0 0) 0 F 4 d846_l4 = true := checkDesubChildren_cons_of d848_ok d846_l5_ok
private def d849 : DesubTree := (DR 0)
private theorem d849_ok : checkDesubTree certSigmaS10Tbl st_3546 ((A0.setS 0 0).setP 0 3) d849 = true := rfl
private def d846_l3 : List DesubTree := d849 :: d846_l4
private theorem d846_l3_ok : checkDesubChildren certSigmaS10Tbl st_3546 (A0.setS 0 0) 0 F 3 d846_l3 = true := checkDesubChildren_cons_of d849_ok d846_l4_ok
private def d850 : DesubTree := (DR 0)
private theorem d850_ok : checkDesubTree certSigmaS10Tbl st_3546 ((A0.setS 0 0).setP 0 2) d850 = true := rfl
private def d846_l2 : List DesubTree := d850 :: d846_l3
private theorem d846_l2_ok : checkDesubChildren certSigmaS10Tbl st_3546 (A0.setS 0 0) 0 F 2 d846_l2 = true := checkDesubChildren_cons_of d850_ok d846_l3_ok
private def d851 : DesubTree := (DR 0)
private theorem d851_ok : checkDesubTree certSigmaS10Tbl st_3546 ((A0.setS 0 0).setP 0 1) d851 = true := rfl
private def d846_l1 : List DesubTree := d851 :: d846_l2
private theorem d846_l1_ok : checkDesubChildren certSigmaS10Tbl st_3546 (A0.setS 0 0) 0 F 1 d846_l1 = true := checkDesubChildren_cons_of d851_ok d846_l2_ok
private def d852 : DesubTree := (DR 0)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl st_3546 ((A0.setS 0 0).setP 0 0) d852 = true := rfl
private def d846_l0 : List DesubTree := d852 :: d846_l1
private theorem d846_l0_ok : checkDesubChildren certSigmaS10Tbl st_3546 (A0.setS 0 0) 0 F 0 d846_l0 = true := checkDesubChildren_cons_of d852_ok d846_l1_ok
private def d846 : DesubTree := BP 0 d846_l0
private theorem d846_ok : checkDesubTree certSigmaS10Tbl st_3546 (A0.setS 0 0) d846 = true := checkDesubTree_branchP_of rfl d846_l0_ok
private def d845_l0 : List DesubTree := d846 :: d845_tl
private theorem d845_l0_ok : checkDesubChildren certSigmaS10Tbl st_3546 A0 0 T 0 d845_l0 = true := checkDesubChildren_cons_of d846_ok d845_tl_ok
private def d845 : DesubTree := BS 0 d845_l0
private theorem d845_ok : checkDesubTree certSigmaS10Tbl st_3546 A0 d845 = true := checkDesubTree_branchS_of rfl d845_l0_ok
private theorem st_3546_ok : ∃ st mv, certSigmaS10Tbl.get 3546 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3546) (mv := MD d845) rfl (checkSigmaMove_desub_of rfl d845_ok)

private def sl6 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3753 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3754 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 3547 sl6 = true := rfl

private def st_3548 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d853_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d853_tl_ok : checkDesubChildren certSigmaS10Tbl st_3548 A0 0 T 1 d853_tl = true := rfl
private def d854_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 788 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 789 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d854_tl_ok : checkDesubChildren certSigmaS10Tbl st_3548 (A0.setS 0 0) 0 F 6 d854_tl = true := rfl
private def d855 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 786 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 787 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d855_ok : checkDesubTree certSigmaS10Tbl st_3548 ((A0.setS 0 0).setP 0 5) d855 = true := rfl
private def d854_l5 : List DesubTree := d855 :: d854_tl
private theorem d854_l5_ok : checkDesubChildren certSigmaS10Tbl st_3548 (A0.setS 0 0) 0 F 5 d854_l5 = true := checkDesubChildren_cons_of d855_ok d854_tl_ok
private def d856 : DesubTree := (DR 0)
private theorem d856_ok : checkDesubTree certSigmaS10Tbl st_3548 ((A0.setS 0 0).setP 0 4) d856 = true := rfl
private def d854_l4 : List DesubTree := d856 :: d854_l5
private theorem d854_l4_ok : checkDesubChildren certSigmaS10Tbl st_3548 (A0.setS 0 0) 0 F 4 d854_l4 = true := checkDesubChildren_cons_of d856_ok d854_l5_ok
private def d857 : DesubTree := (DR 0)
private theorem d857_ok : checkDesubTree certSigmaS10Tbl st_3548 ((A0.setS 0 0).setP 0 3) d857 = true := rfl
private def d854_l3 : List DesubTree := d857 :: d854_l4
private theorem d854_l3_ok : checkDesubChildren certSigmaS10Tbl st_3548 (A0.setS 0 0) 0 F 3 d854_l3 = true := checkDesubChildren_cons_of d857_ok d854_l4_ok
private def d858 : DesubTree := (DR 0)
private theorem d858_ok : checkDesubTree certSigmaS10Tbl st_3548 ((A0.setS 0 0).setP 0 2) d858 = true := rfl
private def d854_l2 : List DesubTree := d858 :: d854_l3
private theorem d854_l2_ok : checkDesubChildren certSigmaS10Tbl st_3548 (A0.setS 0 0) 0 F 2 d854_l2 = true := checkDesubChildren_cons_of d858_ok d854_l3_ok
private def d859 : DesubTree := (DR 0)
private theorem d859_ok : checkDesubTree certSigmaS10Tbl st_3548 ((A0.setS 0 0).setP 0 1) d859 = true := rfl
private def d854_l1 : List DesubTree := d859 :: d854_l2
private theorem d854_l1_ok : checkDesubChildren certSigmaS10Tbl st_3548 (A0.setS 0 0) 0 F 1 d854_l1 = true := checkDesubChildren_cons_of d859_ok d854_l2_ok
private def d860 : DesubTree := (DR 0)
private theorem d860_ok : checkDesubTree certSigmaS10Tbl st_3548 ((A0.setS 0 0).setP 0 0) d860 = true := rfl
private def d854_l0 : List DesubTree := d860 :: d854_l1
private theorem d854_l0_ok : checkDesubChildren certSigmaS10Tbl st_3548 (A0.setS 0 0) 0 F 0 d854_l0 = true := checkDesubChildren_cons_of d860_ok d854_l1_ok
private def d854 : DesubTree := BP 0 d854_l0
private theorem d854_ok : checkDesubTree certSigmaS10Tbl st_3548 (A0.setS 0 0) d854 = true := checkDesubTree_branchP_of rfl d854_l0_ok
private def d853_l0 : List DesubTree := d854 :: d853_tl
private theorem d853_l0_ok : checkDesubChildren certSigmaS10Tbl st_3548 A0 0 T 0 d853_l0 = true := checkDesubChildren_cons_of d854_ok d853_tl_ok
private def d853 : DesubTree := BS 0 d853_l0
private theorem d853_ok : checkDesubTree certSigmaS10Tbl st_3548 A0 d853 = true := checkDesubTree_branchS_of rfl d853_l0_ok
private theorem st_3548_ok : ∃ st mv, certSigmaS10Tbl.get 3548 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3548) (mv := MD d853) rfl (checkSigmaMove_desub_of rfl d853_ok)

private def st_3549 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d861_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d861_tl_ok : checkDesubChildren certSigmaS10Tbl st_3549 A0 0 T 1 d861_tl = true := rfl
private def d862_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3757 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 3758 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d862_tl_ok : checkDesubChildren certSigmaS10Tbl st_3549 (A0.setS 0 0) 0 F 6 d862_tl = true := rfl
private def d863 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3755 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 3756 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d863_ok : checkDesubTree certSigmaS10Tbl st_3549 ((A0.setS 0 0).setP 0 5) d863 = true := rfl
private def d862_l5 : List DesubTree := d863 :: d862_tl
private theorem d862_l5_ok : checkDesubChildren certSigmaS10Tbl st_3549 (A0.setS 0 0) 0 F 5 d862_l5 = true := checkDesubChildren_cons_of d863_ok d862_tl_ok
private def d864 : DesubTree := (DR 0)
private theorem d864_ok : checkDesubTree certSigmaS10Tbl st_3549 ((A0.setS 0 0).setP 0 4) d864 = true := rfl
private def d862_l4 : List DesubTree := d864 :: d862_l5
private theorem d862_l4_ok : checkDesubChildren certSigmaS10Tbl st_3549 (A0.setS 0 0) 0 F 4 d862_l4 = true := checkDesubChildren_cons_of d864_ok d862_l5_ok
private def d865 : DesubTree := (DR 0)
private theorem d865_ok : checkDesubTree certSigmaS10Tbl st_3549 ((A0.setS 0 0).setP 0 3) d865 = true := rfl
private def d862_l3 : List DesubTree := d865 :: d862_l4
private theorem d862_l3_ok : checkDesubChildren certSigmaS10Tbl st_3549 (A0.setS 0 0) 0 F 3 d862_l3 = true := checkDesubChildren_cons_of d865_ok d862_l4_ok
private def d866 : DesubTree := (DR 0)
private theorem d866_ok : checkDesubTree certSigmaS10Tbl st_3549 ((A0.setS 0 0).setP 0 2) d866 = true := rfl
private def d862_l2 : List DesubTree := d866 :: d862_l3
private theorem d862_l2_ok : checkDesubChildren certSigmaS10Tbl st_3549 (A0.setS 0 0) 0 F 2 d862_l2 = true := checkDesubChildren_cons_of d866_ok d862_l3_ok
private def d867 : DesubTree := (DR 0)
private theorem d867_ok : checkDesubTree certSigmaS10Tbl st_3549 ((A0.setS 0 0).setP 0 1) d867 = true := rfl
private def d862_l1 : List DesubTree := d867 :: d862_l2
private theorem d862_l1_ok : checkDesubChildren certSigmaS10Tbl st_3549 (A0.setS 0 0) 0 F 1 d862_l1 = true := checkDesubChildren_cons_of d867_ok d862_l2_ok
private def d868 : DesubTree := (DR 0)
private theorem d868_ok : checkDesubTree certSigmaS10Tbl st_3549 ((A0.setS 0 0).setP 0 0) d868 = true := rfl
private def d862_l0 : List DesubTree := d868 :: d862_l1
private theorem d862_l0_ok : checkDesubChildren certSigmaS10Tbl st_3549 (A0.setS 0 0) 0 F 0 d862_l0 = true := checkDesubChildren_cons_of d868_ok d862_l1_ok
private def d862 : DesubTree := BP 0 d862_l0
private theorem d862_ok : checkDesubTree certSigmaS10Tbl st_3549 (A0.setS 0 0) d862 = true := checkDesubTree_branchP_of rfl d862_l0_ok
private def d861_l0 : List DesubTree := d862 :: d861_tl
private theorem d861_l0_ok : checkDesubChildren certSigmaS10Tbl st_3549 A0 0 T 0 d861_l0 = true := checkDesubChildren_cons_of d862_ok d861_tl_ok
private def d861 : DesubTree := BS 0 d861_l0
private theorem d861_ok : checkDesubTree certSigmaS10Tbl st_3549 A0 d861 = true := checkDesubTree_branchS_of rfl d861_l0_ok
private theorem st_3549_ok : ∃ st mv, certSigmaS10Tbl.get 3549 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3549) (mv := MD d861) rfl (checkSigmaMove_desub_of rfl d861_ok)

private def sl7 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3759 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3760 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 3550 sl7 = true := rfl

private def st_3551 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d869_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d869_tl_ok : checkDesubChildren certSigmaS10Tbl st_3551 A0 0 T 1 d869_tl = true := rfl
private def d870_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1490 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1498 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d870_tl_ok : checkDesubChildren certSigmaS10Tbl st_3551 (A0.setS 0 0) 1 F 6 d870_tl = true := rfl
private def d871 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3761 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1494 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d871_ok : checkDesubTree certSigmaS10Tbl st_3551 ((A0.setS 0 0).setP 1 5) d871 = true := rfl
private def d870_l5 : List DesubTree := d871 :: d870_tl
private theorem d870_l5_ok : checkDesubChildren certSigmaS10Tbl st_3551 (A0.setS 0 0) 1 F 5 d870_l5 = true := checkDesubChildren_cons_of d871_ok d870_tl_ok
private def d872 : DesubTree := (DG 3 1)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl st_3551 ((A0.setS 0 0).setP 1 4) d872 = true := rfl
private def d870_l4 : List DesubTree := d872 :: d870_l5
private theorem d870_l4_ok : checkDesubChildren certSigmaS10Tbl st_3551 (A0.setS 0 0) 1 F 4 d870_l4 = true := checkDesubChildren_cons_of d872_ok d870_l5_ok
private def d873 : DesubTree := (DG 3 1)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl st_3551 ((A0.setS 0 0).setP 1 3) d873 = true := rfl
private def d870_l3 : List DesubTree := d873 :: d870_l4
private theorem d870_l3_ok : checkDesubChildren certSigmaS10Tbl st_3551 (A0.setS 0 0) 1 F 3 d870_l3 = true := checkDesubChildren_cons_of d873_ok d870_l4_ok
private def d874 : DesubTree := (DG 3 1)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl st_3551 ((A0.setS 0 0).setP 1 2) d874 = true := rfl
private def d870_l2 : List DesubTree := d874 :: d870_l3
private theorem d870_l2_ok : checkDesubChildren certSigmaS10Tbl st_3551 (A0.setS 0 0) 1 F 2 d870_l2 = true := checkDesubChildren_cons_of d874_ok d870_l3_ok
private def d875 : DesubTree := (DG 3 1)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl st_3551 ((A0.setS 0 0).setP 1 1) d875 = true := rfl
private def d870_l1 : List DesubTree := d875 :: d870_l2
private theorem d870_l1_ok : checkDesubChildren certSigmaS10Tbl st_3551 (A0.setS 0 0) 1 F 1 d870_l1 = true := checkDesubChildren_cons_of d875_ok d870_l2_ok
private def d876 : DesubTree := (DG 3 1)
private theorem d876_ok : checkDesubTree certSigmaS10Tbl st_3551 ((A0.setS 0 0).setP 1 0) d876 = true := rfl
private def d870_l0 : List DesubTree := d876 :: d870_l1
private theorem d870_l0_ok : checkDesubChildren certSigmaS10Tbl st_3551 (A0.setS 0 0) 1 F 0 d870_l0 = true := checkDesubChildren_cons_of d876_ok d870_l1_ok
private def d870 : DesubTree := BP 1 d870_l0
private theorem d870_ok : checkDesubTree certSigmaS10Tbl st_3551 (A0.setS 0 0) d870 = true := checkDesubTree_branchP_of rfl d870_l0_ok
private def d869_l0 : List DesubTree := d870 :: d869_tl
private theorem d869_l0_ok : checkDesubChildren certSigmaS10Tbl st_3551 A0 0 T 0 d869_l0 = true := checkDesubChildren_cons_of d870_ok d869_tl_ok
private def d869 : DesubTree := BS 0 d869_l0
private theorem d869_ok : checkDesubTree certSigmaS10Tbl st_3551 A0 d869 = true := checkDesubTree_branchS_of rfl d869_l0_ok
private theorem st_3551_ok : ∃ st mv, certSigmaS10Tbl.get 3551 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3551) (mv := MD d869) rfl (checkSigmaMove_desub_of rfl d869_ok)

private def sl8 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3762 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2352 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 3552 sl8 = true := rfl

private def st_3553 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d877_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d877_tl_ok : checkDesubChildren certSigmaS10Tbl st_3553 A0 0 T 1 d877_tl = true := rfl
private def d878_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 791 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 793 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d878_tl_ok : checkDesubChildren certSigmaS10Tbl st_3553 (A0.setS 0 0) 1 F 6 d878_tl = true := rfl
private def d879 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 790 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 792 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d879_ok : checkDesubTree certSigmaS10Tbl st_3553 ((A0.setS 0 0).setP 1 5) d879 = true := rfl
private def d878_l5 : List DesubTree := d879 :: d878_tl
private theorem d878_l5_ok : checkDesubChildren certSigmaS10Tbl st_3553 (A0.setS 0 0) 1 F 5 d878_l5 = true := checkDesubChildren_cons_of d879_ok d878_tl_ok
private def d880 : DesubTree := (DG 3 1)
private theorem d880_ok : checkDesubTree certSigmaS10Tbl st_3553 ((A0.setS 0 0).setP 1 4) d880 = true := rfl
private def d878_l4 : List DesubTree := d880 :: d878_l5
private theorem d878_l4_ok : checkDesubChildren certSigmaS10Tbl st_3553 (A0.setS 0 0) 1 F 4 d878_l4 = true := checkDesubChildren_cons_of d880_ok d878_l5_ok
private def d881 : DesubTree := (DG 3 1)
private theorem d881_ok : checkDesubTree certSigmaS10Tbl st_3553 ((A0.setS 0 0).setP 1 3) d881 = true := rfl
private def d878_l3 : List DesubTree := d881 :: d878_l4
private theorem d878_l3_ok : checkDesubChildren certSigmaS10Tbl st_3553 (A0.setS 0 0) 1 F 3 d878_l3 = true := checkDesubChildren_cons_of d881_ok d878_l4_ok
private def d882 : DesubTree := (DG 3 1)
private theorem d882_ok : checkDesubTree certSigmaS10Tbl st_3553 ((A0.setS 0 0).setP 1 2) d882 = true := rfl
private def d878_l2 : List DesubTree := d882 :: d878_l3
private theorem d878_l2_ok : checkDesubChildren certSigmaS10Tbl st_3553 (A0.setS 0 0) 1 F 2 d878_l2 = true := checkDesubChildren_cons_of d882_ok d878_l3_ok
private def d883 : DesubTree := (DG 3 1)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl st_3553 ((A0.setS 0 0).setP 1 1) d883 = true := rfl
private def d878_l1 : List DesubTree := d883 :: d878_l2
private theorem d878_l1_ok : checkDesubChildren certSigmaS10Tbl st_3553 (A0.setS 0 0) 1 F 1 d878_l1 = true := checkDesubChildren_cons_of d883_ok d878_l2_ok
private def d884 : DesubTree := (DG 3 1)
private theorem d884_ok : checkDesubTree certSigmaS10Tbl st_3553 ((A0.setS 0 0).setP 1 0) d884 = true := rfl
private def d878_l0 : List DesubTree := d884 :: d878_l1
private theorem d878_l0_ok : checkDesubChildren certSigmaS10Tbl st_3553 (A0.setS 0 0) 1 F 0 d878_l0 = true := checkDesubChildren_cons_of d884_ok d878_l1_ok
private def d878 : DesubTree := BP 1 d878_l0
private theorem d878_ok : checkDesubTree certSigmaS10Tbl st_3553 (A0.setS 0 0) d878 = true := checkDesubTree_branchP_of rfl d878_l0_ok
private def d877_l0 : List DesubTree := d878 :: d877_tl
private theorem d877_l0_ok : checkDesubChildren certSigmaS10Tbl st_3553 A0 0 T 0 d877_l0 = true := checkDesubChildren_cons_of d878_ok d877_tl_ok
private def d877 : DesubTree := BS 0 d877_l0
private theorem d877_ok : checkDesubTree certSigmaS10Tbl st_3553 A0 d877 = true := checkDesubTree_branchS_of rfl d877_l0_ok
private theorem st_3553_ok : ∃ st mv, certSigmaS10Tbl.get 3553 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3553) (mv := MD d877) rfl (checkSigmaMove_desub_of rfl d877_ok)

private def sl9 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3763 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3764 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 3554 sl9 = true := rfl

private def st_3555 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d885_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d885_tl_ok : checkDesubChildren certSigmaS10Tbl st_3555 A0 0 T 1 d885_tl = true := rfl
private def d886_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1474 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3765 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d886_tl_ok : checkDesubChildren certSigmaS10Tbl st_3555 (A0.setS 0 0) 1 F 6 d886_tl = true := rfl
private def d887 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 1466 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1478 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d887_ok : checkDesubTree certSigmaS10Tbl st_3555 ((A0.setS 0 0).setP 1 5) d887 = true := rfl
private def d886_l5 : List DesubTree := d887 :: d886_tl
private theorem d886_l5_ok : checkDesubChildren certSigmaS10Tbl st_3555 (A0.setS 0 0) 1 F 5 d886_l5 = true := checkDesubChildren_cons_of d887_ok d886_tl_ok
private def d888 : DesubTree := (DG 3 1)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl st_3555 ((A0.setS 0 0).setP 1 4) d888 = true := rfl
private def d886_l4 : List DesubTree := d888 :: d886_l5
private theorem d886_l4_ok : checkDesubChildren certSigmaS10Tbl st_3555 (A0.setS 0 0) 1 F 4 d886_l4 = true := checkDesubChildren_cons_of d888_ok d886_l5_ok
private def d889 : DesubTree := (DG 3 1)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl st_3555 ((A0.setS 0 0).setP 1 3) d889 = true := rfl
private def d886_l3 : List DesubTree := d889 :: d886_l4
private theorem d886_l3_ok : checkDesubChildren certSigmaS10Tbl st_3555 (A0.setS 0 0) 1 F 3 d886_l3 = true := checkDesubChildren_cons_of d889_ok d886_l4_ok
private def d890 : DesubTree := (DG 3 1)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl st_3555 ((A0.setS 0 0).setP 1 2) d890 = true := rfl
private def d886_l2 : List DesubTree := d890 :: d886_l3
private theorem d886_l2_ok : checkDesubChildren certSigmaS10Tbl st_3555 (A0.setS 0 0) 1 F 2 d886_l2 = true := checkDesubChildren_cons_of d890_ok d886_l3_ok
private def d891 : DesubTree := (DG 3 1)
private theorem d891_ok : checkDesubTree certSigmaS10Tbl st_3555 ((A0.setS 0 0).setP 1 1) d891 = true := rfl
private def d886_l1 : List DesubTree := d891 :: d886_l2
private theorem d886_l1_ok : checkDesubChildren certSigmaS10Tbl st_3555 (A0.setS 0 0) 1 F 1 d886_l1 = true := checkDesubChildren_cons_of d891_ok d886_l2_ok
private def d892 : DesubTree := (DG 3 1)
private theorem d892_ok : checkDesubTree certSigmaS10Tbl st_3555 ((A0.setS 0 0).setP 1 0) d892 = true := rfl
private def d886_l0 : List DesubTree := d892 :: d886_l1
private theorem d886_l0_ok : checkDesubChildren certSigmaS10Tbl st_3555 (A0.setS 0 0) 1 F 0 d886_l0 = true := checkDesubChildren_cons_of d892_ok d886_l1_ok
private def d886 : DesubTree := BP 1 d886_l0
private theorem d886_ok : checkDesubTree certSigmaS10Tbl st_3555 (A0.setS 0 0) d886 = true := checkDesubTree_branchP_of rfl d886_l0_ok
private def d885_l0 : List DesubTree := d886 :: d885_tl
private theorem d885_l0_ok : checkDesubChildren certSigmaS10Tbl st_3555 A0 0 T 0 d885_l0 = true := checkDesubChildren_cons_of d886_ok d885_tl_ok
private def d885 : DesubTree := BS 0 d885_l0
private theorem d885_ok : checkDesubTree certSigmaS10Tbl st_3555 A0 d885 = true := checkDesubTree_branchS_of rfl d885_l0_ok
private theorem st_3555_ok : ∃ st mv, certSigmaS10Tbl.get 3555 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3555) (mv := MD d885) rfl (checkSigmaMove_desub_of rfl d885_ok)

private def sl10 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3766 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3767 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])),
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3768 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3769 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 3556 sl10 = true := rfl

private def st_3558 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T])] 7)
private def d893_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d893_tl_ok : checkDesubChildren certSigmaS10Tbl st_3558 A0 0 T 1 d893_tl = true := rfl
private def d894_tl : List DesubTree := []
private theorem d894_tl_ok : checkDesubChildren certSigmaS10Tbl st_3558 (A0.setS 0 0) 1 F 9 d894_tl = true := rfl
private def d895_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DN (SW 3813 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d895_tl_ok : checkDesubChildren certSigmaS10Tbl st_3558 ((A0.setS 0 0).setP 1 8) 2 T 0 d895_tl = true := rfl
private def d895 : DesubTree := BS 2 d895_tl
private theorem d895_ok : checkDesubTree certSigmaS10Tbl st_3558 ((A0.setS 0 0).setP 1 8) d895 = true := checkDesubTree_branchS_of rfl d895_tl_ok
private def d894_l8 : List DesubTree := d895 :: d894_tl
private theorem d894_l8_ok : checkDesubChildren certSigmaS10Tbl st_3558 (A0.setS 0 0) 1 F 8 d894_l8 = true := checkDesubChildren_cons_of d895_ok d894_tl_ok
private def d896 : DesubTree := (DG 2 1)
private theorem d896_ok : checkDesubTree certSigmaS10Tbl st_3558 ((A0.setS 0 0).setP 1 7) d896 = true := rfl
private def d894_l7 : List DesubTree := d896 :: d894_l8
private theorem d894_l7_ok : checkDesubChildren certSigmaS10Tbl st_3558 (A0.setS 0 0) 1 F 7 d894_l7 = true := checkDesubChildren_cons_of d896_ok d894_l8_ok
private def d897 : DesubTree := (DG 2 1)
private theorem d897_ok : checkDesubTree certSigmaS10Tbl st_3558 ((A0.setS 0 0).setP 1 6) d897 = true := rfl
private def d894_l6 : List DesubTree := d897 :: d894_l7
private theorem d894_l6_ok : checkDesubChildren certSigmaS10Tbl st_3558 (A0.setS 0 0) 1 F 6 d894_l6 = true := checkDesubChildren_cons_of d897_ok d894_l7_ok
private def d898 : DesubTree := (DR 4)
private theorem d898_ok : checkDesubTree certSigmaS10Tbl st_3558 ((A0.setS 0 0).setP 1 5) d898 = true := rfl
private def d894_l5 : List DesubTree := d898 :: d894_l6
private theorem d894_l5_ok : checkDesubChildren certSigmaS10Tbl st_3558 (A0.setS 0 0) 1 F 5 d894_l5 = true := checkDesubChildren_cons_of d898_ok d894_l6_ok
private def d899 : DesubTree := (DG 2 1)
private theorem d899_ok : checkDesubTree certSigmaS10Tbl st_3558 ((A0.setS 0 0).setP 1 4) d899 = true := rfl
private def d894_l4 : List DesubTree := d899 :: d894_l5
private theorem d894_l4_ok : checkDesubChildren certSigmaS10Tbl st_3558 (A0.setS 0 0) 1 F 4 d894_l4 = true := checkDesubChildren_cons_of d899_ok d894_l5_ok
private def d900 : DesubTree := (DG 2 1)
private theorem d900_ok : checkDesubTree certSigmaS10Tbl st_3558 ((A0.setS 0 0).setP 1 3) d900 = true := rfl
private def d894_l3 : List DesubTree := d900 :: d894_l4
private theorem d894_l3_ok : checkDesubChildren certSigmaS10Tbl st_3558 (A0.setS 0 0) 1 F 3 d894_l3 = true := checkDesubChildren_cons_of d900_ok d894_l4_ok
private def d901 : DesubTree := (DG 2 1)
private theorem d901_ok : checkDesubTree certSigmaS10Tbl st_3558 ((A0.setS 0 0).setP 1 2) d901 = true := rfl
private def d894_l2 : List DesubTree := d901 :: d894_l3
private theorem d894_l2_ok : checkDesubChildren certSigmaS10Tbl st_3558 (A0.setS 0 0) 1 F 2 d894_l2 = true := checkDesubChildren_cons_of d901_ok d894_l3_ok
private def d902 : DesubTree := (DG 2 1)
private theorem d902_ok : checkDesubTree certSigmaS10Tbl st_3558 ((A0.setS 0 0).setP 1 1) d902 = true := rfl
private def d894_l1 : List DesubTree := d902 :: d894_l2
private theorem d894_l1_ok : checkDesubChildren certSigmaS10Tbl st_3558 (A0.setS 0 0) 1 F 1 d894_l1 = true := checkDesubChildren_cons_of d902_ok d894_l2_ok
private def d903 : DesubTree := (DG 2 1)
private theorem d903_ok : checkDesubTree certSigmaS10Tbl st_3558 ((A0.setS 0 0).setP 1 0) d903 = true := rfl
private def d894_l0 : List DesubTree := d903 :: d894_l1
private theorem d894_l0_ok : checkDesubChildren certSigmaS10Tbl st_3558 (A0.setS 0 0) 1 F 0 d894_l0 = true := checkDesubChildren_cons_of d903_ok d894_l1_ok
private def d894 : DesubTree := BP 1 d894_l0
private theorem d894_ok : checkDesubTree certSigmaS10Tbl st_3558 (A0.setS 0 0) d894 = true := checkDesubTree_branchP_of rfl d894_l0_ok
private def d893_l0 : List DesubTree := d894 :: d893_tl
private theorem d893_l0_ok : checkDesubChildren certSigmaS10Tbl st_3558 A0 0 T 0 d893_l0 = true := checkDesubChildren_cons_of d894_ok d893_tl_ok
private def d893 : DesubTree := BS 0 d893_l0
private theorem d893_ok : checkDesubTree certSigmaS10Tbl st_3558 A0 d893 = true := checkDesubTree_branchS_of rfl d893_l0_ok
private theorem st_3558_ok : ∃ st mv, certSigmaS10Tbl.get 3558 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3558) (mv := MD d893) rfl (checkSigmaMove_desub_of rfl d893_ok)

private def st_3559 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d904_tl : List DesubTree := [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3814 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d904_tl_ok : checkDesubChildren certSigmaS10Tbl st_3559 A0 0 T 0 d904_tl = true := rfl
private def d904 : DesubTree := BS 0 d904_tl
private theorem d904_ok : checkDesubTree certSigmaS10Tbl st_3559 A0 d904 = true := checkDesubTree_branchS_of rfl d904_tl_ok
private theorem st_3559_ok : ∃ st mv, certSigmaS10Tbl.get 3559 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3559) (mv := MD d904) rfl (checkSigmaMove_desub_of rfl d904_ok)

private def st_3560 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d905_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DR 5),(DG 4 1),(DG 4 1),(DN (SW 3815 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d905_tl_ok : checkDesubChildren certSigmaS10Tbl st_3560 A0 0 T 0 d905_tl = true := rfl
private def d905 : DesubTree := BS 0 d905_tl
private theorem d905_ok : checkDesubTree certSigmaS10Tbl st_3560 A0 d905 = true := checkDesubTree_branchS_of rfl d905_tl_ok
private theorem st_3560_ok : ∃ st mv, certSigmaS10Tbl.get 3560 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3560) (mv := MD d905) rfl (checkSigmaMove_desub_of rfl d905_ok)

private def st_3561 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d906_tl : List DesubTree := [(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3816 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d906_tl_ok : checkDesubChildren certSigmaS10Tbl st_3561 A0 0 T 0 d906_tl = true := rfl
private def d906 : DesubTree := BS 0 d906_tl
private theorem d906_ok : checkDesubTree certSigmaS10Tbl st_3561 A0 d906 = true := checkDesubTree_branchS_of rfl d906_tl_ok
private theorem st_3561_ok : ∃ st mv, certSigmaS10Tbl.get 3561 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3561) (mv := MD d906) rfl (checkSigmaMove_desub_of rfl d906_ok)

private def st_3562 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 7)
private def d907_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d907_tl_ok : checkDesubChildren certSigmaS10Tbl st_3562 A0 0 T 1 d907_tl = true := rfl
private def d908_tl : List DesubTree := []
private theorem d908_tl_ok : checkDesubChildren certSigmaS10Tbl st_3562 (A0.setS 0 0) 1 F 9 d908_tl = true := rfl
private def d909_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d909_tl_ok : checkDesubChildren certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 8) 2 T 1 d909_tl = true := rfl
private def d910_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1206 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 1219 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d910_tl_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d910_tl = true := rfl
private def d911 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1167 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DN (SW 1180 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d911_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d911 = true := rfl
private def d910_l5 : List DesubTree := d911 :: d910_tl
private theorem d910_l5_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d910_l5 = true := checkDesubChildren_cons_of d911_ok d910_tl_ok
private def d912 : DesubTree := (DR 0)
private theorem d912_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d912 = true := rfl
private def d910_l4 : List DesubTree := d912 :: d910_l5
private theorem d910_l4_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d910_l4 = true := checkDesubChildren_cons_of d912_ok d910_l5_ok
private def d913 : DesubTree := (DR 0)
private theorem d913_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d913 = true := rfl
private def d910_l3 : List DesubTree := d913 :: d910_l4
private theorem d910_l3_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d910_l3 = true := checkDesubChildren_cons_of d913_ok d910_l4_ok
private def d914 : DesubTree := (DR 0)
private theorem d914_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d914 = true := rfl
private def d910_l2 : List DesubTree := d914 :: d910_l3
private theorem d910_l2_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d910_l2 = true := checkDesubChildren_cons_of d914_ok d910_l3_ok
private def d915 : DesubTree := (DR 0)
private theorem d915_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d915 = true := rfl
private def d910_l1 : List DesubTree := d915 :: d910_l2
private theorem d910_l1_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d910_l1 = true := checkDesubChildren_cons_of d915_ok d910_l2_ok
private def d916 : DesubTree := (DR 0)
private theorem d916_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d916 = true := rfl
private def d910_l0 : List DesubTree := d916 :: d910_l1
private theorem d910_l0_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d910_l0 = true := checkDesubChildren_cons_of d916_ok d910_l1_ok
private def d910 : DesubTree := BP 0 d910_l0
private theorem d910_ok : checkDesubTree certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 8).setS 2 0) d910 = true := checkDesubTree_branchP_of rfl d910_l0_ok
private def d909_l0 : List DesubTree := d910 :: d909_tl
private theorem d909_l0_ok : checkDesubChildren certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 8) 2 T 0 d909_l0 = true := checkDesubChildren_cons_of d910_ok d909_tl_ok
private def d909 : DesubTree := BS 2 d909_l0
private theorem d909_ok : checkDesubTree certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 8) d909 = true := checkDesubTree_branchS_of rfl d909_l0_ok
private def d908_l8 : List DesubTree := d909 :: d908_tl
private theorem d908_l8_ok : checkDesubChildren certSigmaS10Tbl st_3562 (A0.setS 0 0) 1 F 8 d908_l8 = true := checkDesubChildren_cons_of d909_ok d908_tl_ok
private def d917 : DesubTree := (DG 2 1)
private theorem d917_ok : checkDesubTree certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 7) d917 = true := rfl
private def d908_l7 : List DesubTree := d917 :: d908_l8
private theorem d908_l7_ok : checkDesubChildren certSigmaS10Tbl st_3562 (A0.setS 0 0) 1 F 7 d908_l7 = true := checkDesubChildren_cons_of d917_ok d908_l8_ok
private def d918 : DesubTree := (DG 2 1)
private theorem d918_ok : checkDesubTree certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 6) d918 = true := rfl
private def d908_l6 : List DesubTree := d918 :: d908_l7
private theorem d908_l6_ok : checkDesubChildren certSigmaS10Tbl st_3562 (A0.setS 0 0) 1 F 6 d908_l6 = true := checkDesubChildren_cons_of d918_ok d908_l7_ok
private def d919_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d919_tl_ok : checkDesubChildren certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 5) 2 T 1 d919_tl = true := rfl
private def d920_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1193 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 3772 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d920_tl_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d920_tl = true := rfl
private def d921 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DN (SW 3771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d921_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d921 = true := rfl
private def d920_l5 : List DesubTree := d921 :: d920_tl
private theorem d920_l5_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d920_l5 = true := checkDesubChildren_cons_of d921_ok d920_tl_ok
private def d922 : DesubTree := (DR 0)
private theorem d922_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d922 = true := rfl
private def d920_l4 : List DesubTree := d922 :: d920_l5
private theorem d920_l4_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d920_l4 = true := checkDesubChildren_cons_of d922_ok d920_l5_ok
private def d923 : DesubTree := (DR 0)
private theorem d923_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d923 = true := rfl
private def d920_l3 : List DesubTree := d923 :: d920_l4
private theorem d920_l3_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d920_l3 = true := checkDesubChildren_cons_of d923_ok d920_l4_ok
private def d924 : DesubTree := (DR 0)
private theorem d924_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d924 = true := rfl
private def d920_l2 : List DesubTree := d924 :: d920_l3
private theorem d920_l2_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d920_l2 = true := checkDesubChildren_cons_of d924_ok d920_l3_ok
private def d925 : DesubTree := (DR 0)
private theorem d925_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d925 = true := rfl
private def d920_l1 : List DesubTree := d925 :: d920_l2
private theorem d920_l1_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d920_l1 = true := checkDesubChildren_cons_of d925_ok d920_l2_ok
private def d926 : DesubTree := (DR 0)
private theorem d926_ok : checkDesubTree certSigmaS10Tbl st_3562 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d926 = true := rfl
private def d920_l0 : List DesubTree := d926 :: d920_l1
private theorem d920_l0_ok : checkDesubChildren certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d920_l0 = true := checkDesubChildren_cons_of d926_ok d920_l1_ok
private def d920 : DesubTree := BP 0 d920_l0
private theorem d920_ok : checkDesubTree certSigmaS10Tbl st_3562 (((A0.setS 0 0).setP 1 5).setS 2 0) d920 = true := checkDesubTree_branchP_of rfl d920_l0_ok
private def d919_l0 : List DesubTree := d920 :: d919_tl
private theorem d919_l0_ok : checkDesubChildren certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 5) 2 T 0 d919_l0 = true := checkDesubChildren_cons_of d920_ok d919_tl_ok
private def d919 : DesubTree := BS 2 d919_l0
private theorem d919_ok : checkDesubTree certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 5) d919 = true := checkDesubTree_branchS_of rfl d919_l0_ok
private def d908_l5 : List DesubTree := d919 :: d908_l6
private theorem d908_l5_ok : checkDesubChildren certSigmaS10Tbl st_3562 (A0.setS 0 0) 1 F 5 d908_l5 = true := checkDesubChildren_cons_of d919_ok d908_l6_ok
private def d927 : DesubTree := (DG 2 1)
private theorem d927_ok : checkDesubTree certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 4) d927 = true := rfl
private def d908_l4 : List DesubTree := d927 :: d908_l5
private theorem d908_l4_ok : checkDesubChildren certSigmaS10Tbl st_3562 (A0.setS 0 0) 1 F 4 d908_l4 = true := checkDesubChildren_cons_of d927_ok d908_l5_ok
private def d928 : DesubTree := (DG 2 1)
private theorem d928_ok : checkDesubTree certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 3) d928 = true := rfl
private def d908_l3 : List DesubTree := d928 :: d908_l4
private theorem d908_l3_ok : checkDesubChildren certSigmaS10Tbl st_3562 (A0.setS 0 0) 1 F 3 d908_l3 = true := checkDesubChildren_cons_of d928_ok d908_l4_ok
private def d929 : DesubTree := (DG 2 1)
private theorem d929_ok : checkDesubTree certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 2) d929 = true := rfl
private def d908_l2 : List DesubTree := d929 :: d908_l3
private theorem d908_l2_ok : checkDesubChildren certSigmaS10Tbl st_3562 (A0.setS 0 0) 1 F 2 d908_l2 = true := checkDesubChildren_cons_of d929_ok d908_l3_ok
private def d930 : DesubTree := (DG 2 1)
private theorem d930_ok : checkDesubTree certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 1) d930 = true := rfl
private def d908_l1 : List DesubTree := d930 :: d908_l2
private theorem d908_l1_ok : checkDesubChildren certSigmaS10Tbl st_3562 (A0.setS 0 0) 1 F 1 d908_l1 = true := checkDesubChildren_cons_of d930_ok d908_l2_ok
private def d931 : DesubTree := (DG 2 1)
private theorem d931_ok : checkDesubTree certSigmaS10Tbl st_3562 ((A0.setS 0 0).setP 1 0) d931 = true := rfl
private def d908_l0 : List DesubTree := d931 :: d908_l1
private theorem d908_l0_ok : checkDesubChildren certSigmaS10Tbl st_3562 (A0.setS 0 0) 1 F 0 d908_l0 = true := checkDesubChildren_cons_of d931_ok d908_l1_ok
private def d908 : DesubTree := BP 1 d908_l0
private theorem d908_ok : checkDesubTree certSigmaS10Tbl st_3562 (A0.setS 0 0) d908 = true := checkDesubTree_branchP_of rfl d908_l0_ok
private def d907_l0 : List DesubTree := d908 :: d907_tl
private theorem d907_l0_ok : checkDesubChildren certSigmaS10Tbl st_3562 A0 0 T 0 d907_l0 = true := checkDesubChildren_cons_of d908_ok d907_tl_ok
private def d907 : DesubTree := BS 0 d907_l0
private theorem d907_ok : checkDesubTree certSigmaS10Tbl st_3562 A0 d907 = true := checkDesubTree_branchS_of rfl d907_l0_ok
private theorem st_3562_ok : ∃ st mv, certSigmaS10Tbl.get 3562 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3562) (mv := MD d907) rfl (checkSigmaMove_desub_of rfl d907_ok)

private def st_3563 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d932_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d932_tl_ok : checkDesubChildren certSigmaS10Tbl st_3563 A0 0 T 1 d932_tl = true := rfl
private def d933_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3774 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1388 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d933_tl_ok : checkDesubChildren certSigmaS10Tbl st_3563 (A0.setS 0 0) 1 F 6 d933_tl = true := rfl
private def d934 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 1384 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d934_ok : checkDesubTree certSigmaS10Tbl st_3563 ((A0.setS 0 0).setP 1 5) d934 = true := rfl
private def d933_l5 : List DesubTree := d934 :: d933_tl
private theorem d933_l5_ok : checkDesubChildren certSigmaS10Tbl st_3563 (A0.setS 0 0) 1 F 5 d933_l5 = true := checkDesubChildren_cons_of d934_ok d933_tl_ok
private def d935 : DesubTree := (DG 3 1)
private theorem d935_ok : checkDesubTree certSigmaS10Tbl st_3563 ((A0.setS 0 0).setP 1 4) d935 = true := rfl
private def d933_l4 : List DesubTree := d935 :: d933_l5
private theorem d933_l4_ok : checkDesubChildren certSigmaS10Tbl st_3563 (A0.setS 0 0) 1 F 4 d933_l4 = true := checkDesubChildren_cons_of d935_ok d933_l5_ok
private def d936 : DesubTree := (DG 3 1)
private theorem d936_ok : checkDesubTree certSigmaS10Tbl st_3563 ((A0.setS 0 0).setP 1 3) d936 = true := rfl
private def d933_l3 : List DesubTree := d936 :: d933_l4
private theorem d933_l3_ok : checkDesubChildren certSigmaS10Tbl st_3563 (A0.setS 0 0) 1 F 3 d933_l3 = true := checkDesubChildren_cons_of d936_ok d933_l4_ok
private def d937 : DesubTree := (DG 3 1)
private theorem d937_ok : checkDesubTree certSigmaS10Tbl st_3563 ((A0.setS 0 0).setP 1 2) d937 = true := rfl
private def d933_l2 : List DesubTree := d937 :: d933_l3
private theorem d933_l2_ok : checkDesubChildren certSigmaS10Tbl st_3563 (A0.setS 0 0) 1 F 2 d933_l2 = true := checkDesubChildren_cons_of d937_ok d933_l3_ok
private def d938 : DesubTree := (DG 3 1)
private theorem d938_ok : checkDesubTree certSigmaS10Tbl st_3563 ((A0.setS 0 0).setP 1 1) d938 = true := rfl
private def d933_l1 : List DesubTree := d938 :: d933_l2
private theorem d933_l1_ok : checkDesubChildren certSigmaS10Tbl st_3563 (A0.setS 0 0) 1 F 1 d933_l1 = true := checkDesubChildren_cons_of d938_ok d933_l2_ok
private def d939 : DesubTree := (DG 3 1)
private theorem d939_ok : checkDesubTree certSigmaS10Tbl st_3563 ((A0.setS 0 0).setP 1 0) d939 = true := rfl
private def d933_l0 : List DesubTree := d939 :: d933_l1
private theorem d933_l0_ok : checkDesubChildren certSigmaS10Tbl st_3563 (A0.setS 0 0) 1 F 0 d933_l0 = true := checkDesubChildren_cons_of d939_ok d933_l1_ok
private def d933 : DesubTree := BP 1 d933_l0
private theorem d933_ok : checkDesubTree certSigmaS10Tbl st_3563 (A0.setS 0 0) d933 = true := checkDesubTree_branchP_of rfl d933_l0_ok
private def d932_l0 : List DesubTree := d933 :: d932_tl
private theorem d932_l0_ok : checkDesubChildren certSigmaS10Tbl st_3563 A0 0 T 0 d932_l0 = true := checkDesubChildren_cons_of d933_ok d932_tl_ok
private def d932 : DesubTree := BS 0 d932_l0
private theorem d932_ok : checkDesubTree certSigmaS10Tbl st_3563 A0 d932 = true := checkDesubTree_branchS_of rfl d932_l0_ok
private theorem st_3563_ok : ∃ st mv, certSigmaS10Tbl.get 3563 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3563) (mv := MD d932) rfl (checkSigmaMove_desub_of rfl d932_ok)

private def st_3564 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d940_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d940_tl_ok : checkDesubChildren certSigmaS10Tbl st_3564 A0 0 T 1 d940_tl = true := rfl
private def d941_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3776 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3778 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d941_tl_ok : checkDesubChildren certSigmaS10Tbl st_3564 (A0.setS 0 0) 1 F 6 d941_tl = true := rfl
private def d942 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3775 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3777 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d942_ok : checkDesubTree certSigmaS10Tbl st_3564 ((A0.setS 0 0).setP 1 5) d942 = true := rfl
private def d941_l5 : List DesubTree := d942 :: d941_tl
private theorem d941_l5_ok : checkDesubChildren certSigmaS10Tbl st_3564 (A0.setS 0 0) 1 F 5 d941_l5 = true := checkDesubChildren_cons_of d942_ok d941_tl_ok
private def d943 : DesubTree := (DG 3 1)
private theorem d943_ok : checkDesubTree certSigmaS10Tbl st_3564 ((A0.setS 0 0).setP 1 4) d943 = true := rfl
private def d941_l4 : List DesubTree := d943 :: d941_l5
private theorem d941_l4_ok : checkDesubChildren certSigmaS10Tbl st_3564 (A0.setS 0 0) 1 F 4 d941_l4 = true := checkDesubChildren_cons_of d943_ok d941_l5_ok
private def d944 : DesubTree := (DG 3 1)
private theorem d944_ok : checkDesubTree certSigmaS10Tbl st_3564 ((A0.setS 0 0).setP 1 3) d944 = true := rfl
private def d941_l3 : List DesubTree := d944 :: d941_l4
private theorem d941_l3_ok : checkDesubChildren certSigmaS10Tbl st_3564 (A0.setS 0 0) 1 F 3 d941_l3 = true := checkDesubChildren_cons_of d944_ok d941_l4_ok
private def d945 : DesubTree := (DG 3 1)
private theorem d945_ok : checkDesubTree certSigmaS10Tbl st_3564 ((A0.setS 0 0).setP 1 2) d945 = true := rfl
private def d941_l2 : List DesubTree := d945 :: d941_l3
private theorem d941_l2_ok : checkDesubChildren certSigmaS10Tbl st_3564 (A0.setS 0 0) 1 F 2 d941_l2 = true := checkDesubChildren_cons_of d945_ok d941_l3_ok
private def d946 : DesubTree := (DG 3 1)
private theorem d946_ok : checkDesubTree certSigmaS10Tbl st_3564 ((A0.setS 0 0).setP 1 1) d946 = true := rfl
private def d941_l1 : List DesubTree := d946 :: d941_l2
private theorem d941_l1_ok : checkDesubChildren certSigmaS10Tbl st_3564 (A0.setS 0 0) 1 F 1 d941_l1 = true := checkDesubChildren_cons_of d946_ok d941_l2_ok
private def d947 : DesubTree := (DG 3 1)
private theorem d947_ok : checkDesubTree certSigmaS10Tbl st_3564 ((A0.setS 0 0).setP 1 0) d947 = true := rfl
private def d941_l0 : List DesubTree := d947 :: d941_l1
private theorem d941_l0_ok : checkDesubChildren certSigmaS10Tbl st_3564 (A0.setS 0 0) 1 F 0 d941_l0 = true := checkDesubChildren_cons_of d947_ok d941_l1_ok
private def d941 : DesubTree := BP 1 d941_l0
private theorem d941_ok : checkDesubTree certSigmaS10Tbl st_3564 (A0.setS 0 0) d941 = true := checkDesubTree_branchP_of rfl d941_l0_ok
private def d940_l0 : List DesubTree := d941 :: d940_tl
private theorem d940_l0_ok : checkDesubChildren certSigmaS10Tbl st_3564 A0 0 T 0 d940_l0 = true := checkDesubChildren_cons_of d941_ok d940_tl_ok
private def d940 : DesubTree := BS 0 d940_l0
private theorem d940_ok : checkDesubTree certSigmaS10Tbl st_3564 A0 d940 = true := checkDesubTree_branchS_of rfl d940_l0_ok
private theorem st_3564_ok : ∃ st mv, certSigmaS10Tbl.get 3564 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3564) (mv := MD d940) rfl (checkSigmaMove_desub_of rfl d940_ok)

private def st_3565 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d948_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d948_tl_ok : checkDesubChildren certSigmaS10Tbl st_3565 A0 0 T 1 d948_tl = true := rfl
private def d949_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3781 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 3782 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d949_tl_ok : checkDesubChildren certSigmaS10Tbl st_3565 (A0.setS 0 0) 0 F 6 d949_tl = true := rfl
private def d950 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3779 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 3780 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d950_ok : checkDesubTree certSigmaS10Tbl st_3565 ((A0.setS 0 0).setP 0 5) d950 = true := rfl
private def d949_l5 : List DesubTree := d950 :: d949_tl
private theorem d949_l5_ok : checkDesubChildren certSigmaS10Tbl st_3565 (A0.setS 0 0) 0 F 5 d949_l5 = true := checkDesubChildren_cons_of d950_ok d949_tl_ok
private def d951 : DesubTree := (DR 0)
private theorem d951_ok : checkDesubTree certSigmaS10Tbl st_3565 ((A0.setS 0 0).setP 0 4) d951 = true := rfl
private def d949_l4 : List DesubTree := d951 :: d949_l5
private theorem d949_l4_ok : checkDesubChildren certSigmaS10Tbl st_3565 (A0.setS 0 0) 0 F 4 d949_l4 = true := checkDesubChildren_cons_of d951_ok d949_l5_ok
private def d952 : DesubTree := (DR 0)
private theorem d952_ok : checkDesubTree certSigmaS10Tbl st_3565 ((A0.setS 0 0).setP 0 3) d952 = true := rfl
private def d949_l3 : List DesubTree := d952 :: d949_l4
private theorem d949_l3_ok : checkDesubChildren certSigmaS10Tbl st_3565 (A0.setS 0 0) 0 F 3 d949_l3 = true := checkDesubChildren_cons_of d952_ok d949_l4_ok
private def d953 : DesubTree := (DR 0)
private theorem d953_ok : checkDesubTree certSigmaS10Tbl st_3565 ((A0.setS 0 0).setP 0 2) d953 = true := rfl
private def d949_l2 : List DesubTree := d953 :: d949_l3
private theorem d949_l2_ok : checkDesubChildren certSigmaS10Tbl st_3565 (A0.setS 0 0) 0 F 2 d949_l2 = true := checkDesubChildren_cons_of d953_ok d949_l3_ok
private def d954 : DesubTree := (DR 0)
private theorem d954_ok : checkDesubTree certSigmaS10Tbl st_3565 ((A0.setS 0 0).setP 0 1) d954 = true := rfl
private def d949_l1 : List DesubTree := d954 :: d949_l2
private theorem d949_l1_ok : checkDesubChildren certSigmaS10Tbl st_3565 (A0.setS 0 0) 0 F 1 d949_l1 = true := checkDesubChildren_cons_of d954_ok d949_l2_ok
private def d955 : DesubTree := (DR 0)
private theorem d955_ok : checkDesubTree certSigmaS10Tbl st_3565 ((A0.setS 0 0).setP 0 0) d955 = true := rfl
private def d949_l0 : List DesubTree := d955 :: d949_l1
private theorem d949_l0_ok : checkDesubChildren certSigmaS10Tbl st_3565 (A0.setS 0 0) 0 F 0 d949_l0 = true := checkDesubChildren_cons_of d955_ok d949_l1_ok
private def d949 : DesubTree := BP 0 d949_l0
private theorem d949_ok : checkDesubTree certSigmaS10Tbl st_3565 (A0.setS 0 0) d949 = true := checkDesubTree_branchP_of rfl d949_l0_ok
private def d948_l0 : List DesubTree := d949 :: d948_tl
private theorem d948_l0_ok : checkDesubChildren certSigmaS10Tbl st_3565 A0 0 T 0 d948_l0 = true := checkDesubChildren_cons_of d949_ok d948_tl_ok
private def d948 : DesubTree := BS 0 d948_l0
private theorem d948_ok : checkDesubTree certSigmaS10Tbl st_3565 A0 d948 = true := checkDesubTree_branchS_of rfl d948_l0_ok
private theorem st_3565_ok : ∃ st mv, certSigmaS10Tbl.get 3565 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3565) (mv := MD d948) rfl (checkSigmaMove_desub_of rfl d948_ok)

private def sl11 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3783 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3784 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 3566 sl11 = true := rfl

private def st_3567 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T])] 3)
private def d956_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d956_tl_ok : checkDesubChildren certSigmaS10Tbl st_3567 A0 0 T 1 d956_tl = true := rfl
private def d957_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 2163 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3787 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d957_tl_ok : checkDesubChildren certSigmaS10Tbl st_3567 (A0.setS 0 0) 1 F 6 d957_tl = true := rfl
private def d958 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3785 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 3786 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d958_ok : checkDesubTree certSigmaS10Tbl st_3567 ((A0.setS 0 0).setP 1 5) d958 = true := rfl
private def d957_l5 : List DesubTree := d958 :: d957_tl
private theorem d957_l5_ok : checkDesubChildren certSigmaS10Tbl st_3567 (A0.setS 0 0) 1 F 5 d957_l5 = true := checkDesubChildren_cons_of d958_ok d957_tl_ok
private def d959 : DesubTree := (DG 3 1)
private theorem d959_ok : checkDesubTree certSigmaS10Tbl st_3567 ((A0.setS 0 0).setP 1 4) d959 = true := rfl
private def d957_l4 : List DesubTree := d959 :: d957_l5
private theorem d957_l4_ok : checkDesubChildren certSigmaS10Tbl st_3567 (A0.setS 0 0) 1 F 4 d957_l4 = true := checkDesubChildren_cons_of d959_ok d957_l5_ok
private def d960 : DesubTree := (DG 3 1)
private theorem d960_ok : checkDesubTree certSigmaS10Tbl st_3567 ((A0.setS 0 0).setP 1 3) d960 = true := rfl
private def d957_l3 : List DesubTree := d960 :: d957_l4
private theorem d957_l3_ok : checkDesubChildren certSigmaS10Tbl st_3567 (A0.setS 0 0) 1 F 3 d957_l3 = true := checkDesubChildren_cons_of d960_ok d957_l4_ok
private def d961 : DesubTree := (DG 3 1)
private theorem d961_ok : checkDesubTree certSigmaS10Tbl st_3567 ((A0.setS 0 0).setP 1 2) d961 = true := rfl
private def d957_l2 : List DesubTree := d961 :: d957_l3
private theorem d957_l2_ok : checkDesubChildren certSigmaS10Tbl st_3567 (A0.setS 0 0) 1 F 2 d957_l2 = true := checkDesubChildren_cons_of d961_ok d957_l3_ok
private def d962 : DesubTree := (DG 3 1)
private theorem d962_ok : checkDesubTree certSigmaS10Tbl st_3567 ((A0.setS 0 0).setP 1 1) d962 = true := rfl
private def d957_l1 : List DesubTree := d962 :: d957_l2
private theorem d957_l1_ok : checkDesubChildren certSigmaS10Tbl st_3567 (A0.setS 0 0) 1 F 1 d957_l1 = true := checkDesubChildren_cons_of d962_ok d957_l2_ok
private def d963 : DesubTree := (DG 3 1)
private theorem d963_ok : checkDesubTree certSigmaS10Tbl st_3567 ((A0.setS 0 0).setP 1 0) d963 = true := rfl
private def d957_l0 : List DesubTree := d963 :: d957_l1
private theorem d957_l0_ok : checkDesubChildren certSigmaS10Tbl st_3567 (A0.setS 0 0) 1 F 0 d957_l0 = true := checkDesubChildren_cons_of d963_ok d957_l1_ok
private def d957 : DesubTree := BP 1 d957_l0
private theorem d957_ok : checkDesubTree certSigmaS10Tbl st_3567 (A0.setS 0 0) d957 = true := checkDesubTree_branchP_of rfl d957_l0_ok
private def d956_l0 : List DesubTree := d957 :: d956_tl
private theorem d956_l0_ok : checkDesubChildren certSigmaS10Tbl st_3567 A0 0 T 0 d956_l0 = true := checkDesubChildren_cons_of d957_ok d956_tl_ok
private def d956 : DesubTree := BS 0 d956_l0
private theorem d956_ok : checkDesubTree certSigmaS10Tbl st_3567 A0 d956 = true := checkDesubTree_branchS_of rfl d956_l0_ok
private theorem st_3567_ok : ∃ st mv, certSigmaS10Tbl.get 3567 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3567) (mv := MD d956) rfl (checkSigmaMove_desub_of rfl d956_ok)

private def sl12 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3788 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 2343 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 3568 sl12 = true := rfl

private def st_3569 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F,T,T,F,F,T]] [] [T])] 7)
private def d964_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d964_tl_ok : checkDesubChildren certSigmaS10Tbl st_3569 A0 0 T 1 d964_tl = true := rfl
private def d965_tl : List DesubTree := []
private theorem d965_tl_ok : checkDesubChildren certSigmaS10Tbl st_3569 (A0.setS 0 0) 1 F 9 d965_tl = true := rfl
private def d966_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d966_tl_ok : checkDesubChildren certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 8) 2 T 1 d966_tl = true := rfl
private def d967_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 803 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 805 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d967_tl_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 6 d967_tl = true := rfl
private def d968 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 799 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DN (SW 801 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d968_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 5) d968 = true := rfl
private def d967_l5 : List DesubTree := d968 :: d967_tl
private theorem d967_l5_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 5 d967_l5 = true := checkDesubChildren_cons_of d968_ok d967_tl_ok
private def d969 : DesubTree := (DR 0)
private theorem d969_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 4) d969 = true := rfl
private def d967_l4 : List DesubTree := d969 :: d967_l5
private theorem d967_l4_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 4 d967_l4 = true := checkDesubChildren_cons_of d969_ok d967_l5_ok
private def d970 : DesubTree := (DR 0)
private theorem d970_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 3) d970 = true := rfl
private def d967_l3 : List DesubTree := d970 :: d967_l4
private theorem d967_l3_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 3 d967_l3 = true := checkDesubChildren_cons_of d970_ok d967_l4_ok
private def d971 : DesubTree := (DR 0)
private theorem d971_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 2) d971 = true := rfl
private def d967_l2 : List DesubTree := d971 :: d967_l3
private theorem d967_l2_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 2 d967_l2 = true := checkDesubChildren_cons_of d971_ok d967_l3_ok
private def d972 : DesubTree := (DR 0)
private theorem d972_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 1) d972 = true := rfl
private def d967_l1 : List DesubTree := d972 :: d967_l2
private theorem d967_l1_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 1 d967_l1 = true := checkDesubChildren_cons_of d972_ok d967_l2_ok
private def d973 : DesubTree := (DR 0)
private theorem d973_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 8).setS 2 0).setP 0 0) d973 = true := rfl
private def d967_l0 : List DesubTree := d973 :: d967_l1
private theorem d967_l0_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 8).setS 2 0) 0 F 0 d967_l0 = true := checkDesubChildren_cons_of d973_ok d967_l1_ok
private def d967 : DesubTree := BP 0 d967_l0
private theorem d967_ok : checkDesubTree certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 8).setS 2 0) d967 = true := checkDesubTree_branchP_of rfl d967_l0_ok
private def d966_l0 : List DesubTree := d967 :: d966_tl
private theorem d966_l0_ok : checkDesubChildren certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 8) 2 T 0 d966_l0 = true := checkDesubChildren_cons_of d967_ok d966_tl_ok
private def d966 : DesubTree := BS 2 d966_l0
private theorem d966_ok : checkDesubTree certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 8) d966 = true := checkDesubTree_branchS_of rfl d966_l0_ok
private def d965_l8 : List DesubTree := d966 :: d965_tl
private theorem d965_l8_ok : checkDesubChildren certSigmaS10Tbl st_3569 (A0.setS 0 0) 1 F 8 d965_l8 = true := checkDesubChildren_cons_of d966_ok d965_tl_ok
private def d974 : DesubTree := (DG 2 1)
private theorem d974_ok : checkDesubTree certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 7) d974 = true := rfl
private def d965_l7 : List DesubTree := d974 :: d965_l8
private theorem d965_l7_ok : checkDesubChildren certSigmaS10Tbl st_3569 (A0.setS 0 0) 1 F 7 d965_l7 = true := checkDesubChildren_cons_of d974_ok d965_l8_ok
private def d975 : DesubTree := (DG 2 1)
private theorem d975_ok : checkDesubTree certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 6) d975 = true := rfl
private def d965_l6 : List DesubTree := d975 :: d965_l7
private theorem d965_l6_ok : checkDesubChildren certSigmaS10Tbl st_3569 (A0.setS 0 0) 1 F 6 d965_l6 = true := checkDesubChildren_cons_of d975_ok d965_l7_ok
private def d976_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d976_tl_ok : checkDesubChildren certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 5) 2 T 1 d976_tl = true := rfl
private def d977_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 802 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 804 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d977_tl_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 6 d977_tl = true := rfl
private def d978 : DesubTree := (BS 1 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 798 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DN (SW 800 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d978_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 5) d978 = true := rfl
private def d977_l5 : List DesubTree := d978 :: d977_tl
private theorem d977_l5_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 5 d977_l5 = true := checkDesubChildren_cons_of d978_ok d977_tl_ok
private def d979 : DesubTree := (DR 0)
private theorem d979_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 4) d979 = true := rfl
private def d977_l4 : List DesubTree := d979 :: d977_l5
private theorem d977_l4_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 4 d977_l4 = true := checkDesubChildren_cons_of d979_ok d977_l5_ok
private def d980 : DesubTree := (DR 0)
private theorem d980_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 3) d980 = true := rfl
private def d977_l3 : List DesubTree := d980 :: d977_l4
private theorem d977_l3_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 3 d977_l3 = true := checkDesubChildren_cons_of d980_ok d977_l4_ok
private def d981 : DesubTree := (DR 0)
private theorem d981_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 2) d981 = true := rfl
private def d977_l2 : List DesubTree := d981 :: d977_l3
private theorem d977_l2_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 2 d977_l2 = true := checkDesubChildren_cons_of d981_ok d977_l3_ok
private def d982 : DesubTree := (DR 0)
private theorem d982_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 1) d982 = true := rfl
private def d977_l1 : List DesubTree := d982 :: d977_l2
private theorem d977_l1_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 1 d977_l1 = true := checkDesubChildren_cons_of d982_ok d977_l2_ok
private def d983 : DesubTree := (DR 0)
private theorem d983_ok : checkDesubTree certSigmaS10Tbl st_3569 ((((A0.setS 0 0).setP 1 5).setS 2 0).setP 0 0) d983 = true := rfl
private def d977_l0 : List DesubTree := d983 :: d977_l1
private theorem d977_l0_ok : checkDesubChildren certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 5).setS 2 0) 0 F 0 d977_l0 = true := checkDesubChildren_cons_of d983_ok d977_l1_ok
private def d977 : DesubTree := BP 0 d977_l0
private theorem d977_ok : checkDesubTree certSigmaS10Tbl st_3569 (((A0.setS 0 0).setP 1 5).setS 2 0) d977 = true := checkDesubTree_branchP_of rfl d977_l0_ok
private def d976_l0 : List DesubTree := d977 :: d976_tl
private theorem d976_l0_ok : checkDesubChildren certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 5) 2 T 0 d976_l0 = true := checkDesubChildren_cons_of d977_ok d976_tl_ok
private def d976 : DesubTree := BS 2 d976_l0
private theorem d976_ok : checkDesubTree certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 5) d976 = true := checkDesubTree_branchS_of rfl d976_l0_ok
private def d965_l5 : List DesubTree := d976 :: d965_l6
private theorem d965_l5_ok : checkDesubChildren certSigmaS10Tbl st_3569 (A0.setS 0 0) 1 F 5 d965_l5 = true := checkDesubChildren_cons_of d976_ok d965_l6_ok
private def d984 : DesubTree := (DG 2 1)
private theorem d984_ok : checkDesubTree certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 4) d984 = true := rfl
private def d965_l4 : List DesubTree := d984 :: d965_l5
private theorem d965_l4_ok : checkDesubChildren certSigmaS10Tbl st_3569 (A0.setS 0 0) 1 F 4 d965_l4 = true := checkDesubChildren_cons_of d984_ok d965_l5_ok
private def d985 : DesubTree := (DG 2 1)
private theorem d985_ok : checkDesubTree certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 3) d985 = true := rfl
private def d965_l3 : List DesubTree := d985 :: d965_l4
private theorem d965_l3_ok : checkDesubChildren certSigmaS10Tbl st_3569 (A0.setS 0 0) 1 F 3 d965_l3 = true := checkDesubChildren_cons_of d985_ok d965_l4_ok
private def d986 : DesubTree := (DG 2 1)
private theorem d986_ok : checkDesubTree certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 2) d986 = true := rfl
private def d965_l2 : List DesubTree := d986 :: d965_l3
private theorem d965_l2_ok : checkDesubChildren certSigmaS10Tbl st_3569 (A0.setS 0 0) 1 F 2 d965_l2 = true := checkDesubChildren_cons_of d986_ok d965_l3_ok
private def d987 : DesubTree := (DG 2 1)
private theorem d987_ok : checkDesubTree certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 1) d987 = true := rfl
private def d965_l1 : List DesubTree := d987 :: d965_l2
private theorem d965_l1_ok : checkDesubChildren certSigmaS10Tbl st_3569 (A0.setS 0 0) 1 F 1 d965_l1 = true := checkDesubChildren_cons_of d987_ok d965_l2_ok
private def d988 : DesubTree := (DG 2 1)
private theorem d988_ok : checkDesubTree certSigmaS10Tbl st_3569 ((A0.setS 0 0).setP 1 0) d988 = true := rfl
private def d965_l0 : List DesubTree := d988 :: d965_l1
private theorem d965_l0_ok : checkDesubChildren certSigmaS10Tbl st_3569 (A0.setS 0 0) 1 F 0 d965_l0 = true := checkDesubChildren_cons_of d988_ok d965_l1_ok
private def d965 : DesubTree := BP 1 d965_l0
private theorem d965_ok : checkDesubTree certSigmaS10Tbl st_3569 (A0.setS 0 0) d965 = true := checkDesubTree_branchP_of rfl d965_l0_ok
private def d964_l0 : List DesubTree := d965 :: d964_tl
private theorem d964_l0_ok : checkDesubChildren certSigmaS10Tbl st_3569 A0 0 T 0 d964_l0 = true := checkDesubChildren_cons_of d965_ok d964_tl_ok
private def d964 : DesubTree := BS 0 d964_l0
private theorem d964_ok : checkDesubTree certSigmaS10Tbl st_3569 A0 d964 = true := checkDesubTree_branchS_of rfl d964_l0_ok
private theorem st_3569_ok : ∃ st mv, certSigmaS10Tbl.get 3569 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3569) (mv := MD d964) rfl (checkSigmaMove_desub_of rfl d964_ok)

private def st_3570 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d989_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d989_tl_ok : checkDesubChildren certSigmaS10Tbl st_3570 A0 0 T 1 d989_tl = true := rfl
private def d990_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3791 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 3792 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d990_tl_ok : checkDesubChildren certSigmaS10Tbl st_3570 (A0.setS 0 0) 0 F 6 d990_tl = true := rfl
private def d991 : DesubTree := (BS 1 [(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3789 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 3790 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d991_ok : checkDesubTree certSigmaS10Tbl st_3570 ((A0.setS 0 0).setP 0 5) d991 = true := rfl
private def d990_l5 : List DesubTree := d991 :: d990_tl
private theorem d990_l5_ok : checkDesubChildren certSigmaS10Tbl st_3570 (A0.setS 0 0) 0 F 5 d990_l5 = true := checkDesubChildren_cons_of d991_ok d990_tl_ok
private def d992 : DesubTree := (DR 0)
private theorem d992_ok : checkDesubTree certSigmaS10Tbl st_3570 ((A0.setS 0 0).setP 0 4) d992 = true := rfl
private def d990_l4 : List DesubTree := d992 :: d990_l5
private theorem d990_l4_ok : checkDesubChildren certSigmaS10Tbl st_3570 (A0.setS 0 0) 0 F 4 d990_l4 = true := checkDesubChildren_cons_of d992_ok d990_l5_ok
private def d993 : DesubTree := (DR 0)
private theorem d993_ok : checkDesubTree certSigmaS10Tbl st_3570 ((A0.setS 0 0).setP 0 3) d993 = true := rfl
private def d990_l3 : List DesubTree := d993 :: d990_l4
private theorem d990_l3_ok : checkDesubChildren certSigmaS10Tbl st_3570 (A0.setS 0 0) 0 F 3 d990_l3 = true := checkDesubChildren_cons_of d993_ok d990_l4_ok
private def d994 : DesubTree := (DR 0)
private theorem d994_ok : checkDesubTree certSigmaS10Tbl st_3570 ((A0.setS 0 0).setP 0 2) d994 = true := rfl
private def d990_l2 : List DesubTree := d994 :: d990_l3
private theorem d990_l2_ok : checkDesubChildren certSigmaS10Tbl st_3570 (A0.setS 0 0) 0 F 2 d990_l2 = true := checkDesubChildren_cons_of d994_ok d990_l3_ok
private def d995 : DesubTree := (DR 0)
private theorem d995_ok : checkDesubTree certSigmaS10Tbl st_3570 ((A0.setS 0 0).setP 0 1) d995 = true := rfl
private def d990_l1 : List DesubTree := d995 :: d990_l2
private theorem d990_l1_ok : checkDesubChildren certSigmaS10Tbl st_3570 (A0.setS 0 0) 0 F 1 d990_l1 = true := checkDesubChildren_cons_of d995_ok d990_l2_ok
private def d996 : DesubTree := (DR 0)
private theorem d996_ok : checkDesubTree certSigmaS10Tbl st_3570 ((A0.setS 0 0).setP 0 0) d996 = true := rfl
private def d990_l0 : List DesubTree := d996 :: d990_l1
private theorem d990_l0_ok : checkDesubChildren certSigmaS10Tbl st_3570 (A0.setS 0 0) 0 F 0 d990_l0 = true := checkDesubChildren_cons_of d996_ok d990_l1_ok
private def d990 : DesubTree := BP 0 d990_l0
private theorem d990_ok : checkDesubTree certSigmaS10Tbl st_3570 (A0.setS 0 0) d990 = true := checkDesubTree_branchP_of rfl d990_l0_ok
private def d989_l0 : List DesubTree := d990 :: d989_tl
private theorem d989_l0_ok : checkDesubChildren certSigmaS10Tbl st_3570 A0 0 T 0 d989_l0 = true := checkDesubChildren_cons_of d990_ok d989_tl_ok
private def d989 : DesubTree := BS 0 d989_l0
private theorem d989_ok : checkDesubTree certSigmaS10Tbl st_3570 A0 d989 = true := checkDesubTree_branchS_of rfl d989_l0_ok
private theorem st_3570_ok : ∃ st mv, certSigmaS10Tbl.get 3570 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3570) (mv := MD d989) rfl (checkSigmaMove_desub_of rfl d989_ok)

private def st_3571 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d997_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d997_tl_ok : checkDesubChildren certSigmaS10Tbl st_3571 A0 0 T 1 d997_tl = true := rfl
private def d998_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 807 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 809 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d998_tl_ok : checkDesubChildren certSigmaS10Tbl st_3571 (A0.setS 0 0) 1 F 6 d998_tl = true := rfl
private def d999 : DesubTree := (BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 806 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 808 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d999_ok : checkDesubTree certSigmaS10Tbl st_3571 ((A0.setS 0 0).setP 1 5) d999 = true := rfl
private def d998_l5 : List DesubTree := d999 :: d998_tl
private theorem d998_l5_ok : checkDesubChildren certSigmaS10Tbl st_3571 (A0.setS 0 0) 1 F 5 d998_l5 = true := checkDesubChildren_cons_of d999_ok d998_tl_ok
private def d1000 : DesubTree := (DG 3 1)
private theorem d1000_ok : checkDesubTree certSigmaS10Tbl st_3571 ((A0.setS 0 0).setP 1 4) d1000 = true := rfl
private def d998_l4 : List DesubTree := d1000 :: d998_l5
private theorem d998_l4_ok : checkDesubChildren certSigmaS10Tbl st_3571 (A0.setS 0 0) 1 F 4 d998_l4 = true := checkDesubChildren_cons_of d1000_ok d998_l5_ok
private def d1001 : DesubTree := (DG 3 1)
private theorem d1001_ok : checkDesubTree certSigmaS10Tbl st_3571 ((A0.setS 0 0).setP 1 3) d1001 = true := rfl
private def d998_l3 : List DesubTree := d1001 :: d998_l4
private theorem d998_l3_ok : checkDesubChildren certSigmaS10Tbl st_3571 (A0.setS 0 0) 1 F 3 d998_l3 = true := checkDesubChildren_cons_of d1001_ok d998_l4_ok
private def d1002 : DesubTree := (DG 3 1)
private theorem d1002_ok : checkDesubTree certSigmaS10Tbl st_3571 ((A0.setS 0 0).setP 1 2) d1002 = true := rfl
private def d998_l2 : List DesubTree := d1002 :: d998_l3
private theorem d998_l2_ok : checkDesubChildren certSigmaS10Tbl st_3571 (A0.setS 0 0) 1 F 2 d998_l2 = true := checkDesubChildren_cons_of d1002_ok d998_l3_ok
private def d1003 : DesubTree := (DG 3 1)
private theorem d1003_ok : checkDesubTree certSigmaS10Tbl st_3571 ((A0.setS 0 0).setP 1 1) d1003 = true := rfl
private def d998_l1 : List DesubTree := d1003 :: d998_l2
private theorem d998_l1_ok : checkDesubChildren certSigmaS10Tbl st_3571 (A0.setS 0 0) 1 F 1 d998_l1 = true := checkDesubChildren_cons_of d1003_ok d998_l2_ok
private def d1004 : DesubTree := (DG 3 1)
private theorem d1004_ok : checkDesubTree certSigmaS10Tbl st_3571 ((A0.setS 0 0).setP 1 0) d1004 = true := rfl
private def d998_l0 : List DesubTree := d1004 :: d998_l1
private theorem d998_l0_ok : checkDesubChildren certSigmaS10Tbl st_3571 (A0.setS 0 0) 1 F 0 d998_l0 = true := checkDesubChildren_cons_of d1004_ok d998_l1_ok
private def d998 : DesubTree := BP 1 d998_l0
private theorem d998_ok : checkDesubTree certSigmaS10Tbl st_3571 (A0.setS 0 0) d998 = true := checkDesubTree_branchP_of rfl d998_l0_ok
private def d997_l0 : List DesubTree := d998 :: d997_tl
private theorem d997_l0_ok : checkDesubChildren certSigmaS10Tbl st_3571 A0 0 T 0 d997_l0 = true := checkDesubChildren_cons_of d998_ok d997_tl_ok
private def d997 : DesubTree := BS 0 d997_l0
private theorem d997_ok : checkDesubTree certSigmaS10Tbl st_3571 A0 d997 = true := checkDesubTree_branchS_of rfl d997_l0_ok
private theorem st_3571_ok : ∃ st mv, certSigmaS10Tbl.get 3571 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3571) (mv := MD d997) rfl (checkSigmaMove_desub_of rfl d997_ok)

private def sl13 : List SigmaMove := [
  (MD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3793 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DN (SW 3794 0 0 0 0 [0,1,2,3,4]))]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 3572 sl13 = true := rfl

private def st_3573 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T])] 3)
private def d1005_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1005_tl_ok : checkDesubChildren certSigmaS10Tbl st_3573 A0 0 T 1 d1005_tl = true := rfl
private def d1006_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(BS 1 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 3817 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d1006_tl_ok : checkDesubChildren certSigmaS10Tbl st_3573 (A0.setS 0 0) 1 F 0 d1006_tl = true := rfl
private def d1006 : DesubTree := BP 1 d1006_tl
private theorem d1006_ok : checkDesubTree certSigmaS10Tbl st_3573 (A0.setS 0 0) d1006 = true := checkDesubTree_branchP_of rfl d1006_tl_ok
private def d1005_l0 : List DesubTree := d1006 :: d1005_tl
private theorem d1005_l0_ok : checkDesubChildren certSigmaS10Tbl st_3573 A0 0 T 0 d1005_l0 = true := checkDesubChildren_cons_of d1006_ok d1005_tl_ok
private def d1005 : DesubTree := BS 0 d1005_l0
private theorem d1005_ok : checkDesubTree certSigmaS10Tbl st_3573 A0 d1005 = true := checkDesubTree_branchS_of rfl d1005_l0_ok
private theorem st_3573_ok : ∃ st mv, certSigmaS10Tbl.get 3573 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3573) (mv := MD d1005) rfl (checkSigmaMove_desub_of rfl d1005_ok)

theorem sigmaS10P38_ok :
    ∀ i, 3466 ≤ i → i < 3574 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 3520
  · 
    by_cases h1 : i < 3493
    · 
      by_cases h2 : i < 3480
      · 
        by_cases h3 : i < 3472
        · 
          by_cases h4 : i < 3469
          · 
            by_cases h5 : i < 3467
            · exact (by omega : 3466 = i) ▸ st_3466_ok
            · 
              by_cases h6 : i < 3468
              · exact (by omega : 3467 = i) ▸ st_3467_ok
              · exact (by omega : 3468 = i) ▸ st_3468_ok
          · 
            by_cases h7 : i < 3470
            · exact (by omega : 3469 = i) ▸ st_3469_ok
            · 
              by_cases h8 : i < 3471
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 3471; omega)
              · exact (by omega : 3471 = i) ▸ st_3471_ok
        · 
          by_cases h9 : i < 3475
          · 
            by_cases h10 : i < 3473
            · exact (by omega : 3472 = i) ▸ st_3472_ok
            · 
              by_cases h11 : i < 3474
              · exact (by omega : 3473 = i) ▸ st_3473_ok
              · exact (by omega : 3474 = i) ▸ st_3474_ok
          · 
            by_cases h12 : i < 3478
            · 
              by_cases h13 : i < 3477
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 3477; omega)
              · exact (by omega : 3477 = i) ▸ st_3477_ok
            · 
              by_cases h14 : i < 3479
              · exact (by omega : 3478 = i) ▸ st_3478_ok
              · exact (by omega : 3479 = i) ▸ st_3479_ok
      · 
        by_cases h15 : i < 3486
        · 
          by_cases h16 : i < 3483
          · 
            by_cases h17 : i < 3481
            · exact (by omega : 3480 = i) ▸ st_3480_ok
            · 
              by_cases h18 : i < 3482
              · exact (by omega : 3481 = i) ▸ st_3481_ok
              · exact (by omega : 3482 = i) ▸ st_3482_ok
          · 
            by_cases h19 : i < 3484
            · exact (by omega : 3483 = i) ▸ st_3483_ok
            · 
              by_cases h20 : i < 3485
              · exact (by omega : 3484 = i) ▸ st_3484_ok
              · exact (by omega : 3485 = i) ▸ st_3485_ok
        · 
          by_cases h21 : i < 3489
          · 
            by_cases h22 : i < 3487
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 3487; omega)
            · 
              by_cases h23 : i < 3488
              · exact (by omega : 3487 = i) ▸ st_3487_ok
              · exact (by omega : 3488 = i) ▸ st_3488_ok
          · 
            by_cases h24 : i < 3491
            · 
              by_cases h25 : i < 3490
              · exact (by omega : 3489 = i) ▸ st_3489_ok
              · exact (by omega : 3490 = i) ▸ st_3490_ok
            · 
              by_cases h26 : i < 3492
              · exact (by omega : 3491 = i) ▸ st_3491_ok
              · exact (by omega : 3492 = i) ▸ st_3492_ok
    · 
      by_cases h27 : i < 3506
      · 
        by_cases h28 : i < 3499
        · 
          by_cases h29 : i < 3496
          · 
            by_cases h30 : i < 3494
            · exact (by omega : 3493 = i) ▸ st_3493_ok
            · 
              by_cases h31 : i < 3495
              · exact (by omega : 3494 = i) ▸ st_3494_ok
              · exact (by omega : 3495 = i) ▸ st_3495_ok
          · 
            by_cases h32 : i < 3497
            · exact (by omega : 3496 = i) ▸ st_3496_ok
            · 
              by_cases h33 : i < 3498
              · exact (by omega : 3497 = i) ▸ st_3497_ok
              · exact (by omega : 3498 = i) ▸ st_3498_ok
        · 
          by_cases h34 : i < 3502
          · 
            by_cases h35 : i < 3500
            · exact (by omega : 3499 = i) ▸ st_3499_ok
            · 
              by_cases h36 : i < 3501
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 3501; omega)
              · exact (by omega : 3501 = i) ▸ st_3501_ok
          · 
            by_cases h37 : i < 3504
            · 
              by_cases h38 : i < 3503
              · exact (by omega : 3502 = i) ▸ st_3502_ok
              · exact (by omega : 3503 = i) ▸ st_3503_ok
            · 
              by_cases h39 : i < 3505
              · exact (by omega : 3504 = i) ▸ st_3504_ok
              · exact (by omega : 3505 = i) ▸ st_3505_ok
      · 
        by_cases h40 : i < 3513
        · 
          by_cases h41 : i < 3509
          · 
            by_cases h42 : i < 3507
            · exact (by omega : 3506 = i) ▸ st_3506_ok
            · 
              by_cases h43 : i < 3508
              · exact (by omega : 3507 = i) ▸ st_3507_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 3509; omega)
          · 
            by_cases h44 : i < 3511
            · 
              by_cases h45 : i < 3510
              · exact (by omega : 3509 = i) ▸ st_3509_ok
              · exact (by omega : 3510 = i) ▸ st_3510_ok
            · 
              by_cases h46 : i < 3512
              · exact (by omega : 3511 = i) ▸ st_3511_ok
              · exact (by omega : 3512 = i) ▸ st_3512_ok
        · 
          by_cases h47 : i < 3516
          · 
            by_cases h48 : i < 3514
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 3514; omega)
            · 
              by_cases h49 : i < 3515
              · exact (by omega : 3514 = i) ▸ st_3514_ok
              · exact (by omega : 3515 = i) ▸ st_3515_ok
          · 
            by_cases h50 : i < 3518
            · 
              by_cases h51 : i < 3517
              · exact (by omega : 3516 = i) ▸ st_3516_ok
              · exact (by omega : 3517 = i) ▸ st_3517_ok
            · 
              by_cases h52 : i < 3519
              · exact (by omega : 3518 = i) ▸ st_3518_ok
              · exact (by omega : 3519 = i) ▸ st_3519_ok
  · 
    by_cases h53 : i < 3546
    · 
      by_cases h54 : i < 3533
      · 
        by_cases h55 : i < 3526
        · 
          by_cases h56 : i < 3523
          · 
            by_cases h57 : i < 3521
            · exact (by omega : 3520 = i) ▸ st_3520_ok
            · 
              by_cases h58 : i < 3522
              · exact (by omega : 3521 = i) ▸ st_3521_ok
              · exact (by omega : 3522 = i) ▸ st_3522_ok
          · 
            by_cases h59 : i < 3524
            · exact (by omega : 3523 = i) ▸ st_3523_ok
            · 
              by_cases h60 : i < 3525
              · exact (by omega : 3524 = i) ▸ st_3524_ok
              · exact (by omega : 3525 = i) ▸ st_3525_ok
        · 
          by_cases h61 : i < 3529
          · 
            by_cases h62 : i < 3527
            · exact (by omega : 3526 = i) ▸ st_3526_ok
            · 
              by_cases h63 : i < 3528
              · exact (by omega : 3527 = i) ▸ st_3527_ok
              · exact (by omega : 3528 = i) ▸ st_3528_ok
          · 
            by_cases h64 : i < 3531
            · 
              by_cases h65 : i < 3530
              · exact (by omega : 3529 = i) ▸ st_3529_ok
              · exact (by omega : 3530 = i) ▸ st_3530_ok
            · 
              by_cases h66 : i < 3532
              · exact (by omega : 3531 = i) ▸ st_3531_ok
              · exact (by omega : 3532 = i) ▸ st_3532_ok
      · 
        by_cases h67 : i < 3539
        · 
          by_cases h68 : i < 3536
          · 
            by_cases h69 : i < 3534
            · exact (by omega : 3533 = i) ▸ st_3533_ok
            · 
              by_cases h70 : i < 3535
              · exact (by omega : 3534 = i) ▸ st_3534_ok
              · exact (by omega : 3535 = i) ▸ st_3535_ok
          · 
            by_cases h71 : i < 3537
            · exact (by omega : 3536 = i) ▸ st_3536_ok
            · 
              by_cases h72 : i < 3538
              · exact (by omega : 3537 = i) ▸ st_3537_ok
              · exact (by omega : 3538 = i) ▸ st_3538_ok
        · 
          by_cases h73 : i < 3542
          · 
            by_cases h74 : i < 3540
            · exact (by omega : 3539 = i) ▸ st_3539_ok
            · 
              by_cases h75 : i < 3541
              · exact (by omega : 3540 = i) ▸ st_3540_ok
              · exact (by omega : 3541 = i) ▸ st_3541_ok
          · 
            by_cases h76 : i < 3544
            · 
              by_cases h77 : i < 3543
              · exact (by omega : 3542 = i) ▸ st_3542_ok
              · exact (by omega : 3543 = i) ▸ st_3543_ok
            · 
              by_cases h78 : i < 3545
              · exact (by omega : 3544 = i) ▸ st_3544_ok
              · exact (by omega : 3545 = i) ▸ st_3545_ok
    · 
      by_cases h79 : i < 3560
      · 
        by_cases h80 : i < 3552
        · 
          by_cases h81 : i < 3549
          · 
            by_cases h82 : i < 3547
            · exact (by omega : 3546 = i) ▸ st_3546_ok
            · 
              by_cases h83 : i < 3548
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 3548; omega)
              · exact (by omega : 3548 = i) ▸ st_3548_ok
          · 
            by_cases h84 : i < 3550
            · exact (by omega : 3549 = i) ▸ st_3549_ok
            · 
              by_cases h85 : i < 3551
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 3551; omega)
              · exact (by omega : 3551 = i) ▸ st_3551_ok
        · 
          by_cases h86 : i < 3555
          · 
            by_cases h87 : i < 3553
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 3553; omega)
            · 
              by_cases h88 : i < 3554
              · exact (by omega : 3553 = i) ▸ st_3553_ok
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 3555; omega)
          · 
            by_cases h89 : i < 3558
            · 
              by_cases h90 : i < 3556
              · exact (by omega : 3555 = i) ▸ st_3555_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 3558; omega)
            · 
              by_cases h91 : i < 3559
              · exact (by omega : 3558 = i) ▸ st_3558_ok
              · exact (by omega : 3559 = i) ▸ st_3559_ok
      · 
        by_cases h92 : i < 3567
        · 
          by_cases h93 : i < 3563
          · 
            by_cases h94 : i < 3561
            · exact (by omega : 3560 = i) ▸ st_3560_ok
            · 
              by_cases h95 : i < 3562
              · exact (by omega : 3561 = i) ▸ st_3561_ok
              · exact (by omega : 3562 = i) ▸ st_3562_ok
          · 
            by_cases h96 : i < 3565
            · 
              by_cases h97 : i < 3564
              · exact (by omega : 3563 = i) ▸ st_3563_ok
              · exact (by omega : 3564 = i) ▸ st_3564_ok
            · 
              by_cases h98 : i < 3566
              · exact (by omega : 3565 = i) ▸ st_3565_ok
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 3567; omega)
        · 
          by_cases h99 : i < 3570
          · 
            by_cases h100 : i < 3568
            · exact (by omega : 3567 = i) ▸ st_3567_ok
            · 
              by_cases h101 : i < 3569
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 3569; omega)
              · exact (by omega : 3569 = i) ▸ st_3569_ok
          · 
            by_cases h102 : i < 3572
            · 
              by_cases h103 : i < 3571
              · exact (by omega : 3570 = i) ▸ st_3570_ok
              · exact (by omega : 3571 = i) ▸ st_3571_ok
            · 
              by_cases h104 : i < 3573
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 3573; omega)
              · exact (by omega : 3573 = i) ▸ st_3573_ok

end SigmaS10P38

end XYXAvoid
