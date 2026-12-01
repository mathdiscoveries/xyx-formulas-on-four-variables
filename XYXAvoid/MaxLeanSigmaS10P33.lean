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
# Pure-Kernel `W_sigma` Verification Part 33 for `S10` (states 2870..3004)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P33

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

private def st_2870 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d0_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl st_2870 A0 0 F 2 d0_tl = true := rfl
private def d1_tl : List DesubTree := []
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 11 d1_tl = true := rfl
private def d2_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d2_tl_ok : checkDesubChildren certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 10) 2 F 2 d2_tl = true := rfl
private def d3_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3659 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3661 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d3_tl_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d3_tl = true := rfl
private def d4 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 884 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 3658 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d4_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d4 = true := rfl
private def d3_l8 : List DesubTree := d4 :: d3_tl
private theorem d3_l8_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d3_l8 = true := checkDesubChildren_cons_of d4_ok d3_tl_ok
private def d5 : DesubTree := (DL 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d5 = true := rfl
private def d3_l7 : List DesubTree := d5 :: d3_l8
private theorem d3_l7_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d3_l7 = true := checkDesubChildren_cons_of d5_ok d3_l8_ok
private def d6 : DesubTree := (DL 0)
private theorem d6_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d6 = true := rfl
private def d3_l6 : List DesubTree := d6 :: d3_l7
private theorem d3_l6_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d3_l6 = true := checkDesubChildren_cons_of d6_ok d3_l7_ok
private def d7 : DesubTree := (DL 0)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d7 = true := rfl
private def d3_l5 : List DesubTree := d7 :: d3_l6
private theorem d3_l5_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d3_l5 = true := checkDesubChildren_cons_of d7_ok d3_l6_ok
private def d8 : DesubTree := (DL 0)
private theorem d8_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d8 = true := rfl
private def d3_l4 : List DesubTree := d8 :: d3_l5
private theorem d3_l4_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d3_l4 = true := checkDesubChildren_cons_of d8_ok d3_l5_ok
private def d9 : DesubTree := (DL 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d9 = true := rfl
private def d3_l3 : List DesubTree := d9 :: d3_l4
private theorem d3_l3_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d3_l3 = true := checkDesubChildren_cons_of d9_ok d3_l4_ok
private def d10 : DesubTree := (DL 0)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d10 = true := rfl
private def d3_l2 : List DesubTree := d10 :: d3_l3
private theorem d3_l2_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d3_l2 = true := checkDesubChildren_cons_of d10_ok d3_l3_ok
private def d11 : DesubTree := (DL 0)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d11 = true := rfl
private def d3_l1 : List DesubTree := d11 :: d3_l2
private theorem d3_l1_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d3_l1 = true := checkDesubChildren_cons_of d11_ok d3_l2_ok
private def d12 : DesubTree := (DL 0)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d12 = true := rfl
private def d3_l0 : List DesubTree := d12 :: d3_l1
private theorem d3_l0_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d3_l0 = true := checkDesubChildren_cons_of d12_ok d3_l1_ok
private def d3 : DesubTree := BS 0 d3_l0
private theorem d3_ok : checkDesubTree certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 1) d3 = true := checkDesubTree_branchS_of rfl d3_l0_ok
private def d2_l1 : List DesubTree := d3 :: d2_tl
private theorem d2_l1_ok : checkDesubChildren certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 10) 2 F 1 d2_l1 = true := checkDesubChildren_cons_of d3_ok d2_tl_ok
private def d13 : DesubTree := (DG 6 1)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 10).setP 2 0) d13 = true := rfl
private def d2_l0 : List DesubTree := d13 :: d2_l1
private theorem d2_l0_ok : checkDesubChildren certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 10) 2 F 0 d2_l0 = true := checkDesubChildren_cons_of d13_ok d2_l1_ok
private def d2 : DesubTree := BP 2 d2_l0
private theorem d2_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 10) d2 = true := checkDesubTree_branchP_of rfl d2_l0_ok
private def d1_l10 : List DesubTree := d2 :: d1_tl
private theorem d1_l10_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 10 d1_l10 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d14 : DesubTree := (DG 2 0)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 9) d14 = true := rfl
private def d1_l9 : List DesubTree := d14 :: d1_l10
private theorem d1_l9_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 9 d1_l9 = true := checkDesubChildren_cons_of d14_ok d1_l10_ok
private def d15_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d15_tl_ok : checkDesubChildren certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 8) 2 F 2 d15_tl = true := rfl
private def d16_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 900 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3660 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d16_tl_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d16_tl = true := rfl
private def d17 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 3657 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d17_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d17 = true := rfl
private def d16_l8 : List DesubTree := d17 :: d16_tl
private theorem d16_l8_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d16_l8 = true := checkDesubChildren_cons_of d17_ok d16_tl_ok
private def d18 : DesubTree := (DL 0)
private theorem d18_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d18 = true := rfl
private def d16_l7 : List DesubTree := d18 :: d16_l8
private theorem d16_l7_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d16_l7 = true := checkDesubChildren_cons_of d18_ok d16_l8_ok
private def d19 : DesubTree := (DL 0)
private theorem d19_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d19 = true := rfl
private def d16_l6 : List DesubTree := d19 :: d16_l7
private theorem d16_l6_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d16_l6 = true := checkDesubChildren_cons_of d19_ok d16_l7_ok
private def d20 : DesubTree := (DL 0)
private theorem d20_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d20 = true := rfl
private def d16_l5 : List DesubTree := d20 :: d16_l6
private theorem d16_l5_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d16_l5 = true := checkDesubChildren_cons_of d20_ok d16_l6_ok
private def d21 : DesubTree := (DL 0)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d21 = true := rfl
private def d16_l4 : List DesubTree := d21 :: d16_l5
private theorem d16_l4_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d16_l4 = true := checkDesubChildren_cons_of d21_ok d16_l5_ok
private def d22 : DesubTree := (DL 0)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d22 = true := rfl
private def d16_l3 : List DesubTree := d22 :: d16_l4
private theorem d16_l3_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d16_l3 = true := checkDesubChildren_cons_of d22_ok d16_l4_ok
private def d23 : DesubTree := (DL 0)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d23 = true := rfl
private def d16_l2 : List DesubTree := d23 :: d16_l3
private theorem d16_l2_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d16_l2 = true := checkDesubChildren_cons_of d23_ok d16_l3_ok
private def d24 : DesubTree := (DL 0)
private theorem d24_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d24 = true := rfl
private def d16_l1 : List DesubTree := d24 :: d16_l2
private theorem d16_l1_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d16_l1 = true := checkDesubChildren_cons_of d24_ok d16_l2_ok
private def d25 : DesubTree := (DL 0)
private theorem d25_ok : checkDesubTree certSigmaS10Tbl st_2870 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d25 = true := rfl
private def d16_l0 : List DesubTree := d25 :: d16_l1
private theorem d16_l0_ok : checkDesubChildren certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d16_l0 = true := checkDesubChildren_cons_of d25_ok d16_l1_ok
private def d16 : DesubTree := BS 0 d16_l0
private theorem d16_ok : checkDesubTree certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 1) d16 = true := checkDesubTree_branchS_of rfl d16_l0_ok
private def d15_l1 : List DesubTree := d16 :: d15_tl
private theorem d15_l1_ok : checkDesubChildren certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 8) 2 F 1 d15_l1 = true := checkDesubChildren_cons_of d16_ok d15_tl_ok
private def d26 : DesubTree := (DG 6 1)
private theorem d26_ok : checkDesubTree certSigmaS10Tbl st_2870 (((A0.setP 0 1).setS 1 8).setP 2 0) d26 = true := rfl
private def d15_l0 : List DesubTree := d26 :: d15_l1
private theorem d15_l0_ok : checkDesubChildren certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 8) 2 F 0 d15_l0 = true := checkDesubChildren_cons_of d26_ok d15_l1_ok
private def d15 : DesubTree := BP 2 d15_l0
private theorem d15_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 8) d15 = true := checkDesubTree_branchP_of rfl d15_l0_ok
private def d1_l8 : List DesubTree := d15 :: d1_l9
private theorem d1_l8_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 8 d1_l8 = true := checkDesubChildren_cons_of d15_ok d1_l9_ok
private def d27 : DesubTree := (DG 2 0)
private theorem d27_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 7) d27 = true := rfl
private def d1_l7 : List DesubTree := d27 :: d1_l8
private theorem d1_l7_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 7 d1_l7 = true := checkDesubChildren_cons_of d27_ok d1_l8_ok
private def d28 : DesubTree := (DG 2 0)
private theorem d28_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 6) d28 = true := rfl
private def d1_l6 : List DesubTree := d28 :: d1_l7
private theorem d1_l6_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 6 d1_l6 = true := checkDesubChildren_cons_of d28_ok d1_l7_ok
private def d29 : DesubTree := (DG 2 0)
private theorem d29_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 5) d29 = true := rfl
private def d1_l5 : List DesubTree := d29 :: d1_l6
private theorem d1_l5_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 5 d1_l5 = true := checkDesubChildren_cons_of d29_ok d1_l6_ok
private def d30 : DesubTree := (DG 2 0)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 4) d30 = true := rfl
private def d1_l4 : List DesubTree := d30 :: d1_l5
private theorem d1_l4_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 4 d1_l4 = true := checkDesubChildren_cons_of d30_ok d1_l5_ok
private def d31 : DesubTree := (DG 2 0)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 3) d31 = true := rfl
private def d1_l3 : List DesubTree := d31 :: d1_l4
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 3 d1_l3 = true := checkDesubChildren_cons_of d31_ok d1_l4_ok
private def d32 : DesubTree := (DG 2 0)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 2) d32 = true := rfl
private def d1_l2 : List DesubTree := d32 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 2 d1_l2 = true := checkDesubChildren_cons_of d32_ok d1_l3_ok
private def d33 : DesubTree := (DG 2 0)
private theorem d33_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 1) d33 = true := rfl
private def d1_l1 : List DesubTree := d33 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 1 d1_l1 = true := checkDesubChildren_cons_of d33_ok d1_l2_ok
private def d34 : DesubTree := (DG 2 0)
private theorem d34_ok : checkDesubTree certSigmaS10Tbl st_2870 ((A0.setP 0 1).setS 1 0) d34 = true := rfl
private def d1_l0 : List DesubTree := d34 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl st_2870 (A0.setP 0 1) 1 T 0 d1_l0 = true := checkDesubChildren_cons_of d34_ok d1_l1_ok
private def d1 : DesubTree := BS 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl st_2870 (A0.setP 0 1) d1 = true := checkDesubTree_branchS_of rfl d1_l0_ok
private def d0_l1 : List DesubTree := d1 :: d0_tl
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl st_2870 A0 0 F 1 d0_l1 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d35 : DesubTree := (DR 0)
private theorem d35_ok : checkDesubTree certSigmaS10Tbl st_2870 (A0.setP 0 0) d35 = true := rfl
private def d0_l0 : List DesubTree := d35 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl st_2870 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d35_ok d0_l1_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl st_2870 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private theorem st_2870_ok : ∃ st mv, certSigmaS10Tbl.get 2870 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2870) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_2871 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d36_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d36_tl_ok : checkDesubChildren certSigmaS10Tbl st_2871 A0 0 F 2 d36_tl = true := rfl
private def d37_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1311 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1317 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d37_tl_ok : checkDesubChildren certSigmaS10Tbl st_2871 (A0.setP 0 1) 1 T 9 d37_tl = true := rfl
private def d38 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1305 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1314 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d38_ok : checkDesubTree certSigmaS10Tbl st_2871 ((A0.setP 0 1).setS 1 8) d38 = true := rfl
private def d37_l8 : List DesubTree := d38 :: d37_tl
private theorem d37_l8_ok : checkDesubChildren certSigmaS10Tbl st_2871 (A0.setP 0 1) 1 T 8 d37_l8 = true := checkDesubChildren_cons_of d38_ok d37_tl_ok
private def d39 : DesubTree := (DG 3 0)
private theorem d39_ok : checkDesubTree certSigmaS10Tbl st_2871 ((A0.setP 0 1).setS 1 7) d39 = true := rfl
private def d37_l7 : List DesubTree := d39 :: d37_l8
private theorem d37_l7_ok : checkDesubChildren certSigmaS10Tbl st_2871 (A0.setP 0 1) 1 T 7 d37_l7 = true := checkDesubChildren_cons_of d39_ok d37_l8_ok
private def d40 : DesubTree := (DG 3 0)
private theorem d40_ok : checkDesubTree certSigmaS10Tbl st_2871 ((A0.setP 0 1).setS 1 6) d40 = true := rfl
private def d37_l6 : List DesubTree := d40 :: d37_l7
private theorem d37_l6_ok : checkDesubChildren certSigmaS10Tbl st_2871 (A0.setP 0 1) 1 T 6 d37_l6 = true := checkDesubChildren_cons_of d40_ok d37_l7_ok
private def d41 : DesubTree := (DG 3 0)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl st_2871 ((A0.setP 0 1).setS 1 5) d41 = true := rfl
private def d37_l5 : List DesubTree := d41 :: d37_l6
private theorem d37_l5_ok : checkDesubChildren certSigmaS10Tbl st_2871 (A0.setP 0 1) 1 T 5 d37_l5 = true := checkDesubChildren_cons_of d41_ok d37_l6_ok
private def d42 : DesubTree := (DG 3 0)
private theorem d42_ok : checkDesubTree certSigmaS10Tbl st_2871 ((A0.setP 0 1).setS 1 4) d42 = true := rfl
private def d37_l4 : List DesubTree := d42 :: d37_l5
private theorem d37_l4_ok : checkDesubChildren certSigmaS10Tbl st_2871 (A0.setP 0 1) 1 T 4 d37_l4 = true := checkDesubChildren_cons_of d42_ok d37_l5_ok
private def d43 : DesubTree := (DG 3 0)
private theorem d43_ok : checkDesubTree certSigmaS10Tbl st_2871 ((A0.setP 0 1).setS 1 3) d43 = true := rfl
private def d37_l3 : List DesubTree := d43 :: d37_l4
private theorem d37_l3_ok : checkDesubChildren certSigmaS10Tbl st_2871 (A0.setP 0 1) 1 T 3 d37_l3 = true := checkDesubChildren_cons_of d43_ok d37_l4_ok
private def d44 : DesubTree := (DG 3 0)
private theorem d44_ok : checkDesubTree certSigmaS10Tbl st_2871 ((A0.setP 0 1).setS 1 2) d44 = true := rfl
private def d37_l2 : List DesubTree := d44 :: d37_l3
private theorem d37_l2_ok : checkDesubChildren certSigmaS10Tbl st_2871 (A0.setP 0 1) 1 T 2 d37_l2 = true := checkDesubChildren_cons_of d44_ok d37_l3_ok
private def d45 : DesubTree := (DG 3 0)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl st_2871 ((A0.setP 0 1).setS 1 1) d45 = true := rfl
private def d37_l1 : List DesubTree := d45 :: d37_l2
private theorem d37_l1_ok : checkDesubChildren certSigmaS10Tbl st_2871 (A0.setP 0 1) 1 T 1 d37_l1 = true := checkDesubChildren_cons_of d45_ok d37_l2_ok
private def d46 : DesubTree := (DG 3 0)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl st_2871 ((A0.setP 0 1).setS 1 0) d46 = true := rfl
private def d37_l0 : List DesubTree := d46 :: d37_l1
private theorem d37_l0_ok : checkDesubChildren certSigmaS10Tbl st_2871 (A0.setP 0 1) 1 T 0 d37_l0 = true := checkDesubChildren_cons_of d46_ok d37_l1_ok
private def d37 : DesubTree := BS 1 d37_l0
private theorem d37_ok : checkDesubTree certSigmaS10Tbl st_2871 (A0.setP 0 1) d37 = true := checkDesubTree_branchS_of rfl d37_l0_ok
private def d36_l1 : List DesubTree := d37 :: d36_tl
private theorem d36_l1_ok : checkDesubChildren certSigmaS10Tbl st_2871 A0 0 F 1 d36_l1 = true := checkDesubChildren_cons_of d37_ok d36_tl_ok
private def d47 : DesubTree := (DR 0)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl st_2871 (A0.setP 0 0) d47 = true := rfl
private def d36_l0 : List DesubTree := d47 :: d36_l1
private theorem d36_l0_ok : checkDesubChildren certSigmaS10Tbl st_2871 A0 0 F 0 d36_l0 = true := checkDesubChildren_cons_of d47_ok d36_l1_ok
private def d36 : DesubTree := BP 0 d36_l0
private theorem d36_ok : checkDesubTree certSigmaS10Tbl st_2871 A0 d36 = true := checkDesubTree_branchP_of rfl d36_l0_ok
private theorem st_2871_ok : ∃ st mv, certSigmaS10Tbl.get 2871 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2871) (mv := MD d36) rfl (checkSigmaMove_desub_of rfl d36_ok)

private def st_2872 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d48_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d48_tl_ok : checkDesubChildren certSigmaS10Tbl st_2872 A0 0 F 2 d48_tl = true := rfl
private def d49_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3663 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3665 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d49_tl_ok : checkDesubChildren certSigmaS10Tbl st_2872 (A0.setP 0 1) 1 T 9 d49_tl = true := rfl
private def d50 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3662 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3664 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d50_ok : checkDesubTree certSigmaS10Tbl st_2872 ((A0.setP 0 1).setS 1 8) d50 = true := rfl
private def d49_l8 : List DesubTree := d50 :: d49_tl
private theorem d49_l8_ok : checkDesubChildren certSigmaS10Tbl st_2872 (A0.setP 0 1) 1 T 8 d49_l8 = true := checkDesubChildren_cons_of d50_ok d49_tl_ok
private def d51 : DesubTree := (DG 3 0)
private theorem d51_ok : checkDesubTree certSigmaS10Tbl st_2872 ((A0.setP 0 1).setS 1 7) d51 = true := rfl
private def d49_l7 : List DesubTree := d51 :: d49_l8
private theorem d49_l7_ok : checkDesubChildren certSigmaS10Tbl st_2872 (A0.setP 0 1) 1 T 7 d49_l7 = true := checkDesubChildren_cons_of d51_ok d49_l8_ok
private def d52 : DesubTree := (DG 3 0)
private theorem d52_ok : checkDesubTree certSigmaS10Tbl st_2872 ((A0.setP 0 1).setS 1 6) d52 = true := rfl
private def d49_l6 : List DesubTree := d52 :: d49_l7
private theorem d49_l6_ok : checkDesubChildren certSigmaS10Tbl st_2872 (A0.setP 0 1) 1 T 6 d49_l6 = true := checkDesubChildren_cons_of d52_ok d49_l7_ok
private def d53 : DesubTree := (DG 3 0)
private theorem d53_ok : checkDesubTree certSigmaS10Tbl st_2872 ((A0.setP 0 1).setS 1 5) d53 = true := rfl
private def d49_l5 : List DesubTree := d53 :: d49_l6
private theorem d49_l5_ok : checkDesubChildren certSigmaS10Tbl st_2872 (A0.setP 0 1) 1 T 5 d49_l5 = true := checkDesubChildren_cons_of d53_ok d49_l6_ok
private def d54 : DesubTree := (DG 3 0)
private theorem d54_ok : checkDesubTree certSigmaS10Tbl st_2872 ((A0.setP 0 1).setS 1 4) d54 = true := rfl
private def d49_l4 : List DesubTree := d54 :: d49_l5
private theorem d49_l4_ok : checkDesubChildren certSigmaS10Tbl st_2872 (A0.setP 0 1) 1 T 4 d49_l4 = true := checkDesubChildren_cons_of d54_ok d49_l5_ok
private def d55 : DesubTree := (DG 3 0)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl st_2872 ((A0.setP 0 1).setS 1 3) d55 = true := rfl
private def d49_l3 : List DesubTree := d55 :: d49_l4
private theorem d49_l3_ok : checkDesubChildren certSigmaS10Tbl st_2872 (A0.setP 0 1) 1 T 3 d49_l3 = true := checkDesubChildren_cons_of d55_ok d49_l4_ok
private def d56 : DesubTree := (DG 3 0)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl st_2872 ((A0.setP 0 1).setS 1 2) d56 = true := rfl
private def d49_l2 : List DesubTree := d56 :: d49_l3
private theorem d49_l2_ok : checkDesubChildren certSigmaS10Tbl st_2872 (A0.setP 0 1) 1 T 2 d49_l2 = true := checkDesubChildren_cons_of d56_ok d49_l3_ok
private def d57 : DesubTree := (DG 3 0)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl st_2872 ((A0.setP 0 1).setS 1 1) d57 = true := rfl
private def d49_l1 : List DesubTree := d57 :: d49_l2
private theorem d49_l1_ok : checkDesubChildren certSigmaS10Tbl st_2872 (A0.setP 0 1) 1 T 1 d49_l1 = true := checkDesubChildren_cons_of d57_ok d49_l2_ok
private def d58 : DesubTree := (DG 3 0)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl st_2872 ((A0.setP 0 1).setS 1 0) d58 = true := rfl
private def d49_l0 : List DesubTree := d58 :: d49_l1
private theorem d49_l0_ok : checkDesubChildren certSigmaS10Tbl st_2872 (A0.setP 0 1) 1 T 0 d49_l0 = true := checkDesubChildren_cons_of d58_ok d49_l1_ok
private def d49 : DesubTree := BS 1 d49_l0
private theorem d49_ok : checkDesubTree certSigmaS10Tbl st_2872 (A0.setP 0 1) d49 = true := checkDesubTree_branchS_of rfl d49_l0_ok
private def d48_l1 : List DesubTree := d49 :: d48_tl
private theorem d48_l1_ok : checkDesubChildren certSigmaS10Tbl st_2872 A0 0 F 1 d48_l1 = true := checkDesubChildren_cons_of d49_ok d48_tl_ok
private def d59 : DesubTree := (DR 0)
private theorem d59_ok : checkDesubTree certSigmaS10Tbl st_2872 (A0.setP 0 0) d59 = true := rfl
private def d48_l0 : List DesubTree := d59 :: d48_l1
private theorem d48_l0_ok : checkDesubChildren certSigmaS10Tbl st_2872 A0 0 F 0 d48_l0 = true := checkDesubChildren_cons_of d59_ok d48_l1_ok
private def d48 : DesubTree := BP 0 d48_l0
private theorem d48_ok : checkDesubTree certSigmaS10Tbl st_2872 A0 d48 = true := checkDesubTree_branchP_of rfl d48_l0_ok
private theorem st_2872_ok : ∃ st mv, certSigmaS10Tbl.get 2872 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2872) (mv := MD d48) rfl (checkSigmaMove_desub_of rfl d48_ok)

private def st_2873 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d60_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d60_tl_ok : checkDesubChildren certSigmaS10Tbl st_2873 A0 0 F 2 d60_tl = true := rfl
private def d61_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3668 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 1326 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d61_tl_ok : checkDesubChildren certSigmaS10Tbl st_2873 (A0.setP 0 1) 0 T 9 d61_tl = true := rfl
private def d62 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3666 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3667 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d62_ok : checkDesubTree certSigmaS10Tbl st_2873 ((A0.setP 0 1).setS 0 8) d62 = true := rfl
private def d61_l8 : List DesubTree := d62 :: d61_tl
private theorem d61_l8_ok : checkDesubChildren certSigmaS10Tbl st_2873 (A0.setP 0 1) 0 T 8 d61_l8 = true := checkDesubChildren_cons_of d62_ok d61_tl_ok
private def d63 : DesubTree := (DL 0)
private theorem d63_ok : checkDesubTree certSigmaS10Tbl st_2873 ((A0.setP 0 1).setS 0 7) d63 = true := rfl
private def d61_l7 : List DesubTree := d63 :: d61_l8
private theorem d61_l7_ok : checkDesubChildren certSigmaS10Tbl st_2873 (A0.setP 0 1) 0 T 7 d61_l7 = true := checkDesubChildren_cons_of d63_ok d61_l8_ok
private def d64 : DesubTree := (DL 0)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl st_2873 ((A0.setP 0 1).setS 0 6) d64 = true := rfl
private def d61_l6 : List DesubTree := d64 :: d61_l7
private theorem d61_l6_ok : checkDesubChildren certSigmaS10Tbl st_2873 (A0.setP 0 1) 0 T 6 d61_l6 = true := checkDesubChildren_cons_of d64_ok d61_l7_ok
private def d65 : DesubTree := (DL 0)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl st_2873 ((A0.setP 0 1).setS 0 5) d65 = true := rfl
private def d61_l5 : List DesubTree := d65 :: d61_l6
private theorem d61_l5_ok : checkDesubChildren certSigmaS10Tbl st_2873 (A0.setP 0 1) 0 T 5 d61_l5 = true := checkDesubChildren_cons_of d65_ok d61_l6_ok
private def d66 : DesubTree := (DL 0)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl st_2873 ((A0.setP 0 1).setS 0 4) d66 = true := rfl
private def d61_l4 : List DesubTree := d66 :: d61_l5
private theorem d61_l4_ok : checkDesubChildren certSigmaS10Tbl st_2873 (A0.setP 0 1) 0 T 4 d61_l4 = true := checkDesubChildren_cons_of d66_ok d61_l5_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl st_2873 ((A0.setP 0 1).setS 0 3) d67 = true := rfl
private def d61_l3 : List DesubTree := d67 :: d61_l4
private theorem d61_l3_ok : checkDesubChildren certSigmaS10Tbl st_2873 (A0.setP 0 1) 0 T 3 d61_l3 = true := checkDesubChildren_cons_of d67_ok d61_l4_ok
private def d68 : DesubTree := (DL 0)
private theorem d68_ok : checkDesubTree certSigmaS10Tbl st_2873 ((A0.setP 0 1).setS 0 2) d68 = true := rfl
private def d61_l2 : List DesubTree := d68 :: d61_l3
private theorem d61_l2_ok : checkDesubChildren certSigmaS10Tbl st_2873 (A0.setP 0 1) 0 T 2 d61_l2 = true := checkDesubChildren_cons_of d68_ok d61_l3_ok
private def d69 : DesubTree := (DL 0)
private theorem d69_ok : checkDesubTree certSigmaS10Tbl st_2873 ((A0.setP 0 1).setS 0 1) d69 = true := rfl
private def d61_l1 : List DesubTree := d69 :: d61_l2
private theorem d61_l1_ok : checkDesubChildren certSigmaS10Tbl st_2873 (A0.setP 0 1) 0 T 1 d61_l1 = true := checkDesubChildren_cons_of d69_ok d61_l2_ok
private def d70 : DesubTree := (DL 0)
private theorem d70_ok : checkDesubTree certSigmaS10Tbl st_2873 ((A0.setP 0 1).setS 0 0) d70 = true := rfl
private def d61_l0 : List DesubTree := d70 :: d61_l1
private theorem d61_l0_ok : checkDesubChildren certSigmaS10Tbl st_2873 (A0.setP 0 1) 0 T 0 d61_l0 = true := checkDesubChildren_cons_of d70_ok d61_l1_ok
private def d61 : DesubTree := BS 0 d61_l0
private theorem d61_ok : checkDesubTree certSigmaS10Tbl st_2873 (A0.setP 0 1) d61 = true := checkDesubTree_branchS_of rfl d61_l0_ok
private def d60_l1 : List DesubTree := d61 :: d60_tl
private theorem d60_l1_ok : checkDesubChildren certSigmaS10Tbl st_2873 A0 0 F 1 d60_l1 = true := checkDesubChildren_cons_of d61_ok d60_tl_ok
private def d71 : DesubTree := (DR 0)
private theorem d71_ok : checkDesubTree certSigmaS10Tbl st_2873 (A0.setP 0 0) d71 = true := rfl
private def d60_l0 : List DesubTree := d71 :: d60_l1
private theorem d60_l0_ok : checkDesubChildren certSigmaS10Tbl st_2873 A0 0 F 0 d60_l0 = true := checkDesubChildren_cons_of d71_ok d60_l1_ok
private def d60 : DesubTree := BP 0 d60_l0
private theorem d60_ok : checkDesubTree certSigmaS10Tbl st_2873 A0 d60 = true := checkDesubTree_branchP_of rfl d60_l0_ok
private theorem st_2873_ok : ∃ st mv, certSigmaS10Tbl.get 2873 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2873) (mv := MD d60) rfl (checkSigmaMove_desub_of rfl d60_ok)

private def sl0 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3669 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3670 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2874 sl0 = true := rfl

private def st_2875 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d72_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d72_tl_ok : checkDesubChildren certSigmaS10Tbl st_2875 A0 0 F 2 d72_tl = true := rfl
private def d73_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3673 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3674 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d73_tl_ok : checkDesubChildren certSigmaS10Tbl st_2875 (A0.setP 0 1) 0 T 9 d73_tl = true := rfl
private def d74 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3671 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3672 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d74_ok : checkDesubTree certSigmaS10Tbl st_2875 ((A0.setP 0 1).setS 0 8) d74 = true := rfl
private def d73_l8 : List DesubTree := d74 :: d73_tl
private theorem d73_l8_ok : checkDesubChildren certSigmaS10Tbl st_2875 (A0.setP 0 1) 0 T 8 d73_l8 = true := checkDesubChildren_cons_of d74_ok d73_tl_ok
private def d75 : DesubTree := (DL 0)
private theorem d75_ok : checkDesubTree certSigmaS10Tbl st_2875 ((A0.setP 0 1).setS 0 7) d75 = true := rfl
private def d73_l7 : List DesubTree := d75 :: d73_l8
private theorem d73_l7_ok : checkDesubChildren certSigmaS10Tbl st_2875 (A0.setP 0 1) 0 T 7 d73_l7 = true := checkDesubChildren_cons_of d75_ok d73_l8_ok
private def d76 : DesubTree := (DL 0)
private theorem d76_ok : checkDesubTree certSigmaS10Tbl st_2875 ((A0.setP 0 1).setS 0 6) d76 = true := rfl
private def d73_l6 : List DesubTree := d76 :: d73_l7
private theorem d73_l6_ok : checkDesubChildren certSigmaS10Tbl st_2875 (A0.setP 0 1) 0 T 6 d73_l6 = true := checkDesubChildren_cons_of d76_ok d73_l7_ok
private def d77 : DesubTree := (DL 0)
private theorem d77_ok : checkDesubTree certSigmaS10Tbl st_2875 ((A0.setP 0 1).setS 0 5) d77 = true := rfl
private def d73_l5 : List DesubTree := d77 :: d73_l6
private theorem d73_l5_ok : checkDesubChildren certSigmaS10Tbl st_2875 (A0.setP 0 1) 0 T 5 d73_l5 = true := checkDesubChildren_cons_of d77_ok d73_l6_ok
private def d78 : DesubTree := (DL 0)
private theorem d78_ok : checkDesubTree certSigmaS10Tbl st_2875 ((A0.setP 0 1).setS 0 4) d78 = true := rfl
private def d73_l4 : List DesubTree := d78 :: d73_l5
private theorem d73_l4_ok : checkDesubChildren certSigmaS10Tbl st_2875 (A0.setP 0 1) 0 T 4 d73_l4 = true := checkDesubChildren_cons_of d78_ok d73_l5_ok
private def d79 : DesubTree := (DL 0)
private theorem d79_ok : checkDesubTree certSigmaS10Tbl st_2875 ((A0.setP 0 1).setS 0 3) d79 = true := rfl
private def d73_l3 : List DesubTree := d79 :: d73_l4
private theorem d73_l3_ok : checkDesubChildren certSigmaS10Tbl st_2875 (A0.setP 0 1) 0 T 3 d73_l3 = true := checkDesubChildren_cons_of d79_ok d73_l4_ok
private def d80 : DesubTree := (DL 0)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl st_2875 ((A0.setP 0 1).setS 0 2) d80 = true := rfl
private def d73_l2 : List DesubTree := d80 :: d73_l3
private theorem d73_l2_ok : checkDesubChildren certSigmaS10Tbl st_2875 (A0.setP 0 1) 0 T 2 d73_l2 = true := checkDesubChildren_cons_of d80_ok d73_l3_ok
private def d81 : DesubTree := (DL 0)
private theorem d81_ok : checkDesubTree certSigmaS10Tbl st_2875 ((A0.setP 0 1).setS 0 1) d81 = true := rfl
private def d73_l1 : List DesubTree := d81 :: d73_l2
private theorem d73_l1_ok : checkDesubChildren certSigmaS10Tbl st_2875 (A0.setP 0 1) 0 T 1 d73_l1 = true := checkDesubChildren_cons_of d81_ok d73_l2_ok
private def d82 : DesubTree := (DL 0)
private theorem d82_ok : checkDesubTree certSigmaS10Tbl st_2875 ((A0.setP 0 1).setS 0 0) d82 = true := rfl
private def d73_l0 : List DesubTree := d82 :: d73_l1
private theorem d73_l0_ok : checkDesubChildren certSigmaS10Tbl st_2875 (A0.setP 0 1) 0 T 0 d73_l0 = true := checkDesubChildren_cons_of d82_ok d73_l1_ok
private def d73 : DesubTree := BS 0 d73_l0
private theorem d73_ok : checkDesubTree certSigmaS10Tbl st_2875 (A0.setP 0 1) d73 = true := checkDesubTree_branchS_of rfl d73_l0_ok
private def d72_l1 : List DesubTree := d73 :: d72_tl
private theorem d72_l1_ok : checkDesubChildren certSigmaS10Tbl st_2875 A0 0 F 1 d72_l1 = true := checkDesubChildren_cons_of d73_ok d72_tl_ok
private def d83 : DesubTree := (DR 0)
private theorem d83_ok : checkDesubTree certSigmaS10Tbl st_2875 (A0.setP 0 0) d83 = true := rfl
private def d72_l0 : List DesubTree := d83 :: d72_l1
private theorem d72_l0_ok : checkDesubChildren certSigmaS10Tbl st_2875 A0 0 F 0 d72_l0 = true := checkDesubChildren_cons_of d83_ok d72_l1_ok
private def d72 : DesubTree := BP 0 d72_l0
private theorem d72_ok : checkDesubTree certSigmaS10Tbl st_2875 A0 d72 = true := checkDesubTree_branchP_of rfl d72_l0_ok
private theorem st_2875_ok : ∃ st mv, certSigmaS10Tbl.get 2875 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2875) (mv := MD d72) rfl (checkSigmaMove_desub_of rfl d72_ok)

private def sl1 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3675 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2341 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2876 sl1 = true := rfl

private def st_2877 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d84_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d84_tl_ok : checkDesubChildren certSigmaS10Tbl st_2877 A0 0 F 2 d84_tl = true := rfl
private def d85_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1419 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1425 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d85_tl_ok : checkDesubChildren certSigmaS10Tbl st_2877 (A0.setP 0 1) 1 T 9 d85_tl = true := rfl
private def d86 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1413 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1422 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d86_ok : checkDesubTree certSigmaS10Tbl st_2877 ((A0.setP 0 1).setS 1 8) d86 = true := rfl
private def d85_l8 : List DesubTree := d86 :: d85_tl
private theorem d85_l8_ok : checkDesubChildren certSigmaS10Tbl st_2877 (A0.setP 0 1) 1 T 8 d85_l8 = true := checkDesubChildren_cons_of d86_ok d85_tl_ok
private def d87 : DesubTree := (DG 3 0)
private theorem d87_ok : checkDesubTree certSigmaS10Tbl st_2877 ((A0.setP 0 1).setS 1 7) d87 = true := rfl
private def d85_l7 : List DesubTree := d87 :: d85_l8
private theorem d85_l7_ok : checkDesubChildren certSigmaS10Tbl st_2877 (A0.setP 0 1) 1 T 7 d85_l7 = true := checkDesubChildren_cons_of d87_ok d85_l8_ok
private def d88 : DesubTree := (DG 3 0)
private theorem d88_ok : checkDesubTree certSigmaS10Tbl st_2877 ((A0.setP 0 1).setS 1 6) d88 = true := rfl
private def d85_l6 : List DesubTree := d88 :: d85_l7
private theorem d85_l6_ok : checkDesubChildren certSigmaS10Tbl st_2877 (A0.setP 0 1) 1 T 6 d85_l6 = true := checkDesubChildren_cons_of d88_ok d85_l7_ok
private def d89 : DesubTree := (DG 3 0)
private theorem d89_ok : checkDesubTree certSigmaS10Tbl st_2877 ((A0.setP 0 1).setS 1 5) d89 = true := rfl
private def d85_l5 : List DesubTree := d89 :: d85_l6
private theorem d85_l5_ok : checkDesubChildren certSigmaS10Tbl st_2877 (A0.setP 0 1) 1 T 5 d85_l5 = true := checkDesubChildren_cons_of d89_ok d85_l6_ok
private def d90 : DesubTree := (DG 3 0)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl st_2877 ((A0.setP 0 1).setS 1 4) d90 = true := rfl
private def d85_l4 : List DesubTree := d90 :: d85_l5
private theorem d85_l4_ok : checkDesubChildren certSigmaS10Tbl st_2877 (A0.setP 0 1) 1 T 4 d85_l4 = true := checkDesubChildren_cons_of d90_ok d85_l5_ok
private def d91 : DesubTree := (DG 3 0)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl st_2877 ((A0.setP 0 1).setS 1 3) d91 = true := rfl
private def d85_l3 : List DesubTree := d91 :: d85_l4
private theorem d85_l3_ok : checkDesubChildren certSigmaS10Tbl st_2877 (A0.setP 0 1) 1 T 3 d85_l3 = true := checkDesubChildren_cons_of d91_ok d85_l4_ok
private def d92 : DesubTree := (DG 3 0)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl st_2877 ((A0.setP 0 1).setS 1 2) d92 = true := rfl
private def d85_l2 : List DesubTree := d92 :: d85_l3
private theorem d85_l2_ok : checkDesubChildren certSigmaS10Tbl st_2877 (A0.setP 0 1) 1 T 2 d85_l2 = true := checkDesubChildren_cons_of d92_ok d85_l3_ok
private def d93 : DesubTree := (DG 3 0)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl st_2877 ((A0.setP 0 1).setS 1 1) d93 = true := rfl
private def d85_l1 : List DesubTree := d93 :: d85_l2
private theorem d85_l1_ok : checkDesubChildren certSigmaS10Tbl st_2877 (A0.setP 0 1) 1 T 1 d85_l1 = true := checkDesubChildren_cons_of d93_ok d85_l2_ok
private def d94 : DesubTree := (DG 3 0)
private theorem d94_ok : checkDesubTree certSigmaS10Tbl st_2877 ((A0.setP 0 1).setS 1 0) d94 = true := rfl
private def d85_l0 : List DesubTree := d94 :: d85_l1
private theorem d85_l0_ok : checkDesubChildren certSigmaS10Tbl st_2877 (A0.setP 0 1) 1 T 0 d85_l0 = true := checkDesubChildren_cons_of d94_ok d85_l1_ok
private def d85 : DesubTree := BS 1 d85_l0
private theorem d85_ok : checkDesubTree certSigmaS10Tbl st_2877 (A0.setP 0 1) d85 = true := checkDesubTree_branchS_of rfl d85_l0_ok
private def d84_l1 : List DesubTree := d85 :: d84_tl
private theorem d84_l1_ok : checkDesubChildren certSigmaS10Tbl st_2877 A0 0 F 1 d84_l1 = true := checkDesubChildren_cons_of d85_ok d84_tl_ok
private def d95 : DesubTree := (DR 0)
private theorem d95_ok : checkDesubTree certSigmaS10Tbl st_2877 (A0.setP 0 0) d95 = true := rfl
private def d84_l0 : List DesubTree := d95 :: d84_l1
private theorem d84_l0_ok : checkDesubChildren certSigmaS10Tbl st_2877 A0 0 F 0 d84_l0 = true := checkDesubChildren_cons_of d95_ok d84_l1_ok
private def d84 : DesubTree := BP 0 d84_l0
private theorem d84_ok : checkDesubTree certSigmaS10Tbl st_2877 A0 d84 = true := checkDesubTree_branchP_of rfl d84_l0_ok
private theorem st_2877_ok : ∃ st mv, certSigmaS10Tbl.get 2877 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2877) (mv := MD d84) rfl (checkSigmaMove_desub_of rfl d84_ok)

private def sl2 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2347 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2878 sl2 = true := rfl

private def st_2879 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d96_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d96_tl_ok : checkDesubChildren certSigmaS10Tbl st_2879 A0 0 F 2 d96_tl = true := rfl
private def d97_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3678 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3680 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d97_tl_ok : checkDesubChildren certSigmaS10Tbl st_2879 (A0.setP 0 1) 1 T 9 d97_tl = true := rfl
private def d98 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3677 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3679 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d98_ok : checkDesubTree certSigmaS10Tbl st_2879 ((A0.setP 0 1).setS 1 8) d98 = true := rfl
private def d97_l8 : List DesubTree := d98 :: d97_tl
private theorem d97_l8_ok : checkDesubChildren certSigmaS10Tbl st_2879 (A0.setP 0 1) 1 T 8 d97_l8 = true := checkDesubChildren_cons_of d98_ok d97_tl_ok
private def d99 : DesubTree := (DG 3 0)
private theorem d99_ok : checkDesubTree certSigmaS10Tbl st_2879 ((A0.setP 0 1).setS 1 7) d99 = true := rfl
private def d97_l7 : List DesubTree := d99 :: d97_l8
private theorem d97_l7_ok : checkDesubChildren certSigmaS10Tbl st_2879 (A0.setP 0 1) 1 T 7 d97_l7 = true := checkDesubChildren_cons_of d99_ok d97_l8_ok
private def d100 : DesubTree := (DG 3 0)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl st_2879 ((A0.setP 0 1).setS 1 6) d100 = true := rfl
private def d97_l6 : List DesubTree := d100 :: d97_l7
private theorem d97_l6_ok : checkDesubChildren certSigmaS10Tbl st_2879 (A0.setP 0 1) 1 T 6 d97_l6 = true := checkDesubChildren_cons_of d100_ok d97_l7_ok
private def d101 : DesubTree := (DG 3 0)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl st_2879 ((A0.setP 0 1).setS 1 5) d101 = true := rfl
private def d97_l5 : List DesubTree := d101 :: d97_l6
private theorem d97_l5_ok : checkDesubChildren certSigmaS10Tbl st_2879 (A0.setP 0 1) 1 T 5 d97_l5 = true := checkDesubChildren_cons_of d101_ok d97_l6_ok
private def d102 : DesubTree := (DG 3 0)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl st_2879 ((A0.setP 0 1).setS 1 4) d102 = true := rfl
private def d97_l4 : List DesubTree := d102 :: d97_l5
private theorem d97_l4_ok : checkDesubChildren certSigmaS10Tbl st_2879 (A0.setP 0 1) 1 T 4 d97_l4 = true := checkDesubChildren_cons_of d102_ok d97_l5_ok
private def d103 : DesubTree := (DG 3 0)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl st_2879 ((A0.setP 0 1).setS 1 3) d103 = true := rfl
private def d97_l3 : List DesubTree := d103 :: d97_l4
private theorem d97_l3_ok : checkDesubChildren certSigmaS10Tbl st_2879 (A0.setP 0 1) 1 T 3 d97_l3 = true := checkDesubChildren_cons_of d103_ok d97_l4_ok
private def d104 : DesubTree := (DG 3 0)
private theorem d104_ok : checkDesubTree certSigmaS10Tbl st_2879 ((A0.setP 0 1).setS 1 2) d104 = true := rfl
private def d97_l2 : List DesubTree := d104 :: d97_l3
private theorem d97_l2_ok : checkDesubChildren certSigmaS10Tbl st_2879 (A0.setP 0 1) 1 T 2 d97_l2 = true := checkDesubChildren_cons_of d104_ok d97_l3_ok
private def d105 : DesubTree := (DG 3 0)
private theorem d105_ok : checkDesubTree certSigmaS10Tbl st_2879 ((A0.setP 0 1).setS 1 1) d105 = true := rfl
private def d97_l1 : List DesubTree := d105 :: d97_l2
private theorem d97_l1_ok : checkDesubChildren certSigmaS10Tbl st_2879 (A0.setP 0 1) 1 T 1 d97_l1 = true := checkDesubChildren_cons_of d105_ok d97_l2_ok
private def d106 : DesubTree := (DG 3 0)
private theorem d106_ok : checkDesubTree certSigmaS10Tbl st_2879 ((A0.setP 0 1).setS 1 0) d106 = true := rfl
private def d97_l0 : List DesubTree := d106 :: d97_l1
private theorem d97_l0_ok : checkDesubChildren certSigmaS10Tbl st_2879 (A0.setP 0 1) 1 T 0 d97_l0 = true := checkDesubChildren_cons_of d106_ok d97_l1_ok
private def d97 : DesubTree := BS 1 d97_l0
private theorem d97_ok : checkDesubTree certSigmaS10Tbl st_2879 (A0.setP 0 1) d97 = true := checkDesubTree_branchS_of rfl d97_l0_ok
private def d96_l1 : List DesubTree := d97 :: d96_tl
private theorem d96_l1_ok : checkDesubChildren certSigmaS10Tbl st_2879 A0 0 F 1 d96_l1 = true := checkDesubChildren_cons_of d97_ok d96_tl_ok
private def d107 : DesubTree := (DR 0)
private theorem d107_ok : checkDesubTree certSigmaS10Tbl st_2879 (A0.setP 0 0) d107 = true := rfl
private def d96_l0 : List DesubTree := d107 :: d96_l1
private theorem d96_l0_ok : checkDesubChildren certSigmaS10Tbl st_2879 A0 0 F 0 d96_l0 = true := checkDesubChildren_cons_of d107_ok d96_l1_ok
private def d96 : DesubTree := BP 0 d96_l0
private theorem d96_ok : checkDesubTree certSigmaS10Tbl st_2879 A0 d96 = true := checkDesubTree_branchP_of rfl d96_l0_ok
private theorem st_2879_ok : ∃ st mv, certSigmaS10Tbl.get 2879 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2879) (mv := MD d96) rfl (checkSigmaMove_desub_of rfl d96_ok)

private def sl3 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3681 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3682 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2880 sl3 = true := rfl

private def st_2881 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F,F]] [F] [])] 7)
private def d108_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d108_tl_ok : checkDesubChildren certSigmaS10Tbl st_2881 A0 0 T 7 d108_tl = true := rfl
private def d109_tl : List DesubTree := [(DG 2 1)]
private theorem d109_tl_ok : checkDesubChildren certSigmaS10Tbl st_2881 (A0.setS 0 6) 1 F 8 d109_tl = true := rfl
private def d110_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 730 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d110_tl_ok : checkDesubChildren certSigmaS10Tbl st_2881 ((A0.setS 0 6).setP 1 7) 2 T 0 d110_tl = true := rfl
private def d110 : DesubTree := BS 2 d110_tl
private theorem d110_ok : checkDesubTree certSigmaS10Tbl st_2881 ((A0.setS 0 6).setP 1 7) d110 = true := checkDesubTree_branchS_of rfl d110_tl_ok
private def d109_l7 : List DesubTree := d110 :: d109_tl
private theorem d109_l7_ok : checkDesubChildren certSigmaS10Tbl st_2881 (A0.setS 0 6) 1 F 7 d109_l7 = true := checkDesubChildren_cons_of d110_ok d109_tl_ok
private def d111 : DesubTree := (DG 2 1)
private theorem d111_ok : checkDesubTree certSigmaS10Tbl st_2881 ((A0.setS 0 6).setP 1 6) d111 = true := rfl
private def d109_l6 : List DesubTree := d111 :: d109_l7
private theorem d109_l6_ok : checkDesubChildren certSigmaS10Tbl st_2881 (A0.setS 0 6) 1 F 6 d109_l6 = true := checkDesubChildren_cons_of d111_ok d109_l7_ok
private def d112 : DesubTree := (DG 2 1)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl st_2881 ((A0.setS 0 6).setP 1 5) d112 = true := rfl
private def d109_l5 : List DesubTree := d112 :: d109_l6
private theorem d109_l5_ok : checkDesubChildren certSigmaS10Tbl st_2881 (A0.setS 0 6) 1 F 5 d109_l5 = true := checkDesubChildren_cons_of d112_ok d109_l6_ok
private def d113 : DesubTree := (DG 2 1)
private theorem d113_ok : checkDesubTree certSigmaS10Tbl st_2881 ((A0.setS 0 6).setP 1 4) d113 = true := rfl
private def d109_l4 : List DesubTree := d113 :: d109_l5
private theorem d109_l4_ok : checkDesubChildren certSigmaS10Tbl st_2881 (A0.setS 0 6) 1 F 4 d109_l4 = true := checkDesubChildren_cons_of d113_ok d109_l5_ok
private def d114 : DesubTree := (DG 2 1)
private theorem d114_ok : checkDesubTree certSigmaS10Tbl st_2881 ((A0.setS 0 6).setP 1 3) d114 = true := rfl
private def d109_l3 : List DesubTree := d114 :: d109_l4
private theorem d109_l3_ok : checkDesubChildren certSigmaS10Tbl st_2881 (A0.setS 0 6) 1 F 3 d109_l3 = true := checkDesubChildren_cons_of d114_ok d109_l4_ok
private def d115 : DesubTree := (DG 2 1)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl st_2881 ((A0.setS 0 6).setP 1 2) d115 = true := rfl
private def d109_l2 : List DesubTree := d115 :: d109_l3
private theorem d109_l2_ok : checkDesubChildren certSigmaS10Tbl st_2881 (A0.setS 0 6) 1 F 2 d109_l2 = true := checkDesubChildren_cons_of d115_ok d109_l3_ok
private def d116 : DesubTree := (DG 2 1)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl st_2881 ((A0.setS 0 6).setP 1 1) d116 = true := rfl
private def d109_l1 : List DesubTree := d116 :: d109_l2
private theorem d109_l1_ok : checkDesubChildren certSigmaS10Tbl st_2881 (A0.setS 0 6) 1 F 1 d109_l1 = true := checkDesubChildren_cons_of d116_ok d109_l2_ok
private def d117 : DesubTree := (DG 2 1)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl st_2881 ((A0.setS 0 6).setP 1 0) d117 = true := rfl
private def d109_l0 : List DesubTree := d117 :: d109_l1
private theorem d109_l0_ok : checkDesubChildren certSigmaS10Tbl st_2881 (A0.setS 0 6) 1 F 0 d109_l0 = true := checkDesubChildren_cons_of d117_ok d109_l1_ok
private def d109 : DesubTree := BP 1 d109_l0
private theorem d109_ok : checkDesubTree certSigmaS10Tbl st_2881 (A0.setS 0 6) d109 = true := checkDesubTree_branchP_of rfl d109_l0_ok
private def d108_l6 : List DesubTree := d109 :: d108_tl
private theorem d108_l6_ok : checkDesubChildren certSigmaS10Tbl st_2881 A0 0 T 6 d108_l6 = true := checkDesubChildren_cons_of d109_ok d108_tl_ok
private def d118 : DesubTree := (DL 0)
private theorem d118_ok : checkDesubTree certSigmaS10Tbl st_2881 (A0.setS 0 5) d118 = true := rfl
private def d108_l5 : List DesubTree := d118 :: d108_l6
private theorem d108_l5_ok : checkDesubChildren certSigmaS10Tbl st_2881 A0 0 T 5 d108_l5 = true := checkDesubChildren_cons_of d118_ok d108_l6_ok
private def d119 : DesubTree := (DL 0)
private theorem d119_ok : checkDesubTree certSigmaS10Tbl st_2881 (A0.setS 0 4) d119 = true := rfl
private def d108_l4 : List DesubTree := d119 :: d108_l5
private theorem d108_l4_ok : checkDesubChildren certSigmaS10Tbl st_2881 A0 0 T 4 d108_l4 = true := checkDesubChildren_cons_of d119_ok d108_l5_ok
private def d120 : DesubTree := (DL 0)
private theorem d120_ok : checkDesubTree certSigmaS10Tbl st_2881 (A0.setS 0 3) d120 = true := rfl
private def d108_l3 : List DesubTree := d120 :: d108_l4
private theorem d108_l3_ok : checkDesubChildren certSigmaS10Tbl st_2881 A0 0 T 3 d108_l3 = true := checkDesubChildren_cons_of d120_ok d108_l4_ok
private def d121 : DesubTree := (DL 0)
private theorem d121_ok : checkDesubTree certSigmaS10Tbl st_2881 (A0.setS 0 2) d121 = true := rfl
private def d108_l2 : List DesubTree := d121 :: d108_l3
private theorem d108_l2_ok : checkDesubChildren certSigmaS10Tbl st_2881 A0 0 T 2 d108_l2 = true := checkDesubChildren_cons_of d121_ok d108_l3_ok
private def d122 : DesubTree := (DL 0)
private theorem d122_ok : checkDesubTree certSigmaS10Tbl st_2881 (A0.setS 0 1) d122 = true := rfl
private def d108_l1 : List DesubTree := d122 :: d108_l2
private theorem d108_l1_ok : checkDesubChildren certSigmaS10Tbl st_2881 A0 0 T 1 d108_l1 = true := checkDesubChildren_cons_of d122_ok d108_l2_ok
private def d123 : DesubTree := (DL 0)
private theorem d123_ok : checkDesubTree certSigmaS10Tbl st_2881 (A0.setS 0 0) d123 = true := rfl
private def d108_l0 : List DesubTree := d123 :: d108_l1
private theorem d108_l0_ok : checkDesubChildren certSigmaS10Tbl st_2881 A0 0 T 0 d108_l0 = true := checkDesubChildren_cons_of d123_ok d108_l1_ok
private def d108 : DesubTree := BS 0 d108_l0
private theorem d108_ok : checkDesubTree certSigmaS10Tbl st_2881 A0 d108 = true := checkDesubTree_branchS_of rfl d108_l0_ok
private theorem st_2881_ok : ∃ st mv, certSigmaS10Tbl.get 2881 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2881) (mv := MD d108) rfl (checkSigmaMove_desub_of rfl d108_ok)

private def st_2882 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 7)
private def d124_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d124_tl_ok : checkDesubChildren certSigmaS10Tbl st_2882 A0 0 T 7 d124_tl = true := rfl
private def d125_tl : List DesubTree := [(DG 2 1)]
private theorem d125_tl_ok : checkDesubChildren certSigmaS10Tbl st_2882 (A0.setS 0 6) 1 F 8 d125_tl = true := rfl
private def d126_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d126_tl_ok : checkDesubChildren certSigmaS10Tbl st_2882 ((A0.setS 0 6).setP 1 7) 2 T 0 d126_tl = true := rfl
private def d126 : DesubTree := BS 2 d126_tl
private theorem d126_ok : checkDesubTree certSigmaS10Tbl st_2882 ((A0.setS 0 6).setP 1 7) d126 = true := checkDesubTree_branchS_of rfl d126_tl_ok
private def d125_l7 : List DesubTree := d126 :: d125_tl
private theorem d125_l7_ok : checkDesubChildren certSigmaS10Tbl st_2882 (A0.setS 0 6) 1 F 7 d125_l7 = true := checkDesubChildren_cons_of d126_ok d125_tl_ok
private def d127 : DesubTree := (DG 2 1)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl st_2882 ((A0.setS 0 6).setP 1 6) d127 = true := rfl
private def d125_l6 : List DesubTree := d127 :: d125_l7
private theorem d125_l6_ok : checkDesubChildren certSigmaS10Tbl st_2882 (A0.setS 0 6) 1 F 6 d125_l6 = true := checkDesubChildren_cons_of d127_ok d125_l7_ok
private def d128 : DesubTree := (DG 2 1)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl st_2882 ((A0.setS 0 6).setP 1 5) d128 = true := rfl
private def d125_l5 : List DesubTree := d128 :: d125_l6
private theorem d125_l5_ok : checkDesubChildren certSigmaS10Tbl st_2882 (A0.setS 0 6) 1 F 5 d125_l5 = true := checkDesubChildren_cons_of d128_ok d125_l6_ok
private def d129 : DesubTree := (DG 2 1)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl st_2882 ((A0.setS 0 6).setP 1 4) d129 = true := rfl
private def d125_l4 : List DesubTree := d129 :: d125_l5
private theorem d125_l4_ok : checkDesubChildren certSigmaS10Tbl st_2882 (A0.setS 0 6) 1 F 4 d125_l4 = true := checkDesubChildren_cons_of d129_ok d125_l5_ok
private def d130 : DesubTree := (DG 2 1)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl st_2882 ((A0.setS 0 6).setP 1 3) d130 = true := rfl
private def d125_l3 : List DesubTree := d130 :: d125_l4
private theorem d125_l3_ok : checkDesubChildren certSigmaS10Tbl st_2882 (A0.setS 0 6) 1 F 3 d125_l3 = true := checkDesubChildren_cons_of d130_ok d125_l4_ok
private def d131 : DesubTree := (DG 2 1)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl st_2882 ((A0.setS 0 6).setP 1 2) d131 = true := rfl
private def d125_l2 : List DesubTree := d131 :: d125_l3
private theorem d125_l2_ok : checkDesubChildren certSigmaS10Tbl st_2882 (A0.setS 0 6) 1 F 2 d125_l2 = true := checkDesubChildren_cons_of d131_ok d125_l3_ok
private def d132 : DesubTree := (DG 2 1)
private theorem d132_ok : checkDesubTree certSigmaS10Tbl st_2882 ((A0.setS 0 6).setP 1 1) d132 = true := rfl
private def d125_l1 : List DesubTree := d132 :: d125_l2
private theorem d125_l1_ok : checkDesubChildren certSigmaS10Tbl st_2882 (A0.setS 0 6) 1 F 1 d125_l1 = true := checkDesubChildren_cons_of d132_ok d125_l2_ok
private def d133 : DesubTree := (DG 2 1)
private theorem d133_ok : checkDesubTree certSigmaS10Tbl st_2882 ((A0.setS 0 6).setP 1 0) d133 = true := rfl
private def d125_l0 : List DesubTree := d133 :: d125_l1
private theorem d125_l0_ok : checkDesubChildren certSigmaS10Tbl st_2882 (A0.setS 0 6) 1 F 0 d125_l0 = true := checkDesubChildren_cons_of d133_ok d125_l1_ok
private def d125 : DesubTree := BP 1 d125_l0
private theorem d125_ok : checkDesubTree certSigmaS10Tbl st_2882 (A0.setS 0 6) d125 = true := checkDesubTree_branchP_of rfl d125_l0_ok
private def d124_l6 : List DesubTree := d125 :: d124_tl
private theorem d124_l6_ok : checkDesubChildren certSigmaS10Tbl st_2882 A0 0 T 6 d124_l6 = true := checkDesubChildren_cons_of d125_ok d124_tl_ok
private def d134 : DesubTree := (DL 0)
private theorem d134_ok : checkDesubTree certSigmaS10Tbl st_2882 (A0.setS 0 5) d134 = true := rfl
private def d124_l5 : List DesubTree := d134 :: d124_l6
private theorem d124_l5_ok : checkDesubChildren certSigmaS10Tbl st_2882 A0 0 T 5 d124_l5 = true := checkDesubChildren_cons_of d134_ok d124_l6_ok
private def d135 : DesubTree := (DL 0)
private theorem d135_ok : checkDesubTree certSigmaS10Tbl st_2882 (A0.setS 0 4) d135 = true := rfl
private def d124_l4 : List DesubTree := d135 :: d124_l5
private theorem d124_l4_ok : checkDesubChildren certSigmaS10Tbl st_2882 A0 0 T 4 d124_l4 = true := checkDesubChildren_cons_of d135_ok d124_l5_ok
private def d136 : DesubTree := (DL 0)
private theorem d136_ok : checkDesubTree certSigmaS10Tbl st_2882 (A0.setS 0 3) d136 = true := rfl
private def d124_l3 : List DesubTree := d136 :: d124_l4
private theorem d124_l3_ok : checkDesubChildren certSigmaS10Tbl st_2882 A0 0 T 3 d124_l3 = true := checkDesubChildren_cons_of d136_ok d124_l4_ok
private def d137 : DesubTree := (DL 0)
private theorem d137_ok : checkDesubTree certSigmaS10Tbl st_2882 (A0.setS 0 2) d137 = true := rfl
private def d124_l2 : List DesubTree := d137 :: d124_l3
private theorem d124_l2_ok : checkDesubChildren certSigmaS10Tbl st_2882 A0 0 T 2 d124_l2 = true := checkDesubChildren_cons_of d137_ok d124_l3_ok
private def d138 : DesubTree := (DL 0)
private theorem d138_ok : checkDesubTree certSigmaS10Tbl st_2882 (A0.setS 0 1) d138 = true := rfl
private def d124_l1 : List DesubTree := d138 :: d124_l2
private theorem d124_l1_ok : checkDesubChildren certSigmaS10Tbl st_2882 A0 0 T 1 d124_l1 = true := checkDesubChildren_cons_of d138_ok d124_l2_ok
private def d139 : DesubTree := (DL 0)
private theorem d139_ok : checkDesubTree certSigmaS10Tbl st_2882 (A0.setS 0 0) d139 = true := rfl
private def d124_l0 : List DesubTree := d139 :: d124_l1
private theorem d124_l0_ok : checkDesubChildren certSigmaS10Tbl st_2882 A0 0 T 0 d124_l0 = true := checkDesubChildren_cons_of d139_ok d124_l1_ok
private def d124 : DesubTree := BS 0 d124_l0
private theorem d124_ok : checkDesubTree certSigmaS10Tbl st_2882 A0 d124 = true := checkDesubTree_branchS_of rfl d124_l0_ok
private theorem st_2882_ok : ∃ st mv, certSigmaS10Tbl.get 2882 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2882) (mv := MD d124) rfl (checkSigmaMove_desub_of rfl d124_ok)

private def st_2883 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F]] [F] [])] 7)
private def d140_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d140_tl_ok : checkDesubChildren certSigmaS10Tbl st_2883 A0 0 F 2 d140_tl = true := rfl
private def d141_tl : List DesubTree := []
private theorem d141_tl_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 11 d141_tl = true := rfl
private def d142_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d142_tl_ok : checkDesubChildren certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 10) 2 F 2 d142_tl = true := rfl
private def d143_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 742 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d143_tl_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d143_tl = true := rfl
private def d144 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 738 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d144_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d144 = true := rfl
private def d143_l8 : List DesubTree := d144 :: d143_tl
private theorem d143_l8_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d143_l8 = true := checkDesubChildren_cons_of d144_ok d143_tl_ok
private def d145 : DesubTree := (DL 0)
private theorem d145_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d145 = true := rfl
private def d143_l7 : List DesubTree := d145 :: d143_l8
private theorem d143_l7_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d143_l7 = true := checkDesubChildren_cons_of d145_ok d143_l8_ok
private def d146 : DesubTree := (DL 0)
private theorem d146_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d146 = true := rfl
private def d143_l6 : List DesubTree := d146 :: d143_l7
private theorem d143_l6_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d143_l6 = true := checkDesubChildren_cons_of d146_ok d143_l7_ok
private def d147 : DesubTree := (DL 0)
private theorem d147_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d147 = true := rfl
private def d143_l5 : List DesubTree := d147 :: d143_l6
private theorem d143_l5_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d143_l5 = true := checkDesubChildren_cons_of d147_ok d143_l6_ok
private def d148 : DesubTree := (DL 0)
private theorem d148_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d148 = true := rfl
private def d143_l4 : List DesubTree := d148 :: d143_l5
private theorem d143_l4_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d143_l4 = true := checkDesubChildren_cons_of d148_ok d143_l5_ok
private def d149 : DesubTree := (DL 0)
private theorem d149_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d149 = true := rfl
private def d143_l3 : List DesubTree := d149 :: d143_l4
private theorem d143_l3_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d143_l3 = true := checkDesubChildren_cons_of d149_ok d143_l4_ok
private def d150 : DesubTree := (DL 0)
private theorem d150_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d150 = true := rfl
private def d143_l2 : List DesubTree := d150 :: d143_l3
private theorem d143_l2_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d143_l2 = true := checkDesubChildren_cons_of d150_ok d143_l3_ok
private def d151 : DesubTree := (DL 0)
private theorem d151_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d151 = true := rfl
private def d143_l1 : List DesubTree := d151 :: d143_l2
private theorem d143_l1_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d143_l1 = true := checkDesubChildren_cons_of d151_ok d143_l2_ok
private def d152 : DesubTree := (DL 0)
private theorem d152_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d152 = true := rfl
private def d143_l0 : List DesubTree := d152 :: d143_l1
private theorem d143_l0_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d143_l0 = true := checkDesubChildren_cons_of d152_ok d143_l1_ok
private def d143 : DesubTree := BS 0 d143_l0
private theorem d143_ok : checkDesubTree certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 1) d143 = true := checkDesubTree_branchS_of rfl d143_l0_ok
private def d142_l1 : List DesubTree := d143 :: d142_tl
private theorem d142_l1_ok : checkDesubChildren certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 10) 2 F 1 d142_l1 = true := checkDesubChildren_cons_of d143_ok d142_tl_ok
private def d153 : DesubTree := (DG 6 1)
private theorem d153_ok : checkDesubTree certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 10).setP 2 0) d153 = true := rfl
private def d142_l0 : List DesubTree := d153 :: d142_l1
private theorem d142_l0_ok : checkDesubChildren certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 10) 2 F 0 d142_l0 = true := checkDesubChildren_cons_of d153_ok d142_l1_ok
private def d142 : DesubTree := BP 2 d142_l0
private theorem d142_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 10) d142 = true := checkDesubTree_branchP_of rfl d142_l0_ok
private def d141_l10 : List DesubTree := d142 :: d141_tl
private theorem d141_l10_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 10 d141_l10 = true := checkDesubChildren_cons_of d142_ok d141_tl_ok
private def d154 : DesubTree := (DG 2 0)
private theorem d154_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 9) d154 = true := rfl
private def d141_l9 : List DesubTree := d154 :: d141_l10
private theorem d141_l9_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 9 d141_l9 = true := checkDesubChildren_cons_of d154_ok d141_l10_ok
private def d155_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d155_tl_ok : checkDesubChildren certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 8) 2 F 2 d155_tl = true := rfl
private def d156_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 741 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 743 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d156_tl_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d156_tl = true := rfl
private def d157 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d157_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d157 = true := rfl
private def d156_l8 : List DesubTree := d157 :: d156_tl
private theorem d156_l8_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d156_l8 = true := checkDesubChildren_cons_of d157_ok d156_tl_ok
private def d158 : DesubTree := (DL 0)
private theorem d158_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d158 = true := rfl
private def d156_l7 : List DesubTree := d158 :: d156_l8
private theorem d156_l7_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d156_l7 = true := checkDesubChildren_cons_of d158_ok d156_l8_ok
private def d159 : DesubTree := (DL 0)
private theorem d159_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d159 = true := rfl
private def d156_l6 : List DesubTree := d159 :: d156_l7
private theorem d156_l6_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d156_l6 = true := checkDesubChildren_cons_of d159_ok d156_l7_ok
private def d160 : DesubTree := (DL 0)
private theorem d160_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d160 = true := rfl
private def d156_l5 : List DesubTree := d160 :: d156_l6
private theorem d156_l5_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d156_l5 = true := checkDesubChildren_cons_of d160_ok d156_l6_ok
private def d161 : DesubTree := (DL 0)
private theorem d161_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d161 = true := rfl
private def d156_l4 : List DesubTree := d161 :: d156_l5
private theorem d156_l4_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d156_l4 = true := checkDesubChildren_cons_of d161_ok d156_l5_ok
private def d162 : DesubTree := (DL 0)
private theorem d162_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d162 = true := rfl
private def d156_l3 : List DesubTree := d162 :: d156_l4
private theorem d156_l3_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d156_l3 = true := checkDesubChildren_cons_of d162_ok d156_l4_ok
private def d163 : DesubTree := (DL 0)
private theorem d163_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d163 = true := rfl
private def d156_l2 : List DesubTree := d163 :: d156_l3
private theorem d156_l2_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d156_l2 = true := checkDesubChildren_cons_of d163_ok d156_l3_ok
private def d164 : DesubTree := (DL 0)
private theorem d164_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d164 = true := rfl
private def d156_l1 : List DesubTree := d164 :: d156_l2
private theorem d156_l1_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d156_l1 = true := checkDesubChildren_cons_of d164_ok d156_l2_ok
private def d165 : DesubTree := (DL 0)
private theorem d165_ok : checkDesubTree certSigmaS10Tbl st_2883 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d165 = true := rfl
private def d156_l0 : List DesubTree := d165 :: d156_l1
private theorem d156_l0_ok : checkDesubChildren certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d156_l0 = true := checkDesubChildren_cons_of d165_ok d156_l1_ok
private def d156 : DesubTree := BS 0 d156_l0
private theorem d156_ok : checkDesubTree certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 1) d156 = true := checkDesubTree_branchS_of rfl d156_l0_ok
private def d155_l1 : List DesubTree := d156 :: d155_tl
private theorem d155_l1_ok : checkDesubChildren certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 8) 2 F 1 d155_l1 = true := checkDesubChildren_cons_of d156_ok d155_tl_ok
private def d166 : DesubTree := (DG 6 1)
private theorem d166_ok : checkDesubTree certSigmaS10Tbl st_2883 (((A0.setP 0 1).setS 1 8).setP 2 0) d166 = true := rfl
private def d155_l0 : List DesubTree := d166 :: d155_l1
private theorem d155_l0_ok : checkDesubChildren certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 8) 2 F 0 d155_l0 = true := checkDesubChildren_cons_of d166_ok d155_l1_ok
private def d155 : DesubTree := BP 2 d155_l0
private theorem d155_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 8) d155 = true := checkDesubTree_branchP_of rfl d155_l0_ok
private def d141_l8 : List DesubTree := d155 :: d141_l9
private theorem d141_l8_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 8 d141_l8 = true := checkDesubChildren_cons_of d155_ok d141_l9_ok
private def d167 : DesubTree := (DG 2 0)
private theorem d167_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 7) d167 = true := rfl
private def d141_l7 : List DesubTree := d167 :: d141_l8
private theorem d141_l7_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 7 d141_l7 = true := checkDesubChildren_cons_of d167_ok d141_l8_ok
private def d168 : DesubTree := (DG 2 0)
private theorem d168_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 6) d168 = true := rfl
private def d141_l6 : List DesubTree := d168 :: d141_l7
private theorem d141_l6_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 6 d141_l6 = true := checkDesubChildren_cons_of d168_ok d141_l7_ok
private def d169 : DesubTree := (DG 2 0)
private theorem d169_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 5) d169 = true := rfl
private def d141_l5 : List DesubTree := d169 :: d141_l6
private theorem d141_l5_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 5 d141_l5 = true := checkDesubChildren_cons_of d169_ok d141_l6_ok
private def d170 : DesubTree := (DG 2 0)
private theorem d170_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 4) d170 = true := rfl
private def d141_l4 : List DesubTree := d170 :: d141_l5
private theorem d141_l4_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 4 d141_l4 = true := checkDesubChildren_cons_of d170_ok d141_l5_ok
private def d171 : DesubTree := (DG 2 0)
private theorem d171_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 3) d171 = true := rfl
private def d141_l3 : List DesubTree := d171 :: d141_l4
private theorem d141_l3_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 3 d141_l3 = true := checkDesubChildren_cons_of d171_ok d141_l4_ok
private def d172 : DesubTree := (DG 2 0)
private theorem d172_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 2) d172 = true := rfl
private def d141_l2 : List DesubTree := d172 :: d141_l3
private theorem d141_l2_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 2 d141_l2 = true := checkDesubChildren_cons_of d172_ok d141_l3_ok
private def d173 : DesubTree := (DG 2 0)
private theorem d173_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 1) d173 = true := rfl
private def d141_l1 : List DesubTree := d173 :: d141_l2
private theorem d141_l1_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 1 d141_l1 = true := checkDesubChildren_cons_of d173_ok d141_l2_ok
private def d174 : DesubTree := (DG 2 0)
private theorem d174_ok : checkDesubTree certSigmaS10Tbl st_2883 ((A0.setP 0 1).setS 1 0) d174 = true := rfl
private def d141_l0 : List DesubTree := d174 :: d141_l1
private theorem d141_l0_ok : checkDesubChildren certSigmaS10Tbl st_2883 (A0.setP 0 1) 1 T 0 d141_l0 = true := checkDesubChildren_cons_of d174_ok d141_l1_ok
private def d141 : DesubTree := BS 1 d141_l0
private theorem d141_ok : checkDesubTree certSigmaS10Tbl st_2883 (A0.setP 0 1) d141 = true := checkDesubTree_branchS_of rfl d141_l0_ok
private def d140_l1 : List DesubTree := d141 :: d140_tl
private theorem d140_l1_ok : checkDesubChildren certSigmaS10Tbl st_2883 A0 0 F 1 d140_l1 = true := checkDesubChildren_cons_of d141_ok d140_tl_ok
private def d175 : DesubTree := (DR 0)
private theorem d175_ok : checkDesubTree certSigmaS10Tbl st_2883 (A0.setP 0 0) d175 = true := rfl
private def d140_l0 : List DesubTree := d175 :: d140_l1
private theorem d140_l0_ok : checkDesubChildren certSigmaS10Tbl st_2883 A0 0 F 0 d140_l0 = true := checkDesubChildren_cons_of d175_ok d140_l1_ok
private def d140 : DesubTree := BP 0 d140_l0
private theorem d140_ok : checkDesubTree certSigmaS10Tbl st_2883 A0 d140 = true := checkDesubTree_branchP_of rfl d140_l0_ok
private theorem st_2883_ok : ∃ st mv, certSigmaS10Tbl.get 2883 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2883) (mv := MD d140) rfl (checkSigmaMove_desub_of rfl d140_ok)

private def st_2884 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d176_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d176_tl_ok : checkDesubChildren certSigmaS10Tbl st_2884 A0 0 F 2 d176_tl = true := rfl
private def d177_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 748 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d177_tl_ok : checkDesubChildren certSigmaS10Tbl st_2884 (A0.setP 0 1) 1 T 9 d177_tl = true := rfl
private def d178 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 747 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d178_ok : checkDesubTree certSigmaS10Tbl st_2884 ((A0.setP 0 1).setS 1 8) d178 = true := rfl
private def d177_l8 : List DesubTree := d178 :: d177_tl
private theorem d177_l8_ok : checkDesubChildren certSigmaS10Tbl st_2884 (A0.setP 0 1) 1 T 8 d177_l8 = true := checkDesubChildren_cons_of d178_ok d177_tl_ok
private def d179 : DesubTree := (DG 3 0)
private theorem d179_ok : checkDesubTree certSigmaS10Tbl st_2884 ((A0.setP 0 1).setS 1 7) d179 = true := rfl
private def d177_l7 : List DesubTree := d179 :: d177_l8
private theorem d177_l7_ok : checkDesubChildren certSigmaS10Tbl st_2884 (A0.setP 0 1) 1 T 7 d177_l7 = true := checkDesubChildren_cons_of d179_ok d177_l8_ok
private def d180 : DesubTree := (DG 3 0)
private theorem d180_ok : checkDesubTree certSigmaS10Tbl st_2884 ((A0.setP 0 1).setS 1 6) d180 = true := rfl
private def d177_l6 : List DesubTree := d180 :: d177_l7
private theorem d177_l6_ok : checkDesubChildren certSigmaS10Tbl st_2884 (A0.setP 0 1) 1 T 6 d177_l6 = true := checkDesubChildren_cons_of d180_ok d177_l7_ok
private def d181 : DesubTree := (DG 3 0)
private theorem d181_ok : checkDesubTree certSigmaS10Tbl st_2884 ((A0.setP 0 1).setS 1 5) d181 = true := rfl
private def d177_l5 : List DesubTree := d181 :: d177_l6
private theorem d177_l5_ok : checkDesubChildren certSigmaS10Tbl st_2884 (A0.setP 0 1) 1 T 5 d177_l5 = true := checkDesubChildren_cons_of d181_ok d177_l6_ok
private def d182 : DesubTree := (DG 3 0)
private theorem d182_ok : checkDesubTree certSigmaS10Tbl st_2884 ((A0.setP 0 1).setS 1 4) d182 = true := rfl
private def d177_l4 : List DesubTree := d182 :: d177_l5
private theorem d177_l4_ok : checkDesubChildren certSigmaS10Tbl st_2884 (A0.setP 0 1) 1 T 4 d177_l4 = true := checkDesubChildren_cons_of d182_ok d177_l5_ok
private def d183 : DesubTree := (DG 3 0)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl st_2884 ((A0.setP 0 1).setS 1 3) d183 = true := rfl
private def d177_l3 : List DesubTree := d183 :: d177_l4
private theorem d177_l3_ok : checkDesubChildren certSigmaS10Tbl st_2884 (A0.setP 0 1) 1 T 3 d177_l3 = true := checkDesubChildren_cons_of d183_ok d177_l4_ok
private def d184 : DesubTree := (DG 3 0)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl st_2884 ((A0.setP 0 1).setS 1 2) d184 = true := rfl
private def d177_l2 : List DesubTree := d184 :: d177_l3
private theorem d177_l2_ok : checkDesubChildren certSigmaS10Tbl st_2884 (A0.setP 0 1) 1 T 2 d177_l2 = true := checkDesubChildren_cons_of d184_ok d177_l3_ok
private def d185 : DesubTree := (DG 3 0)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl st_2884 ((A0.setP 0 1).setS 1 1) d185 = true := rfl
private def d177_l1 : List DesubTree := d185 :: d177_l2
private theorem d177_l1_ok : checkDesubChildren certSigmaS10Tbl st_2884 (A0.setP 0 1) 1 T 1 d177_l1 = true := checkDesubChildren_cons_of d185_ok d177_l2_ok
private def d186 : DesubTree := (DG 3 0)
private theorem d186_ok : checkDesubTree certSigmaS10Tbl st_2884 ((A0.setP 0 1).setS 1 0) d186 = true := rfl
private def d177_l0 : List DesubTree := d186 :: d177_l1
private theorem d177_l0_ok : checkDesubChildren certSigmaS10Tbl st_2884 (A0.setP 0 1) 1 T 0 d177_l0 = true := checkDesubChildren_cons_of d186_ok d177_l1_ok
private def d177 : DesubTree := BS 1 d177_l0
private theorem d177_ok : checkDesubTree certSigmaS10Tbl st_2884 (A0.setP 0 1) d177 = true := checkDesubTree_branchS_of rfl d177_l0_ok
private def d176_l1 : List DesubTree := d177 :: d176_tl
private theorem d176_l1_ok : checkDesubChildren certSigmaS10Tbl st_2884 A0 0 F 1 d176_l1 = true := checkDesubChildren_cons_of d177_ok d176_tl_ok
private def d187 : DesubTree := (DR 0)
private theorem d187_ok : checkDesubTree certSigmaS10Tbl st_2884 (A0.setP 0 0) d187 = true := rfl
private def d176_l0 : List DesubTree := d187 :: d176_l1
private theorem d176_l0_ok : checkDesubChildren certSigmaS10Tbl st_2884 A0 0 F 0 d176_l0 = true := checkDesubChildren_cons_of d187_ok d176_l1_ok
private def d176 : DesubTree := BP 0 d176_l0
private theorem d176_ok : checkDesubTree certSigmaS10Tbl st_2884 A0 d176 = true := checkDesubTree_branchP_of rfl d176_l0_ok
private theorem st_2884_ok : ∃ st mv, certSigmaS10Tbl.get 2884 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2884) (mv := MD d176) rfl (checkSigmaMove_desub_of rfl d176_ok)

private def st_2885 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d188_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d188_tl_ok : checkDesubChildren certSigmaS10Tbl st_2885 A0 0 F 2 d188_tl = true := rfl
private def d189_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1428 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1431 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d189_tl_ok : checkDesubChildren certSigmaS10Tbl st_2885 (A0.setP 0 1) 1 T 9 d189_tl = true := rfl
private def d190 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3684 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d190_ok : checkDesubTree certSigmaS10Tbl st_2885 ((A0.setP 0 1).setS 1 8) d190 = true := rfl
private def d189_l8 : List DesubTree := d190 :: d189_tl
private theorem d189_l8_ok : checkDesubChildren certSigmaS10Tbl st_2885 (A0.setP 0 1) 1 T 8 d189_l8 = true := checkDesubChildren_cons_of d190_ok d189_tl_ok
private def d191 : DesubTree := (DG 3 0)
private theorem d191_ok : checkDesubTree certSigmaS10Tbl st_2885 ((A0.setP 0 1).setS 1 7) d191 = true := rfl
private def d189_l7 : List DesubTree := d191 :: d189_l8
private theorem d189_l7_ok : checkDesubChildren certSigmaS10Tbl st_2885 (A0.setP 0 1) 1 T 7 d189_l7 = true := checkDesubChildren_cons_of d191_ok d189_l8_ok
private def d192 : DesubTree := (DG 3 0)
private theorem d192_ok : checkDesubTree certSigmaS10Tbl st_2885 ((A0.setP 0 1).setS 1 6) d192 = true := rfl
private def d189_l6 : List DesubTree := d192 :: d189_l7
private theorem d189_l6_ok : checkDesubChildren certSigmaS10Tbl st_2885 (A0.setP 0 1) 1 T 6 d189_l6 = true := checkDesubChildren_cons_of d192_ok d189_l7_ok
private def d193 : DesubTree := (DG 3 0)
private theorem d193_ok : checkDesubTree certSigmaS10Tbl st_2885 ((A0.setP 0 1).setS 1 5) d193 = true := rfl
private def d189_l5 : List DesubTree := d193 :: d189_l6
private theorem d189_l5_ok : checkDesubChildren certSigmaS10Tbl st_2885 (A0.setP 0 1) 1 T 5 d189_l5 = true := checkDesubChildren_cons_of d193_ok d189_l6_ok
private def d194 : DesubTree := (DG 3 0)
private theorem d194_ok : checkDesubTree certSigmaS10Tbl st_2885 ((A0.setP 0 1).setS 1 4) d194 = true := rfl
private def d189_l4 : List DesubTree := d194 :: d189_l5
private theorem d189_l4_ok : checkDesubChildren certSigmaS10Tbl st_2885 (A0.setP 0 1) 1 T 4 d189_l4 = true := checkDesubChildren_cons_of d194_ok d189_l5_ok
private def d195 : DesubTree := (DG 3 0)
private theorem d195_ok : checkDesubTree certSigmaS10Tbl st_2885 ((A0.setP 0 1).setS 1 3) d195 = true := rfl
private def d189_l3 : List DesubTree := d195 :: d189_l4
private theorem d189_l3_ok : checkDesubChildren certSigmaS10Tbl st_2885 (A0.setP 0 1) 1 T 3 d189_l3 = true := checkDesubChildren_cons_of d195_ok d189_l4_ok
private def d196 : DesubTree := (DG 3 0)
private theorem d196_ok : checkDesubTree certSigmaS10Tbl st_2885 ((A0.setP 0 1).setS 1 2) d196 = true := rfl
private def d189_l2 : List DesubTree := d196 :: d189_l3
private theorem d189_l2_ok : checkDesubChildren certSigmaS10Tbl st_2885 (A0.setP 0 1) 1 T 2 d189_l2 = true := checkDesubChildren_cons_of d196_ok d189_l3_ok
private def d197 : DesubTree := (DG 3 0)
private theorem d197_ok : checkDesubTree certSigmaS10Tbl st_2885 ((A0.setP 0 1).setS 1 1) d197 = true := rfl
private def d189_l1 : List DesubTree := d197 :: d189_l2
private theorem d189_l1_ok : checkDesubChildren certSigmaS10Tbl st_2885 (A0.setP 0 1) 1 T 1 d189_l1 = true := checkDesubChildren_cons_of d197_ok d189_l2_ok
private def d198 : DesubTree := (DG 3 0)
private theorem d198_ok : checkDesubTree certSigmaS10Tbl st_2885 ((A0.setP 0 1).setS 1 0) d198 = true := rfl
private def d189_l0 : List DesubTree := d198 :: d189_l1
private theorem d189_l0_ok : checkDesubChildren certSigmaS10Tbl st_2885 (A0.setP 0 1) 1 T 0 d189_l0 = true := checkDesubChildren_cons_of d198_ok d189_l1_ok
private def d189 : DesubTree := BS 1 d189_l0
private theorem d189_ok : checkDesubTree certSigmaS10Tbl st_2885 (A0.setP 0 1) d189 = true := checkDesubTree_branchS_of rfl d189_l0_ok
private def d188_l1 : List DesubTree := d189 :: d188_tl
private theorem d188_l1_ok : checkDesubChildren certSigmaS10Tbl st_2885 A0 0 F 1 d188_l1 = true := checkDesubChildren_cons_of d189_ok d188_tl_ok
private def d199 : DesubTree := (DR 0)
private theorem d199_ok : checkDesubTree certSigmaS10Tbl st_2885 (A0.setP 0 0) d199 = true := rfl
private def d188_l0 : List DesubTree := d199 :: d188_l1
private theorem d188_l0_ok : checkDesubChildren certSigmaS10Tbl st_2885 A0 0 F 0 d188_l0 = true := checkDesubChildren_cons_of d199_ok d188_l1_ok
private def d188 : DesubTree := BP 0 d188_l0
private theorem d188_ok : checkDesubTree certSigmaS10Tbl st_2885 A0 d188 = true := checkDesubTree_branchP_of rfl d188_l0_ok
private theorem st_2885_ok : ∃ st mv, certSigmaS10Tbl.get 2885 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2885) (mv := MD d188) rfl (checkSigmaMove_desub_of rfl d188_ok)

private def st_2886 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d200_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d200_tl_ok : checkDesubChildren certSigmaS10Tbl st_2886 A0 0 F 2 d200_tl = true := rfl
private def d201_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3686 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3688 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d201_tl_ok : checkDesubChildren certSigmaS10Tbl st_2886 (A0.setP 0 1) 1 T 9 d201_tl = true := rfl
private def d202 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3685 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3687 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d202_ok : checkDesubTree certSigmaS10Tbl st_2886 ((A0.setP 0 1).setS 1 8) d202 = true := rfl
private def d201_l8 : List DesubTree := d202 :: d201_tl
private theorem d201_l8_ok : checkDesubChildren certSigmaS10Tbl st_2886 (A0.setP 0 1) 1 T 8 d201_l8 = true := checkDesubChildren_cons_of d202_ok d201_tl_ok
private def d203 : DesubTree := (DG 3 0)
private theorem d203_ok : checkDesubTree certSigmaS10Tbl st_2886 ((A0.setP 0 1).setS 1 7) d203 = true := rfl
private def d201_l7 : List DesubTree := d203 :: d201_l8
private theorem d201_l7_ok : checkDesubChildren certSigmaS10Tbl st_2886 (A0.setP 0 1) 1 T 7 d201_l7 = true := checkDesubChildren_cons_of d203_ok d201_l8_ok
private def d204 : DesubTree := (DG 3 0)
private theorem d204_ok : checkDesubTree certSigmaS10Tbl st_2886 ((A0.setP 0 1).setS 1 6) d204 = true := rfl
private def d201_l6 : List DesubTree := d204 :: d201_l7
private theorem d201_l6_ok : checkDesubChildren certSigmaS10Tbl st_2886 (A0.setP 0 1) 1 T 6 d201_l6 = true := checkDesubChildren_cons_of d204_ok d201_l7_ok
private def d205 : DesubTree := (DG 3 0)
private theorem d205_ok : checkDesubTree certSigmaS10Tbl st_2886 ((A0.setP 0 1).setS 1 5) d205 = true := rfl
private def d201_l5 : List DesubTree := d205 :: d201_l6
private theorem d201_l5_ok : checkDesubChildren certSigmaS10Tbl st_2886 (A0.setP 0 1) 1 T 5 d201_l5 = true := checkDesubChildren_cons_of d205_ok d201_l6_ok
private def d206 : DesubTree := (DG 3 0)
private theorem d206_ok : checkDesubTree certSigmaS10Tbl st_2886 ((A0.setP 0 1).setS 1 4) d206 = true := rfl
private def d201_l4 : List DesubTree := d206 :: d201_l5
private theorem d201_l4_ok : checkDesubChildren certSigmaS10Tbl st_2886 (A0.setP 0 1) 1 T 4 d201_l4 = true := checkDesubChildren_cons_of d206_ok d201_l5_ok
private def d207 : DesubTree := (DG 3 0)
private theorem d207_ok : checkDesubTree certSigmaS10Tbl st_2886 ((A0.setP 0 1).setS 1 3) d207 = true := rfl
private def d201_l3 : List DesubTree := d207 :: d201_l4
private theorem d201_l3_ok : checkDesubChildren certSigmaS10Tbl st_2886 (A0.setP 0 1) 1 T 3 d201_l3 = true := checkDesubChildren_cons_of d207_ok d201_l4_ok
private def d208 : DesubTree := (DG 3 0)
private theorem d208_ok : checkDesubTree certSigmaS10Tbl st_2886 ((A0.setP 0 1).setS 1 2) d208 = true := rfl
private def d201_l2 : List DesubTree := d208 :: d201_l3
private theorem d201_l2_ok : checkDesubChildren certSigmaS10Tbl st_2886 (A0.setP 0 1) 1 T 2 d201_l2 = true := checkDesubChildren_cons_of d208_ok d201_l3_ok
private def d209 : DesubTree := (DG 3 0)
private theorem d209_ok : checkDesubTree certSigmaS10Tbl st_2886 ((A0.setP 0 1).setS 1 1) d209 = true := rfl
private def d201_l1 : List DesubTree := d209 :: d201_l2
private theorem d201_l1_ok : checkDesubChildren certSigmaS10Tbl st_2886 (A0.setP 0 1) 1 T 1 d201_l1 = true := checkDesubChildren_cons_of d209_ok d201_l2_ok
private def d210 : DesubTree := (DG 3 0)
private theorem d210_ok : checkDesubTree certSigmaS10Tbl st_2886 ((A0.setP 0 1).setS 1 0) d210 = true := rfl
private def d201_l0 : List DesubTree := d210 :: d201_l1
private theorem d201_l0_ok : checkDesubChildren certSigmaS10Tbl st_2886 (A0.setP 0 1) 1 T 0 d201_l0 = true := checkDesubChildren_cons_of d210_ok d201_l1_ok
private def d201 : DesubTree := BS 1 d201_l0
private theorem d201_ok : checkDesubTree certSigmaS10Tbl st_2886 (A0.setP 0 1) d201 = true := checkDesubTree_branchS_of rfl d201_l0_ok
private def d200_l1 : List DesubTree := d201 :: d200_tl
private theorem d200_l1_ok : checkDesubChildren certSigmaS10Tbl st_2886 A0 0 F 1 d200_l1 = true := checkDesubChildren_cons_of d201_ok d200_tl_ok
private def d211 : DesubTree := (DR 0)
private theorem d211_ok : checkDesubTree certSigmaS10Tbl st_2886 (A0.setP 0 0) d211 = true := rfl
private def d200_l0 : List DesubTree := d211 :: d200_l1
private theorem d200_l0_ok : checkDesubChildren certSigmaS10Tbl st_2886 A0 0 F 0 d200_l0 = true := checkDesubChildren_cons_of d211_ok d200_l1_ok
private def d200 : DesubTree := BP 0 d200_l0
private theorem d200_ok : checkDesubTree certSigmaS10Tbl st_2886 A0 d200 = true := checkDesubTree_branchP_of rfl d200_l0_ok
private theorem st_2886_ok : ∃ st mv, certSigmaS10Tbl.get 2886 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2886) (mv := MD d200) rfl (checkSigmaMove_desub_of rfl d200_ok)

private def st_2887 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d212_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d212_tl_ok : checkDesubChildren certSigmaS10Tbl st_2887 A0 0 F 2 d212_tl = true := rfl
private def d213_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 751 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 752 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d213_tl_ok : checkDesubChildren certSigmaS10Tbl st_2887 (A0.setP 0 1) 0 T 9 d213_tl = true := rfl
private def d214 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 749 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 750 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d214_ok : checkDesubTree certSigmaS10Tbl st_2887 ((A0.setP 0 1).setS 0 8) d214 = true := rfl
private def d213_l8 : List DesubTree := d214 :: d213_tl
private theorem d213_l8_ok : checkDesubChildren certSigmaS10Tbl st_2887 (A0.setP 0 1) 0 T 8 d213_l8 = true := checkDesubChildren_cons_of d214_ok d213_tl_ok
private def d215 : DesubTree := (DL 0)
private theorem d215_ok : checkDesubTree certSigmaS10Tbl st_2887 ((A0.setP 0 1).setS 0 7) d215 = true := rfl
private def d213_l7 : List DesubTree := d215 :: d213_l8
private theorem d213_l7_ok : checkDesubChildren certSigmaS10Tbl st_2887 (A0.setP 0 1) 0 T 7 d213_l7 = true := checkDesubChildren_cons_of d215_ok d213_l8_ok
private def d216 : DesubTree := (DL 0)
private theorem d216_ok : checkDesubTree certSigmaS10Tbl st_2887 ((A0.setP 0 1).setS 0 6) d216 = true := rfl
private def d213_l6 : List DesubTree := d216 :: d213_l7
private theorem d213_l6_ok : checkDesubChildren certSigmaS10Tbl st_2887 (A0.setP 0 1) 0 T 6 d213_l6 = true := checkDesubChildren_cons_of d216_ok d213_l7_ok
private def d217 : DesubTree := (DL 0)
private theorem d217_ok : checkDesubTree certSigmaS10Tbl st_2887 ((A0.setP 0 1).setS 0 5) d217 = true := rfl
private def d213_l5 : List DesubTree := d217 :: d213_l6
private theorem d213_l5_ok : checkDesubChildren certSigmaS10Tbl st_2887 (A0.setP 0 1) 0 T 5 d213_l5 = true := checkDesubChildren_cons_of d217_ok d213_l6_ok
private def d218 : DesubTree := (DL 0)
private theorem d218_ok : checkDesubTree certSigmaS10Tbl st_2887 ((A0.setP 0 1).setS 0 4) d218 = true := rfl
private def d213_l4 : List DesubTree := d218 :: d213_l5
private theorem d213_l4_ok : checkDesubChildren certSigmaS10Tbl st_2887 (A0.setP 0 1) 0 T 4 d213_l4 = true := checkDesubChildren_cons_of d218_ok d213_l5_ok
private def d219 : DesubTree := (DL 0)
private theorem d219_ok : checkDesubTree certSigmaS10Tbl st_2887 ((A0.setP 0 1).setS 0 3) d219 = true := rfl
private def d213_l3 : List DesubTree := d219 :: d213_l4
private theorem d213_l3_ok : checkDesubChildren certSigmaS10Tbl st_2887 (A0.setP 0 1) 0 T 3 d213_l3 = true := checkDesubChildren_cons_of d219_ok d213_l4_ok
private def d220 : DesubTree := (DL 0)
private theorem d220_ok : checkDesubTree certSigmaS10Tbl st_2887 ((A0.setP 0 1).setS 0 2) d220 = true := rfl
private def d213_l2 : List DesubTree := d220 :: d213_l3
private theorem d213_l2_ok : checkDesubChildren certSigmaS10Tbl st_2887 (A0.setP 0 1) 0 T 2 d213_l2 = true := checkDesubChildren_cons_of d220_ok d213_l3_ok
private def d221 : DesubTree := (DL 0)
private theorem d221_ok : checkDesubTree certSigmaS10Tbl st_2887 ((A0.setP 0 1).setS 0 1) d221 = true := rfl
private def d213_l1 : List DesubTree := d221 :: d213_l2
private theorem d213_l1_ok : checkDesubChildren certSigmaS10Tbl st_2887 (A0.setP 0 1) 0 T 1 d213_l1 = true := checkDesubChildren_cons_of d221_ok d213_l2_ok
private def d222 : DesubTree := (DL 0)
private theorem d222_ok : checkDesubTree certSigmaS10Tbl st_2887 ((A0.setP 0 1).setS 0 0) d222 = true := rfl
private def d213_l0 : List DesubTree := d222 :: d213_l1
private theorem d213_l0_ok : checkDesubChildren certSigmaS10Tbl st_2887 (A0.setP 0 1) 0 T 0 d213_l0 = true := checkDesubChildren_cons_of d222_ok d213_l1_ok
private def d213 : DesubTree := BS 0 d213_l0
private theorem d213_ok : checkDesubTree certSigmaS10Tbl st_2887 (A0.setP 0 1) d213 = true := checkDesubTree_branchS_of rfl d213_l0_ok
private def d212_l1 : List DesubTree := d213 :: d212_tl
private theorem d212_l1_ok : checkDesubChildren certSigmaS10Tbl st_2887 A0 0 F 1 d212_l1 = true := checkDesubChildren_cons_of d213_ok d212_tl_ok
private def d223 : DesubTree := (DR 0)
private theorem d223_ok : checkDesubTree certSigmaS10Tbl st_2887 (A0.setP 0 0) d223 = true := rfl
private def d212_l0 : List DesubTree := d223 :: d212_l1
private theorem d212_l0_ok : checkDesubChildren certSigmaS10Tbl st_2887 A0 0 F 0 d212_l0 = true := checkDesubChildren_cons_of d223_ok d212_l1_ok
private def d212 : DesubTree := BP 0 d212_l0
private theorem d212_ok : checkDesubTree certSigmaS10Tbl st_2887 A0 d212 = true := checkDesubTree_branchP_of rfl d212_l0_ok
private theorem st_2887_ok : ∃ st mv, certSigmaS10Tbl.get 2887 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2887) (mv := MD d212) rfl (checkSigmaMove_desub_of rfl d212_ok)

private def st_2888 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d224_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d224_tl_ok : checkDesubChildren certSigmaS10Tbl st_2888 A0 0 F 2 d224_tl = true := rfl
private def d225_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3691 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3692 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d225_tl_ok : checkDesubChildren certSigmaS10Tbl st_2888 (A0.setP 0 1) 0 T 9 d225_tl = true := rfl
private def d226 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3689 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3690 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d226_ok : checkDesubTree certSigmaS10Tbl st_2888 ((A0.setP 0 1).setS 0 8) d226 = true := rfl
private def d225_l8 : List DesubTree := d226 :: d225_tl
private theorem d225_l8_ok : checkDesubChildren certSigmaS10Tbl st_2888 (A0.setP 0 1) 0 T 8 d225_l8 = true := checkDesubChildren_cons_of d226_ok d225_tl_ok
private def d227 : DesubTree := (DL 0)
private theorem d227_ok : checkDesubTree certSigmaS10Tbl st_2888 ((A0.setP 0 1).setS 0 7) d227 = true := rfl
private def d225_l7 : List DesubTree := d227 :: d225_l8
private theorem d225_l7_ok : checkDesubChildren certSigmaS10Tbl st_2888 (A0.setP 0 1) 0 T 7 d225_l7 = true := checkDesubChildren_cons_of d227_ok d225_l8_ok
private def d228 : DesubTree := (DL 0)
private theorem d228_ok : checkDesubTree certSigmaS10Tbl st_2888 ((A0.setP 0 1).setS 0 6) d228 = true := rfl
private def d225_l6 : List DesubTree := d228 :: d225_l7
private theorem d225_l6_ok : checkDesubChildren certSigmaS10Tbl st_2888 (A0.setP 0 1) 0 T 6 d225_l6 = true := checkDesubChildren_cons_of d228_ok d225_l7_ok
private def d229 : DesubTree := (DL 0)
private theorem d229_ok : checkDesubTree certSigmaS10Tbl st_2888 ((A0.setP 0 1).setS 0 5) d229 = true := rfl
private def d225_l5 : List DesubTree := d229 :: d225_l6
private theorem d225_l5_ok : checkDesubChildren certSigmaS10Tbl st_2888 (A0.setP 0 1) 0 T 5 d225_l5 = true := checkDesubChildren_cons_of d229_ok d225_l6_ok
private def d230 : DesubTree := (DL 0)
private theorem d230_ok : checkDesubTree certSigmaS10Tbl st_2888 ((A0.setP 0 1).setS 0 4) d230 = true := rfl
private def d225_l4 : List DesubTree := d230 :: d225_l5
private theorem d225_l4_ok : checkDesubChildren certSigmaS10Tbl st_2888 (A0.setP 0 1) 0 T 4 d225_l4 = true := checkDesubChildren_cons_of d230_ok d225_l5_ok
private def d231 : DesubTree := (DL 0)
private theorem d231_ok : checkDesubTree certSigmaS10Tbl st_2888 ((A0.setP 0 1).setS 0 3) d231 = true := rfl
private def d225_l3 : List DesubTree := d231 :: d225_l4
private theorem d225_l3_ok : checkDesubChildren certSigmaS10Tbl st_2888 (A0.setP 0 1) 0 T 3 d225_l3 = true := checkDesubChildren_cons_of d231_ok d225_l4_ok
private def d232 : DesubTree := (DL 0)
private theorem d232_ok : checkDesubTree certSigmaS10Tbl st_2888 ((A0.setP 0 1).setS 0 2) d232 = true := rfl
private def d225_l2 : List DesubTree := d232 :: d225_l3
private theorem d225_l2_ok : checkDesubChildren certSigmaS10Tbl st_2888 (A0.setP 0 1) 0 T 2 d225_l2 = true := checkDesubChildren_cons_of d232_ok d225_l3_ok
private def d233 : DesubTree := (DL 0)
private theorem d233_ok : checkDesubTree certSigmaS10Tbl st_2888 ((A0.setP 0 1).setS 0 1) d233 = true := rfl
private def d225_l1 : List DesubTree := d233 :: d225_l2
private theorem d225_l1_ok : checkDesubChildren certSigmaS10Tbl st_2888 (A0.setP 0 1) 0 T 1 d225_l1 = true := checkDesubChildren_cons_of d233_ok d225_l2_ok
private def d234 : DesubTree := (DL 0)
private theorem d234_ok : checkDesubTree certSigmaS10Tbl st_2888 ((A0.setP 0 1).setS 0 0) d234 = true := rfl
private def d225_l0 : List DesubTree := d234 :: d225_l1
private theorem d225_l0_ok : checkDesubChildren certSigmaS10Tbl st_2888 (A0.setP 0 1) 0 T 0 d225_l0 = true := checkDesubChildren_cons_of d234_ok d225_l1_ok
private def d225 : DesubTree := BS 0 d225_l0
private theorem d225_ok : checkDesubTree certSigmaS10Tbl st_2888 (A0.setP 0 1) d225 = true := checkDesubTree_branchS_of rfl d225_l0_ok
private def d224_l1 : List DesubTree := d225 :: d224_tl
private theorem d224_l1_ok : checkDesubChildren certSigmaS10Tbl st_2888 A0 0 F 1 d224_l1 = true := checkDesubChildren_cons_of d225_ok d224_tl_ok
private def d235 : DesubTree := (DR 0)
private theorem d235_ok : checkDesubTree certSigmaS10Tbl st_2888 (A0.setP 0 0) d235 = true := rfl
private def d224_l0 : List DesubTree := d235 :: d224_l1
private theorem d224_l0_ok : checkDesubChildren certSigmaS10Tbl st_2888 A0 0 F 0 d224_l0 = true := checkDesubChildren_cons_of d235_ok d224_l1_ok
private def d224 : DesubTree := BP 0 d224_l0
private theorem d224_ok : checkDesubTree certSigmaS10Tbl st_2888 A0 d224 = true := checkDesubTree_branchP_of rfl d224_l0_ok
private theorem st_2888_ok : ∃ st mv, certSigmaS10Tbl.get 2888 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2888) (mv := MD d224) rfl (checkSigmaMove_desub_of rfl d224_ok)

private def sl4 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3693 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3694 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2889 sl4 = true := rfl

private def st_2890 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d236_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d236_tl_ok : checkDesubChildren certSigmaS10Tbl st_2890 A0 0 F 2 d236_tl = true := rfl
private def d237_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1439 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d237_tl_ok : checkDesubChildren certSigmaS10Tbl st_2890 (A0.setP 0 1) 1 T 9 d237_tl = true := rfl
private def d238 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1434 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d238_ok : checkDesubTree certSigmaS10Tbl st_2890 ((A0.setP 0 1).setS 1 8) d238 = true := rfl
private def d237_l8 : List DesubTree := d238 :: d237_tl
private theorem d237_l8_ok : checkDesubChildren certSigmaS10Tbl st_2890 (A0.setP 0 1) 1 T 8 d237_l8 = true := checkDesubChildren_cons_of d238_ok d237_tl_ok
private def d239 : DesubTree := (DG 3 0)
private theorem d239_ok : checkDesubTree certSigmaS10Tbl st_2890 ((A0.setP 0 1).setS 1 7) d239 = true := rfl
private def d237_l7 : List DesubTree := d239 :: d237_l8
private theorem d237_l7_ok : checkDesubChildren certSigmaS10Tbl st_2890 (A0.setP 0 1) 1 T 7 d237_l7 = true := checkDesubChildren_cons_of d239_ok d237_l8_ok
private def d240 : DesubTree := (DG 3 0)
private theorem d240_ok : checkDesubTree certSigmaS10Tbl st_2890 ((A0.setP 0 1).setS 1 6) d240 = true := rfl
private def d237_l6 : List DesubTree := d240 :: d237_l7
private theorem d237_l6_ok : checkDesubChildren certSigmaS10Tbl st_2890 (A0.setP 0 1) 1 T 6 d237_l6 = true := checkDesubChildren_cons_of d240_ok d237_l7_ok
private def d241 : DesubTree := (DG 3 0)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl st_2890 ((A0.setP 0 1).setS 1 5) d241 = true := rfl
private def d237_l5 : List DesubTree := d241 :: d237_l6
private theorem d237_l5_ok : checkDesubChildren certSigmaS10Tbl st_2890 (A0.setP 0 1) 1 T 5 d237_l5 = true := checkDesubChildren_cons_of d241_ok d237_l6_ok
private def d242 : DesubTree := (DG 3 0)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl st_2890 ((A0.setP 0 1).setS 1 4) d242 = true := rfl
private def d237_l4 : List DesubTree := d242 :: d237_l5
private theorem d237_l4_ok : checkDesubChildren certSigmaS10Tbl st_2890 (A0.setP 0 1) 1 T 4 d237_l4 = true := checkDesubChildren_cons_of d242_ok d237_l5_ok
private def d243 : DesubTree := (DG 3 0)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl st_2890 ((A0.setP 0 1).setS 1 3) d243 = true := rfl
private def d237_l3 : List DesubTree := d243 :: d237_l4
private theorem d237_l3_ok : checkDesubChildren certSigmaS10Tbl st_2890 (A0.setP 0 1) 1 T 3 d237_l3 = true := checkDesubChildren_cons_of d243_ok d237_l4_ok
private def d244 : DesubTree := (DG 3 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl st_2890 ((A0.setP 0 1).setS 1 2) d244 = true := rfl
private def d237_l2 : List DesubTree := d244 :: d237_l3
private theorem d237_l2_ok : checkDesubChildren certSigmaS10Tbl st_2890 (A0.setP 0 1) 1 T 2 d237_l2 = true := checkDesubChildren_cons_of d244_ok d237_l3_ok
private def d245 : DesubTree := (DG 3 0)
private theorem d245_ok : checkDesubTree certSigmaS10Tbl st_2890 ((A0.setP 0 1).setS 1 1) d245 = true := rfl
private def d237_l1 : List DesubTree := d245 :: d237_l2
private theorem d237_l1_ok : checkDesubChildren certSigmaS10Tbl st_2890 (A0.setP 0 1) 1 T 1 d237_l1 = true := checkDesubChildren_cons_of d245_ok d237_l2_ok
private def d246 : DesubTree := (DG 3 0)
private theorem d246_ok : checkDesubTree certSigmaS10Tbl st_2890 ((A0.setP 0 1).setS 1 0) d246 = true := rfl
private def d237_l0 : List DesubTree := d246 :: d237_l1
private theorem d237_l0_ok : checkDesubChildren certSigmaS10Tbl st_2890 (A0.setP 0 1) 1 T 0 d237_l0 = true := checkDesubChildren_cons_of d246_ok d237_l1_ok
private def d237 : DesubTree := BS 1 d237_l0
private theorem d237_ok : checkDesubTree certSigmaS10Tbl st_2890 (A0.setP 0 1) d237 = true := checkDesubTree_branchS_of rfl d237_l0_ok
private def d236_l1 : List DesubTree := d237 :: d236_tl
private theorem d236_l1_ok : checkDesubChildren certSigmaS10Tbl st_2890 A0 0 F 1 d236_l1 = true := checkDesubChildren_cons_of d237_ok d236_tl_ok
private def d247 : DesubTree := (DR 0)
private theorem d247_ok : checkDesubTree certSigmaS10Tbl st_2890 (A0.setP 0 0) d247 = true := rfl
private def d236_l0 : List DesubTree := d247 :: d236_l1
private theorem d236_l0_ok : checkDesubChildren certSigmaS10Tbl st_2890 A0 0 F 0 d236_l0 = true := checkDesubChildren_cons_of d247_ok d236_l1_ok
private def d236 : DesubTree := BP 0 d236_l0
private theorem d236_ok : checkDesubTree certSigmaS10Tbl st_2890 A0 d236 = true := checkDesubTree_branchP_of rfl d236_l0_ok
private theorem st_2890_ok : ∃ st mv, certSigmaS10Tbl.get 2890 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2890) (mv := MD d236) rfl (checkSigmaMove_desub_of rfl d236_ok)

private def sl5 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3697 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3698 0 0 0 0 [0,2,1,4,3]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3699 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2342 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2891 sl5 = true := rfl

private def st_2893 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d248_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d248_tl_ok : checkDesubChildren certSigmaS10Tbl st_2893 A0 0 F 2 d248_tl = true := rfl
private def d249_tl : List DesubTree := []
private theorem d249_tl_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 11 d249_tl = true := rfl
private def d250_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d250_tl_ok : checkDesubChildren certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 10) 2 F 2 d250_tl = true := rfl
private def d251_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 978 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d251_tl_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d251_tl = true := rfl
private def d252 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 939 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 952 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d252_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d252 = true := rfl
private def d251_l8 : List DesubTree := d252 :: d251_tl
private theorem d251_l8_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d251_l8 = true := checkDesubChildren_cons_of d252_ok d251_tl_ok
private def d253 : DesubTree := (DL 0)
private theorem d253_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d253 = true := rfl
private def d251_l7 : List DesubTree := d253 :: d251_l8
private theorem d251_l7_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d251_l7 = true := checkDesubChildren_cons_of d253_ok d251_l8_ok
private def d254 : DesubTree := (DL 0)
private theorem d254_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d254 = true := rfl
private def d251_l6 : List DesubTree := d254 :: d251_l7
private theorem d251_l6_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d251_l6 = true := checkDesubChildren_cons_of d254_ok d251_l7_ok
private def d255 : DesubTree := (DL 0)
private theorem d255_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d255 = true := rfl
private def d251_l5 : List DesubTree := d255 :: d251_l6
private theorem d251_l5_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d251_l5 = true := checkDesubChildren_cons_of d255_ok d251_l6_ok
private def d256 : DesubTree := (DL 0)
private theorem d256_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d256 = true := rfl
private def d251_l4 : List DesubTree := d256 :: d251_l5
private theorem d251_l4_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d251_l4 = true := checkDesubChildren_cons_of d256_ok d251_l5_ok
private def d257 : DesubTree := (DL 0)
private theorem d257_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d257 = true := rfl
private def d251_l3 : List DesubTree := d257 :: d251_l4
private theorem d251_l3_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d251_l3 = true := checkDesubChildren_cons_of d257_ok d251_l4_ok
private def d258 : DesubTree := (DL 0)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d258 = true := rfl
private def d251_l2 : List DesubTree := d258 :: d251_l3
private theorem d251_l2_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d251_l2 = true := checkDesubChildren_cons_of d258_ok d251_l3_ok
private def d259 : DesubTree := (DL 0)
private theorem d259_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d259 = true := rfl
private def d251_l1 : List DesubTree := d259 :: d251_l2
private theorem d251_l1_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d251_l1 = true := checkDesubChildren_cons_of d259_ok d251_l2_ok
private def d260 : DesubTree := (DL 0)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d260 = true := rfl
private def d251_l0 : List DesubTree := d260 :: d251_l1
private theorem d251_l0_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d251_l0 = true := checkDesubChildren_cons_of d260_ok d251_l1_ok
private def d251 : DesubTree := BS 0 d251_l0
private theorem d251_ok : checkDesubTree certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 1) d251 = true := checkDesubTree_branchS_of rfl d251_l0_ok
private def d250_l1 : List DesubTree := d251 :: d250_tl
private theorem d250_l1_ok : checkDesubChildren certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 10) 2 F 1 d250_l1 = true := checkDesubChildren_cons_of d251_ok d250_tl_ok
private def d261 : DesubTree := (DG 6 1)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 10).setP 2 0) d261 = true := rfl
private def d250_l0 : List DesubTree := d261 :: d250_l1
private theorem d250_l0_ok : checkDesubChildren certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 10) 2 F 0 d250_l0 = true := checkDesubChildren_cons_of d261_ok d250_l1_ok
private def d250 : DesubTree := BP 2 d250_l0
private theorem d250_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 10) d250 = true := checkDesubTree_branchP_of rfl d250_l0_ok
private def d249_l10 : List DesubTree := d250 :: d249_tl
private theorem d249_l10_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 10 d249_l10 = true := checkDesubChildren_cons_of d250_ok d249_tl_ok
private def d262 : DesubTree := (DG 2 0)
private theorem d262_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 9) d262 = true := rfl
private def d249_l9 : List DesubTree := d262 :: d249_l10
private theorem d249_l9_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 9 d249_l9 = true := checkDesubChildren_cons_of d262_ok d249_l10_ok
private def d263_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d263_tl_ok : checkDesubChildren certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 8) 2 F 2 d263_tl = true := rfl
private def d264_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 965 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3702 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d264_tl_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d264_tl = true := rfl
private def d265 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 3701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d265_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d265 = true := rfl
private def d264_l8 : List DesubTree := d265 :: d264_tl
private theorem d264_l8_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d264_l8 = true := checkDesubChildren_cons_of d265_ok d264_tl_ok
private def d266 : DesubTree := (DL 0)
private theorem d266_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d266 = true := rfl
private def d264_l7 : List DesubTree := d266 :: d264_l8
private theorem d264_l7_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d264_l7 = true := checkDesubChildren_cons_of d266_ok d264_l8_ok
private def d267 : DesubTree := (DL 0)
private theorem d267_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d267 = true := rfl
private def d264_l6 : List DesubTree := d267 :: d264_l7
private theorem d264_l6_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d264_l6 = true := checkDesubChildren_cons_of d267_ok d264_l7_ok
private def d268 : DesubTree := (DL 0)
private theorem d268_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d268 = true := rfl
private def d264_l5 : List DesubTree := d268 :: d264_l6
private theorem d264_l5_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d264_l5 = true := checkDesubChildren_cons_of d268_ok d264_l6_ok
private def d269 : DesubTree := (DL 0)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d269 = true := rfl
private def d264_l4 : List DesubTree := d269 :: d264_l5
private theorem d264_l4_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d264_l4 = true := checkDesubChildren_cons_of d269_ok d264_l5_ok
private def d270 : DesubTree := (DL 0)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d270 = true := rfl
private def d264_l3 : List DesubTree := d270 :: d264_l4
private theorem d264_l3_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d264_l3 = true := checkDesubChildren_cons_of d270_ok d264_l4_ok
private def d271 : DesubTree := (DL 0)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d271 = true := rfl
private def d264_l2 : List DesubTree := d271 :: d264_l3
private theorem d264_l2_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d264_l2 = true := checkDesubChildren_cons_of d271_ok d264_l3_ok
private def d272 : DesubTree := (DL 0)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d272 = true := rfl
private def d264_l1 : List DesubTree := d272 :: d264_l2
private theorem d264_l1_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d264_l1 = true := checkDesubChildren_cons_of d272_ok d264_l2_ok
private def d273 : DesubTree := (DL 0)
private theorem d273_ok : checkDesubTree certSigmaS10Tbl st_2893 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d273 = true := rfl
private def d264_l0 : List DesubTree := d273 :: d264_l1
private theorem d264_l0_ok : checkDesubChildren certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d264_l0 = true := checkDesubChildren_cons_of d273_ok d264_l1_ok
private def d264 : DesubTree := BS 0 d264_l0
private theorem d264_ok : checkDesubTree certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 1) d264 = true := checkDesubTree_branchS_of rfl d264_l0_ok
private def d263_l1 : List DesubTree := d264 :: d263_tl
private theorem d263_l1_ok : checkDesubChildren certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 8) 2 F 1 d263_l1 = true := checkDesubChildren_cons_of d264_ok d263_tl_ok
private def d274 : DesubTree := (DG 6 1)
private theorem d274_ok : checkDesubTree certSigmaS10Tbl st_2893 (((A0.setP 0 1).setS 1 8).setP 2 0) d274 = true := rfl
private def d263_l0 : List DesubTree := d274 :: d263_l1
private theorem d263_l0_ok : checkDesubChildren certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 8) 2 F 0 d263_l0 = true := checkDesubChildren_cons_of d274_ok d263_l1_ok
private def d263 : DesubTree := BP 2 d263_l0
private theorem d263_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 8) d263 = true := checkDesubTree_branchP_of rfl d263_l0_ok
private def d249_l8 : List DesubTree := d263 :: d249_l9
private theorem d249_l8_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 8 d249_l8 = true := checkDesubChildren_cons_of d263_ok d249_l9_ok
private def d275 : DesubTree := (DG 2 0)
private theorem d275_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 7) d275 = true := rfl
private def d249_l7 : List DesubTree := d275 :: d249_l8
private theorem d249_l7_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 7 d249_l7 = true := checkDesubChildren_cons_of d275_ok d249_l8_ok
private def d276 : DesubTree := (DG 2 0)
private theorem d276_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 6) d276 = true := rfl
private def d249_l6 : List DesubTree := d276 :: d249_l7
private theorem d249_l6_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 6 d249_l6 = true := checkDesubChildren_cons_of d276_ok d249_l7_ok
private def d277 : DesubTree := (DG 2 0)
private theorem d277_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 5) d277 = true := rfl
private def d249_l5 : List DesubTree := d277 :: d249_l6
private theorem d249_l5_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 5 d249_l5 = true := checkDesubChildren_cons_of d277_ok d249_l6_ok
private def d278 : DesubTree := (DG 2 0)
private theorem d278_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 4) d278 = true := rfl
private def d249_l4 : List DesubTree := d278 :: d249_l5
private theorem d249_l4_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 4 d249_l4 = true := checkDesubChildren_cons_of d278_ok d249_l5_ok
private def d279 : DesubTree := (DG 2 0)
private theorem d279_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 3) d279 = true := rfl
private def d249_l3 : List DesubTree := d279 :: d249_l4
private theorem d249_l3_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 3 d249_l3 = true := checkDesubChildren_cons_of d279_ok d249_l4_ok
private def d280 : DesubTree := (DG 2 0)
private theorem d280_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 2) d280 = true := rfl
private def d249_l2 : List DesubTree := d280 :: d249_l3
private theorem d249_l2_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 2 d249_l2 = true := checkDesubChildren_cons_of d280_ok d249_l3_ok
private def d281 : DesubTree := (DG 2 0)
private theorem d281_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 1) d281 = true := rfl
private def d249_l1 : List DesubTree := d281 :: d249_l2
private theorem d249_l1_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 1 d249_l1 = true := checkDesubChildren_cons_of d281_ok d249_l2_ok
private def d282 : DesubTree := (DG 2 0)
private theorem d282_ok : checkDesubTree certSigmaS10Tbl st_2893 ((A0.setP 0 1).setS 1 0) d282 = true := rfl
private def d249_l0 : List DesubTree := d282 :: d249_l1
private theorem d249_l0_ok : checkDesubChildren certSigmaS10Tbl st_2893 (A0.setP 0 1) 1 T 0 d249_l0 = true := checkDesubChildren_cons_of d282_ok d249_l1_ok
private def d249 : DesubTree := BS 1 d249_l0
private theorem d249_ok : checkDesubTree certSigmaS10Tbl st_2893 (A0.setP 0 1) d249 = true := checkDesubTree_branchS_of rfl d249_l0_ok
private def d248_l1 : List DesubTree := d249 :: d248_tl
private theorem d248_l1_ok : checkDesubChildren certSigmaS10Tbl st_2893 A0 0 F 1 d248_l1 = true := checkDesubChildren_cons_of d249_ok d248_tl_ok
private def d283 : DesubTree := (DR 0)
private theorem d283_ok : checkDesubTree certSigmaS10Tbl st_2893 (A0.setP 0 0) d283 = true := rfl
private def d248_l0 : List DesubTree := d283 :: d248_l1
private theorem d248_l0_ok : checkDesubChildren certSigmaS10Tbl st_2893 A0 0 F 0 d248_l0 = true := checkDesubChildren_cons_of d283_ok d248_l1_ok
private def d248 : DesubTree := BP 0 d248_l0
private theorem d248_ok : checkDesubTree certSigmaS10Tbl st_2893 A0 d248 = true := checkDesubTree_branchP_of rfl d248_l0_ok
private theorem st_2893_ok : ∃ st mv, certSigmaS10Tbl.get 2893 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2893) (mv := MD d248) rfl (checkSigmaMove_desub_of rfl d248_ok)

private def st_2894 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d284_tl : List DesubTree := [(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d284_tl_ok : checkDesubChildren certSigmaS10Tbl st_2894 A0 0 F 2 d284_tl = true := rfl
private def d285_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3704 1 0 0 0 [5,6,7,8,1,0,4,3,2])),(DG 4 0),(DN (SW 3705 0 1 0 0 [1,0,3,2,4,6,5,8,7]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d285_tl_ok : checkDesubChildren certSigmaS10Tbl st_2894 (A0.setP 0 1) 0 T 9 d285_tl = true := rfl
private def d286 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1339 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3703 0 1 0 0 [0,1,2,3,4,6,5,8,7]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d286_ok : checkDesubTree certSigmaS10Tbl st_2894 ((A0.setP 0 1).setS 0 8) d286 = true := rfl
private def d285_l8 : List DesubTree := d286 :: d285_tl
private theorem d285_l8_ok : checkDesubChildren certSigmaS10Tbl st_2894 (A0.setP 0 1) 0 T 8 d285_l8 = true := checkDesubChildren_cons_of d286_ok d285_tl_ok
private def d287 : DesubTree := (DL 0)
private theorem d287_ok : checkDesubTree certSigmaS10Tbl st_2894 ((A0.setP 0 1).setS 0 7) d287 = true := rfl
private def d285_l7 : List DesubTree := d287 :: d285_l8
private theorem d285_l7_ok : checkDesubChildren certSigmaS10Tbl st_2894 (A0.setP 0 1) 0 T 7 d285_l7 = true := checkDesubChildren_cons_of d287_ok d285_l8_ok
private def d288 : DesubTree := (DL 0)
private theorem d288_ok : checkDesubTree certSigmaS10Tbl st_2894 ((A0.setP 0 1).setS 0 6) d288 = true := rfl
private def d285_l6 : List DesubTree := d288 :: d285_l7
private theorem d285_l6_ok : checkDesubChildren certSigmaS10Tbl st_2894 (A0.setP 0 1) 0 T 6 d285_l6 = true := checkDesubChildren_cons_of d288_ok d285_l7_ok
private def d289 : DesubTree := (DL 0)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl st_2894 ((A0.setP 0 1).setS 0 5) d289 = true := rfl
private def d285_l5 : List DesubTree := d289 :: d285_l6
private theorem d285_l5_ok : checkDesubChildren certSigmaS10Tbl st_2894 (A0.setP 0 1) 0 T 5 d285_l5 = true := checkDesubChildren_cons_of d289_ok d285_l6_ok
private def d290 : DesubTree := (DL 0)
private theorem d290_ok : checkDesubTree certSigmaS10Tbl st_2894 ((A0.setP 0 1).setS 0 4) d290 = true := rfl
private def d285_l4 : List DesubTree := d290 :: d285_l5
private theorem d285_l4_ok : checkDesubChildren certSigmaS10Tbl st_2894 (A0.setP 0 1) 0 T 4 d285_l4 = true := checkDesubChildren_cons_of d290_ok d285_l5_ok
private def d291 : DesubTree := (DL 0)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl st_2894 ((A0.setP 0 1).setS 0 3) d291 = true := rfl
private def d285_l3 : List DesubTree := d291 :: d285_l4
private theorem d285_l3_ok : checkDesubChildren certSigmaS10Tbl st_2894 (A0.setP 0 1) 0 T 3 d285_l3 = true := checkDesubChildren_cons_of d291_ok d285_l4_ok
private def d292 : DesubTree := (DL 0)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl st_2894 ((A0.setP 0 1).setS 0 2) d292 = true := rfl
private def d285_l2 : List DesubTree := d292 :: d285_l3
private theorem d285_l2_ok : checkDesubChildren certSigmaS10Tbl st_2894 (A0.setP 0 1) 0 T 2 d285_l2 = true := checkDesubChildren_cons_of d292_ok d285_l3_ok
private def d293 : DesubTree := (DL 0)
private theorem d293_ok : checkDesubTree certSigmaS10Tbl st_2894 ((A0.setP 0 1).setS 0 1) d293 = true := rfl
private def d285_l1 : List DesubTree := d293 :: d285_l2
private theorem d285_l1_ok : checkDesubChildren certSigmaS10Tbl st_2894 (A0.setP 0 1) 0 T 1 d285_l1 = true := checkDesubChildren_cons_of d293_ok d285_l2_ok
private def d294 : DesubTree := (DL 0)
private theorem d294_ok : checkDesubTree certSigmaS10Tbl st_2894 ((A0.setP 0 1).setS 0 0) d294 = true := rfl
private def d285_l0 : List DesubTree := d294 :: d285_l1
private theorem d285_l0_ok : checkDesubChildren certSigmaS10Tbl st_2894 (A0.setP 0 1) 0 T 0 d285_l0 = true := checkDesubChildren_cons_of d294_ok d285_l1_ok
private def d285 : DesubTree := BS 0 d285_l0
private theorem d285_ok : checkDesubTree certSigmaS10Tbl st_2894 (A0.setP 0 1) d285 = true := checkDesubTree_branchS_of rfl d285_l0_ok
private def d284_l1 : List DesubTree := d285 :: d284_tl
private theorem d284_l1_ok : checkDesubChildren certSigmaS10Tbl st_2894 A0 0 F 1 d284_l1 = true := checkDesubChildren_cons_of d285_ok d284_tl_ok
private def d295 : DesubTree := (DR 0)
private theorem d295_ok : checkDesubTree certSigmaS10Tbl st_2894 (A0.setP 0 0) d295 = true := rfl
private def d284_l0 : List DesubTree := d295 :: d284_l1
private theorem d284_l0_ok : checkDesubChildren certSigmaS10Tbl st_2894 A0 0 F 0 d284_l0 = true := checkDesubChildren_cons_of d295_ok d284_l1_ok
private def d284 : DesubTree := BP 0 d284_l0
private theorem d284_ok : checkDesubTree certSigmaS10Tbl st_2894 A0 d284 = true := checkDesubTree_branchP_of rfl d284_l0_ok
private theorem st_2894_ok : ∃ st mv, certSigmaS10Tbl.get 2894 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2894) (mv := MD d284) rfl (checkSigmaMove_desub_of rfl d284_ok)

private def st_2895 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d296_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d296_tl_ok : checkDesubChildren certSigmaS10Tbl st_2895 A0 0 F 2 d296_tl = true := rfl
private def d297_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3709 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d297_tl_ok : checkDesubChildren certSigmaS10Tbl st_2895 (A0.setP 0 1) 1 T 9 d297_tl = true := rfl
private def d298 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3708 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d298_ok : checkDesubTree certSigmaS10Tbl st_2895 ((A0.setP 0 1).setS 1 8) d298 = true := rfl
private def d297_l8 : List DesubTree := d298 :: d297_tl
private theorem d297_l8_ok : checkDesubChildren certSigmaS10Tbl st_2895 (A0.setP 0 1) 1 T 8 d297_l8 = true := checkDesubChildren_cons_of d298_ok d297_tl_ok
private def d299 : DesubTree := (DG 3 0)
private theorem d299_ok : checkDesubTree certSigmaS10Tbl st_2895 ((A0.setP 0 1).setS 1 7) d299 = true := rfl
private def d297_l7 : List DesubTree := d299 :: d297_l8
private theorem d297_l7_ok : checkDesubChildren certSigmaS10Tbl st_2895 (A0.setP 0 1) 1 T 7 d297_l7 = true := checkDesubChildren_cons_of d299_ok d297_l8_ok
private def d300 : DesubTree := (DG 3 0)
private theorem d300_ok : checkDesubTree certSigmaS10Tbl st_2895 ((A0.setP 0 1).setS 1 6) d300 = true := rfl
private def d297_l6 : List DesubTree := d300 :: d297_l7
private theorem d297_l6_ok : checkDesubChildren certSigmaS10Tbl st_2895 (A0.setP 0 1) 1 T 6 d297_l6 = true := checkDesubChildren_cons_of d300_ok d297_l7_ok
private def d301 : DesubTree := (DG 3 0)
private theorem d301_ok : checkDesubTree certSigmaS10Tbl st_2895 ((A0.setP 0 1).setS 1 5) d301 = true := rfl
private def d297_l5 : List DesubTree := d301 :: d297_l6
private theorem d297_l5_ok : checkDesubChildren certSigmaS10Tbl st_2895 (A0.setP 0 1) 1 T 5 d297_l5 = true := checkDesubChildren_cons_of d301_ok d297_l6_ok
private def d302 : DesubTree := (DG 3 0)
private theorem d302_ok : checkDesubTree certSigmaS10Tbl st_2895 ((A0.setP 0 1).setS 1 4) d302 = true := rfl
private def d297_l4 : List DesubTree := d302 :: d297_l5
private theorem d297_l4_ok : checkDesubChildren certSigmaS10Tbl st_2895 (A0.setP 0 1) 1 T 4 d297_l4 = true := checkDesubChildren_cons_of d302_ok d297_l5_ok
private def d303 : DesubTree := (DG 3 0)
private theorem d303_ok : checkDesubTree certSigmaS10Tbl st_2895 ((A0.setP 0 1).setS 1 3) d303 = true := rfl
private def d297_l3 : List DesubTree := d303 :: d297_l4
private theorem d297_l3_ok : checkDesubChildren certSigmaS10Tbl st_2895 (A0.setP 0 1) 1 T 3 d297_l3 = true := checkDesubChildren_cons_of d303_ok d297_l4_ok
private def d304 : DesubTree := (DG 3 0)
private theorem d304_ok : checkDesubTree certSigmaS10Tbl st_2895 ((A0.setP 0 1).setS 1 2) d304 = true := rfl
private def d297_l2 : List DesubTree := d304 :: d297_l3
private theorem d297_l2_ok : checkDesubChildren certSigmaS10Tbl st_2895 (A0.setP 0 1) 1 T 2 d297_l2 = true := checkDesubChildren_cons_of d304_ok d297_l3_ok
private def d305 : DesubTree := (DG 3 0)
private theorem d305_ok : checkDesubTree certSigmaS10Tbl st_2895 ((A0.setP 0 1).setS 1 1) d305 = true := rfl
private def d297_l1 : List DesubTree := d305 :: d297_l2
private theorem d297_l1_ok : checkDesubChildren certSigmaS10Tbl st_2895 (A0.setP 0 1) 1 T 1 d297_l1 = true := checkDesubChildren_cons_of d305_ok d297_l2_ok
private def d306 : DesubTree := (DG 3 0)
private theorem d306_ok : checkDesubTree certSigmaS10Tbl st_2895 ((A0.setP 0 1).setS 1 0) d306 = true := rfl
private def d297_l0 : List DesubTree := d306 :: d297_l1
private theorem d297_l0_ok : checkDesubChildren certSigmaS10Tbl st_2895 (A0.setP 0 1) 1 T 0 d297_l0 = true := checkDesubChildren_cons_of d306_ok d297_l1_ok
private def d297 : DesubTree := BS 1 d297_l0
private theorem d297_ok : checkDesubTree certSigmaS10Tbl st_2895 (A0.setP 0 1) d297 = true := checkDesubTree_branchS_of rfl d297_l0_ok
private def d296_l1 : List DesubTree := d297 :: d296_tl
private theorem d296_l1_ok : checkDesubChildren certSigmaS10Tbl st_2895 A0 0 F 1 d296_l1 = true := checkDesubChildren_cons_of d297_ok d296_tl_ok
private def d307 : DesubTree := (DR 0)
private theorem d307_ok : checkDesubTree certSigmaS10Tbl st_2895 (A0.setP 0 0) d307 = true := rfl
private def d296_l0 : List DesubTree := d307 :: d296_l1
private theorem d296_l0_ok : checkDesubChildren certSigmaS10Tbl st_2895 A0 0 F 0 d296_l0 = true := checkDesubChildren_cons_of d307_ok d296_l1_ok
private def d296 : DesubTree := BP 0 d296_l0
private theorem d296_ok : checkDesubTree certSigmaS10Tbl st_2895 A0 d296 = true := checkDesubTree_branchP_of rfl d296_l0_ok
private theorem st_2895_ok : ∃ st mv, certSigmaS10Tbl.get 2895 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2895) (mv := MD d296) rfl (checkSigmaMove_desub_of rfl d296_ok)

private def st_2896 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def d308_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d308_tl_ok : checkDesubChildren certSigmaS10Tbl st_2896 A0 0 F 2 d308_tl = true := rfl
private def d309_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3711 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1329 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d309_tl_ok : checkDesubChildren certSigmaS10Tbl st_2896 (A0.setP 0 1) 1 T 9 d309_tl = true := rfl
private def d310 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3710 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3712 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d310_ok : checkDesubTree certSigmaS10Tbl st_2896 ((A0.setP 0 1).setS 1 8) d310 = true := rfl
private def d309_l8 : List DesubTree := d310 :: d309_tl
private theorem d309_l8_ok : checkDesubChildren certSigmaS10Tbl st_2896 (A0.setP 0 1) 1 T 8 d309_l8 = true := checkDesubChildren_cons_of d310_ok d309_tl_ok
private def d311 : DesubTree := (DG 3 0)
private theorem d311_ok : checkDesubTree certSigmaS10Tbl st_2896 ((A0.setP 0 1).setS 1 7) d311 = true := rfl
private def d309_l7 : List DesubTree := d311 :: d309_l8
private theorem d309_l7_ok : checkDesubChildren certSigmaS10Tbl st_2896 (A0.setP 0 1) 1 T 7 d309_l7 = true := checkDesubChildren_cons_of d311_ok d309_l8_ok
private def d312 : DesubTree := (DG 3 0)
private theorem d312_ok : checkDesubTree certSigmaS10Tbl st_2896 ((A0.setP 0 1).setS 1 6) d312 = true := rfl
private def d309_l6 : List DesubTree := d312 :: d309_l7
private theorem d309_l6_ok : checkDesubChildren certSigmaS10Tbl st_2896 (A0.setP 0 1) 1 T 6 d309_l6 = true := checkDesubChildren_cons_of d312_ok d309_l7_ok
private def d313 : DesubTree := (DG 3 0)
private theorem d313_ok : checkDesubTree certSigmaS10Tbl st_2896 ((A0.setP 0 1).setS 1 5) d313 = true := rfl
private def d309_l5 : List DesubTree := d313 :: d309_l6
private theorem d309_l5_ok : checkDesubChildren certSigmaS10Tbl st_2896 (A0.setP 0 1) 1 T 5 d309_l5 = true := checkDesubChildren_cons_of d313_ok d309_l6_ok
private def d314 : DesubTree := (DG 3 0)
private theorem d314_ok : checkDesubTree certSigmaS10Tbl st_2896 ((A0.setP 0 1).setS 1 4) d314 = true := rfl
private def d309_l4 : List DesubTree := d314 :: d309_l5
private theorem d309_l4_ok : checkDesubChildren certSigmaS10Tbl st_2896 (A0.setP 0 1) 1 T 4 d309_l4 = true := checkDesubChildren_cons_of d314_ok d309_l5_ok
private def d315 : DesubTree := (DG 3 0)
private theorem d315_ok : checkDesubTree certSigmaS10Tbl st_2896 ((A0.setP 0 1).setS 1 3) d315 = true := rfl
private def d309_l3 : List DesubTree := d315 :: d309_l4
private theorem d309_l3_ok : checkDesubChildren certSigmaS10Tbl st_2896 (A0.setP 0 1) 1 T 3 d309_l3 = true := checkDesubChildren_cons_of d315_ok d309_l4_ok
private def d316 : DesubTree := (DG 3 0)
private theorem d316_ok : checkDesubTree certSigmaS10Tbl st_2896 ((A0.setP 0 1).setS 1 2) d316 = true := rfl
private def d309_l2 : List DesubTree := d316 :: d309_l3
private theorem d309_l2_ok : checkDesubChildren certSigmaS10Tbl st_2896 (A0.setP 0 1) 1 T 2 d309_l2 = true := checkDesubChildren_cons_of d316_ok d309_l3_ok
private def d317 : DesubTree := (DG 3 0)
private theorem d317_ok : checkDesubTree certSigmaS10Tbl st_2896 ((A0.setP 0 1).setS 1 1) d317 = true := rfl
private def d309_l1 : List DesubTree := d317 :: d309_l2
private theorem d309_l1_ok : checkDesubChildren certSigmaS10Tbl st_2896 (A0.setP 0 1) 1 T 1 d309_l1 = true := checkDesubChildren_cons_of d317_ok d309_l2_ok
private def d318 : DesubTree := (DG 3 0)
private theorem d318_ok : checkDesubTree certSigmaS10Tbl st_2896 ((A0.setP 0 1).setS 1 0) d318 = true := rfl
private def d309_l0 : List DesubTree := d318 :: d309_l1
private theorem d309_l0_ok : checkDesubChildren certSigmaS10Tbl st_2896 (A0.setP 0 1) 1 T 0 d309_l0 = true := checkDesubChildren_cons_of d318_ok d309_l1_ok
private def d309 : DesubTree := BS 1 d309_l0
private theorem d309_ok : checkDesubTree certSigmaS10Tbl st_2896 (A0.setP 0 1) d309 = true := checkDesubTree_branchS_of rfl d309_l0_ok
private def d308_l1 : List DesubTree := d309 :: d308_tl
private theorem d308_l1_ok : checkDesubChildren certSigmaS10Tbl st_2896 A0 0 F 1 d308_l1 = true := checkDesubChildren_cons_of d309_ok d308_tl_ok
private def d319 : DesubTree := (DR 0)
private theorem d319_ok : checkDesubTree certSigmaS10Tbl st_2896 (A0.setP 0 0) d319 = true := rfl
private def d308_l0 : List DesubTree := d319 :: d308_l1
private theorem d308_l0_ok : checkDesubChildren certSigmaS10Tbl st_2896 A0 0 F 0 d308_l0 = true := checkDesubChildren_cons_of d319_ok d308_l1_ok
private def d308 : DesubTree := BP 0 d308_l0
private theorem d308_ok : checkDesubTree certSigmaS10Tbl st_2896 A0 d308 = true := checkDesubTree_branchP_of rfl d308_l0_ok
private theorem st_2896_ok : ∃ st mv, certSigmaS10Tbl.get 2896 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2896) (mv := MD d308) rfl (checkSigmaMove_desub_of rfl d308_ok)

private def sl6 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3713 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3714 0 0 0 0 [1,0,2,4,3]))]),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2897 sl6 = true := rfl

private def st_2898 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d320_tl : List DesubTree := []
private theorem d320_tl_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 11 d320_tl = true := rfl
private def d321_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d321_tl_ok : checkDesubChildren certSigmaS10Tbl st_2898 (A0.setS 0 10) 1 F 2 d321_tl = true := rfl
private def d322_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DL 7),(DG 6 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d322_tl_ok : checkDesubChildren certSigmaS10Tbl st_2898 ((A0.setS 0 10).setP 1 1) 2 T 0 d322_tl = true := rfl
private def d322 : DesubTree := BS 2 d322_tl
private theorem d322_ok : checkDesubTree certSigmaS10Tbl st_2898 ((A0.setS 0 10).setP 1 1) d322 = true := checkDesubTree_branchS_of rfl d322_tl_ok
private def d321_l1 : List DesubTree := d322 :: d321_tl
private theorem d321_l1_ok : checkDesubChildren certSigmaS10Tbl st_2898 (A0.setS 0 10) 1 F 1 d321_l1 = true := checkDesubChildren_cons_of d322_ok d321_tl_ok
private def d323 : DesubTree := (DG 2 1)
private theorem d323_ok : checkDesubTree certSigmaS10Tbl st_2898 ((A0.setS 0 10).setP 1 0) d323 = true := rfl
private def d321_l0 : List DesubTree := d323 :: d321_l1
private theorem d321_l0_ok : checkDesubChildren certSigmaS10Tbl st_2898 (A0.setS 0 10) 1 F 0 d321_l0 = true := checkDesubChildren_cons_of d323_ok d321_l1_ok
private def d321 : DesubTree := BP 1 d321_l0
private theorem d321_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 10) d321 = true := checkDesubTree_branchP_of rfl d321_l0_ok
private def d320_l10 : List DesubTree := d321 :: d320_tl
private theorem d320_l10_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 10 d320_l10 = true := checkDesubChildren_cons_of d321_ok d320_tl_ok
private def d324 : DesubTree := (DL 0)
private theorem d324_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 9) d324 = true := rfl
private def d320_l9 : List DesubTree := d324 :: d320_l10
private theorem d320_l9_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 9 d320_l9 = true := checkDesubChildren_cons_of d324_ok d320_l10_ok
private def d325 : DesubTree := (DL 0)
private theorem d325_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 8) d325 = true := rfl
private def d320_l8 : List DesubTree := d325 :: d320_l9
private theorem d320_l8_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 8 d320_l8 = true := checkDesubChildren_cons_of d325_ok d320_l9_ok
private def d326 : DesubTree := (DL 0)
private theorem d326_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 7) d326 = true := rfl
private def d320_l7 : List DesubTree := d326 :: d320_l8
private theorem d320_l7_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 7 d320_l7 = true := checkDesubChildren_cons_of d326_ok d320_l8_ok
private def d327 : DesubTree := (DL 0)
private theorem d327_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 6) d327 = true := rfl
private def d320_l6 : List DesubTree := d327 :: d320_l7
private theorem d320_l6_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 6 d320_l6 = true := checkDesubChildren_cons_of d327_ok d320_l7_ok
private def d328 : DesubTree := (DL 0)
private theorem d328_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 5) d328 = true := rfl
private def d320_l5 : List DesubTree := d328 :: d320_l6
private theorem d320_l5_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 5 d320_l5 = true := checkDesubChildren_cons_of d328_ok d320_l6_ok
private def d329 : DesubTree := (DL 0)
private theorem d329_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 4) d329 = true := rfl
private def d320_l4 : List DesubTree := d329 :: d320_l5
private theorem d320_l4_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 4 d320_l4 = true := checkDesubChildren_cons_of d329_ok d320_l5_ok
private def d330 : DesubTree := (DL 0)
private theorem d330_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 3) d330 = true := rfl
private def d320_l3 : List DesubTree := d330 :: d320_l4
private theorem d320_l3_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 3 d320_l3 = true := checkDesubChildren_cons_of d330_ok d320_l4_ok
private def d331 : DesubTree := (DL 0)
private theorem d331_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 2) d331 = true := rfl
private def d320_l2 : List DesubTree := d331 :: d320_l3
private theorem d320_l2_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 2 d320_l2 = true := checkDesubChildren_cons_of d331_ok d320_l3_ok
private def d332 : DesubTree := (DL 0)
private theorem d332_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 1) d332 = true := rfl
private def d320_l1 : List DesubTree := d332 :: d320_l2
private theorem d320_l1_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 1 d320_l1 = true := checkDesubChildren_cons_of d332_ok d320_l2_ok
private def d333 : DesubTree := (DL 0)
private theorem d333_ok : checkDesubTree certSigmaS10Tbl st_2898 (A0.setS 0 0) d333 = true := rfl
private def d320_l0 : List DesubTree := d333 :: d320_l1
private theorem d320_l0_ok : checkDesubChildren certSigmaS10Tbl st_2898 A0 0 T 0 d320_l0 = true := checkDesubChildren_cons_of d333_ok d320_l1_ok
private def d320 : DesubTree := BS 0 d320_l0
private theorem d320_ok : checkDesubTree certSigmaS10Tbl st_2898 A0 d320 = true := checkDesubTree_branchS_of rfl d320_l0_ok
private theorem st_2898_ok : ∃ st mv, certSigmaS10Tbl.get 2898 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2898) (mv := MD d320) rfl (checkSigmaMove_desub_of rfl d320_ok)

private def st_2899 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d334_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DN (SW 758 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d334_tl_ok : checkDesubChildren certSigmaS10Tbl st_2899 A0 0 T 0 d334_tl = true := rfl
private def d334 : DesubTree := BS 0 d334_tl
private theorem d334_ok : checkDesubTree certSigmaS10Tbl st_2899 A0 d334 = true := checkDesubTree_branchS_of rfl d334_tl_ok
private theorem st_2899_ok : ∃ st mv, certSigmaS10Tbl.get 2899 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2899) (mv := MD d334) rfl (checkSigmaMove_desub_of rfl d334_ok)

private def st_2900 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def d335_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DG 4 1),(DN (SW 759 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d335_tl_ok : checkDesubChildren certSigmaS10Tbl st_2900 A0 0 T 0 d335_tl = true := rfl
private def d335 : DesubTree := BS 0 d335_tl
private theorem d335_ok : checkDesubTree certSigmaS10Tbl st_2900 A0 d335 = true := checkDesubTree_branchS_of rfl d335_tl_ok
private theorem st_2900_ok : ∃ st mv, certSigmaS10Tbl.get 2900 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2900) (mv := MD d335) rfl (checkSigmaMove_desub_of rfl d335_ok)

private def st_2901 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d336_tl : List DesubTree := [(DL 0)]
private theorem d336_tl_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 10 d336_tl = true := rfl
private def d337_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d337_tl_ok : checkDesubChildren certSigmaS10Tbl st_2901 (A0.setS 0 9) 1 F 4 d337_tl = true := rfl
private def d338_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0)]
private theorem d338_tl_ok : checkDesubChildren certSigmaS10Tbl st_2901 ((A0.setS 0 9).setP 1 3) 2 T 0 d338_tl = true := rfl
private def d338 : DesubTree := BS 2 d338_tl
private theorem d338_ok : checkDesubTree certSigmaS10Tbl st_2901 ((A0.setS 0 9).setP 1 3) d338 = true := checkDesubTree_branchS_of rfl d338_tl_ok
private def d337_l3 : List DesubTree := d338 :: d337_tl
private theorem d337_l3_ok : checkDesubChildren certSigmaS10Tbl st_2901 (A0.setS 0 9) 1 F 3 d337_l3 = true := checkDesubChildren_cons_of d338_ok d337_tl_ok
private def d339 : DesubTree := (DG 2 1)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl st_2901 ((A0.setS 0 9).setP 1 2) d339 = true := rfl
private def d337_l2 : List DesubTree := d339 :: d337_l3
private theorem d337_l2_ok : checkDesubChildren certSigmaS10Tbl st_2901 (A0.setS 0 9) 1 F 2 d337_l2 = true := checkDesubChildren_cons_of d339_ok d337_l3_ok
private def d340 : DesubTree := (DG 2 1)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl st_2901 ((A0.setS 0 9).setP 1 1) d340 = true := rfl
private def d337_l1 : List DesubTree := d340 :: d337_l2
private theorem d337_l1_ok : checkDesubChildren certSigmaS10Tbl st_2901 (A0.setS 0 9) 1 F 1 d337_l1 = true := checkDesubChildren_cons_of d340_ok d337_l2_ok
private def d341 : DesubTree := (DG 2 1)
private theorem d341_ok : checkDesubTree certSigmaS10Tbl st_2901 ((A0.setS 0 9).setP 1 0) d341 = true := rfl
private def d337_l0 : List DesubTree := d341 :: d337_l1
private theorem d337_l0_ok : checkDesubChildren certSigmaS10Tbl st_2901 (A0.setS 0 9) 1 F 0 d337_l0 = true := checkDesubChildren_cons_of d341_ok d337_l1_ok
private def d337 : DesubTree := BP 1 d337_l0
private theorem d337_ok : checkDesubTree certSigmaS10Tbl st_2901 (A0.setS 0 9) d337 = true := checkDesubTree_branchP_of rfl d337_l0_ok
private def d336_l9 : List DesubTree := d337 :: d336_tl
private theorem d336_l9_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 9 d336_l9 = true := checkDesubChildren_cons_of d337_ok d336_tl_ok
private def d342 : DesubTree := (DL 0)
private theorem d342_ok : checkDesubTree certSigmaS10Tbl st_2901 (A0.setS 0 8) d342 = true := rfl
private def d336_l8 : List DesubTree := d342 :: d336_l9
private theorem d336_l8_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 8 d336_l8 = true := checkDesubChildren_cons_of d342_ok d336_l9_ok
private def d343 : DesubTree := (DL 0)
private theorem d343_ok : checkDesubTree certSigmaS10Tbl st_2901 (A0.setS 0 7) d343 = true := rfl
private def d336_l7 : List DesubTree := d343 :: d336_l8
private theorem d336_l7_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 7 d336_l7 = true := checkDesubChildren_cons_of d343_ok d336_l8_ok
private def d344 : DesubTree := (DL 0)
private theorem d344_ok : checkDesubTree certSigmaS10Tbl st_2901 (A0.setS 0 6) d344 = true := rfl
private def d336_l6 : List DesubTree := d344 :: d336_l7
private theorem d336_l6_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 6 d336_l6 = true := checkDesubChildren_cons_of d344_ok d336_l7_ok
private def d345 : DesubTree := (DL 0)
private theorem d345_ok : checkDesubTree certSigmaS10Tbl st_2901 (A0.setS 0 5) d345 = true := rfl
private def d336_l5 : List DesubTree := d345 :: d336_l6
private theorem d336_l5_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 5 d336_l5 = true := checkDesubChildren_cons_of d345_ok d336_l6_ok
private def d346 : DesubTree := (DL 0)
private theorem d346_ok : checkDesubTree certSigmaS10Tbl st_2901 (A0.setS 0 4) d346 = true := rfl
private def d336_l4 : List DesubTree := d346 :: d336_l5
private theorem d336_l4_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 4 d336_l4 = true := checkDesubChildren_cons_of d346_ok d336_l5_ok
private def d347 : DesubTree := (DL 0)
private theorem d347_ok : checkDesubTree certSigmaS10Tbl st_2901 (A0.setS 0 3) d347 = true := rfl
private def d336_l3 : List DesubTree := d347 :: d336_l4
private theorem d336_l3_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 3 d336_l3 = true := checkDesubChildren_cons_of d347_ok d336_l4_ok
private def d348 : DesubTree := (DL 0)
private theorem d348_ok : checkDesubTree certSigmaS10Tbl st_2901 (A0.setS 0 2) d348 = true := rfl
private def d336_l2 : List DesubTree := d348 :: d336_l3
private theorem d336_l2_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 2 d336_l2 = true := checkDesubChildren_cons_of d348_ok d336_l3_ok
private def d349 : DesubTree := (DL 0)
private theorem d349_ok : checkDesubTree certSigmaS10Tbl st_2901 (A0.setS 0 1) d349 = true := rfl
private def d336_l1 : List DesubTree := d349 :: d336_l2
private theorem d336_l1_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 1 d336_l1 = true := checkDesubChildren_cons_of d349_ok d336_l2_ok
private def d350 : DesubTree := (DL 0)
private theorem d350_ok : checkDesubTree certSigmaS10Tbl st_2901 (A0.setS 0 0) d350 = true := rfl
private def d336_l0 : List DesubTree := d350 :: d336_l1
private theorem d336_l0_ok : checkDesubChildren certSigmaS10Tbl st_2901 A0 0 T 0 d336_l0 = true := checkDesubChildren_cons_of d350_ok d336_l1_ok
private def d336 : DesubTree := BS 0 d336_l0
private theorem d336_ok : checkDesubTree certSigmaS10Tbl st_2901 A0 d336 = true := checkDesubTree_branchS_of rfl d336_l0_ok
private theorem st_2901_ok : ∃ st mv, certSigmaS10Tbl.get 2901 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2901) (mv := MD d336) rfl (checkSigmaMove_desub_of rfl d336_ok)

private def st_2902 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d351_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3666 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d351_tl_ok : checkDesubChildren certSigmaS10Tbl st_2902 A0 0 T 0 d351_tl = true := rfl
private def d351 : DesubTree := BS 0 d351_tl
private theorem d351_ok : checkDesubTree certSigmaS10Tbl st_2902 A0 d351 = true := checkDesubTree_branchS_of rfl d351_tl_ok
private theorem st_2902_ok : ∃ st mv, certSigmaS10Tbl.get 2902 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2902) (mv := MD d351) rfl (checkSigmaMove_desub_of rfl d351_ok)

private def st_2903 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d352_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1305 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d352_tl_ok : checkDesubChildren certSigmaS10Tbl st_2903 A0 0 T 0 d352_tl = true := rfl
private def d352 : DesubTree := BS 0 d352_tl
private theorem d352_ok : checkDesubTree certSigmaS10Tbl st_2903 A0 d352 = true := checkDesubTree_branchS_of rfl d352_tl_ok
private theorem st_2903_ok : ∃ st mv, certSigmaS10Tbl.get 2903 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2903) (mv := MD d352) rfl (checkSigmaMove_desub_of rfl d352_ok)

private def st_2904 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d353_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1413 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d353_tl_ok : checkDesubChildren certSigmaS10Tbl st_2904 A0 0 T 0 d353_tl = true := rfl
private def d353 : DesubTree := BS 0 d353_tl
private theorem d353_ok : checkDesubTree certSigmaS10Tbl st_2904 A0 d353 = true := checkDesubTree_branchS_of rfl d353_tl_ok
private theorem st_2904_ok : ∃ st mv, certSigmaS10Tbl.get 2904 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2904) (mv := MD d353) rfl (checkSigmaMove_desub_of rfl d353_ok)

private def st_2905 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F]] [F] [])] 7)
private def d354_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d354_tl_ok : checkDesubChildren certSigmaS10Tbl st_2905 A0 0 F 4 d354_tl = true := rfl
private def d355_tl : List DesubTree := [(DG 2 0)]
private theorem d355_tl_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 10 d355_tl = true := rfl
private def d356_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d356_tl_ok : checkDesubChildren certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 9) 2 F 0 d356_tl = true := rfl
private def d356 : DesubTree := BP 2 d356_tl
private theorem d356_ok : checkDesubTree certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 9) d356 = true := checkDesubTree_branchP_of rfl d356_tl_ok
private def d355_l9 : List DesubTree := d356 :: d355_tl
private theorem d355_l9_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 9 d355_l9 = true := checkDesubChildren_cons_of d356_ok d355_tl_ok
private def d357 : DesubTree := (DG 2 0)
private theorem d357_ok : checkDesubTree certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 8) d357 = true := rfl
private def d355_l8 : List DesubTree := d357 :: d355_l9
private theorem d355_l8_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 8 d355_l8 = true := checkDesubChildren_cons_of d357_ok d355_l9_ok
private def d358 : DesubTree := (DG 2 0)
private theorem d358_ok : checkDesubTree certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 7) d358 = true := rfl
private def d355_l7 : List DesubTree := d358 :: d355_l8
private theorem d355_l7_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 7 d355_l7 = true := checkDesubChildren_cons_of d358_ok d355_l8_ok
private def d359 : DesubTree := (DG 2 0)
private theorem d359_ok : checkDesubTree certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 6) d359 = true := rfl
private def d355_l6 : List DesubTree := d359 :: d355_l7
private theorem d355_l6_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 6 d355_l6 = true := checkDesubChildren_cons_of d359_ok d355_l7_ok
private def d360 : DesubTree := (DG 2 0)
private theorem d360_ok : checkDesubTree certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 5) d360 = true := rfl
private def d355_l5 : List DesubTree := d360 :: d355_l6
private theorem d355_l5_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 5 d355_l5 = true := checkDesubChildren_cons_of d360_ok d355_l6_ok
private def d361 : DesubTree := (DG 2 0)
private theorem d361_ok : checkDesubTree certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 4) d361 = true := rfl
private def d355_l4 : List DesubTree := d361 :: d355_l5
private theorem d355_l4_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 4 d355_l4 = true := checkDesubChildren_cons_of d361_ok d355_l5_ok
private def d362 : DesubTree := (DG 2 0)
private theorem d362_ok : checkDesubTree certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 3) d362 = true := rfl
private def d355_l3 : List DesubTree := d362 :: d355_l4
private theorem d355_l3_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 3 d355_l3 = true := checkDesubChildren_cons_of d362_ok d355_l4_ok
private def d363 : DesubTree := (DG 2 0)
private theorem d363_ok : checkDesubTree certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 2) d363 = true := rfl
private def d355_l2 : List DesubTree := d363 :: d355_l3
private theorem d355_l2_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 2 d355_l2 = true := checkDesubChildren_cons_of d363_ok d355_l3_ok
private def d364 : DesubTree := (DG 2 0)
private theorem d364_ok : checkDesubTree certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 1) d364 = true := rfl
private def d355_l1 : List DesubTree := d364 :: d355_l2
private theorem d355_l1_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 1 d355_l1 = true := checkDesubChildren_cons_of d364_ok d355_l2_ok
private def d365 : DesubTree := (DG 2 0)
private theorem d365_ok : checkDesubTree certSigmaS10Tbl st_2905 ((A0.setP 0 3).setS 1 0) d365 = true := rfl
private def d355_l0 : List DesubTree := d365 :: d355_l1
private theorem d355_l0_ok : checkDesubChildren certSigmaS10Tbl st_2905 (A0.setP 0 3) 1 T 0 d355_l0 = true := checkDesubChildren_cons_of d365_ok d355_l1_ok
private def d355 : DesubTree := BS 1 d355_l0
private theorem d355_ok : checkDesubTree certSigmaS10Tbl st_2905 (A0.setP 0 3) d355 = true := checkDesubTree_branchS_of rfl d355_l0_ok
private def d354_l3 : List DesubTree := d355 :: d354_tl
private theorem d354_l3_ok : checkDesubChildren certSigmaS10Tbl st_2905 A0 0 F 3 d354_l3 = true := checkDesubChildren_cons_of d355_ok d354_tl_ok
private def d366 : DesubTree := (DR 0)
private theorem d366_ok : checkDesubTree certSigmaS10Tbl st_2905 (A0.setP 0 2) d366 = true := rfl
private def d354_l2 : List DesubTree := d366 :: d354_l3
private theorem d354_l2_ok : checkDesubChildren certSigmaS10Tbl st_2905 A0 0 F 2 d354_l2 = true := checkDesubChildren_cons_of d366_ok d354_l3_ok
private def d367 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)])
private theorem d367_ok : checkDesubTree certSigmaS10Tbl st_2905 (A0.setP 0 1) d367 = true := rfl
private def d354_l1 : List DesubTree := d367 :: d354_l2
private theorem d354_l1_ok : checkDesubChildren certSigmaS10Tbl st_2905 A0 0 F 1 d354_l1 = true := checkDesubChildren_cons_of d367_ok d354_l2_ok
private def d368 : DesubTree := (DR 0)
private theorem d368_ok : checkDesubTree certSigmaS10Tbl st_2905 (A0.setP 0 0) d368 = true := rfl
private def d354_l0 : List DesubTree := d368 :: d354_l1
private theorem d354_l0_ok : checkDesubChildren certSigmaS10Tbl st_2905 A0 0 F 0 d354_l0 = true := checkDesubChildren_cons_of d368_ok d354_l1_ok
private def d354 : DesubTree := BP 0 d354_l0
private theorem d354_ok : checkDesubTree certSigmaS10Tbl st_2905 A0 d354 = true := checkDesubTree_branchP_of rfl d354_l0_ok
private theorem st_2905_ok : ∃ st mv, certSigmaS10Tbl.get 2905 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2905) (mv := MD d354) rfl (checkSigmaMove_desub_of rfl d354_ok)

private def st_2906 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d369_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d369_tl_ok : checkDesubChildren certSigmaS10Tbl st_2906 A0 0 T 0 d369_tl = true := rfl
private def d369 : DesubTree := BS 0 d369_tl
private theorem d369_ok : checkDesubTree certSigmaS10Tbl st_2906 A0 d369 = true := checkDesubTree_branchS_of rfl d369_tl_ok
private theorem st_2906_ok : ∃ st mv, certSigmaS10Tbl.get 2906 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2906) (mv := MD d369) rfl (checkSigmaMove_desub_of rfl d369_ok)

private def st_2907 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d370_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d370_tl_ok : checkDesubChildren certSigmaS10Tbl st_2907 A0 0 F 1 d370_tl = true := rfl
private def d371_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d371_tl_ok : checkDesubChildren certSigmaS10Tbl st_2907 (A0.setP 0 0) 1 T 6 d371_tl = true := rfl
private def d372_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d372_tl_ok : checkDesubChildren certSigmaS10Tbl st_2907 ((A0.setP 0 0).setS 1 5) 2 F 1 d372_tl = true := rfl
private def d373_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 766 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d373_tl_ok : checkDesubChildren certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d373_tl = true := rfl
private def d374 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 762 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d374_ok : checkDesubTree certSigmaS10Tbl st_2907 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d374 = true := rfl
private def d373_l3 : List DesubTree := d374 :: d373_tl
private theorem d373_l3_ok : checkDesubChildren certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d373_l3 = true := checkDesubChildren_cons_of d374_ok d373_tl_ok
private def d375 : DesubTree := (DL 0)
private theorem d375_ok : checkDesubTree certSigmaS10Tbl st_2907 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d375 = true := rfl
private def d373_l2 : List DesubTree := d375 :: d373_l3
private theorem d373_l2_ok : checkDesubChildren certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d373_l2 = true := checkDesubChildren_cons_of d375_ok d373_l3_ok
private def d376 : DesubTree := (DL 0)
private theorem d376_ok : checkDesubTree certSigmaS10Tbl st_2907 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d376 = true := rfl
private def d373_l1 : List DesubTree := d376 :: d373_l2
private theorem d373_l1_ok : checkDesubChildren certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d373_l1 = true := checkDesubChildren_cons_of d376_ok d373_l2_ok
private def d377 : DesubTree := (DL 0)
private theorem d377_ok : checkDesubTree certSigmaS10Tbl st_2907 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d377 = true := rfl
private def d373_l0 : List DesubTree := d377 :: d373_l1
private theorem d373_l0_ok : checkDesubChildren certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d373_l0 = true := checkDesubChildren_cons_of d377_ok d373_l1_ok
private def d373 : DesubTree := BS 0 d373_l0
private theorem d373_ok : checkDesubTree certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 5).setP 2 0) d373 = true := checkDesubTree_branchS_of rfl d373_l0_ok
private def d372_l0 : List DesubTree := d373 :: d372_tl
private theorem d372_l0_ok : checkDesubChildren certSigmaS10Tbl st_2907 ((A0.setP 0 0).setS 1 5) 2 F 0 d372_l0 = true := checkDesubChildren_cons_of d373_ok d372_tl_ok
private def d372 : DesubTree := BP 2 d372_l0
private theorem d372_ok : checkDesubTree certSigmaS10Tbl st_2907 ((A0.setP 0 0).setS 1 5) d372 = true := checkDesubTree_branchP_of rfl d372_l0_ok
private def d371_l5 : List DesubTree := d372 :: d371_tl
private theorem d371_l5_ok : checkDesubChildren certSigmaS10Tbl st_2907 (A0.setP 0 0) 1 T 5 d371_l5 = true := checkDesubChildren_cons_of d372_ok d371_tl_ok
private def d378 : DesubTree := (DG 2 0)
private theorem d378_ok : checkDesubTree certSigmaS10Tbl st_2907 ((A0.setP 0 0).setS 1 4) d378 = true := rfl
private def d371_l4 : List DesubTree := d378 :: d371_l5
private theorem d371_l4_ok : checkDesubChildren certSigmaS10Tbl st_2907 (A0.setP 0 0) 1 T 4 d371_l4 = true := checkDesubChildren_cons_of d378_ok d371_l5_ok
private def d379_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d379_tl_ok : checkDesubChildren certSigmaS10Tbl st_2907 ((A0.setP 0 0).setS 1 3) 2 F 1 d379_tl = true := rfl
private def d380_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 765 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 767 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d380_tl_ok : checkDesubChildren certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d380_tl = true := rfl
private def d381 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d381_ok : checkDesubTree certSigmaS10Tbl st_2907 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d381 = true := rfl
private def d380_l3 : List DesubTree := d381 :: d380_tl
private theorem d380_l3_ok : checkDesubChildren certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d380_l3 = true := checkDesubChildren_cons_of d381_ok d380_tl_ok
private def d382 : DesubTree := (DL 0)
private theorem d382_ok : checkDesubTree certSigmaS10Tbl st_2907 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d382 = true := rfl
private def d380_l2 : List DesubTree := d382 :: d380_l3
private theorem d380_l2_ok : checkDesubChildren certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d380_l2 = true := checkDesubChildren_cons_of d382_ok d380_l3_ok
private def d383 : DesubTree := (DL 0)
private theorem d383_ok : checkDesubTree certSigmaS10Tbl st_2907 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d383 = true := rfl
private def d380_l1 : List DesubTree := d383 :: d380_l2
private theorem d380_l1_ok : checkDesubChildren certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d380_l1 = true := checkDesubChildren_cons_of d383_ok d380_l2_ok
private def d384 : DesubTree := (DL 0)
private theorem d384_ok : checkDesubTree certSigmaS10Tbl st_2907 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d384 = true := rfl
private def d380_l0 : List DesubTree := d384 :: d380_l1
private theorem d380_l0_ok : checkDesubChildren certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d380_l0 = true := checkDesubChildren_cons_of d384_ok d380_l1_ok
private def d380 : DesubTree := BS 0 d380_l0
private theorem d380_ok : checkDesubTree certSigmaS10Tbl st_2907 (((A0.setP 0 0).setS 1 3).setP 2 0) d380 = true := checkDesubTree_branchS_of rfl d380_l0_ok
private def d379_l0 : List DesubTree := d380 :: d379_tl
private theorem d379_l0_ok : checkDesubChildren certSigmaS10Tbl st_2907 ((A0.setP 0 0).setS 1 3) 2 F 0 d379_l0 = true := checkDesubChildren_cons_of d380_ok d379_tl_ok
private def d379 : DesubTree := BP 2 d379_l0
private theorem d379_ok : checkDesubTree certSigmaS10Tbl st_2907 ((A0.setP 0 0).setS 1 3) d379 = true := checkDesubTree_branchP_of rfl d379_l0_ok
private def d371_l3 : List DesubTree := d379 :: d371_l4
private theorem d371_l3_ok : checkDesubChildren certSigmaS10Tbl st_2907 (A0.setP 0 0) 1 T 3 d371_l3 = true := checkDesubChildren_cons_of d379_ok d371_l4_ok
private def d385 : DesubTree := (DG 2 0)
private theorem d385_ok : checkDesubTree certSigmaS10Tbl st_2907 ((A0.setP 0 0).setS 1 2) d385 = true := rfl
private def d371_l2 : List DesubTree := d385 :: d371_l3
private theorem d371_l2_ok : checkDesubChildren certSigmaS10Tbl st_2907 (A0.setP 0 0) 1 T 2 d371_l2 = true := checkDesubChildren_cons_of d385_ok d371_l3_ok
private def d386 : DesubTree := (DG 2 0)
private theorem d386_ok : checkDesubTree certSigmaS10Tbl st_2907 ((A0.setP 0 0).setS 1 1) d386 = true := rfl
private def d371_l1 : List DesubTree := d386 :: d371_l2
private theorem d371_l1_ok : checkDesubChildren certSigmaS10Tbl st_2907 (A0.setP 0 0) 1 T 1 d371_l1 = true := checkDesubChildren_cons_of d386_ok d371_l2_ok
private def d387 : DesubTree := (DG 2 0)
private theorem d387_ok : checkDesubTree certSigmaS10Tbl st_2907 ((A0.setP 0 0).setS 1 0) d387 = true := rfl
private def d371_l0 : List DesubTree := d387 :: d371_l1
private theorem d371_l0_ok : checkDesubChildren certSigmaS10Tbl st_2907 (A0.setP 0 0) 1 T 0 d371_l0 = true := checkDesubChildren_cons_of d387_ok d371_l1_ok
private def d371 : DesubTree := BS 1 d371_l0
private theorem d371_ok : checkDesubTree certSigmaS10Tbl st_2907 (A0.setP 0 0) d371 = true := checkDesubTree_branchS_of rfl d371_l0_ok
private def d370_l0 : List DesubTree := d371 :: d370_tl
private theorem d370_l0_ok : checkDesubChildren certSigmaS10Tbl st_2907 A0 0 F 0 d370_l0 = true := checkDesubChildren_cons_of d371_ok d370_tl_ok
private def d370 : DesubTree := BP 0 d370_l0
private theorem d370_ok : checkDesubTree certSigmaS10Tbl st_2907 A0 d370 = true := checkDesubTree_branchP_of rfl d370_l0_ok
private theorem st_2907_ok : ∃ st mv, certSigmaS10Tbl.get 2907 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2907) (mv := MD d370) rfl (checkSigmaMove_desub_of rfl d370_ok)

private def st_2908 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d388_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d388_tl_ok : checkDesubChildren certSigmaS10Tbl st_2908 A0 0 F 1 d388_tl = true := rfl
private def d389_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3651 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3652 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d389_tl_ok : checkDesubChildren certSigmaS10Tbl st_2908 (A0.setP 0 0) 0 T 4 d389_tl = true := rfl
private def d390 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3649 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3650 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d390_ok : checkDesubTree certSigmaS10Tbl st_2908 ((A0.setP 0 0).setS 0 3) d390 = true := rfl
private def d389_l3 : List DesubTree := d390 :: d389_tl
private theorem d389_l3_ok : checkDesubChildren certSigmaS10Tbl st_2908 (A0.setP 0 0) 0 T 3 d389_l3 = true := checkDesubChildren_cons_of d390_ok d389_tl_ok
private def d391 : DesubTree := (DL 0)
private theorem d391_ok : checkDesubTree certSigmaS10Tbl st_2908 ((A0.setP 0 0).setS 0 2) d391 = true := rfl
private def d389_l2 : List DesubTree := d391 :: d389_l3
private theorem d389_l2_ok : checkDesubChildren certSigmaS10Tbl st_2908 (A0.setP 0 0) 0 T 2 d389_l2 = true := checkDesubChildren_cons_of d391_ok d389_l3_ok
private def d392 : DesubTree := (DL 0)
private theorem d392_ok : checkDesubTree certSigmaS10Tbl st_2908 ((A0.setP 0 0).setS 0 1) d392 = true := rfl
private def d389_l1 : List DesubTree := d392 :: d389_l2
private theorem d389_l1_ok : checkDesubChildren certSigmaS10Tbl st_2908 (A0.setP 0 0) 0 T 1 d389_l1 = true := checkDesubChildren_cons_of d392_ok d389_l2_ok
private def d393 : DesubTree := (DL 0)
private theorem d393_ok : checkDesubTree certSigmaS10Tbl st_2908 ((A0.setP 0 0).setS 0 0) d393 = true := rfl
private def d389_l0 : List DesubTree := d393 :: d389_l1
private theorem d389_l0_ok : checkDesubChildren certSigmaS10Tbl st_2908 (A0.setP 0 0) 0 T 0 d389_l0 = true := checkDesubChildren_cons_of d393_ok d389_l1_ok
private def d389 : DesubTree := BS 0 d389_l0
private theorem d389_ok : checkDesubTree certSigmaS10Tbl st_2908 (A0.setP 0 0) d389 = true := checkDesubTree_branchS_of rfl d389_l0_ok
private def d388_l0 : List DesubTree := d389 :: d388_tl
private theorem d388_l0_ok : checkDesubChildren certSigmaS10Tbl st_2908 A0 0 F 0 d388_l0 = true := checkDesubChildren_cons_of d389_ok d388_tl_ok
private def d388 : DesubTree := BP 0 d388_l0
private theorem d388_ok : checkDesubTree certSigmaS10Tbl st_2908 A0 d388 = true := checkDesubTree_branchP_of rfl d388_l0_ok
private theorem st_2908_ok : ∃ st mv, certSigmaS10Tbl.get 2908 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2908) (mv := MD d388) rfl (checkSigmaMove_desub_of rfl d388_ok)

private def st_2909 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d394_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d394_tl_ok : checkDesubChildren certSigmaS10Tbl st_2909 A0 0 F 1 d394_tl = true := rfl
private def d395_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 770 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 772 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d395_tl_ok : checkDesubChildren certSigmaS10Tbl st_2909 (A0.setP 0 0) 1 T 4 d395_tl = true := rfl
private def d396 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 769 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 771 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d396_ok : checkDesubTree certSigmaS10Tbl st_2909 ((A0.setP 0 0).setS 1 3) d396 = true := rfl
private def d395_l3 : List DesubTree := d396 :: d395_tl
private theorem d395_l3_ok : checkDesubChildren certSigmaS10Tbl st_2909 (A0.setP 0 0) 1 T 3 d395_l3 = true := checkDesubChildren_cons_of d396_ok d395_tl_ok
private def d397 : DesubTree := (DG 3 0)
private theorem d397_ok : checkDesubTree certSigmaS10Tbl st_2909 ((A0.setP 0 0).setS 1 2) d397 = true := rfl
private def d395_l2 : List DesubTree := d397 :: d395_l3
private theorem d395_l2_ok : checkDesubChildren certSigmaS10Tbl st_2909 (A0.setP 0 0) 1 T 2 d395_l2 = true := checkDesubChildren_cons_of d397_ok d395_l3_ok
private def d398 : DesubTree := (DG 3 0)
private theorem d398_ok : checkDesubTree certSigmaS10Tbl st_2909 ((A0.setP 0 0).setS 1 1) d398 = true := rfl
private def d395_l1 : List DesubTree := d398 :: d395_l2
private theorem d395_l1_ok : checkDesubChildren certSigmaS10Tbl st_2909 (A0.setP 0 0) 1 T 1 d395_l1 = true := checkDesubChildren_cons_of d398_ok d395_l2_ok
private def d399 : DesubTree := (DG 3 0)
private theorem d399_ok : checkDesubTree certSigmaS10Tbl st_2909 ((A0.setP 0 0).setS 1 0) d399 = true := rfl
private def d395_l0 : List DesubTree := d399 :: d395_l1
private theorem d395_l0_ok : checkDesubChildren certSigmaS10Tbl st_2909 (A0.setP 0 0) 1 T 0 d395_l0 = true := checkDesubChildren_cons_of d399_ok d395_l1_ok
private def d395 : DesubTree := BS 1 d395_l0
private theorem d395_ok : checkDesubTree certSigmaS10Tbl st_2909 (A0.setP 0 0) d395 = true := checkDesubTree_branchS_of rfl d395_l0_ok
private def d394_l0 : List DesubTree := d395 :: d394_tl
private theorem d394_l0_ok : checkDesubChildren certSigmaS10Tbl st_2909 A0 0 F 0 d394_l0 = true := checkDesubChildren_cons_of d395_ok d394_tl_ok
private def d394 : DesubTree := BP 0 d394_l0
private theorem d394_ok : checkDesubTree certSigmaS10Tbl st_2909 A0 d394 = true := checkDesubTree_branchP_of rfl d394_l0_ok
private theorem st_2909_ok : ∃ st mv, certSigmaS10Tbl.get 2909 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2909) (mv := MD d394) rfl (checkSigmaMove_desub_of rfl d394_ok)

private def sl7 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3653 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3654 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2910 sl7 = true := rfl

private def st_2911 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d400_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(BP 0 [(DN (SW 3715 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d400_tl_ok : checkDesubChildren certSigmaS10Tbl st_2911 A0 0 T 0 d400_tl = true := rfl
private def d400 : DesubTree := BS 0 d400_tl
private theorem d400_ok : checkDesubTree certSigmaS10Tbl st_2911 A0 d400 = true := checkDesubTree_branchS_of rfl d400_tl_ok
private theorem st_2911_ok : ∃ st mv, certSigmaS10Tbl.get 2911 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2911) (mv := MD d400) rfl (checkSigmaMove_desub_of rfl d400_ok)

private def st_2912 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d401_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d401_tl_ok : checkDesubChildren certSigmaS10Tbl st_2912 A0 0 F 1 d401_tl = true := rfl
private def d402_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 754 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 756 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d402_tl_ok : checkDesubChildren certSigmaS10Tbl st_2912 (A0.setP 0 0) 1 T 4 d402_tl = true := rfl
private def d403 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 755 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d403_ok : checkDesubTree certSigmaS10Tbl st_2912 ((A0.setP 0 0).setS 1 3) d403 = true := rfl
private def d402_l3 : List DesubTree := d403 :: d402_tl
private theorem d402_l3_ok : checkDesubChildren certSigmaS10Tbl st_2912 (A0.setP 0 0) 1 T 3 d402_l3 = true := checkDesubChildren_cons_of d403_ok d402_tl_ok
private def d404 : DesubTree := (DG 3 0)
private theorem d404_ok : checkDesubTree certSigmaS10Tbl st_2912 ((A0.setP 0 0).setS 1 2) d404 = true := rfl
private def d402_l2 : List DesubTree := d404 :: d402_l3
private theorem d402_l2_ok : checkDesubChildren certSigmaS10Tbl st_2912 (A0.setP 0 0) 1 T 2 d402_l2 = true := checkDesubChildren_cons_of d404_ok d402_l3_ok
private def d405 : DesubTree := (DG 3 0)
private theorem d405_ok : checkDesubTree certSigmaS10Tbl st_2912 ((A0.setP 0 0).setS 1 1) d405 = true := rfl
private def d402_l1 : List DesubTree := d405 :: d402_l2
private theorem d402_l1_ok : checkDesubChildren certSigmaS10Tbl st_2912 (A0.setP 0 0) 1 T 1 d402_l1 = true := checkDesubChildren_cons_of d405_ok d402_l2_ok
private def d406 : DesubTree := (DG 3 0)
private theorem d406_ok : checkDesubTree certSigmaS10Tbl st_2912 ((A0.setP 0 0).setS 1 0) d406 = true := rfl
private def d402_l0 : List DesubTree := d406 :: d402_l1
private theorem d402_l0_ok : checkDesubChildren certSigmaS10Tbl st_2912 (A0.setP 0 0) 1 T 0 d402_l0 = true := checkDesubChildren_cons_of d406_ok d402_l1_ok
private def d402 : DesubTree := BS 1 d402_l0
private theorem d402_ok : checkDesubTree certSigmaS10Tbl st_2912 (A0.setP 0 0) d402 = true := checkDesubTree_branchS_of rfl d402_l0_ok
private def d401_l0 : List DesubTree := d402 :: d401_tl
private theorem d401_l0_ok : checkDesubChildren certSigmaS10Tbl st_2912 A0 0 F 0 d401_l0 = true := checkDesubChildren_cons_of d402_ok d401_tl_ok
private def d401 : DesubTree := BP 0 d401_l0
private theorem d401_ok : checkDesubTree certSigmaS10Tbl st_2912 A0 d401 = true := checkDesubTree_branchP_of rfl d401_l0_ok
private theorem st_2912_ok : ∃ st mv, certSigmaS10Tbl.get 2912 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2912) (mv := MD d401) rfl (checkSigmaMove_desub_of rfl d401_ok)

private def sl8 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3655 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3656 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 2913 sl8 = true := rfl

private def st_2914 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d407_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DN (SW 3716 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d407_tl_ok : checkDesubChildren certSigmaS10Tbl st_2914 A0 0 T 0 d407_tl = true := rfl
private def d407 : DesubTree := BS 0 d407_tl
private theorem d407_ok : checkDesubTree certSigmaS10Tbl st_2914 A0 d407 = true := checkDesubTree_branchS_of rfl d407_tl_ok
private theorem st_2914_ok : ∃ st mv, certSigmaS10Tbl.get 2914 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2914) (mv := MD d407) rfl (checkSigmaMove_desub_of rfl d407_ok)

private def st_2915 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d408_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d408_tl_ok : checkDesubChildren certSigmaS10Tbl st_2915 A0 0 F 1 d408_tl = true := rfl
private def d409_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d409_tl_ok : checkDesubChildren certSigmaS10Tbl st_2915 (A0.setP 0 0) 1 T 6 d409_tl = true := rfl
private def d410_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d410_tl_ok : checkDesubChildren certSigmaS10Tbl st_2915 ((A0.setP 0 0).setS 1 5) 2 F 1 d410_tl = true := rfl
private def d411_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3659 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3661 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d411_tl_ok : checkDesubChildren certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d411_tl = true := rfl
private def d412 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 884 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 3658 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d412_ok : checkDesubTree certSigmaS10Tbl st_2915 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d412 = true := rfl
private def d411_l3 : List DesubTree := d412 :: d411_tl
private theorem d411_l3_ok : checkDesubChildren certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d411_l3 = true := checkDesubChildren_cons_of d412_ok d411_tl_ok
private def d413 : DesubTree := (DL 0)
private theorem d413_ok : checkDesubTree certSigmaS10Tbl st_2915 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d413 = true := rfl
private def d411_l2 : List DesubTree := d413 :: d411_l3
private theorem d411_l2_ok : checkDesubChildren certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d411_l2 = true := checkDesubChildren_cons_of d413_ok d411_l3_ok
private def d414 : DesubTree := (DL 0)
private theorem d414_ok : checkDesubTree certSigmaS10Tbl st_2915 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d414 = true := rfl
private def d411_l1 : List DesubTree := d414 :: d411_l2
private theorem d411_l1_ok : checkDesubChildren certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d411_l1 = true := checkDesubChildren_cons_of d414_ok d411_l2_ok
private def d415 : DesubTree := (DL 0)
private theorem d415_ok : checkDesubTree certSigmaS10Tbl st_2915 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d415 = true := rfl
private def d411_l0 : List DesubTree := d415 :: d411_l1
private theorem d411_l0_ok : checkDesubChildren certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d411_l0 = true := checkDesubChildren_cons_of d415_ok d411_l1_ok
private def d411 : DesubTree := BS 0 d411_l0
private theorem d411_ok : checkDesubTree certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 5).setP 2 0) d411 = true := checkDesubTree_branchS_of rfl d411_l0_ok
private def d410_l0 : List DesubTree := d411 :: d410_tl
private theorem d410_l0_ok : checkDesubChildren certSigmaS10Tbl st_2915 ((A0.setP 0 0).setS 1 5) 2 F 0 d410_l0 = true := checkDesubChildren_cons_of d411_ok d410_tl_ok
private def d410 : DesubTree := BP 2 d410_l0
private theorem d410_ok : checkDesubTree certSigmaS10Tbl st_2915 ((A0.setP 0 0).setS 1 5) d410 = true := checkDesubTree_branchP_of rfl d410_l0_ok
private def d409_l5 : List DesubTree := d410 :: d409_tl
private theorem d409_l5_ok : checkDesubChildren certSigmaS10Tbl st_2915 (A0.setP 0 0) 1 T 5 d409_l5 = true := checkDesubChildren_cons_of d410_ok d409_tl_ok
private def d416 : DesubTree := (DG 2 0)
private theorem d416_ok : checkDesubTree certSigmaS10Tbl st_2915 ((A0.setP 0 0).setS 1 4) d416 = true := rfl
private def d409_l4 : List DesubTree := d416 :: d409_l5
private theorem d409_l4_ok : checkDesubChildren certSigmaS10Tbl st_2915 (A0.setP 0 0) 1 T 4 d409_l4 = true := checkDesubChildren_cons_of d416_ok d409_l5_ok
private def d417_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d417_tl_ok : checkDesubChildren certSigmaS10Tbl st_2915 ((A0.setP 0 0).setS 1 3) 2 F 1 d417_tl = true := rfl
private def d418_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 900 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3660 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d418_tl_ok : checkDesubChildren certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d418_tl = true := rfl
private def d419 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 3657 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d419_ok : checkDesubTree certSigmaS10Tbl st_2915 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d419 = true := rfl
private def d418_l3 : List DesubTree := d419 :: d418_tl
private theorem d418_l3_ok : checkDesubChildren certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d418_l3 = true := checkDesubChildren_cons_of d419_ok d418_tl_ok
private def d420 : DesubTree := (DL 0)
private theorem d420_ok : checkDesubTree certSigmaS10Tbl st_2915 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d420 = true := rfl
private def d418_l2 : List DesubTree := d420 :: d418_l3
private theorem d418_l2_ok : checkDesubChildren certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d418_l2 = true := checkDesubChildren_cons_of d420_ok d418_l3_ok
private def d421 : DesubTree := (DL 0)
private theorem d421_ok : checkDesubTree certSigmaS10Tbl st_2915 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d421 = true := rfl
private def d418_l1 : List DesubTree := d421 :: d418_l2
private theorem d418_l1_ok : checkDesubChildren certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d418_l1 = true := checkDesubChildren_cons_of d421_ok d418_l2_ok
private def d422 : DesubTree := (DL 0)
private theorem d422_ok : checkDesubTree certSigmaS10Tbl st_2915 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d422 = true := rfl
private def d418_l0 : List DesubTree := d422 :: d418_l1
private theorem d418_l0_ok : checkDesubChildren certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d418_l0 = true := checkDesubChildren_cons_of d422_ok d418_l1_ok
private def d418 : DesubTree := BS 0 d418_l0
private theorem d418_ok : checkDesubTree certSigmaS10Tbl st_2915 (((A0.setP 0 0).setS 1 3).setP 2 0) d418 = true := checkDesubTree_branchS_of rfl d418_l0_ok
private def d417_l0 : List DesubTree := d418 :: d417_tl
private theorem d417_l0_ok : checkDesubChildren certSigmaS10Tbl st_2915 ((A0.setP 0 0).setS 1 3) 2 F 0 d417_l0 = true := checkDesubChildren_cons_of d418_ok d417_tl_ok
private def d417 : DesubTree := BP 2 d417_l0
private theorem d417_ok : checkDesubTree certSigmaS10Tbl st_2915 ((A0.setP 0 0).setS 1 3) d417 = true := checkDesubTree_branchP_of rfl d417_l0_ok
private def d409_l3 : List DesubTree := d417 :: d409_l4
private theorem d409_l3_ok : checkDesubChildren certSigmaS10Tbl st_2915 (A0.setP 0 0) 1 T 3 d409_l3 = true := checkDesubChildren_cons_of d417_ok d409_l4_ok
private def d423 : DesubTree := (DG 2 0)
private theorem d423_ok : checkDesubTree certSigmaS10Tbl st_2915 ((A0.setP 0 0).setS 1 2) d423 = true := rfl
private def d409_l2 : List DesubTree := d423 :: d409_l3
private theorem d409_l2_ok : checkDesubChildren certSigmaS10Tbl st_2915 (A0.setP 0 0) 1 T 2 d409_l2 = true := checkDesubChildren_cons_of d423_ok d409_l3_ok
private def d424 : DesubTree := (DG 2 0)
private theorem d424_ok : checkDesubTree certSigmaS10Tbl st_2915 ((A0.setP 0 0).setS 1 1) d424 = true := rfl
private def d409_l1 : List DesubTree := d424 :: d409_l2
private theorem d409_l1_ok : checkDesubChildren certSigmaS10Tbl st_2915 (A0.setP 0 0) 1 T 1 d409_l1 = true := checkDesubChildren_cons_of d424_ok d409_l2_ok
private def d425 : DesubTree := (DG 2 0)
private theorem d425_ok : checkDesubTree certSigmaS10Tbl st_2915 ((A0.setP 0 0).setS 1 0) d425 = true := rfl
private def d409_l0 : List DesubTree := d425 :: d409_l1
private theorem d409_l0_ok : checkDesubChildren certSigmaS10Tbl st_2915 (A0.setP 0 0) 1 T 0 d409_l0 = true := checkDesubChildren_cons_of d425_ok d409_l1_ok
private def d409 : DesubTree := BS 1 d409_l0
private theorem d409_ok : checkDesubTree certSigmaS10Tbl st_2915 (A0.setP 0 0) d409 = true := checkDesubTree_branchS_of rfl d409_l0_ok
private def d408_l0 : List DesubTree := d409 :: d408_tl
private theorem d408_l0_ok : checkDesubChildren certSigmaS10Tbl st_2915 A0 0 F 0 d408_l0 = true := checkDesubChildren_cons_of d409_ok d408_tl_ok
private def d408 : DesubTree := BP 0 d408_l0
private theorem d408_ok : checkDesubTree certSigmaS10Tbl st_2915 A0 d408 = true := checkDesubTree_branchP_of rfl d408_l0_ok
private theorem st_2915_ok : ∃ st mv, certSigmaS10Tbl.get 2915 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2915) (mv := MD d408) rfl (checkSigmaMove_desub_of rfl d408_ok)

private def st_2916 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d426_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d426_tl_ok : checkDesubChildren certSigmaS10Tbl st_2916 A0 0 F 1 d426_tl = true := rfl
private def d427_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 1311 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1317 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d427_tl_ok : checkDesubChildren certSigmaS10Tbl st_2916 (A0.setP 0 0) 1 T 4 d427_tl = true := rfl
private def d428 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 1305 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1314 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d428_ok : checkDesubTree certSigmaS10Tbl st_2916 ((A0.setP 0 0).setS 1 3) d428 = true := rfl
private def d427_l3 : List DesubTree := d428 :: d427_tl
private theorem d427_l3_ok : checkDesubChildren certSigmaS10Tbl st_2916 (A0.setP 0 0) 1 T 3 d427_l3 = true := checkDesubChildren_cons_of d428_ok d427_tl_ok
private def d429 : DesubTree := (DG 3 0)
private theorem d429_ok : checkDesubTree certSigmaS10Tbl st_2916 ((A0.setP 0 0).setS 1 2) d429 = true := rfl
private def d427_l2 : List DesubTree := d429 :: d427_l3
private theorem d427_l2_ok : checkDesubChildren certSigmaS10Tbl st_2916 (A0.setP 0 0) 1 T 2 d427_l2 = true := checkDesubChildren_cons_of d429_ok d427_l3_ok
private def d430 : DesubTree := (DG 3 0)
private theorem d430_ok : checkDesubTree certSigmaS10Tbl st_2916 ((A0.setP 0 0).setS 1 1) d430 = true := rfl
private def d427_l1 : List DesubTree := d430 :: d427_l2
private theorem d427_l1_ok : checkDesubChildren certSigmaS10Tbl st_2916 (A0.setP 0 0) 1 T 1 d427_l1 = true := checkDesubChildren_cons_of d430_ok d427_l2_ok
private def d431 : DesubTree := (DG 3 0)
private theorem d431_ok : checkDesubTree certSigmaS10Tbl st_2916 ((A0.setP 0 0).setS 1 0) d431 = true := rfl
private def d427_l0 : List DesubTree := d431 :: d427_l1
private theorem d427_l0_ok : checkDesubChildren certSigmaS10Tbl st_2916 (A0.setP 0 0) 1 T 0 d427_l0 = true := checkDesubChildren_cons_of d431_ok d427_l1_ok
private def d427 : DesubTree := BS 1 d427_l0
private theorem d427_ok : checkDesubTree certSigmaS10Tbl st_2916 (A0.setP 0 0) d427 = true := checkDesubTree_branchS_of rfl d427_l0_ok
private def d426_l0 : List DesubTree := d427 :: d426_tl
private theorem d426_l0_ok : checkDesubChildren certSigmaS10Tbl st_2916 A0 0 F 0 d426_l0 = true := checkDesubChildren_cons_of d427_ok d426_tl_ok
private def d426 : DesubTree := BP 0 d426_l0
private theorem d426_ok : checkDesubTree certSigmaS10Tbl st_2916 A0 d426 = true := checkDesubTree_branchP_of rfl d426_l0_ok
private theorem st_2916_ok : ∃ st mv, certSigmaS10Tbl.get 2916 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2916) (mv := MD d426) rfl (checkSigmaMove_desub_of rfl d426_ok)

private def st_2917 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d432_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d432_tl_ok : checkDesubChildren certSigmaS10Tbl st_2917 A0 0 F 1 d432_tl = true := rfl
private def d433_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3663 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d433_tl_ok : checkDesubChildren certSigmaS10Tbl st_2917 (A0.setP 0 0) 1 T 4 d433_tl = true := rfl
private def d434 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3662 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3664 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d434_ok : checkDesubTree certSigmaS10Tbl st_2917 ((A0.setP 0 0).setS 1 3) d434 = true := rfl
private def d433_l3 : List DesubTree := d434 :: d433_tl
private theorem d433_l3_ok : checkDesubChildren certSigmaS10Tbl st_2917 (A0.setP 0 0) 1 T 3 d433_l3 = true := checkDesubChildren_cons_of d434_ok d433_tl_ok
private def d435 : DesubTree := (DG 3 0)
private theorem d435_ok : checkDesubTree certSigmaS10Tbl st_2917 ((A0.setP 0 0).setS 1 2) d435 = true := rfl
private def d433_l2 : List DesubTree := d435 :: d433_l3
private theorem d433_l2_ok : checkDesubChildren certSigmaS10Tbl st_2917 (A0.setP 0 0) 1 T 2 d433_l2 = true := checkDesubChildren_cons_of d435_ok d433_l3_ok
private def d436 : DesubTree := (DG 3 0)
private theorem d436_ok : checkDesubTree certSigmaS10Tbl st_2917 ((A0.setP 0 0).setS 1 1) d436 = true := rfl
private def d433_l1 : List DesubTree := d436 :: d433_l2
private theorem d433_l1_ok : checkDesubChildren certSigmaS10Tbl st_2917 (A0.setP 0 0) 1 T 1 d433_l1 = true := checkDesubChildren_cons_of d436_ok d433_l2_ok
private def d437 : DesubTree := (DG 3 0)
private theorem d437_ok : checkDesubTree certSigmaS10Tbl st_2917 ((A0.setP 0 0).setS 1 0) d437 = true := rfl
private def d433_l0 : List DesubTree := d437 :: d433_l1
private theorem d433_l0_ok : checkDesubChildren certSigmaS10Tbl st_2917 (A0.setP 0 0) 1 T 0 d433_l0 = true := checkDesubChildren_cons_of d437_ok d433_l1_ok
private def d433 : DesubTree := BS 1 d433_l0
private theorem d433_ok : checkDesubTree certSigmaS10Tbl st_2917 (A0.setP 0 0) d433 = true := checkDesubTree_branchS_of rfl d433_l0_ok
private def d432_l0 : List DesubTree := d433 :: d432_tl
private theorem d432_l0_ok : checkDesubChildren certSigmaS10Tbl st_2917 A0 0 F 0 d432_l0 = true := checkDesubChildren_cons_of d433_ok d432_tl_ok
private def d432 : DesubTree := BP 0 d432_l0
private theorem d432_ok : checkDesubTree certSigmaS10Tbl st_2917 A0 d432 = true := checkDesubTree_branchP_of rfl d432_l0_ok
private theorem st_2917_ok : ∃ st mv, certSigmaS10Tbl.get 2917 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2917) (mv := MD d432) rfl (checkSigmaMove_desub_of rfl d432_ok)

private def st_2918 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d438_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d438_tl_ok : checkDesubChildren certSigmaS10Tbl st_2918 A0 0 F 1 d438_tl = true := rfl
private def d439_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3668 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 1326 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d439_tl_ok : checkDesubChildren certSigmaS10Tbl st_2918 (A0.setP 0 0) 0 T 4 d439_tl = true := rfl
private def d440 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3666 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3667 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d440_ok : checkDesubTree certSigmaS10Tbl st_2918 ((A0.setP 0 0).setS 0 3) d440 = true := rfl
private def d439_l3 : List DesubTree := d440 :: d439_tl
private theorem d439_l3_ok : checkDesubChildren certSigmaS10Tbl st_2918 (A0.setP 0 0) 0 T 3 d439_l3 = true := checkDesubChildren_cons_of d440_ok d439_tl_ok
private def d441 : DesubTree := (DL 0)
private theorem d441_ok : checkDesubTree certSigmaS10Tbl st_2918 ((A0.setP 0 0).setS 0 2) d441 = true := rfl
private def d439_l2 : List DesubTree := d441 :: d439_l3
private theorem d439_l2_ok : checkDesubChildren certSigmaS10Tbl st_2918 (A0.setP 0 0) 0 T 2 d439_l2 = true := checkDesubChildren_cons_of d441_ok d439_l3_ok
private def d442 : DesubTree := (DL 0)
private theorem d442_ok : checkDesubTree certSigmaS10Tbl st_2918 ((A0.setP 0 0).setS 0 1) d442 = true := rfl
private def d439_l1 : List DesubTree := d442 :: d439_l2
private theorem d439_l1_ok : checkDesubChildren certSigmaS10Tbl st_2918 (A0.setP 0 0) 0 T 1 d439_l1 = true := checkDesubChildren_cons_of d442_ok d439_l2_ok
private def d443 : DesubTree := (DL 0)
private theorem d443_ok : checkDesubTree certSigmaS10Tbl st_2918 ((A0.setP 0 0).setS 0 0) d443 = true := rfl
private def d439_l0 : List DesubTree := d443 :: d439_l1
private theorem d439_l0_ok : checkDesubChildren certSigmaS10Tbl st_2918 (A0.setP 0 0) 0 T 0 d439_l0 = true := checkDesubChildren_cons_of d443_ok d439_l1_ok
private def d439 : DesubTree := BS 0 d439_l0
private theorem d439_ok : checkDesubTree certSigmaS10Tbl st_2918 (A0.setP 0 0) d439 = true := checkDesubTree_branchS_of rfl d439_l0_ok
private def d438_l0 : List DesubTree := d439 :: d438_tl
private theorem d438_l0_ok : checkDesubChildren certSigmaS10Tbl st_2918 A0 0 F 0 d438_l0 = true := checkDesubChildren_cons_of d439_ok d438_tl_ok
private def d438 : DesubTree := BP 0 d438_l0
private theorem d438_ok : checkDesubTree certSigmaS10Tbl st_2918 A0 d438 = true := checkDesubTree_branchP_of rfl d438_l0_ok
private theorem st_2918_ok : ∃ st mv, certSigmaS10Tbl.get 2918 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2918) (mv := MD d438) rfl (checkSigmaMove_desub_of rfl d438_ok)

private def sl9 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3669 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3670 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 2919 sl9 = true := rfl

private def st_2920 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d444_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d444_tl_ok : checkDesubChildren certSigmaS10Tbl st_2920 A0 0 F 1 d444_tl = true := rfl
private def d445_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3673 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3674 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS10Tbl st_2920 (A0.setP 0 0) 0 T 4 d445_tl = true := rfl
private def d446 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3671 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3672 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d446_ok : checkDesubTree certSigmaS10Tbl st_2920 ((A0.setP 0 0).setS 0 3) d446 = true := rfl
private def d445_l3 : List DesubTree := d446 :: d445_tl
private theorem d445_l3_ok : checkDesubChildren certSigmaS10Tbl st_2920 (A0.setP 0 0) 0 T 3 d445_l3 = true := checkDesubChildren_cons_of d446_ok d445_tl_ok
private def d447 : DesubTree := (DL 0)
private theorem d447_ok : checkDesubTree certSigmaS10Tbl st_2920 ((A0.setP 0 0).setS 0 2) d447 = true := rfl
private def d445_l2 : List DesubTree := d447 :: d445_l3
private theorem d445_l2_ok : checkDesubChildren certSigmaS10Tbl st_2920 (A0.setP 0 0) 0 T 2 d445_l2 = true := checkDesubChildren_cons_of d447_ok d445_l3_ok
private def d448 : DesubTree := (DL 0)
private theorem d448_ok : checkDesubTree certSigmaS10Tbl st_2920 ((A0.setP 0 0).setS 0 1) d448 = true := rfl
private def d445_l1 : List DesubTree := d448 :: d445_l2
private theorem d445_l1_ok : checkDesubChildren certSigmaS10Tbl st_2920 (A0.setP 0 0) 0 T 1 d445_l1 = true := checkDesubChildren_cons_of d448_ok d445_l2_ok
private def d449 : DesubTree := (DL 0)
private theorem d449_ok : checkDesubTree certSigmaS10Tbl st_2920 ((A0.setP 0 0).setS 0 0) d449 = true := rfl
private def d445_l0 : List DesubTree := d449 :: d445_l1
private theorem d445_l0_ok : checkDesubChildren certSigmaS10Tbl st_2920 (A0.setP 0 0) 0 T 0 d445_l0 = true := checkDesubChildren_cons_of d449_ok d445_l1_ok
private def d445 : DesubTree := BS 0 d445_l0
private theorem d445_ok : checkDesubTree certSigmaS10Tbl st_2920 (A0.setP 0 0) d445 = true := checkDesubTree_branchS_of rfl d445_l0_ok
private def d444_l0 : List DesubTree := d445 :: d444_tl
private theorem d444_l0_ok : checkDesubChildren certSigmaS10Tbl st_2920 A0 0 F 0 d444_l0 = true := checkDesubChildren_cons_of d445_ok d444_tl_ok
private def d444 : DesubTree := BP 0 d444_l0
private theorem d444_ok : checkDesubTree certSigmaS10Tbl st_2920 A0 d444 = true := checkDesubTree_branchP_of rfl d444_l0_ok
private theorem st_2920_ok : ∃ st mv, certSigmaS10Tbl.get 2920 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2920) (mv := MD d444) rfl (checkSigmaMove_desub_of rfl d444_ok)

private def sl10 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3675 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2341 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 2921 sl10 = true := rfl

private def st_2922 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d450_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d450_tl_ok : checkDesubChildren certSigmaS10Tbl st_2922 A0 0 F 1 d450_tl = true := rfl
private def d451_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 1419 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1425 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d451_tl_ok : checkDesubChildren certSigmaS10Tbl st_2922 (A0.setP 0 0) 1 T 4 d451_tl = true := rfl
private def d452 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 1413 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1422 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d452_ok : checkDesubTree certSigmaS10Tbl st_2922 ((A0.setP 0 0).setS 1 3) d452 = true := rfl
private def d451_l3 : List DesubTree := d452 :: d451_tl
private theorem d451_l3_ok : checkDesubChildren certSigmaS10Tbl st_2922 (A0.setP 0 0) 1 T 3 d451_l3 = true := checkDesubChildren_cons_of d452_ok d451_tl_ok
private def d453 : DesubTree := (DG 3 0)
private theorem d453_ok : checkDesubTree certSigmaS10Tbl st_2922 ((A0.setP 0 0).setS 1 2) d453 = true := rfl
private def d451_l2 : List DesubTree := d453 :: d451_l3
private theorem d451_l2_ok : checkDesubChildren certSigmaS10Tbl st_2922 (A0.setP 0 0) 1 T 2 d451_l2 = true := checkDesubChildren_cons_of d453_ok d451_l3_ok
private def d454 : DesubTree := (DG 3 0)
private theorem d454_ok : checkDesubTree certSigmaS10Tbl st_2922 ((A0.setP 0 0).setS 1 1) d454 = true := rfl
private def d451_l1 : List DesubTree := d454 :: d451_l2
private theorem d451_l1_ok : checkDesubChildren certSigmaS10Tbl st_2922 (A0.setP 0 0) 1 T 1 d451_l1 = true := checkDesubChildren_cons_of d454_ok d451_l2_ok
private def d455 : DesubTree := (DG 3 0)
private theorem d455_ok : checkDesubTree certSigmaS10Tbl st_2922 ((A0.setP 0 0).setS 1 0) d455 = true := rfl
private def d451_l0 : List DesubTree := d455 :: d451_l1
private theorem d451_l0_ok : checkDesubChildren certSigmaS10Tbl st_2922 (A0.setP 0 0) 1 T 0 d451_l0 = true := checkDesubChildren_cons_of d455_ok d451_l1_ok
private def d451 : DesubTree := BS 1 d451_l0
private theorem d451_ok : checkDesubTree certSigmaS10Tbl st_2922 (A0.setP 0 0) d451 = true := checkDesubTree_branchS_of rfl d451_l0_ok
private def d450_l0 : List DesubTree := d451 :: d450_tl
private theorem d450_l0_ok : checkDesubChildren certSigmaS10Tbl st_2922 A0 0 F 0 d450_l0 = true := checkDesubChildren_cons_of d451_ok d450_tl_ok
private def d450 : DesubTree := BP 0 d450_l0
private theorem d450_ok : checkDesubTree certSigmaS10Tbl st_2922 A0 d450 = true := checkDesubTree_branchP_of rfl d450_l0_ok
private theorem st_2922_ok : ∃ st mv, certSigmaS10Tbl.get 2922 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2922) (mv := MD d450) rfl (checkSigmaMove_desub_of rfl d450_ok)

private def sl11 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2347 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 2923 sl11 = true := rfl

private def st_2924 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d456_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d456_tl_ok : checkDesubChildren certSigmaS10Tbl st_2924 A0 0 F 1 d456_tl = true := rfl
private def d457_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3678 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3680 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d457_tl_ok : checkDesubChildren certSigmaS10Tbl st_2924 (A0.setP 0 0) 1 T 4 d457_tl = true := rfl
private def d458 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3677 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3679 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d458_ok : checkDesubTree certSigmaS10Tbl st_2924 ((A0.setP 0 0).setS 1 3) d458 = true := rfl
private def d457_l3 : List DesubTree := d458 :: d457_tl
private theorem d457_l3_ok : checkDesubChildren certSigmaS10Tbl st_2924 (A0.setP 0 0) 1 T 3 d457_l3 = true := checkDesubChildren_cons_of d458_ok d457_tl_ok
private def d459 : DesubTree := (DG 3 0)
private theorem d459_ok : checkDesubTree certSigmaS10Tbl st_2924 ((A0.setP 0 0).setS 1 2) d459 = true := rfl
private def d457_l2 : List DesubTree := d459 :: d457_l3
private theorem d457_l2_ok : checkDesubChildren certSigmaS10Tbl st_2924 (A0.setP 0 0) 1 T 2 d457_l2 = true := checkDesubChildren_cons_of d459_ok d457_l3_ok
private def d460 : DesubTree := (DG 3 0)
private theorem d460_ok : checkDesubTree certSigmaS10Tbl st_2924 ((A0.setP 0 0).setS 1 1) d460 = true := rfl
private def d457_l1 : List DesubTree := d460 :: d457_l2
private theorem d457_l1_ok : checkDesubChildren certSigmaS10Tbl st_2924 (A0.setP 0 0) 1 T 1 d457_l1 = true := checkDesubChildren_cons_of d460_ok d457_l2_ok
private def d461 : DesubTree := (DG 3 0)
private theorem d461_ok : checkDesubTree certSigmaS10Tbl st_2924 ((A0.setP 0 0).setS 1 0) d461 = true := rfl
private def d457_l0 : List DesubTree := d461 :: d457_l1
private theorem d457_l0_ok : checkDesubChildren certSigmaS10Tbl st_2924 (A0.setP 0 0) 1 T 0 d457_l0 = true := checkDesubChildren_cons_of d461_ok d457_l1_ok
private def d457 : DesubTree := BS 1 d457_l0
private theorem d457_ok : checkDesubTree certSigmaS10Tbl st_2924 (A0.setP 0 0) d457 = true := checkDesubTree_branchS_of rfl d457_l0_ok
private def d456_l0 : List DesubTree := d457 :: d456_tl
private theorem d456_l0_ok : checkDesubChildren certSigmaS10Tbl st_2924 A0 0 F 0 d456_l0 = true := checkDesubChildren_cons_of d457_ok d456_tl_ok
private def d456 : DesubTree := BP 0 d456_l0
private theorem d456_ok : checkDesubTree certSigmaS10Tbl st_2924 A0 d456 = true := checkDesubTree_branchP_of rfl d456_l0_ok
private theorem st_2924_ok : ∃ st mv, certSigmaS10Tbl.get 2924 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2924) (mv := MD d456) rfl (checkSigmaMove_desub_of rfl d456_ok)

private def sl12 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3681 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3682 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 2925 sl12 = true := rfl

private def st_2926 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F] [F,F,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F]] [F] [])] 7)
private def d462_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d462_tl_ok : checkDesubChildren certSigmaS10Tbl st_2926 A0 0 T 3 d462_tl = true := rfl
private def d463_tl : List DesubTree := [(DG 2 1),(DG 2 1)]
private theorem d463_tl_ok : checkDesubChildren certSigmaS10Tbl st_2926 (A0.setS 0 2) 1 F 7 d463_tl = true := rfl
private def d464_tl : List DesubTree := [(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 730 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d464_tl_ok : checkDesubChildren certSigmaS10Tbl st_2926 ((A0.setS 0 2).setP 1 6) 2 T 0 d464_tl = true := rfl
private def d464 : DesubTree := BS 2 d464_tl
private theorem d464_ok : checkDesubTree certSigmaS10Tbl st_2926 ((A0.setS 0 2).setP 1 6) d464 = true := checkDesubTree_branchS_of rfl d464_tl_ok
private def d463_l6 : List DesubTree := d464 :: d463_tl
private theorem d463_l6_ok : checkDesubChildren certSigmaS10Tbl st_2926 (A0.setS 0 2) 1 F 6 d463_l6 = true := checkDesubChildren_cons_of d464_ok d463_tl_ok
private def d465 : DesubTree := (DG 2 1)
private theorem d465_ok : checkDesubTree certSigmaS10Tbl st_2926 ((A0.setS 0 2).setP 1 5) d465 = true := rfl
private def d463_l5 : List DesubTree := d465 :: d463_l6
private theorem d463_l5_ok : checkDesubChildren certSigmaS10Tbl st_2926 (A0.setS 0 2) 1 F 5 d463_l5 = true := checkDesubChildren_cons_of d465_ok d463_l6_ok
private def d466 : DesubTree := (DG 2 1)
private theorem d466_ok : checkDesubTree certSigmaS10Tbl st_2926 ((A0.setS 0 2).setP 1 4) d466 = true := rfl
private def d463_l4 : List DesubTree := d466 :: d463_l5
private theorem d463_l4_ok : checkDesubChildren certSigmaS10Tbl st_2926 (A0.setS 0 2) 1 F 4 d463_l4 = true := checkDesubChildren_cons_of d466_ok d463_l5_ok
private def d467 : DesubTree := (DG 2 1)
private theorem d467_ok : checkDesubTree certSigmaS10Tbl st_2926 ((A0.setS 0 2).setP 1 3) d467 = true := rfl
private def d463_l3 : List DesubTree := d467 :: d463_l4
private theorem d463_l3_ok : checkDesubChildren certSigmaS10Tbl st_2926 (A0.setS 0 2) 1 F 3 d463_l3 = true := checkDesubChildren_cons_of d467_ok d463_l4_ok
private def d468 : DesubTree := (DG 2 1)
private theorem d468_ok : checkDesubTree certSigmaS10Tbl st_2926 ((A0.setS 0 2).setP 1 2) d468 = true := rfl
private def d463_l2 : List DesubTree := d468 :: d463_l3
private theorem d463_l2_ok : checkDesubChildren certSigmaS10Tbl st_2926 (A0.setS 0 2) 1 F 2 d463_l2 = true := checkDesubChildren_cons_of d468_ok d463_l3_ok
private def d469 : DesubTree := (DG 2 1)
private theorem d469_ok : checkDesubTree certSigmaS10Tbl st_2926 ((A0.setS 0 2).setP 1 1) d469 = true := rfl
private def d463_l1 : List DesubTree := d469 :: d463_l2
private theorem d463_l1_ok : checkDesubChildren certSigmaS10Tbl st_2926 (A0.setS 0 2) 1 F 1 d463_l1 = true := checkDesubChildren_cons_of d469_ok d463_l2_ok
private def d470 : DesubTree := (DG 2 1)
private theorem d470_ok : checkDesubTree certSigmaS10Tbl st_2926 ((A0.setS 0 2).setP 1 0) d470 = true := rfl
private def d463_l0 : List DesubTree := d470 :: d463_l1
private theorem d463_l0_ok : checkDesubChildren certSigmaS10Tbl st_2926 (A0.setS 0 2) 1 F 0 d463_l0 = true := checkDesubChildren_cons_of d470_ok d463_l1_ok
private def d463 : DesubTree := BP 1 d463_l0
private theorem d463_ok : checkDesubTree certSigmaS10Tbl st_2926 (A0.setS 0 2) d463 = true := checkDesubTree_branchP_of rfl d463_l0_ok
private def d462_l2 : List DesubTree := d463 :: d462_tl
private theorem d462_l2_ok : checkDesubChildren certSigmaS10Tbl st_2926 A0 0 T 2 d462_l2 = true := checkDesubChildren_cons_of d463_ok d462_tl_ok
private def d471 : DesubTree := (DL 0)
private theorem d471_ok : checkDesubTree certSigmaS10Tbl st_2926 (A0.setS 0 1) d471 = true := rfl
private def d462_l1 : List DesubTree := d471 :: d462_l2
private theorem d462_l1_ok : checkDesubChildren certSigmaS10Tbl st_2926 A0 0 T 1 d462_l1 = true := checkDesubChildren_cons_of d471_ok d462_l2_ok
private def d472 : DesubTree := (DL 0)
private theorem d472_ok : checkDesubTree certSigmaS10Tbl st_2926 (A0.setS 0 0) d472 = true := rfl
private def d462_l0 : List DesubTree := d472 :: d462_l1
private theorem d462_l0_ok : checkDesubChildren certSigmaS10Tbl st_2926 A0 0 T 0 d462_l0 = true := checkDesubChildren_cons_of d472_ok d462_l1_ok
private def d462 : DesubTree := BS 0 d462_l0
private theorem d462_ok : checkDesubTree certSigmaS10Tbl st_2926 A0 d462 = true := checkDesubTree_branchS_of rfl d462_l0_ok
private theorem st_2926_ok : ∃ st mv, certSigmaS10Tbl.get 2926 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2926) (mv := MD d462) rfl (checkSigmaMove_desub_of rfl d462_ok)

private def st_2927 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d473_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d473_tl_ok : checkDesubChildren certSigmaS10Tbl st_2927 A0 0 T 3 d473_tl = true := rfl
private def d474_tl : List DesubTree := [(DG 2 1),(DG 2 1)]
private theorem d474_tl_ok : checkDesubChildren certSigmaS10Tbl st_2927 (A0.setS 0 2) 1 F 7 d474_tl = true := rfl
private def d475_tl : List DesubTree := [(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d475_tl_ok : checkDesubChildren certSigmaS10Tbl st_2927 ((A0.setS 0 2).setP 1 6) 2 T 0 d475_tl = true := rfl
private def d475 : DesubTree := BS 2 d475_tl
private theorem d475_ok : checkDesubTree certSigmaS10Tbl st_2927 ((A0.setS 0 2).setP 1 6) d475 = true := checkDesubTree_branchS_of rfl d475_tl_ok
private def d474_l6 : List DesubTree := d475 :: d474_tl
private theorem d474_l6_ok : checkDesubChildren certSigmaS10Tbl st_2927 (A0.setS 0 2) 1 F 6 d474_l6 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d476 : DesubTree := (DG 2 1)
private theorem d476_ok : checkDesubTree certSigmaS10Tbl st_2927 ((A0.setS 0 2).setP 1 5) d476 = true := rfl
private def d474_l5 : List DesubTree := d476 :: d474_l6
private theorem d474_l5_ok : checkDesubChildren certSigmaS10Tbl st_2927 (A0.setS 0 2) 1 F 5 d474_l5 = true := checkDesubChildren_cons_of d476_ok d474_l6_ok
private def d477 : DesubTree := (DG 2 1)
private theorem d477_ok : checkDesubTree certSigmaS10Tbl st_2927 ((A0.setS 0 2).setP 1 4) d477 = true := rfl
private def d474_l4 : List DesubTree := d477 :: d474_l5
private theorem d474_l4_ok : checkDesubChildren certSigmaS10Tbl st_2927 (A0.setS 0 2) 1 F 4 d474_l4 = true := checkDesubChildren_cons_of d477_ok d474_l5_ok
private def d478 : DesubTree := (DG 2 1)
private theorem d478_ok : checkDesubTree certSigmaS10Tbl st_2927 ((A0.setS 0 2).setP 1 3) d478 = true := rfl
private def d474_l3 : List DesubTree := d478 :: d474_l4
private theorem d474_l3_ok : checkDesubChildren certSigmaS10Tbl st_2927 (A0.setS 0 2) 1 F 3 d474_l3 = true := checkDesubChildren_cons_of d478_ok d474_l4_ok
private def d479 : DesubTree := (DG 2 1)
private theorem d479_ok : checkDesubTree certSigmaS10Tbl st_2927 ((A0.setS 0 2).setP 1 2) d479 = true := rfl
private def d474_l2 : List DesubTree := d479 :: d474_l3
private theorem d474_l2_ok : checkDesubChildren certSigmaS10Tbl st_2927 (A0.setS 0 2) 1 F 2 d474_l2 = true := checkDesubChildren_cons_of d479_ok d474_l3_ok
private def d480 : DesubTree := (DG 2 1)
private theorem d480_ok : checkDesubTree certSigmaS10Tbl st_2927 ((A0.setS 0 2).setP 1 1) d480 = true := rfl
private def d474_l1 : List DesubTree := d480 :: d474_l2
private theorem d474_l1_ok : checkDesubChildren certSigmaS10Tbl st_2927 (A0.setS 0 2) 1 F 1 d474_l1 = true := checkDesubChildren_cons_of d480_ok d474_l2_ok
private def d481 : DesubTree := (DG 2 1)
private theorem d481_ok : checkDesubTree certSigmaS10Tbl st_2927 ((A0.setS 0 2).setP 1 0) d481 = true := rfl
private def d474_l0 : List DesubTree := d481 :: d474_l1
private theorem d474_l0_ok : checkDesubChildren certSigmaS10Tbl st_2927 (A0.setS 0 2) 1 F 0 d474_l0 = true := checkDesubChildren_cons_of d481_ok d474_l1_ok
private def d474 : DesubTree := BP 1 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS10Tbl st_2927 (A0.setS 0 2) d474 = true := checkDesubTree_branchP_of rfl d474_l0_ok
private def d473_l2 : List DesubTree := d474 :: d473_tl
private theorem d473_l2_ok : checkDesubChildren certSigmaS10Tbl st_2927 A0 0 T 2 d473_l2 = true := checkDesubChildren_cons_of d474_ok d473_tl_ok
private def d482 : DesubTree := (DL 0)
private theorem d482_ok : checkDesubTree certSigmaS10Tbl st_2927 (A0.setS 0 1) d482 = true := rfl
private def d473_l1 : List DesubTree := d482 :: d473_l2
private theorem d473_l1_ok : checkDesubChildren certSigmaS10Tbl st_2927 A0 0 T 1 d473_l1 = true := checkDesubChildren_cons_of d482_ok d473_l2_ok
private def d483 : DesubTree := (DL 0)
private theorem d483_ok : checkDesubTree certSigmaS10Tbl st_2927 (A0.setS 0 0) d483 = true := rfl
private def d473_l0 : List DesubTree := d483 :: d473_l1
private theorem d473_l0_ok : checkDesubChildren certSigmaS10Tbl st_2927 A0 0 T 0 d473_l0 = true := checkDesubChildren_cons_of d483_ok d473_l1_ok
private def d473 : DesubTree := BS 0 d473_l0
private theorem d473_ok : checkDesubTree certSigmaS10Tbl st_2927 A0 d473 = true := checkDesubTree_branchS_of rfl d473_l0_ok
private theorem st_2927_ok : ∃ st mv, certSigmaS10Tbl.get 2927 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2927) (mv := MD d473) rfl (checkSigmaMove_desub_of rfl d473_ok)

private def st_2928 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F]] [F] [])] 7)
private def d484_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d484_tl_ok : checkDesubChildren certSigmaS10Tbl st_2928 A0 0 F 1 d484_tl = true := rfl
private def d485_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d485_tl_ok : checkDesubChildren certSigmaS10Tbl st_2928 (A0.setP 0 0) 1 T 6 d485_tl = true := rfl
private def d486_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d486_tl_ok : checkDesubChildren certSigmaS10Tbl st_2928 ((A0.setP 0 0).setS 1 5) 2 F 1 d486_tl = true := rfl
private def d487_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 742 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d487_tl_ok : checkDesubChildren certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d487_tl = true := rfl
private def d488 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 738 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d488_ok : checkDesubTree certSigmaS10Tbl st_2928 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d488 = true := rfl
private def d487_l3 : List DesubTree := d488 :: d487_tl
private theorem d487_l3_ok : checkDesubChildren certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d487_l3 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d489 : DesubTree := (DL 0)
private theorem d489_ok : checkDesubTree certSigmaS10Tbl st_2928 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d489 = true := rfl
private def d487_l2 : List DesubTree := d489 :: d487_l3
private theorem d487_l2_ok : checkDesubChildren certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d487_l2 = true := checkDesubChildren_cons_of d489_ok d487_l3_ok
private def d490 : DesubTree := (DL 0)
private theorem d490_ok : checkDesubTree certSigmaS10Tbl st_2928 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d490 = true := rfl
private def d487_l1 : List DesubTree := d490 :: d487_l2
private theorem d487_l1_ok : checkDesubChildren certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d487_l1 = true := checkDesubChildren_cons_of d490_ok d487_l2_ok
private def d491 : DesubTree := (DL 0)
private theorem d491_ok : checkDesubTree certSigmaS10Tbl st_2928 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d491 = true := rfl
private def d487_l0 : List DesubTree := d491 :: d487_l1
private theorem d487_l0_ok : checkDesubChildren certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d487_l0 = true := checkDesubChildren_cons_of d491_ok d487_l1_ok
private def d487 : DesubTree := BS 0 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 5).setP 2 0) d487 = true := checkDesubTree_branchS_of rfl d487_l0_ok
private def d486_l0 : List DesubTree := d487 :: d486_tl
private theorem d486_l0_ok : checkDesubChildren certSigmaS10Tbl st_2928 ((A0.setP 0 0).setS 1 5) 2 F 0 d486_l0 = true := checkDesubChildren_cons_of d487_ok d486_tl_ok
private def d486 : DesubTree := BP 2 d486_l0
private theorem d486_ok : checkDesubTree certSigmaS10Tbl st_2928 ((A0.setP 0 0).setS 1 5) d486 = true := checkDesubTree_branchP_of rfl d486_l0_ok
private def d485_l5 : List DesubTree := d486 :: d485_tl
private theorem d485_l5_ok : checkDesubChildren certSigmaS10Tbl st_2928 (A0.setP 0 0) 1 T 5 d485_l5 = true := checkDesubChildren_cons_of d486_ok d485_tl_ok
private def d492 : DesubTree := (DG 2 0)
private theorem d492_ok : checkDesubTree certSigmaS10Tbl st_2928 ((A0.setP 0 0).setS 1 4) d492 = true := rfl
private def d485_l4 : List DesubTree := d492 :: d485_l5
private theorem d485_l4_ok : checkDesubChildren certSigmaS10Tbl st_2928 (A0.setP 0 0) 1 T 4 d485_l4 = true := checkDesubChildren_cons_of d492_ok d485_l5_ok
private def d493_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d493_tl_ok : checkDesubChildren certSigmaS10Tbl st_2928 ((A0.setP 0 0).setS 1 3) 2 F 1 d493_tl = true := rfl
private def d494_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 741 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 743 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d494_tl_ok : checkDesubChildren certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d494_tl = true := rfl
private def d495 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d495_ok : checkDesubTree certSigmaS10Tbl st_2928 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d495 = true := rfl
private def d494_l3 : List DesubTree := d495 :: d494_tl
private theorem d494_l3_ok : checkDesubChildren certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d494_l3 = true := checkDesubChildren_cons_of d495_ok d494_tl_ok
private def d496 : DesubTree := (DL 0)
private theorem d496_ok : checkDesubTree certSigmaS10Tbl st_2928 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d496 = true := rfl
private def d494_l2 : List DesubTree := d496 :: d494_l3
private theorem d494_l2_ok : checkDesubChildren certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d494_l2 = true := checkDesubChildren_cons_of d496_ok d494_l3_ok
private def d497 : DesubTree := (DL 0)
private theorem d497_ok : checkDesubTree certSigmaS10Tbl st_2928 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d497 = true := rfl
private def d494_l1 : List DesubTree := d497 :: d494_l2
private theorem d494_l1_ok : checkDesubChildren certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d494_l1 = true := checkDesubChildren_cons_of d497_ok d494_l2_ok
private def d498 : DesubTree := (DL 0)
private theorem d498_ok : checkDesubTree certSigmaS10Tbl st_2928 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d498 = true := rfl
private def d494_l0 : List DesubTree := d498 :: d494_l1
private theorem d494_l0_ok : checkDesubChildren certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d494_l0 = true := checkDesubChildren_cons_of d498_ok d494_l1_ok
private def d494 : DesubTree := BS 0 d494_l0
private theorem d494_ok : checkDesubTree certSigmaS10Tbl st_2928 (((A0.setP 0 0).setS 1 3).setP 2 0) d494 = true := checkDesubTree_branchS_of rfl d494_l0_ok
private def d493_l0 : List DesubTree := d494 :: d493_tl
private theorem d493_l0_ok : checkDesubChildren certSigmaS10Tbl st_2928 ((A0.setP 0 0).setS 1 3) 2 F 0 d493_l0 = true := checkDesubChildren_cons_of d494_ok d493_tl_ok
private def d493 : DesubTree := BP 2 d493_l0
private theorem d493_ok : checkDesubTree certSigmaS10Tbl st_2928 ((A0.setP 0 0).setS 1 3) d493 = true := checkDesubTree_branchP_of rfl d493_l0_ok
private def d485_l3 : List DesubTree := d493 :: d485_l4
private theorem d485_l3_ok : checkDesubChildren certSigmaS10Tbl st_2928 (A0.setP 0 0) 1 T 3 d485_l3 = true := checkDesubChildren_cons_of d493_ok d485_l4_ok
private def d499 : DesubTree := (DG 2 0)
private theorem d499_ok : checkDesubTree certSigmaS10Tbl st_2928 ((A0.setP 0 0).setS 1 2) d499 = true := rfl
private def d485_l2 : List DesubTree := d499 :: d485_l3
private theorem d485_l2_ok : checkDesubChildren certSigmaS10Tbl st_2928 (A0.setP 0 0) 1 T 2 d485_l2 = true := checkDesubChildren_cons_of d499_ok d485_l3_ok
private def d500 : DesubTree := (DG 2 0)
private theorem d500_ok : checkDesubTree certSigmaS10Tbl st_2928 ((A0.setP 0 0).setS 1 1) d500 = true := rfl
private def d485_l1 : List DesubTree := d500 :: d485_l2
private theorem d485_l1_ok : checkDesubChildren certSigmaS10Tbl st_2928 (A0.setP 0 0) 1 T 1 d485_l1 = true := checkDesubChildren_cons_of d500_ok d485_l2_ok
private def d501 : DesubTree := (DG 2 0)
private theorem d501_ok : checkDesubTree certSigmaS10Tbl st_2928 ((A0.setP 0 0).setS 1 0) d501 = true := rfl
private def d485_l0 : List DesubTree := d501 :: d485_l1
private theorem d485_l0_ok : checkDesubChildren certSigmaS10Tbl st_2928 (A0.setP 0 0) 1 T 0 d485_l0 = true := checkDesubChildren_cons_of d501_ok d485_l1_ok
private def d485 : DesubTree := BS 1 d485_l0
private theorem d485_ok : checkDesubTree certSigmaS10Tbl st_2928 (A0.setP 0 0) d485 = true := checkDesubTree_branchS_of rfl d485_l0_ok
private def d484_l0 : List DesubTree := d485 :: d484_tl
private theorem d484_l0_ok : checkDesubChildren certSigmaS10Tbl st_2928 A0 0 F 0 d484_l0 = true := checkDesubChildren_cons_of d485_ok d484_tl_ok
private def d484 : DesubTree := BP 0 d484_l0
private theorem d484_ok : checkDesubTree certSigmaS10Tbl st_2928 A0 d484 = true := checkDesubTree_branchP_of rfl d484_l0_ok
private theorem st_2928_ok : ∃ st mv, certSigmaS10Tbl.get 2928 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2928) (mv := MD d484) rfl (checkSigmaMove_desub_of rfl d484_ok)

private def st_2929 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d502_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d502_tl_ok : checkDesubChildren certSigmaS10Tbl st_2929 A0 0 F 1 d502_tl = true := rfl
private def d503_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 1428 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1431 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d503_tl_ok : checkDesubChildren certSigmaS10Tbl st_2929 (A0.setP 0 0) 1 T 4 d503_tl = true := rfl
private def d504 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3684 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d504_ok : checkDesubTree certSigmaS10Tbl st_2929 ((A0.setP 0 0).setS 1 3) d504 = true := rfl
private def d503_l3 : List DesubTree := d504 :: d503_tl
private theorem d503_l3_ok : checkDesubChildren certSigmaS10Tbl st_2929 (A0.setP 0 0) 1 T 3 d503_l3 = true := checkDesubChildren_cons_of d504_ok d503_tl_ok
private def d505 : DesubTree := (DG 3 0)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl st_2929 ((A0.setP 0 0).setS 1 2) d505 = true := rfl
private def d503_l2 : List DesubTree := d505 :: d503_l3
private theorem d503_l2_ok : checkDesubChildren certSigmaS10Tbl st_2929 (A0.setP 0 0) 1 T 2 d503_l2 = true := checkDesubChildren_cons_of d505_ok d503_l3_ok
private def d506 : DesubTree := (DG 3 0)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl st_2929 ((A0.setP 0 0).setS 1 1) d506 = true := rfl
private def d503_l1 : List DesubTree := d506 :: d503_l2
private theorem d503_l1_ok : checkDesubChildren certSigmaS10Tbl st_2929 (A0.setP 0 0) 1 T 1 d503_l1 = true := checkDesubChildren_cons_of d506_ok d503_l2_ok
private def d507 : DesubTree := (DG 3 0)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl st_2929 ((A0.setP 0 0).setS 1 0) d507 = true := rfl
private def d503_l0 : List DesubTree := d507 :: d503_l1
private theorem d503_l0_ok : checkDesubChildren certSigmaS10Tbl st_2929 (A0.setP 0 0) 1 T 0 d503_l0 = true := checkDesubChildren_cons_of d507_ok d503_l1_ok
private def d503 : DesubTree := BS 1 d503_l0
private theorem d503_ok : checkDesubTree certSigmaS10Tbl st_2929 (A0.setP 0 0) d503 = true := checkDesubTree_branchS_of rfl d503_l0_ok
private def d502_l0 : List DesubTree := d503 :: d502_tl
private theorem d502_l0_ok : checkDesubChildren certSigmaS10Tbl st_2929 A0 0 F 0 d502_l0 = true := checkDesubChildren_cons_of d503_ok d502_tl_ok
private def d502 : DesubTree := BP 0 d502_l0
private theorem d502_ok : checkDesubTree certSigmaS10Tbl st_2929 A0 d502 = true := checkDesubTree_branchP_of rfl d502_l0_ok
private theorem st_2929_ok : ∃ st mv, certSigmaS10Tbl.get 2929 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2929) (mv := MD d502) rfl (checkSigmaMove_desub_of rfl d502_ok)

private def st_2930 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d508_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d508_tl_ok : checkDesubChildren certSigmaS10Tbl st_2930 A0 0 F 1 d508_tl = true := rfl
private def d509_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 748 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d509_tl_ok : checkDesubChildren certSigmaS10Tbl st_2930 (A0.setP 0 0) 1 T 4 d509_tl = true := rfl
private def d510 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 747 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d510_ok : checkDesubTree certSigmaS10Tbl st_2930 ((A0.setP 0 0).setS 1 3) d510 = true := rfl
private def d509_l3 : List DesubTree := d510 :: d509_tl
private theorem d509_l3_ok : checkDesubChildren certSigmaS10Tbl st_2930 (A0.setP 0 0) 1 T 3 d509_l3 = true := checkDesubChildren_cons_of d510_ok d509_tl_ok
private def d511 : DesubTree := (DG 3 0)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl st_2930 ((A0.setP 0 0).setS 1 2) d511 = true := rfl
private def d509_l2 : List DesubTree := d511 :: d509_l3
private theorem d509_l2_ok : checkDesubChildren certSigmaS10Tbl st_2930 (A0.setP 0 0) 1 T 2 d509_l2 = true := checkDesubChildren_cons_of d511_ok d509_l3_ok
private def d512 : DesubTree := (DG 3 0)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl st_2930 ((A0.setP 0 0).setS 1 1) d512 = true := rfl
private def d509_l1 : List DesubTree := d512 :: d509_l2
private theorem d509_l1_ok : checkDesubChildren certSigmaS10Tbl st_2930 (A0.setP 0 0) 1 T 1 d509_l1 = true := checkDesubChildren_cons_of d512_ok d509_l2_ok
private def d513 : DesubTree := (DG 3 0)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl st_2930 ((A0.setP 0 0).setS 1 0) d513 = true := rfl
private def d509_l0 : List DesubTree := d513 :: d509_l1
private theorem d509_l0_ok : checkDesubChildren certSigmaS10Tbl st_2930 (A0.setP 0 0) 1 T 0 d509_l0 = true := checkDesubChildren_cons_of d513_ok d509_l1_ok
private def d509 : DesubTree := BS 1 d509_l0
private theorem d509_ok : checkDesubTree certSigmaS10Tbl st_2930 (A0.setP 0 0) d509 = true := checkDesubTree_branchS_of rfl d509_l0_ok
private def d508_l0 : List DesubTree := d509 :: d508_tl
private theorem d508_l0_ok : checkDesubChildren certSigmaS10Tbl st_2930 A0 0 F 0 d508_l0 = true := checkDesubChildren_cons_of d509_ok d508_tl_ok
private def d508 : DesubTree := BP 0 d508_l0
private theorem d508_ok : checkDesubTree certSigmaS10Tbl st_2930 A0 d508 = true := checkDesubTree_branchP_of rfl d508_l0_ok
private theorem st_2930_ok : ∃ st mv, certSigmaS10Tbl.get 2930 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2930) (mv := MD d508) rfl (checkSigmaMove_desub_of rfl d508_ok)

private def st_2931 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d514_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d514_tl_ok : checkDesubChildren certSigmaS10Tbl st_2931 A0 0 F 1 d514_tl = true := rfl
private def d515_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3686 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3688 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d515_tl_ok : checkDesubChildren certSigmaS10Tbl st_2931 (A0.setP 0 0) 1 T 4 d515_tl = true := rfl
private def d516 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3685 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3687 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d516_ok : checkDesubTree certSigmaS10Tbl st_2931 ((A0.setP 0 0).setS 1 3) d516 = true := rfl
private def d515_l3 : List DesubTree := d516 :: d515_tl
private theorem d515_l3_ok : checkDesubChildren certSigmaS10Tbl st_2931 (A0.setP 0 0) 1 T 3 d515_l3 = true := checkDesubChildren_cons_of d516_ok d515_tl_ok
private def d517 : DesubTree := (DG 3 0)
private theorem d517_ok : checkDesubTree certSigmaS10Tbl st_2931 ((A0.setP 0 0).setS 1 2) d517 = true := rfl
private def d515_l2 : List DesubTree := d517 :: d515_l3
private theorem d515_l2_ok : checkDesubChildren certSigmaS10Tbl st_2931 (A0.setP 0 0) 1 T 2 d515_l2 = true := checkDesubChildren_cons_of d517_ok d515_l3_ok
private def d518 : DesubTree := (DG 3 0)
private theorem d518_ok : checkDesubTree certSigmaS10Tbl st_2931 ((A0.setP 0 0).setS 1 1) d518 = true := rfl
private def d515_l1 : List DesubTree := d518 :: d515_l2
private theorem d515_l1_ok : checkDesubChildren certSigmaS10Tbl st_2931 (A0.setP 0 0) 1 T 1 d515_l1 = true := checkDesubChildren_cons_of d518_ok d515_l2_ok
private def d519 : DesubTree := (DG 3 0)
private theorem d519_ok : checkDesubTree certSigmaS10Tbl st_2931 ((A0.setP 0 0).setS 1 0) d519 = true := rfl
private def d515_l0 : List DesubTree := d519 :: d515_l1
private theorem d515_l0_ok : checkDesubChildren certSigmaS10Tbl st_2931 (A0.setP 0 0) 1 T 0 d515_l0 = true := checkDesubChildren_cons_of d519_ok d515_l1_ok
private def d515 : DesubTree := BS 1 d515_l0
private theorem d515_ok : checkDesubTree certSigmaS10Tbl st_2931 (A0.setP 0 0) d515 = true := checkDesubTree_branchS_of rfl d515_l0_ok
private def d514_l0 : List DesubTree := d515 :: d514_tl
private theorem d514_l0_ok : checkDesubChildren certSigmaS10Tbl st_2931 A0 0 F 0 d514_l0 = true := checkDesubChildren_cons_of d515_ok d514_tl_ok
private def d514 : DesubTree := BP 0 d514_l0
private theorem d514_ok : checkDesubTree certSigmaS10Tbl st_2931 A0 d514 = true := checkDesubTree_branchP_of rfl d514_l0_ok
private theorem st_2931_ok : ∃ st mv, certSigmaS10Tbl.get 2931 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2931) (mv := MD d514) rfl (checkSigmaMove_desub_of rfl d514_ok)

private def st_2932 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d520_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d520_tl_ok : checkDesubChildren certSigmaS10Tbl st_2932 A0 0 F 1 d520_tl = true := rfl
private def d521_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 751 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 752 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d521_tl_ok : checkDesubChildren certSigmaS10Tbl st_2932 (A0.setP 0 0) 0 T 4 d521_tl = true := rfl
private def d522 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 749 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 750 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d522_ok : checkDesubTree certSigmaS10Tbl st_2932 ((A0.setP 0 0).setS 0 3) d522 = true := rfl
private def d521_l3 : List DesubTree := d522 :: d521_tl
private theorem d521_l3_ok : checkDesubChildren certSigmaS10Tbl st_2932 (A0.setP 0 0) 0 T 3 d521_l3 = true := checkDesubChildren_cons_of d522_ok d521_tl_ok
private def d523 : DesubTree := (DL 0)
private theorem d523_ok : checkDesubTree certSigmaS10Tbl st_2932 ((A0.setP 0 0).setS 0 2) d523 = true := rfl
private def d521_l2 : List DesubTree := d523 :: d521_l3
private theorem d521_l2_ok : checkDesubChildren certSigmaS10Tbl st_2932 (A0.setP 0 0) 0 T 2 d521_l2 = true := checkDesubChildren_cons_of d523_ok d521_l3_ok
private def d524 : DesubTree := (DL 0)
private theorem d524_ok : checkDesubTree certSigmaS10Tbl st_2932 ((A0.setP 0 0).setS 0 1) d524 = true := rfl
private def d521_l1 : List DesubTree := d524 :: d521_l2
private theorem d521_l1_ok : checkDesubChildren certSigmaS10Tbl st_2932 (A0.setP 0 0) 0 T 1 d521_l1 = true := checkDesubChildren_cons_of d524_ok d521_l2_ok
private def d525 : DesubTree := (DL 0)
private theorem d525_ok : checkDesubTree certSigmaS10Tbl st_2932 ((A0.setP 0 0).setS 0 0) d525 = true := rfl
private def d521_l0 : List DesubTree := d525 :: d521_l1
private theorem d521_l0_ok : checkDesubChildren certSigmaS10Tbl st_2932 (A0.setP 0 0) 0 T 0 d521_l0 = true := checkDesubChildren_cons_of d525_ok d521_l1_ok
private def d521 : DesubTree := BS 0 d521_l0
private theorem d521_ok : checkDesubTree certSigmaS10Tbl st_2932 (A0.setP 0 0) d521 = true := checkDesubTree_branchS_of rfl d521_l0_ok
private def d520_l0 : List DesubTree := d521 :: d520_tl
private theorem d520_l0_ok : checkDesubChildren certSigmaS10Tbl st_2932 A0 0 F 0 d520_l0 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d520 : DesubTree := BP 0 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS10Tbl st_2932 A0 d520 = true := checkDesubTree_branchP_of rfl d520_l0_ok
private theorem st_2932_ok : ∃ st mv, certSigmaS10Tbl.get 2932 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2932) (mv := MD d520) rfl (checkSigmaMove_desub_of rfl d520_ok)

private def st_2933 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d526_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d526_tl_ok : checkDesubChildren certSigmaS10Tbl st_2933 A0 0 F 1 d526_tl = true := rfl
private def d527_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3691 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3692 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d527_tl_ok : checkDesubChildren certSigmaS10Tbl st_2933 (A0.setP 0 0) 0 T 4 d527_tl = true := rfl
private def d528 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3689 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3690 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d528_ok : checkDesubTree certSigmaS10Tbl st_2933 ((A0.setP 0 0).setS 0 3) d528 = true := rfl
private def d527_l3 : List DesubTree := d528 :: d527_tl
private theorem d527_l3_ok : checkDesubChildren certSigmaS10Tbl st_2933 (A0.setP 0 0) 0 T 3 d527_l3 = true := checkDesubChildren_cons_of d528_ok d527_tl_ok
private def d529 : DesubTree := (DL 0)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl st_2933 ((A0.setP 0 0).setS 0 2) d529 = true := rfl
private def d527_l2 : List DesubTree := d529 :: d527_l3
private theorem d527_l2_ok : checkDesubChildren certSigmaS10Tbl st_2933 (A0.setP 0 0) 0 T 2 d527_l2 = true := checkDesubChildren_cons_of d529_ok d527_l3_ok
private def d530 : DesubTree := (DL 0)
private theorem d530_ok : checkDesubTree certSigmaS10Tbl st_2933 ((A0.setP 0 0).setS 0 1) d530 = true := rfl
private def d527_l1 : List DesubTree := d530 :: d527_l2
private theorem d527_l1_ok : checkDesubChildren certSigmaS10Tbl st_2933 (A0.setP 0 0) 0 T 1 d527_l1 = true := checkDesubChildren_cons_of d530_ok d527_l2_ok
private def d531 : DesubTree := (DL 0)
private theorem d531_ok : checkDesubTree certSigmaS10Tbl st_2933 ((A0.setP 0 0).setS 0 0) d531 = true := rfl
private def d527_l0 : List DesubTree := d531 :: d527_l1
private theorem d527_l0_ok : checkDesubChildren certSigmaS10Tbl st_2933 (A0.setP 0 0) 0 T 0 d527_l0 = true := checkDesubChildren_cons_of d531_ok d527_l1_ok
private def d527 : DesubTree := BS 0 d527_l0
private theorem d527_ok : checkDesubTree certSigmaS10Tbl st_2933 (A0.setP 0 0) d527 = true := checkDesubTree_branchS_of rfl d527_l0_ok
private def d526_l0 : List DesubTree := d527 :: d526_tl
private theorem d526_l0_ok : checkDesubChildren certSigmaS10Tbl st_2933 A0 0 F 0 d526_l0 = true := checkDesubChildren_cons_of d527_ok d526_tl_ok
private def d526 : DesubTree := BP 0 d526_l0
private theorem d526_ok : checkDesubTree certSigmaS10Tbl st_2933 A0 d526 = true := checkDesubTree_branchP_of rfl d526_l0_ok
private theorem st_2933_ok : ∃ st mv, certSigmaS10Tbl.get 2933 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2933) (mv := MD d526) rfl (checkSigmaMove_desub_of rfl d526_ok)

private def sl13 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3693 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3694 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 2934 sl13 = true := rfl

private def st_2935 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d532_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d532_tl_ok : checkDesubChildren certSigmaS10Tbl st_2935 A0 0 F 1 d532_tl = true := rfl
private def d533_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1439 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d533_tl_ok : checkDesubChildren certSigmaS10Tbl st_2935 (A0.setP 0 0) 1 T 4 d533_tl = true := rfl
private def d534 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1434 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d534_ok : checkDesubTree certSigmaS10Tbl st_2935 ((A0.setP 0 0).setS 1 3) d534 = true := rfl
private def d533_l3 : List DesubTree := d534 :: d533_tl
private theorem d533_l3_ok : checkDesubChildren certSigmaS10Tbl st_2935 (A0.setP 0 0) 1 T 3 d533_l3 = true := checkDesubChildren_cons_of d534_ok d533_tl_ok
private def d535 : DesubTree := (DG 3 0)
private theorem d535_ok : checkDesubTree certSigmaS10Tbl st_2935 ((A0.setP 0 0).setS 1 2) d535 = true := rfl
private def d533_l2 : List DesubTree := d535 :: d533_l3
private theorem d533_l2_ok : checkDesubChildren certSigmaS10Tbl st_2935 (A0.setP 0 0) 1 T 2 d533_l2 = true := checkDesubChildren_cons_of d535_ok d533_l3_ok
private def d536 : DesubTree := (DG 3 0)
private theorem d536_ok : checkDesubTree certSigmaS10Tbl st_2935 ((A0.setP 0 0).setS 1 1) d536 = true := rfl
private def d533_l1 : List DesubTree := d536 :: d533_l2
private theorem d533_l1_ok : checkDesubChildren certSigmaS10Tbl st_2935 (A0.setP 0 0) 1 T 1 d533_l1 = true := checkDesubChildren_cons_of d536_ok d533_l2_ok
private def d537 : DesubTree := (DG 3 0)
private theorem d537_ok : checkDesubTree certSigmaS10Tbl st_2935 ((A0.setP 0 0).setS 1 0) d537 = true := rfl
private def d533_l0 : List DesubTree := d537 :: d533_l1
private theorem d533_l0_ok : checkDesubChildren certSigmaS10Tbl st_2935 (A0.setP 0 0) 1 T 0 d533_l0 = true := checkDesubChildren_cons_of d537_ok d533_l1_ok
private def d533 : DesubTree := BS 1 d533_l0
private theorem d533_ok : checkDesubTree certSigmaS10Tbl st_2935 (A0.setP 0 0) d533 = true := checkDesubTree_branchS_of rfl d533_l0_ok
private def d532_l0 : List DesubTree := d533 :: d532_tl
private theorem d532_l0_ok : checkDesubChildren certSigmaS10Tbl st_2935 A0 0 F 0 d532_l0 = true := checkDesubChildren_cons_of d533_ok d532_tl_ok
private def d532 : DesubTree := BP 0 d532_l0
private theorem d532_ok : checkDesubTree certSigmaS10Tbl st_2935 A0 d532 = true := checkDesubTree_branchP_of rfl d532_l0_ok
private theorem st_2935_ok : ∃ st mv, certSigmaS10Tbl.get 2935 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2935) (mv := MD d532) rfl (checkSigmaMove_desub_of rfl d532_ok)

private def sl14 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3697 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3698 0 0 0 0 [0,2,1,4,3])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3699 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2342 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 2936 sl14 = true := rfl

private def st_2938 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d538_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d538_tl_ok : checkDesubChildren certSigmaS10Tbl st_2938 A0 0 F 1 d538_tl = true := rfl
private def d539_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d539_tl_ok : checkDesubChildren certSigmaS10Tbl st_2938 (A0.setP 0 0) 1 T 6 d539_tl = true := rfl
private def d540_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d540_tl_ok : checkDesubChildren certSigmaS10Tbl st_2938 ((A0.setP 0 0).setS 1 5) 2 F 1 d540_tl = true := rfl
private def d541_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 978 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d541_tl_ok : checkDesubChildren certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d541_tl = true := rfl
private def d542 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 939 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 952 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d542_ok : checkDesubTree certSigmaS10Tbl st_2938 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d542 = true := rfl
private def d541_l3 : List DesubTree := d542 :: d541_tl
private theorem d541_l3_ok : checkDesubChildren certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d541_l3 = true := checkDesubChildren_cons_of d542_ok d541_tl_ok
private def d543 : DesubTree := (DL 0)
private theorem d543_ok : checkDesubTree certSigmaS10Tbl st_2938 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d543 = true := rfl
private def d541_l2 : List DesubTree := d543 :: d541_l3
private theorem d541_l2_ok : checkDesubChildren certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d541_l2 = true := checkDesubChildren_cons_of d543_ok d541_l3_ok
private def d544 : DesubTree := (DL 0)
private theorem d544_ok : checkDesubTree certSigmaS10Tbl st_2938 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d544 = true := rfl
private def d541_l1 : List DesubTree := d544 :: d541_l2
private theorem d541_l1_ok : checkDesubChildren certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d541_l1 = true := checkDesubChildren_cons_of d544_ok d541_l2_ok
private def d545 : DesubTree := (DL 0)
private theorem d545_ok : checkDesubTree certSigmaS10Tbl st_2938 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d545 = true := rfl
private def d541_l0 : List DesubTree := d545 :: d541_l1
private theorem d541_l0_ok : checkDesubChildren certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d541_l0 = true := checkDesubChildren_cons_of d545_ok d541_l1_ok
private def d541 : DesubTree := BS 0 d541_l0
private theorem d541_ok : checkDesubTree certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 5).setP 2 0) d541 = true := checkDesubTree_branchS_of rfl d541_l0_ok
private def d540_l0 : List DesubTree := d541 :: d540_tl
private theorem d540_l0_ok : checkDesubChildren certSigmaS10Tbl st_2938 ((A0.setP 0 0).setS 1 5) 2 F 0 d540_l0 = true := checkDesubChildren_cons_of d541_ok d540_tl_ok
private def d540 : DesubTree := BP 2 d540_l0
private theorem d540_ok : checkDesubTree certSigmaS10Tbl st_2938 ((A0.setP 0 0).setS 1 5) d540 = true := checkDesubTree_branchP_of rfl d540_l0_ok
private def d539_l5 : List DesubTree := d540 :: d539_tl
private theorem d539_l5_ok : checkDesubChildren certSigmaS10Tbl st_2938 (A0.setP 0 0) 1 T 5 d539_l5 = true := checkDesubChildren_cons_of d540_ok d539_tl_ok
private def d546 : DesubTree := (DG 2 0)
private theorem d546_ok : checkDesubTree certSigmaS10Tbl st_2938 ((A0.setP 0 0).setS 1 4) d546 = true := rfl
private def d539_l4 : List DesubTree := d546 :: d539_l5
private theorem d539_l4_ok : checkDesubChildren certSigmaS10Tbl st_2938 (A0.setP 0 0) 1 T 4 d539_l4 = true := checkDesubChildren_cons_of d546_ok d539_l5_ok
private def d547_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d547_tl_ok : checkDesubChildren certSigmaS10Tbl st_2938 ((A0.setP 0 0).setS 1 3) 2 F 1 d547_tl = true := rfl
private def d548_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 965 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3702 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d548_tl_ok : checkDesubChildren certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d548_tl = true := rfl
private def d549 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 3701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d549_ok : checkDesubTree certSigmaS10Tbl st_2938 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d549 = true := rfl
private def d548_l3 : List DesubTree := d549 :: d548_tl
private theorem d548_l3_ok : checkDesubChildren certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d548_l3 = true := checkDesubChildren_cons_of d549_ok d548_tl_ok
private def d550 : DesubTree := (DL 0)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl st_2938 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d550 = true := rfl
private def d548_l2 : List DesubTree := d550 :: d548_l3
private theorem d548_l2_ok : checkDesubChildren certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d548_l2 = true := checkDesubChildren_cons_of d550_ok d548_l3_ok
private def d551 : DesubTree := (DL 0)
private theorem d551_ok : checkDesubTree certSigmaS10Tbl st_2938 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d551 = true := rfl
private def d548_l1 : List DesubTree := d551 :: d548_l2
private theorem d548_l1_ok : checkDesubChildren certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d548_l1 = true := checkDesubChildren_cons_of d551_ok d548_l2_ok
private def d552 : DesubTree := (DL 0)
private theorem d552_ok : checkDesubTree certSigmaS10Tbl st_2938 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d552 = true := rfl
private def d548_l0 : List DesubTree := d552 :: d548_l1
private theorem d548_l0_ok : checkDesubChildren certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d548_l0 = true := checkDesubChildren_cons_of d552_ok d548_l1_ok
private def d548 : DesubTree := BS 0 d548_l0
private theorem d548_ok : checkDesubTree certSigmaS10Tbl st_2938 (((A0.setP 0 0).setS 1 3).setP 2 0) d548 = true := checkDesubTree_branchS_of rfl d548_l0_ok
private def d547_l0 : List DesubTree := d548 :: d547_tl
private theorem d547_l0_ok : checkDesubChildren certSigmaS10Tbl st_2938 ((A0.setP 0 0).setS 1 3) 2 F 0 d547_l0 = true := checkDesubChildren_cons_of d548_ok d547_tl_ok
private def d547 : DesubTree := BP 2 d547_l0
private theorem d547_ok : checkDesubTree certSigmaS10Tbl st_2938 ((A0.setP 0 0).setS 1 3) d547 = true := checkDesubTree_branchP_of rfl d547_l0_ok
private def d539_l3 : List DesubTree := d547 :: d539_l4
private theorem d539_l3_ok : checkDesubChildren certSigmaS10Tbl st_2938 (A0.setP 0 0) 1 T 3 d539_l3 = true := checkDesubChildren_cons_of d547_ok d539_l4_ok
private def d553 : DesubTree := (DG 2 0)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl st_2938 ((A0.setP 0 0).setS 1 2) d553 = true := rfl
private def d539_l2 : List DesubTree := d553 :: d539_l3
private theorem d539_l2_ok : checkDesubChildren certSigmaS10Tbl st_2938 (A0.setP 0 0) 1 T 2 d539_l2 = true := checkDesubChildren_cons_of d553_ok d539_l3_ok
private def d554 : DesubTree := (DG 2 0)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl st_2938 ((A0.setP 0 0).setS 1 1) d554 = true := rfl
private def d539_l1 : List DesubTree := d554 :: d539_l2
private theorem d539_l1_ok : checkDesubChildren certSigmaS10Tbl st_2938 (A0.setP 0 0) 1 T 1 d539_l1 = true := checkDesubChildren_cons_of d554_ok d539_l2_ok
private def d555 : DesubTree := (DG 2 0)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl st_2938 ((A0.setP 0 0).setS 1 0) d555 = true := rfl
private def d539_l0 : List DesubTree := d555 :: d539_l1
private theorem d539_l0_ok : checkDesubChildren certSigmaS10Tbl st_2938 (A0.setP 0 0) 1 T 0 d539_l0 = true := checkDesubChildren_cons_of d555_ok d539_l1_ok
private def d539 : DesubTree := BS 1 d539_l0
private theorem d539_ok : checkDesubTree certSigmaS10Tbl st_2938 (A0.setP 0 0) d539 = true := checkDesubTree_branchS_of rfl d539_l0_ok
private def d538_l0 : List DesubTree := d539 :: d538_tl
private theorem d538_l0_ok : checkDesubChildren certSigmaS10Tbl st_2938 A0 0 F 0 d538_l0 = true := checkDesubChildren_cons_of d539_ok d538_tl_ok
private def d538 : DesubTree := BP 0 d538_l0
private theorem d538_ok : checkDesubTree certSigmaS10Tbl st_2938 A0 d538 = true := checkDesubTree_branchP_of rfl d538_l0_ok
private theorem st_2938_ok : ∃ st mv, certSigmaS10Tbl.get 2938 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2938) (mv := MD d538) rfl (checkSigmaMove_desub_of rfl d538_ok)

private def st_2939 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d556_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d556_tl_ok : checkDesubChildren certSigmaS10Tbl st_2939 A0 0 F 1 d556_tl = true := rfl
private def d557_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3704 1 0 0 0 [5,6,7,8,1,0,4,3,2])),(DG 4 0),(DN (SW 3705 0 1 0 0 [1,0,3,2,4,6,5,8,7])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d557_tl_ok : checkDesubChildren certSigmaS10Tbl st_2939 (A0.setP 0 0) 0 T 4 d557_tl = true := rfl
private def d558 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1339 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3703 0 1 0 0 [0,1,2,3,4,6,5,8,7])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d558_ok : checkDesubTree certSigmaS10Tbl st_2939 ((A0.setP 0 0).setS 0 3) d558 = true := rfl
private def d557_l3 : List DesubTree := d558 :: d557_tl
private theorem d557_l3_ok : checkDesubChildren certSigmaS10Tbl st_2939 (A0.setP 0 0) 0 T 3 d557_l3 = true := checkDesubChildren_cons_of d558_ok d557_tl_ok
private def d559 : DesubTree := (DL 0)
private theorem d559_ok : checkDesubTree certSigmaS10Tbl st_2939 ((A0.setP 0 0).setS 0 2) d559 = true := rfl
private def d557_l2 : List DesubTree := d559 :: d557_l3
private theorem d557_l2_ok : checkDesubChildren certSigmaS10Tbl st_2939 (A0.setP 0 0) 0 T 2 d557_l2 = true := checkDesubChildren_cons_of d559_ok d557_l3_ok
private def d560 : DesubTree := (DL 0)
private theorem d560_ok : checkDesubTree certSigmaS10Tbl st_2939 ((A0.setP 0 0).setS 0 1) d560 = true := rfl
private def d557_l1 : List DesubTree := d560 :: d557_l2
private theorem d557_l1_ok : checkDesubChildren certSigmaS10Tbl st_2939 (A0.setP 0 0) 0 T 1 d557_l1 = true := checkDesubChildren_cons_of d560_ok d557_l2_ok
private def d561 : DesubTree := (DL 0)
private theorem d561_ok : checkDesubTree certSigmaS10Tbl st_2939 ((A0.setP 0 0).setS 0 0) d561 = true := rfl
private def d557_l0 : List DesubTree := d561 :: d557_l1
private theorem d557_l0_ok : checkDesubChildren certSigmaS10Tbl st_2939 (A0.setP 0 0) 0 T 0 d557_l0 = true := checkDesubChildren_cons_of d561_ok d557_l1_ok
private def d557 : DesubTree := BS 0 d557_l0
private theorem d557_ok : checkDesubTree certSigmaS10Tbl st_2939 (A0.setP 0 0) d557 = true := checkDesubTree_branchS_of rfl d557_l0_ok
private def d556_l0 : List DesubTree := d557 :: d556_tl
private theorem d556_l0_ok : checkDesubChildren certSigmaS10Tbl st_2939 A0 0 F 0 d556_l0 = true := checkDesubChildren_cons_of d557_ok d556_tl_ok
private def d556 : DesubTree := BP 0 d556_l0
private theorem d556_ok : checkDesubTree certSigmaS10Tbl st_2939 A0 d556 = true := checkDesubTree_branchP_of rfl d556_l0_ok
private theorem st_2939_ok : ∃ st mv, certSigmaS10Tbl.get 2939 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2939) (mv := MD d556) rfl (checkSigmaMove_desub_of rfl d556_ok)

private def st_2940 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d562_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d562_tl_ok : checkDesubChildren certSigmaS10Tbl st_2940 A0 0 F 1 d562_tl = true := rfl
private def d563_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3711 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1329 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d563_tl_ok : checkDesubChildren certSigmaS10Tbl st_2940 (A0.setP 0 0) 1 T 4 d563_tl = true := rfl
private def d564 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3710 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3712 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d564_ok : checkDesubTree certSigmaS10Tbl st_2940 ((A0.setP 0 0).setS 1 3) d564 = true := rfl
private def d563_l3 : List DesubTree := d564 :: d563_tl
private theorem d563_l3_ok : checkDesubChildren certSigmaS10Tbl st_2940 (A0.setP 0 0) 1 T 3 d563_l3 = true := checkDesubChildren_cons_of d564_ok d563_tl_ok
private def d565 : DesubTree := (DG 3 0)
private theorem d565_ok : checkDesubTree certSigmaS10Tbl st_2940 ((A0.setP 0 0).setS 1 2) d565 = true := rfl
private def d563_l2 : List DesubTree := d565 :: d563_l3
private theorem d563_l2_ok : checkDesubChildren certSigmaS10Tbl st_2940 (A0.setP 0 0) 1 T 2 d563_l2 = true := checkDesubChildren_cons_of d565_ok d563_l3_ok
private def d566 : DesubTree := (DG 3 0)
private theorem d566_ok : checkDesubTree certSigmaS10Tbl st_2940 ((A0.setP 0 0).setS 1 1) d566 = true := rfl
private def d563_l1 : List DesubTree := d566 :: d563_l2
private theorem d563_l1_ok : checkDesubChildren certSigmaS10Tbl st_2940 (A0.setP 0 0) 1 T 1 d563_l1 = true := checkDesubChildren_cons_of d566_ok d563_l2_ok
private def d567 : DesubTree := (DG 3 0)
private theorem d567_ok : checkDesubTree certSigmaS10Tbl st_2940 ((A0.setP 0 0).setS 1 0) d567 = true := rfl
private def d563_l0 : List DesubTree := d567 :: d563_l1
private theorem d563_l0_ok : checkDesubChildren certSigmaS10Tbl st_2940 (A0.setP 0 0) 1 T 0 d563_l0 = true := checkDesubChildren_cons_of d567_ok d563_l1_ok
private def d563 : DesubTree := BS 1 d563_l0
private theorem d563_ok : checkDesubTree certSigmaS10Tbl st_2940 (A0.setP 0 0) d563 = true := checkDesubTree_branchS_of rfl d563_l0_ok
private def d562_l0 : List DesubTree := d563 :: d562_tl
private theorem d562_l0_ok : checkDesubChildren certSigmaS10Tbl st_2940 A0 0 F 0 d562_l0 = true := checkDesubChildren_cons_of d563_ok d562_tl_ok
private def d562 : DesubTree := BP 0 d562_l0
private theorem d562_ok : checkDesubTree certSigmaS10Tbl st_2940 A0 d562 = true := checkDesubTree_branchP_of rfl d562_l0_ok
private theorem st_2940_ok : ∃ st mv, certSigmaS10Tbl.get 2940 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2940) (mv := MD d562) rfl (checkSigmaMove_desub_of rfl d562_ok)

private def sl15 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3713 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3714 0 0 0 0 [1,0,2,4,3])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 2941 sl15 = true := rfl

private def st_2942 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def d568_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d568_tl_ok : checkDesubChildren certSigmaS10Tbl st_2942 A0 0 F 1 d568_tl = true := rfl
private def d569_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3709 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d569_tl_ok : checkDesubChildren certSigmaS10Tbl st_2942 (A0.setP 0 0) 1 T 4 d569_tl = true := rfl
private def d570 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3708 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d570_ok : checkDesubTree certSigmaS10Tbl st_2942 ((A0.setP 0 0).setS 1 3) d570 = true := rfl
private def d569_l3 : List DesubTree := d570 :: d569_tl
private theorem d569_l3_ok : checkDesubChildren certSigmaS10Tbl st_2942 (A0.setP 0 0) 1 T 3 d569_l3 = true := checkDesubChildren_cons_of d570_ok d569_tl_ok
private def d571 : DesubTree := (DG 3 0)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl st_2942 ((A0.setP 0 0).setS 1 2) d571 = true := rfl
private def d569_l2 : List DesubTree := d571 :: d569_l3
private theorem d569_l2_ok : checkDesubChildren certSigmaS10Tbl st_2942 (A0.setP 0 0) 1 T 2 d569_l2 = true := checkDesubChildren_cons_of d571_ok d569_l3_ok
private def d572 : DesubTree := (DG 3 0)
private theorem d572_ok : checkDesubTree certSigmaS10Tbl st_2942 ((A0.setP 0 0).setS 1 1) d572 = true := rfl
private def d569_l1 : List DesubTree := d572 :: d569_l2
private theorem d569_l1_ok : checkDesubChildren certSigmaS10Tbl st_2942 (A0.setP 0 0) 1 T 1 d569_l1 = true := checkDesubChildren_cons_of d572_ok d569_l2_ok
private def d573 : DesubTree := (DG 3 0)
private theorem d573_ok : checkDesubTree certSigmaS10Tbl st_2942 ((A0.setP 0 0).setS 1 0) d573 = true := rfl
private def d569_l0 : List DesubTree := d573 :: d569_l1
private theorem d569_l0_ok : checkDesubChildren certSigmaS10Tbl st_2942 (A0.setP 0 0) 1 T 0 d569_l0 = true := checkDesubChildren_cons_of d573_ok d569_l1_ok
private def d569 : DesubTree := BS 1 d569_l0
private theorem d569_ok : checkDesubTree certSigmaS10Tbl st_2942 (A0.setP 0 0) d569 = true := checkDesubTree_branchS_of rfl d569_l0_ok
private def d568_l0 : List DesubTree := d569 :: d568_tl
private theorem d568_l0_ok : checkDesubChildren certSigmaS10Tbl st_2942 A0 0 F 0 d568_l0 = true := checkDesubChildren_cons_of d569_ok d568_tl_ok
private def d568 : DesubTree := BP 0 d568_l0
private theorem d568_ok : checkDesubTree certSigmaS10Tbl st_2942 A0 d568 = true := checkDesubTree_branchP_of rfl d568_l0_ok
private theorem st_2942_ok : ∃ st mv, certSigmaS10Tbl.get 2942 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2942) (mv := MD d568) rfl (checkSigmaMove_desub_of rfl d568_ok)

private def st_2943 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d574_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d574_tl_ok : checkDesubChildren certSigmaS10Tbl st_2943 A0 0 T 6 d574_tl = true := rfl
private def d575_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d575_tl_ok : checkDesubChildren certSigmaS10Tbl st_2943 (A0.setS 0 5) 1 F 1 d575_tl = true := rfl
private def d576_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DL 7),(DG 6 0),(BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(BP 2 [(DN (SW 3717 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d576_tl_ok : checkDesubChildren certSigmaS10Tbl st_2943 ((A0.setS 0 5).setP 1 0) 2 T 0 d576_tl = true := rfl
private def d576 : DesubTree := BS 2 d576_tl
private theorem d576_ok : checkDesubTree certSigmaS10Tbl st_2943 ((A0.setS 0 5).setP 1 0) d576 = true := checkDesubTree_branchS_of rfl d576_tl_ok
private def d575_l0 : List DesubTree := d576 :: d575_tl
private theorem d575_l0_ok : checkDesubChildren certSigmaS10Tbl st_2943 (A0.setS 0 5) 1 F 0 d575_l0 = true := checkDesubChildren_cons_of d576_ok d575_tl_ok
private def d575 : DesubTree := BP 1 d575_l0
private theorem d575_ok : checkDesubTree certSigmaS10Tbl st_2943 (A0.setS 0 5) d575 = true := checkDesubTree_branchP_of rfl d575_l0_ok
private def d574_l5 : List DesubTree := d575 :: d574_tl
private theorem d574_l5_ok : checkDesubChildren certSigmaS10Tbl st_2943 A0 0 T 5 d574_l5 = true := checkDesubChildren_cons_of d575_ok d574_tl_ok
private def d577 : DesubTree := (DL 0)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl st_2943 (A0.setS 0 4) d577 = true := rfl
private def d574_l4 : List DesubTree := d577 :: d574_l5
private theorem d574_l4_ok : checkDesubChildren certSigmaS10Tbl st_2943 A0 0 T 4 d574_l4 = true := checkDesubChildren_cons_of d577_ok d574_l5_ok
private def d578 : DesubTree := (DL 0)
private theorem d578_ok : checkDesubTree certSigmaS10Tbl st_2943 (A0.setS 0 3) d578 = true := rfl
private def d574_l3 : List DesubTree := d578 :: d574_l4
private theorem d574_l3_ok : checkDesubChildren certSigmaS10Tbl st_2943 A0 0 T 3 d574_l3 = true := checkDesubChildren_cons_of d578_ok d574_l4_ok
private def d579 : DesubTree := (DL 0)
private theorem d579_ok : checkDesubTree certSigmaS10Tbl st_2943 (A0.setS 0 2) d579 = true := rfl
private def d574_l2 : List DesubTree := d579 :: d574_l3
private theorem d574_l2_ok : checkDesubChildren certSigmaS10Tbl st_2943 A0 0 T 2 d574_l2 = true := checkDesubChildren_cons_of d579_ok d574_l3_ok
private def d580 : DesubTree := (DL 0)
private theorem d580_ok : checkDesubTree certSigmaS10Tbl st_2943 (A0.setS 0 1) d580 = true := rfl
private def d574_l1 : List DesubTree := d580 :: d574_l2
private theorem d574_l1_ok : checkDesubChildren certSigmaS10Tbl st_2943 A0 0 T 1 d574_l1 = true := checkDesubChildren_cons_of d580_ok d574_l2_ok
private def d581 : DesubTree := (DL 0)
private theorem d581_ok : checkDesubTree certSigmaS10Tbl st_2943 (A0.setS 0 0) d581 = true := rfl
private def d574_l0 : List DesubTree := d581 :: d574_l1
private theorem d574_l0_ok : checkDesubChildren certSigmaS10Tbl st_2943 A0 0 T 0 d574_l0 = true := checkDesubChildren_cons_of d581_ok d574_l1_ok
private def d574 : DesubTree := BS 0 d574_l0
private theorem d574_ok : checkDesubTree certSigmaS10Tbl st_2943 A0 d574 = true := checkDesubTree_branchS_of rfl d574_l0_ok
private theorem st_2943_ok : ∃ st mv, certSigmaS10Tbl.get 2943 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2943) (mv := MD d574) rfl (checkSigmaMove_desub_of rfl d574_ok)

private def st_2944 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d582_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DN (SW 3718 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d582_tl_ok : checkDesubChildren certSigmaS10Tbl st_2944 A0 0 T 0 d582_tl = true := rfl
private def d582 : DesubTree := BS 0 d582_tl
private theorem d582_ok : checkDesubTree certSigmaS10Tbl st_2944 A0 d582 = true := checkDesubTree_branchS_of rfl d582_tl_ok
private theorem st_2944_ok : ∃ st mv, certSigmaS10Tbl.get 2944 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2944) (mv := MD d582) rfl (checkSigmaMove_desub_of rfl d582_ok)

private def st_2945 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def d583_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DN (SW 3719 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d583_tl_ok : checkDesubChildren certSigmaS10Tbl st_2945 A0 0 T 0 d583_tl = true := rfl
private def d583 : DesubTree := BS 0 d583_tl
private theorem d583_ok : checkDesubTree certSigmaS10Tbl st_2945 A0 d583 = true := checkDesubTree_branchS_of rfl d583_tl_ok
private theorem st_2945_ok : ∃ st mv, certSigmaS10Tbl.get 2945 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2945) (mv := MD d583) rfl (checkSigmaMove_desub_of rfl d583_ok)

private def st_2946 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 15)
private def d584_tl : List DesubTree := [(BP 1 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(BP 1 [(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DL 8),(DL 8),(DL 8)]
private theorem d584_tl_ok : checkDesubChildren certSigmaS10Tbl st_2946 A0 3 T 6 d584_tl = true := rfl
private def d585 : DesubTree := (DL 8)
private theorem d585_ok : checkDesubTree certSigmaS10Tbl st_2946 (A0.setS 3 5) d585 = true := rfl
private def d584_l5 : List DesubTree := d585 :: d584_tl
private theorem d584_l5_ok : checkDesubChildren certSigmaS10Tbl st_2946 A0 3 T 5 d584_l5 = true := checkDesubChildren_cons_of d585_ok d584_tl_ok
private def d586 : DesubTree := (BP 1 [(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])
private theorem d586_ok : checkDesubTree certSigmaS10Tbl st_2946 (A0.setS 3 4) d586 = true := rfl
private def d584_l4 : List DesubTree := d586 :: d584_l5
private theorem d584_l4_ok : checkDesubChildren certSigmaS10Tbl st_2946 A0 3 T 4 d584_l4 = true := checkDesubChildren_cons_of d586_ok d584_l5_ok
private def d587 : DesubTree := (DL 8)
private theorem d587_ok : checkDesubTree certSigmaS10Tbl st_2946 (A0.setS 3 3) d587 = true := rfl
private def d584_l3 : List DesubTree := d587 :: d584_l4
private theorem d584_l3_ok : checkDesubChildren certSigmaS10Tbl st_2946 A0 3 T 3 d584_l3 = true := checkDesubChildren_cons_of d587_ok d584_l4_ok
private def d588 : DesubTree := (DL 8)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl st_2946 (A0.setS 3 2) d588 = true := rfl
private def d584_l2 : List DesubTree := d588 :: d584_l3
private theorem d584_l2_ok : checkDesubChildren certSigmaS10Tbl st_2946 A0 3 T 2 d584_l2 = true := checkDesubChildren_cons_of d588_ok d584_l3_ok
private def d589_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d589_tl_ok : checkDesubChildren certSigmaS10Tbl st_2946 (A0.setS 3 1) 1 F 4 d589_tl = true := rfl
private def d590_tl : List DesubTree := [(DG 0 1)]
private theorem d590_tl_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 10 d590_tl = true := rfl
private def d591_tl : List DesubTree := [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]
private theorem d591_tl_ok : checkDesubChildren certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 9) 2 F 4 d591_tl = true := rfl
private def d592_tl : List DesubTree := [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 1)]
private theorem d592_tl_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((((A0.setS 3 1).setP 1 3).setS 0 9).setP 2 3) 1 T 0 d592_tl = true := rfl
private def d592 : DesubTree := BS 1 d592_tl
private theorem d592_ok : checkDesubTree certSigmaS10Tbl st_2946 ((((A0.setS 3 1).setP 1 3).setS 0 9).setP 2 3) d592 = true := checkDesubTree_branchS_of rfl d592_tl_ok
private def d591_l3 : List DesubTree := d592 :: d591_tl
private theorem d591_l3_ok : checkDesubChildren certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 9) 2 F 3 d591_l3 = true := checkDesubChildren_cons_of d592_ok d591_tl_ok
private def d593 : DesubTree := (DG 1 1)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl st_2946 ((((A0.setS 3 1).setP 1 3).setS 0 9).setP 2 2) d593 = true := rfl
private def d591_l2 : List DesubTree := d593 :: d591_l3
private theorem d591_l2_ok : checkDesubChildren certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 9) 2 F 2 d591_l2 = true := checkDesubChildren_cons_of d593_ok d591_l3_ok
private def d594 : DesubTree := (DG 1 1)
private theorem d594_ok : checkDesubTree certSigmaS10Tbl st_2946 ((((A0.setS 3 1).setP 1 3).setS 0 9).setP 2 1) d594 = true := rfl
private def d591_l1 : List DesubTree := d594 :: d591_l2
private theorem d591_l1_ok : checkDesubChildren certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 9) 2 F 1 d591_l1 = true := checkDesubChildren_cons_of d594_ok d591_l2_ok
private def d595 : DesubTree := (DG 1 1)
private theorem d595_ok : checkDesubTree certSigmaS10Tbl st_2946 ((((A0.setS 3 1).setP 1 3).setS 0 9).setP 2 0) d595 = true := rfl
private def d591_l0 : List DesubTree := d595 :: d591_l1
private theorem d591_l0_ok : checkDesubChildren certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 9) 2 F 0 d591_l0 = true := checkDesubChildren_cons_of d595_ok d591_l1_ok
private def d591 : DesubTree := BP 2 d591_l0
private theorem d591_ok : checkDesubTree certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 9) d591 = true := checkDesubTree_branchP_of rfl d591_l0_ok
private def d590_l9 : List DesubTree := d591 :: d590_tl
private theorem d590_l9_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 9 d590_l9 = true := checkDesubChildren_cons_of d591_ok d590_tl_ok
private def d596 : DesubTree := (DG 0 1)
private theorem d596_ok : checkDesubTree certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 8) d596 = true := rfl
private def d590_l8 : List DesubTree := d596 :: d590_l9
private theorem d590_l8_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 8 d590_l8 = true := checkDesubChildren_cons_of d596_ok d590_l9_ok
private def d597 : DesubTree := (DL 0)
private theorem d597_ok : checkDesubTree certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 7) d597 = true := rfl
private def d590_l7 : List DesubTree := d597 :: d590_l8
private theorem d590_l7_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 7 d590_l7 = true := checkDesubChildren_cons_of d597_ok d590_l8_ok
private def d598 : DesubTree := (DG 0 1)
private theorem d598_ok : checkDesubTree certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 6) d598 = true := rfl
private def d590_l6 : List DesubTree := d598 :: d590_l7
private theorem d590_l6_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 6 d590_l6 = true := checkDesubChildren_cons_of d598_ok d590_l7_ok
private def d599 : DesubTree := (DG 0 1)
private theorem d599_ok : checkDesubTree certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 5) d599 = true := rfl
private def d590_l5 : List DesubTree := d599 :: d590_l6
private theorem d590_l5_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 5 d590_l5 = true := checkDesubChildren_cons_of d599_ok d590_l6_ok
private def d600 : DesubTree := (DL 0)
private theorem d600_ok : checkDesubTree certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 4) d600 = true := rfl
private def d590_l4 : List DesubTree := d600 :: d590_l5
private theorem d590_l4_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 4 d590_l4 = true := checkDesubChildren_cons_of d600_ok d590_l5_ok
private def d601 : DesubTree := (DG 0 1)
private theorem d601_ok : checkDesubTree certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 3) d601 = true := rfl
private def d590_l3 : List DesubTree := d601 :: d590_l4
private theorem d590_l3_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 3 d590_l3 = true := checkDesubChildren_cons_of d601_ok d590_l4_ok
private def d602 : DesubTree := (DG 0 1)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 2) d602 = true := rfl
private def d590_l2 : List DesubTree := d602 :: d590_l3
private theorem d590_l2_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 2 d590_l2 = true := checkDesubChildren_cons_of d602_ok d590_l3_ok
private def d603 : DesubTree := (DL 0)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 1) d603 = true := rfl
private def d590_l1 : List DesubTree := d603 :: d590_l2
private theorem d590_l1_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 1 d590_l1 = true := checkDesubChildren_cons_of d603_ok d590_l2_ok
private def d604 : DesubTree := (DL 0)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl st_2946 (((A0.setS 3 1).setP 1 3).setS 0 0) d604 = true := rfl
private def d590_l0 : List DesubTree := d604 :: d590_l1
private theorem d590_l0_ok : checkDesubChildren certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) 0 T 0 d590_l0 = true := checkDesubChildren_cons_of d604_ok d590_l1_ok
private def d590 : DesubTree := BS 0 d590_l0
private theorem d590_ok : checkDesubTree certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 3) d590 = true := checkDesubTree_branchS_of rfl d590_l0_ok
private def d589_l3 : List DesubTree := d590 :: d589_tl
private theorem d589_l3_ok : checkDesubChildren certSigmaS10Tbl st_2946 (A0.setS 3 1) 1 F 3 d589_l3 = true := checkDesubChildren_cons_of d590_ok d589_tl_ok
private def d605 : DesubTree := (DG 5 0)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 2) d605 = true := rfl
private def d589_l2 : List DesubTree := d605 :: d589_l3
private theorem d589_l2_ok : checkDesubChildren certSigmaS10Tbl st_2946 (A0.setS 3 1) 1 F 2 d589_l2 = true := checkDesubChildren_cons_of d605_ok d589_l3_ok
private def d606 : DesubTree := (DG 5 0)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 1) d606 = true := rfl
private def d589_l1 : List DesubTree := d606 :: d589_l2
private theorem d589_l1_ok : checkDesubChildren certSigmaS10Tbl st_2946 (A0.setS 3 1) 1 F 1 d589_l1 = true := checkDesubChildren_cons_of d606_ok d589_l2_ok
private def d607 : DesubTree := (DG 5 0)
private theorem d607_ok : checkDesubTree certSigmaS10Tbl st_2946 ((A0.setS 3 1).setP 1 0) d607 = true := rfl
private def d589_l0 : List DesubTree := d607 :: d589_l1
private theorem d589_l0_ok : checkDesubChildren certSigmaS10Tbl st_2946 (A0.setS 3 1) 1 F 0 d589_l0 = true := checkDesubChildren_cons_of d607_ok d589_l1_ok
private def d589 : DesubTree := BP 1 d589_l0
private theorem d589_ok : checkDesubTree certSigmaS10Tbl st_2946 (A0.setS 3 1) d589 = true := checkDesubTree_branchP_of rfl d589_l0_ok
private def d584_l1 : List DesubTree := d589 :: d584_l2
private theorem d584_l1_ok : checkDesubChildren certSigmaS10Tbl st_2946 A0 3 T 1 d584_l1 = true := checkDesubChildren_cons_of d589_ok d584_l2_ok
private def d608 : DesubTree := (BP 1 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d608_ok : checkDesubTree certSigmaS10Tbl st_2946 (A0.setS 3 0) d608 = true := rfl
private def d584_l0 : List DesubTree := d608 :: d584_l1
private theorem d584_l0_ok : checkDesubChildren certSigmaS10Tbl st_2946 A0 3 T 0 d584_l0 = true := checkDesubChildren_cons_of d608_ok d584_l1_ok
private def d584 : DesubTree := BS 3 d584_l0
private theorem d584_ok : checkDesubTree certSigmaS10Tbl st_2946 A0 d584 = true := checkDesubTree_branchS_of rfl d584_l0_ok
private theorem st_2946_ok : ∃ st mv, certSigmaS10Tbl.get 2946 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2946) (mv := MD d584) rfl (checkSigmaMove_desub_of rfl d584_ok)

private def st_2947 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d609_tl : List DesubTree := [(DL 0)]
private theorem d609_tl_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 10 d609_tl = true := rfl
private def d610_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d610_tl_ok : checkDesubChildren certSigmaS10Tbl st_2947 (A0.setS 0 9) 2 F 4 d610_tl = true := rfl
private def d611_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d611_tl_ok : checkDesubChildren certSigmaS10Tbl st_2947 ((A0.setS 0 9).setP 2 3) 1 T 0 d611_tl = true := rfl
private def d611 : DesubTree := BS 1 d611_tl
private theorem d611_ok : checkDesubTree certSigmaS10Tbl st_2947 ((A0.setS 0 9).setP 2 3) d611 = true := checkDesubTree_branchS_of rfl d611_tl_ok
private def d610_l3 : List DesubTree := d611 :: d610_tl
private theorem d610_l3_ok : checkDesubChildren certSigmaS10Tbl st_2947 (A0.setS 0 9) 2 F 3 d610_l3 = true := checkDesubChildren_cons_of d611_ok d610_tl_ok
private def d612 : DesubTree := (DG 3 1)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl st_2947 ((A0.setS 0 9).setP 2 2) d612 = true := rfl
private def d610_l2 : List DesubTree := d612 :: d610_l3
private theorem d610_l2_ok : checkDesubChildren certSigmaS10Tbl st_2947 (A0.setS 0 9) 2 F 2 d610_l2 = true := checkDesubChildren_cons_of d612_ok d610_l3_ok
private def d613 : DesubTree := (DG 3 1)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl st_2947 ((A0.setS 0 9).setP 2 1) d613 = true := rfl
private def d610_l1 : List DesubTree := d613 :: d610_l2
private theorem d610_l1_ok : checkDesubChildren certSigmaS10Tbl st_2947 (A0.setS 0 9) 2 F 1 d610_l1 = true := checkDesubChildren_cons_of d613_ok d610_l2_ok
private def d614 : DesubTree := (DG 3 1)
private theorem d614_ok : checkDesubTree certSigmaS10Tbl st_2947 ((A0.setS 0 9).setP 2 0) d614 = true := rfl
private def d610_l0 : List DesubTree := d614 :: d610_l1
private theorem d610_l0_ok : checkDesubChildren certSigmaS10Tbl st_2947 (A0.setS 0 9) 2 F 0 d610_l0 = true := checkDesubChildren_cons_of d614_ok d610_l1_ok
private def d610 : DesubTree := BP 2 d610_l0
private theorem d610_ok : checkDesubTree certSigmaS10Tbl st_2947 (A0.setS 0 9) d610 = true := checkDesubTree_branchP_of rfl d610_l0_ok
private def d609_l9 : List DesubTree := d610 :: d609_tl
private theorem d609_l9_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 9 d609_l9 = true := checkDesubChildren_cons_of d610_ok d609_tl_ok
private def d615 : DesubTree := (DL 0)
private theorem d615_ok : checkDesubTree certSigmaS10Tbl st_2947 (A0.setS 0 8) d615 = true := rfl
private def d609_l8 : List DesubTree := d615 :: d609_l9
private theorem d609_l8_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 8 d609_l8 = true := checkDesubChildren_cons_of d615_ok d609_l9_ok
private def d616 : DesubTree := (DL 0)
private theorem d616_ok : checkDesubTree certSigmaS10Tbl st_2947 (A0.setS 0 7) d616 = true := rfl
private def d609_l7 : List DesubTree := d616 :: d609_l8
private theorem d609_l7_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 7 d609_l7 = true := checkDesubChildren_cons_of d616_ok d609_l8_ok
private def d617 : DesubTree := (DL 0)
private theorem d617_ok : checkDesubTree certSigmaS10Tbl st_2947 (A0.setS 0 6) d617 = true := rfl
private def d609_l6 : List DesubTree := d617 :: d609_l7
private theorem d609_l6_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 6 d609_l6 = true := checkDesubChildren_cons_of d617_ok d609_l7_ok
private def d618 : DesubTree := (DL 0)
private theorem d618_ok : checkDesubTree certSigmaS10Tbl st_2947 (A0.setS 0 5) d618 = true := rfl
private def d609_l5 : List DesubTree := d618 :: d609_l6
private theorem d609_l5_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 5 d609_l5 = true := checkDesubChildren_cons_of d618_ok d609_l6_ok
private def d619 : DesubTree := (DL 0)
private theorem d619_ok : checkDesubTree certSigmaS10Tbl st_2947 (A0.setS 0 4) d619 = true := rfl
private def d609_l4 : List DesubTree := d619 :: d609_l5
private theorem d609_l4_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 4 d609_l4 = true := checkDesubChildren_cons_of d619_ok d609_l5_ok
private def d620 : DesubTree := (DL 0)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl st_2947 (A0.setS 0 3) d620 = true := rfl
private def d609_l3 : List DesubTree := d620 :: d609_l4
private theorem d609_l3_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 3 d609_l3 = true := checkDesubChildren_cons_of d620_ok d609_l4_ok
private def d621 : DesubTree := (DL 0)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl st_2947 (A0.setS 0 2) d621 = true := rfl
private def d609_l2 : List DesubTree := d621 :: d609_l3
private theorem d609_l2_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 2 d609_l2 = true := checkDesubChildren_cons_of d621_ok d609_l3_ok
private def d622 : DesubTree := (DL 0)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl st_2947 (A0.setS 0 1) d622 = true := rfl
private def d609_l1 : List DesubTree := d622 :: d609_l2
private theorem d609_l1_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 1 d609_l1 = true := checkDesubChildren_cons_of d622_ok d609_l2_ok
private def d623 : DesubTree := (DL 0)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl st_2947 (A0.setS 0 0) d623 = true := rfl
private def d609_l0 : List DesubTree := d623 :: d609_l1
private theorem d609_l0_ok : checkDesubChildren certSigmaS10Tbl st_2947 A0 0 T 0 d609_l0 = true := checkDesubChildren_cons_of d623_ok d609_l1_ok
private def d609 : DesubTree := BS 0 d609_l0
private theorem d609_ok : checkDesubTree certSigmaS10Tbl st_2947 A0 d609 = true := checkDesubTree_branchS_of rfl d609_l0_ok
private theorem st_2947_ok : ∃ st mv, certSigmaS10Tbl.get 2947 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2947) (mv := MD d609) rfl (checkSigmaMove_desub_of rfl d609_ok)

private def st_2948 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 7)
private def d624_tl : List DesubTree := [(DL 0)]
private theorem d624_tl_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 10 d624_tl = true := rfl
private def d625_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d625_tl_ok : checkDesubChildren certSigmaS10Tbl st_2948 (A0.setS 0 9) 2 F 4 d625_tl = true := rfl
private def d626_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3641 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d626_tl_ok : checkDesubChildren certSigmaS10Tbl st_2948 ((A0.setS 0 9).setP 2 3) 1 T 0 d626_tl = true := rfl
private def d626 : DesubTree := BS 1 d626_tl
private theorem d626_ok : checkDesubTree certSigmaS10Tbl st_2948 ((A0.setS 0 9).setP 2 3) d626 = true := checkDesubTree_branchS_of rfl d626_tl_ok
private def d625_l3 : List DesubTree := d626 :: d625_tl
private theorem d625_l3_ok : checkDesubChildren certSigmaS10Tbl st_2948 (A0.setS 0 9) 2 F 3 d625_l3 = true := checkDesubChildren_cons_of d626_ok d625_tl_ok
private def d627 : DesubTree := (DG 3 1)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl st_2948 ((A0.setS 0 9).setP 2 2) d627 = true := rfl
private def d625_l2 : List DesubTree := d627 :: d625_l3
private theorem d625_l2_ok : checkDesubChildren certSigmaS10Tbl st_2948 (A0.setS 0 9) 2 F 2 d625_l2 = true := checkDesubChildren_cons_of d627_ok d625_l3_ok
private def d628 : DesubTree := (DG 3 1)
private theorem d628_ok : checkDesubTree certSigmaS10Tbl st_2948 ((A0.setS 0 9).setP 2 1) d628 = true := rfl
private def d625_l1 : List DesubTree := d628 :: d625_l2
private theorem d625_l1_ok : checkDesubChildren certSigmaS10Tbl st_2948 (A0.setS 0 9) 2 F 1 d625_l1 = true := checkDesubChildren_cons_of d628_ok d625_l2_ok
private def d629 : DesubTree := (DG 3 1)
private theorem d629_ok : checkDesubTree certSigmaS10Tbl st_2948 ((A0.setS 0 9).setP 2 0) d629 = true := rfl
private def d625_l0 : List DesubTree := d629 :: d625_l1
private theorem d625_l0_ok : checkDesubChildren certSigmaS10Tbl st_2948 (A0.setS 0 9) 2 F 0 d625_l0 = true := checkDesubChildren_cons_of d629_ok d625_l1_ok
private def d625 : DesubTree := BP 2 d625_l0
private theorem d625_ok : checkDesubTree certSigmaS10Tbl st_2948 (A0.setS 0 9) d625 = true := checkDesubTree_branchP_of rfl d625_l0_ok
private def d624_l9 : List DesubTree := d625 :: d624_tl
private theorem d624_l9_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 9 d624_l9 = true := checkDesubChildren_cons_of d625_ok d624_tl_ok
private def d630 : DesubTree := (DL 0)
private theorem d630_ok : checkDesubTree certSigmaS10Tbl st_2948 (A0.setS 0 8) d630 = true := rfl
private def d624_l8 : List DesubTree := d630 :: d624_l9
private theorem d624_l8_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 8 d624_l8 = true := checkDesubChildren_cons_of d630_ok d624_l9_ok
private def d631 : DesubTree := (DL 0)
private theorem d631_ok : checkDesubTree certSigmaS10Tbl st_2948 (A0.setS 0 7) d631 = true := rfl
private def d624_l7 : List DesubTree := d631 :: d624_l8
private theorem d624_l7_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 7 d624_l7 = true := checkDesubChildren_cons_of d631_ok d624_l8_ok
private def d632 : DesubTree := (DL 0)
private theorem d632_ok : checkDesubTree certSigmaS10Tbl st_2948 (A0.setS 0 6) d632 = true := rfl
private def d624_l6 : List DesubTree := d632 :: d624_l7
private theorem d624_l6_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 6 d624_l6 = true := checkDesubChildren_cons_of d632_ok d624_l7_ok
private def d633 : DesubTree := (DL 0)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl st_2948 (A0.setS 0 5) d633 = true := rfl
private def d624_l5 : List DesubTree := d633 :: d624_l6
private theorem d624_l5_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 5 d624_l5 = true := checkDesubChildren_cons_of d633_ok d624_l6_ok
private def d634 : DesubTree := (DL 0)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl st_2948 (A0.setS 0 4) d634 = true := rfl
private def d624_l4 : List DesubTree := d634 :: d624_l5
private theorem d624_l4_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 4 d624_l4 = true := checkDesubChildren_cons_of d634_ok d624_l5_ok
private def d635 : DesubTree := (DL 0)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl st_2948 (A0.setS 0 3) d635 = true := rfl
private def d624_l3 : List DesubTree := d635 :: d624_l4
private theorem d624_l3_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 3 d624_l3 = true := checkDesubChildren_cons_of d635_ok d624_l4_ok
private def d636 : DesubTree := (DL 0)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl st_2948 (A0.setS 0 2) d636 = true := rfl
private def d624_l2 : List DesubTree := d636 :: d624_l3
private theorem d624_l2_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 2 d624_l2 = true := checkDesubChildren_cons_of d636_ok d624_l3_ok
private def d637 : DesubTree := (DL 0)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl st_2948 (A0.setS 0 1) d637 = true := rfl
private def d624_l1 : List DesubTree := d637 :: d624_l2
private theorem d624_l1_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 1 d624_l1 = true := checkDesubChildren_cons_of d637_ok d624_l2_ok
private def d638 : DesubTree := (DL 0)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl st_2948 (A0.setS 0 0) d638 = true := rfl
private def d624_l0 : List DesubTree := d638 :: d624_l1
private theorem d624_l0_ok : checkDesubChildren certSigmaS10Tbl st_2948 A0 0 T 0 d624_l0 = true := checkDesubChildren_cons_of d638_ok d624_l1_ok
private def d624 : DesubTree := BS 0 d624_l0
private theorem d624_ok : checkDesubTree certSigmaS10Tbl st_2948 A0 d624 = true := checkDesubTree_branchS_of rfl d624_l0_ok
private theorem st_2948_ok : ∃ st mv, certSigmaS10Tbl.get 2948 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2948) (mv := MD d624) rfl (checkSigmaMove_desub_of rfl d624_ok)

private def st_2949 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d639_tl : List DesubTree := [(DL 0)]
private theorem d639_tl_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 10 d639_tl = true := rfl
private def d640_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d640_tl_ok : checkDesubChildren certSigmaS10Tbl st_2949 (A0.setS 0 9) 1 F 4 d640_tl = true := rfl
private def d641_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3624 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d641_tl_ok : checkDesubChildren certSigmaS10Tbl st_2949 ((A0.setS 0 9).setP 1 3) 2 T 0 d641_tl = true := rfl
private def d641 : DesubTree := BS 2 d641_tl
private theorem d641_ok : checkDesubTree certSigmaS10Tbl st_2949 ((A0.setS 0 9).setP 1 3) d641 = true := checkDesubTree_branchS_of rfl d641_tl_ok
private def d640_l3 : List DesubTree := d641 :: d640_tl
private theorem d640_l3_ok : checkDesubChildren certSigmaS10Tbl st_2949 (A0.setS 0 9) 1 F 3 d640_l3 = true := checkDesubChildren_cons_of d641_ok d640_tl_ok
private def d642 : DesubTree := (DG 2 1)
private theorem d642_ok : checkDesubTree certSigmaS10Tbl st_2949 ((A0.setS 0 9).setP 1 2) d642 = true := rfl
private def d640_l2 : List DesubTree := d642 :: d640_l3
private theorem d640_l2_ok : checkDesubChildren certSigmaS10Tbl st_2949 (A0.setS 0 9) 1 F 2 d640_l2 = true := checkDesubChildren_cons_of d642_ok d640_l3_ok
private def d643 : DesubTree := (DG 2 1)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl st_2949 ((A0.setS 0 9).setP 1 1) d643 = true := rfl
private def d640_l1 : List DesubTree := d643 :: d640_l2
private theorem d640_l1_ok : checkDesubChildren certSigmaS10Tbl st_2949 (A0.setS 0 9) 1 F 1 d640_l1 = true := checkDesubChildren_cons_of d643_ok d640_l2_ok
private def d644 : DesubTree := (DG 2 1)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl st_2949 ((A0.setS 0 9).setP 1 0) d644 = true := rfl
private def d640_l0 : List DesubTree := d644 :: d640_l1
private theorem d640_l0_ok : checkDesubChildren certSigmaS10Tbl st_2949 (A0.setS 0 9) 1 F 0 d640_l0 = true := checkDesubChildren_cons_of d644_ok d640_l1_ok
private def d640 : DesubTree := BP 1 d640_l0
private theorem d640_ok : checkDesubTree certSigmaS10Tbl st_2949 (A0.setS 0 9) d640 = true := checkDesubTree_branchP_of rfl d640_l0_ok
private def d639_l9 : List DesubTree := d640 :: d639_tl
private theorem d639_l9_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 9 d639_l9 = true := checkDesubChildren_cons_of d640_ok d639_tl_ok
private def d645 : DesubTree := (DL 0)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl st_2949 (A0.setS 0 8) d645 = true := rfl
private def d639_l8 : List DesubTree := d645 :: d639_l9
private theorem d639_l8_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 8 d639_l8 = true := checkDesubChildren_cons_of d645_ok d639_l9_ok
private def d646 : DesubTree := (DL 0)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl st_2949 (A0.setS 0 7) d646 = true := rfl
private def d639_l7 : List DesubTree := d646 :: d639_l8
private theorem d639_l7_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 7 d639_l7 = true := checkDesubChildren_cons_of d646_ok d639_l8_ok
private def d647 : DesubTree := (DL 0)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl st_2949 (A0.setS 0 6) d647 = true := rfl
private def d639_l6 : List DesubTree := d647 :: d639_l7
private theorem d639_l6_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 6 d639_l6 = true := checkDesubChildren_cons_of d647_ok d639_l7_ok
private def d648 : DesubTree := (DL 0)
private theorem d648_ok : checkDesubTree certSigmaS10Tbl st_2949 (A0.setS 0 5) d648 = true := rfl
private def d639_l5 : List DesubTree := d648 :: d639_l6
private theorem d639_l5_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 5 d639_l5 = true := checkDesubChildren_cons_of d648_ok d639_l6_ok
private def d649 : DesubTree := (DL 0)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl st_2949 (A0.setS 0 4) d649 = true := rfl
private def d639_l4 : List DesubTree := d649 :: d639_l5
private theorem d639_l4_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 4 d639_l4 = true := checkDesubChildren_cons_of d649_ok d639_l5_ok
private def d650 : DesubTree := (DL 0)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl st_2949 (A0.setS 0 3) d650 = true := rfl
private def d639_l3 : List DesubTree := d650 :: d639_l4
private theorem d639_l3_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 3 d639_l3 = true := checkDesubChildren_cons_of d650_ok d639_l4_ok
private def d651 : DesubTree := (DL 0)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl st_2949 (A0.setS 0 2) d651 = true := rfl
private def d639_l2 : List DesubTree := d651 :: d639_l3
private theorem d639_l2_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 2 d639_l2 = true := checkDesubChildren_cons_of d651_ok d639_l3_ok
private def d652 : DesubTree := (DL 0)
private theorem d652_ok : checkDesubTree certSigmaS10Tbl st_2949 (A0.setS 0 1) d652 = true := rfl
private def d639_l1 : List DesubTree := d652 :: d639_l2
private theorem d639_l1_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 1 d639_l1 = true := checkDesubChildren_cons_of d652_ok d639_l2_ok
private def d653 : DesubTree := (DL 0)
private theorem d653_ok : checkDesubTree certSigmaS10Tbl st_2949 (A0.setS 0 0) d653 = true := rfl
private def d639_l0 : List DesubTree := d653 :: d639_l1
private theorem d639_l0_ok : checkDesubChildren certSigmaS10Tbl st_2949 A0 0 T 0 d639_l0 = true := checkDesubChildren_cons_of d653_ok d639_l1_ok
private def d639 : DesubTree := BS 0 d639_l0
private theorem d639_ok : checkDesubTree certSigmaS10Tbl st_2949 A0 d639 = true := checkDesubTree_branchS_of rfl d639_l0_ok
private theorem st_2949_ok : ∃ st mv, certSigmaS10Tbl.get 2949 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2949) (mv := MD d639) rfl (checkSigmaMove_desub_of rfl d639_ok)

private def st_2950 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d654_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3632 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d654_tl_ok : checkDesubChildren certSigmaS10Tbl st_2950 A0 0 T 0 d654_tl = true := rfl
private def d654 : DesubTree := BS 0 d654_tl
private theorem d654_ok : checkDesubTree certSigmaS10Tbl st_2950 A0 d654 = true := checkDesubTree_branchS_of rfl d654_tl_ok
private theorem st_2950_ok : ∃ st mv, certSigmaS10Tbl.get 2950 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2950) (mv := MD d654) rfl (checkSigmaMove_desub_of rfl d654_ok)

private def st_2951 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d655_tl : List DesubTree := [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]
private theorem d655_tl_ok : checkDesubChildren certSigmaS10Tbl st_2951 A0 2 T 2 d655_tl = true := rfl
private def d656_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d656_tl_ok : checkDesubChildren certSigmaS10Tbl st_2951 (A0.setS 2 1) 1 F 4 d656_tl = true := rfl
private def d657_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 688 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d657_tl_ok : checkDesubChildren certSigmaS10Tbl st_2951 ((A0.setS 2 1).setP 1 3) 0 T 0 d657_tl = true := rfl
private def d657 : DesubTree := BS 0 d657_tl
private theorem d657_ok : checkDesubTree certSigmaS10Tbl st_2951 ((A0.setS 2 1).setP 1 3) d657 = true := checkDesubTree_branchS_of rfl d657_tl_ok
private def d656_l3 : List DesubTree := d657 :: d656_tl
private theorem d656_l3_ok : checkDesubChildren certSigmaS10Tbl st_2951 (A0.setS 2 1) 1 F 3 d656_l3 = true := checkDesubChildren_cons_of d657_ok d656_tl_ok
private def d658 : DesubTree := (DG 6 0)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl st_2951 ((A0.setS 2 1).setP 1 2) d658 = true := rfl
private def d656_l2 : List DesubTree := d658 :: d656_l3
private theorem d656_l2_ok : checkDesubChildren certSigmaS10Tbl st_2951 (A0.setS 2 1) 1 F 2 d656_l2 = true := checkDesubChildren_cons_of d658_ok d656_l3_ok
private def d659 : DesubTree := (DG 6 0)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl st_2951 ((A0.setS 2 1).setP 1 1) d659 = true := rfl
private def d656_l1 : List DesubTree := d659 :: d656_l2
private theorem d656_l1_ok : checkDesubChildren certSigmaS10Tbl st_2951 (A0.setS 2 1) 1 F 1 d656_l1 = true := checkDesubChildren_cons_of d659_ok d656_l2_ok
private def d660 : DesubTree := (DG 6 0)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl st_2951 ((A0.setS 2 1).setP 1 0) d660 = true := rfl
private def d656_l0 : List DesubTree := d660 :: d656_l1
private theorem d656_l0_ok : checkDesubChildren certSigmaS10Tbl st_2951 (A0.setS 2 1) 1 F 0 d656_l0 = true := checkDesubChildren_cons_of d660_ok d656_l1_ok
private def d656 : DesubTree := BP 1 d656_l0
private theorem d656_ok : checkDesubTree certSigmaS10Tbl st_2951 (A0.setS 2 1) d656 = true := checkDesubTree_branchP_of rfl d656_l0_ok
private def d655_l1 : List DesubTree := d656 :: d655_tl
private theorem d655_l1_ok : checkDesubChildren certSigmaS10Tbl st_2951 A0 2 T 1 d655_l1 = true := checkDesubChildren_cons_of d656_ok d655_tl_ok
private def d661 : DesubTree := (DL 7)
private theorem d661_ok : checkDesubTree certSigmaS10Tbl st_2951 (A0.setS 2 0) d661 = true := rfl
private def d655_l0 : List DesubTree := d661 :: d655_l1
private theorem d655_l0_ok : checkDesubChildren certSigmaS10Tbl st_2951 A0 2 T 0 d655_l0 = true := checkDesubChildren_cons_of d661_ok d655_l1_ok
private def d655 : DesubTree := BS 2 d655_l0
private theorem d655_ok : checkDesubTree certSigmaS10Tbl st_2951 A0 d655 = true := checkDesubTree_branchS_of rfl d655_l0_ok
private theorem st_2951_ok : ∃ st mv, certSigmaS10Tbl.get 2951 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2951) (mv := MD d655) rfl (checkSigmaMove_desub_of rfl d655_ok)

private def st_2952 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d662_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4)]
private theorem d662_tl_ok : checkDesubChildren certSigmaS10Tbl st_2952 A0 1 T 0 d662_tl = true := rfl
private def d662 : DesubTree := BS 1 d662_tl
private theorem d662_ok : checkDesubTree certSigmaS10Tbl st_2952 A0 d662 = true := checkDesubTree_branchS_of rfl d662_tl_ok
private theorem st_2952_ok : ∃ st mv, certSigmaS10Tbl.get 2952 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2952) (mv := MD d662) rfl (checkSigmaMove_desub_of rfl d662_ok)

private def st_2953 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d663_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 3637 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4)]
private theorem d663_tl_ok : checkDesubChildren certSigmaS10Tbl st_2953 A0 1 T 0 d663_tl = true := rfl
private def d663 : DesubTree := BS 1 d663_tl
private theorem d663_ok : checkDesubTree certSigmaS10Tbl st_2953 A0 d663 = true := checkDesubTree_branchS_of rfl d663_tl_ok
private theorem st_2953_ok : ∃ st mv, certSigmaS10Tbl.get 2953 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2953) (mv := MD d663) rfl (checkSigmaMove_desub_of rfl d663_ok)

private def st_2954 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d664_tl : List DesubTree := [(DL 0)]
private theorem d664_tl_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 10 d664_tl = true := rfl
private def d665_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d665_tl_ok : checkDesubChildren certSigmaS10Tbl st_2954 (A0.setS 0 9) 1 F 4 d665_tl = true := rfl
private def d666_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3657 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d666_tl_ok : checkDesubChildren certSigmaS10Tbl st_2954 ((A0.setS 0 9).setP 1 3) 2 T 0 d666_tl = true := rfl
private def d666 : DesubTree := BS 2 d666_tl
private theorem d666_ok : checkDesubTree certSigmaS10Tbl st_2954 ((A0.setS 0 9).setP 1 3) d666 = true := checkDesubTree_branchS_of rfl d666_tl_ok
private def d665_l3 : List DesubTree := d666 :: d665_tl
private theorem d665_l3_ok : checkDesubChildren certSigmaS10Tbl st_2954 (A0.setS 0 9) 1 F 3 d665_l3 = true := checkDesubChildren_cons_of d666_ok d665_tl_ok
private def d667 : DesubTree := (DG 2 1)
private theorem d667_ok : checkDesubTree certSigmaS10Tbl st_2954 ((A0.setS 0 9).setP 1 2) d667 = true := rfl
private def d665_l2 : List DesubTree := d667 :: d665_l3
private theorem d665_l2_ok : checkDesubChildren certSigmaS10Tbl st_2954 (A0.setS 0 9) 1 F 2 d665_l2 = true := checkDesubChildren_cons_of d667_ok d665_l3_ok
private def d668 : DesubTree := (DG 2 1)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl st_2954 ((A0.setS 0 9).setP 1 1) d668 = true := rfl
private def d665_l1 : List DesubTree := d668 :: d665_l2
private theorem d665_l1_ok : checkDesubChildren certSigmaS10Tbl st_2954 (A0.setS 0 9) 1 F 1 d665_l1 = true := checkDesubChildren_cons_of d668_ok d665_l2_ok
private def d669 : DesubTree := (DG 2 1)
private theorem d669_ok : checkDesubTree certSigmaS10Tbl st_2954 ((A0.setS 0 9).setP 1 0) d669 = true := rfl
private def d665_l0 : List DesubTree := d669 :: d665_l1
private theorem d665_l0_ok : checkDesubChildren certSigmaS10Tbl st_2954 (A0.setS 0 9) 1 F 0 d665_l0 = true := checkDesubChildren_cons_of d669_ok d665_l1_ok
private def d665 : DesubTree := BP 1 d665_l0
private theorem d665_ok : checkDesubTree certSigmaS10Tbl st_2954 (A0.setS 0 9) d665 = true := checkDesubTree_branchP_of rfl d665_l0_ok
private def d664_l9 : List DesubTree := d665 :: d664_tl
private theorem d664_l9_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 9 d664_l9 = true := checkDesubChildren_cons_of d665_ok d664_tl_ok
private def d670 : DesubTree := (DL 0)
private theorem d670_ok : checkDesubTree certSigmaS10Tbl st_2954 (A0.setS 0 8) d670 = true := rfl
private def d664_l8 : List DesubTree := d670 :: d664_l9
private theorem d664_l8_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 8 d664_l8 = true := checkDesubChildren_cons_of d670_ok d664_l9_ok
private def d671 : DesubTree := (DL 0)
private theorem d671_ok : checkDesubTree certSigmaS10Tbl st_2954 (A0.setS 0 7) d671 = true := rfl
private def d664_l7 : List DesubTree := d671 :: d664_l8
private theorem d664_l7_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 7 d664_l7 = true := checkDesubChildren_cons_of d671_ok d664_l8_ok
private def d672 : DesubTree := (DL 0)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl st_2954 (A0.setS 0 6) d672 = true := rfl
private def d664_l6 : List DesubTree := d672 :: d664_l7
private theorem d664_l6_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 6 d664_l6 = true := checkDesubChildren_cons_of d672_ok d664_l7_ok
private def d673 : DesubTree := (DL 0)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl st_2954 (A0.setS 0 5) d673 = true := rfl
private def d664_l5 : List DesubTree := d673 :: d664_l6
private theorem d664_l5_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 5 d664_l5 = true := checkDesubChildren_cons_of d673_ok d664_l6_ok
private def d674 : DesubTree := (DL 0)
private theorem d674_ok : checkDesubTree certSigmaS10Tbl st_2954 (A0.setS 0 4) d674 = true := rfl
private def d664_l4 : List DesubTree := d674 :: d664_l5
private theorem d664_l4_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 4 d664_l4 = true := checkDesubChildren_cons_of d674_ok d664_l5_ok
private def d675 : DesubTree := (DL 0)
private theorem d675_ok : checkDesubTree certSigmaS10Tbl st_2954 (A0.setS 0 3) d675 = true := rfl
private def d664_l3 : List DesubTree := d675 :: d664_l4
private theorem d664_l3_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 3 d664_l3 = true := checkDesubChildren_cons_of d675_ok d664_l4_ok
private def d676 : DesubTree := (DL 0)
private theorem d676_ok : checkDesubTree certSigmaS10Tbl st_2954 (A0.setS 0 2) d676 = true := rfl
private def d664_l2 : List DesubTree := d676 :: d664_l3
private theorem d664_l2_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 2 d664_l2 = true := checkDesubChildren_cons_of d676_ok d664_l3_ok
private def d677 : DesubTree := (DL 0)
private theorem d677_ok : checkDesubTree certSigmaS10Tbl st_2954 (A0.setS 0 1) d677 = true := rfl
private def d664_l1 : List DesubTree := d677 :: d664_l2
private theorem d664_l1_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 1 d664_l1 = true := checkDesubChildren_cons_of d677_ok d664_l2_ok
private def d678 : DesubTree := (DL 0)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl st_2954 (A0.setS 0 0) d678 = true := rfl
private def d664_l0 : List DesubTree := d678 :: d664_l1
private theorem d664_l0_ok : checkDesubChildren certSigmaS10Tbl st_2954 A0 0 T 0 d664_l0 = true := checkDesubChildren_cons_of d678_ok d664_l1_ok
private def d664 : DesubTree := BS 0 d664_l0
private theorem d664_ok : checkDesubTree certSigmaS10Tbl st_2954 A0 d664 = true := checkDesubTree_branchS_of rfl d664_l0_ok
private theorem st_2954_ok : ∃ st mv, certSigmaS10Tbl.get 2954 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2954) (mv := MD d664) rfl (checkSigmaMove_desub_of rfl d664_ok)

private def st_2955 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d679_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3667 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d679_tl_ok : checkDesubChildren certSigmaS10Tbl st_2955 A0 0 T 0 d679_tl = true := rfl
private def d679 : DesubTree := BS 0 d679_tl
private theorem d679_ok : checkDesubTree certSigmaS10Tbl st_2955 A0 d679 = true := checkDesubTree_branchS_of rfl d679_tl_ok
private theorem st_2955_ok : ∃ st mv, certSigmaS10Tbl.get 2955 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2955) (mv := MD d679) rfl (checkSigmaMove_desub_of rfl d679_ok)

private def st_2956 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d680_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3662 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d680_tl_ok : checkDesubChildren certSigmaS10Tbl st_2956 A0 0 T 0 d680_tl = true := rfl
private def d680 : DesubTree := BS 0 d680_tl
private theorem d680_ok : checkDesubTree certSigmaS10Tbl st_2956 A0 d680 = true := checkDesubTree_branchS_of rfl d680_tl_ok
private theorem st_2956_ok : ∃ st mv, certSigmaS10Tbl.get 2956 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2956) (mv := MD d680) rfl (checkSigmaMove_desub_of rfl d680_ok)

private def sl16 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3669 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 2957 sl16 = true := rfl

private def st_2958 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d681_tl : List DesubTree := [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]
private theorem d681_tl_ok : checkDesubChildren certSigmaS10Tbl st_2958 A0 2 T 2 d681_tl = true := rfl
private def d682_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d682_tl_ok : checkDesubChildren certSigmaS10Tbl st_2958 (A0.setS 2 1) 1 F 4 d682_tl = true := rfl
private def d683_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d683_tl_ok : checkDesubChildren certSigmaS10Tbl st_2958 ((A0.setS 2 1).setP 1 3) 0 T 0 d683_tl = true := rfl
private def d683 : DesubTree := BS 0 d683_tl
private theorem d683_ok : checkDesubTree certSigmaS10Tbl st_2958 ((A0.setS 2 1).setP 1 3) d683 = true := checkDesubTree_branchS_of rfl d683_tl_ok
private def d682_l3 : List DesubTree := d683 :: d682_tl
private theorem d682_l3_ok : checkDesubChildren certSigmaS10Tbl st_2958 (A0.setS 2 1) 1 F 3 d682_l3 = true := checkDesubChildren_cons_of d683_ok d682_tl_ok
private def d684 : DesubTree := (DR 4)
private theorem d684_ok : checkDesubTree certSigmaS10Tbl st_2958 ((A0.setS 2 1).setP 1 2) d684 = true := rfl
private def d682_l2 : List DesubTree := d684 :: d682_l3
private theorem d682_l2_ok : checkDesubChildren certSigmaS10Tbl st_2958 (A0.setS 2 1) 1 F 2 d682_l2 = true := checkDesubChildren_cons_of d684_ok d682_l3_ok
private def d685 : DesubTree := (DG 6 0)
private theorem d685_ok : checkDesubTree certSigmaS10Tbl st_2958 ((A0.setS 2 1).setP 1 1) d685 = true := rfl
private def d682_l1 : List DesubTree := d685 :: d682_l2
private theorem d682_l1_ok : checkDesubChildren certSigmaS10Tbl st_2958 (A0.setS 2 1) 1 F 1 d682_l1 = true := checkDesubChildren_cons_of d685_ok d682_l2_ok
private def d686 : DesubTree := (DR 4)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl st_2958 ((A0.setS 2 1).setP 1 0) d686 = true := rfl
private def d682_l0 : List DesubTree := d686 :: d682_l1
private theorem d682_l0_ok : checkDesubChildren certSigmaS10Tbl st_2958 (A0.setS 2 1) 1 F 0 d682_l0 = true := checkDesubChildren_cons_of d686_ok d682_l1_ok
private def d682 : DesubTree := BP 1 d682_l0
private theorem d682_ok : checkDesubTree certSigmaS10Tbl st_2958 (A0.setS 2 1) d682 = true := checkDesubTree_branchP_of rfl d682_l0_ok
private def d681_l1 : List DesubTree := d682 :: d681_tl
private theorem d681_l1_ok : checkDesubChildren certSigmaS10Tbl st_2958 A0 2 T 1 d681_l1 = true := checkDesubChildren_cons_of d682_ok d681_tl_ok
private def d687 : DesubTree := (DL 7)
private theorem d687_ok : checkDesubTree certSigmaS10Tbl st_2958 (A0.setS 2 0) d687 = true := rfl
private def d681_l0 : List DesubTree := d687 :: d681_l1
private theorem d681_l0_ok : checkDesubChildren certSigmaS10Tbl st_2958 A0 2 T 0 d681_l0 = true := checkDesubChildren_cons_of d687_ok d681_l1_ok
private def d681 : DesubTree := BS 2 d681_l0
private theorem d681_ok : checkDesubTree certSigmaS10Tbl st_2958 A0 d681 = true := checkDesubTree_branchS_of rfl d681_l0_ok
private theorem st_2958_ok : ∃ st mv, certSigmaS10Tbl.get 2958 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2958) (mv := MD d681) rfl (checkSigmaMove_desub_of rfl d681_ok)

private def st_2959 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d688_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d688_tl_ok : checkDesubChildren certSigmaS10Tbl st_2959 A0 0 T 0 d688_tl = true := rfl
private def d688 : DesubTree := BS 0 d688_tl
private theorem d688_ok : checkDesubTree certSigmaS10Tbl st_2959 A0 d688 = true := checkDesubTree_branchS_of rfl d688_tl_ok
private theorem st_2959_ok : ∃ st mv, certSigmaS10Tbl.get 2959 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2959) (mv := MD d688) rfl (checkSigmaMove_desub_of rfl d688_ok)

private def st_2960 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d689_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3685 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d689_tl_ok : checkDesubChildren certSigmaS10Tbl st_2960 A0 0 T 0 d689_tl = true := rfl
private def d689 : DesubTree := BS 0 d689_tl
private theorem d689_ok : checkDesubTree certSigmaS10Tbl st_2960 A0 d689 = true := checkDesubTree_branchS_of rfl d689_tl_ok
private theorem st_2960_ok : ∃ st mv, certSigmaS10Tbl.get 2960 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2960) (mv := MD d689) rfl (checkSigmaMove_desub_of rfl d689_ok)

private def st_2961 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 7)
private def d690_tl : List DesubTree := [(DL 0)]
private theorem d690_tl_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 10 d690_tl = true := rfl
private def d691_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d691_tl_ok : checkDesubChildren certSigmaS10Tbl st_2961 (A0.setS 0 9) 2 F 4 d691_tl = true := rfl
private def d692_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 884 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d692_tl_ok : checkDesubChildren certSigmaS10Tbl st_2961 ((A0.setS 0 9).setP 2 3) 1 T 0 d692_tl = true := rfl
private def d692 : DesubTree := BS 1 d692_tl
private theorem d692_ok : checkDesubTree certSigmaS10Tbl st_2961 ((A0.setS 0 9).setP 2 3) d692 = true := checkDesubTree_branchS_of rfl d692_tl_ok
private def d691_l3 : List DesubTree := d692 :: d691_tl
private theorem d691_l3_ok : checkDesubChildren certSigmaS10Tbl st_2961 (A0.setS 0 9) 2 F 3 d691_l3 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d693 : DesubTree := (DG 3 1)
private theorem d693_ok : checkDesubTree certSigmaS10Tbl st_2961 ((A0.setS 0 9).setP 2 2) d693 = true := rfl
private def d691_l2 : List DesubTree := d693 :: d691_l3
private theorem d691_l2_ok : checkDesubChildren certSigmaS10Tbl st_2961 (A0.setS 0 9) 2 F 2 d691_l2 = true := checkDesubChildren_cons_of d693_ok d691_l3_ok
private def d694 : DesubTree := (DG 3 1)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl st_2961 ((A0.setS 0 9).setP 2 1) d694 = true := rfl
private def d691_l1 : List DesubTree := d694 :: d691_l2
private theorem d691_l1_ok : checkDesubChildren certSigmaS10Tbl st_2961 (A0.setS 0 9) 2 F 1 d691_l1 = true := checkDesubChildren_cons_of d694_ok d691_l2_ok
private def d695 : DesubTree := (DG 3 1)
private theorem d695_ok : checkDesubTree certSigmaS10Tbl st_2961 ((A0.setS 0 9).setP 2 0) d695 = true := rfl
private def d691_l0 : List DesubTree := d695 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS10Tbl st_2961 (A0.setS 0 9) 2 F 0 d691_l0 = true := checkDesubChildren_cons_of d695_ok d691_l1_ok
private def d691 : DesubTree := BP 2 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS10Tbl st_2961 (A0.setS 0 9) d691 = true := checkDesubTree_branchP_of rfl d691_l0_ok
private def d690_l9 : List DesubTree := d691 :: d690_tl
private theorem d690_l9_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 9 d690_l9 = true := checkDesubChildren_cons_of d691_ok d690_tl_ok
private def d696 : DesubTree := (DL 0)
private theorem d696_ok : checkDesubTree certSigmaS10Tbl st_2961 (A0.setS 0 8) d696 = true := rfl
private def d690_l8 : List DesubTree := d696 :: d690_l9
private theorem d690_l8_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 8 d690_l8 = true := checkDesubChildren_cons_of d696_ok d690_l9_ok
private def d697 : DesubTree := (DL 0)
private theorem d697_ok : checkDesubTree certSigmaS10Tbl st_2961 (A0.setS 0 7) d697 = true := rfl
private def d690_l7 : List DesubTree := d697 :: d690_l8
private theorem d690_l7_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 7 d690_l7 = true := checkDesubChildren_cons_of d697_ok d690_l8_ok
private def d698 : DesubTree := (DL 0)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl st_2961 (A0.setS 0 6) d698 = true := rfl
private def d690_l6 : List DesubTree := d698 :: d690_l7
private theorem d690_l6_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 6 d690_l6 = true := checkDesubChildren_cons_of d698_ok d690_l7_ok
private def d699 : DesubTree := (DL 0)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl st_2961 (A0.setS 0 5) d699 = true := rfl
private def d690_l5 : List DesubTree := d699 :: d690_l6
private theorem d690_l5_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 5 d690_l5 = true := checkDesubChildren_cons_of d699_ok d690_l6_ok
private def d700 : DesubTree := (DL 0)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl st_2961 (A0.setS 0 4) d700 = true := rfl
private def d690_l4 : List DesubTree := d700 :: d690_l5
private theorem d690_l4_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 4 d690_l4 = true := checkDesubChildren_cons_of d700_ok d690_l5_ok
private def d701 : DesubTree := (DL 0)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl st_2961 (A0.setS 0 3) d701 = true := rfl
private def d690_l3 : List DesubTree := d701 :: d690_l4
private theorem d690_l3_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 3 d690_l3 = true := checkDesubChildren_cons_of d701_ok d690_l4_ok
private def d702 : DesubTree := (DL 0)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl st_2961 (A0.setS 0 2) d702 = true := rfl
private def d690_l2 : List DesubTree := d702 :: d690_l3
private theorem d690_l2_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 2 d690_l2 = true := checkDesubChildren_cons_of d702_ok d690_l3_ok
private def d703 : DesubTree := (DL 0)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl st_2961 (A0.setS 0 1) d703 = true := rfl
private def d690_l1 : List DesubTree := d703 :: d690_l2
private theorem d690_l1_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 1 d690_l1 = true := checkDesubChildren_cons_of d703_ok d690_l2_ok
private def d704 : DesubTree := (DL 0)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl st_2961 (A0.setS 0 0) d704 = true := rfl
private def d690_l0 : List DesubTree := d704 :: d690_l1
private theorem d690_l0_ok : checkDesubChildren certSigmaS10Tbl st_2961 A0 0 T 0 d690_l0 = true := checkDesubChildren_cons_of d704_ok d690_l1_ok
private def d690 : DesubTree := BS 0 d690_l0
private theorem d690_ok : checkDesubTree certSigmaS10Tbl st_2961 A0 d690 = true := checkDesubTree_branchS_of rfl d690_l0_ok
private theorem st_2961_ok : ∃ st mv, certSigmaS10Tbl.get 2961 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2961) (mv := MD d690) rfl (checkSigmaMove_desub_of rfl d690_ok)

private def st_2962 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d705_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3671 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d705_tl_ok : checkDesubChildren certSigmaS10Tbl st_2962 A0 0 T 0 d705_tl = true := rfl
private def d705 : DesubTree := BS 0 d705_tl
private theorem d705_ok : checkDesubTree certSigmaS10Tbl st_2962 A0 d705 = true := checkDesubTree_branchS_of rfl d705_tl_ok
private theorem st_2962_ok : ∃ st mv, certSigmaS10Tbl.get 2962 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2962) (mv := MD d705) rfl (checkSigmaMove_desub_of rfl d705_ok)

private def st_2963 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d706_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1314 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d706_tl_ok : checkDesubChildren certSigmaS10Tbl st_2963 A0 0 T 0 d706_tl = true := rfl
private def d706 : DesubTree := BS 0 d706_tl
private theorem d706_ok : checkDesubTree certSigmaS10Tbl st_2963 A0 d706 = true := checkDesubTree_branchS_of rfl d706_tl_ok
private theorem st_2963_ok : ∃ st mv, certSigmaS10Tbl.get 2963 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2963) (mv := MD d706) rfl (checkSigmaMove_desub_of rfl d706_ok)

private def sl17 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3675 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS10Tbl 2964 sl17 = true := rfl

private def st_2965 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] [])] 3)
private def d707_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1422 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d707_tl_ok : checkDesubChildren certSigmaS10Tbl st_2965 A0 0 T 0 d707_tl = true := rfl
private def d707 : DesubTree := BS 0 d707_tl
private theorem d707_ok : checkDesubTree certSigmaS10Tbl st_2965 A0 d707 = true := checkDesubTree_branchS_of rfl d707_tl_ok
private theorem st_2965_ok : ∃ st mv, certSigmaS10Tbl.get 2965 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2965) (mv := MD d707) rfl (checkSigmaMove_desub_of rfl d707_ok)

private def sl18 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3676 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS10Tbl 2966 sl18 = true := rfl

private def st_2967 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 7)
private def d708_tl : List DesubTree := [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7)]
private theorem d708_tl_ok : checkDesubChildren certSigmaS10Tbl st_2967 A0 2 T 2 d708_tl = true := rfl
private def d709_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d709_tl_ok : checkDesubChildren certSigmaS10Tbl st_2967 (A0.setS 2 1) 0 F 4 d709_tl = true := rfl
private def d710_tl : List DesubTree := [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 738 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d710_tl_ok : checkDesubChildren certSigmaS10Tbl st_2967 ((A0.setS 2 1).setP 0 3) 1 F 0 d710_tl = true := rfl
private def d710 : DesubTree := BP 1 d710_tl
private theorem d710_ok : checkDesubTree certSigmaS10Tbl st_2967 ((A0.setS 2 1).setP 0 3) d710 = true := checkDesubTree_branchP_of rfl d710_tl_ok
private def d709_l3 : List DesubTree := d710 :: d709_tl
private theorem d709_l3_ok : checkDesubChildren certSigmaS10Tbl st_2967 (A0.setS 2 1) 0 F 3 d709_l3 = true := checkDesubChildren_cons_of d710_ok d709_tl_ok
private def d711 : DesubTree := (DR 0)
private theorem d711_ok : checkDesubTree certSigmaS10Tbl st_2967 ((A0.setS 2 1).setP 0 2) d711 = true := rfl
private def d709_l2 : List DesubTree := d711 :: d709_l3
private theorem d709_l2_ok : checkDesubChildren certSigmaS10Tbl st_2967 (A0.setS 2 1) 0 F 2 d709_l2 = true := checkDesubChildren_cons_of d711_ok d709_l3_ok
private def d712 : DesubTree := (DG 3 0)
private theorem d712_ok : checkDesubTree certSigmaS10Tbl st_2967 ((A0.setS 2 1).setP 0 1) d712 = true := rfl
private def d709_l1 : List DesubTree := d712 :: d709_l2
private theorem d709_l1_ok : checkDesubChildren certSigmaS10Tbl st_2967 (A0.setS 2 1) 0 F 1 d709_l1 = true := checkDesubChildren_cons_of d712_ok d709_l2_ok
private def d713 : DesubTree := (DR 0)
private theorem d713_ok : checkDesubTree certSigmaS10Tbl st_2967 ((A0.setS 2 1).setP 0 0) d713 = true := rfl
private def d709_l0 : List DesubTree := d713 :: d709_l1
private theorem d709_l0_ok : checkDesubChildren certSigmaS10Tbl st_2967 (A0.setS 2 1) 0 F 0 d709_l0 = true := checkDesubChildren_cons_of d713_ok d709_l1_ok
private def d709 : DesubTree := BP 0 d709_l0
private theorem d709_ok : checkDesubTree certSigmaS10Tbl st_2967 (A0.setS 2 1) d709 = true := checkDesubTree_branchP_of rfl d709_l0_ok
private def d708_l1 : List DesubTree := d709 :: d708_tl
private theorem d708_l1_ok : checkDesubChildren certSigmaS10Tbl st_2967 A0 2 T 1 d708_l1 = true := checkDesubChildren_cons_of d709_ok d708_tl_ok
private def d714 : DesubTree := (DL 7)
private theorem d714_ok : checkDesubTree certSigmaS10Tbl st_2967 (A0.setS 2 0) d714 = true := rfl
private def d708_l0 : List DesubTree := d714 :: d708_l1
private theorem d708_l0_ok : checkDesubChildren certSigmaS10Tbl st_2967 A0 2 T 0 d708_l0 = true := checkDesubChildren_cons_of d714_ok d708_l1_ok
private def d708 : DesubTree := BS 2 d708_l0
private theorem d708_ok : checkDesubTree certSigmaS10Tbl st_2967 A0 d708 = true := checkDesubTree_branchS_of rfl d708_l0_ok
private theorem st_2967_ok : ∃ st mv, certSigmaS10Tbl.get 2967 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2967) (mv := MD d708) rfl (checkSigmaMove_desub_of rfl d708_ok)

private def st_2968 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d715_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 749 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d715_tl_ok : checkDesubChildren certSigmaS10Tbl st_2968 A0 0 T 0 d715_tl = true := rfl
private def d715 : DesubTree := BS 0 d715_tl
private theorem d715_ok : checkDesubTree certSigmaS10Tbl st_2968 A0 d715 = true := checkDesubTree_branchS_of rfl d715_tl_ok
private theorem st_2968_ok : ∃ st mv, certSigmaS10Tbl.get 2968 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2968) (mv := MD d715) rfl (checkSigmaMove_desub_of rfl d715_ok)

private def st_2969 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d716_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3689 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d716_tl_ok : checkDesubChildren certSigmaS10Tbl st_2969 A0 0 T 0 d716_tl = true := rfl
private def d716 : DesubTree := BS 0 d716_tl
private theorem d716_ok : checkDesubTree certSigmaS10Tbl st_2969 A0 d716 = true := checkDesubTree_branchS_of rfl d716_tl_ok
private theorem st_2969_ok : ∃ st mv, certSigmaS10Tbl.get 2969 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2969) (mv := MD d716) rfl (checkSigmaMove_desub_of rfl d716_ok)

private def st_2970 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d717_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3684 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d717_tl_ok : checkDesubChildren certSigmaS10Tbl st_2970 A0 1 T 0 d717_tl = true := rfl
private def d717 : DesubTree := BS 1 d717_tl
private theorem d717_ok : checkDesubTree certSigmaS10Tbl st_2970 A0 d717 = true := checkDesubTree_branchS_of rfl d717_tl_ok
private theorem st_2970_ok : ∃ st mv, certSigmaS10Tbl.get 2970 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2970) (mv := MD d717) rfl (checkSigmaMove_desub_of rfl d717_ok)

private def sl19 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3693 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS10Tbl 2971 sl19 = true := rfl

private def st_2972 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d718_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1419 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d718_tl_ok : checkDesubChildren certSigmaS10Tbl st_2972 A0 0 T 0 d718_tl = true := rfl
private def d718 : DesubTree := BS 0 d718_tl
private theorem d718_ok : checkDesubTree certSigmaS10Tbl st_2972 A0 d718 = true := checkDesubTree_branchS_of rfl d718_tl_ok
private theorem st_2972_ok : ∃ st mv, certSigmaS10Tbl.get 2972 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2972) (mv := MD d718) rfl (checkSigmaMove_desub_of rfl d718_ok)

private def sl20 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3681 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS10Tbl 2973 sl20 = true := rfl

private def st_2974 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 15)
private def d719_tl : List DesubTree := [(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 7),(DL 7),(DL 7)]
private theorem d719_tl_ok : checkDesubChildren certSigmaS10Tbl st_2974 A0 3 T 6 d719_tl = true := rfl
private def d720 : DesubTree := (DL 7)
private theorem d720_ok : checkDesubTree certSigmaS10Tbl st_2974 (A0.setS 3 5) d720 = true := rfl
private def d719_l5 : List DesubTree := d720 :: d719_tl
private theorem d719_l5_ok : checkDesubChildren certSigmaS10Tbl st_2974 A0 3 T 5 d719_l5 = true := checkDesubChildren_cons_of d720_ok d719_tl_ok
private def d721 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d721_ok : checkDesubTree certSigmaS10Tbl st_2974 (A0.setS 3 4) d721 = true := rfl
private def d719_l4 : List DesubTree := d721 :: d719_l5
private theorem d719_l4_ok : checkDesubChildren certSigmaS10Tbl st_2974 A0 3 T 4 d719_l4 = true := checkDesubChildren_cons_of d721_ok d719_l5_ok
private def d722 : DesubTree := (DL 7)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl st_2974 (A0.setS 3 3) d722 = true := rfl
private def d719_l3 : List DesubTree := d722 :: d719_l4
private theorem d719_l3_ok : checkDesubChildren certSigmaS10Tbl st_2974 A0 3 T 3 d719_l3 = true := checkDesubChildren_cons_of d722_ok d719_l4_ok
private def d723 : DesubTree := (DL 7)
private theorem d723_ok : checkDesubTree certSigmaS10Tbl st_2974 (A0.setS 3 2) d723 = true := rfl
private def d719_l2 : List DesubTree := d723 :: d719_l3
private theorem d719_l2_ok : checkDesubChildren certSigmaS10Tbl st_2974 A0 3 T 2 d719_l2 = true := checkDesubChildren_cons_of d723_ok d719_l3_ok
private def d724_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d724_tl_ok : checkDesubChildren certSigmaS10Tbl st_2974 (A0.setS 3 1) 0 F 4 d724_tl = true := rfl
private def d725_tl : List DesubTree := [(DG 0 0)]
private theorem d725_tl_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 10 d725_tl = true := rfl
private def d726_tl : List DesubTree := [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]
private theorem d726_tl_ok : checkDesubChildren certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 9) 2 F 4 d726_tl = true := rfl
private def d727_tl : List DesubTree := [(DL 0),(DL 0),(DG 1 1),(DG 1 1),(DL 0),(DG 1 1),(DG 1 1),(DL 0),(DG 1 1),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 3 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 662 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 1)]
private theorem d727_tl_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((((A0.setS 3 1).setP 0 3).setS 1 9).setP 2 3) 0 T 0 d727_tl = true := rfl
private def d727 : DesubTree := BS 0 d727_tl
private theorem d727_ok : checkDesubTree certSigmaS10Tbl st_2974 ((((A0.setS 3 1).setP 0 3).setS 1 9).setP 2 3) d727 = true := checkDesubTree_branchS_of rfl d727_tl_ok
private def d726_l3 : List DesubTree := d727 :: d726_tl
private theorem d726_l3_ok : checkDesubChildren certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 9) 2 F 3 d726_l3 = true := checkDesubChildren_cons_of d727_ok d726_tl_ok
private def d728 : DesubTree := (DG 4 1)
private theorem d728_ok : checkDesubTree certSigmaS10Tbl st_2974 ((((A0.setS 3 1).setP 0 3).setS 1 9).setP 2 2) d728 = true := rfl
private def d726_l2 : List DesubTree := d728 :: d726_l3
private theorem d726_l2_ok : checkDesubChildren certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 9) 2 F 2 d726_l2 = true := checkDesubChildren_cons_of d728_ok d726_l3_ok
private def d729 : DesubTree := (DG 4 1)
private theorem d729_ok : checkDesubTree certSigmaS10Tbl st_2974 ((((A0.setS 3 1).setP 0 3).setS 1 9).setP 2 1) d729 = true := rfl
private def d726_l1 : List DesubTree := d729 :: d726_l2
private theorem d726_l1_ok : checkDesubChildren certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 9) 2 F 1 d726_l1 = true := checkDesubChildren_cons_of d729_ok d726_l2_ok
private def d730 : DesubTree := (DG 4 1)
private theorem d730_ok : checkDesubTree certSigmaS10Tbl st_2974 ((((A0.setS 3 1).setP 0 3).setS 1 9).setP 2 0) d730 = true := rfl
private def d726_l0 : List DesubTree := d730 :: d726_l1
private theorem d726_l0_ok : checkDesubChildren certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 9) 2 F 0 d726_l0 = true := checkDesubChildren_cons_of d730_ok d726_l1_ok
private def d726 : DesubTree := BP 2 d726_l0
private theorem d726_ok : checkDesubTree certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 9) d726 = true := checkDesubTree_branchP_of rfl d726_l0_ok
private def d725_l9 : List DesubTree := d726 :: d725_tl
private theorem d725_l9_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 9 d725_l9 = true := checkDesubChildren_cons_of d726_ok d725_tl_ok
private def d731 : DesubTree := (DG 0 0)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 8) d731 = true := rfl
private def d725_l8 : List DesubTree := d731 :: d725_l9
private theorem d725_l8_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 8 d725_l8 = true := checkDesubChildren_cons_of d731_ok d725_l9_ok
private def d732 : DesubTree := (DG 0 0)
private theorem d732_ok : checkDesubTree certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 7) d732 = true := rfl
private def d725_l7 : List DesubTree := d732 :: d725_l8
private theorem d725_l7_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 7 d725_l7 = true := checkDesubChildren_cons_of d732_ok d725_l8_ok
private def d733 : DesubTree := (DG 0 0)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 6) d733 = true := rfl
private def d725_l6 : List DesubTree := d733 :: d725_l7
private theorem d725_l6_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 6 d725_l6 = true := checkDesubChildren_cons_of d733_ok d725_l7_ok
private def d734 : DesubTree := (DG 0 0)
private theorem d734_ok : checkDesubTree certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 5) d734 = true := rfl
private def d725_l5 : List DesubTree := d734 :: d725_l6
private theorem d725_l5_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 5 d725_l5 = true := checkDesubChildren_cons_of d734_ok d725_l6_ok
private def d735 : DesubTree := (DG 0 0)
private theorem d735_ok : checkDesubTree certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 4) d735 = true := rfl
private def d725_l4 : List DesubTree := d735 :: d725_l5
private theorem d725_l4_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 4 d725_l4 = true := checkDesubChildren_cons_of d735_ok d725_l5_ok
private def d736 : DesubTree := (DG 0 0)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 3) d736 = true := rfl
private def d725_l3 : List DesubTree := d736 :: d725_l4
private theorem d725_l3_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 3 d725_l3 = true := checkDesubChildren_cons_of d736_ok d725_l4_ok
private def d737 : DesubTree := (DG 0 0)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 2) d737 = true := rfl
private def d725_l2 : List DesubTree := d737 :: d725_l3
private theorem d725_l2_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 2 d725_l2 = true := checkDesubChildren_cons_of d737_ok d725_l3_ok
private def d738 : DesubTree := (DG 0 0)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 1) d738 = true := rfl
private def d725_l1 : List DesubTree := d738 :: d725_l2
private theorem d725_l1_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 1 d725_l1 = true := checkDesubChildren_cons_of d738_ok d725_l2_ok
private def d739 : DesubTree := (DG 0 0)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl st_2974 (((A0.setS 3 1).setP 0 3).setS 1 0) d739 = true := rfl
private def d725_l0 : List DesubTree := d739 :: d725_l1
private theorem d725_l0_ok : checkDesubChildren certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) 1 T 0 d725_l0 = true := checkDesubChildren_cons_of d739_ok d725_l1_ok
private def d725 : DesubTree := BS 1 d725_l0
private theorem d725_ok : checkDesubTree certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 3) d725 = true := checkDesubTree_branchS_of rfl d725_l0_ok
private def d724_l3 : List DesubTree := d725 :: d724_tl
private theorem d724_l3_ok : checkDesubChildren certSigmaS10Tbl st_2974 (A0.setS 3 1) 0 F 3 d724_l3 = true := checkDesubChildren_cons_of d725_ok d724_tl_ok
private def d740 : DesubTree := (DG 2 0)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 2) d740 = true := rfl
private def d724_l2 : List DesubTree := d740 :: d724_l3
private theorem d724_l2_ok : checkDesubChildren certSigmaS10Tbl st_2974 (A0.setS 3 1) 0 F 2 d724_l2 = true := checkDesubChildren_cons_of d740_ok d724_l3_ok
private def d741 : DesubTree := (DG 2 0)
private theorem d741_ok : checkDesubTree certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 1) d741 = true := rfl
private def d724_l1 : List DesubTree := d741 :: d724_l2
private theorem d724_l1_ok : checkDesubChildren certSigmaS10Tbl st_2974 (A0.setS 3 1) 0 F 1 d724_l1 = true := checkDesubChildren_cons_of d741_ok d724_l2_ok
private def d742 : DesubTree := (DG 2 0)
private theorem d742_ok : checkDesubTree certSigmaS10Tbl st_2974 ((A0.setS 3 1).setP 0 0) d742 = true := rfl
private def d724_l0 : List DesubTree := d742 :: d724_l1
private theorem d724_l0_ok : checkDesubChildren certSigmaS10Tbl st_2974 (A0.setS 3 1) 0 F 0 d724_l0 = true := checkDesubChildren_cons_of d742_ok d724_l1_ok
private def d724 : DesubTree := BP 0 d724_l0
private theorem d724_ok : checkDesubTree certSigmaS10Tbl st_2974 (A0.setS 3 1) d724 = true := checkDesubTree_branchP_of rfl d724_l0_ok
private def d719_l1 : List DesubTree := d724 :: d719_l2
private theorem d719_l1_ok : checkDesubChildren certSigmaS10Tbl st_2974 A0 3 T 1 d719_l1 = true := checkDesubChildren_cons_of d724_ok d719_l2_ok
private def d743 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 2 0),(DG 2 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])
private theorem d743_ok : checkDesubTree certSigmaS10Tbl st_2974 (A0.setS 3 0) d743 = true := rfl
private def d719_l0 : List DesubTree := d743 :: d719_l1
private theorem d719_l0_ok : checkDesubChildren certSigmaS10Tbl st_2974 A0 3 T 0 d719_l0 = true := checkDesubChildren_cons_of d743_ok d719_l1_ok
private def d719 : DesubTree := BS 3 d719_l0
private theorem d719_ok : checkDesubTree certSigmaS10Tbl st_2974 A0 d719 = true := checkDesubTree_branchS_of rfl d719_l0_ok
private theorem st_2974_ok : ∃ st mv, certSigmaS10Tbl.get 2974 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2974) (mv := MD d719) rfl (checkSigmaMove_desub_of rfl d719_ok)

private def st_2975 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d744_tl : List DesubTree := [(DL 0)]
private theorem d744_tl_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 10 d744_tl = true := rfl
private def d745_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d745_tl_ok : checkDesubChildren certSigmaS10Tbl st_2975 (A0.setS 0 9) 1 F 4 d745_tl = true := rfl
private def d746_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0)]
private theorem d746_tl_ok : checkDesubChildren certSigmaS10Tbl st_2975 ((A0.setS 0 9).setP 1 3) 2 T 0 d746_tl = true := rfl
private def d746 : DesubTree := BS 2 d746_tl
private theorem d746_ok : checkDesubTree certSigmaS10Tbl st_2975 ((A0.setS 0 9).setP 1 3) d746 = true := checkDesubTree_branchS_of rfl d746_tl_ok
private def d745_l3 : List DesubTree := d746 :: d745_tl
private theorem d745_l3_ok : checkDesubChildren certSigmaS10Tbl st_2975 (A0.setS 0 9) 1 F 3 d745_l3 = true := checkDesubChildren_cons_of d746_ok d745_tl_ok
private def d747 : DesubTree := (DG 2 1)
private theorem d747_ok : checkDesubTree certSigmaS10Tbl st_2975 ((A0.setS 0 9).setP 1 2) d747 = true := rfl
private def d745_l2 : List DesubTree := d747 :: d745_l3
private theorem d745_l2_ok : checkDesubChildren certSigmaS10Tbl st_2975 (A0.setS 0 9) 1 F 2 d745_l2 = true := checkDesubChildren_cons_of d747_ok d745_l3_ok
private def d748 : DesubTree := (DG 2 1)
private theorem d748_ok : checkDesubTree certSigmaS10Tbl st_2975 ((A0.setS 0 9).setP 1 1) d748 = true := rfl
private def d745_l1 : List DesubTree := d748 :: d745_l2
private theorem d745_l1_ok : checkDesubChildren certSigmaS10Tbl st_2975 (A0.setS 0 9) 1 F 1 d745_l1 = true := checkDesubChildren_cons_of d748_ok d745_l2_ok
private def d749 : DesubTree := (DG 2 1)
private theorem d749_ok : checkDesubTree certSigmaS10Tbl st_2975 ((A0.setS 0 9).setP 1 0) d749 = true := rfl
private def d745_l0 : List DesubTree := d749 :: d745_l1
private theorem d745_l0_ok : checkDesubChildren certSigmaS10Tbl st_2975 (A0.setS 0 9) 1 F 0 d745_l0 = true := checkDesubChildren_cons_of d749_ok d745_l1_ok
private def d745 : DesubTree := BP 1 d745_l0
private theorem d745_ok : checkDesubTree certSigmaS10Tbl st_2975 (A0.setS 0 9) d745 = true := checkDesubTree_branchP_of rfl d745_l0_ok
private def d744_l9 : List DesubTree := d745 :: d744_tl
private theorem d744_l9_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 9 d744_l9 = true := checkDesubChildren_cons_of d745_ok d744_tl_ok
private def d750 : DesubTree := (DL 0)
private theorem d750_ok : checkDesubTree certSigmaS10Tbl st_2975 (A0.setS 0 8) d750 = true := rfl
private def d744_l8 : List DesubTree := d750 :: d744_l9
private theorem d744_l8_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 8 d744_l8 = true := checkDesubChildren_cons_of d750_ok d744_l9_ok
private def d751 : DesubTree := (DL 0)
private theorem d751_ok : checkDesubTree certSigmaS10Tbl st_2975 (A0.setS 0 7) d751 = true := rfl
private def d744_l7 : List DesubTree := d751 :: d744_l8
private theorem d744_l7_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 7 d744_l7 = true := checkDesubChildren_cons_of d751_ok d744_l8_ok
private def d752 : DesubTree := (DL 0)
private theorem d752_ok : checkDesubTree certSigmaS10Tbl st_2975 (A0.setS 0 6) d752 = true := rfl
private def d744_l6 : List DesubTree := d752 :: d744_l7
private theorem d744_l6_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 6 d744_l6 = true := checkDesubChildren_cons_of d752_ok d744_l7_ok
private def d753 : DesubTree := (DL 0)
private theorem d753_ok : checkDesubTree certSigmaS10Tbl st_2975 (A0.setS 0 5) d753 = true := rfl
private def d744_l5 : List DesubTree := d753 :: d744_l6
private theorem d744_l5_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 5 d744_l5 = true := checkDesubChildren_cons_of d753_ok d744_l6_ok
private def d754 : DesubTree := (DL 0)
private theorem d754_ok : checkDesubTree certSigmaS10Tbl st_2975 (A0.setS 0 4) d754 = true := rfl
private def d744_l4 : List DesubTree := d754 :: d744_l5
private theorem d744_l4_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 4 d744_l4 = true := checkDesubChildren_cons_of d754_ok d744_l5_ok
private def d755 : DesubTree := (DL 0)
private theorem d755_ok : checkDesubTree certSigmaS10Tbl st_2975 (A0.setS 0 3) d755 = true := rfl
private def d744_l3 : List DesubTree := d755 :: d744_l4
private theorem d744_l3_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 3 d744_l3 = true := checkDesubChildren_cons_of d755_ok d744_l4_ok
private def d756 : DesubTree := (DL 0)
private theorem d756_ok : checkDesubTree certSigmaS10Tbl st_2975 (A0.setS 0 2) d756 = true := rfl
private def d744_l2 : List DesubTree := d756 :: d744_l3
private theorem d744_l2_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 2 d744_l2 = true := checkDesubChildren_cons_of d756_ok d744_l3_ok
private def d757 : DesubTree := (DL 0)
private theorem d757_ok : checkDesubTree certSigmaS10Tbl st_2975 (A0.setS 0 1) d757 = true := rfl
private def d744_l1 : List DesubTree := d757 :: d744_l2
private theorem d744_l1_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 1 d744_l1 = true := checkDesubChildren_cons_of d757_ok d744_l2_ok
private def d758 : DesubTree := (DL 0)
private theorem d758_ok : checkDesubTree certSigmaS10Tbl st_2975 (A0.setS 0 0) d758 = true := rfl
private def d744_l0 : List DesubTree := d758 :: d744_l1
private theorem d744_l0_ok : checkDesubChildren certSigmaS10Tbl st_2975 A0 0 T 0 d744_l0 = true := checkDesubChildren_cons_of d758_ok d744_l1_ok
private def d744 : DesubTree := BS 0 d744_l0
private theorem d744_ok : checkDesubTree certSigmaS10Tbl st_2975 A0 d744 = true := checkDesubTree_branchS_of rfl d744_l0_ok
private theorem st_2975_ok : ∃ st mv, certSigmaS10Tbl.get 2975 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2975) (mv := MD d744) rfl (checkSigmaMove_desub_of rfl d744_ok)

private def st_2976 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 7)
private def d759_tl : List DesubTree := [(DL 0)]
private theorem d759_tl_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 10 d759_tl = true := rfl
private def d760_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d760_tl_ok : checkDesubChildren certSigmaS10Tbl st_2976 (A0.setS 0 9) 1 F 4 d760_tl = true := rfl
private def d761_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 3700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0)]
private theorem d761_tl_ok : checkDesubChildren certSigmaS10Tbl st_2976 ((A0.setS 0 9).setP 1 3) 2 T 0 d761_tl = true := rfl
private def d761 : DesubTree := BS 2 d761_tl
private theorem d761_ok : checkDesubTree certSigmaS10Tbl st_2976 ((A0.setS 0 9).setP 1 3) d761 = true := checkDesubTree_branchS_of rfl d761_tl_ok
private def d760_l3 : List DesubTree := d761 :: d760_tl
private theorem d760_l3_ok : checkDesubChildren certSigmaS10Tbl st_2976 (A0.setS 0 9) 1 F 3 d760_l3 = true := checkDesubChildren_cons_of d761_ok d760_tl_ok
private def d762 : DesubTree := (DG 2 1)
private theorem d762_ok : checkDesubTree certSigmaS10Tbl st_2976 ((A0.setS 0 9).setP 1 2) d762 = true := rfl
private def d760_l2 : List DesubTree := d762 :: d760_l3
private theorem d760_l2_ok : checkDesubChildren certSigmaS10Tbl st_2976 (A0.setS 0 9) 1 F 2 d760_l2 = true := checkDesubChildren_cons_of d762_ok d760_l3_ok
private def d763 : DesubTree := (DG 2 1)
private theorem d763_ok : checkDesubTree certSigmaS10Tbl st_2976 ((A0.setS 0 9).setP 1 1) d763 = true := rfl
private def d760_l1 : List DesubTree := d763 :: d760_l2
private theorem d760_l1_ok : checkDesubChildren certSigmaS10Tbl st_2976 (A0.setS 0 9) 1 F 1 d760_l1 = true := checkDesubChildren_cons_of d763_ok d760_l2_ok
private def d764 : DesubTree := (DG 2 1)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl st_2976 ((A0.setS 0 9).setP 1 0) d764 = true := rfl
private def d760_l0 : List DesubTree := d764 :: d760_l1
private theorem d760_l0_ok : checkDesubChildren certSigmaS10Tbl st_2976 (A0.setS 0 9) 1 F 0 d760_l0 = true := checkDesubChildren_cons_of d764_ok d760_l1_ok
private def d760 : DesubTree := BP 1 d760_l0
private theorem d760_ok : checkDesubTree certSigmaS10Tbl st_2976 (A0.setS 0 9) d760 = true := checkDesubTree_branchP_of rfl d760_l0_ok
private def d759_l9 : List DesubTree := d760 :: d759_tl
private theorem d759_l9_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 9 d759_l9 = true := checkDesubChildren_cons_of d760_ok d759_tl_ok
private def d765 : DesubTree := (DL 0)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl st_2976 (A0.setS 0 8) d765 = true := rfl
private def d759_l8 : List DesubTree := d765 :: d759_l9
private theorem d759_l8_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 8 d759_l8 = true := checkDesubChildren_cons_of d765_ok d759_l9_ok
private def d766 : DesubTree := (DL 0)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl st_2976 (A0.setS 0 7) d766 = true := rfl
private def d759_l7 : List DesubTree := d766 :: d759_l8
private theorem d759_l7_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 7 d759_l7 = true := checkDesubChildren_cons_of d766_ok d759_l8_ok
private def d767 : DesubTree := (DL 0)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl st_2976 (A0.setS 0 6) d767 = true := rfl
private def d759_l6 : List DesubTree := d767 :: d759_l7
private theorem d759_l6_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 6 d759_l6 = true := checkDesubChildren_cons_of d767_ok d759_l7_ok
private def d768 : DesubTree := (DL 0)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl st_2976 (A0.setS 0 5) d768 = true := rfl
private def d759_l5 : List DesubTree := d768 :: d759_l6
private theorem d759_l5_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 5 d759_l5 = true := checkDesubChildren_cons_of d768_ok d759_l6_ok
private def d769 : DesubTree := (DL 0)
private theorem d769_ok : checkDesubTree certSigmaS10Tbl st_2976 (A0.setS 0 4) d769 = true := rfl
private def d759_l4 : List DesubTree := d769 :: d759_l5
private theorem d759_l4_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 4 d759_l4 = true := checkDesubChildren_cons_of d769_ok d759_l5_ok
private def d770 : DesubTree := (DL 0)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl st_2976 (A0.setS 0 3) d770 = true := rfl
private def d759_l3 : List DesubTree := d770 :: d759_l4
private theorem d759_l3_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 3 d759_l3 = true := checkDesubChildren_cons_of d770_ok d759_l4_ok
private def d771 : DesubTree := (DL 0)
private theorem d771_ok : checkDesubTree certSigmaS10Tbl st_2976 (A0.setS 0 2) d771 = true := rfl
private def d759_l2 : List DesubTree := d771 :: d759_l3
private theorem d759_l2_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 2 d759_l2 = true := checkDesubChildren_cons_of d771_ok d759_l3_ok
private def d772 : DesubTree := (DL 0)
private theorem d772_ok : checkDesubTree certSigmaS10Tbl st_2976 (A0.setS 0 1) d772 = true := rfl
private def d759_l1 : List DesubTree := d772 :: d759_l2
private theorem d759_l1_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 1 d759_l1 = true := checkDesubChildren_cons_of d772_ok d759_l2_ok
private def d773 : DesubTree := (DL 0)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl st_2976 (A0.setS 0 0) d773 = true := rfl
private def d759_l0 : List DesubTree := d773 :: d759_l1
private theorem d759_l0_ok : checkDesubChildren certSigmaS10Tbl st_2976 A0 0 T 0 d759_l0 = true := checkDesubChildren_cons_of d773_ok d759_l1_ok
private def d759 : DesubTree := BS 0 d759_l0
private theorem d759_ok : checkDesubTree certSigmaS10Tbl st_2976 A0 d759 = true := checkDesubTree_branchS_of rfl d759_l0_ok
private theorem st_2976_ok : ∃ st mv, certSigmaS10Tbl.get 2976 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2976) (mv := MD d759) rfl (checkSigmaMove_desub_of rfl d759_ok)

private def st_2977 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d774_tl : List DesubTree := [(DL 0)]
private theorem d774_tl_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 10 d774_tl = true := rfl
private def d775_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d775_tl_ok : checkDesubChildren certSigmaS10Tbl st_2977 (A0.setS 0 9) 1 F 4 d775_tl = true := rfl
private def d776_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 3626 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d776_tl_ok : checkDesubChildren certSigmaS10Tbl st_2977 ((A0.setS 0 9).setP 1 3) 2 T 0 d776_tl = true := rfl
private def d776 : DesubTree := BS 2 d776_tl
private theorem d776_ok : checkDesubTree certSigmaS10Tbl st_2977 ((A0.setS 0 9).setP 1 3) d776 = true := checkDesubTree_branchS_of rfl d776_tl_ok
private def d775_l3 : List DesubTree := d776 :: d775_tl
private theorem d775_l3_ok : checkDesubChildren certSigmaS10Tbl st_2977 (A0.setS 0 9) 1 F 3 d775_l3 = true := checkDesubChildren_cons_of d776_ok d775_tl_ok
private def d777 : DesubTree := (DG 2 1)
private theorem d777_ok : checkDesubTree certSigmaS10Tbl st_2977 ((A0.setS 0 9).setP 1 2) d777 = true := rfl
private def d775_l2 : List DesubTree := d777 :: d775_l3
private theorem d775_l2_ok : checkDesubChildren certSigmaS10Tbl st_2977 (A0.setS 0 9) 1 F 2 d775_l2 = true := checkDesubChildren_cons_of d777_ok d775_l3_ok
private def d778 : DesubTree := (DG 2 1)
private theorem d778_ok : checkDesubTree certSigmaS10Tbl st_2977 ((A0.setS 0 9).setP 1 1) d778 = true := rfl
private def d775_l1 : List DesubTree := d778 :: d775_l2
private theorem d775_l1_ok : checkDesubChildren certSigmaS10Tbl st_2977 (A0.setS 0 9) 1 F 1 d775_l1 = true := checkDesubChildren_cons_of d778_ok d775_l2_ok
private def d779 : DesubTree := (DG 2 1)
private theorem d779_ok : checkDesubTree certSigmaS10Tbl st_2977 ((A0.setS 0 9).setP 1 0) d779 = true := rfl
private def d775_l0 : List DesubTree := d779 :: d775_l1
private theorem d775_l0_ok : checkDesubChildren certSigmaS10Tbl st_2977 (A0.setS 0 9) 1 F 0 d775_l0 = true := checkDesubChildren_cons_of d779_ok d775_l1_ok
private def d775 : DesubTree := BP 1 d775_l0
private theorem d775_ok : checkDesubTree certSigmaS10Tbl st_2977 (A0.setS 0 9) d775 = true := checkDesubTree_branchP_of rfl d775_l0_ok
private def d774_l9 : List DesubTree := d775 :: d774_tl
private theorem d774_l9_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 9 d774_l9 = true := checkDesubChildren_cons_of d775_ok d774_tl_ok
private def d780 : DesubTree := (DL 0)
private theorem d780_ok : checkDesubTree certSigmaS10Tbl st_2977 (A0.setS 0 8) d780 = true := rfl
private def d774_l8 : List DesubTree := d780 :: d774_l9
private theorem d774_l8_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 8 d774_l8 = true := checkDesubChildren_cons_of d780_ok d774_l9_ok
private def d781 : DesubTree := (DL 0)
private theorem d781_ok : checkDesubTree certSigmaS10Tbl st_2977 (A0.setS 0 7) d781 = true := rfl
private def d774_l7 : List DesubTree := d781 :: d774_l8
private theorem d774_l7_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 7 d774_l7 = true := checkDesubChildren_cons_of d781_ok d774_l8_ok
private def d782 : DesubTree := (DL 0)
private theorem d782_ok : checkDesubTree certSigmaS10Tbl st_2977 (A0.setS 0 6) d782 = true := rfl
private def d774_l6 : List DesubTree := d782 :: d774_l7
private theorem d774_l6_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 6 d774_l6 = true := checkDesubChildren_cons_of d782_ok d774_l7_ok
private def d783 : DesubTree := (DL 0)
private theorem d783_ok : checkDesubTree certSigmaS10Tbl st_2977 (A0.setS 0 5) d783 = true := rfl
private def d774_l5 : List DesubTree := d783 :: d774_l6
private theorem d774_l5_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 5 d774_l5 = true := checkDesubChildren_cons_of d783_ok d774_l6_ok
private def d784 : DesubTree := (DL 0)
private theorem d784_ok : checkDesubTree certSigmaS10Tbl st_2977 (A0.setS 0 4) d784 = true := rfl
private def d774_l4 : List DesubTree := d784 :: d774_l5
private theorem d774_l4_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 4 d774_l4 = true := checkDesubChildren_cons_of d784_ok d774_l5_ok
private def d785 : DesubTree := (DL 0)
private theorem d785_ok : checkDesubTree certSigmaS10Tbl st_2977 (A0.setS 0 3) d785 = true := rfl
private def d774_l3 : List DesubTree := d785 :: d774_l4
private theorem d774_l3_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 3 d774_l3 = true := checkDesubChildren_cons_of d785_ok d774_l4_ok
private def d786 : DesubTree := (DL 0)
private theorem d786_ok : checkDesubTree certSigmaS10Tbl st_2977 (A0.setS 0 2) d786 = true := rfl
private def d774_l2 : List DesubTree := d786 :: d774_l3
private theorem d774_l2_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 2 d774_l2 = true := checkDesubChildren_cons_of d786_ok d774_l3_ok
private def d787 : DesubTree := (DL 0)
private theorem d787_ok : checkDesubTree certSigmaS10Tbl st_2977 (A0.setS 0 1) d787 = true := rfl
private def d774_l1 : List DesubTree := d787 :: d774_l2
private theorem d774_l1_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 1 d774_l1 = true := checkDesubChildren_cons_of d787_ok d774_l2_ok
private def d788 : DesubTree := (DL 0)
private theorem d788_ok : checkDesubTree certSigmaS10Tbl st_2977 (A0.setS 0 0) d788 = true := rfl
private def d774_l0 : List DesubTree := d788 :: d774_l1
private theorem d774_l0_ok : checkDesubChildren certSigmaS10Tbl st_2977 A0 0 T 0 d774_l0 = true := checkDesubChildren_cons_of d788_ok d774_l1_ok
private def d774 : DesubTree := BS 0 d774_l0
private theorem d774_ok : checkDesubTree certSigmaS10Tbl st_2977 A0 d774 = true := checkDesubTree_branchS_of rfl d774_l0_ok
private theorem st_2977_ok : ∃ st mv, certSigmaS10Tbl.get 2977 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2977) (mv := MD d774) rfl (checkSigmaMove_desub_of rfl d774_ok)

private def st_2978 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d789_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d789_tl_ok : checkDesubChildren certSigmaS10Tbl st_2978 A0 0 T 0 d789_tl = true := rfl
private def d789 : DesubTree := BS 0 d789_tl
private theorem d789_ok : checkDesubTree certSigmaS10Tbl st_2978 A0 d789 = true := checkDesubTree_branchS_of rfl d789_tl_ok
private theorem st_2978_ok : ∃ st mv, certSigmaS10Tbl.get 2978 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2978) (mv := MD d789) rfl (checkSigmaMove_desub_of rfl d789_ok)

private def st_2979 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d790_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d790_tl_ok : checkDesubChildren certSigmaS10Tbl st_2979 A0 2 T 2 d790_tl = true := rfl
private def d791_tl : List DesubTree := [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d791_tl_ok : checkDesubChildren certSigmaS10Tbl st_2979 (A0.setS 2 1) 1 F 4 d791_tl = true := rfl
private def d792_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 690 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d792_tl_ok : checkDesubChildren certSigmaS10Tbl st_2979 ((A0.setS 2 1).setP 1 3) 0 T 0 d792_tl = true := rfl
private def d792 : DesubTree := BS 0 d792_tl
private theorem d792_ok : checkDesubTree certSigmaS10Tbl st_2979 ((A0.setS 2 1).setP 1 3) d792 = true := checkDesubTree_branchS_of rfl d792_tl_ok
private def d791_l3 : List DesubTree := d792 :: d791_tl
private theorem d791_l3_ok : checkDesubChildren certSigmaS10Tbl st_2979 (A0.setS 2 1) 1 F 3 d791_l3 = true := checkDesubChildren_cons_of d792_ok d791_tl_ok
private def d793 : DesubTree := (DG 5 0)
private theorem d793_ok : checkDesubTree certSigmaS10Tbl st_2979 ((A0.setS 2 1).setP 1 2) d793 = true := rfl
private def d791_l2 : List DesubTree := d793 :: d791_l3
private theorem d791_l2_ok : checkDesubChildren certSigmaS10Tbl st_2979 (A0.setS 2 1) 1 F 2 d791_l2 = true := checkDesubChildren_cons_of d793_ok d791_l3_ok
private def d794 : DesubTree := (DG 5 0)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl st_2979 ((A0.setS 2 1).setP 1 1) d794 = true := rfl
private def d791_l1 : List DesubTree := d794 :: d791_l2
private theorem d791_l1_ok : checkDesubChildren certSigmaS10Tbl st_2979 (A0.setS 2 1) 1 F 1 d791_l1 = true := checkDesubChildren_cons_of d794_ok d791_l2_ok
private def d795 : DesubTree := (DG 5 0)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl st_2979 ((A0.setS 2 1).setP 1 0) d795 = true := rfl
private def d791_l0 : List DesubTree := d795 :: d791_l1
private theorem d791_l0_ok : checkDesubChildren certSigmaS10Tbl st_2979 (A0.setS 2 1) 1 F 0 d791_l0 = true := checkDesubChildren_cons_of d795_ok d791_l1_ok
private def d791 : DesubTree := BP 1 d791_l0
private theorem d791_ok : checkDesubTree certSigmaS10Tbl st_2979 (A0.setS 2 1) d791 = true := checkDesubTree_branchP_of rfl d791_l0_ok
private def d790_l1 : List DesubTree := d791 :: d790_tl
private theorem d790_l1_ok : checkDesubChildren certSigmaS10Tbl st_2979 A0 2 T 1 d790_l1 = true := checkDesubChildren_cons_of d791_ok d790_tl_ok
private def d796 : DesubTree := (DL 6)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl st_2979 (A0.setS 2 0) d796 = true := rfl
private def d790_l0 : List DesubTree := d796 :: d790_l1
private theorem d790_l0_ok : checkDesubChildren certSigmaS10Tbl st_2979 A0 2 T 0 d790_l0 = true := checkDesubChildren_cons_of d796_ok d790_l1_ok
private def d790 : DesubTree := BS 2 d790_l0
private theorem d790_ok : checkDesubTree certSigmaS10Tbl st_2979 A0 d790 = true := checkDesubTree_branchS_of rfl d790_l0_ok
private theorem st_2979_ok : ∃ st mv, certSigmaS10Tbl.get 2979 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2979) (mv := MD d790) rfl (checkSigmaMove_desub_of rfl d790_ok)

private def st_2980 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d797_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 769 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d797_tl_ok : checkDesubChildren certSigmaS10Tbl st_2980 A0 0 T 0 d797_tl = true := rfl
private def d797 : DesubTree := BS 0 d797_tl
private theorem d797_ok : checkDesubTree certSigmaS10Tbl st_2980 A0 d797 = true := checkDesubTree_branchS_of rfl d797_tl_ok
private theorem st_2980_ok : ∃ st mv, certSigmaS10Tbl.get 2980 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2980) (mv := MD d797) rfl (checkSigmaMove_desub_of rfl d797_ok)

private def st_2981 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d798_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3710 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d798_tl_ok : checkDesubChildren certSigmaS10Tbl st_2981 A0 0 T 0 d798_tl = true := rfl
private def d798 : DesubTree := BS 0 d798_tl
private theorem d798_ok : checkDesubTree certSigmaS10Tbl st_2981 A0 d798 = true := checkDesubTree_branchS_of rfl d798_tl_ok
private theorem st_2981_ok : ∃ st mv, certSigmaS10Tbl.get 2981 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2981) (mv := MD d798) rfl (checkSigmaMove_desub_of rfl d798_ok)

private def st_2982 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d799_tl : List DesubTree := [(DL 0)]
private theorem d799_tl_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 10 d799_tl = true := rfl
private def d800_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d800_tl_ok : checkDesubChildren certSigmaS10Tbl st_2982 (A0.setS 0 9) 2 F 4 d800_tl = true := rfl
private def d801_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3623 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d801_tl_ok : checkDesubChildren certSigmaS10Tbl st_2982 ((A0.setS 0 9).setP 2 3) 1 T 0 d801_tl = true := rfl
private def d801 : DesubTree := BS 1 d801_tl
private theorem d801_ok : checkDesubTree certSigmaS10Tbl st_2982 ((A0.setS 0 9).setP 2 3) d801 = true := checkDesubTree_branchS_of rfl d801_tl_ok
private def d800_l3 : List DesubTree := d801 :: d800_tl
private theorem d800_l3_ok : checkDesubChildren certSigmaS10Tbl st_2982 (A0.setS 0 9) 2 F 3 d800_l3 = true := checkDesubChildren_cons_of d801_ok d800_tl_ok
private def d802 : DesubTree := (DG 3 1)
private theorem d802_ok : checkDesubTree certSigmaS10Tbl st_2982 ((A0.setS 0 9).setP 2 2) d802 = true := rfl
private def d800_l2 : List DesubTree := d802 :: d800_l3
private theorem d800_l2_ok : checkDesubChildren certSigmaS10Tbl st_2982 (A0.setS 0 9) 2 F 2 d800_l2 = true := checkDesubChildren_cons_of d802_ok d800_l3_ok
private def d803 : DesubTree := (DG 3 1)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl st_2982 ((A0.setS 0 9).setP 2 1) d803 = true := rfl
private def d800_l1 : List DesubTree := d803 :: d800_l2
private theorem d800_l1_ok : checkDesubChildren certSigmaS10Tbl st_2982 (A0.setS 0 9) 2 F 1 d800_l1 = true := checkDesubChildren_cons_of d803_ok d800_l2_ok
private def d804 : DesubTree := (DG 3 1)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl st_2982 ((A0.setS 0 9).setP 2 0) d804 = true := rfl
private def d800_l0 : List DesubTree := d804 :: d800_l1
private theorem d800_l0_ok : checkDesubChildren certSigmaS10Tbl st_2982 (A0.setS 0 9) 2 F 0 d800_l0 = true := checkDesubChildren_cons_of d804_ok d800_l1_ok
private def d800 : DesubTree := BP 2 d800_l0
private theorem d800_ok : checkDesubTree certSigmaS10Tbl st_2982 (A0.setS 0 9) d800 = true := checkDesubTree_branchP_of rfl d800_l0_ok
private def d799_l9 : List DesubTree := d800 :: d799_tl
private theorem d799_l9_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 9 d799_l9 = true := checkDesubChildren_cons_of d800_ok d799_tl_ok
private def d805 : DesubTree := (DL 0)
private theorem d805_ok : checkDesubTree certSigmaS10Tbl st_2982 (A0.setS 0 8) d805 = true := rfl
private def d799_l8 : List DesubTree := d805 :: d799_l9
private theorem d799_l8_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 8 d799_l8 = true := checkDesubChildren_cons_of d805_ok d799_l9_ok
private def d806 : DesubTree := (DL 0)
private theorem d806_ok : checkDesubTree certSigmaS10Tbl st_2982 (A0.setS 0 7) d806 = true := rfl
private def d799_l7 : List DesubTree := d806 :: d799_l8
private theorem d799_l7_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 7 d799_l7 = true := checkDesubChildren_cons_of d806_ok d799_l8_ok
private def d807 : DesubTree := (DL 0)
private theorem d807_ok : checkDesubTree certSigmaS10Tbl st_2982 (A0.setS 0 6) d807 = true := rfl
private def d799_l6 : List DesubTree := d807 :: d799_l7
private theorem d799_l6_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 6 d799_l6 = true := checkDesubChildren_cons_of d807_ok d799_l7_ok
private def d808 : DesubTree := (DL 0)
private theorem d808_ok : checkDesubTree certSigmaS10Tbl st_2982 (A0.setS 0 5) d808 = true := rfl
private def d799_l5 : List DesubTree := d808 :: d799_l6
private theorem d799_l5_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 5 d799_l5 = true := checkDesubChildren_cons_of d808_ok d799_l6_ok
private def d809 : DesubTree := (DL 0)
private theorem d809_ok : checkDesubTree certSigmaS10Tbl st_2982 (A0.setS 0 4) d809 = true := rfl
private def d799_l4 : List DesubTree := d809 :: d799_l5
private theorem d799_l4_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 4 d799_l4 = true := checkDesubChildren_cons_of d809_ok d799_l5_ok
private def d810 : DesubTree := (DL 0)
private theorem d810_ok : checkDesubTree certSigmaS10Tbl st_2982 (A0.setS 0 3) d810 = true := rfl
private def d799_l3 : List DesubTree := d810 :: d799_l4
private theorem d799_l3_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 3 d799_l3 = true := checkDesubChildren_cons_of d810_ok d799_l4_ok
private def d811 : DesubTree := (DL 0)
private theorem d811_ok : checkDesubTree certSigmaS10Tbl st_2982 (A0.setS 0 2) d811 = true := rfl
private def d799_l2 : List DesubTree := d811 :: d799_l3
private theorem d799_l2_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 2 d799_l2 = true := checkDesubChildren_cons_of d811_ok d799_l3_ok
private def d812 : DesubTree := (DL 0)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl st_2982 (A0.setS 0 1) d812 = true := rfl
private def d799_l1 : List DesubTree := d812 :: d799_l2
private theorem d799_l1_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 1 d799_l1 = true := checkDesubChildren_cons_of d812_ok d799_l2_ok
private def d813 : DesubTree := (DL 0)
private theorem d813_ok : checkDesubTree certSigmaS10Tbl st_2982 (A0.setS 0 0) d813 = true := rfl
private def d799_l0 : List DesubTree := d813 :: d799_l1
private theorem d799_l0_ok : checkDesubChildren certSigmaS10Tbl st_2982 A0 0 T 0 d799_l0 = true := checkDesubChildren_cons_of d813_ok d799_l1_ok
private def d799 : DesubTree := BS 0 d799_l0
private theorem d799_ok : checkDesubTree certSigmaS10Tbl st_2982 A0 d799 = true := checkDesubTree_branchS_of rfl d799_l0_ok
private theorem st_2982_ok : ∃ st mv, certSigmaS10Tbl.get 2982 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2982) (mv := MD d799) rfl (checkSigmaMove_desub_of rfl d799_ok)

private def st_2983 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d814_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3649 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d814_tl_ok : checkDesubChildren certSigmaS10Tbl st_2983 A0 0 T 0 d814_tl = true := rfl
private def d814 : DesubTree := BS 0 d814_tl
private theorem d814_ok : checkDesubTree certSigmaS10Tbl st_2983 A0 d814 = true := checkDesubTree_branchS_of rfl d814_tl_ok
private theorem st_2983_ok : ∃ st mv, certSigmaS10Tbl.get 2983 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2983) (mv := MD d814) rfl (checkSigmaMove_desub_of rfl d814_ok)

private def st_2984 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d815_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DN (SW 1320 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d815_tl_ok : checkDesubChildren certSigmaS10Tbl st_2984 A0 0 T 0 d815_tl = true := rfl
private def d815 : DesubTree := BS 0 d815_tl
private theorem d815_ok : checkDesubTree certSigmaS10Tbl st_2984 A0 d815 = true := checkDesubTree_branchS_of rfl d815_tl_ok
private theorem st_2984_ok : ∃ st mv, certSigmaS10Tbl.get 2984 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2984) (mv := MD d815) rfl (checkSigmaMove_desub_of rfl d815_ok)

private def sl21 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3653 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS10Tbl 2985 sl21 = true := rfl

private def st_2986 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d816_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d816_tl_ok : checkDesubChildren certSigmaS10Tbl st_2986 A0 0 F 4 d816_tl = true := rfl
private def d817_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d817_tl_ok : checkDesubChildren certSigmaS10Tbl st_2986 (A0.setP 0 3) 2 T 2 d817_tl = true := rfl
private def d818_tl : List DesubTree := [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d818_tl_ok : checkDesubChildren certSigmaS10Tbl st_2986 ((A0.setP 0 3).setS 2 1) 1 F 0 d818_tl = true := rfl
private def d818 : DesubTree := BP 1 d818_tl
private theorem d818_ok : checkDesubTree certSigmaS10Tbl st_2986 ((A0.setP 0 3).setS 2 1) d818 = true := checkDesubTree_branchP_of rfl d818_tl_ok
private def d817_l1 : List DesubTree := d818 :: d817_tl
private theorem d817_l1_ok : checkDesubChildren certSigmaS10Tbl st_2986 (A0.setP 0 3) 2 T 1 d817_l1 = true := checkDesubChildren_cons_of d818_ok d817_tl_ok
private def d819 : DesubTree := (DG 3 0)
private theorem d819_ok : checkDesubTree certSigmaS10Tbl st_2986 ((A0.setP 0 3).setS 2 0) d819 = true := rfl
private def d817_l0 : List DesubTree := d819 :: d817_l1
private theorem d817_l0_ok : checkDesubChildren certSigmaS10Tbl st_2986 (A0.setP 0 3) 2 T 0 d817_l0 = true := checkDesubChildren_cons_of d819_ok d817_l1_ok
private def d817 : DesubTree := BS 2 d817_l0
private theorem d817_ok : checkDesubTree certSigmaS10Tbl st_2986 (A0.setP 0 3) d817 = true := checkDesubTree_branchS_of rfl d817_l0_ok
private def d816_l3 : List DesubTree := d817 :: d816_tl
private theorem d816_l3_ok : checkDesubChildren certSigmaS10Tbl st_2986 A0 0 F 3 d816_l3 = true := checkDesubChildren_cons_of d817_ok d816_tl_ok
private def d820 : DesubTree := (DR 0)
private theorem d820_ok : checkDesubTree certSigmaS10Tbl st_2986 (A0.setP 0 2) d820 = true := rfl
private def d816_l2 : List DesubTree := d820 :: d816_l3
private theorem d816_l2_ok : checkDesubChildren certSigmaS10Tbl st_2986 A0 0 F 2 d816_l2 = true := checkDesubChildren_cons_of d820_ok d816_l3_ok
private def d821 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d821_ok : checkDesubTree certSigmaS10Tbl st_2986 (A0.setP 0 1) d821 = true := rfl
private def d816_l1 : List DesubTree := d821 :: d816_l2
private theorem d816_l1_ok : checkDesubChildren certSigmaS10Tbl st_2986 A0 0 F 1 d816_l1 = true := checkDesubChildren_cons_of d821_ok d816_l2_ok
private def d822 : DesubTree := (DR 0)
private theorem d822_ok : checkDesubTree certSigmaS10Tbl st_2986 (A0.setP 0 0) d822 = true := rfl
private def d816_l0 : List DesubTree := d822 :: d816_l1
private theorem d816_l0_ok : checkDesubChildren certSigmaS10Tbl st_2986 A0 0 F 0 d816_l0 = true := checkDesubChildren_cons_of d822_ok d816_l1_ok
private def d816 : DesubTree := BP 0 d816_l0
private theorem d816_ok : checkDesubTree certSigmaS10Tbl st_2986 A0 d816 = true := checkDesubTree_branchP_of rfl d816_l0_ok
private theorem st_2986_ok : ∃ st mv, certSigmaS10Tbl.get 2986 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2986) (mv := MD d816) rfl (checkSigmaMove_desub_of rfl d816_ok)

private def st_2987 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d823_tl : List DesubTree := [(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 3631 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d823_tl_ok : checkDesubChildren certSigmaS10Tbl st_2987 A0 1 T 0 d823_tl = true := rfl
private def d823 : DesubTree := BS 1 d823_tl
private theorem d823_ok : checkDesubTree certSigmaS10Tbl st_2987 A0 d823 = true := checkDesubTree_branchS_of rfl d823_tl_ok
private theorem st_2987_ok : ∃ st mv, certSigmaS10Tbl.get 2987 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2987) (mv := MD d823) rfl (checkSigmaMove_desub_of rfl d823_ok)

private def st_2988 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d824_tl : List DesubTree := [(DL 0)]
private theorem d824_tl_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 10 d824_tl = true := rfl
private def d825_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d825_tl_ok : checkDesubChildren certSigmaS10Tbl st_2988 (A0.setS 0 9) 1 F 4 d825_tl = true := rfl
private def d826_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 900 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d826_tl_ok : checkDesubChildren certSigmaS10Tbl st_2988 ((A0.setS 0 9).setP 1 3) 2 T 0 d826_tl = true := rfl
private def d826 : DesubTree := BS 2 d826_tl
private theorem d826_ok : checkDesubTree certSigmaS10Tbl st_2988 ((A0.setS 0 9).setP 1 3) d826 = true := checkDesubTree_branchS_of rfl d826_tl_ok
private def d825_l3 : List DesubTree := d826 :: d825_tl
private theorem d825_l3_ok : checkDesubChildren certSigmaS10Tbl st_2988 (A0.setS 0 9) 1 F 3 d825_l3 = true := checkDesubChildren_cons_of d826_ok d825_tl_ok
private def d827 : DesubTree := (DG 2 1)
private theorem d827_ok : checkDesubTree certSigmaS10Tbl st_2988 ((A0.setS 0 9).setP 1 2) d827 = true := rfl
private def d825_l2 : List DesubTree := d827 :: d825_l3
private theorem d825_l2_ok : checkDesubChildren certSigmaS10Tbl st_2988 (A0.setS 0 9) 1 F 2 d825_l2 = true := checkDesubChildren_cons_of d827_ok d825_l3_ok
private def d828 : DesubTree := (DG 2 1)
private theorem d828_ok : checkDesubTree certSigmaS10Tbl st_2988 ((A0.setS 0 9).setP 1 1) d828 = true := rfl
private def d825_l1 : List DesubTree := d828 :: d825_l2
private theorem d825_l1_ok : checkDesubChildren certSigmaS10Tbl st_2988 (A0.setS 0 9) 1 F 1 d825_l1 = true := checkDesubChildren_cons_of d828_ok d825_l2_ok
private def d829 : DesubTree := (DG 2 1)
private theorem d829_ok : checkDesubTree certSigmaS10Tbl st_2988 ((A0.setS 0 9).setP 1 0) d829 = true := rfl
private def d825_l0 : List DesubTree := d829 :: d825_l1
private theorem d825_l0_ok : checkDesubChildren certSigmaS10Tbl st_2988 (A0.setS 0 9) 1 F 0 d825_l0 = true := checkDesubChildren_cons_of d829_ok d825_l1_ok
private def d825 : DesubTree := BP 1 d825_l0
private theorem d825_ok : checkDesubTree certSigmaS10Tbl st_2988 (A0.setS 0 9) d825 = true := checkDesubTree_branchP_of rfl d825_l0_ok
private def d824_l9 : List DesubTree := d825 :: d824_tl
private theorem d824_l9_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 9 d824_l9 = true := checkDesubChildren_cons_of d825_ok d824_tl_ok
private def d830 : DesubTree := (DL 0)
private theorem d830_ok : checkDesubTree certSigmaS10Tbl st_2988 (A0.setS 0 8) d830 = true := rfl
private def d824_l8 : List DesubTree := d830 :: d824_l9
private theorem d824_l8_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 8 d824_l8 = true := checkDesubChildren_cons_of d830_ok d824_l9_ok
private def d831 : DesubTree := (DL 0)
private theorem d831_ok : checkDesubTree certSigmaS10Tbl st_2988 (A0.setS 0 7) d831 = true := rfl
private def d824_l7 : List DesubTree := d831 :: d824_l8
private theorem d824_l7_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 7 d824_l7 = true := checkDesubChildren_cons_of d831_ok d824_l8_ok
private def d832 : DesubTree := (DL 0)
private theorem d832_ok : checkDesubTree certSigmaS10Tbl st_2988 (A0.setS 0 6) d832 = true := rfl
private def d824_l6 : List DesubTree := d832 :: d824_l7
private theorem d824_l6_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 6 d824_l6 = true := checkDesubChildren_cons_of d832_ok d824_l7_ok
private def d833 : DesubTree := (DL 0)
private theorem d833_ok : checkDesubTree certSigmaS10Tbl st_2988 (A0.setS 0 5) d833 = true := rfl
private def d824_l5 : List DesubTree := d833 :: d824_l6
private theorem d824_l5_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 5 d824_l5 = true := checkDesubChildren_cons_of d833_ok d824_l6_ok
private def d834 : DesubTree := (DL 0)
private theorem d834_ok : checkDesubTree certSigmaS10Tbl st_2988 (A0.setS 0 4) d834 = true := rfl
private def d824_l4 : List DesubTree := d834 :: d824_l5
private theorem d824_l4_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 4 d824_l4 = true := checkDesubChildren_cons_of d834_ok d824_l5_ok
private def d835 : DesubTree := (DL 0)
private theorem d835_ok : checkDesubTree certSigmaS10Tbl st_2988 (A0.setS 0 3) d835 = true := rfl
private def d824_l3 : List DesubTree := d835 :: d824_l4
private theorem d824_l3_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 3 d824_l3 = true := checkDesubChildren_cons_of d835_ok d824_l4_ok
private def d836 : DesubTree := (DL 0)
private theorem d836_ok : checkDesubTree certSigmaS10Tbl st_2988 (A0.setS 0 2) d836 = true := rfl
private def d824_l2 : List DesubTree := d836 :: d824_l3
private theorem d824_l2_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 2 d824_l2 = true := checkDesubChildren_cons_of d836_ok d824_l3_ok
private def d837 : DesubTree := (DL 0)
private theorem d837_ok : checkDesubTree certSigmaS10Tbl st_2988 (A0.setS 0 1) d837 = true := rfl
private def d824_l1 : List DesubTree := d837 :: d824_l2
private theorem d824_l1_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 1 d824_l1 = true := checkDesubChildren_cons_of d837_ok d824_l2_ok
private def d838 : DesubTree := (DL 0)
private theorem d838_ok : checkDesubTree certSigmaS10Tbl st_2988 (A0.setS 0 0) d838 = true := rfl
private def d824_l0 : List DesubTree := d838 :: d824_l1
private theorem d824_l0_ok : checkDesubChildren certSigmaS10Tbl st_2988 A0 0 T 0 d824_l0 = true := checkDesubChildren_cons_of d838_ok d824_l1_ok
private def d824 : DesubTree := BS 0 d824_l0
private theorem d824_ok : checkDesubTree certSigmaS10Tbl st_2988 A0 d824 = true := checkDesubTree_branchS_of rfl d824_l0_ok
private theorem st_2988_ok : ∃ st mv, certSigmaS10Tbl.get 2988 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2988) (mv := MD d824) rfl (checkSigmaMove_desub_of rfl d824_ok)

private def st_2989 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d839_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DL 4),(BP 1 [(DR 4),(DR 5),(DR 4),(DN (SW 3668 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d839_tl_ok : checkDesubChildren certSigmaS10Tbl st_2989 A0 0 T 0 d839_tl = true := rfl
private def d839 : DesubTree := BS 0 d839_tl
private theorem d839_ok : checkDesubTree certSigmaS10Tbl st_2989 A0 d839 = true := checkDesubTree_branchS_of rfl d839_tl_ok
private theorem st_2989_ok : ∃ st mv, certSigmaS10Tbl.get 2989 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2989) (mv := MD d839) rfl (checkSigmaMove_desub_of rfl d839_ok)

private def st_2990 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d840_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 3677 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d840_tl_ok : checkDesubChildren certSigmaS10Tbl st_2990 A0 0 T 0 d840_tl = true := rfl
private def d840 : DesubTree := BS 0 d840_tl
private theorem d840_ok : checkDesubTree certSigmaS10Tbl st_2990 A0 d840 = true := checkDesubTree_branchS_of rfl d840_tl_ok
private theorem st_2990_ok : ∃ st mv, certSigmaS10Tbl.get 2990 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2990) (mv := MD d840) rfl (checkSigmaMove_desub_of rfl d840_ok)

private def sl22 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3699 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS10Tbl 2991 sl22 = true := rfl

private def st_2992 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d841_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1311 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d841_tl_ok : checkDesubChildren certSigmaS10Tbl st_2992 A0 0 T 0 d841_tl = true := rfl
private def d841 : DesubTree := BS 0 d841_tl
private theorem d841_ok : checkDesubTree certSigmaS10Tbl st_2992 A0 d841 = true := checkDesubTree_branchS_of rfl d841_tl_ok
private theorem st_2992_ok : ∃ st mv, certSigmaS10Tbl.get 2992 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2992) (mv := MD d841) rfl (checkSigmaMove_desub_of rfl d841_ok)

private def st_2993 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d842_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d842_tl_ok : checkDesubChildren certSigmaS10Tbl st_2993 A0 2 T 2 d842_tl = true := rfl
private def d843_tl : List DesubTree := [(DR 3),(DR 3),(DR 3),(DR 3),(DR 3)]
private theorem d843_tl_ok : checkDesubChildren certSigmaS10Tbl st_2993 (A0.setS 2 1) 1 F 4 d843_tl = true := rfl
private def d844_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BP 2 [(DR 6),(DG 7 0),(DR 6),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 741 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d844_tl_ok : checkDesubChildren certSigmaS10Tbl st_2993 ((A0.setS 2 1).setP 1 3) 0 T 0 d844_tl = true := rfl
private def d844 : DesubTree := BS 0 d844_tl
private theorem d844_ok : checkDesubTree certSigmaS10Tbl st_2993 ((A0.setS 2 1).setP 1 3) d844 = true := checkDesubTree_branchS_of rfl d844_tl_ok
private def d843_l3 : List DesubTree := d844 :: d843_tl
private theorem d843_l3_ok : checkDesubChildren certSigmaS10Tbl st_2993 (A0.setS 2 1) 1 F 3 d843_l3 = true := checkDesubChildren_cons_of d844_ok d843_tl_ok
private def d845 : DesubTree := (DR 3)
private theorem d845_ok : checkDesubTree certSigmaS10Tbl st_2993 ((A0.setS 2 1).setP 1 2) d845 = true := rfl
private def d843_l2 : List DesubTree := d845 :: d843_l3
private theorem d843_l2_ok : checkDesubChildren certSigmaS10Tbl st_2993 (A0.setS 2 1) 1 F 2 d843_l2 = true := checkDesubChildren_cons_of d845_ok d843_l3_ok
private def d846 : DesubTree := (DG 5 0)
private theorem d846_ok : checkDesubTree certSigmaS10Tbl st_2993 ((A0.setS 2 1).setP 1 1) d846 = true := rfl
private def d843_l1 : List DesubTree := d846 :: d843_l2
private theorem d843_l1_ok : checkDesubChildren certSigmaS10Tbl st_2993 (A0.setS 2 1) 1 F 1 d843_l1 = true := checkDesubChildren_cons_of d846_ok d843_l2_ok
private def d847 : DesubTree := (DR 3)
private theorem d847_ok : checkDesubTree certSigmaS10Tbl st_2993 ((A0.setS 2 1).setP 1 0) d847 = true := rfl
private def d843_l0 : List DesubTree := d847 :: d843_l1
private theorem d843_l0_ok : checkDesubChildren certSigmaS10Tbl st_2993 (A0.setS 2 1) 1 F 0 d843_l0 = true := checkDesubChildren_cons_of d847_ok d843_l1_ok
private def d843 : DesubTree := BP 1 d843_l0
private theorem d843_ok : checkDesubTree certSigmaS10Tbl st_2993 (A0.setS 2 1) d843 = true := checkDesubTree_branchP_of rfl d843_l0_ok
private def d842_l1 : List DesubTree := d843 :: d842_tl
private theorem d842_l1_ok : checkDesubChildren certSigmaS10Tbl st_2993 A0 2 T 1 d842_l1 = true := checkDesubChildren_cons_of d843_ok d842_tl_ok
private def d848 : DesubTree := (DL 6)
private theorem d848_ok : checkDesubTree certSigmaS10Tbl st_2993 (A0.setS 2 0) d848 = true := rfl
private def d842_l0 : List DesubTree := d848 :: d842_l1
private theorem d842_l0_ok : checkDesubChildren certSigmaS10Tbl st_2993 A0 2 T 0 d842_l0 = true := checkDesubChildren_cons_of d848_ok d842_l1_ok
private def d842 : DesubTree := BS 2 d842_l0
private theorem d842_ok : checkDesubTree certSigmaS10Tbl st_2993 A0 d842 = true := checkDesubTree_branchS_of rfl d842_l0_ok
private theorem st_2993_ok : ∃ st mv, certSigmaS10Tbl.get 2993 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2993) (mv := MD d842) rfl (checkSigmaMove_desub_of rfl d842_ok)

private def st_2994 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def d849_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d849_tl_ok : checkDesubChildren certSigmaS10Tbl st_2994 A0 0 T 0 d849_tl = true := rfl
private def d849 : DesubTree := BS 0 d849_tl
private theorem d849_ok : checkDesubTree certSigmaS10Tbl st_2994 A0 d849 = true := checkDesubTree_branchS_of rfl d849_tl_ok
private theorem st_2994_ok : ∃ st mv, certSigmaS10Tbl.get 2994 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2994) (mv := MD d849) rfl (checkSigmaMove_desub_of rfl d849_ok)

private def st_2995 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def d850_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d850_tl_ok : checkDesubChildren certSigmaS10Tbl st_2995 A0 0 T 0 d850_tl = true := rfl
private def d850 : DesubTree := BS 0 d850_tl
private theorem d850_ok : checkDesubTree certSigmaS10Tbl st_2995 A0 d850 = true := checkDesubTree_branchS_of rfl d850_tl_ok
private theorem st_2995_ok : ∃ st mv, certSigmaS10Tbl.get 2995 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2995) (mv := MD d850) rfl (checkSigmaMove_desub_of rfl d850_ok)

private def st_2996 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d851_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1428 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d851_tl_ok : checkDesubChildren certSigmaS10Tbl st_2996 A0 0 T 0 d851_tl = true := rfl
private def d851 : DesubTree := BS 0 d851_tl
private theorem d851_ok : checkDesubTree certSigmaS10Tbl st_2996 A0 d851 = true := checkDesubTree_branchS_of rfl d851_tl_ok
private theorem st_2996_ok : ∃ st mv, certSigmaS10Tbl.get 2996 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2996) (mv := MD d851) rfl (checkSigmaMove_desub_of rfl d851_ok)

private def sl23 : List SigmaMove := [
  (MD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3655 0 0 0 0 [0,1,2,3,4])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS10Tbl 2997 sl23 = true := rfl

private def st_2998 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 15)
private def d852_tl : List DesubTree := [(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(BP 1 [(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DL 5),(DL 5),(DL 5)]
private theorem d852_tl_ok : checkDesubChildren certSigmaS10Tbl st_2998 A0 2 T 6 d852_tl = true := rfl
private def d853 : DesubTree := (DL 5)
private theorem d853_ok : checkDesubTree certSigmaS10Tbl st_2998 (A0.setS 2 5) d853 = true := rfl
private def d852_l5 : List DesubTree := d853 :: d852_tl
private theorem d852_l5_ok : checkDesubChildren certSigmaS10Tbl st_2998 A0 2 T 5 d852_l5 = true := checkDesubChildren_cons_of d853_ok d852_tl_ok
private def d854 : DesubTree := (BP 1 [(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d854_ok : checkDesubTree certSigmaS10Tbl st_2998 (A0.setS 2 4) d854 = true := rfl
private def d852_l4 : List DesubTree := d854 :: d852_l5
private theorem d852_l4_ok : checkDesubChildren certSigmaS10Tbl st_2998 A0 2 T 4 d852_l4 = true := checkDesubChildren_cons_of d854_ok d852_l5_ok
private def d855 : DesubTree := (DL 5)
private theorem d855_ok : checkDesubTree certSigmaS10Tbl st_2998 (A0.setS 2 3) d855 = true := rfl
private def d852_l3 : List DesubTree := d855 :: d852_l4
private theorem d852_l3_ok : checkDesubChildren certSigmaS10Tbl st_2998 A0 2 T 3 d852_l3 = true := checkDesubChildren_cons_of d855_ok d852_l4_ok
private def d856 : DesubTree := (DL 5)
private theorem d856_ok : checkDesubTree certSigmaS10Tbl st_2998 (A0.setS 2 2) d856 = true := rfl
private def d852_l2 : List DesubTree := d856 :: d852_l3
private theorem d852_l2_ok : checkDesubChildren certSigmaS10Tbl st_2998 A0 2 T 2 d852_l2 = true := checkDesubChildren_cons_of d856_ok d852_l3_ok
private def d857_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]
private theorem d857_tl_ok : checkDesubChildren certSigmaS10Tbl st_2998 (A0.setS 2 1) 1 F 4 d857_tl = true := rfl
private def d858_tl : List DesubTree := [(DG 0 1)]
private theorem d858_tl_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 10 d858_tl = true := rfl
private def d859_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d859_tl_ok : checkDesubChildren certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 9) 3 F 4 d859_tl = true := rfl
private def d860_tl : List DesubTree := [(DG 8 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DN (SW 663 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DL 7),(DL 7),(DG 8 1),(DL 7),(DG 8 1),(DG 8 1),(DL 7),(DL 7),(DL 7)]
private theorem d860_tl_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((((A0.setS 2 1).setP 1 3).setS 0 9).setP 3 3) 3 T 0 d860_tl = true := rfl
private def d860 : DesubTree := BS 3 d860_tl
private theorem d860_ok : checkDesubTree certSigmaS10Tbl st_2998 ((((A0.setS 2 1).setP 1 3).setS 0 9).setP 3 3) d860 = true := checkDesubTree_branchS_of rfl d860_tl_ok
private def d859_l3 : List DesubTree := d860 :: d859_tl
private theorem d859_l3_ok : checkDesubChildren certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 9) 3 F 3 d859_l3 = true := checkDesubChildren_cons_of d860_ok d859_tl_ok
private def d861 : DesubTree := (DG 2 1)
private theorem d861_ok : checkDesubTree certSigmaS10Tbl st_2998 ((((A0.setS 2 1).setP 1 3).setS 0 9).setP 3 2) d861 = true := rfl
private def d859_l2 : List DesubTree := d861 :: d859_l3
private theorem d859_l2_ok : checkDesubChildren certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 9) 3 F 2 d859_l2 = true := checkDesubChildren_cons_of d861_ok d859_l3_ok
private def d862 : DesubTree := (DG 2 1)
private theorem d862_ok : checkDesubTree certSigmaS10Tbl st_2998 ((((A0.setS 2 1).setP 1 3).setS 0 9).setP 3 1) d862 = true := rfl
private def d859_l1 : List DesubTree := d862 :: d859_l2
private theorem d859_l1_ok : checkDesubChildren certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 9) 3 F 1 d859_l1 = true := checkDesubChildren_cons_of d862_ok d859_l2_ok
private def d863 : DesubTree := (DG 2 1)
private theorem d863_ok : checkDesubTree certSigmaS10Tbl st_2998 ((((A0.setS 2 1).setP 1 3).setS 0 9).setP 3 0) d863 = true := rfl
private def d859_l0 : List DesubTree := d863 :: d859_l1
private theorem d859_l0_ok : checkDesubChildren certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 9) 3 F 0 d859_l0 = true := checkDesubChildren_cons_of d863_ok d859_l1_ok
private def d859 : DesubTree := BP 3 d859_l0
private theorem d859_ok : checkDesubTree certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 9) d859 = true := checkDesubTree_branchP_of rfl d859_l0_ok
private def d858_l9 : List DesubTree := d859 :: d858_tl
private theorem d858_l9_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 9 d858_l9 = true := checkDesubChildren_cons_of d859_ok d858_tl_ok
private def d864 : DesubTree := (DG 0 1)
private theorem d864_ok : checkDesubTree certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 8) d864 = true := rfl
private def d858_l8 : List DesubTree := d864 :: d858_l9
private theorem d858_l8_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 8 d858_l8 = true := checkDesubChildren_cons_of d864_ok d858_l9_ok
private def d865 : DesubTree := (DL 0)
private theorem d865_ok : checkDesubTree certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 7) d865 = true := rfl
private def d858_l7 : List DesubTree := d865 :: d858_l8
private theorem d858_l7_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 7 d858_l7 = true := checkDesubChildren_cons_of d865_ok d858_l8_ok
private def d866 : DesubTree := (DG 0 1)
private theorem d866_ok : checkDesubTree certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 6) d866 = true := rfl
private def d858_l6 : List DesubTree := d866 :: d858_l7
private theorem d858_l6_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 6 d858_l6 = true := checkDesubChildren_cons_of d866_ok d858_l7_ok
private def d867 : DesubTree := (DG 0 1)
private theorem d867_ok : checkDesubTree certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 5) d867 = true := rfl
private def d858_l5 : List DesubTree := d867 :: d858_l6
private theorem d858_l5_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 5 d858_l5 = true := checkDesubChildren_cons_of d867_ok d858_l6_ok
private def d868 : DesubTree := (DL 0)
private theorem d868_ok : checkDesubTree certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 4) d868 = true := rfl
private def d858_l4 : List DesubTree := d868 :: d858_l5
private theorem d858_l4_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 4 d858_l4 = true := checkDesubChildren_cons_of d868_ok d858_l5_ok
private def d869 : DesubTree := (DG 0 1)
private theorem d869_ok : checkDesubTree certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 3) d869 = true := rfl
private def d858_l3 : List DesubTree := d869 :: d858_l4
private theorem d858_l3_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 3 d858_l3 = true := checkDesubChildren_cons_of d869_ok d858_l4_ok
private def d870 : DesubTree := (DG 0 1)
private theorem d870_ok : checkDesubTree certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 2) d870 = true := rfl
private def d858_l2 : List DesubTree := d870 :: d858_l3
private theorem d858_l2_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 2 d858_l2 = true := checkDesubChildren_cons_of d870_ok d858_l3_ok
private def d871 : DesubTree := (DL 0)
private theorem d871_ok : checkDesubTree certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 1) d871 = true := rfl
private def d858_l1 : List DesubTree := d871 :: d858_l2
private theorem d858_l1_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 1 d858_l1 = true := checkDesubChildren_cons_of d871_ok d858_l2_ok
private def d872 : DesubTree := (DL 0)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl st_2998 (((A0.setS 2 1).setP 1 3).setS 0 0) d872 = true := rfl
private def d858_l0 : List DesubTree := d872 :: d858_l1
private theorem d858_l0_ok : checkDesubChildren certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) 0 T 0 d858_l0 = true := checkDesubChildren_cons_of d872_ok d858_l1_ok
private def d858 : DesubTree := BS 0 d858_l0
private theorem d858_ok : checkDesubTree certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 3) d858 = true := checkDesubTree_branchS_of rfl d858_l0_ok
private def d857_l3 : List DesubTree := d858 :: d857_tl
private theorem d857_l3_ok : checkDesubChildren certSigmaS10Tbl st_2998 (A0.setS 2 1) 1 F 3 d857_l3 = true := checkDesubChildren_cons_of d858_ok d857_tl_ok
private def d873 : DesubTree := (DG 4 0)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 2) d873 = true := rfl
private def d857_l2 : List DesubTree := d873 :: d857_l3
private theorem d857_l2_ok : checkDesubChildren certSigmaS10Tbl st_2998 (A0.setS 2 1) 1 F 2 d857_l2 = true := checkDesubChildren_cons_of d873_ok d857_l3_ok
private def d874 : DesubTree := (DG 4 0)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 1) d874 = true := rfl
private def d857_l1 : List DesubTree := d874 :: d857_l2
private theorem d857_l1_ok : checkDesubChildren certSigmaS10Tbl st_2998 (A0.setS 2 1) 1 F 1 d857_l1 = true := checkDesubChildren_cons_of d874_ok d857_l2_ok
private def d875 : DesubTree := (DG 4 0)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl st_2998 ((A0.setS 2 1).setP 1 0) d875 = true := rfl
private def d857_l0 : List DesubTree := d875 :: d857_l1
private theorem d857_l0_ok : checkDesubChildren certSigmaS10Tbl st_2998 (A0.setS 2 1) 1 F 0 d857_l0 = true := checkDesubChildren_cons_of d875_ok d857_l1_ok
private def d857 : DesubTree := BP 1 d857_l0
private theorem d857_ok : checkDesubTree certSigmaS10Tbl st_2998 (A0.setS 2 1) d857 = true := checkDesubTree_branchP_of rfl d857_l0_ok
private def d852_l1 : List DesubTree := d857 :: d852_l2
private theorem d852_l1_ok : checkDesubChildren certSigmaS10Tbl st_2998 A0 2 T 1 d852_l1 = true := checkDesubChildren_cons_of d857_ok d852_l2_ok
private def d876 : DesubTree := (BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d876_ok : checkDesubTree certSigmaS10Tbl st_2998 (A0.setS 2 0) d876 = true := rfl
private def d852_l0 : List DesubTree := d876 :: d852_l1
private theorem d852_l0_ok : checkDesubChildren certSigmaS10Tbl st_2998 A0 2 T 0 d852_l0 = true := checkDesubChildren_cons_of d876_ok d852_l1_ok
private def d852 : DesubTree := BS 2 d852_l0
private theorem d852_ok : checkDesubTree certSigmaS10Tbl st_2998 A0 d852 = true := checkDesubTree_branchS_of rfl d852_l0_ok
private theorem st_2998_ok : ∃ st mv, certSigmaS10Tbl.get 2998 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2998) (mv := MD d852) rfl (checkSigmaMove_desub_of rfl d852_ok)

private def st_2999 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d877_tl : List DesubTree := [(DL 0)]
private theorem d877_tl_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 10 d877_tl = true := rfl
private def d878_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d878_tl_ok : checkDesubChildren certSigmaS10Tbl st_2999 (A0.setS 0 9) 1 F 4 d878_tl = true := rfl
private def d879_tl : List DesubTree := [(DG 5 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 5 1),(DG 5 1),(DG 5 1),(DN (SW 3659 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]
private theorem d879_tl_ok : checkDesubChildren certSigmaS10Tbl st_2999 ((A0.setS 0 9).setP 1 3) 2 T 0 d879_tl = true := rfl
private def d879 : DesubTree := BS 2 d879_tl
private theorem d879_ok : checkDesubTree certSigmaS10Tbl st_2999 ((A0.setS 0 9).setP 1 3) d879 = true := checkDesubTree_branchS_of rfl d879_tl_ok
private def d878_l3 : List DesubTree := d879 :: d878_tl
private theorem d878_l3_ok : checkDesubChildren certSigmaS10Tbl st_2999 (A0.setS 0 9) 1 F 3 d878_l3 = true := checkDesubChildren_cons_of d879_ok d878_tl_ok
private def d880 : DesubTree := (DG 2 1)
private theorem d880_ok : checkDesubTree certSigmaS10Tbl st_2999 ((A0.setS 0 9).setP 1 2) d880 = true := rfl
private def d878_l2 : List DesubTree := d880 :: d878_l3
private theorem d878_l2_ok : checkDesubChildren certSigmaS10Tbl st_2999 (A0.setS 0 9) 1 F 2 d878_l2 = true := checkDesubChildren_cons_of d880_ok d878_l3_ok
private def d881 : DesubTree := (DG 2 1)
private theorem d881_ok : checkDesubTree certSigmaS10Tbl st_2999 ((A0.setS 0 9).setP 1 1) d881 = true := rfl
private def d878_l1 : List DesubTree := d881 :: d878_l2
private theorem d878_l1_ok : checkDesubChildren certSigmaS10Tbl st_2999 (A0.setS 0 9) 1 F 1 d878_l1 = true := checkDesubChildren_cons_of d881_ok d878_l2_ok
private def d882 : DesubTree := (DG 2 1)
private theorem d882_ok : checkDesubTree certSigmaS10Tbl st_2999 ((A0.setS 0 9).setP 1 0) d882 = true := rfl
private def d878_l0 : List DesubTree := d882 :: d878_l1
private theorem d878_l0_ok : checkDesubChildren certSigmaS10Tbl st_2999 (A0.setS 0 9) 1 F 0 d878_l0 = true := checkDesubChildren_cons_of d882_ok d878_l1_ok
private def d878 : DesubTree := BP 1 d878_l0
private theorem d878_ok : checkDesubTree certSigmaS10Tbl st_2999 (A0.setS 0 9) d878 = true := checkDesubTree_branchP_of rfl d878_l0_ok
private def d877_l9 : List DesubTree := d878 :: d877_tl
private theorem d877_l9_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 9 d877_l9 = true := checkDesubChildren_cons_of d878_ok d877_tl_ok
private def d883 : DesubTree := (DL 0)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl st_2999 (A0.setS 0 8) d883 = true := rfl
private def d877_l8 : List DesubTree := d883 :: d877_l9
private theorem d877_l8_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 8 d877_l8 = true := checkDesubChildren_cons_of d883_ok d877_l9_ok
private def d884 : DesubTree := (DL 0)
private theorem d884_ok : checkDesubTree certSigmaS10Tbl st_2999 (A0.setS 0 7) d884 = true := rfl
private def d877_l7 : List DesubTree := d884 :: d877_l8
private theorem d877_l7_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 7 d877_l7 = true := checkDesubChildren_cons_of d884_ok d877_l8_ok
private def d885 : DesubTree := (DL 0)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl st_2999 (A0.setS 0 6) d885 = true := rfl
private def d877_l6 : List DesubTree := d885 :: d877_l7
private theorem d877_l6_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 6 d877_l6 = true := checkDesubChildren_cons_of d885_ok d877_l7_ok
private def d886 : DesubTree := (DL 0)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl st_2999 (A0.setS 0 5) d886 = true := rfl
private def d877_l5 : List DesubTree := d886 :: d877_l6
private theorem d877_l5_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 5 d877_l5 = true := checkDesubChildren_cons_of d886_ok d877_l6_ok
private def d887 : DesubTree := (DL 0)
private theorem d887_ok : checkDesubTree certSigmaS10Tbl st_2999 (A0.setS 0 4) d887 = true := rfl
private def d877_l4 : List DesubTree := d887 :: d877_l5
private theorem d877_l4_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 4 d877_l4 = true := checkDesubChildren_cons_of d887_ok d877_l5_ok
private def d888 : DesubTree := (DL 0)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl st_2999 (A0.setS 0 3) d888 = true := rfl
private def d877_l3 : List DesubTree := d888 :: d877_l4
private theorem d877_l3_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 3 d877_l3 = true := checkDesubChildren_cons_of d888_ok d877_l4_ok
private def d889 : DesubTree := (DL 0)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl st_2999 (A0.setS 0 2) d889 = true := rfl
private def d877_l2 : List DesubTree := d889 :: d877_l3
private theorem d877_l2_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 2 d877_l2 = true := checkDesubChildren_cons_of d889_ok d877_l3_ok
private def d890 : DesubTree := (DL 0)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl st_2999 (A0.setS 0 1) d890 = true := rfl
private def d877_l1 : List DesubTree := d890 :: d877_l2
private theorem d877_l1_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 1 d877_l1 = true := checkDesubChildren_cons_of d890_ok d877_l2_ok
private def d891 : DesubTree := (DL 0)
private theorem d891_ok : checkDesubTree certSigmaS10Tbl st_2999 (A0.setS 0 0) d891 = true := rfl
private def d877_l0 : List DesubTree := d891 :: d877_l1
private theorem d877_l0_ok : checkDesubChildren certSigmaS10Tbl st_2999 A0 0 T 0 d877_l0 = true := checkDesubChildren_cons_of d891_ok d877_l1_ok
private def d877 : DesubTree := BS 0 d877_l0
private theorem d877_ok : checkDesubTree certSigmaS10Tbl st_2999 A0 d877 = true := checkDesubTree_branchS_of rfl d877_l0_ok
private theorem st_2999_ok : ∃ st mv, certSigmaS10Tbl.get 2999 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2999) (mv := MD d877) rfl (checkSigmaMove_desub_of rfl d877_ok)

private def st_3000 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d892_tl : List DesubTree := [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]
private theorem d892_tl_ok : checkDesubChildren certSigmaS10Tbl st_3000 A0 1 T 2 d892_tl = true := rfl
private def d893_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d893_tl_ok : checkDesubChildren certSigmaS10Tbl st_3000 (A0.setS 1 1) 0 F 4 d893_tl = true := rfl
private def d894_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(BS 2 [(DL 6),(BP 1 [(DR 3),(DG 5 0),(DR 3),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DL 0)]),(DR 3),(DR 3),(DR 3),(DR 3),(DR 3)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d894_tl_ok : checkDesubChildren certSigmaS10Tbl st_3000 ((A0.setS 1 1).setP 0 3) 2 F 0 d894_tl = true := rfl
private def d894 : DesubTree := BP 2 d894_tl
private theorem d894_ok : checkDesubTree certSigmaS10Tbl st_3000 ((A0.setS 1 1).setP 0 3) d894 = true := checkDesubTree_branchP_of rfl d894_tl_ok
private def d893_l3 : List DesubTree := d894 :: d893_tl
private theorem d893_l3_ok : checkDesubChildren certSigmaS10Tbl st_3000 (A0.setS 1 1) 0 F 3 d893_l3 = true := checkDesubChildren_cons_of d894_ok d893_tl_ok
private def d895 : DesubTree := (DR 0)
private theorem d895_ok : checkDesubTree certSigmaS10Tbl st_3000 ((A0.setS 1 1).setP 0 2) d895 = true := rfl
private def d893_l2 : List DesubTree := d895 :: d893_l3
private theorem d893_l2_ok : checkDesubChildren certSigmaS10Tbl st_3000 (A0.setS 1 1) 0 F 2 d893_l2 = true := checkDesubChildren_cons_of d895_ok d893_l3_ok
private def d896 : DesubTree := (DG 2 0)
private theorem d896_ok : checkDesubTree certSigmaS10Tbl st_3000 ((A0.setS 1 1).setP 0 1) d896 = true := rfl
private def d893_l1 : List DesubTree := d896 :: d893_l2
private theorem d893_l1_ok : checkDesubChildren certSigmaS10Tbl st_3000 (A0.setS 1 1) 0 F 1 d893_l1 = true := checkDesubChildren_cons_of d896_ok d893_l2_ok
private def d897 : DesubTree := (DR 0)
private theorem d897_ok : checkDesubTree certSigmaS10Tbl st_3000 ((A0.setS 1 1).setP 0 0) d897 = true := rfl
private def d893_l0 : List DesubTree := d897 :: d893_l1
private theorem d893_l0_ok : checkDesubChildren certSigmaS10Tbl st_3000 (A0.setS 1 1) 0 F 0 d893_l0 = true := checkDesubChildren_cons_of d897_ok d893_l1_ok
private def d893 : DesubTree := BP 0 d893_l0
private theorem d893_ok : checkDesubTree certSigmaS10Tbl st_3000 (A0.setS 1 1) d893 = true := checkDesubTree_branchP_of rfl d893_l0_ok
private def d892_l1 : List DesubTree := d893 :: d892_tl
private theorem d892_l1_ok : checkDesubChildren certSigmaS10Tbl st_3000 A0 1 T 1 d892_l1 = true := checkDesubChildren_cons_of d893_ok d892_tl_ok
private def d898 : DesubTree := (DL 3)
private theorem d898_ok : checkDesubTree certSigmaS10Tbl st_3000 (A0.setS 1 0) d898 = true := rfl
private def d892_l0 : List DesubTree := d898 :: d892_l1
private theorem d892_l0_ok : checkDesubChildren certSigmaS10Tbl st_3000 A0 1 T 0 d892_l0 = true := checkDesubChildren_cons_of d898_ok d892_l1_ok
private def d892 : DesubTree := BS 1 d892_l0
private theorem d892_ok : checkDesubTree certSigmaS10Tbl st_3000 A0 d892 = true := checkDesubTree_branchS_of rfl d892_l0_ok
private theorem st_3000_ok : ∃ st mv, certSigmaS10Tbl.get 3000 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3000) (mv := MD d892) rfl (checkSigmaMove_desub_of rfl d892_ok)

private def st_3001 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d899_tl : List DesubTree := [(DL 0)]
private theorem d899_tl_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 10 d899_tl = true := rfl
private def d900_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d900_tl_ok : checkDesubChildren certSigmaS10Tbl st_3001 (A0.setS 0 9) 2 F 4 d900_tl = true := rfl
private def d901_tl : List DesubTree := [(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3625 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d901_tl_ok : checkDesubChildren certSigmaS10Tbl st_3001 ((A0.setS 0 9).setP 2 3) 1 T 0 d901_tl = true := rfl
private def d901 : DesubTree := BS 1 d901_tl
private theorem d901_ok : checkDesubTree certSigmaS10Tbl st_3001 ((A0.setS 0 9).setP 2 3) d901 = true := checkDesubTree_branchS_of rfl d901_tl_ok
private def d900_l3 : List DesubTree := d901 :: d900_tl
private theorem d900_l3_ok : checkDesubChildren certSigmaS10Tbl st_3001 (A0.setS 0 9) 2 F 3 d900_l3 = true := checkDesubChildren_cons_of d901_ok d900_tl_ok
private def d902 : DesubTree := (DG 3 1)
private theorem d902_ok : checkDesubTree certSigmaS10Tbl st_3001 ((A0.setS 0 9).setP 2 2) d902 = true := rfl
private def d900_l2 : List DesubTree := d902 :: d900_l3
private theorem d900_l2_ok : checkDesubChildren certSigmaS10Tbl st_3001 (A0.setS 0 9) 2 F 2 d900_l2 = true := checkDesubChildren_cons_of d902_ok d900_l3_ok
private def d903 : DesubTree := (DG 3 1)
private theorem d903_ok : checkDesubTree certSigmaS10Tbl st_3001 ((A0.setS 0 9).setP 2 1) d903 = true := rfl
private def d900_l1 : List DesubTree := d903 :: d900_l2
private theorem d900_l1_ok : checkDesubChildren certSigmaS10Tbl st_3001 (A0.setS 0 9) 2 F 1 d900_l1 = true := checkDesubChildren_cons_of d903_ok d900_l2_ok
private def d904 : DesubTree := (DG 3 1)
private theorem d904_ok : checkDesubTree certSigmaS10Tbl st_3001 ((A0.setS 0 9).setP 2 0) d904 = true := rfl
private def d900_l0 : List DesubTree := d904 :: d900_l1
private theorem d900_l0_ok : checkDesubChildren certSigmaS10Tbl st_3001 (A0.setS 0 9) 2 F 0 d900_l0 = true := checkDesubChildren_cons_of d904_ok d900_l1_ok
private def d900 : DesubTree := BP 2 d900_l0
private theorem d900_ok : checkDesubTree certSigmaS10Tbl st_3001 (A0.setS 0 9) d900 = true := checkDesubTree_branchP_of rfl d900_l0_ok
private def d899_l9 : List DesubTree := d900 :: d899_tl
private theorem d899_l9_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 9 d899_l9 = true := checkDesubChildren_cons_of d900_ok d899_tl_ok
private def d905 : DesubTree := (DL 0)
private theorem d905_ok : checkDesubTree certSigmaS10Tbl st_3001 (A0.setS 0 8) d905 = true := rfl
private def d899_l8 : List DesubTree := d905 :: d899_l9
private theorem d899_l8_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 8 d899_l8 = true := checkDesubChildren_cons_of d905_ok d899_l9_ok
private def d906 : DesubTree := (DL 0)
private theorem d906_ok : checkDesubTree certSigmaS10Tbl st_3001 (A0.setS 0 7) d906 = true := rfl
private def d899_l7 : List DesubTree := d906 :: d899_l8
private theorem d899_l7_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 7 d899_l7 = true := checkDesubChildren_cons_of d906_ok d899_l8_ok
private def d907 : DesubTree := (DL 0)
private theorem d907_ok : checkDesubTree certSigmaS10Tbl st_3001 (A0.setS 0 6) d907 = true := rfl
private def d899_l6 : List DesubTree := d907 :: d899_l7
private theorem d899_l6_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 6 d899_l6 = true := checkDesubChildren_cons_of d907_ok d899_l7_ok
private def d908 : DesubTree := (DL 0)
private theorem d908_ok : checkDesubTree certSigmaS10Tbl st_3001 (A0.setS 0 5) d908 = true := rfl
private def d899_l5 : List DesubTree := d908 :: d899_l6
private theorem d899_l5_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 5 d899_l5 = true := checkDesubChildren_cons_of d908_ok d899_l6_ok
private def d909 : DesubTree := (DL 0)
private theorem d909_ok : checkDesubTree certSigmaS10Tbl st_3001 (A0.setS 0 4) d909 = true := rfl
private def d899_l4 : List DesubTree := d909 :: d899_l5
private theorem d899_l4_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 4 d899_l4 = true := checkDesubChildren_cons_of d909_ok d899_l5_ok
private def d910 : DesubTree := (DL 0)
private theorem d910_ok : checkDesubTree certSigmaS10Tbl st_3001 (A0.setS 0 3) d910 = true := rfl
private def d899_l3 : List DesubTree := d910 :: d899_l4
private theorem d899_l3_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 3 d899_l3 = true := checkDesubChildren_cons_of d910_ok d899_l4_ok
private def d911 : DesubTree := (DL 0)
private theorem d911_ok : checkDesubTree certSigmaS10Tbl st_3001 (A0.setS 0 2) d911 = true := rfl
private def d899_l2 : List DesubTree := d911 :: d899_l3
private theorem d899_l2_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 2 d899_l2 = true := checkDesubChildren_cons_of d911_ok d899_l3_ok
private def d912 : DesubTree := (DL 0)
private theorem d912_ok : checkDesubTree certSigmaS10Tbl st_3001 (A0.setS 0 1) d912 = true := rfl
private def d899_l1 : List DesubTree := d912 :: d899_l2
private theorem d899_l1_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 1 d899_l1 = true := checkDesubChildren_cons_of d912_ok d899_l2_ok
private def d913 : DesubTree := (DL 0)
private theorem d913_ok : checkDesubTree certSigmaS10Tbl st_3001 (A0.setS 0 0) d913 = true := rfl
private def d899_l0 : List DesubTree := d913 :: d899_l1
private theorem d899_l0_ok : checkDesubChildren certSigmaS10Tbl st_3001 A0 0 T 0 d899_l0 = true := checkDesubChildren_cons_of d913_ok d899_l1_ok
private def d899 : DesubTree := BS 0 d899_l0
private theorem d899_ok : checkDesubTree certSigmaS10Tbl st_3001 A0 d899 = true := checkDesubTree_branchS_of rfl d899_l0_ok
private theorem st_3001_ok : ∃ st mv, certSigmaS10Tbl.get 3001 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3001) (mv := MD d899) rfl (checkSigmaMove_desub_of rfl d899_ok)

private def st_3002 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d914_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1431 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d914_tl_ok : checkDesubChildren certSigmaS10Tbl st_3002 A0 0 T 0 d914_tl = true := rfl
private def d914 : DesubTree := BS 0 d914_tl
private theorem d914_ok : checkDesubTree certSigmaS10Tbl st_3002 A0 d914 = true := checkDesubTree_branchS_of rfl d914_tl_ok
private theorem st_3002_ok : ∃ st mv, certSigmaS10Tbl.get 3002 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3002) (mv := MD d914) rfl (checkSigmaMove_desub_of rfl d914_ok)

private def st_3003 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 7)
private def d915_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d915_tl_ok : checkDesubChildren certSigmaS10Tbl st_3003 A0 1 T 2 d915_tl = true := rfl
private def d916_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d916_tl_ok : checkDesubChildren certSigmaS10Tbl st_3003 (A0.setS 1 1) 2 F 4 d916_tl = true := rfl
private def d917_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DG 3 1),(DL 0),(DG 3 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(BS 2 [(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d917_tl_ok : checkDesubChildren certSigmaS10Tbl st_3003 ((A0.setS 1 1).setP 2 3) 0 T 0 d917_tl = true := rfl
private def d917 : DesubTree := BS 0 d917_tl
private theorem d917_ok : checkDesubTree certSigmaS10Tbl st_3003 ((A0.setS 1 1).setP 2 3) d917 = true := checkDesubTree_branchS_of rfl d917_tl_ok
private def d916_l3 : List DesubTree := d917 :: d916_tl
private theorem d916_l3_ok : checkDesubChildren certSigmaS10Tbl st_3003 (A0.setS 1 1) 2 F 3 d916_l3 = true := checkDesubChildren_cons_of d917_ok d916_tl_ok
private def d918 : DesubTree := (DG 6 1)
private theorem d918_ok : checkDesubTree certSigmaS10Tbl st_3003 ((A0.setS 1 1).setP 2 2) d918 = true := rfl
private def d916_l2 : List DesubTree := d918 :: d916_l3
private theorem d916_l2_ok : checkDesubChildren certSigmaS10Tbl st_3003 (A0.setS 1 1) 2 F 2 d916_l2 = true := checkDesubChildren_cons_of d918_ok d916_l3_ok
private def d919 : DesubTree := (DG 6 1)
private theorem d919_ok : checkDesubTree certSigmaS10Tbl st_3003 ((A0.setS 1 1).setP 2 1) d919 = true := rfl
private def d916_l1 : List DesubTree := d919 :: d916_l2
private theorem d916_l1_ok : checkDesubChildren certSigmaS10Tbl st_3003 (A0.setS 1 1) 2 F 1 d916_l1 = true := checkDesubChildren_cons_of d919_ok d916_l2_ok
private def d920 : DesubTree := (DG 6 1)
private theorem d920_ok : checkDesubTree certSigmaS10Tbl st_3003 ((A0.setS 1 1).setP 2 0) d920 = true := rfl
private def d916_l0 : List DesubTree := d920 :: d916_l1
private theorem d916_l0_ok : checkDesubChildren certSigmaS10Tbl st_3003 (A0.setS 1 1) 2 F 0 d916_l0 = true := checkDesubChildren_cons_of d920_ok d916_l1_ok
private def d916 : DesubTree := BP 2 d916_l0
private theorem d916_ok : checkDesubTree certSigmaS10Tbl st_3003 (A0.setS 1 1) d916 = true := checkDesubTree_branchP_of rfl d916_l0_ok
private def d915_l1 : List DesubTree := d916 :: d915_tl
private theorem d915_l1_ok : checkDesubChildren certSigmaS10Tbl st_3003 A0 1 T 1 d915_l1 = true := checkDesubChildren_cons_of d916_ok d915_tl_ok
private def d921 : DesubTree := (DL 4)
private theorem d921_ok : checkDesubTree certSigmaS10Tbl st_3003 (A0.setS 1 0) d921 = true := rfl
private def d915_l0 : List DesubTree := d921 :: d915_l1
private theorem d915_l0_ok : checkDesubChildren certSigmaS10Tbl st_3003 A0 1 T 0 d915_l0 = true := checkDesubChildren_cons_of d921_ok d915_l1_ok
private def d915 : DesubTree := BS 1 d915_l0
private theorem d915_ok : checkDesubTree certSigmaS10Tbl st_3003 A0 d915 = true := checkDesubTree_branchS_of rfl d915_l0_ok
private theorem st_3003_ok : ∃ st mv, certSigmaS10Tbl.get 3003 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3003) (mv := MD d915) rfl (checkSigmaMove_desub_of rfl d915_ok)

private def st_3004 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def d922_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1317 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d922_tl_ok : checkDesubChildren certSigmaS10Tbl st_3004 A0 0 T 0 d922_tl = true := rfl
private def d922 : DesubTree := BS 0 d922_tl
private theorem d922_ok : checkDesubTree certSigmaS10Tbl st_3004 A0 d922 = true := checkDesubTree_branchS_of rfl d922_tl_ok
private theorem st_3004_ok : ∃ st mv, certSigmaS10Tbl.get 3004 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3004) (mv := MD d922) rfl (checkSigmaMove_desub_of rfl d922_ok)

theorem sigmaS10P33_ok :
    ∀ i, 2870 ≤ i → i < 3005 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2938
  · 
    by_cases h1 : i < 2904
    · 
      by_cases h2 : i < 2886
      · 
        by_cases h3 : i < 2878
        · 
          by_cases h4 : i < 2874
          · 
            by_cases h5 : i < 2872
            · 
              by_cases h6 : i < 2871
              · exact (by omega : 2870 = i) ▸ st_2870_ok
              · exact (by omega : 2871 = i) ▸ st_2871_ok
            · 
              by_cases h7 : i < 2873
              · exact (by omega : 2872 = i) ▸ st_2872_ok
              · exact (by omega : 2873 = i) ▸ st_2873_ok
          · 
            by_cases h8 : i < 2876
            · 
              by_cases h9 : i < 2875
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2875; omega)
              · exact (by omega : 2875 = i) ▸ st_2875_ok
            · 
              by_cases h10 : i < 2877
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2877; omega)
              · exact (by omega : 2877 = i) ▸ st_2877_ok
        · 
          by_cases h11 : i < 2882
          · 
            by_cases h12 : i < 2880
            · 
              by_cases h13 : i < 2879
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2879; omega)
              · exact (by omega : 2879 = i) ▸ st_2879_ok
            · 
              by_cases h14 : i < 2881
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2881; omega)
              · exact (by omega : 2881 = i) ▸ st_2881_ok
          · 
            by_cases h15 : i < 2884
            · 
              by_cases h16 : i < 2883
              · exact (by omega : 2882 = i) ▸ st_2882_ok
              · exact (by omega : 2883 = i) ▸ st_2883_ok
            · 
              by_cases h17 : i < 2885
              · exact (by omega : 2884 = i) ▸ st_2884_ok
              · exact (by omega : 2885 = i) ▸ st_2885_ok
      · 
        by_cases h18 : i < 2895
        · 
          by_cases h19 : i < 2890
          · 
            by_cases h20 : i < 2888
            · 
              by_cases h21 : i < 2887
              · exact (by omega : 2886 = i) ▸ st_2886_ok
              · exact (by omega : 2887 = i) ▸ st_2887_ok
            · 
              by_cases h22 : i < 2889
              · exact (by omega : 2888 = i) ▸ st_2888_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2890; omega)
          · 
            by_cases h23 : i < 2893
            · 
              by_cases h24 : i < 2891
              · exact (by omega : 2890 = i) ▸ st_2890_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2893; omega)
            · 
              by_cases h25 : i < 2894
              · exact (by omega : 2893 = i) ▸ st_2893_ok
              · exact (by omega : 2894 = i) ▸ st_2894_ok
        · 
          by_cases h26 : i < 2899
          · 
            by_cases h27 : i < 2897
            · 
              by_cases h28 : i < 2896
              · exact (by omega : 2895 = i) ▸ st_2895_ok
              · exact (by omega : 2896 = i) ▸ st_2896_ok
            · 
              by_cases h29 : i < 2898
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2898; omega)
              · exact (by omega : 2898 = i) ▸ st_2898_ok
          · 
            by_cases h30 : i < 2901
            · 
              by_cases h31 : i < 2900
              · exact (by omega : 2899 = i) ▸ st_2899_ok
              · exact (by omega : 2900 = i) ▸ st_2900_ok
            · 
              by_cases h32 : i < 2902
              · exact (by omega : 2901 = i) ▸ st_2901_ok
              · 
                by_cases h33 : i < 2903
                · exact (by omega : 2902 = i) ▸ st_2902_ok
                · exact (by omega : 2903 = i) ▸ st_2903_ok
    · 
      by_cases h34 : i < 2920
      · 
        by_cases h35 : i < 2912
        · 
          by_cases h36 : i < 2908
          · 
            by_cases h37 : i < 2906
            · 
              by_cases h38 : i < 2905
              · exact (by omega : 2904 = i) ▸ st_2904_ok
              · exact (by omega : 2905 = i) ▸ st_2905_ok
            · 
              by_cases h39 : i < 2907
              · exact (by omega : 2906 = i) ▸ st_2906_ok
              · exact (by omega : 2907 = i) ▸ st_2907_ok
          · 
            by_cases h40 : i < 2910
            · 
              by_cases h41 : i < 2909
              · exact (by omega : 2908 = i) ▸ st_2908_ok
              · exact (by omega : 2909 = i) ▸ st_2909_ok
            · 
              by_cases h42 : i < 2911
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2911; omega)
              · exact (by omega : 2911 = i) ▸ st_2911_ok
        · 
          by_cases h43 : i < 2916
          · 
            by_cases h44 : i < 2914
            · 
              by_cases h45 : i < 2913
              · exact (by omega : 2912 = i) ▸ st_2912_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2914; omega)
            · 
              by_cases h46 : i < 2915
              · exact (by omega : 2914 = i) ▸ st_2914_ok
              · exact (by omega : 2915 = i) ▸ st_2915_ok
          · 
            by_cases h47 : i < 2918
            · 
              by_cases h48 : i < 2917
              · exact (by omega : 2916 = i) ▸ st_2916_ok
              · exact (by omega : 2917 = i) ▸ st_2917_ok
            · 
              by_cases h49 : i < 2919
              · exact (by omega : 2918 = i) ▸ st_2918_ok
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2920; omega)
      · 
        by_cases h50 : i < 2928
        · 
          by_cases h51 : i < 2924
          · 
            by_cases h52 : i < 2922
            · 
              by_cases h53 : i < 2921
              · exact (by omega : 2920 = i) ▸ st_2920_ok
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2922; omega)
            · 
              by_cases h54 : i < 2923
              · exact (by omega : 2922 = i) ▸ st_2922_ok
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2924; omega)
          · 
            by_cases h55 : i < 2926
            · 
              by_cases h56 : i < 2925
              · exact (by omega : 2924 = i) ▸ st_2924_ok
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2926; omega)
            · 
              by_cases h57 : i < 2927
              · exact (by omega : 2926 = i) ▸ st_2926_ok
              · exact (by omega : 2927 = i) ▸ st_2927_ok
        · 
          by_cases h58 : i < 2932
          · 
            by_cases h59 : i < 2930
            · 
              by_cases h60 : i < 2929
              · exact (by omega : 2928 = i) ▸ st_2928_ok
              · exact (by omega : 2929 = i) ▸ st_2929_ok
            · 
              by_cases h61 : i < 2931
              · exact (by omega : 2930 = i) ▸ st_2930_ok
              · exact (by omega : 2931 = i) ▸ st_2931_ok
          · 
            by_cases h62 : i < 2934
            · 
              by_cases h63 : i < 2933
              · exact (by omega : 2932 = i) ▸ st_2932_ok
              · exact (by omega : 2933 = i) ▸ st_2933_ok
            · 
              by_cases h64 : i < 2935
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 2935; omega)
              · 
                by_cases h65 : i < 2936
                · exact (by omega : 2935 = i) ▸ st_2935_ok
                · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 2938; omega)
  · 
    by_cases h66 : i < 2971
    · 
      by_cases h67 : i < 2954
      · 
        by_cases h68 : i < 2946
        · 
          by_cases h69 : i < 2942
          · 
            by_cases h70 : i < 2940
            · 
              by_cases h71 : i < 2939
              · exact (by omega : 2938 = i) ▸ st_2938_ok
              · exact (by omega : 2939 = i) ▸ st_2939_ok
            · 
              by_cases h72 : i < 2941
              · exact (by omega : 2940 = i) ▸ st_2940_ok
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 2942; omega)
          · 
            by_cases h73 : i < 2944
            · 
              by_cases h74 : i < 2943
              · exact (by omega : 2942 = i) ▸ st_2942_ok
              · exact (by omega : 2943 = i) ▸ st_2943_ok
            · 
              by_cases h75 : i < 2945
              · exact (by omega : 2944 = i) ▸ st_2944_ok
              · exact (by omega : 2945 = i) ▸ st_2945_ok
        · 
          by_cases h76 : i < 2950
          · 
            by_cases h77 : i < 2948
            · 
              by_cases h78 : i < 2947
              · exact (by omega : 2946 = i) ▸ st_2946_ok
              · exact (by omega : 2947 = i) ▸ st_2947_ok
            · 
              by_cases h79 : i < 2949
              · exact (by omega : 2948 = i) ▸ st_2948_ok
              · exact (by omega : 2949 = i) ▸ st_2949_ok
          · 
            by_cases h80 : i < 2952
            · 
              by_cases h81 : i < 2951
              · exact (by omega : 2950 = i) ▸ st_2950_ok
              · exact (by omega : 2951 = i) ▸ st_2951_ok
            · 
              by_cases h82 : i < 2953
              · exact (by omega : 2952 = i) ▸ st_2952_ok
              · exact (by omega : 2953 = i) ▸ st_2953_ok
      · 
        by_cases h83 : i < 2962
        · 
          by_cases h84 : i < 2958
          · 
            by_cases h85 : i < 2956
            · 
              by_cases h86 : i < 2955
              · exact (by omega : 2954 = i) ▸ st_2954_ok
              · exact (by omega : 2955 = i) ▸ st_2955_ok
            · 
              by_cases h87 : i < 2957
              · exact (by omega : 2956 = i) ▸ st_2956_ok
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 2958; omega)
          · 
            by_cases h88 : i < 2960
            · 
              by_cases h89 : i < 2959
              · exact (by omega : 2958 = i) ▸ st_2958_ok
              · exact (by omega : 2959 = i) ▸ st_2959_ok
            · 
              by_cases h90 : i < 2961
              · exact (by omega : 2960 = i) ▸ st_2960_ok
              · exact (by omega : 2961 = i) ▸ st_2961_ok
        · 
          by_cases h91 : i < 2966
          · 
            by_cases h92 : i < 2964
            · 
              by_cases h93 : i < 2963
              · exact (by omega : 2962 = i) ▸ st_2962_ok
              · exact (by omega : 2963 = i) ▸ st_2963_ok
            · 
              by_cases h94 : i < 2965
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 2965; omega)
              · exact (by omega : 2965 = i) ▸ st_2965_ok
          · 
            by_cases h95 : i < 2968
            · 
              by_cases h96 : i < 2967
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 2967; omega)
              · exact (by omega : 2967 = i) ▸ st_2967_ok
            · 
              by_cases h97 : i < 2969
              · exact (by omega : 2968 = i) ▸ st_2968_ok
              · 
                by_cases h98 : i < 2970
                · exact (by omega : 2969 = i) ▸ st_2969_ok
                · exact (by omega : 2970 = i) ▸ st_2970_ok
    · 
      by_cases h99 : i < 2988
      · 
        by_cases h100 : i < 2979
        · 
          by_cases h101 : i < 2975
          · 
            by_cases h102 : i < 2973
            · 
              by_cases h103 : i < 2972
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 2972; omega)
              · exact (by omega : 2972 = i) ▸ st_2972_ok
            · 
              by_cases h104 : i < 2974
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 2974; omega)
              · exact (by omega : 2974 = i) ▸ st_2974_ok
          · 
            by_cases h105 : i < 2977
            · 
              by_cases h106 : i < 2976
              · exact (by omega : 2975 = i) ▸ st_2975_ok
              · exact (by omega : 2976 = i) ▸ st_2976_ok
            · 
              by_cases h107 : i < 2978
              · exact (by omega : 2977 = i) ▸ st_2977_ok
              · exact (by omega : 2978 = i) ▸ st_2978_ok
        · 
          by_cases h108 : i < 2983
          · 
            by_cases h109 : i < 2981
            · 
              by_cases h110 : i < 2980
              · exact (by omega : 2979 = i) ▸ st_2979_ok
              · exact (by omega : 2980 = i) ▸ st_2980_ok
            · 
              by_cases h111 : i < 2982
              · exact (by omega : 2981 = i) ▸ st_2981_ok
              · exact (by omega : 2982 = i) ▸ st_2982_ok
          · 
            by_cases h112 : i < 2985
            · 
              by_cases h113 : i < 2984
              · exact (by omega : 2983 = i) ▸ st_2983_ok
              · exact (by omega : 2984 = i) ▸ st_2984_ok
            · 
              by_cases h114 : i < 2986
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 2986; omega)
              · 
                by_cases h115 : i < 2987
                · exact (by omega : 2986 = i) ▸ st_2986_ok
                · exact (by omega : 2987 = i) ▸ st_2987_ok
      · 
        by_cases h116 : i < 2996
        · 
          by_cases h117 : i < 2992
          · 
            by_cases h118 : i < 2990
            · 
              by_cases h119 : i < 2989
              · exact (by omega : 2988 = i) ▸ st_2988_ok
              · exact (by omega : 2989 = i) ▸ st_2989_ok
            · 
              by_cases h120 : i < 2991
              · exact (by omega : 2990 = i) ▸ st_2990_ok
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 2992; omega)
          · 
            by_cases h121 : i < 2994
            · 
              by_cases h122 : i < 2993
              · exact (by omega : 2992 = i) ▸ st_2992_ok
              · exact (by omega : 2993 = i) ▸ st_2993_ok
            · 
              by_cases h123 : i < 2995
              · exact (by omega : 2994 = i) ▸ st_2994_ok
              · exact (by omega : 2995 = i) ▸ st_2995_ok
        · 
          by_cases h124 : i < 3000
          · 
            by_cases h125 : i < 2998
            · 
              by_cases h126 : i < 2997
              · exact (by omega : 2996 = i) ▸ st_2996_ok
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 2998; omega)
            · 
              by_cases h127 : i < 2999
              · exact (by omega : 2998 = i) ▸ st_2998_ok
              · exact (by omega : 2999 = i) ▸ st_2999_ok
          · 
            by_cases h128 : i < 3002
            · 
              by_cases h129 : i < 3001
              · exact (by omega : 3000 = i) ▸ st_3000_ok
              · exact (by omega : 3001 = i) ▸ st_3001_ok
            · 
              by_cases h130 : i < 3003
              · exact (by omega : 3002 = i) ▸ st_3002_ok
              · 
                by_cases h131 : i < 3004
                · exact (by omega : 3003 = i) ▸ st_3003_ok
                · exact (by omega : 3004 = i) ▸ st_3004_ok

end SigmaS10P33

end XYXAvoid
