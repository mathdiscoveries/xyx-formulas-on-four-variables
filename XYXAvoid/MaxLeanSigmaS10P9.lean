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
# Pure-Kernel `W_sigma` Verification Part 9 for `S10` (states 595..678)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P9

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

private def st_595 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F]] [] [])] 7)
private def d0_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl st_595 A0 0 T 7 d0_tl = true := rfl
private def d1_tl : List DesubTree := []
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl st_595 (A0.setS 0 6) 2 F 9 d1_tl = true := rfl
private def d2_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d2_tl_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 8) 1 T 7 d2_tl = true := rfl
private def d3_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 727 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 729 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d3_tl_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 6 d3_tl = true := rfl
private def d4 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 723 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 725 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d4_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 5) d4 = true := rfl
private def d3_l5 : List DesubTree := d4 :: d3_tl
private theorem d3_l5_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 5 d3_l5 = true := checkDesubChildren_cons_of d4_ok d3_tl_ok
private def d5 : DesubTree := (DR 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 4) d5 = true := rfl
private def d3_l4 : List DesubTree := d5 :: d3_l5
private theorem d3_l4_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 4 d3_l4 = true := checkDesubChildren_cons_of d5_ok d3_l5_ok
private def d6 : DesubTree := (DR 0)
private theorem d6_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 3) d6 = true := rfl
private def d3_l3 : List DesubTree := d6 :: d3_l4
private theorem d3_l3_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 3 d3_l3 = true := checkDesubChildren_cons_of d6_ok d3_l4_ok
private def d7 : DesubTree := (DR 0)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 2) d7 = true := rfl
private def d3_l2 : List DesubTree := d7 :: d3_l3
private theorem d3_l2_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 2 d3_l2 = true := checkDesubChildren_cons_of d7_ok d3_l3_ok
private def d8 : DesubTree := (DR 0)
private theorem d8_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 1) d8 = true := rfl
private def d3_l1 : List DesubTree := d8 :: d3_l2
private theorem d3_l1_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 1 d3_l1 = true := checkDesubChildren_cons_of d8_ok d3_l2_ok
private def d9 : DesubTree := (DR 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 8).setS 1 6).setP 0 0) d9 = true := rfl
private def d3_l0 : List DesubTree := d9 :: d3_l1
private theorem d3_l0_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 6) 0 F 0 d3_l0 = true := checkDesubChildren_cons_of d9_ok d3_l1_ok
private def d3 : DesubTree := BP 0 d3_l0
private theorem d3_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 6) d3 = true := checkDesubTree_branchP_of rfl d3_l0_ok
private def d2_l6 : List DesubTree := d3 :: d2_tl
private theorem d2_l6_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 8) 1 T 6 d2_l6 = true := checkDesubChildren_cons_of d3_ok d2_tl_ok
private def d10 : DesubTree := (DL 4)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 5) d10 = true := rfl
private def d2_l5 : List DesubTree := d10 :: d2_l6
private theorem d2_l5_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 8) 1 T 5 d2_l5 = true := checkDesubChildren_cons_of d10_ok d2_l6_ok
private def d11 : DesubTree := (DL 4)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 4) d11 = true := rfl
private def d2_l4 : List DesubTree := d11 :: d2_l5
private theorem d2_l4_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 8) 1 T 4 d2_l4 = true := checkDesubChildren_cons_of d11_ok d2_l5_ok
private def d12 : DesubTree := (DL 4)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 3) d12 = true := rfl
private def d2_l3 : List DesubTree := d12 :: d2_l4
private theorem d2_l3_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 8) 1 T 3 d2_l3 = true := checkDesubChildren_cons_of d12_ok d2_l4_ok
private def d13 : DesubTree := (DL 4)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 2) d13 = true := rfl
private def d2_l2 : List DesubTree := d13 :: d2_l3
private theorem d2_l2_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 8) 1 T 2 d2_l2 = true := checkDesubChildren_cons_of d13_ok d2_l3_ok
private def d14 : DesubTree := (DL 4)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 1) d14 = true := rfl
private def d2_l1 : List DesubTree := d14 :: d2_l2
private theorem d2_l1_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 8) 1 T 1 d2_l1 = true := checkDesubChildren_cons_of d14_ok d2_l2_ok
private def d15 : DesubTree := (DL 4)
private theorem d15_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 8).setS 1 0) d15 = true := rfl
private def d2_l0 : List DesubTree := d15 :: d2_l1
private theorem d2_l0_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 8) 1 T 0 d2_l0 = true := checkDesubChildren_cons_of d15_ok d2_l1_ok
private def d2 : DesubTree := BS 1 d2_l0
private theorem d2_ok : checkDesubTree certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 8) d2 = true := checkDesubTree_branchS_of rfl d2_l0_ok
private def d1_l8 : List DesubTree := d2 :: d1_tl
private theorem d1_l8_ok : checkDesubChildren certSigmaS10Tbl st_595 (A0.setS 0 6) 2 F 8 d1_l8 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d16 : DesubTree := (DG 3 1)
private theorem d16_ok : checkDesubTree certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 7) d16 = true := rfl
private def d1_l7 : List DesubTree := d16 :: d1_l8
private theorem d1_l7_ok : checkDesubChildren certSigmaS10Tbl st_595 (A0.setS 0 6) 2 F 7 d1_l7 = true := checkDesubChildren_cons_of d16_ok d1_l8_ok
private def d17 : DesubTree := (DG 3 1)
private theorem d17_ok : checkDesubTree certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 6) d17 = true := rfl
private def d1_l6 : List DesubTree := d17 :: d1_l7
private theorem d1_l6_ok : checkDesubChildren certSigmaS10Tbl st_595 (A0.setS 0 6) 2 F 6 d1_l6 = true := checkDesubChildren_cons_of d17_ok d1_l7_ok
private def d18_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d18_tl_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 5) 1 T 7 d18_tl = true := rfl
private def d19_tl : List DesubTree := [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 726 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 1),(DG 2 1),(DN (SW 728 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d19_tl_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 6 d19_tl = true := rfl
private def d20 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 722 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DN (SW 724 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d20_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 5) d20 = true := rfl
private def d19_l5 : List DesubTree := d20 :: d19_tl
private theorem d19_l5_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 5 d19_l5 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DR 0)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 4) d21 = true := rfl
private def d19_l4 : List DesubTree := d21 :: d19_l5
private theorem d19_l4_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 4 d19_l4 = true := checkDesubChildren_cons_of d21_ok d19_l5_ok
private def d22 : DesubTree := (DR 0)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 3) d22 = true := rfl
private def d19_l3 : List DesubTree := d22 :: d19_l4
private theorem d19_l3_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 3 d19_l3 = true := checkDesubChildren_cons_of d22_ok d19_l4_ok
private def d23 : DesubTree := (DR 0)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 2) d23 = true := rfl
private def d19_l2 : List DesubTree := d23 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 2 d19_l2 = true := checkDesubChildren_cons_of d23_ok d19_l3_ok
private def d24 : DesubTree := (DR 0)
private theorem d24_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 1) d24 = true := rfl
private def d19_l1 : List DesubTree := d24 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 1 d19_l1 = true := checkDesubChildren_cons_of d24_ok d19_l2_ok
private def d25 : DesubTree := (DR 0)
private theorem d25_ok : checkDesubTree certSigmaS10Tbl st_595 ((((A0.setS 0 6).setP 2 5).setS 1 6).setP 0 0) d25 = true := rfl
private def d19_l0 : List DesubTree := d25 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 6) 0 F 0 d19_l0 = true := checkDesubChildren_cons_of d25_ok d19_l1_ok
private def d19 : DesubTree := BP 0 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 6) d19 = true := checkDesubTree_branchP_of rfl d19_l0_ok
private def d18_l6 : List DesubTree := d19 :: d18_tl
private theorem d18_l6_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 5) 1 T 6 d18_l6 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d26 : DesubTree := (DL 4)
private theorem d26_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 5) d26 = true := rfl
private def d18_l5 : List DesubTree := d26 :: d18_l6
private theorem d18_l5_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 5) 1 T 5 d18_l5 = true := checkDesubChildren_cons_of d26_ok d18_l6_ok
private def d27 : DesubTree := (DL 4)
private theorem d27_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 4) d27 = true := rfl
private def d18_l4 : List DesubTree := d27 :: d18_l5
private theorem d18_l4_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 5) 1 T 4 d18_l4 = true := checkDesubChildren_cons_of d27_ok d18_l5_ok
private def d28 : DesubTree := (DL 4)
private theorem d28_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 3) d28 = true := rfl
private def d18_l3 : List DesubTree := d28 :: d18_l4
private theorem d18_l3_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 5) 1 T 3 d18_l3 = true := checkDesubChildren_cons_of d28_ok d18_l4_ok
private def d29 : DesubTree := (DL 4)
private theorem d29_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 2) d29 = true := rfl
private def d18_l2 : List DesubTree := d29 :: d18_l3
private theorem d18_l2_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 5) 1 T 2 d18_l2 = true := checkDesubChildren_cons_of d29_ok d18_l3_ok
private def d30 : DesubTree := (DL 4)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 1) d30 = true := rfl
private def d18_l1 : List DesubTree := d30 :: d18_l2
private theorem d18_l1_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 5) 1 T 1 d18_l1 = true := checkDesubChildren_cons_of d30_ok d18_l2_ok
private def d31 : DesubTree := (DL 4)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl st_595 (((A0.setS 0 6).setP 2 5).setS 1 0) d31 = true := rfl
private def d18_l0 : List DesubTree := d31 :: d18_l1
private theorem d18_l0_ok : checkDesubChildren certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 5) 1 T 0 d18_l0 = true := checkDesubChildren_cons_of d31_ok d18_l1_ok
private def d18 : DesubTree := BS 1 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 5) d18 = true := checkDesubTree_branchS_of rfl d18_l0_ok
private def d1_l5 : List DesubTree := d18 :: d1_l6
private theorem d1_l5_ok : checkDesubChildren certSigmaS10Tbl st_595 (A0.setS 0 6) 2 F 5 d1_l5 = true := checkDesubChildren_cons_of d18_ok d1_l6_ok
private def d32 : DesubTree := (DG 3 1)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 4) d32 = true := rfl
private def d1_l4 : List DesubTree := d32 :: d1_l5
private theorem d1_l4_ok : checkDesubChildren certSigmaS10Tbl st_595 (A0.setS 0 6) 2 F 4 d1_l4 = true := checkDesubChildren_cons_of d32_ok d1_l5_ok
private def d33 : DesubTree := (DG 3 1)
private theorem d33_ok : checkDesubTree certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 3) d33 = true := rfl
private def d1_l3 : List DesubTree := d33 :: d1_l4
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl st_595 (A0.setS 0 6) 2 F 3 d1_l3 = true := checkDesubChildren_cons_of d33_ok d1_l4_ok
private def d34 : DesubTree := (DG 3 1)
private theorem d34_ok : checkDesubTree certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 2) d34 = true := rfl
private def d1_l2 : List DesubTree := d34 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl st_595 (A0.setS 0 6) 2 F 2 d1_l2 = true := checkDesubChildren_cons_of d34_ok d1_l3_ok
private def d35 : DesubTree := (DG 3 1)
private theorem d35_ok : checkDesubTree certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 1) d35 = true := rfl
private def d1_l1 : List DesubTree := d35 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl st_595 (A0.setS 0 6) 2 F 1 d1_l1 = true := checkDesubChildren_cons_of d35_ok d1_l2_ok
private def d36 : DesubTree := (DG 3 1)
private theorem d36_ok : checkDesubTree certSigmaS10Tbl st_595 ((A0.setS 0 6).setP 2 0) d36 = true := rfl
private def d1_l0 : List DesubTree := d36 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl st_595 (A0.setS 0 6) 2 F 0 d1_l0 = true := checkDesubChildren_cons_of d36_ok d1_l1_ok
private def d1 : DesubTree := BP 2 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl st_595 (A0.setS 0 6) d1 = true := checkDesubTree_branchP_of rfl d1_l0_ok
private def d0_l6 : List DesubTree := d1 :: d0_tl
private theorem d0_l6_ok : checkDesubChildren certSigmaS10Tbl st_595 A0 0 T 6 d0_l6 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d37 : DesubTree := (DL 0)
private theorem d37_ok : checkDesubTree certSigmaS10Tbl st_595 (A0.setS 0 5) d37 = true := rfl
private def d0_l5 : List DesubTree := d37 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS10Tbl st_595 A0 0 T 5 d0_l5 = true := checkDesubChildren_cons_of d37_ok d0_l6_ok
private def d38 : DesubTree := (DL 0)
private theorem d38_ok : checkDesubTree certSigmaS10Tbl st_595 (A0.setS 0 4) d38 = true := rfl
private def d0_l4 : List DesubTree := d38 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS10Tbl st_595 A0 0 T 4 d0_l4 = true := checkDesubChildren_cons_of d38_ok d0_l5_ok
private def d39 : DesubTree := (DL 0)
private theorem d39_ok : checkDesubTree certSigmaS10Tbl st_595 (A0.setS 0 3) d39 = true := rfl
private def d0_l3 : List DesubTree := d39 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS10Tbl st_595 A0 0 T 3 d0_l3 = true := checkDesubChildren_cons_of d39_ok d0_l4_ok
private def d40 : DesubTree := (DL 0)
private theorem d40_ok : checkDesubTree certSigmaS10Tbl st_595 (A0.setS 0 2) d40 = true := rfl
private def d0_l2 : List DesubTree := d40 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS10Tbl st_595 A0 0 T 2 d0_l2 = true := checkDesubChildren_cons_of d40_ok d0_l3_ok
private def d41 : DesubTree := (DL 0)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl st_595 (A0.setS 0 1) d41 = true := rfl
private def d0_l1 : List DesubTree := d41 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl st_595 A0 0 T 1 d0_l1 = true := checkDesubChildren_cons_of d41_ok d0_l2_ok
private def d42 : DesubTree := (DL 0)
private theorem d42_ok : checkDesubTree certSigmaS10Tbl st_595 (A0.setS 0 0) d42 = true := rfl
private def d0_l0 : List DesubTree := d42 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl st_595 A0 0 T 0 d0_l0 = true := checkDesubChildren_cons_of d42_ok d0_l1_ok
private def d0 : DesubTree := BS 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl st_595 A0 d0 = true := checkDesubTree_branchS_of rfl d0_l0_ok
private theorem st_595_ok : ∃ st mv, certSigmaS10Tbl.get 595 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_595) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_596 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F]] [] [])] 7)
private def d43_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d43_tl_ok : checkDesubChildren certSigmaS10Tbl st_596 A0 0 F 3 d43_tl = true := rfl
private def d44_tl : List DesubTree := []
private theorem d44_tl_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 11 d44_tl = true := rfl
private def d45_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d45_tl_ok : checkDesubChildren certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 10) 1 F 3 d45_tl = true := rfl
private def d46_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 691 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d46_tl_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 9 d46_tl = true := rfl
private def d47 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d47_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 8) d47 = true := rfl
private def d46_l8 : List DesubTree := d47 :: d46_tl
private theorem d46_l8_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 8 d46_l8 = true := checkDesubChildren_cons_of d47_ok d46_tl_ok
private def d48 : DesubTree := (DL 0)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 7) d48 = true := rfl
private def d46_l7 : List DesubTree := d48 :: d46_l8
private theorem d46_l7_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 7 d46_l7 = true := checkDesubChildren_cons_of d48_ok d46_l8_ok
private def d49 : DesubTree := (DL 0)
private theorem d49_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 6) d49 = true := rfl
private def d46_l6 : List DesubTree := d49 :: d46_l7
private theorem d46_l6_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 6 d46_l6 = true := checkDesubChildren_cons_of d49_ok d46_l7_ok
private def d50 : DesubTree := (DL 0)
private theorem d50_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 5) d50 = true := rfl
private def d46_l5 : List DesubTree := d50 :: d46_l6
private theorem d46_l5_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 5 d46_l5 = true := checkDesubChildren_cons_of d50_ok d46_l6_ok
private def d51 : DesubTree := (DL 0)
private theorem d51_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 4) d51 = true := rfl
private def d46_l4 : List DesubTree := d51 :: d46_l5
private theorem d46_l4_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 4 d46_l4 = true := checkDesubChildren_cons_of d51_ok d46_l5_ok
private def d52 : DesubTree := (DL 0)
private theorem d52_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 3) d52 = true := rfl
private def d46_l3 : List DesubTree := d52 :: d46_l4
private theorem d46_l3_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 3 d46_l3 = true := checkDesubChildren_cons_of d52_ok d46_l4_ok
private def d53 : DesubTree := (DL 0)
private theorem d53_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 2) d53 = true := rfl
private def d46_l2 : List DesubTree := d53 :: d46_l3
private theorem d46_l2_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 2 d46_l2 = true := checkDesubChildren_cons_of d53_ok d46_l3_ok
private def d54 : DesubTree := (DL 0)
private theorem d54_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 1) d54 = true := rfl
private def d46_l1 : List DesubTree := d54 :: d46_l2
private theorem d46_l1_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 1 d46_l1 = true := checkDesubChildren_cons_of d54_ok d46_l2_ok
private def d55 : DesubTree := (DL 0)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 0) d55 = true := rfl
private def d46_l0 : List DesubTree := d55 :: d46_l1
private theorem d46_l0_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 0 d46_l0 = true := checkDesubChildren_cons_of d55_ok d46_l1_ok
private def d46 : DesubTree := BS 0 d46_l0
private theorem d46_ok : checkDesubTree certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 2) d46 = true := checkDesubTree_branchS_of rfl d46_l0_ok
private def d45_l2 : List DesubTree := d46 :: d45_tl
private theorem d45_l2_ok : checkDesubChildren certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 10) 1 F 2 d45_l2 = true := checkDesubChildren_cons_of d46_ok d45_tl_ok
private def d56 : DesubTree := (DR 4)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 1) d56 = true := rfl
private def d45_l1 : List DesubTree := d56 :: d45_l2
private theorem d45_l1_ok : checkDesubChildren certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 10) 1 F 1 d45_l1 = true := checkDesubChildren_cons_of d56_ok d45_l2_ok
private def d57 : DesubTree := (DR 4)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 10).setP 1 0) d57 = true := rfl
private def d45_l0 : List DesubTree := d57 :: d45_l1
private theorem d45_l0_ok : checkDesubChildren certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 10) 1 F 0 d45_l0 = true := checkDesubChildren_cons_of d57_ok d45_l1_ok
private def d45 : DesubTree := BP 1 d45_l0
private theorem d45_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 10) d45 = true := checkDesubTree_branchP_of rfl d45_l0_ok
private def d44_l10 : List DesubTree := d45 :: d44_tl
private theorem d44_l10_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 10 d44_l10 = true := checkDesubChildren_cons_of d45_ok d44_tl_ok
private def d58 : DesubTree := (DG 3 0)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 9) d58 = true := rfl
private def d44_l9 : List DesubTree := d58 :: d44_l10
private theorem d44_l9_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 9 d44_l9 = true := checkDesubChildren_cons_of d58_ok d44_l10_ok
private def d59_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d59_tl_ok : checkDesubChildren certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 8) 1 F 3 d59_tl = true := rfl
private def d60_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 690 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 692 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d60_tl_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 9 d60_tl = true := rfl
private def d61 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 688 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d61_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 8) d61 = true := rfl
private def d60_l8 : List DesubTree := d61 :: d60_tl
private theorem d60_l8_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 8 d60_l8 = true := checkDesubChildren_cons_of d61_ok d60_tl_ok
private def d62 : DesubTree := (DL 0)
private theorem d62_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 7) d62 = true := rfl
private def d60_l7 : List DesubTree := d62 :: d60_l8
private theorem d60_l7_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 7 d60_l7 = true := checkDesubChildren_cons_of d62_ok d60_l8_ok
private def d63 : DesubTree := (DL 0)
private theorem d63_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 6) d63 = true := rfl
private def d60_l6 : List DesubTree := d63 :: d60_l7
private theorem d60_l6_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 6 d60_l6 = true := checkDesubChildren_cons_of d63_ok d60_l7_ok
private def d64 : DesubTree := (DL 0)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 5) d64 = true := rfl
private def d60_l5 : List DesubTree := d64 :: d60_l6
private theorem d60_l5_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 5 d60_l5 = true := checkDesubChildren_cons_of d64_ok d60_l6_ok
private def d65 : DesubTree := (DL 0)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 4) d65 = true := rfl
private def d60_l4 : List DesubTree := d65 :: d60_l5
private theorem d60_l4_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 4 d60_l4 = true := checkDesubChildren_cons_of d65_ok d60_l5_ok
private def d66 : DesubTree := (DL 0)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 3) d66 = true := rfl
private def d60_l3 : List DesubTree := d66 :: d60_l4
private theorem d60_l3_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 3 d60_l3 = true := checkDesubChildren_cons_of d66_ok d60_l4_ok
private def d67 : DesubTree := (DL 0)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 2) d67 = true := rfl
private def d60_l2 : List DesubTree := d67 :: d60_l3
private theorem d60_l2_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 2 d60_l2 = true := checkDesubChildren_cons_of d67_ok d60_l3_ok
private def d68 : DesubTree := (DL 0)
private theorem d68_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 1) d68 = true := rfl
private def d60_l1 : List DesubTree := d68 :: d60_l2
private theorem d60_l1_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 1 d60_l1 = true := checkDesubChildren_cons_of d68_ok d60_l2_ok
private def d69 : DesubTree := (DL 0)
private theorem d69_ok : checkDesubTree certSigmaS10Tbl st_596 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 0) d69 = true := rfl
private def d60_l0 : List DesubTree := d69 :: d60_l1
private theorem d60_l0_ok : checkDesubChildren certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 0 d60_l0 = true := checkDesubChildren_cons_of d69_ok d60_l1_ok
private def d60 : DesubTree := BS 0 d60_l0
private theorem d60_ok : checkDesubTree certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 2) d60 = true := checkDesubTree_branchS_of rfl d60_l0_ok
private def d59_l2 : List DesubTree := d60 :: d59_tl
private theorem d59_l2_ok : checkDesubChildren certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 8) 1 F 2 d59_l2 = true := checkDesubChildren_cons_of d60_ok d59_tl_ok
private def d70 : DesubTree := (DR 4)
private theorem d70_ok : checkDesubTree certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 1) d70 = true := rfl
private def d59_l1 : List DesubTree := d70 :: d59_l2
private theorem d59_l1_ok : checkDesubChildren certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 8) 1 F 1 d59_l1 = true := checkDesubChildren_cons_of d70_ok d59_l2_ok
private def d71 : DesubTree := (DR 4)
private theorem d71_ok : checkDesubTree certSigmaS10Tbl st_596 (((A0.setP 0 2).setS 2 8).setP 1 0) d71 = true := rfl
private def d59_l0 : List DesubTree := d71 :: d59_l1
private theorem d59_l0_ok : checkDesubChildren certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 8) 1 F 0 d59_l0 = true := checkDesubChildren_cons_of d71_ok d59_l1_ok
private def d59 : DesubTree := BP 1 d59_l0
private theorem d59_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 8) d59 = true := checkDesubTree_branchP_of rfl d59_l0_ok
private def d44_l8 : List DesubTree := d59 :: d44_l9
private theorem d44_l8_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 8 d44_l8 = true := checkDesubChildren_cons_of d59_ok d44_l9_ok
private def d72 : DesubTree := (DG 3 0)
private theorem d72_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 7) d72 = true := rfl
private def d44_l7 : List DesubTree := d72 :: d44_l8
private theorem d44_l7_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 7 d44_l7 = true := checkDesubChildren_cons_of d72_ok d44_l8_ok
private def d73 : DesubTree := (DG 3 0)
private theorem d73_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 6) d73 = true := rfl
private def d44_l6 : List DesubTree := d73 :: d44_l7
private theorem d44_l6_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 6 d44_l6 = true := checkDesubChildren_cons_of d73_ok d44_l7_ok
private def d74 : DesubTree := (DG 3 0)
private theorem d74_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 5) d74 = true := rfl
private def d44_l5 : List DesubTree := d74 :: d44_l6
private theorem d44_l5_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 5 d44_l5 = true := checkDesubChildren_cons_of d74_ok d44_l6_ok
private def d75 : DesubTree := (DG 3 0)
private theorem d75_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 4) d75 = true := rfl
private def d44_l4 : List DesubTree := d75 :: d44_l5
private theorem d44_l4_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 4 d44_l4 = true := checkDesubChildren_cons_of d75_ok d44_l5_ok
private def d76 : DesubTree := (DG 3 0)
private theorem d76_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 3) d76 = true := rfl
private def d44_l3 : List DesubTree := d76 :: d44_l4
private theorem d44_l3_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 3 d44_l3 = true := checkDesubChildren_cons_of d76_ok d44_l4_ok
private def d77 : DesubTree := (DG 3 0)
private theorem d77_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 2) d77 = true := rfl
private def d44_l2 : List DesubTree := d77 :: d44_l3
private theorem d44_l2_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 2 d44_l2 = true := checkDesubChildren_cons_of d77_ok d44_l3_ok
private def d78 : DesubTree := (DG 3 0)
private theorem d78_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 1) d78 = true := rfl
private def d44_l1 : List DesubTree := d78 :: d44_l2
private theorem d44_l1_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 1 d44_l1 = true := checkDesubChildren_cons_of d78_ok d44_l2_ok
private def d79 : DesubTree := (DG 3 0)
private theorem d79_ok : checkDesubTree certSigmaS10Tbl st_596 ((A0.setP 0 2).setS 2 0) d79 = true := rfl
private def d44_l0 : List DesubTree := d79 :: d44_l1
private theorem d44_l0_ok : checkDesubChildren certSigmaS10Tbl st_596 (A0.setP 0 2) 2 T 0 d44_l0 = true := checkDesubChildren_cons_of d79_ok d44_l1_ok
private def d44 : DesubTree := BS 2 d44_l0
private theorem d44_ok : checkDesubTree certSigmaS10Tbl st_596 (A0.setP 0 2) d44 = true := checkDesubTree_branchS_of rfl d44_l0_ok
private def d43_l2 : List DesubTree := d44 :: d43_tl
private theorem d43_l2_ok : checkDesubChildren certSigmaS10Tbl st_596 A0 0 F 2 d43_l2 = true := checkDesubChildren_cons_of d44_ok d43_tl_ok
private def d80 : DesubTree := (DR 0)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl st_596 (A0.setP 0 1) d80 = true := rfl
private def d43_l1 : List DesubTree := d80 :: d43_l2
private theorem d43_l1_ok : checkDesubChildren certSigmaS10Tbl st_596 A0 0 F 1 d43_l1 = true := checkDesubChildren_cons_of d80_ok d43_l2_ok
private def d81 : DesubTree := (DR 0)
private theorem d81_ok : checkDesubTree certSigmaS10Tbl st_596 (A0.setP 0 0) d81 = true := rfl
private def d43_l0 : List DesubTree := d81 :: d43_l1
private theorem d43_l0_ok : checkDesubChildren certSigmaS10Tbl st_596 A0 0 F 0 d43_l0 = true := checkDesubChildren_cons_of d81_ok d43_l1_ok
private def d43 : DesubTree := BP 0 d43_l0
private theorem d43_ok : checkDesubTree certSigmaS10Tbl st_596 A0 d43 = true := checkDesubTree_branchP_of rfl d43_l0_ok
private theorem st_596_ok : ∃ st mv, certSigmaS10Tbl.get 596 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_596) (mv := MD d43) rfl (checkSigmaMove_desub_of rfl d43_ok)

private def st_597 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d82_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d82_tl_ok : checkDesubChildren certSigmaS10Tbl st_597 A0 0 F 3 d82_tl = true := rfl
private def d83_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 697 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d83_tl_ok : checkDesubChildren certSigmaS10Tbl st_597 (A0.setP 0 2) 0 T 9 d83_tl = true := rfl
private def d84 : DesubTree := (BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 695 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d84_ok : checkDesubTree certSigmaS10Tbl st_597 ((A0.setP 0 2).setS 0 8) d84 = true := rfl
private def d83_l8 : List DesubTree := d84 :: d83_tl
private theorem d83_l8_ok : checkDesubChildren certSigmaS10Tbl st_597 (A0.setP 0 2) 0 T 8 d83_l8 = true := checkDesubChildren_cons_of d84_ok d83_tl_ok
private def d85 : DesubTree := (DL 0)
private theorem d85_ok : checkDesubTree certSigmaS10Tbl st_597 ((A0.setP 0 2).setS 0 7) d85 = true := rfl
private def d83_l7 : List DesubTree := d85 :: d83_l8
private theorem d83_l7_ok : checkDesubChildren certSigmaS10Tbl st_597 (A0.setP 0 2) 0 T 7 d83_l7 = true := checkDesubChildren_cons_of d85_ok d83_l8_ok
private def d86 : DesubTree := (DL 0)
private theorem d86_ok : checkDesubTree certSigmaS10Tbl st_597 ((A0.setP 0 2).setS 0 6) d86 = true := rfl
private def d83_l6 : List DesubTree := d86 :: d83_l7
private theorem d83_l6_ok : checkDesubChildren certSigmaS10Tbl st_597 (A0.setP 0 2) 0 T 6 d83_l6 = true := checkDesubChildren_cons_of d86_ok d83_l7_ok
private def d87 : DesubTree := (DL 0)
private theorem d87_ok : checkDesubTree certSigmaS10Tbl st_597 ((A0.setP 0 2).setS 0 5) d87 = true := rfl
private def d83_l5 : List DesubTree := d87 :: d83_l6
private theorem d83_l5_ok : checkDesubChildren certSigmaS10Tbl st_597 (A0.setP 0 2) 0 T 5 d83_l5 = true := checkDesubChildren_cons_of d87_ok d83_l6_ok
private def d88 : DesubTree := (DL 0)
private theorem d88_ok : checkDesubTree certSigmaS10Tbl st_597 ((A0.setP 0 2).setS 0 4) d88 = true := rfl
private def d83_l4 : List DesubTree := d88 :: d83_l5
private theorem d83_l4_ok : checkDesubChildren certSigmaS10Tbl st_597 (A0.setP 0 2) 0 T 4 d83_l4 = true := checkDesubChildren_cons_of d88_ok d83_l5_ok
private def d89 : DesubTree := (DL 0)
private theorem d89_ok : checkDesubTree certSigmaS10Tbl st_597 ((A0.setP 0 2).setS 0 3) d89 = true := rfl
private def d83_l3 : List DesubTree := d89 :: d83_l4
private theorem d83_l3_ok : checkDesubChildren certSigmaS10Tbl st_597 (A0.setP 0 2) 0 T 3 d83_l3 = true := checkDesubChildren_cons_of d89_ok d83_l4_ok
private def d90 : DesubTree := (DL 0)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl st_597 ((A0.setP 0 2).setS 0 2) d90 = true := rfl
private def d83_l2 : List DesubTree := d90 :: d83_l3
private theorem d83_l2_ok : checkDesubChildren certSigmaS10Tbl st_597 (A0.setP 0 2) 0 T 2 d83_l2 = true := checkDesubChildren_cons_of d90_ok d83_l3_ok
private def d91 : DesubTree := (DL 0)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl st_597 ((A0.setP 0 2).setS 0 1) d91 = true := rfl
private def d83_l1 : List DesubTree := d91 :: d83_l2
private theorem d83_l1_ok : checkDesubChildren certSigmaS10Tbl st_597 (A0.setP 0 2) 0 T 1 d83_l1 = true := checkDesubChildren_cons_of d91_ok d83_l2_ok
private def d92 : DesubTree := (DL 0)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl st_597 ((A0.setP 0 2).setS 0 0) d92 = true := rfl
private def d83_l0 : List DesubTree := d92 :: d83_l1
private theorem d83_l0_ok : checkDesubChildren certSigmaS10Tbl st_597 (A0.setP 0 2) 0 T 0 d83_l0 = true := checkDesubChildren_cons_of d92_ok d83_l1_ok
private def d83 : DesubTree := BS 0 d83_l0
private theorem d83_ok : checkDesubTree certSigmaS10Tbl st_597 (A0.setP 0 2) d83 = true := checkDesubTree_branchS_of rfl d83_l0_ok
private def d82_l2 : List DesubTree := d83 :: d82_tl
private theorem d82_l2_ok : checkDesubChildren certSigmaS10Tbl st_597 A0 0 F 2 d82_l2 = true := checkDesubChildren_cons_of d83_ok d82_tl_ok
private def d93 : DesubTree := (DR 0)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl st_597 (A0.setP 0 1) d93 = true := rfl
private def d82_l1 : List DesubTree := d93 :: d82_l2
private theorem d82_l1_ok : checkDesubChildren certSigmaS10Tbl st_597 A0 0 F 1 d82_l1 = true := checkDesubChildren_cons_of d93_ok d82_l2_ok
private def d94 : DesubTree := (DR 0)
private theorem d94_ok : checkDesubTree certSigmaS10Tbl st_597 (A0.setP 0 0) d94 = true := rfl
private def d82_l0 : List DesubTree := d94 :: d82_l1
private theorem d82_l0_ok : checkDesubChildren certSigmaS10Tbl st_597 A0 0 F 0 d82_l0 = true := checkDesubChildren_cons_of d94_ok d82_l1_ok
private def d82 : DesubTree := BP 0 d82_l0
private theorem d82_ok : checkDesubTree certSigmaS10Tbl st_597 A0 d82 = true := checkDesubTree_branchP_of rfl d82_l0_ok
private theorem st_597_ok : ∃ st mv, certSigmaS10Tbl.get 597 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_597) (mv := MD d82) rfl (checkSigmaMove_desub_of rfl d82_ok)

private def st_598 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] [])] 7)
private def d95_tl : List DesubTree := []
private theorem d95_tl_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 11 d95_tl = true := rfl
private def d96_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d96_tl_ok : checkDesubChildren certSigmaS10Tbl st_598 (A0.setS 0 10) 2 F 3 d96_tl = true := rfl
private def d97_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 9 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DN (SW 698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d97_tl_ok : checkDesubChildren certSigmaS10Tbl st_598 ((A0.setS 0 10).setP 2 2) 1 T 0 d97_tl = true := rfl
private def d97 : DesubTree := BS 1 d97_tl
private theorem d97_ok : checkDesubTree certSigmaS10Tbl st_598 ((A0.setS 0 10).setP 2 2) d97 = true := checkDesubTree_branchS_of rfl d97_tl_ok
private def d96_l2 : List DesubTree := d97 :: d96_tl
private theorem d96_l2_ok : checkDesubChildren certSigmaS10Tbl st_598 (A0.setS 0 10) 2 F 2 d96_l2 = true := checkDesubChildren_cons_of d97_ok d96_tl_ok
private def d98 : DesubTree := (DG 3 1)
private theorem d98_ok : checkDesubTree certSigmaS10Tbl st_598 ((A0.setS 0 10).setP 2 1) d98 = true := rfl
private def d96_l1 : List DesubTree := d98 :: d96_l2
private theorem d96_l1_ok : checkDesubChildren certSigmaS10Tbl st_598 (A0.setS 0 10) 2 F 1 d96_l1 = true := checkDesubChildren_cons_of d98_ok d96_l2_ok
private def d99 : DesubTree := (DG 3 1)
private theorem d99_ok : checkDesubTree certSigmaS10Tbl st_598 ((A0.setS 0 10).setP 2 0) d99 = true := rfl
private def d96_l0 : List DesubTree := d99 :: d96_l1
private theorem d96_l0_ok : checkDesubChildren certSigmaS10Tbl st_598 (A0.setS 0 10) 2 F 0 d96_l0 = true := checkDesubChildren_cons_of d99_ok d96_l1_ok
private def d96 : DesubTree := BP 2 d96_l0
private theorem d96_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 10) d96 = true := checkDesubTree_branchP_of rfl d96_l0_ok
private def d95_l10 : List DesubTree := d96 :: d95_tl
private theorem d95_l10_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 10 d95_l10 = true := checkDesubChildren_cons_of d96_ok d95_tl_ok
private def d100 : DesubTree := (DL 0)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 9) d100 = true := rfl
private def d95_l9 : List DesubTree := d100 :: d95_l10
private theorem d95_l9_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 9 d95_l9 = true := checkDesubChildren_cons_of d100_ok d95_l10_ok
private def d101 : DesubTree := (DL 0)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 8) d101 = true := rfl
private def d95_l8 : List DesubTree := d101 :: d95_l9
private theorem d95_l8_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 8 d95_l8 = true := checkDesubChildren_cons_of d101_ok d95_l9_ok
private def d102 : DesubTree := (DL 0)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 7) d102 = true := rfl
private def d95_l7 : List DesubTree := d102 :: d95_l8
private theorem d95_l7_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 7 d95_l7 = true := checkDesubChildren_cons_of d102_ok d95_l8_ok
private def d103 : DesubTree := (DL 0)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 6) d103 = true := rfl
private def d95_l6 : List DesubTree := d103 :: d95_l7
private theorem d95_l6_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 6 d95_l6 = true := checkDesubChildren_cons_of d103_ok d95_l7_ok
private def d104 : DesubTree := (DL 0)
private theorem d104_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 5) d104 = true := rfl
private def d95_l5 : List DesubTree := d104 :: d95_l6
private theorem d95_l5_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 5 d95_l5 = true := checkDesubChildren_cons_of d104_ok d95_l6_ok
private def d105 : DesubTree := (DL 0)
private theorem d105_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 4) d105 = true := rfl
private def d95_l4 : List DesubTree := d105 :: d95_l5
private theorem d95_l4_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 4 d95_l4 = true := checkDesubChildren_cons_of d105_ok d95_l5_ok
private def d106 : DesubTree := (DL 0)
private theorem d106_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 3) d106 = true := rfl
private def d95_l3 : List DesubTree := d106 :: d95_l4
private theorem d95_l3_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 3 d95_l3 = true := checkDesubChildren_cons_of d106_ok d95_l4_ok
private def d107 : DesubTree := (DL 0)
private theorem d107_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 2) d107 = true := rfl
private def d95_l2 : List DesubTree := d107 :: d95_l3
private theorem d95_l2_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 2 d95_l2 = true := checkDesubChildren_cons_of d107_ok d95_l3_ok
private def d108 : DesubTree := (DL 0)
private theorem d108_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 1) d108 = true := rfl
private def d95_l1 : List DesubTree := d108 :: d95_l2
private theorem d95_l1_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 1 d95_l1 = true := checkDesubChildren_cons_of d108_ok d95_l2_ok
private def d109 : DesubTree := (DL 0)
private theorem d109_ok : checkDesubTree certSigmaS10Tbl st_598 (A0.setS 0 0) d109 = true := rfl
private def d95_l0 : List DesubTree := d109 :: d95_l1
private theorem d95_l0_ok : checkDesubChildren certSigmaS10Tbl st_598 A0 0 T 0 d95_l0 = true := checkDesubChildren_cons_of d109_ok d95_l1_ok
private def d95 : DesubTree := BS 0 d95_l0
private theorem d95_ok : checkDesubTree certSigmaS10Tbl st_598 A0 d95 = true := checkDesubTree_branchS_of rfl d95_l0_ok
private theorem st_598_ok : ∃ st mv, certSigmaS10Tbl.get 598 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_598) (mv := MD d95) rfl (checkSigmaMove_desub_of rfl d95_ok)

private def st_599 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d110_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DN (SW 699 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d110_tl_ok : checkDesubChildren certSigmaS10Tbl st_599 A0 0 T 0 d110_tl = true := rfl
private def d110 : DesubTree := BS 0 d110_tl
private theorem d110_ok : checkDesubTree certSigmaS10Tbl st_599 A0 d110 = true := checkDesubTree_branchS_of rfl d110_tl_ok
private theorem st_599_ok : ∃ st mv, certSigmaS10Tbl.get 599 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_599) (mv := MD d110) rfl (checkSigmaMove_desub_of rfl d110_ok)

private def st_600 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [1,1] [[T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F]] [] [])] 7)
private def d111_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d111_tl_ok : checkDesubChildren certSigmaS10Tbl st_600 A0 0 F 5 d111_tl = true := rfl
private def d112_tl : List DesubTree := [(DG 3 0)]
private theorem d112_tl_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 10 d112_tl = true := rfl
private def d113_tl : List DesubTree := [(DR 4),(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d113_tl_ok : checkDesubChildren certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 9) 1 F 0 d113_tl = true := rfl
private def d113 : DesubTree := BP 1 d113_tl
private theorem d113_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 9) d113 = true := checkDesubTree_branchP_of rfl d113_tl_ok
private def d112_l9 : List DesubTree := d113 :: d112_tl
private theorem d112_l9_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 9 d112_l9 = true := checkDesubChildren_cons_of d113_ok d112_tl_ok
private def d114 : DesubTree := (DG 3 0)
private theorem d114_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 8) d114 = true := rfl
private def d112_l8 : List DesubTree := d114 :: d112_l9
private theorem d112_l8_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 8 d112_l8 = true := checkDesubChildren_cons_of d114_ok d112_l9_ok
private def d115 : DesubTree := (DG 3 0)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 7) d115 = true := rfl
private def d112_l7 : List DesubTree := d115 :: d112_l8
private theorem d112_l7_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 7 d112_l7 = true := checkDesubChildren_cons_of d115_ok d112_l8_ok
private def d116 : DesubTree := (DG 3 0)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 6) d116 = true := rfl
private def d112_l6 : List DesubTree := d116 :: d112_l7
private theorem d112_l6_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 6 d112_l6 = true := checkDesubChildren_cons_of d116_ok d112_l7_ok
private def d117 : DesubTree := (DG 3 0)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 5) d117 = true := rfl
private def d112_l5 : List DesubTree := d117 :: d112_l6
private theorem d112_l5_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 5 d112_l5 = true := checkDesubChildren_cons_of d117_ok d112_l6_ok
private def d118 : DesubTree := (DG 3 0)
private theorem d118_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 4) d118 = true := rfl
private def d112_l4 : List DesubTree := d118 :: d112_l5
private theorem d112_l4_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 4 d112_l4 = true := checkDesubChildren_cons_of d118_ok d112_l5_ok
private def d119 : DesubTree := (DG 3 0)
private theorem d119_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 3) d119 = true := rfl
private def d112_l3 : List DesubTree := d119 :: d112_l4
private theorem d112_l3_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 3 d112_l3 = true := checkDesubChildren_cons_of d119_ok d112_l4_ok
private def d120 : DesubTree := (DG 3 0)
private theorem d120_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 2) d120 = true := rfl
private def d112_l2 : List DesubTree := d120 :: d112_l3
private theorem d112_l2_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 2 d112_l2 = true := checkDesubChildren_cons_of d120_ok d112_l3_ok
private def d121 : DesubTree := (DG 3 0)
private theorem d121_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 1) d121 = true := rfl
private def d112_l1 : List DesubTree := d121 :: d112_l2
private theorem d112_l1_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 1 d112_l1 = true := checkDesubChildren_cons_of d121_ok d112_l2_ok
private def d122 : DesubTree := (DG 3 0)
private theorem d122_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 4).setS 2 0) d122 = true := rfl
private def d112_l0 : List DesubTree := d122 :: d112_l1
private theorem d112_l0_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 4) 2 T 0 d112_l0 = true := checkDesubChildren_cons_of d122_ok d112_l1_ok
private def d112 : DesubTree := BS 2 d112_l0
private theorem d112_ok : checkDesubTree certSigmaS10Tbl st_600 (A0.setP 0 4) d112 = true := checkDesubTree_branchS_of rfl d112_l0_ok
private def d111_l4 : List DesubTree := d112 :: d111_tl
private theorem d111_l4_ok : checkDesubChildren certSigmaS10Tbl st_600 A0 0 F 4 d111_l4 = true := checkDesubChildren_cons_of d112_ok d111_tl_ok
private def d123 : DesubTree := (DR 0)
private theorem d123_ok : checkDesubTree certSigmaS10Tbl st_600 (A0.setP 0 3) d123 = true := rfl
private def d111_l3 : List DesubTree := d123 :: d111_l4
private theorem d111_l3_ok : checkDesubChildren certSigmaS10Tbl st_600 A0 0 F 3 d111_l3 = true := checkDesubChildren_cons_of d123_ok d111_l4_ok
private def d124_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d124_tl_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 2) 2 T 6 d124_tl = true := rfl
private def d125 : DesubTree := (DG 3 0)
private theorem d125_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 2).setS 2 5) d125 = true := rfl
private def d124_l5 : List DesubTree := d125 :: d124_tl
private theorem d124_l5_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 2) 2 T 5 d124_l5 = true := checkDesubChildren_cons_of d125_ok d124_tl_ok
private def d126 : DesubTree := (DG 3 0)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 2).setS 2 4) d126 = true := rfl
private def d124_l4 : List DesubTree := d126 :: d124_l5
private theorem d124_l4_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 2) 2 T 4 d124_l4 = true := checkDesubChildren_cons_of d126_ok d124_l5_ok
private def d127 : DesubTree := (DG 3 0)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 2).setS 2 3) d127 = true := rfl
private def d124_l3 : List DesubTree := d127 :: d124_l4
private theorem d124_l3_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 2) 2 T 3 d124_l3 = true := checkDesubChildren_cons_of d127_ok d124_l4_ok
private def d128 : DesubTree := (DG 3 0)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 2).setS 2 2) d128 = true := rfl
private def d124_l2 : List DesubTree := d128 :: d124_l3
private theorem d124_l2_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 2) 2 T 2 d124_l2 = true := checkDesubChildren_cons_of d128_ok d124_l3_ok
private def d129 : DesubTree := (DG 3 0)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 2).setS 2 1) d129 = true := rfl
private def d124_l1 : List DesubTree := d129 :: d124_l2
private theorem d124_l1_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 2) 2 T 1 d124_l1 = true := checkDesubChildren_cons_of d129_ok d124_l2_ok
private def d130 : DesubTree := (DG 3 0)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl st_600 ((A0.setP 0 2).setS 2 0) d130 = true := rfl
private def d124_l0 : List DesubTree := d130 :: d124_l1
private theorem d124_l0_ok : checkDesubChildren certSigmaS10Tbl st_600 (A0.setP 0 2) 2 T 0 d124_l0 = true := checkDesubChildren_cons_of d130_ok d124_l1_ok
private def d124 : DesubTree := BS 2 d124_l0
private theorem d124_ok : checkDesubTree certSigmaS10Tbl st_600 (A0.setP 0 2) d124 = true := checkDesubTree_branchS_of rfl d124_l0_ok
private def d111_l2 : List DesubTree := d124 :: d111_l3
private theorem d111_l2_ok : checkDesubChildren certSigmaS10Tbl st_600 A0 0 F 2 d111_l2 = true := checkDesubChildren_cons_of d124_ok d111_l3_ok
private def d131 : DesubTree := (DR 0)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl st_600 (A0.setP 0 1) d131 = true := rfl
private def d111_l1 : List DesubTree := d131 :: d111_l2
private theorem d111_l1_ok : checkDesubChildren certSigmaS10Tbl st_600 A0 0 F 1 d111_l1 = true := checkDesubChildren_cons_of d131_ok d111_l2_ok
private def d132 : DesubTree := (DR 0)
private theorem d132_ok : checkDesubTree certSigmaS10Tbl st_600 (A0.setP 0 0) d132 = true := rfl
private def d111_l0 : List DesubTree := d132 :: d111_l1
private theorem d111_l0_ok : checkDesubChildren certSigmaS10Tbl st_600 A0 0 F 0 d111_l0 = true := checkDesubChildren_cons_of d132_ok d111_l1_ok
private def d111 : DesubTree := BP 0 d111_l0
private theorem d111_ok : checkDesubTree certSigmaS10Tbl st_600 A0 d111 = true := checkDesubTree_branchP_of rfl d111_l0_ok
private theorem st_600_ok : ∃ st mv, certSigmaS10Tbl.get 600 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_600) (mv := MD d111) rfl (checkSigmaMove_desub_of rfl d111_ok)

private def st_601 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,1] [[T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F]] [] [])] 7)
private def d133_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d133_tl_ok : checkDesubChildren certSigmaS10Tbl st_601 A0 0 F 3 d133_tl = true := rfl
private def d134_tl : List DesubTree := []
private theorem d134_tl_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 11 d134_tl = true := rfl
private def d135_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d135_tl_ok : checkDesubChildren certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 10) 1 F 3 d135_tl = true := rfl
private def d136_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 705 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 707 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d136_tl_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 9 d136_tl = true := rfl
private def d137 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d137_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 8) d137 = true := rfl
private def d136_l8 : List DesubTree := d137 :: d136_tl
private theorem d136_l8_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 8 d136_l8 = true := checkDesubChildren_cons_of d137_ok d136_tl_ok
private def d138 : DesubTree := (DL 0)
private theorem d138_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 7) d138 = true := rfl
private def d136_l7 : List DesubTree := d138 :: d136_l8
private theorem d136_l7_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 7 d136_l7 = true := checkDesubChildren_cons_of d138_ok d136_l8_ok
private def d139 : DesubTree := (DL 0)
private theorem d139_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 6) d139 = true := rfl
private def d136_l6 : List DesubTree := d139 :: d136_l7
private theorem d136_l6_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 6 d136_l6 = true := checkDesubChildren_cons_of d139_ok d136_l7_ok
private def d140 : DesubTree := (DL 0)
private theorem d140_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 5) d140 = true := rfl
private def d136_l5 : List DesubTree := d140 :: d136_l6
private theorem d136_l5_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 5 d136_l5 = true := checkDesubChildren_cons_of d140_ok d136_l6_ok
private def d141 : DesubTree := (DL 0)
private theorem d141_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 4) d141 = true := rfl
private def d136_l4 : List DesubTree := d141 :: d136_l5
private theorem d136_l4_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 4 d136_l4 = true := checkDesubChildren_cons_of d141_ok d136_l5_ok
private def d142 : DesubTree := (DL 0)
private theorem d142_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 3) d142 = true := rfl
private def d136_l3 : List DesubTree := d142 :: d136_l4
private theorem d136_l3_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 3 d136_l3 = true := checkDesubChildren_cons_of d142_ok d136_l4_ok
private def d143 : DesubTree := (DL 0)
private theorem d143_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 2) d143 = true := rfl
private def d136_l2 : List DesubTree := d143 :: d136_l3
private theorem d136_l2_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 2 d136_l2 = true := checkDesubChildren_cons_of d143_ok d136_l3_ok
private def d144 : DesubTree := (DL 0)
private theorem d144_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 1) d144 = true := rfl
private def d136_l1 : List DesubTree := d144 :: d136_l2
private theorem d136_l1_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 1 d136_l1 = true := checkDesubChildren_cons_of d144_ok d136_l2_ok
private def d145 : DesubTree := (DL 0)
private theorem d145_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 10).setP 1 2).setS 0 0) d145 = true := rfl
private def d136_l0 : List DesubTree := d145 :: d136_l1
private theorem d136_l0_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) 0 T 0 d136_l0 = true := checkDesubChildren_cons_of d145_ok d136_l1_ok
private def d136 : DesubTree := BS 0 d136_l0
private theorem d136_ok : checkDesubTree certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 2) d136 = true := checkDesubTree_branchS_of rfl d136_l0_ok
private def d135_l2 : List DesubTree := d136 :: d135_tl
private theorem d135_l2_ok : checkDesubChildren certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 10) 1 F 2 d135_l2 = true := checkDesubChildren_cons_of d136_ok d135_tl_ok
private def d146 : DesubTree := (DR 4)
private theorem d146_ok : checkDesubTree certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 1) d146 = true := rfl
private def d135_l1 : List DesubTree := d146 :: d135_l2
private theorem d135_l1_ok : checkDesubChildren certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 10) 1 F 1 d135_l1 = true := checkDesubChildren_cons_of d146_ok d135_l2_ok
private def d147 : DesubTree := (DR 4)
private theorem d147_ok : checkDesubTree certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 10).setP 1 0) d147 = true := rfl
private def d135_l0 : List DesubTree := d147 :: d135_l1
private theorem d135_l0_ok : checkDesubChildren certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 10) 1 F 0 d135_l0 = true := checkDesubChildren_cons_of d147_ok d135_l1_ok
private def d135 : DesubTree := BP 1 d135_l0
private theorem d135_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 10) d135 = true := checkDesubTree_branchP_of rfl d135_l0_ok
private def d134_l10 : List DesubTree := d135 :: d134_tl
private theorem d134_l10_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 10 d134_l10 = true := checkDesubChildren_cons_of d135_ok d134_tl_ok
private def d148 : DesubTree := (DG 3 0)
private theorem d148_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 9) d148 = true := rfl
private def d134_l9 : List DesubTree := d148 :: d134_l10
private theorem d134_l9_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 9 d134_l9 = true := checkDesubChildren_cons_of d148_ok d134_l10_ok
private def d149_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d149_tl_ok : checkDesubChildren certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 8) 1 F 3 d149_tl = true := rfl
private def d150_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 704 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d150_tl_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 9 d150_tl = true := rfl
private def d151 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 702 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d151_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 8) d151 = true := rfl
private def d150_l8 : List DesubTree := d151 :: d150_tl
private theorem d150_l8_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 8 d150_l8 = true := checkDesubChildren_cons_of d151_ok d150_tl_ok
private def d152 : DesubTree := (DL 0)
private theorem d152_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 7) d152 = true := rfl
private def d150_l7 : List DesubTree := d152 :: d150_l8
private theorem d150_l7_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 7 d150_l7 = true := checkDesubChildren_cons_of d152_ok d150_l8_ok
private def d153 : DesubTree := (DL 0)
private theorem d153_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 6) d153 = true := rfl
private def d150_l6 : List DesubTree := d153 :: d150_l7
private theorem d150_l6_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 6 d150_l6 = true := checkDesubChildren_cons_of d153_ok d150_l7_ok
private def d154 : DesubTree := (DL 0)
private theorem d154_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 5) d154 = true := rfl
private def d150_l5 : List DesubTree := d154 :: d150_l6
private theorem d150_l5_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 5 d150_l5 = true := checkDesubChildren_cons_of d154_ok d150_l6_ok
private def d155 : DesubTree := (DL 0)
private theorem d155_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 4) d155 = true := rfl
private def d150_l4 : List DesubTree := d155 :: d150_l5
private theorem d150_l4_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 4 d150_l4 = true := checkDesubChildren_cons_of d155_ok d150_l5_ok
private def d156 : DesubTree := (DL 0)
private theorem d156_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 3) d156 = true := rfl
private def d150_l3 : List DesubTree := d156 :: d150_l4
private theorem d150_l3_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 3 d150_l3 = true := checkDesubChildren_cons_of d156_ok d150_l4_ok
private def d157 : DesubTree := (DL 0)
private theorem d157_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 2) d157 = true := rfl
private def d150_l2 : List DesubTree := d157 :: d150_l3
private theorem d150_l2_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 2 d150_l2 = true := checkDesubChildren_cons_of d157_ok d150_l3_ok
private def d158 : DesubTree := (DL 0)
private theorem d158_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 1) d158 = true := rfl
private def d150_l1 : List DesubTree := d158 :: d150_l2
private theorem d150_l1_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 1 d150_l1 = true := checkDesubChildren_cons_of d158_ok d150_l2_ok
private def d159 : DesubTree := (DL 0)
private theorem d159_ok : checkDesubTree certSigmaS10Tbl st_601 ((((A0.setP 0 2).setS 2 8).setP 1 2).setS 0 0) d159 = true := rfl
private def d150_l0 : List DesubTree := d159 :: d150_l1
private theorem d150_l0_ok : checkDesubChildren certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) 0 T 0 d150_l0 = true := checkDesubChildren_cons_of d159_ok d150_l1_ok
private def d150 : DesubTree := BS 0 d150_l0
private theorem d150_ok : checkDesubTree certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 2) d150 = true := checkDesubTree_branchS_of rfl d150_l0_ok
private def d149_l2 : List DesubTree := d150 :: d149_tl
private theorem d149_l2_ok : checkDesubChildren certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 8) 1 F 2 d149_l2 = true := checkDesubChildren_cons_of d150_ok d149_tl_ok
private def d160 : DesubTree := (DR 4)
private theorem d160_ok : checkDesubTree certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 1) d160 = true := rfl
private def d149_l1 : List DesubTree := d160 :: d149_l2
private theorem d149_l1_ok : checkDesubChildren certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 8) 1 F 1 d149_l1 = true := checkDesubChildren_cons_of d160_ok d149_l2_ok
private def d161 : DesubTree := (DR 4)
private theorem d161_ok : checkDesubTree certSigmaS10Tbl st_601 (((A0.setP 0 2).setS 2 8).setP 1 0) d161 = true := rfl
private def d149_l0 : List DesubTree := d161 :: d149_l1
private theorem d149_l0_ok : checkDesubChildren certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 8) 1 F 0 d149_l0 = true := checkDesubChildren_cons_of d161_ok d149_l1_ok
private def d149 : DesubTree := BP 1 d149_l0
private theorem d149_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 8) d149 = true := checkDesubTree_branchP_of rfl d149_l0_ok
private def d134_l8 : List DesubTree := d149 :: d134_l9
private theorem d134_l8_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 8 d134_l8 = true := checkDesubChildren_cons_of d149_ok d134_l9_ok
private def d162 : DesubTree := (DG 3 0)
private theorem d162_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 7) d162 = true := rfl
private def d134_l7 : List DesubTree := d162 :: d134_l8
private theorem d134_l7_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 7 d134_l7 = true := checkDesubChildren_cons_of d162_ok d134_l8_ok
private def d163 : DesubTree := (DG 3 0)
private theorem d163_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 6) d163 = true := rfl
private def d134_l6 : List DesubTree := d163 :: d134_l7
private theorem d134_l6_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 6 d134_l6 = true := checkDesubChildren_cons_of d163_ok d134_l7_ok
private def d164 : DesubTree := (DG 3 0)
private theorem d164_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 5) d164 = true := rfl
private def d134_l5 : List DesubTree := d164 :: d134_l6
private theorem d134_l5_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 5 d134_l5 = true := checkDesubChildren_cons_of d164_ok d134_l6_ok
private def d165 : DesubTree := (DG 3 0)
private theorem d165_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 4) d165 = true := rfl
private def d134_l4 : List DesubTree := d165 :: d134_l5
private theorem d134_l4_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 4 d134_l4 = true := checkDesubChildren_cons_of d165_ok d134_l5_ok
private def d166 : DesubTree := (DG 3 0)
private theorem d166_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 3) d166 = true := rfl
private def d134_l3 : List DesubTree := d166 :: d134_l4
private theorem d134_l3_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 3 d134_l3 = true := checkDesubChildren_cons_of d166_ok d134_l4_ok
private def d167 : DesubTree := (DG 3 0)
private theorem d167_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 2) d167 = true := rfl
private def d134_l2 : List DesubTree := d167 :: d134_l3
private theorem d134_l2_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 2 d134_l2 = true := checkDesubChildren_cons_of d167_ok d134_l3_ok
private def d168 : DesubTree := (DG 3 0)
private theorem d168_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 1) d168 = true := rfl
private def d134_l1 : List DesubTree := d168 :: d134_l2
private theorem d134_l1_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 1 d134_l1 = true := checkDesubChildren_cons_of d168_ok d134_l2_ok
private def d169 : DesubTree := (DG 3 0)
private theorem d169_ok : checkDesubTree certSigmaS10Tbl st_601 ((A0.setP 0 2).setS 2 0) d169 = true := rfl
private def d134_l0 : List DesubTree := d169 :: d134_l1
private theorem d134_l0_ok : checkDesubChildren certSigmaS10Tbl st_601 (A0.setP 0 2) 2 T 0 d134_l0 = true := checkDesubChildren_cons_of d169_ok d134_l1_ok
private def d134 : DesubTree := BS 2 d134_l0
private theorem d134_ok : checkDesubTree certSigmaS10Tbl st_601 (A0.setP 0 2) d134 = true := checkDesubTree_branchS_of rfl d134_l0_ok
private def d133_l2 : List DesubTree := d134 :: d133_tl
private theorem d133_l2_ok : checkDesubChildren certSigmaS10Tbl st_601 A0 0 F 2 d133_l2 = true := checkDesubChildren_cons_of d134_ok d133_tl_ok
private def d170 : DesubTree := (DR 0)
private theorem d170_ok : checkDesubTree certSigmaS10Tbl st_601 (A0.setP 0 1) d170 = true := rfl
private def d133_l1 : List DesubTree := d170 :: d133_l2
private theorem d133_l1_ok : checkDesubChildren certSigmaS10Tbl st_601 A0 0 F 1 d133_l1 = true := checkDesubChildren_cons_of d170_ok d133_l2_ok
private def d171 : DesubTree := (DR 0)
private theorem d171_ok : checkDesubTree certSigmaS10Tbl st_601 (A0.setP 0 0) d171 = true := rfl
private def d133_l0 : List DesubTree := d171 :: d133_l1
private theorem d133_l0_ok : checkDesubChildren certSigmaS10Tbl st_601 A0 0 F 0 d133_l0 = true := checkDesubChildren_cons_of d171_ok d133_l1_ok
private def d133 : DesubTree := BP 0 d133_l0
private theorem d133_ok : checkDesubTree certSigmaS10Tbl st_601 A0 d133 = true := checkDesubTree_branchP_of rfl d133_l0_ok
private theorem st_601_ok : ∃ st mv, certSigmaS10Tbl.get 601 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_601) (mv := MD d133) rfl (checkSigmaMove_desub_of rfl d133_ok)

private def st_602 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T] [F,F,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,T] [F,F,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,T] [F,F,T,F,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,F,T,T]] [] [])] 7)
private def d172_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d172_tl_ok : checkDesubChildren certSigmaS10Tbl st_602 A0 0 T 2 d172_tl = true := rfl
private def d173_tl : List DesubTree := [(DG 2 1),(DG 2 1)]
private theorem d173_tl_ok : checkDesubChildren certSigmaS10Tbl st_602 (A0.setS 0 1) 1 F 7 d173_tl = true := rfl
private def d174_tl : List DesubTree := [(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 730 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d174_tl_ok : checkDesubChildren certSigmaS10Tbl st_602 ((A0.setS 0 1).setP 1 6) 2 T 0 d174_tl = true := rfl
private def d174 : DesubTree := BS 2 d174_tl
private theorem d174_ok : checkDesubTree certSigmaS10Tbl st_602 ((A0.setS 0 1).setP 1 6) d174 = true := checkDesubTree_branchS_of rfl d174_tl_ok
private def d173_l6 : List DesubTree := d174 :: d173_tl
private theorem d173_l6_ok : checkDesubChildren certSigmaS10Tbl st_602 (A0.setS 0 1) 1 F 6 d173_l6 = true := checkDesubChildren_cons_of d174_ok d173_tl_ok
private def d175 : DesubTree := (DG 2 1)
private theorem d175_ok : checkDesubTree certSigmaS10Tbl st_602 ((A0.setS 0 1).setP 1 5) d175 = true := rfl
private def d173_l5 : List DesubTree := d175 :: d173_l6
private theorem d173_l5_ok : checkDesubChildren certSigmaS10Tbl st_602 (A0.setS 0 1) 1 F 5 d173_l5 = true := checkDesubChildren_cons_of d175_ok d173_l6_ok
private def d176 : DesubTree := (DG 2 1)
private theorem d176_ok : checkDesubTree certSigmaS10Tbl st_602 ((A0.setS 0 1).setP 1 4) d176 = true := rfl
private def d173_l4 : List DesubTree := d176 :: d173_l5
private theorem d173_l4_ok : checkDesubChildren certSigmaS10Tbl st_602 (A0.setS 0 1) 1 F 4 d173_l4 = true := checkDesubChildren_cons_of d176_ok d173_l5_ok
private def d177 : DesubTree := (DG 2 1)
private theorem d177_ok : checkDesubTree certSigmaS10Tbl st_602 ((A0.setS 0 1).setP 1 3) d177 = true := rfl
private def d173_l3 : List DesubTree := d177 :: d173_l4
private theorem d173_l3_ok : checkDesubChildren certSigmaS10Tbl st_602 (A0.setS 0 1) 1 F 3 d173_l3 = true := checkDesubChildren_cons_of d177_ok d173_l4_ok
private def d178 : DesubTree := (DG 2 1)
private theorem d178_ok : checkDesubTree certSigmaS10Tbl st_602 ((A0.setS 0 1).setP 1 2) d178 = true := rfl
private def d173_l2 : List DesubTree := d178 :: d173_l3
private theorem d173_l2_ok : checkDesubChildren certSigmaS10Tbl st_602 (A0.setS 0 1) 1 F 2 d173_l2 = true := checkDesubChildren_cons_of d178_ok d173_l3_ok
private def d179 : DesubTree := (DG 2 1)
private theorem d179_ok : checkDesubTree certSigmaS10Tbl st_602 ((A0.setS 0 1).setP 1 1) d179 = true := rfl
private def d173_l1 : List DesubTree := d179 :: d173_l2
private theorem d173_l1_ok : checkDesubChildren certSigmaS10Tbl st_602 (A0.setS 0 1) 1 F 1 d173_l1 = true := checkDesubChildren_cons_of d179_ok d173_l2_ok
private def d180 : DesubTree := (DG 2 1)
private theorem d180_ok : checkDesubTree certSigmaS10Tbl st_602 ((A0.setS 0 1).setP 1 0) d180 = true := rfl
private def d173_l0 : List DesubTree := d180 :: d173_l1
private theorem d173_l0_ok : checkDesubChildren certSigmaS10Tbl st_602 (A0.setS 0 1) 1 F 0 d173_l0 = true := checkDesubChildren_cons_of d180_ok d173_l1_ok
private def d173 : DesubTree := BP 1 d173_l0
private theorem d173_ok : checkDesubTree certSigmaS10Tbl st_602 (A0.setS 0 1) d173 = true := checkDesubTree_branchP_of rfl d173_l0_ok
private def d172_l1 : List DesubTree := d173 :: d172_tl
private theorem d172_l1_ok : checkDesubChildren certSigmaS10Tbl st_602 A0 0 T 1 d172_l1 = true := checkDesubChildren_cons_of d173_ok d172_tl_ok
private def d181 : DesubTree := (DL 0)
private theorem d181_ok : checkDesubTree certSigmaS10Tbl st_602 (A0.setS 0 0) d181 = true := rfl
private def d172_l0 : List DesubTree := d181 :: d172_l1
private theorem d172_l0_ok : checkDesubChildren certSigmaS10Tbl st_602 A0 0 T 0 d172_l0 = true := checkDesubChildren_cons_of d181_ok d172_l1_ok
private def d172 : DesubTree := BS 0 d172_l0
private theorem d172_ok : checkDesubTree certSigmaS10Tbl st_602 A0 d172 = true := checkDesubTree_branchS_of rfl d172_l0_ok
private theorem st_602_ok : ∃ st mv, certSigmaS10Tbl.get 602 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_602) (mv := MD d172) rfl (checkSigmaMove_desub_of rfl d172_ok)

private def st_603 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T]] [] [])] 7)
private def d182_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d182_tl_ok : checkDesubChildren certSigmaS10Tbl st_603 A0 0 T 1 d182_tl = true := rfl
private def d183_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d183_tl_ok : checkDesubChildren certSigmaS10Tbl st_603 (A0.setS 0 0) 1 F 1 d183_tl = true := rfl
private def d184_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 2 [(DN (SW 2 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d184_tl_ok : checkDesubChildren certSigmaS10Tbl st_603 ((A0.setS 0 0).setP 1 0) 2 T 0 d184_tl = true := rfl
private def d184 : DesubTree := BS 2 d184_tl
private theorem d184_ok : checkDesubTree certSigmaS10Tbl st_603 ((A0.setS 0 0).setP 1 0) d184 = true := checkDesubTree_branchS_of rfl d184_tl_ok
private def d183_l0 : List DesubTree := d184 :: d183_tl
private theorem d183_l0_ok : checkDesubChildren certSigmaS10Tbl st_603 (A0.setS 0 0) 1 F 0 d183_l0 = true := checkDesubChildren_cons_of d184_ok d183_tl_ok
private def d183 : DesubTree := BP 1 d183_l0
private theorem d183_ok : checkDesubTree certSigmaS10Tbl st_603 (A0.setS 0 0) d183 = true := checkDesubTree_branchP_of rfl d183_l0_ok
private def d182_l0 : List DesubTree := d183 :: d182_tl
private theorem d182_l0_ok : checkDesubChildren certSigmaS10Tbl st_603 A0 0 T 0 d182_l0 = true := checkDesubChildren_cons_of d183_ok d182_tl_ok
private def d182 : DesubTree := BS 0 d182_l0
private theorem d182_ok : checkDesubTree certSigmaS10Tbl st_603 A0 d182 = true := checkDesubTree_branchS_of rfl d182_l0_ok
private theorem st_603_ok : ∃ st mv, certSigmaS10Tbl.get 603 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_603) (mv := MD d182) rfl (checkSigmaMove_desub_of rfl d182_ok)

private def st_604 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d185_tl : List DesubTree := [(BP 1 [(BS 1 [(BP 0 [(DN (SW 731 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d185_tl_ok : checkDesubChildren certSigmaS10Tbl st_604 A0 0 T 0 d185_tl = true := rfl
private def d185 : DesubTree := BS 0 d185_tl
private theorem d185_ok : checkDesubTree certSigmaS10Tbl st_604 A0 d185 = true := checkDesubTree_branchS_of rfl d185_tl_ok
private theorem st_604_ok : ∃ st mv, certSigmaS10Tbl.get 604 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_604) (mv := MD d185) rfl (checkSigmaMove_desub_of rfl d185_ok)

private def st_605 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d186_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 1 [(DN (SW 732 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d186_tl_ok : checkDesubChildren certSigmaS10Tbl st_605 A0 0 T 0 d186_tl = true := rfl
private def d186 : DesubTree := BS 0 d186_tl
private theorem d186_ok : checkDesubTree certSigmaS10Tbl st_605 A0 d186 = true := checkDesubTree_branchS_of rfl d186_tl_ok
private theorem st_605_ok : ∃ st mv, certSigmaS10Tbl.get 605 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_605) (mv := MD d186) rfl (checkSigmaMove_desub_of rfl d186_ok)

private def st_606 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d187_tl : List DesubTree := [(BP 1 [(BS 1 [(BP 0 [(DN (SW 185 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d187_tl_ok : checkDesubChildren certSigmaS10Tbl st_606 A0 0 T 0 d187_tl = true := rfl
private def d187 : DesubTree := BS 0 d187_tl
private theorem d187_ok : checkDesubTree certSigmaS10Tbl st_606 A0 d187 = true := checkDesubTree_branchS_of rfl d187_tl_ok
private theorem st_606_ok : ∃ st mv, certSigmaS10Tbl.get 606 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_606) (mv := MD d187) rfl (checkSigmaMove_desub_of rfl d187_ok)

private def st_607 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] [])] 7)
private def d188_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d188_tl_ok : checkDesubChildren certSigmaS10Tbl st_607 A0 0 T 1 d188_tl = true := rfl
private def d189_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d189_tl_ok : checkDesubChildren certSigmaS10Tbl st_607 (A0.setS 0 0) 1 F 1 d189_tl = true := rfl
private def d190_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 2 [(DN (SW 3 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d190_tl_ok : checkDesubChildren certSigmaS10Tbl st_607 ((A0.setS 0 0).setP 1 0) 2 T 0 d190_tl = true := rfl
private def d190 : DesubTree := BS 2 d190_tl
private theorem d190_ok : checkDesubTree certSigmaS10Tbl st_607 ((A0.setS 0 0).setP 1 0) d190 = true := checkDesubTree_branchS_of rfl d190_tl_ok
private def d189_l0 : List DesubTree := d190 :: d189_tl
private theorem d189_l0_ok : checkDesubChildren certSigmaS10Tbl st_607 (A0.setS 0 0) 1 F 0 d189_l0 = true := checkDesubChildren_cons_of d190_ok d189_tl_ok
private def d189 : DesubTree := BP 1 d189_l0
private theorem d189_ok : checkDesubTree certSigmaS10Tbl st_607 (A0.setS 0 0) d189 = true := checkDesubTree_branchP_of rfl d189_l0_ok
private def d188_l0 : List DesubTree := d189 :: d188_tl
private theorem d188_l0_ok : checkDesubChildren certSigmaS10Tbl st_607 A0 0 T 0 d188_l0 = true := checkDesubChildren_cons_of d189_ok d188_tl_ok
private def d188 : DesubTree := BS 0 d188_l0
private theorem d188_ok : checkDesubTree certSigmaS10Tbl st_607 A0 d188 = true := checkDesubTree_branchS_of rfl d188_l0_ok
private theorem st_607_ok : ∃ st mv, certSigmaS10Tbl.get 607 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_607) (mv := MD d188) rfl (checkSigmaMove_desub_of rfl d188_ok)

private def st_608 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d191_tl : List DesubTree := [(BP 1 [(BS 1 [(BP 0 [(DN (SW 733 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d191_tl_ok : checkDesubChildren certSigmaS10Tbl st_608 A0 0 T 0 d191_tl = true := rfl
private def d191 : DesubTree := BS 0 d191_tl
private theorem d191_ok : checkDesubTree certSigmaS10Tbl st_608 A0 d191 = true := checkDesubTree_branchS_of rfl d191_tl_ok
private theorem st_608_ok : ∃ st mv, certSigmaS10Tbl.get 608 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_608) (mv := MD d191) rfl (checkSigmaMove_desub_of rfl d191_ok)

private def st_609 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d192_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 1 [(DN (SW 734 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d192_tl_ok : checkDesubChildren certSigmaS10Tbl st_609 A0 0 T 0 d192_tl = true := rfl
private def d192 : DesubTree := BS 0 d192_tl
private theorem d192_ok : checkDesubTree certSigmaS10Tbl st_609 A0 d192 = true := checkDesubTree_branchS_of rfl d192_tl_ok
private theorem st_609_ok : ∃ st mv, certSigmaS10Tbl.get 609 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_609) (mv := MD d192) rfl (checkSigmaMove_desub_of rfl d192_ok)

private def st_610 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d193_tl : List DesubTree := [(BP 1 [(BS 1 [(BP 0 [(DN (SW 194 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d193_tl_ok : checkDesubChildren certSigmaS10Tbl st_610 A0 0 T 0 d193_tl = true := rfl
private def d193 : DesubTree := BS 0 d193_tl
private theorem d193_ok : checkDesubTree certSigmaS10Tbl st_610 A0 d193 = true := checkDesubTree_branchS_of rfl d193_tl_ok
private theorem st_610_ok : ∃ st mv, certSigmaS10Tbl.get 610 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_610) (mv := MD d193) rfl (checkSigmaMove_desub_of rfl d193_ok)

private def st_611 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F,T,T,F,F,T]] [] [])] 7)
private def d194_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d194_tl_ok : checkDesubChildren certSigmaS10Tbl st_611 A0 0 T 1 d194_tl = true := rfl
private def d195_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d195_tl_ok : checkDesubChildren certSigmaS10Tbl st_611 (A0.setS 0 0) 1 F 1 d195_tl = true := rfl
private def d196_tl : List DesubTree := [(BP 0 [(BS 1 [(BP 2 [(DN (SW 98 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d196_tl_ok : checkDesubChildren certSigmaS10Tbl st_611 ((A0.setS 0 0).setP 1 0) 2 T 0 d196_tl = true := rfl
private def d196 : DesubTree := BS 2 d196_tl
private theorem d196_ok : checkDesubTree certSigmaS10Tbl st_611 ((A0.setS 0 0).setP 1 0) d196 = true := checkDesubTree_branchS_of rfl d196_tl_ok
private def d195_l0 : List DesubTree := d196 :: d195_tl
private theorem d195_l0_ok : checkDesubChildren certSigmaS10Tbl st_611 (A0.setS 0 0) 1 F 0 d195_l0 = true := checkDesubChildren_cons_of d196_ok d195_tl_ok
private def d195 : DesubTree := BP 1 d195_l0
private theorem d195_ok : checkDesubTree certSigmaS10Tbl st_611 (A0.setS 0 0) d195 = true := checkDesubTree_branchP_of rfl d195_l0_ok
private def d194_l0 : List DesubTree := d195 :: d194_tl
private theorem d194_l0_ok : checkDesubChildren certSigmaS10Tbl st_611 A0 0 T 0 d194_l0 = true := checkDesubChildren_cons_of d195_ok d194_tl_ok
private def d194 : DesubTree := BS 0 d194_l0
private theorem d194_ok : checkDesubTree certSigmaS10Tbl st_611 A0 d194 = true := checkDesubTree_branchS_of rfl d194_l0_ok
private theorem st_611_ok : ∃ st mv, certSigmaS10Tbl.get 611 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_611) (mv := MD d194) rfl (checkSigmaMove_desub_of rfl d194_ok)

private def st_612 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d197_tl : List DesubTree := [(BP 1 [(BS 1 [(BP 0 [(DN (SW 735 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d197_tl_ok : checkDesubChildren certSigmaS10Tbl st_612 A0 0 T 0 d197_tl = true := rfl
private def d197 : DesubTree := BS 0 d197_tl
private theorem d197_ok : checkDesubTree certSigmaS10Tbl st_612 A0 d197 = true := checkDesubTree_branchS_of rfl d197_tl_ok
private theorem st_612_ok : ∃ st mv, certSigmaS10Tbl.get 612 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_612) (mv := MD d197) rfl (checkSigmaMove_desub_of rfl d197_ok)

private def st_613 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] [])] 3)
private def d198_tl : List DesubTree := [(BP 1 [(BS 1 [(BP 0 [(DN (SW 736 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d198_tl_ok : checkDesubChildren certSigmaS10Tbl st_613 A0 0 T 0 d198_tl = true := rfl
private def d198 : DesubTree := BS 0 d198_tl
private theorem d198_ok : checkDesubTree certSigmaS10Tbl st_613 A0 d198 = true := checkDesubTree_branchS_of rfl d198_tl_ok
private theorem st_613_ok : ∃ st mv, certSigmaS10Tbl.get 613 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_613) (mv := MD d198) rfl (checkSigmaMove_desub_of rfl d198_ok)

private def st_614 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,F,T,T,F]] [] [])] 7)
private def d199_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d199_tl_ok : checkDesubChildren certSigmaS10Tbl st_614 A0 0 T 3 d199_tl = true := rfl
private def d200_tl : List DesubTree := [(DG 2 1)]
private theorem d200_tl_ok : checkDesubChildren certSigmaS10Tbl st_614 (A0.setS 0 2) 1 F 8 d200_tl = true := rfl
private def d201_tl : List DesubTree := [(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 730 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d201_tl_ok : checkDesubChildren certSigmaS10Tbl st_614 ((A0.setS 0 2).setP 1 7) 2 T 0 d201_tl = true := rfl
private def d201 : DesubTree := BS 2 d201_tl
private theorem d201_ok : checkDesubTree certSigmaS10Tbl st_614 ((A0.setS 0 2).setP 1 7) d201 = true := checkDesubTree_branchS_of rfl d201_tl_ok
private def d200_l7 : List DesubTree := d201 :: d200_tl
private theorem d200_l7_ok : checkDesubChildren certSigmaS10Tbl st_614 (A0.setS 0 2) 1 F 7 d200_l7 = true := checkDesubChildren_cons_of d201_ok d200_tl_ok
private def d202 : DesubTree := (DG 2 1)
private theorem d202_ok : checkDesubTree certSigmaS10Tbl st_614 ((A0.setS 0 2).setP 1 6) d202 = true := rfl
private def d200_l6 : List DesubTree := d202 :: d200_l7
private theorem d200_l6_ok : checkDesubChildren certSigmaS10Tbl st_614 (A0.setS 0 2) 1 F 6 d200_l6 = true := checkDesubChildren_cons_of d202_ok d200_l7_ok
private def d203 : DesubTree := (DG 2 1)
private theorem d203_ok : checkDesubTree certSigmaS10Tbl st_614 ((A0.setS 0 2).setP 1 5) d203 = true := rfl
private def d200_l5 : List DesubTree := d203 :: d200_l6
private theorem d200_l5_ok : checkDesubChildren certSigmaS10Tbl st_614 (A0.setS 0 2) 1 F 5 d200_l5 = true := checkDesubChildren_cons_of d203_ok d200_l6_ok
private def d204 : DesubTree := (DG 2 1)
private theorem d204_ok : checkDesubTree certSigmaS10Tbl st_614 ((A0.setS 0 2).setP 1 4) d204 = true := rfl
private def d200_l4 : List DesubTree := d204 :: d200_l5
private theorem d200_l4_ok : checkDesubChildren certSigmaS10Tbl st_614 (A0.setS 0 2) 1 F 4 d200_l4 = true := checkDesubChildren_cons_of d204_ok d200_l5_ok
private def d205 : DesubTree := (DG 2 1)
private theorem d205_ok : checkDesubTree certSigmaS10Tbl st_614 ((A0.setS 0 2).setP 1 3) d205 = true := rfl
private def d200_l3 : List DesubTree := d205 :: d200_l4
private theorem d200_l3_ok : checkDesubChildren certSigmaS10Tbl st_614 (A0.setS 0 2) 1 F 3 d200_l3 = true := checkDesubChildren_cons_of d205_ok d200_l4_ok
private def d206 : DesubTree := (DG 2 1)
private theorem d206_ok : checkDesubTree certSigmaS10Tbl st_614 ((A0.setS 0 2).setP 1 2) d206 = true := rfl
private def d200_l2 : List DesubTree := d206 :: d200_l3
private theorem d200_l2_ok : checkDesubChildren certSigmaS10Tbl st_614 (A0.setS 0 2) 1 F 2 d200_l2 = true := checkDesubChildren_cons_of d206_ok d200_l3_ok
private def d207 : DesubTree := (DG 2 1)
private theorem d207_ok : checkDesubTree certSigmaS10Tbl st_614 ((A0.setS 0 2).setP 1 1) d207 = true := rfl
private def d200_l1 : List DesubTree := d207 :: d200_l2
private theorem d200_l1_ok : checkDesubChildren certSigmaS10Tbl st_614 (A0.setS 0 2) 1 F 1 d200_l1 = true := checkDesubChildren_cons_of d207_ok d200_l2_ok
private def d208 : DesubTree := (DG 2 1)
private theorem d208_ok : checkDesubTree certSigmaS10Tbl st_614 ((A0.setS 0 2).setP 1 0) d208 = true := rfl
private def d200_l0 : List DesubTree := d208 :: d200_l1
private theorem d200_l0_ok : checkDesubChildren certSigmaS10Tbl st_614 (A0.setS 0 2) 1 F 0 d200_l0 = true := checkDesubChildren_cons_of d208_ok d200_l1_ok
private def d200 : DesubTree := BP 1 d200_l0
private theorem d200_ok : checkDesubTree certSigmaS10Tbl st_614 (A0.setS 0 2) d200 = true := checkDesubTree_branchP_of rfl d200_l0_ok
private def d199_l2 : List DesubTree := d200 :: d199_tl
private theorem d199_l2_ok : checkDesubChildren certSigmaS10Tbl st_614 A0 0 T 2 d199_l2 = true := checkDesubChildren_cons_of d200_ok d199_tl_ok
private def d209 : DesubTree := (DL 0)
private theorem d209_ok : checkDesubTree certSigmaS10Tbl st_614 (A0.setS 0 1) d209 = true := rfl
private def d199_l1 : List DesubTree := d209 :: d199_l2
private theorem d199_l1_ok : checkDesubChildren certSigmaS10Tbl st_614 A0 0 T 1 d199_l1 = true := checkDesubChildren_cons_of d209_ok d199_l2_ok
private def d210 : DesubTree := (DL 0)
private theorem d210_ok : checkDesubTree certSigmaS10Tbl st_614 (A0.setS 0 0) d210 = true := rfl
private def d199_l0 : List DesubTree := d210 :: d199_l1
private theorem d199_l0_ok : checkDesubChildren certSigmaS10Tbl st_614 A0 0 T 0 d199_l0 = true := checkDesubChildren_cons_of d210_ok d199_l1_ok
private def d199 : DesubTree := BS 0 d199_l0
private theorem d199_ok : checkDesubTree certSigmaS10Tbl st_614 A0 d199 = true := checkDesubTree_branchS_of rfl d199_l0_ok
private theorem st_614_ok : ∃ st mv, certSigmaS10Tbl.get 614 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_614) (mv := MD d199) rfl (checkSigmaMove_desub_of rfl d199_ok)

private def st_615 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F]] [] [])] 7)
private def d211_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d211_tl_ok : checkDesubChildren certSigmaS10Tbl st_615 A0 0 F 2 d211_tl = true := rfl
private def d212_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d212_tl_ok : checkDesubChildren certSigmaS10Tbl st_615 (A0.setP 0 1) 1 T 6 d212_tl = true := rfl
private def d213_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d213_tl_ok : checkDesubChildren certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 5) 2 F 2 d213_tl = true := rfl
private def d214_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 742 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d214_tl_ok : checkDesubChildren certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 4 d214_tl = true := rfl
private def d215 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 738 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d215_ok : checkDesubTree certSigmaS10Tbl st_615 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3) d215 = true := rfl
private def d214_l3 : List DesubTree := d215 :: d214_tl
private theorem d214_l3_ok : checkDesubChildren certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 3 d214_l3 = true := checkDesubChildren_cons_of d215_ok d214_tl_ok
private def d216 : DesubTree := (DL 0)
private theorem d216_ok : checkDesubTree certSigmaS10Tbl st_615 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 2) d216 = true := rfl
private def d214_l2 : List DesubTree := d216 :: d214_l3
private theorem d214_l2_ok : checkDesubChildren certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 2 d214_l2 = true := checkDesubChildren_cons_of d216_ok d214_l3_ok
private def d217 : DesubTree := (DL 0)
private theorem d217_ok : checkDesubTree certSigmaS10Tbl st_615 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 1) d217 = true := rfl
private def d214_l1 : List DesubTree := d217 :: d214_l2
private theorem d214_l1_ok : checkDesubChildren certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 1 d214_l1 = true := checkDesubChildren_cons_of d217_ok d214_l2_ok
private def d218 : DesubTree := (DL 0)
private theorem d218_ok : checkDesubTree certSigmaS10Tbl st_615 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 0) d218 = true := rfl
private def d214_l0 : List DesubTree := d218 :: d214_l1
private theorem d214_l0_ok : checkDesubChildren certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 0 d214_l0 = true := checkDesubChildren_cons_of d218_ok d214_l1_ok
private def d214 : DesubTree := BS 0 d214_l0
private theorem d214_ok : checkDesubTree certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 5).setP 2 1) d214 = true := checkDesubTree_branchS_of rfl d214_l0_ok
private def d213_l1 : List DesubTree := d214 :: d213_tl
private theorem d213_l1_ok : checkDesubChildren certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 5) 2 F 1 d213_l1 = true := checkDesubChildren_cons_of d214_ok d213_tl_ok
private def d219 : DesubTree := (DG 6 1)
private theorem d219_ok : checkDesubTree certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 5).setP 2 0) d219 = true := rfl
private def d213_l0 : List DesubTree := d219 :: d213_l1
private theorem d213_l0_ok : checkDesubChildren certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 5) 2 F 0 d213_l0 = true := checkDesubChildren_cons_of d219_ok d213_l1_ok
private def d213 : DesubTree := BP 2 d213_l0
private theorem d213_ok : checkDesubTree certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 5) d213 = true := checkDesubTree_branchP_of rfl d213_l0_ok
private def d212_l5 : List DesubTree := d213 :: d212_tl
private theorem d212_l5_ok : checkDesubChildren certSigmaS10Tbl st_615 (A0.setP 0 1) 1 T 5 d212_l5 = true := checkDesubChildren_cons_of d213_ok d212_tl_ok
private def d220 : DesubTree := (DG 2 0)
private theorem d220_ok : checkDesubTree certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 4) d220 = true := rfl
private def d212_l4 : List DesubTree := d220 :: d212_l5
private theorem d212_l4_ok : checkDesubChildren certSigmaS10Tbl st_615 (A0.setP 0 1) 1 T 4 d212_l4 = true := checkDesubChildren_cons_of d220_ok d212_l5_ok
private def d221_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d221_tl_ok : checkDesubChildren certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 3) 2 F 2 d221_tl = true := rfl
private def d222_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 741 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 743 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d222_tl_ok : checkDesubChildren certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 4 d222_tl = true := rfl
private def d223 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d223_ok : checkDesubTree certSigmaS10Tbl st_615 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3) d223 = true := rfl
private def d222_l3 : List DesubTree := d223 :: d222_tl
private theorem d222_l3_ok : checkDesubChildren certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 3 d222_l3 = true := checkDesubChildren_cons_of d223_ok d222_tl_ok
private def d224 : DesubTree := (DL 0)
private theorem d224_ok : checkDesubTree certSigmaS10Tbl st_615 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 2) d224 = true := rfl
private def d222_l2 : List DesubTree := d224 :: d222_l3
private theorem d222_l2_ok : checkDesubChildren certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 2 d222_l2 = true := checkDesubChildren_cons_of d224_ok d222_l3_ok
private def d225 : DesubTree := (DL 0)
private theorem d225_ok : checkDesubTree certSigmaS10Tbl st_615 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 1) d225 = true := rfl
private def d222_l1 : List DesubTree := d225 :: d222_l2
private theorem d222_l1_ok : checkDesubChildren certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 1 d222_l1 = true := checkDesubChildren_cons_of d225_ok d222_l2_ok
private def d226 : DesubTree := (DL 0)
private theorem d226_ok : checkDesubTree certSigmaS10Tbl st_615 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 0) d226 = true := rfl
private def d222_l0 : List DesubTree := d226 :: d222_l1
private theorem d222_l0_ok : checkDesubChildren certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 0 d222_l0 = true := checkDesubChildren_cons_of d226_ok d222_l1_ok
private def d222 : DesubTree := BS 0 d222_l0
private theorem d222_ok : checkDesubTree certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 3).setP 2 1) d222 = true := checkDesubTree_branchS_of rfl d222_l0_ok
private def d221_l1 : List DesubTree := d222 :: d221_tl
private theorem d221_l1_ok : checkDesubChildren certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 3) 2 F 1 d221_l1 = true := checkDesubChildren_cons_of d222_ok d221_tl_ok
private def d227 : DesubTree := (DG 6 1)
private theorem d227_ok : checkDesubTree certSigmaS10Tbl st_615 (((A0.setP 0 1).setS 1 3).setP 2 0) d227 = true := rfl
private def d221_l0 : List DesubTree := d227 :: d221_l1
private theorem d221_l0_ok : checkDesubChildren certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 3) 2 F 0 d221_l0 = true := checkDesubChildren_cons_of d227_ok d221_l1_ok
private def d221 : DesubTree := BP 2 d221_l0
private theorem d221_ok : checkDesubTree certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 3) d221 = true := checkDesubTree_branchP_of rfl d221_l0_ok
private def d212_l3 : List DesubTree := d221 :: d212_l4
private theorem d212_l3_ok : checkDesubChildren certSigmaS10Tbl st_615 (A0.setP 0 1) 1 T 3 d212_l3 = true := checkDesubChildren_cons_of d221_ok d212_l4_ok
private def d228 : DesubTree := (DG 2 0)
private theorem d228_ok : checkDesubTree certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 2) d228 = true := rfl
private def d212_l2 : List DesubTree := d228 :: d212_l3
private theorem d212_l2_ok : checkDesubChildren certSigmaS10Tbl st_615 (A0.setP 0 1) 1 T 2 d212_l2 = true := checkDesubChildren_cons_of d228_ok d212_l3_ok
private def d229 : DesubTree := (DG 2 0)
private theorem d229_ok : checkDesubTree certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 1) d229 = true := rfl
private def d212_l1 : List DesubTree := d229 :: d212_l2
private theorem d212_l1_ok : checkDesubChildren certSigmaS10Tbl st_615 (A0.setP 0 1) 1 T 1 d212_l1 = true := checkDesubChildren_cons_of d229_ok d212_l2_ok
private def d230 : DesubTree := (DG 2 0)
private theorem d230_ok : checkDesubTree certSigmaS10Tbl st_615 ((A0.setP 0 1).setS 1 0) d230 = true := rfl
private def d212_l0 : List DesubTree := d230 :: d212_l1
private theorem d212_l0_ok : checkDesubChildren certSigmaS10Tbl st_615 (A0.setP 0 1) 1 T 0 d212_l0 = true := checkDesubChildren_cons_of d230_ok d212_l1_ok
private def d212 : DesubTree := BS 1 d212_l0
private theorem d212_ok : checkDesubTree certSigmaS10Tbl st_615 (A0.setP 0 1) d212 = true := checkDesubTree_branchS_of rfl d212_l0_ok
private def d211_l1 : List DesubTree := d212 :: d211_tl
private theorem d211_l1_ok : checkDesubChildren certSigmaS10Tbl st_615 A0 0 F 1 d211_l1 = true := checkDesubChildren_cons_of d212_ok d211_tl_ok
private def d231 : DesubTree := (DR 0)
private theorem d231_ok : checkDesubTree certSigmaS10Tbl st_615 (A0.setP 0 0) d231 = true := rfl
private def d211_l0 : List DesubTree := d231 :: d211_l1
private theorem d211_l0_ok : checkDesubChildren certSigmaS10Tbl st_615 A0 0 F 0 d211_l0 = true := checkDesubChildren_cons_of d231_ok d211_l1_ok
private def d211 : DesubTree := BP 0 d211_l0
private theorem d211_ok : checkDesubTree certSigmaS10Tbl st_615 A0 d211 = true := checkDesubTree_branchP_of rfl d211_l0_ok
private theorem st_615_ok : ∃ st mv, certSigmaS10Tbl.get 615 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_615) (mv := MD d211) rfl (checkSigmaMove_desub_of rfl d211_ok)

private def st_616 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d232_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d232_tl_ok : checkDesubChildren certSigmaS10Tbl st_616 A0 0 F 2 d232_tl = true := rfl
private def d233_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 748 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d233_tl_ok : checkDesubChildren certSigmaS10Tbl st_616 (A0.setP 0 1) 1 T 4 d233_tl = true := rfl
private def d234 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 747 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d234_ok : checkDesubTree certSigmaS10Tbl st_616 ((A0.setP 0 1).setS 1 3) d234 = true := rfl
private def d233_l3 : List DesubTree := d234 :: d233_tl
private theorem d233_l3_ok : checkDesubChildren certSigmaS10Tbl st_616 (A0.setP 0 1) 1 T 3 d233_l3 = true := checkDesubChildren_cons_of d234_ok d233_tl_ok
private def d235 : DesubTree := (DG 3 0)
private theorem d235_ok : checkDesubTree certSigmaS10Tbl st_616 ((A0.setP 0 1).setS 1 2) d235 = true := rfl
private def d233_l2 : List DesubTree := d235 :: d233_l3
private theorem d233_l2_ok : checkDesubChildren certSigmaS10Tbl st_616 (A0.setP 0 1) 1 T 2 d233_l2 = true := checkDesubChildren_cons_of d235_ok d233_l3_ok
private def d236 : DesubTree := (DG 3 0)
private theorem d236_ok : checkDesubTree certSigmaS10Tbl st_616 ((A0.setP 0 1).setS 1 1) d236 = true := rfl
private def d233_l1 : List DesubTree := d236 :: d233_l2
private theorem d233_l1_ok : checkDesubChildren certSigmaS10Tbl st_616 (A0.setP 0 1) 1 T 1 d233_l1 = true := checkDesubChildren_cons_of d236_ok d233_l2_ok
private def d237 : DesubTree := (DG 3 0)
private theorem d237_ok : checkDesubTree certSigmaS10Tbl st_616 ((A0.setP 0 1).setS 1 0) d237 = true := rfl
private def d233_l0 : List DesubTree := d237 :: d233_l1
private theorem d233_l0_ok : checkDesubChildren certSigmaS10Tbl st_616 (A0.setP 0 1) 1 T 0 d233_l0 = true := checkDesubChildren_cons_of d237_ok d233_l1_ok
private def d233 : DesubTree := BS 1 d233_l0
private theorem d233_ok : checkDesubTree certSigmaS10Tbl st_616 (A0.setP 0 1) d233 = true := checkDesubTree_branchS_of rfl d233_l0_ok
private def d232_l1 : List DesubTree := d233 :: d232_tl
private theorem d232_l1_ok : checkDesubChildren certSigmaS10Tbl st_616 A0 0 F 1 d232_l1 = true := checkDesubChildren_cons_of d233_ok d232_tl_ok
private def d238 : DesubTree := (DR 0)
private theorem d238_ok : checkDesubTree certSigmaS10Tbl st_616 (A0.setP 0 0) d238 = true := rfl
private def d232_l0 : List DesubTree := d238 :: d232_l1
private theorem d232_l0_ok : checkDesubChildren certSigmaS10Tbl st_616 A0 0 F 0 d232_l0 = true := checkDesubChildren_cons_of d238_ok d232_l1_ok
private def d232 : DesubTree := BP 0 d232_l0
private theorem d232_ok : checkDesubTree certSigmaS10Tbl st_616 A0 d232 = true := checkDesubTree_branchP_of rfl d232_l0_ok
private theorem st_616_ok : ∃ st mv, certSigmaS10Tbl.get 616 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_616) (mv := MD d232) rfl (checkSigmaMove_desub_of rfl d232_ok)

private def st_617 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d239_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d239_tl_ok : checkDesubChildren certSigmaS10Tbl st_617 A0 0 F 2 d239_tl = true := rfl
private def d240_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 751 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 752 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d240_tl_ok : checkDesubChildren certSigmaS10Tbl st_617 (A0.setP 0 1) 0 T 4 d240_tl = true := rfl
private def d241 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 749 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 750 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d241_ok : checkDesubTree certSigmaS10Tbl st_617 ((A0.setP 0 1).setS 0 3) d241 = true := rfl
private def d240_l3 : List DesubTree := d241 :: d240_tl
private theorem d240_l3_ok : checkDesubChildren certSigmaS10Tbl st_617 (A0.setP 0 1) 0 T 3 d240_l3 = true := checkDesubChildren_cons_of d241_ok d240_tl_ok
private def d242 : DesubTree := (DL 0)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl st_617 ((A0.setP 0 1).setS 0 2) d242 = true := rfl
private def d240_l2 : List DesubTree := d242 :: d240_l3
private theorem d240_l2_ok : checkDesubChildren certSigmaS10Tbl st_617 (A0.setP 0 1) 0 T 2 d240_l2 = true := checkDesubChildren_cons_of d242_ok d240_l3_ok
private def d243 : DesubTree := (DL 0)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl st_617 ((A0.setP 0 1).setS 0 1) d243 = true := rfl
private def d240_l1 : List DesubTree := d243 :: d240_l2
private theorem d240_l1_ok : checkDesubChildren certSigmaS10Tbl st_617 (A0.setP 0 1) 0 T 1 d240_l1 = true := checkDesubChildren_cons_of d243_ok d240_l2_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl st_617 ((A0.setP 0 1).setS 0 0) d244 = true := rfl
private def d240_l0 : List DesubTree := d244 :: d240_l1
private theorem d240_l0_ok : checkDesubChildren certSigmaS10Tbl st_617 (A0.setP 0 1) 0 T 0 d240_l0 = true := checkDesubChildren_cons_of d244_ok d240_l1_ok
private def d240 : DesubTree := BS 0 d240_l0
private theorem d240_ok : checkDesubTree certSigmaS10Tbl st_617 (A0.setP 0 1) d240 = true := checkDesubTree_branchS_of rfl d240_l0_ok
private def d239_l1 : List DesubTree := d240 :: d239_tl
private theorem d239_l1_ok : checkDesubChildren certSigmaS10Tbl st_617 A0 0 F 1 d239_l1 = true := checkDesubChildren_cons_of d240_ok d239_tl_ok
private def d245 : DesubTree := (DR 0)
private theorem d245_ok : checkDesubTree certSigmaS10Tbl st_617 (A0.setP 0 0) d245 = true := rfl
private def d239_l0 : List DesubTree := d245 :: d239_l1
private theorem d239_l0_ok : checkDesubChildren certSigmaS10Tbl st_617 A0 0 F 0 d239_l0 = true := checkDesubChildren_cons_of d245_ok d239_l1_ok
private def d239 : DesubTree := BP 0 d239_l0
private theorem d239_ok : checkDesubTree certSigmaS10Tbl st_617 A0 d239 = true := checkDesubTree_branchP_of rfl d239_l0_ok
private theorem st_617_ok : ∃ st mv, certSigmaS10Tbl.get 617 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_617) (mv := MD d239) rfl (checkSigmaMove_desub_of rfl d239_ok)

private def st_618 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d246_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d246_tl_ok : checkDesubChildren certSigmaS10Tbl st_618 A0 0 F 2 d246_tl = true := rfl
private def d247_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 754 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 756 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d247_tl_ok : checkDesubChildren certSigmaS10Tbl st_618 (A0.setP 0 1) 1 T 4 d247_tl = true := rfl
private def d248 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 755 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d248_ok : checkDesubTree certSigmaS10Tbl st_618 ((A0.setP 0 1).setS 1 3) d248 = true := rfl
private def d247_l3 : List DesubTree := d248 :: d247_tl
private theorem d247_l3_ok : checkDesubChildren certSigmaS10Tbl st_618 (A0.setP 0 1) 1 T 3 d247_l3 = true := checkDesubChildren_cons_of d248_ok d247_tl_ok
private def d249 : DesubTree := (DG 3 0)
private theorem d249_ok : checkDesubTree certSigmaS10Tbl st_618 ((A0.setP 0 1).setS 1 2) d249 = true := rfl
private def d247_l2 : List DesubTree := d249 :: d247_l3
private theorem d247_l2_ok : checkDesubChildren certSigmaS10Tbl st_618 (A0.setP 0 1) 1 T 2 d247_l2 = true := checkDesubChildren_cons_of d249_ok d247_l3_ok
private def d250 : DesubTree := (DG 3 0)
private theorem d250_ok : checkDesubTree certSigmaS10Tbl st_618 ((A0.setP 0 1).setS 1 1) d250 = true := rfl
private def d247_l1 : List DesubTree := d250 :: d247_l2
private theorem d247_l1_ok : checkDesubChildren certSigmaS10Tbl st_618 (A0.setP 0 1) 1 T 1 d247_l1 = true := checkDesubChildren_cons_of d250_ok d247_l2_ok
private def d251 : DesubTree := (DG 3 0)
private theorem d251_ok : checkDesubTree certSigmaS10Tbl st_618 ((A0.setP 0 1).setS 1 0) d251 = true := rfl
private def d247_l0 : List DesubTree := d251 :: d247_l1
private theorem d247_l0_ok : checkDesubChildren certSigmaS10Tbl st_618 (A0.setP 0 1) 1 T 0 d247_l0 = true := checkDesubChildren_cons_of d251_ok d247_l1_ok
private def d247 : DesubTree := BS 1 d247_l0
private theorem d247_ok : checkDesubTree certSigmaS10Tbl st_618 (A0.setP 0 1) d247 = true := checkDesubTree_branchS_of rfl d247_l0_ok
private def d246_l1 : List DesubTree := d247 :: d246_tl
private theorem d246_l1_ok : checkDesubChildren certSigmaS10Tbl st_618 A0 0 F 1 d246_l1 = true := checkDesubChildren_cons_of d247_ok d246_tl_ok
private def d252 : DesubTree := (DR 0)
private theorem d252_ok : checkDesubTree certSigmaS10Tbl st_618 (A0.setP 0 0) d252 = true := rfl
private def d246_l0 : List DesubTree := d252 :: d246_l1
private theorem d246_l0_ok : checkDesubChildren certSigmaS10Tbl st_618 A0 0 F 0 d246_l0 = true := checkDesubChildren_cons_of d252_ok d246_l1_ok
private def d246 : DesubTree := BP 0 d246_l0
private theorem d246_ok : checkDesubTree certSigmaS10Tbl st_618 A0 d246 = true := checkDesubTree_branchP_of rfl d246_l0_ok
private theorem st_618_ok : ∃ st mv, certSigmaS10Tbl.get 618 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_618) (mv := MD d246) rfl (checkSigmaMove_desub_of rfl d246_ok)

private def st_619 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [])] 7)
private def d253_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d253_tl_ok : checkDesubChildren certSigmaS10Tbl st_619 A0 0 T 6 d253_tl = true := rfl
private def d254_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d254_tl_ok : checkDesubChildren certSigmaS10Tbl st_619 (A0.setS 0 5) 1 F 2 d254_tl = true := rfl
private def d255_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DL 7),(DG 6 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d255_tl_ok : checkDesubChildren certSigmaS10Tbl st_619 ((A0.setS 0 5).setP 1 1) 2 T 0 d255_tl = true := rfl
private def d255 : DesubTree := BS 2 d255_tl
private theorem d255_ok : checkDesubTree certSigmaS10Tbl st_619 ((A0.setS 0 5).setP 1 1) d255 = true := checkDesubTree_branchS_of rfl d255_tl_ok
private def d254_l1 : List DesubTree := d255 :: d254_tl
private theorem d254_l1_ok : checkDesubChildren certSigmaS10Tbl st_619 (A0.setS 0 5) 1 F 1 d254_l1 = true := checkDesubChildren_cons_of d255_ok d254_tl_ok
private def d256 : DesubTree := (DG 2 1)
private theorem d256_ok : checkDesubTree certSigmaS10Tbl st_619 ((A0.setS 0 5).setP 1 0) d256 = true := rfl
private def d254_l0 : List DesubTree := d256 :: d254_l1
private theorem d254_l0_ok : checkDesubChildren certSigmaS10Tbl st_619 (A0.setS 0 5) 1 F 0 d254_l0 = true := checkDesubChildren_cons_of d256_ok d254_l1_ok
private def d254 : DesubTree := BP 1 d254_l0
private theorem d254_ok : checkDesubTree certSigmaS10Tbl st_619 (A0.setS 0 5) d254 = true := checkDesubTree_branchP_of rfl d254_l0_ok
private def d253_l5 : List DesubTree := d254 :: d253_tl
private theorem d253_l5_ok : checkDesubChildren certSigmaS10Tbl st_619 A0 0 T 5 d253_l5 = true := checkDesubChildren_cons_of d254_ok d253_tl_ok
private def d257 : DesubTree := (DL 0)
private theorem d257_ok : checkDesubTree certSigmaS10Tbl st_619 (A0.setS 0 4) d257 = true := rfl
private def d253_l4 : List DesubTree := d257 :: d253_l5
private theorem d253_l4_ok : checkDesubChildren certSigmaS10Tbl st_619 A0 0 T 4 d253_l4 = true := checkDesubChildren_cons_of d257_ok d253_l5_ok
private def d258 : DesubTree := (DL 0)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl st_619 (A0.setS 0 3) d258 = true := rfl
private def d253_l3 : List DesubTree := d258 :: d253_l4
private theorem d253_l3_ok : checkDesubChildren certSigmaS10Tbl st_619 A0 0 T 3 d253_l3 = true := checkDesubChildren_cons_of d258_ok d253_l4_ok
private def d259 : DesubTree := (DL 0)
private theorem d259_ok : checkDesubTree certSigmaS10Tbl st_619 (A0.setS 0 2) d259 = true := rfl
private def d253_l2 : List DesubTree := d259 :: d253_l3
private theorem d253_l2_ok : checkDesubChildren certSigmaS10Tbl st_619 A0 0 T 2 d253_l2 = true := checkDesubChildren_cons_of d259_ok d253_l3_ok
private def d260 : DesubTree := (DL 0)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl st_619 (A0.setS 0 1) d260 = true := rfl
private def d253_l1 : List DesubTree := d260 :: d253_l2
private theorem d253_l1_ok : checkDesubChildren certSigmaS10Tbl st_619 A0 0 T 1 d253_l1 = true := checkDesubChildren_cons_of d260_ok d253_l2_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl st_619 (A0.setS 0 0) d261 = true := rfl
private def d253_l0 : List DesubTree := d261 :: d253_l1
private theorem d253_l0_ok : checkDesubChildren certSigmaS10Tbl st_619 A0 0 T 0 d253_l0 = true := checkDesubChildren_cons_of d261_ok d253_l1_ok
private def d253 : DesubTree := BS 0 d253_l0
private theorem d253_ok : checkDesubTree certSigmaS10Tbl st_619 A0 d253 = true := checkDesubTree_branchS_of rfl d253_l0_ok
private theorem st_619_ok : ∃ st mv, certSigmaS10Tbl.get 619 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_619) (mv := MD d253) rfl (checkSigmaMove_desub_of rfl d253_ok)

private def st_620 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d262_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DN (SW 758 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d262_tl_ok : checkDesubChildren certSigmaS10Tbl st_620 A0 0 T 0 d262_tl = true := rfl
private def d262 : DesubTree := BS 0 d262_tl
private theorem d262_ok : checkDesubTree certSigmaS10Tbl st_620 A0 d262 = true := checkDesubTree_branchS_of rfl d262_tl_ok
private theorem st_620_ok : ∃ st mv, certSigmaS10Tbl.get 620 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_620) (mv := MD d262) rfl (checkSigmaMove_desub_of rfl d262_ok)

private def st_621 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d263_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DG 4 1),(DN (SW 759 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d263_tl_ok : checkDesubChildren certSigmaS10Tbl st_621 A0 0 T 0 d263_tl = true := rfl
private def d263 : DesubTree := BS 0 d263_tl
private theorem d263_ok : checkDesubTree certSigmaS10Tbl st_621 A0 d263 = true := checkDesubTree_branchS_of rfl d263_tl_ok
private theorem st_621_ok : ∃ st mv, certSigmaS10Tbl.get 621 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_621) (mv := MD d263) rfl (checkSigmaMove_desub_of rfl d263_ok)

private def st_622 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d264_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DN (SW 760 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d264_tl_ok : checkDesubChildren certSigmaS10Tbl st_622 A0 0 T 0 d264_tl = true := rfl
private def d264 : DesubTree := BS 0 d264_tl
private theorem d264_ok : checkDesubTree certSigmaS10Tbl st_622 A0 d264 = true := checkDesubTree_branchS_of rfl d264_tl_ok
private theorem st_622_ok : ∃ st mv, certSigmaS10Tbl.get 622 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_622) (mv := MD d264) rfl (checkSigmaMove_desub_of rfl d264_ok)

private def st_623 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T]] [] [])] 7)
private def d265_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d265_tl_ok : checkDesubChildren certSigmaS10Tbl st_623 A0 0 F 4 d265_tl = true := rfl
private def d266_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d266_tl_ok : checkDesubChildren certSigmaS10Tbl st_623 (A0.setP 0 3) 1 T 8 d266_tl = true := rfl
private def d267_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d267_tl_ok : checkDesubChildren certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 7) 2 F 4 d267_tl = true := rfl
private def d268_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 742 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d268_tl_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 5 d268_tl = true := rfl
private def d269 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 738 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DG 3 0),(DN (SW 740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d269_ok : checkDesubTree certSigmaS10Tbl st_623 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4) d269 = true := rfl
private def d268_l4 : List DesubTree := d269 :: d268_tl
private theorem d268_l4_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 4 d268_l4 = true := checkDesubChildren_cons_of d269_ok d268_tl_ok
private def d270 : DesubTree := (DL 0)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl st_623 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 3) d270 = true := rfl
private def d268_l3 : List DesubTree := d270 :: d268_l4
private theorem d268_l3_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 3 d268_l3 = true := checkDesubChildren_cons_of d270_ok d268_l4_ok
private def d271 : DesubTree := (DL 0)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl st_623 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 2) d271 = true := rfl
private def d268_l2 : List DesubTree := d271 :: d268_l3
private theorem d268_l2_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 2 d268_l2 = true := checkDesubChildren_cons_of d271_ok d268_l3_ok
private def d272 : DesubTree := (DL 0)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl st_623 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 1) d272 = true := rfl
private def d268_l1 : List DesubTree := d272 :: d268_l2
private theorem d268_l1_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 1 d268_l1 = true := checkDesubChildren_cons_of d272_ok d268_l2_ok
private def d273 : DesubTree := (DG 1 0)
private theorem d273_ok : checkDesubTree certSigmaS10Tbl st_623 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 0) d273 = true := rfl
private def d268_l0 : List DesubTree := d273 :: d268_l1
private theorem d268_l0_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 0 d268_l0 = true := checkDesubChildren_cons_of d273_ok d268_l1_ok
private def d268 : DesubTree := BS 0 d268_l0
private theorem d268_ok : checkDesubTree certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 7).setP 2 3) d268 = true := checkDesubTree_branchS_of rfl d268_l0_ok
private def d267_l3 : List DesubTree := d268 :: d267_tl
private theorem d267_l3_ok : checkDesubChildren certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 7) 2 F 3 d267_l3 = true := checkDesubChildren_cons_of d268_ok d267_tl_ok
private def d274 : DesubTree := (DG 6 1)
private theorem d274_ok : checkDesubTree certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 7).setP 2 2) d274 = true := rfl
private def d267_l2 : List DesubTree := d274 :: d267_l3
private theorem d267_l2_ok : checkDesubChildren certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 7) 2 F 2 d267_l2 = true := checkDesubChildren_cons_of d274_ok d267_l3_ok
private def d275 : DesubTree := (DG 6 1)
private theorem d275_ok : checkDesubTree certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 7).setP 2 1) d275 = true := rfl
private def d267_l1 : List DesubTree := d275 :: d267_l2
private theorem d267_l1_ok : checkDesubChildren certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 7) 2 F 1 d267_l1 = true := checkDesubChildren_cons_of d275_ok d267_l2_ok
private def d276 : DesubTree := (DG 6 1)
private theorem d276_ok : checkDesubTree certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 7).setP 2 0) d276 = true := rfl
private def d267_l0 : List DesubTree := d276 :: d267_l1
private theorem d267_l0_ok : checkDesubChildren certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 7) 2 F 0 d267_l0 = true := checkDesubChildren_cons_of d276_ok d267_l1_ok
private def d267 : DesubTree := BP 2 d267_l0
private theorem d267_ok : checkDesubTree certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 7) d267 = true := checkDesubTree_branchP_of rfl d267_l0_ok
private def d266_l7 : List DesubTree := d267 :: d266_tl
private theorem d266_l7_ok : checkDesubChildren certSigmaS10Tbl st_623 (A0.setP 0 3) 1 T 7 d266_l7 = true := checkDesubChildren_cons_of d267_ok d266_tl_ok
private def d277 : DesubTree := (DG 2 0)
private theorem d277_ok : checkDesubTree certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 6) d277 = true := rfl
private def d266_l6 : List DesubTree := d277 :: d266_l7
private theorem d266_l6_ok : checkDesubChildren certSigmaS10Tbl st_623 (A0.setP 0 3) 1 T 6 d266_l6 = true := checkDesubChildren_cons_of d277_ok d266_l7_ok
private def d278 : DesubTree := (DG 2 0)
private theorem d278_ok : checkDesubTree certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 5) d278 = true := rfl
private def d266_l5 : List DesubTree := d278 :: d266_l6
private theorem d266_l5_ok : checkDesubChildren certSigmaS10Tbl st_623 (A0.setP 0 3) 1 T 5 d266_l5 = true := checkDesubChildren_cons_of d278_ok d266_l6_ok
private def d279_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d279_tl_ok : checkDesubChildren certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 4) 2 F 4 d279_tl = true := rfl
private def d280_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 741 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 743 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d280_tl_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 5 d280_tl = true := rfl
private def d281 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DN (SW 739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d281_ok : checkDesubTree certSigmaS10Tbl st_623 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4) d281 = true := rfl
private def d280_l4 : List DesubTree := d281 :: d280_tl
private theorem d280_l4_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 4 d280_l4 = true := checkDesubChildren_cons_of d281_ok d280_tl_ok
private def d282 : DesubTree := (DL 0)
private theorem d282_ok : checkDesubTree certSigmaS10Tbl st_623 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 3) d282 = true := rfl
private def d280_l3 : List DesubTree := d282 :: d280_l4
private theorem d280_l3_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 3 d280_l3 = true := checkDesubChildren_cons_of d282_ok d280_l4_ok
private def d283 : DesubTree := (DL 0)
private theorem d283_ok : checkDesubTree certSigmaS10Tbl st_623 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 2) d283 = true := rfl
private def d280_l2 : List DesubTree := d283 :: d280_l3
private theorem d280_l2_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 2 d280_l2 = true := checkDesubChildren_cons_of d283_ok d280_l3_ok
private def d284 : DesubTree := (DL 0)
private theorem d284_ok : checkDesubTree certSigmaS10Tbl st_623 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 1) d284 = true := rfl
private def d280_l1 : List DesubTree := d284 :: d280_l2
private theorem d280_l1_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 1 d280_l1 = true := checkDesubChildren_cons_of d284_ok d280_l2_ok
private def d285 : DesubTree := (DG 1 0)
private theorem d285_ok : checkDesubTree certSigmaS10Tbl st_623 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 0) d285 = true := rfl
private def d280_l0 : List DesubTree := d285 :: d280_l1
private theorem d280_l0_ok : checkDesubChildren certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 0 d280_l0 = true := checkDesubChildren_cons_of d285_ok d280_l1_ok
private def d280 : DesubTree := BS 0 d280_l0
private theorem d280_ok : checkDesubTree certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 4).setP 2 3) d280 = true := checkDesubTree_branchS_of rfl d280_l0_ok
private def d279_l3 : List DesubTree := d280 :: d279_tl
private theorem d279_l3_ok : checkDesubChildren certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 4) 2 F 3 d279_l3 = true := checkDesubChildren_cons_of d280_ok d279_tl_ok
private def d286 : DesubTree := (DG 6 1)
private theorem d286_ok : checkDesubTree certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 4).setP 2 2) d286 = true := rfl
private def d279_l2 : List DesubTree := d286 :: d279_l3
private theorem d279_l2_ok : checkDesubChildren certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 4) 2 F 2 d279_l2 = true := checkDesubChildren_cons_of d286_ok d279_l3_ok
private def d287 : DesubTree := (DG 6 1)
private theorem d287_ok : checkDesubTree certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 4).setP 2 1) d287 = true := rfl
private def d279_l1 : List DesubTree := d287 :: d279_l2
private theorem d279_l1_ok : checkDesubChildren certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 4) 2 F 1 d279_l1 = true := checkDesubChildren_cons_of d287_ok d279_l2_ok
private def d288 : DesubTree := (DG 6 1)
private theorem d288_ok : checkDesubTree certSigmaS10Tbl st_623 (((A0.setP 0 3).setS 1 4).setP 2 0) d288 = true := rfl
private def d279_l0 : List DesubTree := d288 :: d279_l1
private theorem d279_l0_ok : checkDesubChildren certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 4) 2 F 0 d279_l0 = true := checkDesubChildren_cons_of d288_ok d279_l1_ok
private def d279 : DesubTree := BP 2 d279_l0
private theorem d279_ok : checkDesubTree certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 4) d279 = true := checkDesubTree_branchP_of rfl d279_l0_ok
private def d266_l4 : List DesubTree := d279 :: d266_l5
private theorem d266_l4_ok : checkDesubChildren certSigmaS10Tbl st_623 (A0.setP 0 3) 1 T 4 d266_l4 = true := checkDesubChildren_cons_of d279_ok d266_l5_ok
private def d289 : DesubTree := (DG 2 0)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 3) d289 = true := rfl
private def d266_l3 : List DesubTree := d289 :: d266_l4
private theorem d266_l3_ok : checkDesubChildren certSigmaS10Tbl st_623 (A0.setP 0 3) 1 T 3 d266_l3 = true := checkDesubChildren_cons_of d289_ok d266_l4_ok
private def d290 : DesubTree := (DG 2 0)
private theorem d290_ok : checkDesubTree certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 2) d290 = true := rfl
private def d266_l2 : List DesubTree := d290 :: d266_l3
private theorem d266_l2_ok : checkDesubChildren certSigmaS10Tbl st_623 (A0.setP 0 3) 1 T 2 d266_l2 = true := checkDesubChildren_cons_of d290_ok d266_l3_ok
private def d291 : DesubTree := (DG 2 0)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 1) d291 = true := rfl
private def d266_l1 : List DesubTree := d291 :: d266_l2
private theorem d266_l1_ok : checkDesubChildren certSigmaS10Tbl st_623 (A0.setP 0 3) 1 T 1 d266_l1 = true := checkDesubChildren_cons_of d291_ok d266_l2_ok
private def d292 : DesubTree := (DG 2 0)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl st_623 ((A0.setP 0 3).setS 1 0) d292 = true := rfl
private def d266_l0 : List DesubTree := d292 :: d266_l1
private theorem d266_l0_ok : checkDesubChildren certSigmaS10Tbl st_623 (A0.setP 0 3) 1 T 0 d266_l0 = true := checkDesubChildren_cons_of d292_ok d266_l1_ok
private def d266 : DesubTree := BS 1 d266_l0
private theorem d266_ok : checkDesubTree certSigmaS10Tbl st_623 (A0.setP 0 3) d266 = true := checkDesubTree_branchS_of rfl d266_l0_ok
private def d265_l3 : List DesubTree := d266 :: d265_tl
private theorem d265_l3_ok : checkDesubChildren certSigmaS10Tbl st_623 A0 0 F 3 d265_l3 = true := checkDesubChildren_cons_of d266_ok d265_tl_ok
private def d293 : DesubTree := (DR 0)
private theorem d293_ok : checkDesubTree certSigmaS10Tbl st_623 (A0.setP 0 2) d293 = true := rfl
private def d265_l2 : List DesubTree := d293 :: d265_l3
private theorem d265_l2_ok : checkDesubChildren certSigmaS10Tbl st_623 A0 0 F 2 d265_l2 = true := checkDesubChildren_cons_of d293_ok d265_l3_ok
private def d294 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d294_ok : checkDesubTree certSigmaS10Tbl st_623 (A0.setP 0 1) d294 = true := rfl
private def d265_l1 : List DesubTree := d294 :: d265_l2
private theorem d265_l1_ok : checkDesubChildren certSigmaS10Tbl st_623 A0 0 F 1 d265_l1 = true := checkDesubChildren_cons_of d294_ok d265_l2_ok
private def d295 : DesubTree := (DR 0)
private theorem d295_ok : checkDesubTree certSigmaS10Tbl st_623 (A0.setP 0 0) d295 = true := rfl
private def d265_l0 : List DesubTree := d295 :: d265_l1
private theorem d265_l0_ok : checkDesubChildren certSigmaS10Tbl st_623 A0 0 F 0 d265_l0 = true := checkDesubChildren_cons_of d295_ok d265_l1_ok
private def d265 : DesubTree := BP 0 d265_l0
private theorem d265_ok : checkDesubTree certSigmaS10Tbl st_623 A0 d265 = true := checkDesubTree_branchP_of rfl d265_l0_ok
private theorem st_623_ok : ∃ st mv, certSigmaS10Tbl.get 623 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_623) (mv := MD d265) rfl (checkSigmaMove_desub_of rfl d265_ok)

private def st_624 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d296_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d296_tl_ok : checkDesubChildren certSigmaS10Tbl st_624 A0 0 F 4 d296_tl = true := rfl
private def d297_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 748 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d297_tl_ok : checkDesubChildren certSigmaS10Tbl st_624 (A0.setP 0 3) 1 T 5 d297_tl = true := rfl
private def d298 : DesubTree := (BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 747 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d298_ok : checkDesubTree certSigmaS10Tbl st_624 ((A0.setP 0 3).setS 1 4) d298 = true := rfl
private def d297_l4 : List DesubTree := d298 :: d297_tl
private theorem d297_l4_ok : checkDesubChildren certSigmaS10Tbl st_624 (A0.setP 0 3) 1 T 4 d297_l4 = true := checkDesubChildren_cons_of d298_ok d297_tl_ok
private def d299 : DesubTree := (DG 3 0)
private theorem d299_ok : checkDesubTree certSigmaS10Tbl st_624 ((A0.setP 0 3).setS 1 3) d299 = true := rfl
private def d297_l3 : List DesubTree := d299 :: d297_l4
private theorem d297_l3_ok : checkDesubChildren certSigmaS10Tbl st_624 (A0.setP 0 3) 1 T 3 d297_l3 = true := checkDesubChildren_cons_of d299_ok d297_l4_ok
private def d300 : DesubTree := (DG 3 0)
private theorem d300_ok : checkDesubTree certSigmaS10Tbl st_624 ((A0.setP 0 3).setS 1 2) d300 = true := rfl
private def d297_l2 : List DesubTree := d300 :: d297_l3
private theorem d297_l2_ok : checkDesubChildren certSigmaS10Tbl st_624 (A0.setP 0 3) 1 T 2 d297_l2 = true := checkDesubChildren_cons_of d300_ok d297_l3_ok
private def d301 : DesubTree := (DG 3 0)
private theorem d301_ok : checkDesubTree certSigmaS10Tbl st_624 ((A0.setP 0 3).setS 1 1) d301 = true := rfl
private def d297_l1 : List DesubTree := d301 :: d297_l2
private theorem d297_l1_ok : checkDesubChildren certSigmaS10Tbl st_624 (A0.setP 0 3) 1 T 1 d297_l1 = true := checkDesubChildren_cons_of d301_ok d297_l2_ok
private def d302 : DesubTree := (DG 3 0)
private theorem d302_ok : checkDesubTree certSigmaS10Tbl st_624 ((A0.setP 0 3).setS 1 0) d302 = true := rfl
private def d297_l0 : List DesubTree := d302 :: d297_l1
private theorem d297_l0_ok : checkDesubChildren certSigmaS10Tbl st_624 (A0.setP 0 3) 1 T 0 d297_l0 = true := checkDesubChildren_cons_of d302_ok d297_l1_ok
private def d297 : DesubTree := BS 1 d297_l0
private theorem d297_ok : checkDesubTree certSigmaS10Tbl st_624 (A0.setP 0 3) d297 = true := checkDesubTree_branchS_of rfl d297_l0_ok
private def d296_l3 : List DesubTree := d297 :: d296_tl
private theorem d296_l3_ok : checkDesubChildren certSigmaS10Tbl st_624 A0 0 F 3 d296_l3 = true := checkDesubChildren_cons_of d297_ok d296_tl_ok
private def d303 : DesubTree := (DR 0)
private theorem d303_ok : checkDesubTree certSigmaS10Tbl st_624 (A0.setP 0 2) d303 = true := rfl
private def d296_l2 : List DesubTree := d303 :: d296_l3
private theorem d296_l2_ok : checkDesubChildren certSigmaS10Tbl st_624 A0 0 F 2 d296_l2 = true := checkDesubChildren_cons_of d303_ok d296_l3_ok
private def d304 : DesubTree := (DR 1)
private theorem d304_ok : checkDesubTree certSigmaS10Tbl st_624 (A0.setP 0 1) d304 = true := rfl
private def d296_l1 : List DesubTree := d304 :: d296_l2
private theorem d296_l1_ok : checkDesubChildren certSigmaS10Tbl st_624 A0 0 F 1 d296_l1 = true := checkDesubChildren_cons_of d304_ok d296_l2_ok
private def d305 : DesubTree := (DR 0)
private theorem d305_ok : checkDesubTree certSigmaS10Tbl st_624 (A0.setP 0 0) d305 = true := rfl
private def d296_l0 : List DesubTree := d305 :: d296_l1
private theorem d296_l0_ok : checkDesubChildren certSigmaS10Tbl st_624 A0 0 F 0 d296_l0 = true := checkDesubChildren_cons_of d305_ok d296_l1_ok
private def d296 : DesubTree := BP 0 d296_l0
private theorem d296_ok : checkDesubTree certSigmaS10Tbl st_624 A0 d296 = true := checkDesubTree_branchP_of rfl d296_l0_ok
private theorem st_624_ok : ∃ st mv, certSigmaS10Tbl.get 624 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_624) (mv := MD d296) rfl (checkSigmaMove_desub_of rfl d296_ok)

private def st_625 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d306_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d306_tl_ok : checkDesubChildren certSigmaS10Tbl st_625 A0 0 F 4 d306_tl = true := rfl
private def d307_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 5),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 754 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 756 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d307_tl_ok : checkDesubChildren certSigmaS10Tbl st_625 (A0.setP 0 3) 1 T 5 d307_tl = true := rfl
private def d308 : DesubTree := (BP 1 [(DR 4),(DR 5),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 755 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d308_ok : checkDesubTree certSigmaS10Tbl st_625 ((A0.setP 0 3).setS 1 4) d308 = true := rfl
private def d307_l4 : List DesubTree := d308 :: d307_tl
private theorem d307_l4_ok : checkDesubChildren certSigmaS10Tbl st_625 (A0.setP 0 3) 1 T 4 d307_l4 = true := checkDesubChildren_cons_of d308_ok d307_tl_ok
private def d309 : DesubTree := (DG 3 0)
private theorem d309_ok : checkDesubTree certSigmaS10Tbl st_625 ((A0.setP 0 3).setS 1 3) d309 = true := rfl
private def d307_l3 : List DesubTree := d309 :: d307_l4
private theorem d307_l3_ok : checkDesubChildren certSigmaS10Tbl st_625 (A0.setP 0 3) 1 T 3 d307_l3 = true := checkDesubChildren_cons_of d309_ok d307_l4_ok
private def d310 : DesubTree := (DG 3 0)
private theorem d310_ok : checkDesubTree certSigmaS10Tbl st_625 ((A0.setP 0 3).setS 1 2) d310 = true := rfl
private def d307_l2 : List DesubTree := d310 :: d307_l3
private theorem d307_l2_ok : checkDesubChildren certSigmaS10Tbl st_625 (A0.setP 0 3) 1 T 2 d307_l2 = true := checkDesubChildren_cons_of d310_ok d307_l3_ok
private def d311 : DesubTree := (DG 3 0)
private theorem d311_ok : checkDesubTree certSigmaS10Tbl st_625 ((A0.setP 0 3).setS 1 1) d311 = true := rfl
private def d307_l1 : List DesubTree := d311 :: d307_l2
private theorem d307_l1_ok : checkDesubChildren certSigmaS10Tbl st_625 (A0.setP 0 3) 1 T 1 d307_l1 = true := checkDesubChildren_cons_of d311_ok d307_l2_ok
private def d312 : DesubTree := (DG 3 0)
private theorem d312_ok : checkDesubTree certSigmaS10Tbl st_625 ((A0.setP 0 3).setS 1 0) d312 = true := rfl
private def d307_l0 : List DesubTree := d312 :: d307_l1
private theorem d307_l0_ok : checkDesubChildren certSigmaS10Tbl st_625 (A0.setP 0 3) 1 T 0 d307_l0 = true := checkDesubChildren_cons_of d312_ok d307_l1_ok
private def d307 : DesubTree := BS 1 d307_l0
private theorem d307_ok : checkDesubTree certSigmaS10Tbl st_625 (A0.setP 0 3) d307 = true := checkDesubTree_branchS_of rfl d307_l0_ok
private def d306_l3 : List DesubTree := d307 :: d306_tl
private theorem d306_l3_ok : checkDesubChildren certSigmaS10Tbl st_625 A0 0 F 3 d306_l3 = true := checkDesubChildren_cons_of d307_ok d306_tl_ok
private def d313 : DesubTree := (DR 0)
private theorem d313_ok : checkDesubTree certSigmaS10Tbl st_625 (A0.setP 0 2) d313 = true := rfl
private def d306_l2 : List DesubTree := d313 :: d306_l3
private theorem d306_l2_ok : checkDesubChildren certSigmaS10Tbl st_625 A0 0 F 2 d306_l2 = true := checkDesubChildren_cons_of d313_ok d306_l3_ok
private def d314 : DesubTree := (DR 1)
private theorem d314_ok : checkDesubTree certSigmaS10Tbl st_625 (A0.setP 0 1) d314 = true := rfl
private def d306_l1 : List DesubTree := d314 :: d306_l2
private theorem d306_l1_ok : checkDesubChildren certSigmaS10Tbl st_625 A0 0 F 1 d306_l1 = true := checkDesubChildren_cons_of d314_ok d306_l2_ok
private def d315 : DesubTree := (DR 0)
private theorem d315_ok : checkDesubTree certSigmaS10Tbl st_625 (A0.setP 0 0) d315 = true := rfl
private def d306_l0 : List DesubTree := d315 :: d306_l1
private theorem d306_l0_ok : checkDesubChildren certSigmaS10Tbl st_625 A0 0 F 0 d306_l0 = true := checkDesubChildren_cons_of d315_ok d306_l1_ok
private def d306 : DesubTree := BP 0 d306_l0
private theorem d306_ok : checkDesubTree certSigmaS10Tbl st_625 A0 d306 = true := checkDesubTree_branchP_of rfl d306_l0_ok
private theorem st_625_ok : ∃ st mv, certSigmaS10Tbl.get 625 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_625) (mv := MD d306) rfl (checkSigmaMove_desub_of rfl d306_ok)

private def st_626 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F]] [] [])] 7)
private def d316_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d316_tl_ok : checkDesubChildren certSigmaS10Tbl st_626 A0 0 F 2 d316_tl = true := rfl
private def d317_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d317_tl_ok : checkDesubChildren certSigmaS10Tbl st_626 (A0.setP 0 1) 1 T 6 d317_tl = true := rfl
private def d318_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d318_tl_ok : checkDesubChildren certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 5) 2 F 2 d318_tl = true := rfl
private def d319_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 766 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d319_tl_ok : checkDesubChildren certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 4 d319_tl = true := rfl
private def d320 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 762 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d320_ok : checkDesubTree certSigmaS10Tbl st_626 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 3) d320 = true := rfl
private def d319_l3 : List DesubTree := d320 :: d319_tl
private theorem d319_l3_ok : checkDesubChildren certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 3 d319_l3 = true := checkDesubChildren_cons_of d320_ok d319_tl_ok
private def d321 : DesubTree := (DL 0)
private theorem d321_ok : checkDesubTree certSigmaS10Tbl st_626 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 2) d321 = true := rfl
private def d319_l2 : List DesubTree := d321 :: d319_l3
private theorem d319_l2_ok : checkDesubChildren certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 2 d319_l2 = true := checkDesubChildren_cons_of d321_ok d319_l3_ok
private def d322 : DesubTree := (DL 0)
private theorem d322_ok : checkDesubTree certSigmaS10Tbl st_626 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 1) d322 = true := rfl
private def d319_l1 : List DesubTree := d322 :: d319_l2
private theorem d319_l1_ok : checkDesubChildren certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 1 d319_l1 = true := checkDesubChildren_cons_of d322_ok d319_l2_ok
private def d323 : DesubTree := (DL 0)
private theorem d323_ok : checkDesubTree certSigmaS10Tbl st_626 ((((A0.setP 0 1).setS 1 5).setP 2 1).setS 0 0) d323 = true := rfl
private def d319_l0 : List DesubTree := d323 :: d319_l1
private theorem d319_l0_ok : checkDesubChildren certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 5).setP 2 1) 0 T 0 d319_l0 = true := checkDesubChildren_cons_of d323_ok d319_l1_ok
private def d319 : DesubTree := BS 0 d319_l0
private theorem d319_ok : checkDesubTree certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 5).setP 2 1) d319 = true := checkDesubTree_branchS_of rfl d319_l0_ok
private def d318_l1 : List DesubTree := d319 :: d318_tl
private theorem d318_l1_ok : checkDesubChildren certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 5) 2 F 1 d318_l1 = true := checkDesubChildren_cons_of d319_ok d318_tl_ok
private def d324 : DesubTree := (DG 6 1)
private theorem d324_ok : checkDesubTree certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 5).setP 2 0) d324 = true := rfl
private def d318_l0 : List DesubTree := d324 :: d318_l1
private theorem d318_l0_ok : checkDesubChildren certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 5) 2 F 0 d318_l0 = true := checkDesubChildren_cons_of d324_ok d318_l1_ok
private def d318 : DesubTree := BP 2 d318_l0
private theorem d318_ok : checkDesubTree certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 5) d318 = true := checkDesubTree_branchP_of rfl d318_l0_ok
private def d317_l5 : List DesubTree := d318 :: d317_tl
private theorem d317_l5_ok : checkDesubChildren certSigmaS10Tbl st_626 (A0.setP 0 1) 1 T 5 d317_l5 = true := checkDesubChildren_cons_of d318_ok d317_tl_ok
private def d325 : DesubTree := (DG 2 0)
private theorem d325_ok : checkDesubTree certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 4) d325 = true := rfl
private def d317_l4 : List DesubTree := d325 :: d317_l5
private theorem d317_l4_ok : checkDesubChildren certSigmaS10Tbl st_626 (A0.setP 0 1) 1 T 4 d317_l4 = true := checkDesubChildren_cons_of d325_ok d317_l5_ok
private def d326_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d326_tl_ok : checkDesubChildren certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 3) 2 F 2 d326_tl = true := rfl
private def d327_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 765 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 767 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d327_tl_ok : checkDesubChildren certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 4 d327_tl = true := rfl
private def d328 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d328_ok : checkDesubTree certSigmaS10Tbl st_626 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 3) d328 = true := rfl
private def d327_l3 : List DesubTree := d328 :: d327_tl
private theorem d327_l3_ok : checkDesubChildren certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 3 d327_l3 = true := checkDesubChildren_cons_of d328_ok d327_tl_ok
private def d329 : DesubTree := (DL 0)
private theorem d329_ok : checkDesubTree certSigmaS10Tbl st_626 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 2) d329 = true := rfl
private def d327_l2 : List DesubTree := d329 :: d327_l3
private theorem d327_l2_ok : checkDesubChildren certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 2 d327_l2 = true := checkDesubChildren_cons_of d329_ok d327_l3_ok
private def d330 : DesubTree := (DL 0)
private theorem d330_ok : checkDesubTree certSigmaS10Tbl st_626 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 1) d330 = true := rfl
private def d327_l1 : List DesubTree := d330 :: d327_l2
private theorem d327_l1_ok : checkDesubChildren certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 1 d327_l1 = true := checkDesubChildren_cons_of d330_ok d327_l2_ok
private def d331 : DesubTree := (DL 0)
private theorem d331_ok : checkDesubTree certSigmaS10Tbl st_626 ((((A0.setP 0 1).setS 1 3).setP 2 1).setS 0 0) d331 = true := rfl
private def d327_l0 : List DesubTree := d331 :: d327_l1
private theorem d327_l0_ok : checkDesubChildren certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 3).setP 2 1) 0 T 0 d327_l0 = true := checkDesubChildren_cons_of d331_ok d327_l1_ok
private def d327 : DesubTree := BS 0 d327_l0
private theorem d327_ok : checkDesubTree certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 3).setP 2 1) d327 = true := checkDesubTree_branchS_of rfl d327_l0_ok
private def d326_l1 : List DesubTree := d327 :: d326_tl
private theorem d326_l1_ok : checkDesubChildren certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 3) 2 F 1 d326_l1 = true := checkDesubChildren_cons_of d327_ok d326_tl_ok
private def d332 : DesubTree := (DG 6 1)
private theorem d332_ok : checkDesubTree certSigmaS10Tbl st_626 (((A0.setP 0 1).setS 1 3).setP 2 0) d332 = true := rfl
private def d326_l0 : List DesubTree := d332 :: d326_l1
private theorem d326_l0_ok : checkDesubChildren certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 3) 2 F 0 d326_l0 = true := checkDesubChildren_cons_of d332_ok d326_l1_ok
private def d326 : DesubTree := BP 2 d326_l0
private theorem d326_ok : checkDesubTree certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 3) d326 = true := checkDesubTree_branchP_of rfl d326_l0_ok
private def d317_l3 : List DesubTree := d326 :: d317_l4
private theorem d317_l3_ok : checkDesubChildren certSigmaS10Tbl st_626 (A0.setP 0 1) 1 T 3 d317_l3 = true := checkDesubChildren_cons_of d326_ok d317_l4_ok
private def d333 : DesubTree := (DG 2 0)
private theorem d333_ok : checkDesubTree certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 2) d333 = true := rfl
private def d317_l2 : List DesubTree := d333 :: d317_l3
private theorem d317_l2_ok : checkDesubChildren certSigmaS10Tbl st_626 (A0.setP 0 1) 1 T 2 d317_l2 = true := checkDesubChildren_cons_of d333_ok d317_l3_ok
private def d334 : DesubTree := (DG 2 0)
private theorem d334_ok : checkDesubTree certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 1) d334 = true := rfl
private def d317_l1 : List DesubTree := d334 :: d317_l2
private theorem d317_l1_ok : checkDesubChildren certSigmaS10Tbl st_626 (A0.setP 0 1) 1 T 1 d317_l1 = true := checkDesubChildren_cons_of d334_ok d317_l2_ok
private def d335 : DesubTree := (DG 2 0)
private theorem d335_ok : checkDesubTree certSigmaS10Tbl st_626 ((A0.setP 0 1).setS 1 0) d335 = true := rfl
private def d317_l0 : List DesubTree := d335 :: d317_l1
private theorem d317_l0_ok : checkDesubChildren certSigmaS10Tbl st_626 (A0.setP 0 1) 1 T 0 d317_l0 = true := checkDesubChildren_cons_of d335_ok d317_l1_ok
private def d317 : DesubTree := BS 1 d317_l0
private theorem d317_ok : checkDesubTree certSigmaS10Tbl st_626 (A0.setP 0 1) d317 = true := checkDesubTree_branchS_of rfl d317_l0_ok
private def d316_l1 : List DesubTree := d317 :: d316_tl
private theorem d316_l1_ok : checkDesubChildren certSigmaS10Tbl st_626 A0 0 F 1 d316_l1 = true := checkDesubChildren_cons_of d317_ok d316_tl_ok
private def d336 : DesubTree := (DR 0)
private theorem d336_ok : checkDesubTree certSigmaS10Tbl st_626 (A0.setP 0 0) d336 = true := rfl
private def d316_l0 : List DesubTree := d336 :: d316_l1
private theorem d316_l0_ok : checkDesubChildren certSigmaS10Tbl st_626 A0 0 F 0 d316_l0 = true := checkDesubChildren_cons_of d336_ok d316_l1_ok
private def d316 : DesubTree := BP 0 d316_l0
private theorem d316_ok : checkDesubTree certSigmaS10Tbl st_626 A0 d316 = true := checkDesubTree_branchP_of rfl d316_l0_ok
private theorem st_626_ok : ∃ st mv, certSigmaS10Tbl.get 626 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_626) (mv := MD d316) rfl (checkSigmaMove_desub_of rfl d316_ok)

private def st_627 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d337_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d337_tl_ok : checkDesubChildren certSigmaS10Tbl st_627 A0 0 F 2 d337_tl = true := rfl
private def d338_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 770 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 772 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d338_tl_ok : checkDesubChildren certSigmaS10Tbl st_627 (A0.setP 0 1) 1 T 4 d338_tl = true := rfl
private def d339 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 769 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 771 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d339_ok : checkDesubTree certSigmaS10Tbl st_627 ((A0.setP 0 1).setS 1 3) d339 = true := rfl
private def d338_l3 : List DesubTree := d339 :: d338_tl
private theorem d338_l3_ok : checkDesubChildren certSigmaS10Tbl st_627 (A0.setP 0 1) 1 T 3 d338_l3 = true := checkDesubChildren_cons_of d339_ok d338_tl_ok
private def d340 : DesubTree := (DG 3 0)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl st_627 ((A0.setP 0 1).setS 1 2) d340 = true := rfl
private def d338_l2 : List DesubTree := d340 :: d338_l3
private theorem d338_l2_ok : checkDesubChildren certSigmaS10Tbl st_627 (A0.setP 0 1) 1 T 2 d338_l2 = true := checkDesubChildren_cons_of d340_ok d338_l3_ok
private def d341 : DesubTree := (DG 3 0)
private theorem d341_ok : checkDesubTree certSigmaS10Tbl st_627 ((A0.setP 0 1).setS 1 1) d341 = true := rfl
private def d338_l1 : List DesubTree := d341 :: d338_l2
private theorem d338_l1_ok : checkDesubChildren certSigmaS10Tbl st_627 (A0.setP 0 1) 1 T 1 d338_l1 = true := checkDesubChildren_cons_of d341_ok d338_l2_ok
private def d342 : DesubTree := (DG 3 0)
private theorem d342_ok : checkDesubTree certSigmaS10Tbl st_627 ((A0.setP 0 1).setS 1 0) d342 = true := rfl
private def d338_l0 : List DesubTree := d342 :: d338_l1
private theorem d338_l0_ok : checkDesubChildren certSigmaS10Tbl st_627 (A0.setP 0 1) 1 T 0 d338_l0 = true := checkDesubChildren_cons_of d342_ok d338_l1_ok
private def d338 : DesubTree := BS 1 d338_l0
private theorem d338_ok : checkDesubTree certSigmaS10Tbl st_627 (A0.setP 0 1) d338 = true := checkDesubTree_branchS_of rfl d338_l0_ok
private def d337_l1 : List DesubTree := d338 :: d337_tl
private theorem d337_l1_ok : checkDesubChildren certSigmaS10Tbl st_627 A0 0 F 1 d337_l1 = true := checkDesubChildren_cons_of d338_ok d337_tl_ok
private def d343 : DesubTree := (DR 0)
private theorem d343_ok : checkDesubTree certSigmaS10Tbl st_627 (A0.setP 0 0) d343 = true := rfl
private def d337_l0 : List DesubTree := d343 :: d337_l1
private theorem d337_l0_ok : checkDesubChildren certSigmaS10Tbl st_627 A0 0 F 0 d337_l0 = true := checkDesubChildren_cons_of d343_ok d337_l1_ok
private def d337 : DesubTree := BP 0 d337_l0
private theorem d337_ok : checkDesubTree certSigmaS10Tbl st_627 A0 d337 = true := checkDesubTree_branchP_of rfl d337_l0_ok
private theorem st_627_ok : ∃ st mv, certSigmaS10Tbl.get 627 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_627) (mv := MD d337) rfl (checkSigmaMove_desub_of rfl d337_ok)

private def st_628 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] [])] 3)
private def d344_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(BP 0 [(DR 0),(DN (SW 773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d344_tl_ok : checkDesubChildren certSigmaS10Tbl st_628 A0 0 T 0 d344_tl = true := rfl
private def d344 : DesubTree := BS 0 d344_tl
private theorem d344_ok : checkDesubTree certSigmaS10Tbl st_628 A0 d344 = true := checkDesubTree_branchS_of rfl d344_tl_ok
private theorem st_628_ok : ∃ st mv, certSigmaS10Tbl.get 628 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_628) (mv := MD d344) rfl (checkSigmaMove_desub_of rfl d344_ok)

private def st_629 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] [])] 7)
private def d345_tl : List DesubTree := [(DL 0),(DL 0),(DL 0)]
private theorem d345_tl_ok : checkDesubChildren certSigmaS10Tbl st_629 A0 0 T 8 d345_tl = true := rfl
private def d346_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d346_tl_ok : checkDesubChildren certSigmaS10Tbl st_629 (A0.setS 0 7) 1 F 4 d346_tl = true := rfl
private def d347_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DL 7),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d347_tl_ok : checkDesubChildren certSigmaS10Tbl st_629 ((A0.setS 0 7).setP 1 3) 2 T 0 d347_tl = true := rfl
private def d347 : DesubTree := BS 2 d347_tl
private theorem d347_ok : checkDesubTree certSigmaS10Tbl st_629 ((A0.setS 0 7).setP 1 3) d347 = true := checkDesubTree_branchS_of rfl d347_tl_ok
private def d346_l3 : List DesubTree := d347 :: d346_tl
private theorem d346_l3_ok : checkDesubChildren certSigmaS10Tbl st_629 (A0.setS 0 7) 1 F 3 d346_l3 = true := checkDesubChildren_cons_of d347_ok d346_tl_ok
private def d348 : DesubTree := (DG 2 1)
private theorem d348_ok : checkDesubTree certSigmaS10Tbl st_629 ((A0.setS 0 7).setP 1 2) d348 = true := rfl
private def d346_l2 : List DesubTree := d348 :: d346_l3
private theorem d346_l2_ok : checkDesubChildren certSigmaS10Tbl st_629 (A0.setS 0 7) 1 F 2 d346_l2 = true := checkDesubChildren_cons_of d348_ok d346_l3_ok
private def d349 : DesubTree := (DG 2 1)
private theorem d349_ok : checkDesubTree certSigmaS10Tbl st_629 ((A0.setS 0 7).setP 1 1) d349 = true := rfl
private def d346_l1 : List DesubTree := d349 :: d346_l2
private theorem d346_l1_ok : checkDesubChildren certSigmaS10Tbl st_629 (A0.setS 0 7) 1 F 1 d346_l1 = true := checkDesubChildren_cons_of d349_ok d346_l2_ok
private def d350 : DesubTree := (DG 2 1)
private theorem d350_ok : checkDesubTree certSigmaS10Tbl st_629 ((A0.setS 0 7).setP 1 0) d350 = true := rfl
private def d346_l0 : List DesubTree := d350 :: d346_l1
private theorem d346_l0_ok : checkDesubChildren certSigmaS10Tbl st_629 (A0.setS 0 7) 1 F 0 d346_l0 = true := checkDesubChildren_cons_of d350_ok d346_l1_ok
private def d346 : DesubTree := BP 1 d346_l0
private theorem d346_ok : checkDesubTree certSigmaS10Tbl st_629 (A0.setS 0 7) d346 = true := checkDesubTree_branchP_of rfl d346_l0_ok
private def d345_l7 : List DesubTree := d346 :: d345_tl
private theorem d345_l7_ok : checkDesubChildren certSigmaS10Tbl st_629 A0 0 T 7 d345_l7 = true := checkDesubChildren_cons_of d346_ok d345_tl_ok
private def d351 : DesubTree := (DL 0)
private theorem d351_ok : checkDesubTree certSigmaS10Tbl st_629 (A0.setS 0 6) d351 = true := rfl
private def d345_l6 : List DesubTree := d351 :: d345_l7
private theorem d345_l6_ok : checkDesubChildren certSigmaS10Tbl st_629 A0 0 T 6 d345_l6 = true := checkDesubChildren_cons_of d351_ok d345_l7_ok
private def d352 : DesubTree := (DL 0)
private theorem d352_ok : checkDesubTree certSigmaS10Tbl st_629 (A0.setS 0 5) d352 = true := rfl
private def d345_l5 : List DesubTree := d352 :: d345_l6
private theorem d345_l5_ok : checkDesubChildren certSigmaS10Tbl st_629 A0 0 T 5 d345_l5 = true := checkDesubChildren_cons_of d352_ok d345_l6_ok
private def d353 : DesubTree := (DL 0)
private theorem d353_ok : checkDesubTree certSigmaS10Tbl st_629 (A0.setS 0 4) d353 = true := rfl
private def d345_l4 : List DesubTree := d353 :: d345_l5
private theorem d345_l4_ok : checkDesubChildren certSigmaS10Tbl st_629 A0 0 T 4 d345_l4 = true := checkDesubChildren_cons_of d353_ok d345_l5_ok
private def d354 : DesubTree := (DL 0)
private theorem d354_ok : checkDesubTree certSigmaS10Tbl st_629 (A0.setS 0 3) d354 = true := rfl
private def d345_l3 : List DesubTree := d354 :: d345_l4
private theorem d345_l3_ok : checkDesubChildren certSigmaS10Tbl st_629 A0 0 T 3 d345_l3 = true := checkDesubChildren_cons_of d354_ok d345_l4_ok
private def d355 : DesubTree := (DL 0)
private theorem d355_ok : checkDesubTree certSigmaS10Tbl st_629 (A0.setS 0 2) d355 = true := rfl
private def d345_l2 : List DesubTree := d355 :: d345_l3
private theorem d345_l2_ok : checkDesubChildren certSigmaS10Tbl st_629 A0 0 T 2 d345_l2 = true := checkDesubChildren_cons_of d355_ok d345_l3_ok
private def d356 : DesubTree := (DL 0)
private theorem d356_ok : checkDesubTree certSigmaS10Tbl st_629 (A0.setS 0 1) d356 = true := rfl
private def d345_l1 : List DesubTree := d356 :: d345_l2
private theorem d345_l1_ok : checkDesubChildren certSigmaS10Tbl st_629 A0 0 T 1 d345_l1 = true := checkDesubChildren_cons_of d356_ok d345_l2_ok
private def d357 : DesubTree := (DL 0)
private theorem d357_ok : checkDesubTree certSigmaS10Tbl st_629 (A0.setS 0 0) d357 = true := rfl
private def d345_l0 : List DesubTree := d357 :: d345_l1
private theorem d345_l0_ok : checkDesubChildren certSigmaS10Tbl st_629 A0 0 T 0 d345_l0 = true := checkDesubChildren_cons_of d357_ok d345_l1_ok
private def d345 : DesubTree := BS 0 d345_l0
private theorem d345_ok : checkDesubTree certSigmaS10Tbl st_629 A0 d345 = true := checkDesubTree_branchS_of rfl d345_l0_ok
private theorem st_629_ok : ∃ st mv, certSigmaS10Tbl.get 629 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_629) (mv := MD d345) rfl (checkSigmaMove_desub_of rfl d345_ok)

private def st_630 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d358_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 758 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d358_tl_ok : checkDesubChildren certSigmaS10Tbl st_630 A0 0 T 0 d358_tl = true := rfl
private def d358 : DesubTree := BS 0 d358_tl
private theorem d358_ok : checkDesubTree certSigmaS10Tbl st_630 A0 d358 = true := checkDesubTree_branchS_of rfl d358_tl_ok
private theorem st_630_ok : ∃ st mv, certSigmaS10Tbl.get 630 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_630) (mv := MD d358) rfl (checkSigmaMove_desub_of rfl d358_ok)

private def st_631 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d359_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 759 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d359_tl_ok : checkDesubChildren certSigmaS10Tbl st_631 A0 0 T 0 d359_tl = true := rfl
private def d359 : DesubTree := BS 0 d359_tl
private theorem d359_ok : checkDesubTree certSigmaS10Tbl st_631 A0 d359 = true := checkDesubTree_branchS_of rfl d359_tl_ok
private theorem st_631_ok : ∃ st mv, certSigmaS10Tbl.get 631 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_631) (mv := MD d359) rfl (checkSigmaMove_desub_of rfl d359_ok)

private def st_632 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d360_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 760 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d360_tl_ok : checkDesubChildren certSigmaS10Tbl st_632 A0 0 T 0 d360_tl = true := rfl
private def d360 : DesubTree := BS 0 d360_tl
private theorem d360_ok : checkDesubTree certSigmaS10Tbl st_632 A0 d360 = true := checkDesubTree_branchS_of rfl d360_tl_ok
private theorem st_632_ok : ∃ st mv, certSigmaS10Tbl.get 632 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_632) (mv := MD d360) rfl (checkSigmaMove_desub_of rfl d360_ok)

private def st_633 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T]] [] [])] 7)
private def d361_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d361_tl_ok : checkDesubChildren certSigmaS10Tbl st_633 A0 0 F 4 d361_tl = true := rfl
private def d362_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d362_tl_ok : checkDesubChildren certSigmaS10Tbl st_633 (A0.setP 0 3) 1 T 8 d362_tl = true := rfl
private def d363_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d363_tl_ok : checkDesubChildren certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 7) 2 F 4 d363_tl = true := rfl
private def d364_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 766 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d364_tl_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 5 d364_tl = true := rfl
private def d365 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 762 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DG 3 0),(DN (SW 764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d365_ok : checkDesubTree certSigmaS10Tbl st_633 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 4) d365 = true := rfl
private def d364_l4 : List DesubTree := d365 :: d364_tl
private theorem d364_l4_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 4 d364_l4 = true := checkDesubChildren_cons_of d365_ok d364_tl_ok
private def d366 : DesubTree := (DL 0)
private theorem d366_ok : checkDesubTree certSigmaS10Tbl st_633 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 3) d366 = true := rfl
private def d364_l3 : List DesubTree := d366 :: d364_l4
private theorem d364_l3_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 3 d364_l3 = true := checkDesubChildren_cons_of d366_ok d364_l4_ok
private def d367 : DesubTree := (DL 0)
private theorem d367_ok : checkDesubTree certSigmaS10Tbl st_633 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 2) d367 = true := rfl
private def d364_l2 : List DesubTree := d367 :: d364_l3
private theorem d364_l2_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 2 d364_l2 = true := checkDesubChildren_cons_of d367_ok d364_l3_ok
private def d368 : DesubTree := (DL 0)
private theorem d368_ok : checkDesubTree certSigmaS10Tbl st_633 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 1) d368 = true := rfl
private def d364_l1 : List DesubTree := d368 :: d364_l2
private theorem d364_l1_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 1 d364_l1 = true := checkDesubChildren_cons_of d368_ok d364_l2_ok
private def d369 : DesubTree := (DL 0)
private theorem d369_ok : checkDesubTree certSigmaS10Tbl st_633 ((((A0.setP 0 3).setS 1 7).setP 2 3).setS 0 0) d369 = true := rfl
private def d364_l0 : List DesubTree := d369 :: d364_l1
private theorem d364_l0_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 7).setP 2 3) 0 T 0 d364_l0 = true := checkDesubChildren_cons_of d369_ok d364_l1_ok
private def d364 : DesubTree := BS 0 d364_l0
private theorem d364_ok : checkDesubTree certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 7).setP 2 3) d364 = true := checkDesubTree_branchS_of rfl d364_l0_ok
private def d363_l3 : List DesubTree := d364 :: d363_tl
private theorem d363_l3_ok : checkDesubChildren certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 7) 2 F 3 d363_l3 = true := checkDesubChildren_cons_of d364_ok d363_tl_ok
private def d370 : DesubTree := (DG 6 1)
private theorem d370_ok : checkDesubTree certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 7).setP 2 2) d370 = true := rfl
private def d363_l2 : List DesubTree := d370 :: d363_l3
private theorem d363_l2_ok : checkDesubChildren certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 7) 2 F 2 d363_l2 = true := checkDesubChildren_cons_of d370_ok d363_l3_ok
private def d371 : DesubTree := (DG 6 1)
private theorem d371_ok : checkDesubTree certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 7).setP 2 1) d371 = true := rfl
private def d363_l1 : List DesubTree := d371 :: d363_l2
private theorem d363_l1_ok : checkDesubChildren certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 7) 2 F 1 d363_l1 = true := checkDesubChildren_cons_of d371_ok d363_l2_ok
private def d372 : DesubTree := (DG 6 1)
private theorem d372_ok : checkDesubTree certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 7).setP 2 0) d372 = true := rfl
private def d363_l0 : List DesubTree := d372 :: d363_l1
private theorem d363_l0_ok : checkDesubChildren certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 7) 2 F 0 d363_l0 = true := checkDesubChildren_cons_of d372_ok d363_l1_ok
private def d363 : DesubTree := BP 2 d363_l0
private theorem d363_ok : checkDesubTree certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 7) d363 = true := checkDesubTree_branchP_of rfl d363_l0_ok
private def d362_l7 : List DesubTree := d363 :: d362_tl
private theorem d362_l7_ok : checkDesubChildren certSigmaS10Tbl st_633 (A0.setP 0 3) 1 T 7 d362_l7 = true := checkDesubChildren_cons_of d363_ok d362_tl_ok
private def d373 : DesubTree := (DG 2 0)
private theorem d373_ok : checkDesubTree certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 6) d373 = true := rfl
private def d362_l6 : List DesubTree := d373 :: d362_l7
private theorem d362_l6_ok : checkDesubChildren certSigmaS10Tbl st_633 (A0.setP 0 3) 1 T 6 d362_l6 = true := checkDesubChildren_cons_of d373_ok d362_l7_ok
private def d374 : DesubTree := (DG 2 0)
private theorem d374_ok : checkDesubTree certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 5) d374 = true := rfl
private def d362_l5 : List DesubTree := d374 :: d362_l6
private theorem d362_l5_ok : checkDesubChildren certSigmaS10Tbl st_633 (A0.setP 0 3) 1 T 5 d362_l5 = true := checkDesubChildren_cons_of d374_ok d362_l6_ok
private def d375_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d375_tl_ok : checkDesubChildren certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 4) 2 F 4 d375_tl = true := rfl
private def d376_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 765 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DG 3 0),(DN (SW 767 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d376_tl_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 5 d376_tl = true := rfl
private def d377 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DN (SW 763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d377_ok : checkDesubTree certSigmaS10Tbl st_633 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 4) d377 = true := rfl
private def d376_l4 : List DesubTree := d377 :: d376_tl
private theorem d376_l4_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 4 d376_l4 = true := checkDesubChildren_cons_of d377_ok d376_tl_ok
private def d378 : DesubTree := (DL 0)
private theorem d378_ok : checkDesubTree certSigmaS10Tbl st_633 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 3) d378 = true := rfl
private def d376_l3 : List DesubTree := d378 :: d376_l4
private theorem d376_l3_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 3 d376_l3 = true := checkDesubChildren_cons_of d378_ok d376_l4_ok
private def d379 : DesubTree := (DL 0)
private theorem d379_ok : checkDesubTree certSigmaS10Tbl st_633 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 2) d379 = true := rfl
private def d376_l2 : List DesubTree := d379 :: d376_l3
private theorem d376_l2_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 2 d376_l2 = true := checkDesubChildren_cons_of d379_ok d376_l3_ok
private def d380 : DesubTree := (DL 0)
private theorem d380_ok : checkDesubTree certSigmaS10Tbl st_633 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 1) d380 = true := rfl
private def d376_l1 : List DesubTree := d380 :: d376_l2
private theorem d376_l1_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 1 d376_l1 = true := checkDesubChildren_cons_of d380_ok d376_l2_ok
private def d381 : DesubTree := (DL 0)
private theorem d381_ok : checkDesubTree certSigmaS10Tbl st_633 ((((A0.setP 0 3).setS 1 4).setP 2 3).setS 0 0) d381 = true := rfl
private def d376_l0 : List DesubTree := d381 :: d376_l1
private theorem d376_l0_ok : checkDesubChildren certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 4).setP 2 3) 0 T 0 d376_l0 = true := checkDesubChildren_cons_of d381_ok d376_l1_ok
private def d376 : DesubTree := BS 0 d376_l0
private theorem d376_ok : checkDesubTree certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 4).setP 2 3) d376 = true := checkDesubTree_branchS_of rfl d376_l0_ok
private def d375_l3 : List DesubTree := d376 :: d375_tl
private theorem d375_l3_ok : checkDesubChildren certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 4) 2 F 3 d375_l3 = true := checkDesubChildren_cons_of d376_ok d375_tl_ok
private def d382 : DesubTree := (DG 6 1)
private theorem d382_ok : checkDesubTree certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 4).setP 2 2) d382 = true := rfl
private def d375_l2 : List DesubTree := d382 :: d375_l3
private theorem d375_l2_ok : checkDesubChildren certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 4) 2 F 2 d375_l2 = true := checkDesubChildren_cons_of d382_ok d375_l3_ok
private def d383 : DesubTree := (DG 6 1)
private theorem d383_ok : checkDesubTree certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 4).setP 2 1) d383 = true := rfl
private def d375_l1 : List DesubTree := d383 :: d375_l2
private theorem d375_l1_ok : checkDesubChildren certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 4) 2 F 1 d375_l1 = true := checkDesubChildren_cons_of d383_ok d375_l2_ok
private def d384 : DesubTree := (DG 6 1)
private theorem d384_ok : checkDesubTree certSigmaS10Tbl st_633 (((A0.setP 0 3).setS 1 4).setP 2 0) d384 = true := rfl
private def d375_l0 : List DesubTree := d384 :: d375_l1
private theorem d375_l0_ok : checkDesubChildren certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 4) 2 F 0 d375_l0 = true := checkDesubChildren_cons_of d384_ok d375_l1_ok
private def d375 : DesubTree := BP 2 d375_l0
private theorem d375_ok : checkDesubTree certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 4) d375 = true := checkDesubTree_branchP_of rfl d375_l0_ok
private def d362_l4 : List DesubTree := d375 :: d362_l5
private theorem d362_l4_ok : checkDesubChildren certSigmaS10Tbl st_633 (A0.setP 0 3) 1 T 4 d362_l4 = true := checkDesubChildren_cons_of d375_ok d362_l5_ok
private def d385 : DesubTree := (DG 2 0)
private theorem d385_ok : checkDesubTree certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 3) d385 = true := rfl
private def d362_l3 : List DesubTree := d385 :: d362_l4
private theorem d362_l3_ok : checkDesubChildren certSigmaS10Tbl st_633 (A0.setP 0 3) 1 T 3 d362_l3 = true := checkDesubChildren_cons_of d385_ok d362_l4_ok
private def d386 : DesubTree := (DG 2 0)
private theorem d386_ok : checkDesubTree certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 2) d386 = true := rfl
private def d362_l2 : List DesubTree := d386 :: d362_l3
private theorem d362_l2_ok : checkDesubChildren certSigmaS10Tbl st_633 (A0.setP 0 3) 1 T 2 d362_l2 = true := checkDesubChildren_cons_of d386_ok d362_l3_ok
private def d387 : DesubTree := (DG 2 0)
private theorem d387_ok : checkDesubTree certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 1) d387 = true := rfl
private def d362_l1 : List DesubTree := d387 :: d362_l2
private theorem d362_l1_ok : checkDesubChildren certSigmaS10Tbl st_633 (A0.setP 0 3) 1 T 1 d362_l1 = true := checkDesubChildren_cons_of d387_ok d362_l2_ok
private def d388 : DesubTree := (DG 2 0)
private theorem d388_ok : checkDesubTree certSigmaS10Tbl st_633 ((A0.setP 0 3).setS 1 0) d388 = true := rfl
private def d362_l0 : List DesubTree := d388 :: d362_l1
private theorem d362_l0_ok : checkDesubChildren certSigmaS10Tbl st_633 (A0.setP 0 3) 1 T 0 d362_l0 = true := checkDesubChildren_cons_of d388_ok d362_l1_ok
private def d362 : DesubTree := BS 1 d362_l0
private theorem d362_ok : checkDesubTree certSigmaS10Tbl st_633 (A0.setP 0 3) d362 = true := checkDesubTree_branchS_of rfl d362_l0_ok
private def d361_l3 : List DesubTree := d362 :: d361_tl
private theorem d361_l3_ok : checkDesubChildren certSigmaS10Tbl st_633 A0 0 F 3 d361_l3 = true := checkDesubChildren_cons_of d362_ok d361_tl_ok
private def d389 : DesubTree := (DR 0)
private theorem d389_ok : checkDesubTree certSigmaS10Tbl st_633 (A0.setP 0 2) d389 = true := rfl
private def d361_l2 : List DesubTree := d389 :: d361_l3
private theorem d361_l2_ok : checkDesubChildren certSigmaS10Tbl st_633 A0 0 F 2 d361_l2 = true := checkDesubChildren_cons_of d389_ok d361_l3_ok
private def d390 : DesubTree := (DR 0)
private theorem d390_ok : checkDesubTree certSigmaS10Tbl st_633 (A0.setP 0 1) d390 = true := rfl
private def d361_l1 : List DesubTree := d390 :: d361_l2
private theorem d361_l1_ok : checkDesubChildren certSigmaS10Tbl st_633 A0 0 F 1 d361_l1 = true := checkDesubChildren_cons_of d390_ok d361_l2_ok
private def d391 : DesubTree := (DR 0)
private theorem d391_ok : checkDesubTree certSigmaS10Tbl st_633 (A0.setP 0 0) d391 = true := rfl
private def d361_l0 : List DesubTree := d391 :: d361_l1
private theorem d361_l0_ok : checkDesubChildren certSigmaS10Tbl st_633 A0 0 F 0 d361_l0 = true := checkDesubChildren_cons_of d391_ok d361_l1_ok
private def d361 : DesubTree := BP 0 d361_l0
private theorem d361_ok : checkDesubTree certSigmaS10Tbl st_633 A0 d361 = true := checkDesubTree_branchP_of rfl d361_l0_ok
private theorem st_633_ok : ∃ st mv, certSigmaS10Tbl.get 633 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_633) (mv := MD d361) rfl (checkSigmaMove_desub_of rfl d361_ok)

private def st_634 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d392_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d392_tl_ok : checkDesubChildren certSigmaS10Tbl st_634 A0 0 F 4 d392_tl = true := rfl
private def d393_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 770 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 772 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d393_tl_ok : checkDesubChildren certSigmaS10Tbl st_634 (A0.setP 0 3) 1 T 5 d393_tl = true := rfl
private def d394 : DesubTree := (BP 1 [(DR 4),(DR 4),(DR 4),(BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DN (SW 769 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DN (SW 771 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d394_ok : checkDesubTree certSigmaS10Tbl st_634 ((A0.setP 0 3).setS 1 4) d394 = true := rfl
private def d393_l4 : List DesubTree := d394 :: d393_tl
private theorem d393_l4_ok : checkDesubChildren certSigmaS10Tbl st_634 (A0.setP 0 3) 1 T 4 d393_l4 = true := checkDesubChildren_cons_of d394_ok d393_tl_ok
private def d395 : DesubTree := (DG 3 0)
private theorem d395_ok : checkDesubTree certSigmaS10Tbl st_634 ((A0.setP 0 3).setS 1 3) d395 = true := rfl
private def d393_l3 : List DesubTree := d395 :: d393_l4
private theorem d393_l3_ok : checkDesubChildren certSigmaS10Tbl st_634 (A0.setP 0 3) 1 T 3 d393_l3 = true := checkDesubChildren_cons_of d395_ok d393_l4_ok
private def d396 : DesubTree := (DG 3 0)
private theorem d396_ok : checkDesubTree certSigmaS10Tbl st_634 ((A0.setP 0 3).setS 1 2) d396 = true := rfl
private def d393_l2 : List DesubTree := d396 :: d393_l3
private theorem d393_l2_ok : checkDesubChildren certSigmaS10Tbl st_634 (A0.setP 0 3) 1 T 2 d393_l2 = true := checkDesubChildren_cons_of d396_ok d393_l3_ok
private def d397 : DesubTree := (DG 3 0)
private theorem d397_ok : checkDesubTree certSigmaS10Tbl st_634 ((A0.setP 0 3).setS 1 1) d397 = true := rfl
private def d393_l1 : List DesubTree := d397 :: d393_l2
private theorem d393_l1_ok : checkDesubChildren certSigmaS10Tbl st_634 (A0.setP 0 3) 1 T 1 d393_l1 = true := checkDesubChildren_cons_of d397_ok d393_l2_ok
private def d398 : DesubTree := (DG 3 0)
private theorem d398_ok : checkDesubTree certSigmaS10Tbl st_634 ((A0.setP 0 3).setS 1 0) d398 = true := rfl
private def d393_l0 : List DesubTree := d398 :: d393_l1
private theorem d393_l0_ok : checkDesubChildren certSigmaS10Tbl st_634 (A0.setP 0 3) 1 T 0 d393_l0 = true := checkDesubChildren_cons_of d398_ok d393_l1_ok
private def d393 : DesubTree := BS 1 d393_l0
private theorem d393_ok : checkDesubTree certSigmaS10Tbl st_634 (A0.setP 0 3) d393 = true := checkDesubTree_branchS_of rfl d393_l0_ok
private def d392_l3 : List DesubTree := d393 :: d392_tl
private theorem d392_l3_ok : checkDesubChildren certSigmaS10Tbl st_634 A0 0 F 3 d392_l3 = true := checkDesubChildren_cons_of d393_ok d392_tl_ok
private def d399 : DesubTree := (DR 0)
private theorem d399_ok : checkDesubTree certSigmaS10Tbl st_634 (A0.setP 0 2) d399 = true := rfl
private def d392_l2 : List DesubTree := d399 :: d392_l3
private theorem d392_l2_ok : checkDesubChildren certSigmaS10Tbl st_634 A0 0 F 2 d392_l2 = true := checkDesubChildren_cons_of d399_ok d392_l3_ok
private def d400 : DesubTree := (DR 1)
private theorem d400_ok : checkDesubTree certSigmaS10Tbl st_634 (A0.setP 0 1) d400 = true := rfl
private def d392_l1 : List DesubTree := d400 :: d392_l2
private theorem d392_l1_ok : checkDesubChildren certSigmaS10Tbl st_634 A0 0 F 1 d392_l1 = true := checkDesubChildren_cons_of d400_ok d392_l2_ok
private def d401 : DesubTree := (DR 0)
private theorem d401_ok : checkDesubTree certSigmaS10Tbl st_634 (A0.setP 0 0) d401 = true := rfl
private def d392_l0 : List DesubTree := d401 :: d392_l1
private theorem d392_l0_ok : checkDesubChildren certSigmaS10Tbl st_634 A0 0 F 0 d392_l0 = true := checkDesubChildren_cons_of d401_ok d392_l1_ok
private def d392 : DesubTree := BP 0 d392_l0
private theorem d392_ok : checkDesubTree certSigmaS10Tbl st_634 A0 d392 = true := checkDesubTree_branchP_of rfl d392_l0_ok
private theorem st_634_ok : ∃ st mv, certSigmaS10Tbl.get 634 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_634) (mv := MD d392) rfl (checkSigmaMove_desub_of rfl d392_ok)

private def st_635 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d402_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DN (SW 773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d402_tl_ok : checkDesubChildren certSigmaS10Tbl st_635 A0 0 T 0 d402_tl = true := rfl
private def d402 : DesubTree := BS 0 d402_tl
private theorem d402_ok : checkDesubTree certSigmaS10Tbl st_635 A0 d402 = true := checkDesubTree_branchS_of rfl d402_tl_ok
private theorem st_635_ok : ∃ st mv, certSigmaS10Tbl.get 635 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_635) (mv := MD d402) rfl (checkSigmaMove_desub_of rfl d402_ok)

private def st_636 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,0] [[T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,1] [[T,F,F,T,F,F,T]] [] [])] 3)
private def d403_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d403_tl_ok : checkDesubChildren certSigmaS10Tbl st_636 A0 0 F 4 d403_tl = true := rfl
private def d404_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 751 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DG 4 0),(DN (SW 752 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d404_tl_ok : checkDesubChildren certSigmaS10Tbl st_636 (A0.setP 0 3) 0 T 5 d404_tl = true := rfl
private def d405 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 749 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DN (SW 750 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d405_ok : checkDesubTree certSigmaS10Tbl st_636 ((A0.setP 0 3).setS 0 4) d405 = true := rfl
private def d404_l4 : List DesubTree := d405 :: d404_tl
private theorem d404_l4_ok : checkDesubChildren certSigmaS10Tbl st_636 (A0.setP 0 3) 0 T 4 d404_l4 = true := checkDesubChildren_cons_of d405_ok d404_tl_ok
private def d406 : DesubTree := (DL 0)
private theorem d406_ok : checkDesubTree certSigmaS10Tbl st_636 ((A0.setP 0 3).setS 0 3) d406 = true := rfl
private def d404_l3 : List DesubTree := d406 :: d404_l4
private theorem d404_l3_ok : checkDesubChildren certSigmaS10Tbl st_636 (A0.setP 0 3) 0 T 3 d404_l3 = true := checkDesubChildren_cons_of d406_ok d404_l4_ok
private def d407 : DesubTree := (DL 0)
private theorem d407_ok : checkDesubTree certSigmaS10Tbl st_636 ((A0.setP 0 3).setS 0 2) d407 = true := rfl
private def d404_l2 : List DesubTree := d407 :: d404_l3
private theorem d404_l2_ok : checkDesubChildren certSigmaS10Tbl st_636 (A0.setP 0 3) 0 T 2 d404_l2 = true := checkDesubChildren_cons_of d407_ok d404_l3_ok
private def d408 : DesubTree := (DL 0)
private theorem d408_ok : checkDesubTree certSigmaS10Tbl st_636 ((A0.setP 0 3).setS 0 1) d408 = true := rfl
private def d404_l1 : List DesubTree := d408 :: d404_l2
private theorem d404_l1_ok : checkDesubChildren certSigmaS10Tbl st_636 (A0.setP 0 3) 0 T 1 d404_l1 = true := checkDesubChildren_cons_of d408_ok d404_l2_ok
private def d409 : DesubTree := (DL 1)
private theorem d409_ok : checkDesubTree certSigmaS10Tbl st_636 ((A0.setP 0 3).setS 0 0) d409 = true := rfl
private def d404_l0 : List DesubTree := d409 :: d404_l1
private theorem d404_l0_ok : checkDesubChildren certSigmaS10Tbl st_636 (A0.setP 0 3) 0 T 0 d404_l0 = true := checkDesubChildren_cons_of d409_ok d404_l1_ok
private def d404 : DesubTree := BS 0 d404_l0
private theorem d404_ok : checkDesubTree certSigmaS10Tbl st_636 (A0.setP 0 3) d404 = true := checkDesubTree_branchS_of rfl d404_l0_ok
private def d403_l3 : List DesubTree := d404 :: d403_tl
private theorem d403_l3_ok : checkDesubChildren certSigmaS10Tbl st_636 A0 0 F 3 d403_l3 = true := checkDesubChildren_cons_of d404_ok d403_tl_ok
private def d410 : DesubTree := (DR 0)
private theorem d410_ok : checkDesubTree certSigmaS10Tbl st_636 (A0.setP 0 2) d410 = true := rfl
private def d403_l2 : List DesubTree := d410 :: d403_l3
private theorem d403_l2_ok : checkDesubChildren certSigmaS10Tbl st_636 A0 0 F 2 d403_l2 = true := checkDesubChildren_cons_of d410_ok d403_l3_ok
private def d411 : DesubTree := (DR 1)
private theorem d411_ok : checkDesubTree certSigmaS10Tbl st_636 (A0.setP 0 1) d411 = true := rfl
private def d403_l1 : List DesubTree := d411 :: d403_l2
private theorem d403_l1_ok : checkDesubChildren certSigmaS10Tbl st_636 A0 0 F 1 d403_l1 = true := checkDesubChildren_cons_of d411_ok d403_l2_ok
private def d412 : DesubTree := (DR 0)
private theorem d412_ok : checkDesubTree certSigmaS10Tbl st_636 (A0.setP 0 0) d412 = true := rfl
private def d403_l0 : List DesubTree := d412 :: d403_l1
private theorem d403_l0_ok : checkDesubChildren certSigmaS10Tbl st_636 A0 0 F 0 d403_l0 = true := checkDesubChildren_cons_of d412_ok d403_l1_ok
private def d403 : DesubTree := BP 0 d403_l0
private theorem d403_ok : checkDesubTree certSigmaS10Tbl st_636 A0 d403 = true := checkDesubTree_branchP_of rfl d403_l0_ok
private theorem st_636_ok : ∃ st mv, certSigmaS10Tbl.get 636 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_636) (mv := MD d403) rfl (checkSigmaMove_desub_of rfl d403_ok)

private def st_637 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T]] [] [])] 7)
private def d413_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d413_tl_ok : checkDesubChildren certSigmaS10Tbl st_637 A0 0 T 7 d413_tl = true := rfl
private def d414_tl : List DesubTree := []
private theorem d414_tl_ok : checkDesubChildren certSigmaS10Tbl st_637 (A0.setS 0 6) 1 F 9 d414_tl = true := rfl
private def d415_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d415_tl_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 8) 2 T 7 d415_tl = true := rfl
private def d416_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 779 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 781 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d416_tl_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 6 d416_tl = true := rfl
private def d417 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 775 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DN (SW 777 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d417_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 5) d417 = true := rfl
private def d416_l5 : List DesubTree := d417 :: d416_tl
private theorem d416_l5_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 5 d416_l5 = true := checkDesubChildren_cons_of d417_ok d416_tl_ok
private def d418 : DesubTree := (DR 0)
private theorem d418_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 4) d418 = true := rfl
private def d416_l4 : List DesubTree := d418 :: d416_l5
private theorem d416_l4_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 4 d416_l4 = true := checkDesubChildren_cons_of d418_ok d416_l5_ok
private def d419 : DesubTree := (DR 0)
private theorem d419_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 3) d419 = true := rfl
private def d416_l3 : List DesubTree := d419 :: d416_l4
private theorem d416_l3_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 3 d416_l3 = true := checkDesubChildren_cons_of d419_ok d416_l4_ok
private def d420 : DesubTree := (DR 0)
private theorem d420_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 2) d420 = true := rfl
private def d416_l2 : List DesubTree := d420 :: d416_l3
private theorem d416_l2_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 2 d416_l2 = true := checkDesubChildren_cons_of d420_ok d416_l3_ok
private def d421 : DesubTree := (DR 0)
private theorem d421_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 1) d421 = true := rfl
private def d416_l1 : List DesubTree := d421 :: d416_l2
private theorem d416_l1_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 1 d416_l1 = true := checkDesubChildren_cons_of d421_ok d416_l2_ok
private def d422 : DesubTree := (DR 0)
private theorem d422_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 0) d422 = true := rfl
private def d416_l0 : List DesubTree := d422 :: d416_l1
private theorem d416_l0_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 0 d416_l0 = true := checkDesubChildren_cons_of d422_ok d416_l1_ok
private def d416 : DesubTree := BP 0 d416_l0
private theorem d416_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 6) d416 = true := checkDesubTree_branchP_of rfl d416_l0_ok
private def d415_l6 : List DesubTree := d416 :: d415_tl
private theorem d415_l6_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 8) 2 T 6 d415_l6 = true := checkDesubChildren_cons_of d416_ok d415_tl_ok
private def d423 : DesubTree := (DG 6 0)
private theorem d423_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 5) d423 = true := rfl
private def d415_l5 : List DesubTree := d423 :: d415_l6
private theorem d415_l5_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 8) 2 T 5 d415_l5 = true := checkDesubChildren_cons_of d423_ok d415_l6_ok
private def d424 : DesubTree := (DG 6 0)
private theorem d424_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 4) d424 = true := rfl
private def d415_l4 : List DesubTree := d424 :: d415_l5
private theorem d415_l4_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 8) 2 T 4 d415_l4 = true := checkDesubChildren_cons_of d424_ok d415_l5_ok
private def d425 : DesubTree := (DG 6 0)
private theorem d425_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 3) d425 = true := rfl
private def d415_l3 : List DesubTree := d425 :: d415_l4
private theorem d415_l3_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 8) 2 T 3 d415_l3 = true := checkDesubChildren_cons_of d425_ok d415_l4_ok
private def d426 : DesubTree := (DG 6 0)
private theorem d426_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 2) d426 = true := rfl
private def d415_l2 : List DesubTree := d426 :: d415_l3
private theorem d415_l2_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 8) 2 T 2 d415_l2 = true := checkDesubChildren_cons_of d426_ok d415_l3_ok
private def d427 : DesubTree := (DG 6 0)
private theorem d427_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 1) d427 = true := rfl
private def d415_l1 : List DesubTree := d427 :: d415_l2
private theorem d415_l1_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 8) 2 T 1 d415_l1 = true := checkDesubChildren_cons_of d427_ok d415_l2_ok
private def d428 : DesubTree := (DG 6 0)
private theorem d428_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 8).setS 2 0) d428 = true := rfl
private def d415_l0 : List DesubTree := d428 :: d415_l1
private theorem d415_l0_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 8) 2 T 0 d415_l0 = true := checkDesubChildren_cons_of d428_ok d415_l1_ok
private def d415 : DesubTree := BS 2 d415_l0
private theorem d415_ok : checkDesubTree certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 8) d415 = true := checkDesubTree_branchS_of rfl d415_l0_ok
private def d414_l8 : List DesubTree := d415 :: d414_tl
private theorem d414_l8_ok : checkDesubChildren certSigmaS10Tbl st_637 (A0.setS 0 6) 1 F 8 d414_l8 = true := checkDesubChildren_cons_of d415_ok d414_tl_ok
private def d429 : DesubTree := (DG 2 1)
private theorem d429_ok : checkDesubTree certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 7) d429 = true := rfl
private def d414_l7 : List DesubTree := d429 :: d414_l8
private theorem d414_l7_ok : checkDesubChildren certSigmaS10Tbl st_637 (A0.setS 0 6) 1 F 7 d414_l7 = true := checkDesubChildren_cons_of d429_ok d414_l8_ok
private def d430 : DesubTree := (DG 2 1)
private theorem d430_ok : checkDesubTree certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 6) d430 = true := rfl
private def d414_l6 : List DesubTree := d430 :: d414_l7
private theorem d414_l6_ok : checkDesubChildren certSigmaS10Tbl st_637 (A0.setS 0 6) 1 F 6 d414_l6 = true := checkDesubChildren_cons_of d430_ok d414_l7_ok
private def d431_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d431_tl_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 5) 2 T 7 d431_tl = true := rfl
private def d432_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 778 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 780 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d432_tl_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 6 d432_tl = true := rfl
private def d433 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 774 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DN (SW 776 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d433_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 5) d433 = true := rfl
private def d432_l5 : List DesubTree := d433 :: d432_tl
private theorem d432_l5_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 5 d432_l5 = true := checkDesubChildren_cons_of d433_ok d432_tl_ok
private def d434 : DesubTree := (DR 0)
private theorem d434_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 4) d434 = true := rfl
private def d432_l4 : List DesubTree := d434 :: d432_l5
private theorem d432_l4_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 4 d432_l4 = true := checkDesubChildren_cons_of d434_ok d432_l5_ok
private def d435 : DesubTree := (DR 0)
private theorem d435_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 3) d435 = true := rfl
private def d432_l3 : List DesubTree := d435 :: d432_l4
private theorem d432_l3_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 3 d432_l3 = true := checkDesubChildren_cons_of d435_ok d432_l4_ok
private def d436 : DesubTree := (DR 0)
private theorem d436_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 2) d436 = true := rfl
private def d432_l2 : List DesubTree := d436 :: d432_l3
private theorem d432_l2_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 2 d432_l2 = true := checkDesubChildren_cons_of d436_ok d432_l3_ok
private def d437 : DesubTree := (DR 0)
private theorem d437_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 1) d437 = true := rfl
private def d432_l1 : List DesubTree := d437 :: d432_l2
private theorem d432_l1_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 1 d432_l1 = true := checkDesubChildren_cons_of d437_ok d432_l2_ok
private def d438 : DesubTree := (DR 0)
private theorem d438_ok : checkDesubTree certSigmaS10Tbl st_637 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 0) d438 = true := rfl
private def d432_l0 : List DesubTree := d438 :: d432_l1
private theorem d432_l0_ok : checkDesubChildren certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 0 d432_l0 = true := checkDesubChildren_cons_of d438_ok d432_l1_ok
private def d432 : DesubTree := BP 0 d432_l0
private theorem d432_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 6) d432 = true := checkDesubTree_branchP_of rfl d432_l0_ok
private def d431_l6 : List DesubTree := d432 :: d431_tl
private theorem d431_l6_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 5) 2 T 6 d431_l6 = true := checkDesubChildren_cons_of d432_ok d431_tl_ok
private def d439 : DesubTree := (DG 6 0)
private theorem d439_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 5) d439 = true := rfl
private def d431_l5 : List DesubTree := d439 :: d431_l6
private theorem d431_l5_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 5) 2 T 5 d431_l5 = true := checkDesubChildren_cons_of d439_ok d431_l6_ok
private def d440 : DesubTree := (DG 6 0)
private theorem d440_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 4) d440 = true := rfl
private def d431_l4 : List DesubTree := d440 :: d431_l5
private theorem d431_l4_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 5) 2 T 4 d431_l4 = true := checkDesubChildren_cons_of d440_ok d431_l5_ok
private def d441 : DesubTree := (DG 6 0)
private theorem d441_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 3) d441 = true := rfl
private def d431_l3 : List DesubTree := d441 :: d431_l4
private theorem d431_l3_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 5) 2 T 3 d431_l3 = true := checkDesubChildren_cons_of d441_ok d431_l4_ok
private def d442 : DesubTree := (DG 6 0)
private theorem d442_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 2) d442 = true := rfl
private def d431_l2 : List DesubTree := d442 :: d431_l3
private theorem d431_l2_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 5) 2 T 2 d431_l2 = true := checkDesubChildren_cons_of d442_ok d431_l3_ok
private def d443 : DesubTree := (DG 6 0)
private theorem d443_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 1) d443 = true := rfl
private def d431_l1 : List DesubTree := d443 :: d431_l2
private theorem d431_l1_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 5) 2 T 1 d431_l1 = true := checkDesubChildren_cons_of d443_ok d431_l2_ok
private def d444 : DesubTree := (DG 6 0)
private theorem d444_ok : checkDesubTree certSigmaS10Tbl st_637 (((A0.setS 0 6).setP 1 5).setS 2 0) d444 = true := rfl
private def d431_l0 : List DesubTree := d444 :: d431_l1
private theorem d431_l0_ok : checkDesubChildren certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 5) 2 T 0 d431_l0 = true := checkDesubChildren_cons_of d444_ok d431_l1_ok
private def d431 : DesubTree := BS 2 d431_l0
private theorem d431_ok : checkDesubTree certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 5) d431 = true := checkDesubTree_branchS_of rfl d431_l0_ok
private def d414_l5 : List DesubTree := d431 :: d414_l6
private theorem d414_l5_ok : checkDesubChildren certSigmaS10Tbl st_637 (A0.setS 0 6) 1 F 5 d414_l5 = true := checkDesubChildren_cons_of d431_ok d414_l6_ok
private def d445 : DesubTree := (DG 2 1)
private theorem d445_ok : checkDesubTree certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 4) d445 = true := rfl
private def d414_l4 : List DesubTree := d445 :: d414_l5
private theorem d414_l4_ok : checkDesubChildren certSigmaS10Tbl st_637 (A0.setS 0 6) 1 F 4 d414_l4 = true := checkDesubChildren_cons_of d445_ok d414_l5_ok
private def d446 : DesubTree := (DG 2 1)
private theorem d446_ok : checkDesubTree certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 3) d446 = true := rfl
private def d414_l3 : List DesubTree := d446 :: d414_l4
private theorem d414_l3_ok : checkDesubChildren certSigmaS10Tbl st_637 (A0.setS 0 6) 1 F 3 d414_l3 = true := checkDesubChildren_cons_of d446_ok d414_l4_ok
private def d447 : DesubTree := (DG 2 1)
private theorem d447_ok : checkDesubTree certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 2) d447 = true := rfl
private def d414_l2 : List DesubTree := d447 :: d414_l3
private theorem d414_l2_ok : checkDesubChildren certSigmaS10Tbl st_637 (A0.setS 0 6) 1 F 2 d414_l2 = true := checkDesubChildren_cons_of d447_ok d414_l3_ok
private def d448 : DesubTree := (DG 2 1)
private theorem d448_ok : checkDesubTree certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 1) d448 = true := rfl
private def d414_l1 : List DesubTree := d448 :: d414_l2
private theorem d414_l1_ok : checkDesubChildren certSigmaS10Tbl st_637 (A0.setS 0 6) 1 F 1 d414_l1 = true := checkDesubChildren_cons_of d448_ok d414_l2_ok
private def d449 : DesubTree := (DG 2 1)
private theorem d449_ok : checkDesubTree certSigmaS10Tbl st_637 ((A0.setS 0 6).setP 1 0) d449 = true := rfl
private def d414_l0 : List DesubTree := d449 :: d414_l1
private theorem d414_l0_ok : checkDesubChildren certSigmaS10Tbl st_637 (A0.setS 0 6) 1 F 0 d414_l0 = true := checkDesubChildren_cons_of d449_ok d414_l1_ok
private def d414 : DesubTree := BP 1 d414_l0
private theorem d414_ok : checkDesubTree certSigmaS10Tbl st_637 (A0.setS 0 6) d414 = true := checkDesubTree_branchP_of rfl d414_l0_ok
private def d413_l6 : List DesubTree := d414 :: d413_tl
private theorem d413_l6_ok : checkDesubChildren certSigmaS10Tbl st_637 A0 0 T 6 d413_l6 = true := checkDesubChildren_cons_of d414_ok d413_tl_ok
private def d450 : DesubTree := (DL 0)
private theorem d450_ok : checkDesubTree certSigmaS10Tbl st_637 (A0.setS 0 5) d450 = true := rfl
private def d413_l5 : List DesubTree := d450 :: d413_l6
private theorem d413_l5_ok : checkDesubChildren certSigmaS10Tbl st_637 A0 0 T 5 d413_l5 = true := checkDesubChildren_cons_of d450_ok d413_l6_ok
private def d451 : DesubTree := (DL 0)
private theorem d451_ok : checkDesubTree certSigmaS10Tbl st_637 (A0.setS 0 4) d451 = true := rfl
private def d413_l4 : List DesubTree := d451 :: d413_l5
private theorem d413_l4_ok : checkDesubChildren certSigmaS10Tbl st_637 A0 0 T 4 d413_l4 = true := checkDesubChildren_cons_of d451_ok d413_l5_ok
private def d452 : DesubTree := (DL 0)
private theorem d452_ok : checkDesubTree certSigmaS10Tbl st_637 (A0.setS 0 3) d452 = true := rfl
private def d413_l3 : List DesubTree := d452 :: d413_l4
private theorem d413_l3_ok : checkDesubChildren certSigmaS10Tbl st_637 A0 0 T 3 d413_l3 = true := checkDesubChildren_cons_of d452_ok d413_l4_ok
private def d453 : DesubTree := (DL 0)
private theorem d453_ok : checkDesubTree certSigmaS10Tbl st_637 (A0.setS 0 2) d453 = true := rfl
private def d413_l2 : List DesubTree := d453 :: d413_l3
private theorem d413_l2_ok : checkDesubChildren certSigmaS10Tbl st_637 A0 0 T 2 d413_l2 = true := checkDesubChildren_cons_of d453_ok d413_l3_ok
private def d454 : DesubTree := (DL 0)
private theorem d454_ok : checkDesubTree certSigmaS10Tbl st_637 (A0.setS 0 1) d454 = true := rfl
private def d413_l1 : List DesubTree := d454 :: d413_l2
private theorem d413_l1_ok : checkDesubChildren certSigmaS10Tbl st_637 A0 0 T 1 d413_l1 = true := checkDesubChildren_cons_of d454_ok d413_l2_ok
private def d455 : DesubTree := (DL 0)
private theorem d455_ok : checkDesubTree certSigmaS10Tbl st_637 (A0.setS 0 0) d455 = true := rfl
private def d413_l0 : List DesubTree := d455 :: d413_l1
private theorem d413_l0_ok : checkDesubChildren certSigmaS10Tbl st_637 A0 0 T 0 d413_l0 = true := checkDesubChildren_cons_of d455_ok d413_l1_ok
private def d413 : DesubTree := BS 0 d413_l0
private theorem d413_ok : checkDesubTree certSigmaS10Tbl st_637 A0 d413 = true := checkDesubTree_branchS_of rfl d413_l0_ok
private theorem st_637_ok : ∃ st mv, certSigmaS10Tbl.get 637 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_637) (mv := MD d413) rfl (checkSigmaMove_desub_of rfl d413_ok)

private def st_638 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d456_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d456_tl_ok : checkDesubChildren certSigmaS10Tbl st_638 A0 0 T 7 d456_tl = true := rfl
private def d457_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 783 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 785 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d457_tl_ok : checkDesubChildren certSigmaS10Tbl st_638 (A0.setS 0 6) 1 F 6 d457_tl = true := rfl
private def d458 : DesubTree := (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 782 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 784 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d458_ok : checkDesubTree certSigmaS10Tbl st_638 ((A0.setS 0 6).setP 1 5) d458 = true := rfl
private def d457_l5 : List DesubTree := d458 :: d457_tl
private theorem d457_l5_ok : checkDesubChildren certSigmaS10Tbl st_638 (A0.setS 0 6) 1 F 5 d457_l5 = true := checkDesubChildren_cons_of d458_ok d457_tl_ok
private def d459 : DesubTree := (DG 3 1)
private theorem d459_ok : checkDesubTree certSigmaS10Tbl st_638 ((A0.setS 0 6).setP 1 4) d459 = true := rfl
private def d457_l4 : List DesubTree := d459 :: d457_l5
private theorem d457_l4_ok : checkDesubChildren certSigmaS10Tbl st_638 (A0.setS 0 6) 1 F 4 d457_l4 = true := checkDesubChildren_cons_of d459_ok d457_l5_ok
private def d460 : DesubTree := (DG 3 1)
private theorem d460_ok : checkDesubTree certSigmaS10Tbl st_638 ((A0.setS 0 6).setP 1 3) d460 = true := rfl
private def d457_l3 : List DesubTree := d460 :: d457_l4
private theorem d457_l3_ok : checkDesubChildren certSigmaS10Tbl st_638 (A0.setS 0 6) 1 F 3 d457_l3 = true := checkDesubChildren_cons_of d460_ok d457_l4_ok
private def d461 : DesubTree := (DG 3 1)
private theorem d461_ok : checkDesubTree certSigmaS10Tbl st_638 ((A0.setS 0 6).setP 1 2) d461 = true := rfl
private def d457_l2 : List DesubTree := d461 :: d457_l3
private theorem d457_l2_ok : checkDesubChildren certSigmaS10Tbl st_638 (A0.setS 0 6) 1 F 2 d457_l2 = true := checkDesubChildren_cons_of d461_ok d457_l3_ok
private def d462 : DesubTree := (DG 3 1)
private theorem d462_ok : checkDesubTree certSigmaS10Tbl st_638 ((A0.setS 0 6).setP 1 1) d462 = true := rfl
private def d457_l1 : List DesubTree := d462 :: d457_l2
private theorem d457_l1_ok : checkDesubChildren certSigmaS10Tbl st_638 (A0.setS 0 6) 1 F 1 d457_l1 = true := checkDesubChildren_cons_of d462_ok d457_l2_ok
private def d463 : DesubTree := (DG 3 1)
private theorem d463_ok : checkDesubTree certSigmaS10Tbl st_638 ((A0.setS 0 6).setP 1 0) d463 = true := rfl
private def d457_l0 : List DesubTree := d463 :: d457_l1
private theorem d457_l0_ok : checkDesubChildren certSigmaS10Tbl st_638 (A0.setS 0 6) 1 F 0 d457_l0 = true := checkDesubChildren_cons_of d463_ok d457_l1_ok
private def d457 : DesubTree := BP 1 d457_l0
private theorem d457_ok : checkDesubTree certSigmaS10Tbl st_638 (A0.setS 0 6) d457 = true := checkDesubTree_branchP_of rfl d457_l0_ok
private def d456_l6 : List DesubTree := d457 :: d456_tl
private theorem d456_l6_ok : checkDesubChildren certSigmaS10Tbl st_638 A0 0 T 6 d456_l6 = true := checkDesubChildren_cons_of d457_ok d456_tl_ok
private def d464 : DesubTree := (DL 0)
private theorem d464_ok : checkDesubTree certSigmaS10Tbl st_638 (A0.setS 0 5) d464 = true := rfl
private def d456_l5 : List DesubTree := d464 :: d456_l6
private theorem d456_l5_ok : checkDesubChildren certSigmaS10Tbl st_638 A0 0 T 5 d456_l5 = true := checkDesubChildren_cons_of d464_ok d456_l6_ok
private def d465 : DesubTree := (DL 0)
private theorem d465_ok : checkDesubTree certSigmaS10Tbl st_638 (A0.setS 0 4) d465 = true := rfl
private def d456_l4 : List DesubTree := d465 :: d456_l5
private theorem d456_l4_ok : checkDesubChildren certSigmaS10Tbl st_638 A0 0 T 4 d456_l4 = true := checkDesubChildren_cons_of d465_ok d456_l5_ok
private def d466 : DesubTree := (DL 0)
private theorem d466_ok : checkDesubTree certSigmaS10Tbl st_638 (A0.setS 0 3) d466 = true := rfl
private def d456_l3 : List DesubTree := d466 :: d456_l4
private theorem d456_l3_ok : checkDesubChildren certSigmaS10Tbl st_638 A0 0 T 3 d456_l3 = true := checkDesubChildren_cons_of d466_ok d456_l4_ok
private def d467 : DesubTree := (DL 0)
private theorem d467_ok : checkDesubTree certSigmaS10Tbl st_638 (A0.setS 0 2) d467 = true := rfl
private def d456_l2 : List DesubTree := d467 :: d456_l3
private theorem d456_l2_ok : checkDesubChildren certSigmaS10Tbl st_638 A0 0 T 2 d456_l2 = true := checkDesubChildren_cons_of d467_ok d456_l3_ok
private def d468 : DesubTree := (DL 0)
private theorem d468_ok : checkDesubTree certSigmaS10Tbl st_638 (A0.setS 0 1) d468 = true := rfl
private def d456_l1 : List DesubTree := d468 :: d456_l2
private theorem d456_l1_ok : checkDesubChildren certSigmaS10Tbl st_638 A0 0 T 1 d456_l1 = true := checkDesubChildren_cons_of d468_ok d456_l2_ok
private def d469 : DesubTree := (DL 0)
private theorem d469_ok : checkDesubTree certSigmaS10Tbl st_638 (A0.setS 0 0) d469 = true := rfl
private def d456_l0 : List DesubTree := d469 :: d456_l1
private theorem d456_l0_ok : checkDesubChildren certSigmaS10Tbl st_638 A0 0 T 0 d456_l0 = true := checkDesubChildren_cons_of d469_ok d456_l1_ok
private def d456 : DesubTree := BS 0 d456_l0
private theorem d456_ok : checkDesubTree certSigmaS10Tbl st_638 A0 d456 = true := checkDesubTree_branchS_of rfl d456_l0_ok
private theorem st_638_ok : ∃ st mv, certSigmaS10Tbl.get 638 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_638) (mv := MD d456) rfl (checkSigmaMove_desub_of rfl d456_ok)

private def st_639 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d470_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d470_tl_ok : checkDesubChildren certSigmaS10Tbl st_639 A0 0 T 7 d470_tl = true := rfl
private def d471_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 788 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 1),(DG 4 1),(DN (SW 789 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d471_tl_ok : checkDesubChildren certSigmaS10Tbl st_639 (A0.setS 0 6) 0 F 6 d471_tl = true := rfl
private def d472 : DesubTree := (BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 786 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DN (SW 787 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])
private theorem d472_ok : checkDesubTree certSigmaS10Tbl st_639 ((A0.setS 0 6).setP 0 5) d472 = true := rfl
private def d471_l5 : List DesubTree := d472 :: d471_tl
private theorem d471_l5_ok : checkDesubChildren certSigmaS10Tbl st_639 (A0.setS 0 6) 0 F 5 d471_l5 = true := checkDesubChildren_cons_of d472_ok d471_tl_ok
private def d473 : DesubTree := (DR 0)
private theorem d473_ok : checkDesubTree certSigmaS10Tbl st_639 ((A0.setS 0 6).setP 0 4) d473 = true := rfl
private def d471_l4 : List DesubTree := d473 :: d471_l5
private theorem d471_l4_ok : checkDesubChildren certSigmaS10Tbl st_639 (A0.setS 0 6) 0 F 4 d471_l4 = true := checkDesubChildren_cons_of d473_ok d471_l5_ok
private def d474 : DesubTree := (DR 0)
private theorem d474_ok : checkDesubTree certSigmaS10Tbl st_639 ((A0.setS 0 6).setP 0 3) d474 = true := rfl
private def d471_l3 : List DesubTree := d474 :: d471_l4
private theorem d471_l3_ok : checkDesubChildren certSigmaS10Tbl st_639 (A0.setS 0 6) 0 F 3 d471_l3 = true := checkDesubChildren_cons_of d474_ok d471_l4_ok
private def d475 : DesubTree := (DR 0)
private theorem d475_ok : checkDesubTree certSigmaS10Tbl st_639 ((A0.setS 0 6).setP 0 2) d475 = true := rfl
private def d471_l2 : List DesubTree := d475 :: d471_l3
private theorem d471_l2_ok : checkDesubChildren certSigmaS10Tbl st_639 (A0.setS 0 6) 0 F 2 d471_l2 = true := checkDesubChildren_cons_of d475_ok d471_l3_ok
private def d476 : DesubTree := (DR 0)
private theorem d476_ok : checkDesubTree certSigmaS10Tbl st_639 ((A0.setS 0 6).setP 0 1) d476 = true := rfl
private def d471_l1 : List DesubTree := d476 :: d471_l2
private theorem d471_l1_ok : checkDesubChildren certSigmaS10Tbl st_639 (A0.setS 0 6) 0 F 1 d471_l1 = true := checkDesubChildren_cons_of d476_ok d471_l2_ok
private def d477 : DesubTree := (DR 0)
private theorem d477_ok : checkDesubTree certSigmaS10Tbl st_639 ((A0.setS 0 6).setP 0 0) d477 = true := rfl
private def d471_l0 : List DesubTree := d477 :: d471_l1
private theorem d471_l0_ok : checkDesubChildren certSigmaS10Tbl st_639 (A0.setS 0 6) 0 F 0 d471_l0 = true := checkDesubChildren_cons_of d477_ok d471_l1_ok
private def d471 : DesubTree := BP 0 d471_l0
private theorem d471_ok : checkDesubTree certSigmaS10Tbl st_639 (A0.setS 0 6) d471 = true := checkDesubTree_branchP_of rfl d471_l0_ok
private def d470_l6 : List DesubTree := d471 :: d470_tl
private theorem d470_l6_ok : checkDesubChildren certSigmaS10Tbl st_639 A0 0 T 6 d470_l6 = true := checkDesubChildren_cons_of d471_ok d470_tl_ok
private def d478 : DesubTree := (DL 0)
private theorem d478_ok : checkDesubTree certSigmaS10Tbl st_639 (A0.setS 0 5) d478 = true := rfl
private def d470_l5 : List DesubTree := d478 :: d470_l6
private theorem d470_l5_ok : checkDesubChildren certSigmaS10Tbl st_639 A0 0 T 5 d470_l5 = true := checkDesubChildren_cons_of d478_ok d470_l6_ok
private def d479 : DesubTree := (DL 0)
private theorem d479_ok : checkDesubTree certSigmaS10Tbl st_639 (A0.setS 0 4) d479 = true := rfl
private def d470_l4 : List DesubTree := d479 :: d470_l5
private theorem d470_l4_ok : checkDesubChildren certSigmaS10Tbl st_639 A0 0 T 4 d470_l4 = true := checkDesubChildren_cons_of d479_ok d470_l5_ok
private def d480 : DesubTree := (DL 0)
private theorem d480_ok : checkDesubTree certSigmaS10Tbl st_639 (A0.setS 0 3) d480 = true := rfl
private def d470_l3 : List DesubTree := d480 :: d470_l4
private theorem d470_l3_ok : checkDesubChildren certSigmaS10Tbl st_639 A0 0 T 3 d470_l3 = true := checkDesubChildren_cons_of d480_ok d470_l4_ok
private def d481 : DesubTree := (DL 0)
private theorem d481_ok : checkDesubTree certSigmaS10Tbl st_639 (A0.setS 0 2) d481 = true := rfl
private def d470_l2 : List DesubTree := d481 :: d470_l3
private theorem d470_l2_ok : checkDesubChildren certSigmaS10Tbl st_639 A0 0 T 2 d470_l2 = true := checkDesubChildren_cons_of d481_ok d470_l3_ok
private def d482 : DesubTree := (DL 0)
private theorem d482_ok : checkDesubTree certSigmaS10Tbl st_639 (A0.setS 0 1) d482 = true := rfl
private def d470_l1 : List DesubTree := d482 :: d470_l2
private theorem d470_l1_ok : checkDesubChildren certSigmaS10Tbl st_639 A0 0 T 1 d470_l1 = true := checkDesubChildren_cons_of d482_ok d470_l2_ok
private def d483 : DesubTree := (DL 0)
private theorem d483_ok : checkDesubTree certSigmaS10Tbl st_639 (A0.setS 0 0) d483 = true := rfl
private def d470_l0 : List DesubTree := d483 :: d470_l1
private theorem d470_l0_ok : checkDesubChildren certSigmaS10Tbl st_639 A0 0 T 0 d470_l0 = true := checkDesubChildren_cons_of d483_ok d470_l1_ok
private def d470 : DesubTree := BS 0 d470_l0
private theorem d470_ok : checkDesubTree certSigmaS10Tbl st_639 A0 d470 = true := checkDesubTree_branchS_of rfl d470_l0_ok
private theorem st_639_ok : ∃ st mv, certSigmaS10Tbl.get 639 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_639) (mv := MD d470) rfl (checkSigmaMove_desub_of rfl d470_ok)

private def st_640 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d484_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d484_tl_ok : checkDesubChildren certSigmaS10Tbl st_640 A0 0 T 7 d484_tl = true := rfl
private def d485_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 791 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 793 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d485_tl_ok : checkDesubChildren certSigmaS10Tbl st_640 (A0.setS 0 6) 1 F 6 d485_tl = true := rfl
private def d486 : DesubTree := (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 790 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 792 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d486_ok : checkDesubTree certSigmaS10Tbl st_640 ((A0.setS 0 6).setP 1 5) d486 = true := rfl
private def d485_l5 : List DesubTree := d486 :: d485_tl
private theorem d485_l5_ok : checkDesubChildren certSigmaS10Tbl st_640 (A0.setS 0 6) 1 F 5 d485_l5 = true := checkDesubChildren_cons_of d486_ok d485_tl_ok
private def d487 : DesubTree := (DG 3 1)
private theorem d487_ok : checkDesubTree certSigmaS10Tbl st_640 ((A0.setS 0 6).setP 1 4) d487 = true := rfl
private def d485_l4 : List DesubTree := d487 :: d485_l5
private theorem d485_l4_ok : checkDesubChildren certSigmaS10Tbl st_640 (A0.setS 0 6) 1 F 4 d485_l4 = true := checkDesubChildren_cons_of d487_ok d485_l5_ok
private def d488 : DesubTree := (DG 3 1)
private theorem d488_ok : checkDesubTree certSigmaS10Tbl st_640 ((A0.setS 0 6).setP 1 3) d488 = true := rfl
private def d485_l3 : List DesubTree := d488 :: d485_l4
private theorem d485_l3_ok : checkDesubChildren certSigmaS10Tbl st_640 (A0.setS 0 6) 1 F 3 d485_l3 = true := checkDesubChildren_cons_of d488_ok d485_l4_ok
private def d489 : DesubTree := (DG 3 1)
private theorem d489_ok : checkDesubTree certSigmaS10Tbl st_640 ((A0.setS 0 6).setP 1 2) d489 = true := rfl
private def d485_l2 : List DesubTree := d489 :: d485_l3
private theorem d485_l2_ok : checkDesubChildren certSigmaS10Tbl st_640 (A0.setS 0 6) 1 F 2 d485_l2 = true := checkDesubChildren_cons_of d489_ok d485_l3_ok
private def d490 : DesubTree := (DG 3 1)
private theorem d490_ok : checkDesubTree certSigmaS10Tbl st_640 ((A0.setS 0 6).setP 1 1) d490 = true := rfl
private def d485_l1 : List DesubTree := d490 :: d485_l2
private theorem d485_l1_ok : checkDesubChildren certSigmaS10Tbl st_640 (A0.setS 0 6) 1 F 1 d485_l1 = true := checkDesubChildren_cons_of d490_ok d485_l2_ok
private def d491 : DesubTree := (DG 3 1)
private theorem d491_ok : checkDesubTree certSigmaS10Tbl st_640 ((A0.setS 0 6).setP 1 0) d491 = true := rfl
private def d485_l0 : List DesubTree := d491 :: d485_l1
private theorem d485_l0_ok : checkDesubChildren certSigmaS10Tbl st_640 (A0.setS 0 6) 1 F 0 d485_l0 = true := checkDesubChildren_cons_of d491_ok d485_l1_ok
private def d485 : DesubTree := BP 1 d485_l0
private theorem d485_ok : checkDesubTree certSigmaS10Tbl st_640 (A0.setS 0 6) d485 = true := checkDesubTree_branchP_of rfl d485_l0_ok
private def d484_l6 : List DesubTree := d485 :: d484_tl
private theorem d484_l6_ok : checkDesubChildren certSigmaS10Tbl st_640 A0 0 T 6 d484_l6 = true := checkDesubChildren_cons_of d485_ok d484_tl_ok
private def d492 : DesubTree := (DL 0)
private theorem d492_ok : checkDesubTree certSigmaS10Tbl st_640 (A0.setS 0 5) d492 = true := rfl
private def d484_l5 : List DesubTree := d492 :: d484_l6
private theorem d484_l5_ok : checkDesubChildren certSigmaS10Tbl st_640 A0 0 T 5 d484_l5 = true := checkDesubChildren_cons_of d492_ok d484_l6_ok
private def d493 : DesubTree := (DL 0)
private theorem d493_ok : checkDesubTree certSigmaS10Tbl st_640 (A0.setS 0 4) d493 = true := rfl
private def d484_l4 : List DesubTree := d493 :: d484_l5
private theorem d484_l4_ok : checkDesubChildren certSigmaS10Tbl st_640 A0 0 T 4 d484_l4 = true := checkDesubChildren_cons_of d493_ok d484_l5_ok
private def d494 : DesubTree := (DL 0)
private theorem d494_ok : checkDesubTree certSigmaS10Tbl st_640 (A0.setS 0 3) d494 = true := rfl
private def d484_l3 : List DesubTree := d494 :: d484_l4
private theorem d484_l3_ok : checkDesubChildren certSigmaS10Tbl st_640 A0 0 T 3 d484_l3 = true := checkDesubChildren_cons_of d494_ok d484_l4_ok
private def d495 : DesubTree := (DL 0)
private theorem d495_ok : checkDesubTree certSigmaS10Tbl st_640 (A0.setS 0 2) d495 = true := rfl
private def d484_l2 : List DesubTree := d495 :: d484_l3
private theorem d484_l2_ok : checkDesubChildren certSigmaS10Tbl st_640 A0 0 T 2 d484_l2 = true := checkDesubChildren_cons_of d495_ok d484_l3_ok
private def d496 : DesubTree := (DL 0)
private theorem d496_ok : checkDesubTree certSigmaS10Tbl st_640 (A0.setS 0 1) d496 = true := rfl
private def d484_l1 : List DesubTree := d496 :: d484_l2
private theorem d484_l1_ok : checkDesubChildren certSigmaS10Tbl st_640 A0 0 T 1 d484_l1 = true := checkDesubChildren_cons_of d496_ok d484_l2_ok
private def d497 : DesubTree := (DL 0)
private theorem d497_ok : checkDesubTree certSigmaS10Tbl st_640 (A0.setS 0 0) d497 = true := rfl
private def d484_l0 : List DesubTree := d497 :: d484_l1
private theorem d484_l0_ok : checkDesubChildren certSigmaS10Tbl st_640 A0 0 T 0 d484_l0 = true := checkDesubChildren_cons_of d497_ok d484_l1_ok
private def d484 : DesubTree := BS 0 d484_l0
private theorem d484_ok : checkDesubTree certSigmaS10Tbl st_640 A0 d484 = true := checkDesubTree_branchS_of rfl d484_l0_ok
private theorem st_640_ok : ∃ st mv, certSigmaS10Tbl.get 640 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_640) (mv := MD d484) rfl (checkSigmaMove_desub_of rfl d484_ok)

private def st_641 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [])] 7)
private def d498_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d498_tl_ok : checkDesubChildren certSigmaS10Tbl st_641 A0 0 T 7 d498_tl = true := rfl
private def d499_tl : List DesubTree := []
private theorem d499_tl_ok : checkDesubChildren certSigmaS10Tbl st_641 (A0.setS 0 6) 1 F 9 d499_tl = true := rfl
private def d500_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 7),(DG 3 1),(DG 3 1),(DN (SW 794 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d500_tl_ok : checkDesubChildren certSigmaS10Tbl st_641 ((A0.setS 0 6).setP 1 8) 2 T 0 d500_tl = true := rfl
private def d500 : DesubTree := BS 2 d500_tl
private theorem d500_ok : checkDesubTree certSigmaS10Tbl st_641 ((A0.setS 0 6).setP 1 8) d500 = true := checkDesubTree_branchS_of rfl d500_tl_ok
private def d499_l8 : List DesubTree := d500 :: d499_tl
private theorem d499_l8_ok : checkDesubChildren certSigmaS10Tbl st_641 (A0.setS 0 6) 1 F 8 d499_l8 = true := checkDesubChildren_cons_of d500_ok d499_tl_ok
private def d501 : DesubTree := (DG 2 1)
private theorem d501_ok : checkDesubTree certSigmaS10Tbl st_641 ((A0.setS 0 6).setP 1 7) d501 = true := rfl
private def d499_l7 : List DesubTree := d501 :: d499_l8
private theorem d499_l7_ok : checkDesubChildren certSigmaS10Tbl st_641 (A0.setS 0 6) 1 F 7 d499_l7 = true := checkDesubChildren_cons_of d501_ok d499_l8_ok
private def d502 : DesubTree := (DG 2 1)
private theorem d502_ok : checkDesubTree certSigmaS10Tbl st_641 ((A0.setS 0 6).setP 1 6) d502 = true := rfl
private def d499_l6 : List DesubTree := d502 :: d499_l7
private theorem d499_l6_ok : checkDesubChildren certSigmaS10Tbl st_641 (A0.setS 0 6) 1 F 6 d499_l6 = true := checkDesubChildren_cons_of d502_ok d499_l7_ok
private def d503 : DesubTree := (DR 4)
private theorem d503_ok : checkDesubTree certSigmaS10Tbl st_641 ((A0.setS 0 6).setP 1 5) d503 = true := rfl
private def d499_l5 : List DesubTree := d503 :: d499_l6
private theorem d499_l5_ok : checkDesubChildren certSigmaS10Tbl st_641 (A0.setS 0 6) 1 F 5 d499_l5 = true := checkDesubChildren_cons_of d503_ok d499_l6_ok
private def d504 : DesubTree := (DG 2 1)
private theorem d504_ok : checkDesubTree certSigmaS10Tbl st_641 ((A0.setS 0 6).setP 1 4) d504 = true := rfl
private def d499_l4 : List DesubTree := d504 :: d499_l5
private theorem d499_l4_ok : checkDesubChildren certSigmaS10Tbl st_641 (A0.setS 0 6) 1 F 4 d499_l4 = true := checkDesubChildren_cons_of d504_ok d499_l5_ok
private def d505 : DesubTree := (DG 2 1)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl st_641 ((A0.setS 0 6).setP 1 3) d505 = true := rfl
private def d499_l3 : List DesubTree := d505 :: d499_l4
private theorem d499_l3_ok : checkDesubChildren certSigmaS10Tbl st_641 (A0.setS 0 6) 1 F 3 d499_l3 = true := checkDesubChildren_cons_of d505_ok d499_l4_ok
private def d506 : DesubTree := (DG 2 1)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl st_641 ((A0.setS 0 6).setP 1 2) d506 = true := rfl
private def d499_l2 : List DesubTree := d506 :: d499_l3
private theorem d499_l2_ok : checkDesubChildren certSigmaS10Tbl st_641 (A0.setS 0 6) 1 F 2 d499_l2 = true := checkDesubChildren_cons_of d506_ok d499_l3_ok
private def d507 : DesubTree := (DG 2 1)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl st_641 ((A0.setS 0 6).setP 1 1) d507 = true := rfl
private def d499_l1 : List DesubTree := d507 :: d499_l2
private theorem d499_l1_ok : checkDesubChildren certSigmaS10Tbl st_641 (A0.setS 0 6) 1 F 1 d499_l1 = true := checkDesubChildren_cons_of d507_ok d499_l2_ok
private def d508 : DesubTree := (DG 2 1)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl st_641 ((A0.setS 0 6).setP 1 0) d508 = true := rfl
private def d499_l0 : List DesubTree := d508 :: d499_l1
private theorem d499_l0_ok : checkDesubChildren certSigmaS10Tbl st_641 (A0.setS 0 6) 1 F 0 d499_l0 = true := checkDesubChildren_cons_of d508_ok d499_l1_ok
private def d499 : DesubTree := BP 1 d499_l0
private theorem d499_ok : checkDesubTree certSigmaS10Tbl st_641 (A0.setS 0 6) d499 = true := checkDesubTree_branchP_of rfl d499_l0_ok
private def d498_l6 : List DesubTree := d499 :: d498_tl
private theorem d498_l6_ok : checkDesubChildren certSigmaS10Tbl st_641 A0 0 T 6 d498_l6 = true := checkDesubChildren_cons_of d499_ok d498_tl_ok
private def d509 : DesubTree := (DL 0)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl st_641 (A0.setS 0 5) d509 = true := rfl
private def d498_l5 : List DesubTree := d509 :: d498_l6
private theorem d498_l5_ok : checkDesubChildren certSigmaS10Tbl st_641 A0 0 T 5 d498_l5 = true := checkDesubChildren_cons_of d509_ok d498_l6_ok
private def d510 : DesubTree := (DL 0)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl st_641 (A0.setS 0 4) d510 = true := rfl
private def d498_l4 : List DesubTree := d510 :: d498_l5
private theorem d498_l4_ok : checkDesubChildren certSigmaS10Tbl st_641 A0 0 T 4 d498_l4 = true := checkDesubChildren_cons_of d510_ok d498_l5_ok
private def d511 : DesubTree := (DL 0)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl st_641 (A0.setS 0 3) d511 = true := rfl
private def d498_l3 : List DesubTree := d511 :: d498_l4
private theorem d498_l3_ok : checkDesubChildren certSigmaS10Tbl st_641 A0 0 T 3 d498_l3 = true := checkDesubChildren_cons_of d511_ok d498_l4_ok
private def d512 : DesubTree := (DL 0)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl st_641 (A0.setS 0 2) d512 = true := rfl
private def d498_l2 : List DesubTree := d512 :: d498_l3
private theorem d498_l2_ok : checkDesubChildren certSigmaS10Tbl st_641 A0 0 T 2 d498_l2 = true := checkDesubChildren_cons_of d512_ok d498_l3_ok
private def d513 : DesubTree := (DL 0)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl st_641 (A0.setS 0 1) d513 = true := rfl
private def d498_l1 : List DesubTree := d513 :: d498_l2
private theorem d498_l1_ok : checkDesubChildren certSigmaS10Tbl st_641 A0 0 T 1 d498_l1 = true := checkDesubChildren_cons_of d513_ok d498_l2_ok
private def d514 : DesubTree := (DL 0)
private theorem d514_ok : checkDesubTree certSigmaS10Tbl st_641 (A0.setS 0 0) d514 = true := rfl
private def d498_l0 : List DesubTree := d514 :: d498_l1
private theorem d498_l0_ok : checkDesubChildren certSigmaS10Tbl st_641 A0 0 T 0 d498_l0 = true := checkDesubChildren_cons_of d514_ok d498_l1_ok
private def d498 : DesubTree := BS 0 d498_l0
private theorem d498_ok : checkDesubTree certSigmaS10Tbl st_641 A0 d498 = true := checkDesubTree_branchS_of rfl d498_l0_ok
private theorem st_641_ok : ∃ st mv, certSigmaS10Tbl.get 641 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_641) (mv := MD d498) rfl (checkSigmaMove_desub_of rfl d498_ok)

private def st_642 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d515_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 795 0 1 0 0 [1,0,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4)])]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d515_tl_ok : checkDesubChildren certSigmaS10Tbl st_642 A0 0 T 0 d515_tl = true := rfl
private def d515 : DesubTree := BS 0 d515_tl
private theorem d515_ok : checkDesubTree certSigmaS10Tbl st_642 A0 d515 = true := checkDesubTree_branchS_of rfl d515_tl_ok
private theorem st_642_ok : ∃ st mv, certSigmaS10Tbl.get 642 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_642) (mv := MD d515) rfl (checkSigmaMove_desub_of rfl d515_ok)

private def st_643 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d516_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DR 5),(DG 4 1),(DG 4 1),(DN (SW 796 0 1 0 0 [1,0,2,3,4,6,5,7,8]))]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d516_tl_ok : checkDesubChildren certSigmaS10Tbl st_643 A0 0 T 0 d516_tl = true := rfl
private def d516 : DesubTree := BS 0 d516_tl
private theorem d516_ok : checkDesubTree certSigmaS10Tbl st_643 A0 d516 = true := checkDesubTree_branchS_of rfl d516_tl_ok
private theorem st_643_ok : ∃ st mv, certSigmaS10Tbl.get 643 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_643) (mv := MD d516) rfl (checkSigmaMove_desub_of rfl d516_ok)

private def st_644 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d517_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 4),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 797 0 1 0 0 [1,0,2,3,5,4,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4)])]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d517_tl_ok : checkDesubChildren certSigmaS10Tbl st_644 A0 0 T 0 d517_tl = true := rfl
private def d517 : DesubTree := BS 0 d517_tl
private theorem d517_ok : checkDesubTree certSigmaS10Tbl st_644 A0 d517 = true := checkDesubTree_branchS_of rfl d517_tl_ok
private theorem st_644_ok : ∃ st mv, certSigmaS10Tbl.get 644 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_644) (mv := MD d517) rfl (checkSigmaMove_desub_of rfl d517_ok)

private def st_645 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F]] [] [])] 7)
private def d518_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d518_tl_ok : checkDesubChildren certSigmaS10Tbl st_645 A0 0 T 7 d518_tl = true := rfl
private def d519_tl : List DesubTree := []
private theorem d519_tl_ok : checkDesubChildren certSigmaS10Tbl st_645 (A0.setS 0 6) 1 F 9 d519_tl = true := rfl
private def d520_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d520_tl_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 8) 2 T 7 d520_tl = true := rfl
private def d521_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 803 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 805 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d521_tl_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 6 d521_tl = true := rfl
private def d522 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 799 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 1),(DG 3 1),(DN (SW 801 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d522_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 5) d522 = true := rfl
private def d521_l5 : List DesubTree := d522 :: d521_tl
private theorem d521_l5_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 5 d521_l5 = true := checkDesubChildren_cons_of d522_ok d521_tl_ok
private def d523 : DesubTree := (DR 0)
private theorem d523_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 4) d523 = true := rfl
private def d521_l4 : List DesubTree := d523 :: d521_l5
private theorem d521_l4_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 4 d521_l4 = true := checkDesubChildren_cons_of d523_ok d521_l5_ok
private def d524 : DesubTree := (DR 0)
private theorem d524_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 3) d524 = true := rfl
private def d521_l3 : List DesubTree := d524 :: d521_l4
private theorem d521_l3_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 3 d521_l3 = true := checkDesubChildren_cons_of d524_ok d521_l4_ok
private def d525 : DesubTree := (DR 0)
private theorem d525_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 2) d525 = true := rfl
private def d521_l2 : List DesubTree := d525 :: d521_l3
private theorem d521_l2_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 2 d521_l2 = true := checkDesubChildren_cons_of d525_ok d521_l3_ok
private def d526 : DesubTree := (DR 0)
private theorem d526_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 1) d526 = true := rfl
private def d521_l1 : List DesubTree := d526 :: d521_l2
private theorem d521_l1_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 1 d521_l1 = true := checkDesubChildren_cons_of d526_ok d521_l2_ok
private def d527 : DesubTree := (DR 0)
private theorem d527_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 8).setS 2 6).setP 0 0) d527 = true := rfl
private def d521_l0 : List DesubTree := d527 :: d521_l1
private theorem d521_l0_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 6) 0 F 0 d521_l0 = true := checkDesubChildren_cons_of d527_ok d521_l1_ok
private def d521 : DesubTree := BP 0 d521_l0
private theorem d521_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 6) d521 = true := checkDesubTree_branchP_of rfl d521_l0_ok
private def d520_l6 : List DesubTree := d521 :: d520_tl
private theorem d520_l6_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 8) 2 T 6 d520_l6 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d528 : DesubTree := (DG 6 0)
private theorem d528_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 5) d528 = true := rfl
private def d520_l5 : List DesubTree := d528 :: d520_l6
private theorem d520_l5_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 8) 2 T 5 d520_l5 = true := checkDesubChildren_cons_of d528_ok d520_l6_ok
private def d529 : DesubTree := (DG 6 0)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 4) d529 = true := rfl
private def d520_l4 : List DesubTree := d529 :: d520_l5
private theorem d520_l4_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 8) 2 T 4 d520_l4 = true := checkDesubChildren_cons_of d529_ok d520_l5_ok
private def d530 : DesubTree := (DG 6 0)
private theorem d530_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 3) d530 = true := rfl
private def d520_l3 : List DesubTree := d530 :: d520_l4
private theorem d520_l3_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 8) 2 T 3 d520_l3 = true := checkDesubChildren_cons_of d530_ok d520_l4_ok
private def d531 : DesubTree := (DG 6 0)
private theorem d531_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 2) d531 = true := rfl
private def d520_l2 : List DesubTree := d531 :: d520_l3
private theorem d520_l2_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 8) 2 T 2 d520_l2 = true := checkDesubChildren_cons_of d531_ok d520_l3_ok
private def d532 : DesubTree := (DG 6 0)
private theorem d532_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 1) d532 = true := rfl
private def d520_l1 : List DesubTree := d532 :: d520_l2
private theorem d520_l1_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 8) 2 T 1 d520_l1 = true := checkDesubChildren_cons_of d532_ok d520_l2_ok
private def d533 : DesubTree := (DG 6 0)
private theorem d533_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 8).setS 2 0) d533 = true := rfl
private def d520_l0 : List DesubTree := d533 :: d520_l1
private theorem d520_l0_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 8) 2 T 0 d520_l0 = true := checkDesubChildren_cons_of d533_ok d520_l1_ok
private def d520 : DesubTree := BS 2 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 8) d520 = true := checkDesubTree_branchS_of rfl d520_l0_ok
private def d519_l8 : List DesubTree := d520 :: d519_tl
private theorem d519_l8_ok : checkDesubChildren certSigmaS10Tbl st_645 (A0.setS 0 6) 1 F 8 d519_l8 = true := checkDesubChildren_cons_of d520_ok d519_tl_ok
private def d534 : DesubTree := (DG 2 1)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 7) d534 = true := rfl
private def d519_l7 : List DesubTree := d534 :: d519_l8
private theorem d519_l7_ok : checkDesubChildren certSigmaS10Tbl st_645 (A0.setS 0 6) 1 F 7 d519_l7 = true := checkDesubChildren_cons_of d534_ok d519_l8_ok
private def d535 : DesubTree := (DG 2 1)
private theorem d535_ok : checkDesubTree certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 6) d535 = true := rfl
private def d519_l6 : List DesubTree := d535 :: d519_l7
private theorem d519_l6_ok : checkDesubChildren certSigmaS10Tbl st_645 (A0.setS 0 6) 1 F 6 d519_l6 = true := checkDesubChildren_cons_of d535_ok d519_l7_ok
private def d536_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d536_tl_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 5) 2 T 7 d536_tl = true := rfl
private def d537_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 802 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 1),(DG 3 1),(DN (SW 804 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d537_tl_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 6 d537_tl = true := rfl
private def d538 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 798 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DN (SW 800 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d538_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 5) d538 = true := rfl
private def d537_l5 : List DesubTree := d538 :: d537_tl
private theorem d537_l5_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 5 d537_l5 = true := checkDesubChildren_cons_of d538_ok d537_tl_ok
private def d539 : DesubTree := (DR 0)
private theorem d539_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 4) d539 = true := rfl
private def d537_l4 : List DesubTree := d539 :: d537_l5
private theorem d537_l4_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 4 d537_l4 = true := checkDesubChildren_cons_of d539_ok d537_l5_ok
private def d540 : DesubTree := (DR 0)
private theorem d540_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 3) d540 = true := rfl
private def d537_l3 : List DesubTree := d540 :: d537_l4
private theorem d537_l3_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 3 d537_l3 = true := checkDesubChildren_cons_of d540_ok d537_l4_ok
private def d541 : DesubTree := (DR 0)
private theorem d541_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 2) d541 = true := rfl
private def d537_l2 : List DesubTree := d541 :: d537_l3
private theorem d537_l2_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 2 d537_l2 = true := checkDesubChildren_cons_of d541_ok d537_l3_ok
private def d542 : DesubTree := (DR 0)
private theorem d542_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 1) d542 = true := rfl
private def d537_l1 : List DesubTree := d542 :: d537_l2
private theorem d537_l1_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 1 d537_l1 = true := checkDesubChildren_cons_of d542_ok d537_l2_ok
private def d543 : DesubTree := (DR 0)
private theorem d543_ok : checkDesubTree certSigmaS10Tbl st_645 ((((A0.setS 0 6).setP 1 5).setS 2 6).setP 0 0) d543 = true := rfl
private def d537_l0 : List DesubTree := d543 :: d537_l1
private theorem d537_l0_ok : checkDesubChildren certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 6) 0 F 0 d537_l0 = true := checkDesubChildren_cons_of d543_ok d537_l1_ok
private def d537 : DesubTree := BP 0 d537_l0
private theorem d537_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 6) d537 = true := checkDesubTree_branchP_of rfl d537_l0_ok
private def d536_l6 : List DesubTree := d537 :: d536_tl
private theorem d536_l6_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 5) 2 T 6 d536_l6 = true := checkDesubChildren_cons_of d537_ok d536_tl_ok
private def d544 : DesubTree := (DG 6 0)
private theorem d544_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 5) d544 = true := rfl
private def d536_l5 : List DesubTree := d544 :: d536_l6
private theorem d536_l5_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 5) 2 T 5 d536_l5 = true := checkDesubChildren_cons_of d544_ok d536_l6_ok
private def d545 : DesubTree := (DG 6 0)
private theorem d545_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 4) d545 = true := rfl
private def d536_l4 : List DesubTree := d545 :: d536_l5
private theorem d536_l4_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 5) 2 T 4 d536_l4 = true := checkDesubChildren_cons_of d545_ok d536_l5_ok
private def d546 : DesubTree := (DG 6 0)
private theorem d546_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 3) d546 = true := rfl
private def d536_l3 : List DesubTree := d546 :: d536_l4
private theorem d536_l3_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 5) 2 T 3 d536_l3 = true := checkDesubChildren_cons_of d546_ok d536_l4_ok
private def d547 : DesubTree := (DG 6 0)
private theorem d547_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 2) d547 = true := rfl
private def d536_l2 : List DesubTree := d547 :: d536_l3
private theorem d536_l2_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 5) 2 T 2 d536_l2 = true := checkDesubChildren_cons_of d547_ok d536_l3_ok
private def d548 : DesubTree := (DG 6 0)
private theorem d548_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 1) d548 = true := rfl
private def d536_l1 : List DesubTree := d548 :: d536_l2
private theorem d536_l1_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 5) 2 T 1 d536_l1 = true := checkDesubChildren_cons_of d548_ok d536_l2_ok
private def d549 : DesubTree := (DG 6 0)
private theorem d549_ok : checkDesubTree certSigmaS10Tbl st_645 (((A0.setS 0 6).setP 1 5).setS 2 0) d549 = true := rfl
private def d536_l0 : List DesubTree := d549 :: d536_l1
private theorem d536_l0_ok : checkDesubChildren certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 5) 2 T 0 d536_l0 = true := checkDesubChildren_cons_of d549_ok d536_l1_ok
private def d536 : DesubTree := BS 2 d536_l0
private theorem d536_ok : checkDesubTree certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 5) d536 = true := checkDesubTree_branchS_of rfl d536_l0_ok
private def d519_l5 : List DesubTree := d536 :: d519_l6
private theorem d519_l5_ok : checkDesubChildren certSigmaS10Tbl st_645 (A0.setS 0 6) 1 F 5 d519_l5 = true := checkDesubChildren_cons_of d536_ok d519_l6_ok
private def d550 : DesubTree := (DG 2 1)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 4) d550 = true := rfl
private def d519_l4 : List DesubTree := d550 :: d519_l5
private theorem d519_l4_ok : checkDesubChildren certSigmaS10Tbl st_645 (A0.setS 0 6) 1 F 4 d519_l4 = true := checkDesubChildren_cons_of d550_ok d519_l5_ok
private def d551 : DesubTree := (DG 2 1)
private theorem d551_ok : checkDesubTree certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 3) d551 = true := rfl
private def d519_l3 : List DesubTree := d551 :: d519_l4
private theorem d519_l3_ok : checkDesubChildren certSigmaS10Tbl st_645 (A0.setS 0 6) 1 F 3 d519_l3 = true := checkDesubChildren_cons_of d551_ok d519_l4_ok
private def d552 : DesubTree := (DG 2 1)
private theorem d552_ok : checkDesubTree certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 2) d552 = true := rfl
private def d519_l2 : List DesubTree := d552 :: d519_l3
private theorem d519_l2_ok : checkDesubChildren certSigmaS10Tbl st_645 (A0.setS 0 6) 1 F 2 d519_l2 = true := checkDesubChildren_cons_of d552_ok d519_l3_ok
private def d553 : DesubTree := (DG 2 1)
private theorem d553_ok : checkDesubTree certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 1) d553 = true := rfl
private def d519_l1 : List DesubTree := d553 :: d519_l2
private theorem d519_l1_ok : checkDesubChildren certSigmaS10Tbl st_645 (A0.setS 0 6) 1 F 1 d519_l1 = true := checkDesubChildren_cons_of d553_ok d519_l2_ok
private def d554 : DesubTree := (DG 2 1)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl st_645 ((A0.setS 0 6).setP 1 0) d554 = true := rfl
private def d519_l0 : List DesubTree := d554 :: d519_l1
private theorem d519_l0_ok : checkDesubChildren certSigmaS10Tbl st_645 (A0.setS 0 6) 1 F 0 d519_l0 = true := checkDesubChildren_cons_of d554_ok d519_l1_ok
private def d519 : DesubTree := BP 1 d519_l0
private theorem d519_ok : checkDesubTree certSigmaS10Tbl st_645 (A0.setS 0 6) d519 = true := checkDesubTree_branchP_of rfl d519_l0_ok
private def d518_l6 : List DesubTree := d519 :: d518_tl
private theorem d518_l6_ok : checkDesubChildren certSigmaS10Tbl st_645 A0 0 T 6 d518_l6 = true := checkDesubChildren_cons_of d519_ok d518_tl_ok
private def d555 : DesubTree := (DL 0)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl st_645 (A0.setS 0 5) d555 = true := rfl
private def d518_l5 : List DesubTree := d555 :: d518_l6
private theorem d518_l5_ok : checkDesubChildren certSigmaS10Tbl st_645 A0 0 T 5 d518_l5 = true := checkDesubChildren_cons_of d555_ok d518_l6_ok
private def d556 : DesubTree := (DL 0)
private theorem d556_ok : checkDesubTree certSigmaS10Tbl st_645 (A0.setS 0 4) d556 = true := rfl
private def d518_l4 : List DesubTree := d556 :: d518_l5
private theorem d518_l4_ok : checkDesubChildren certSigmaS10Tbl st_645 A0 0 T 4 d518_l4 = true := checkDesubChildren_cons_of d556_ok d518_l5_ok
private def d557 : DesubTree := (DL 0)
private theorem d557_ok : checkDesubTree certSigmaS10Tbl st_645 (A0.setS 0 3) d557 = true := rfl
private def d518_l3 : List DesubTree := d557 :: d518_l4
private theorem d518_l3_ok : checkDesubChildren certSigmaS10Tbl st_645 A0 0 T 3 d518_l3 = true := checkDesubChildren_cons_of d557_ok d518_l4_ok
private def d558 : DesubTree := (DL 0)
private theorem d558_ok : checkDesubTree certSigmaS10Tbl st_645 (A0.setS 0 2) d558 = true := rfl
private def d518_l2 : List DesubTree := d558 :: d518_l3
private theorem d518_l2_ok : checkDesubChildren certSigmaS10Tbl st_645 A0 0 T 2 d518_l2 = true := checkDesubChildren_cons_of d558_ok d518_l3_ok
private def d559 : DesubTree := (DL 0)
private theorem d559_ok : checkDesubTree certSigmaS10Tbl st_645 (A0.setS 0 1) d559 = true := rfl
private def d518_l1 : List DesubTree := d559 :: d518_l2
private theorem d518_l1_ok : checkDesubChildren certSigmaS10Tbl st_645 A0 0 T 1 d518_l1 = true := checkDesubChildren_cons_of d559_ok d518_l2_ok
private def d560 : DesubTree := (DL 0)
private theorem d560_ok : checkDesubTree certSigmaS10Tbl st_645 (A0.setS 0 0) d560 = true := rfl
private def d518_l0 : List DesubTree := d560 :: d518_l1
private theorem d518_l0_ok : checkDesubChildren certSigmaS10Tbl st_645 A0 0 T 0 d518_l0 = true := checkDesubChildren_cons_of d560_ok d518_l1_ok
private def d518 : DesubTree := BS 0 d518_l0
private theorem d518_ok : checkDesubTree certSigmaS10Tbl st_645 A0 d518 = true := checkDesubTree_branchS_of rfl d518_l0_ok
private theorem st_645_ok : ∃ st mv, certSigmaS10Tbl.get 645 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_645) (mv := MD d518) rfl (checkSigmaMove_desub_of rfl d518_ok)

private def st_646 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d561_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d561_tl_ok : checkDesubChildren certSigmaS10Tbl st_646 A0 0 T 7 d561_tl = true := rfl
private def d562_tl : List DesubTree := [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 807 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 809 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d562_tl_ok : checkDesubChildren certSigmaS10Tbl st_646 (A0.setS 0 6) 1 F 6 d562_tl = true := rfl
private def d563 : DesubTree := (BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 806 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DN (SW 808 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4)])
private theorem d563_ok : checkDesubTree certSigmaS10Tbl st_646 ((A0.setS 0 6).setP 1 5) d563 = true := rfl
private def d562_l5 : List DesubTree := d563 :: d562_tl
private theorem d562_l5_ok : checkDesubChildren certSigmaS10Tbl st_646 (A0.setS 0 6) 1 F 5 d562_l5 = true := checkDesubChildren_cons_of d563_ok d562_tl_ok
private def d564 : DesubTree := (DG 3 1)
private theorem d564_ok : checkDesubTree certSigmaS10Tbl st_646 ((A0.setS 0 6).setP 1 4) d564 = true := rfl
private def d562_l4 : List DesubTree := d564 :: d562_l5
private theorem d562_l4_ok : checkDesubChildren certSigmaS10Tbl st_646 (A0.setS 0 6) 1 F 4 d562_l4 = true := checkDesubChildren_cons_of d564_ok d562_l5_ok
private def d565 : DesubTree := (DG 3 1)
private theorem d565_ok : checkDesubTree certSigmaS10Tbl st_646 ((A0.setS 0 6).setP 1 3) d565 = true := rfl
private def d562_l3 : List DesubTree := d565 :: d562_l4
private theorem d562_l3_ok : checkDesubChildren certSigmaS10Tbl st_646 (A0.setS 0 6) 1 F 3 d562_l3 = true := checkDesubChildren_cons_of d565_ok d562_l4_ok
private def d566 : DesubTree := (DG 3 1)
private theorem d566_ok : checkDesubTree certSigmaS10Tbl st_646 ((A0.setS 0 6).setP 1 2) d566 = true := rfl
private def d562_l2 : List DesubTree := d566 :: d562_l3
private theorem d562_l2_ok : checkDesubChildren certSigmaS10Tbl st_646 (A0.setS 0 6) 1 F 2 d562_l2 = true := checkDesubChildren_cons_of d566_ok d562_l3_ok
private def d567 : DesubTree := (DG 3 1)
private theorem d567_ok : checkDesubTree certSigmaS10Tbl st_646 ((A0.setS 0 6).setP 1 1) d567 = true := rfl
private def d562_l1 : List DesubTree := d567 :: d562_l2
private theorem d562_l1_ok : checkDesubChildren certSigmaS10Tbl st_646 (A0.setS 0 6) 1 F 1 d562_l1 = true := checkDesubChildren_cons_of d567_ok d562_l2_ok
private def d568 : DesubTree := (DG 3 1)
private theorem d568_ok : checkDesubTree certSigmaS10Tbl st_646 ((A0.setS 0 6).setP 1 0) d568 = true := rfl
private def d562_l0 : List DesubTree := d568 :: d562_l1
private theorem d562_l0_ok : checkDesubChildren certSigmaS10Tbl st_646 (A0.setS 0 6) 1 F 0 d562_l0 = true := checkDesubChildren_cons_of d568_ok d562_l1_ok
private def d562 : DesubTree := BP 1 d562_l0
private theorem d562_ok : checkDesubTree certSigmaS10Tbl st_646 (A0.setS 0 6) d562 = true := checkDesubTree_branchP_of rfl d562_l0_ok
private def d561_l6 : List DesubTree := d562 :: d561_tl
private theorem d561_l6_ok : checkDesubChildren certSigmaS10Tbl st_646 A0 0 T 6 d561_l6 = true := checkDesubChildren_cons_of d562_ok d561_tl_ok
private def d569 : DesubTree := (DL 0)
private theorem d569_ok : checkDesubTree certSigmaS10Tbl st_646 (A0.setS 0 5) d569 = true := rfl
private def d561_l5 : List DesubTree := d569 :: d561_l6
private theorem d561_l5_ok : checkDesubChildren certSigmaS10Tbl st_646 A0 0 T 5 d561_l5 = true := checkDesubChildren_cons_of d569_ok d561_l6_ok
private def d570 : DesubTree := (DL 0)
private theorem d570_ok : checkDesubTree certSigmaS10Tbl st_646 (A0.setS 0 4) d570 = true := rfl
private def d561_l4 : List DesubTree := d570 :: d561_l5
private theorem d561_l4_ok : checkDesubChildren certSigmaS10Tbl st_646 A0 0 T 4 d561_l4 = true := checkDesubChildren_cons_of d570_ok d561_l5_ok
private def d571 : DesubTree := (DL 0)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl st_646 (A0.setS 0 3) d571 = true := rfl
private def d561_l3 : List DesubTree := d571 :: d561_l4
private theorem d561_l3_ok : checkDesubChildren certSigmaS10Tbl st_646 A0 0 T 3 d561_l3 = true := checkDesubChildren_cons_of d571_ok d561_l4_ok
private def d572 : DesubTree := (DL 0)
private theorem d572_ok : checkDesubTree certSigmaS10Tbl st_646 (A0.setS 0 2) d572 = true := rfl
private def d561_l2 : List DesubTree := d572 :: d561_l3
private theorem d561_l2_ok : checkDesubChildren certSigmaS10Tbl st_646 A0 0 T 2 d561_l2 = true := checkDesubChildren_cons_of d572_ok d561_l3_ok
private def d573 : DesubTree := (DL 0)
private theorem d573_ok : checkDesubTree certSigmaS10Tbl st_646 (A0.setS 0 1) d573 = true := rfl
private def d561_l1 : List DesubTree := d573 :: d561_l2
private theorem d561_l1_ok : checkDesubChildren certSigmaS10Tbl st_646 A0 0 T 1 d561_l1 = true := checkDesubChildren_cons_of d573_ok d561_l2_ok
private def d574 : DesubTree := (DL 0)
private theorem d574_ok : checkDesubTree certSigmaS10Tbl st_646 (A0.setS 0 0) d574 = true := rfl
private def d561_l0 : List DesubTree := d574 :: d561_l1
private theorem d561_l0_ok : checkDesubChildren certSigmaS10Tbl st_646 A0 0 T 0 d561_l0 = true := checkDesubChildren_cons_of d574_ok d561_l1_ok
private def d561 : DesubTree := BS 0 d561_l0
private theorem d561_ok : checkDesubTree certSigmaS10Tbl st_646 A0 d561 = true := checkDesubTree_branchS_of rfl d561_l0_ok
private theorem st_646_ok : ∃ st mv, certSigmaS10Tbl.get 646 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_646) (mv := MD d561) rfl (checkSigmaMove_desub_of rfl d561_ok)

private def st_647 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,F,T,T,F,F] [T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,1] [[T,F,F,T,T,F,F]] [] [])] 3)
private def d575_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d575_tl_ok : checkDesubChildren certSigmaS10Tbl st_647 A0 0 T 7 d575_tl = true := rfl
private def d576_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DN (SW 810 0 1 0 0 [1,0,2,3,4,5,6,7]))]),(DL 4),(DL 4),(DL 4),(DL 4)])]
private theorem d576_tl_ok : checkDesubChildren certSigmaS10Tbl st_647 (A0.setS 0 6) 1 F 0 d576_tl = true := rfl
private def d576 : DesubTree := BP 1 d576_tl
private theorem d576_ok : checkDesubTree certSigmaS10Tbl st_647 (A0.setS 0 6) d576 = true := checkDesubTree_branchP_of rfl d576_tl_ok
private def d575_l6 : List DesubTree := d576 :: d575_tl
private theorem d575_l6_ok : checkDesubChildren certSigmaS10Tbl st_647 A0 0 T 6 d575_l6 = true := checkDesubChildren_cons_of d576_ok d575_tl_ok
private def d577 : DesubTree := (DL 0)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl st_647 (A0.setS 0 5) d577 = true := rfl
private def d575_l5 : List DesubTree := d577 :: d575_l6
private theorem d575_l5_ok : checkDesubChildren certSigmaS10Tbl st_647 A0 0 T 5 d575_l5 = true := checkDesubChildren_cons_of d577_ok d575_l6_ok
private def d578 : DesubTree := (DL 0)
private theorem d578_ok : checkDesubTree certSigmaS10Tbl st_647 (A0.setS 0 4) d578 = true := rfl
private def d575_l4 : List DesubTree := d578 :: d575_l5
private theorem d575_l4_ok : checkDesubChildren certSigmaS10Tbl st_647 A0 0 T 4 d575_l4 = true := checkDesubChildren_cons_of d578_ok d575_l5_ok
private def d579 : DesubTree := (DL 0)
private theorem d579_ok : checkDesubTree certSigmaS10Tbl st_647 (A0.setS 0 3) d579 = true := rfl
private def d575_l3 : List DesubTree := d579 :: d575_l4
private theorem d575_l3_ok : checkDesubChildren certSigmaS10Tbl st_647 A0 0 T 3 d575_l3 = true := checkDesubChildren_cons_of d579_ok d575_l4_ok
private def d580 : DesubTree := (DL 0)
private theorem d580_ok : checkDesubTree certSigmaS10Tbl st_647 (A0.setS 0 2) d580 = true := rfl
private def d575_l2 : List DesubTree := d580 :: d575_l3
private theorem d575_l2_ok : checkDesubChildren certSigmaS10Tbl st_647 A0 0 T 2 d575_l2 = true := checkDesubChildren_cons_of d580_ok d575_l3_ok
private def d581 : DesubTree := (DL 0)
private theorem d581_ok : checkDesubTree certSigmaS10Tbl st_647 (A0.setS 0 1) d581 = true := rfl
private def d575_l1 : List DesubTree := d581 :: d575_l2
private theorem d575_l1_ok : checkDesubChildren certSigmaS10Tbl st_647 A0 0 T 1 d575_l1 = true := checkDesubChildren_cons_of d581_ok d575_l2_ok
private def d582 : DesubTree := (DL 0)
private theorem d582_ok : checkDesubTree certSigmaS10Tbl st_647 (A0.setS 0 0) d582 = true := rfl
private def d575_l0 : List DesubTree := d582 :: d575_l1
private theorem d575_l0_ok : checkDesubChildren certSigmaS10Tbl st_647 A0 0 T 0 d575_l0 = true := checkDesubChildren_cons_of d582_ok d575_l1_ok
private def d575 : DesubTree := BS 0 d575_l0
private theorem d575_ok : checkDesubTree certSigmaS10Tbl st_647 A0 d575 = true := checkDesubTree_branchS_of rfl d575_l0_ok
private theorem st_647_ok : ∃ st mv, certSigmaS10Tbl.get 647 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_647) (mv := MD d575) rfl (checkSigmaMove_desub_of rfl d575_ok)

private def st_648 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F]] [] [])] 7)
private def d583_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d583_tl_ok : checkDesubChildren certSigmaS10Tbl st_648 A0 0 F 3 d583_tl = true := rfl
private def d584_tl : List DesubTree := []
private theorem d584_tl_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 11 d584_tl = true := rfl
private def d585_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 10) 2 F 3 d585_tl = true := rfl
private def d586_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 742 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d586_tl_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 9 d586_tl = true := rfl
private def d587 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 738 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d587_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8) d587 = true := rfl
private def d586_l8 : List DesubTree := d587 :: d586_tl
private theorem d586_l8_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 8 d586_l8 = true := checkDesubChildren_cons_of d587_ok d586_tl_ok
private def d588 : DesubTree := (DL 0)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 7) d588 = true := rfl
private def d586_l7 : List DesubTree := d588 :: d586_l8
private theorem d586_l7_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 7 d586_l7 = true := checkDesubChildren_cons_of d588_ok d586_l8_ok
private def d589 : DesubTree := (DL 0)
private theorem d589_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 6) d589 = true := rfl
private def d586_l6 : List DesubTree := d589 :: d586_l7
private theorem d586_l6_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 6 d586_l6 = true := checkDesubChildren_cons_of d589_ok d586_l7_ok
private def d590 : DesubTree := (DL 0)
private theorem d590_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 5) d590 = true := rfl
private def d586_l5 : List DesubTree := d590 :: d586_l6
private theorem d586_l5_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 5 d586_l5 = true := checkDesubChildren_cons_of d590_ok d586_l6_ok
private def d591 : DesubTree := (DL 0)
private theorem d591_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 4) d591 = true := rfl
private def d586_l4 : List DesubTree := d591 :: d586_l5
private theorem d586_l4_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 4 d586_l4 = true := checkDesubChildren_cons_of d591_ok d586_l5_ok
private def d592 : DesubTree := (DL 0)
private theorem d592_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 3) d592 = true := rfl
private def d586_l3 : List DesubTree := d592 :: d586_l4
private theorem d586_l3_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 3 d586_l3 = true := checkDesubChildren_cons_of d592_ok d586_l4_ok
private def d593 : DesubTree := (DL 0)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 2) d593 = true := rfl
private def d586_l2 : List DesubTree := d593 :: d586_l3
private theorem d586_l2_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 2 d586_l2 = true := checkDesubChildren_cons_of d593_ok d586_l3_ok
private def d594 : DesubTree := (DL 0)
private theorem d594_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 1) d594 = true := rfl
private def d586_l1 : List DesubTree := d594 :: d586_l2
private theorem d586_l1_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 1 d586_l1 = true := checkDesubChildren_cons_of d594_ok d586_l2_ok
private def d595 : DesubTree := (DL 0)
private theorem d595_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 0) d595 = true := rfl
private def d586_l0 : List DesubTree := d595 :: d586_l1
private theorem d586_l0_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 0 d586_l0 = true := checkDesubChildren_cons_of d595_ok d586_l1_ok
private def d586 : DesubTree := BS 0 d586_l0
private theorem d586_ok : checkDesubTree certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 2) d586 = true := checkDesubTree_branchS_of rfl d586_l0_ok
private def d585_l2 : List DesubTree := d586 :: d585_tl
private theorem d585_l2_ok : checkDesubChildren certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 10) 2 F 2 d585_l2 = true := checkDesubChildren_cons_of d586_ok d585_tl_ok
private def d596 : DesubTree := (DG 6 1)
private theorem d596_ok : checkDesubTree certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 1) d596 = true := rfl
private def d585_l1 : List DesubTree := d596 :: d585_l2
private theorem d585_l1_ok : checkDesubChildren certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 10) 2 F 1 d585_l1 = true := checkDesubChildren_cons_of d596_ok d585_l2_ok
private def d597 : DesubTree := (DG 6 1)
private theorem d597_ok : checkDesubTree certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 10).setP 2 0) d597 = true := rfl
private def d585_l0 : List DesubTree := d597 :: d585_l1
private theorem d585_l0_ok : checkDesubChildren certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 10) 2 F 0 d585_l0 = true := checkDesubChildren_cons_of d597_ok d585_l1_ok
private def d585 : DesubTree := BP 2 d585_l0
private theorem d585_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 10) d585 = true := checkDesubTree_branchP_of rfl d585_l0_ok
private def d584_l10 : List DesubTree := d585 :: d584_tl
private theorem d584_l10_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 10 d584_l10 = true := checkDesubChildren_cons_of d585_ok d584_tl_ok
private def d598 : DesubTree := (DG 2 0)
private theorem d598_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 9) d598 = true := rfl
private def d584_l9 : List DesubTree := d598 :: d584_l10
private theorem d584_l9_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 9 d584_l9 = true := checkDesubChildren_cons_of d598_ok d584_l10_ok
private def d599_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d599_tl_ok : checkDesubChildren certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 8) 2 F 3 d599_tl = true := rfl
private def d600_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 741 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 743 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d600_tl_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 9 d600_tl = true := rfl
private def d601 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d601_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8) d601 = true := rfl
private def d600_l8 : List DesubTree := d601 :: d600_tl
private theorem d600_l8_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 8 d600_l8 = true := checkDesubChildren_cons_of d601_ok d600_tl_ok
private def d602 : DesubTree := (DL 0)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 7) d602 = true := rfl
private def d600_l7 : List DesubTree := d602 :: d600_l8
private theorem d600_l7_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 7 d600_l7 = true := checkDesubChildren_cons_of d602_ok d600_l8_ok
private def d603 : DesubTree := (DL 0)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 6) d603 = true := rfl
private def d600_l6 : List DesubTree := d603 :: d600_l7
private theorem d600_l6_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 6 d600_l6 = true := checkDesubChildren_cons_of d603_ok d600_l7_ok
private def d604 : DesubTree := (DL 0)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 5) d604 = true := rfl
private def d600_l5 : List DesubTree := d604 :: d600_l6
private theorem d600_l5_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 5 d600_l5 = true := checkDesubChildren_cons_of d604_ok d600_l6_ok
private def d605 : DesubTree := (DL 0)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 4) d605 = true := rfl
private def d600_l4 : List DesubTree := d605 :: d600_l5
private theorem d600_l4_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 4 d600_l4 = true := checkDesubChildren_cons_of d605_ok d600_l5_ok
private def d606 : DesubTree := (DL 0)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 3) d606 = true := rfl
private def d600_l3 : List DesubTree := d606 :: d600_l4
private theorem d600_l3_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 3 d600_l3 = true := checkDesubChildren_cons_of d606_ok d600_l4_ok
private def d607 : DesubTree := (DL 0)
private theorem d607_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 2) d607 = true := rfl
private def d600_l2 : List DesubTree := d607 :: d600_l3
private theorem d600_l2_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 2 d600_l2 = true := checkDesubChildren_cons_of d607_ok d600_l3_ok
private def d608 : DesubTree := (DL 0)
private theorem d608_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 1) d608 = true := rfl
private def d600_l1 : List DesubTree := d608 :: d600_l2
private theorem d600_l1_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 1 d600_l1 = true := checkDesubChildren_cons_of d608_ok d600_l2_ok
private def d609 : DesubTree := (DL 0)
private theorem d609_ok : checkDesubTree certSigmaS10Tbl st_648 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 0) d609 = true := rfl
private def d600_l0 : List DesubTree := d609 :: d600_l1
private theorem d600_l0_ok : checkDesubChildren certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 0 d600_l0 = true := checkDesubChildren_cons_of d609_ok d600_l1_ok
private def d600 : DesubTree := BS 0 d600_l0
private theorem d600_ok : checkDesubTree certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 2) d600 = true := checkDesubTree_branchS_of rfl d600_l0_ok
private def d599_l2 : List DesubTree := d600 :: d599_tl
private theorem d599_l2_ok : checkDesubChildren certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 8) 2 F 2 d599_l2 = true := checkDesubChildren_cons_of d600_ok d599_tl_ok
private def d610 : DesubTree := (DG 6 1)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 1) d610 = true := rfl
private def d599_l1 : List DesubTree := d610 :: d599_l2
private theorem d599_l1_ok : checkDesubChildren certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 8) 2 F 1 d599_l1 = true := checkDesubChildren_cons_of d610_ok d599_l2_ok
private def d611 : DesubTree := (DG 6 1)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl st_648 (((A0.setP 0 2).setS 1 8).setP 2 0) d611 = true := rfl
private def d599_l0 : List DesubTree := d611 :: d599_l1
private theorem d599_l0_ok : checkDesubChildren certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 8) 2 F 0 d599_l0 = true := checkDesubChildren_cons_of d611_ok d599_l1_ok
private def d599 : DesubTree := BP 2 d599_l0
private theorem d599_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 8) d599 = true := checkDesubTree_branchP_of rfl d599_l0_ok
private def d584_l8 : List DesubTree := d599 :: d584_l9
private theorem d584_l8_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 8 d584_l8 = true := checkDesubChildren_cons_of d599_ok d584_l9_ok
private def d612 : DesubTree := (DG 2 0)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 7) d612 = true := rfl
private def d584_l7 : List DesubTree := d612 :: d584_l8
private theorem d584_l7_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 7 d584_l7 = true := checkDesubChildren_cons_of d612_ok d584_l8_ok
private def d613 : DesubTree := (DG 2 0)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 6) d613 = true := rfl
private def d584_l6 : List DesubTree := d613 :: d584_l7
private theorem d584_l6_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 6 d584_l6 = true := checkDesubChildren_cons_of d613_ok d584_l7_ok
private def d614 : DesubTree := (DG 2 0)
private theorem d614_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 5) d614 = true := rfl
private def d584_l5 : List DesubTree := d614 :: d584_l6
private theorem d584_l5_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 5 d584_l5 = true := checkDesubChildren_cons_of d614_ok d584_l6_ok
private def d615 : DesubTree := (DG 2 0)
private theorem d615_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 4) d615 = true := rfl
private def d584_l4 : List DesubTree := d615 :: d584_l5
private theorem d584_l4_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 4 d584_l4 = true := checkDesubChildren_cons_of d615_ok d584_l5_ok
private def d616 : DesubTree := (DG 2 0)
private theorem d616_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 3) d616 = true := rfl
private def d584_l3 : List DesubTree := d616 :: d584_l4
private theorem d584_l3_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 3 d584_l3 = true := checkDesubChildren_cons_of d616_ok d584_l4_ok
private def d617 : DesubTree := (DG 2 0)
private theorem d617_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 2) d617 = true := rfl
private def d584_l2 : List DesubTree := d617 :: d584_l3
private theorem d584_l2_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 2 d584_l2 = true := checkDesubChildren_cons_of d617_ok d584_l3_ok
private def d618 : DesubTree := (DG 2 0)
private theorem d618_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 1) d618 = true := rfl
private def d584_l1 : List DesubTree := d618 :: d584_l2
private theorem d584_l1_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 1 d584_l1 = true := checkDesubChildren_cons_of d618_ok d584_l2_ok
private def d619 : DesubTree := (DG 2 0)
private theorem d619_ok : checkDesubTree certSigmaS10Tbl st_648 ((A0.setP 0 2).setS 1 0) d619 = true := rfl
private def d584_l0 : List DesubTree := d619 :: d584_l1
private theorem d584_l0_ok : checkDesubChildren certSigmaS10Tbl st_648 (A0.setP 0 2) 1 T 0 d584_l0 = true := checkDesubChildren_cons_of d619_ok d584_l1_ok
private def d584 : DesubTree := BS 1 d584_l0
private theorem d584_ok : checkDesubTree certSigmaS10Tbl st_648 (A0.setP 0 2) d584 = true := checkDesubTree_branchS_of rfl d584_l0_ok
private def d583_l2 : List DesubTree := d584 :: d583_tl
private theorem d583_l2_ok : checkDesubChildren certSigmaS10Tbl st_648 A0 0 F 2 d583_l2 = true := checkDesubChildren_cons_of d584_ok d583_tl_ok
private def d620 : DesubTree := (DR 0)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl st_648 (A0.setP 0 1) d620 = true := rfl
private def d583_l1 : List DesubTree := d620 :: d583_l2
private theorem d583_l1_ok : checkDesubChildren certSigmaS10Tbl st_648 A0 0 F 1 d583_l1 = true := checkDesubChildren_cons_of d620_ok d583_l2_ok
private def d621 : DesubTree := (DR 0)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl st_648 (A0.setP 0 0) d621 = true := rfl
private def d583_l0 : List DesubTree := d621 :: d583_l1
private theorem d583_l0_ok : checkDesubChildren certSigmaS10Tbl st_648 A0 0 F 0 d583_l0 = true := checkDesubChildren_cons_of d621_ok d583_l1_ok
private def d583 : DesubTree := BP 0 d583_l0
private theorem d583_ok : checkDesubTree certSigmaS10Tbl st_648 A0 d583 = true := checkDesubTree_branchP_of rfl d583_l0_ok
private theorem st_648_ok : ∃ st mv, certSigmaS10Tbl.get 648 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_648) (mv := MD d583) rfl (checkSigmaMove_desub_of rfl d583_ok)

private def st_649 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d622_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d622_tl_ok : checkDesubChildren certSigmaS10Tbl st_649 A0 0 F 3 d622_tl = true := rfl
private def d623_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 748 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d623_tl_ok : checkDesubChildren certSigmaS10Tbl st_649 (A0.setP 0 2) 1 T 9 d623_tl = true := rfl
private def d624 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 747 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d624_ok : checkDesubTree certSigmaS10Tbl st_649 ((A0.setP 0 2).setS 1 8) d624 = true := rfl
private def d623_l8 : List DesubTree := d624 :: d623_tl
private theorem d623_l8_ok : checkDesubChildren certSigmaS10Tbl st_649 (A0.setP 0 2) 1 T 8 d623_l8 = true := checkDesubChildren_cons_of d624_ok d623_tl_ok
private def d625 : DesubTree := (DG 3 0)
private theorem d625_ok : checkDesubTree certSigmaS10Tbl st_649 ((A0.setP 0 2).setS 1 7) d625 = true := rfl
private def d623_l7 : List DesubTree := d625 :: d623_l8
private theorem d623_l7_ok : checkDesubChildren certSigmaS10Tbl st_649 (A0.setP 0 2) 1 T 7 d623_l7 = true := checkDesubChildren_cons_of d625_ok d623_l8_ok
private def d626 : DesubTree := (DG 3 0)
private theorem d626_ok : checkDesubTree certSigmaS10Tbl st_649 ((A0.setP 0 2).setS 1 6) d626 = true := rfl
private def d623_l6 : List DesubTree := d626 :: d623_l7
private theorem d623_l6_ok : checkDesubChildren certSigmaS10Tbl st_649 (A0.setP 0 2) 1 T 6 d623_l6 = true := checkDesubChildren_cons_of d626_ok d623_l7_ok
private def d627 : DesubTree := (DG 3 0)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl st_649 ((A0.setP 0 2).setS 1 5) d627 = true := rfl
private def d623_l5 : List DesubTree := d627 :: d623_l6
private theorem d623_l5_ok : checkDesubChildren certSigmaS10Tbl st_649 (A0.setP 0 2) 1 T 5 d623_l5 = true := checkDesubChildren_cons_of d627_ok d623_l6_ok
private def d628 : DesubTree := (DG 3 0)
private theorem d628_ok : checkDesubTree certSigmaS10Tbl st_649 ((A0.setP 0 2).setS 1 4) d628 = true := rfl
private def d623_l4 : List DesubTree := d628 :: d623_l5
private theorem d623_l4_ok : checkDesubChildren certSigmaS10Tbl st_649 (A0.setP 0 2) 1 T 4 d623_l4 = true := checkDesubChildren_cons_of d628_ok d623_l5_ok
private def d629 : DesubTree := (DG 3 0)
private theorem d629_ok : checkDesubTree certSigmaS10Tbl st_649 ((A0.setP 0 2).setS 1 3) d629 = true := rfl
private def d623_l3 : List DesubTree := d629 :: d623_l4
private theorem d623_l3_ok : checkDesubChildren certSigmaS10Tbl st_649 (A0.setP 0 2) 1 T 3 d623_l3 = true := checkDesubChildren_cons_of d629_ok d623_l4_ok
private def d630 : DesubTree := (DG 3 0)
private theorem d630_ok : checkDesubTree certSigmaS10Tbl st_649 ((A0.setP 0 2).setS 1 2) d630 = true := rfl
private def d623_l2 : List DesubTree := d630 :: d623_l3
private theorem d623_l2_ok : checkDesubChildren certSigmaS10Tbl st_649 (A0.setP 0 2) 1 T 2 d623_l2 = true := checkDesubChildren_cons_of d630_ok d623_l3_ok
private def d631 : DesubTree := (DG 3 0)
private theorem d631_ok : checkDesubTree certSigmaS10Tbl st_649 ((A0.setP 0 2).setS 1 1) d631 = true := rfl
private def d623_l1 : List DesubTree := d631 :: d623_l2
private theorem d623_l1_ok : checkDesubChildren certSigmaS10Tbl st_649 (A0.setP 0 2) 1 T 1 d623_l1 = true := checkDesubChildren_cons_of d631_ok d623_l2_ok
private def d632 : DesubTree := (DG 3 0)
private theorem d632_ok : checkDesubTree certSigmaS10Tbl st_649 ((A0.setP 0 2).setS 1 0) d632 = true := rfl
private def d623_l0 : List DesubTree := d632 :: d623_l1
private theorem d623_l0_ok : checkDesubChildren certSigmaS10Tbl st_649 (A0.setP 0 2) 1 T 0 d623_l0 = true := checkDesubChildren_cons_of d632_ok d623_l1_ok
private def d623 : DesubTree := BS 1 d623_l0
private theorem d623_ok : checkDesubTree certSigmaS10Tbl st_649 (A0.setP 0 2) d623 = true := checkDesubTree_branchS_of rfl d623_l0_ok
private def d622_l2 : List DesubTree := d623 :: d622_tl
private theorem d622_l2_ok : checkDesubChildren certSigmaS10Tbl st_649 A0 0 F 2 d622_l2 = true := checkDesubChildren_cons_of d623_ok d622_tl_ok
private def d633 : DesubTree := (DR 0)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl st_649 (A0.setP 0 1) d633 = true := rfl
private def d622_l1 : List DesubTree := d633 :: d622_l2
private theorem d622_l1_ok : checkDesubChildren certSigmaS10Tbl st_649 A0 0 F 1 d622_l1 = true := checkDesubChildren_cons_of d633_ok d622_l2_ok
private def d634 : DesubTree := (DR 0)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl st_649 (A0.setP 0 0) d634 = true := rfl
private def d622_l0 : List DesubTree := d634 :: d622_l1
private theorem d622_l0_ok : checkDesubChildren certSigmaS10Tbl st_649 A0 0 F 0 d622_l0 = true := checkDesubChildren_cons_of d634_ok d622_l1_ok
private def d622 : DesubTree := BP 0 d622_l0
private theorem d622_ok : checkDesubTree certSigmaS10Tbl st_649 A0 d622 = true := checkDesubTree_branchP_of rfl d622_l0_ok
private theorem st_649_ok : ∃ st mv, certSigmaS10Tbl.get 649 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_649) (mv := MD d622) rfl (checkSigmaMove_desub_of rfl d622_ok)

private def st_650 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d635_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d635_tl_ok : checkDesubChildren certSigmaS10Tbl st_650 A0 0 F 3 d635_tl = true := rfl
private def d636_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 751 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 752 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d636_tl_ok : checkDesubChildren certSigmaS10Tbl st_650 (A0.setP 0 2) 0 T 9 d636_tl = true := rfl
private def d637 : DesubTree := (BP 1 [(DG 4 1),(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 749 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 750 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d637_ok : checkDesubTree certSigmaS10Tbl st_650 ((A0.setP 0 2).setS 0 8) d637 = true := rfl
private def d636_l8 : List DesubTree := d637 :: d636_tl
private theorem d636_l8_ok : checkDesubChildren certSigmaS10Tbl st_650 (A0.setP 0 2) 0 T 8 d636_l8 = true := checkDesubChildren_cons_of d637_ok d636_tl_ok
private def d638 : DesubTree := (DL 0)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl st_650 ((A0.setP 0 2).setS 0 7) d638 = true := rfl
private def d636_l7 : List DesubTree := d638 :: d636_l8
private theorem d636_l7_ok : checkDesubChildren certSigmaS10Tbl st_650 (A0.setP 0 2) 0 T 7 d636_l7 = true := checkDesubChildren_cons_of d638_ok d636_l8_ok
private def d639 : DesubTree := (DL 0)
private theorem d639_ok : checkDesubTree certSigmaS10Tbl st_650 ((A0.setP 0 2).setS 0 6) d639 = true := rfl
private def d636_l6 : List DesubTree := d639 :: d636_l7
private theorem d636_l6_ok : checkDesubChildren certSigmaS10Tbl st_650 (A0.setP 0 2) 0 T 6 d636_l6 = true := checkDesubChildren_cons_of d639_ok d636_l7_ok
private def d640 : DesubTree := (DL 0)
private theorem d640_ok : checkDesubTree certSigmaS10Tbl st_650 ((A0.setP 0 2).setS 0 5) d640 = true := rfl
private def d636_l5 : List DesubTree := d640 :: d636_l6
private theorem d636_l5_ok : checkDesubChildren certSigmaS10Tbl st_650 (A0.setP 0 2) 0 T 5 d636_l5 = true := checkDesubChildren_cons_of d640_ok d636_l6_ok
private def d641 : DesubTree := (DL 0)
private theorem d641_ok : checkDesubTree certSigmaS10Tbl st_650 ((A0.setP 0 2).setS 0 4) d641 = true := rfl
private def d636_l4 : List DesubTree := d641 :: d636_l5
private theorem d636_l4_ok : checkDesubChildren certSigmaS10Tbl st_650 (A0.setP 0 2) 0 T 4 d636_l4 = true := checkDesubChildren_cons_of d641_ok d636_l5_ok
private def d642 : DesubTree := (DL 0)
private theorem d642_ok : checkDesubTree certSigmaS10Tbl st_650 ((A0.setP 0 2).setS 0 3) d642 = true := rfl
private def d636_l3 : List DesubTree := d642 :: d636_l4
private theorem d636_l3_ok : checkDesubChildren certSigmaS10Tbl st_650 (A0.setP 0 2) 0 T 3 d636_l3 = true := checkDesubChildren_cons_of d642_ok d636_l4_ok
private def d643 : DesubTree := (DL 0)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl st_650 ((A0.setP 0 2).setS 0 2) d643 = true := rfl
private def d636_l2 : List DesubTree := d643 :: d636_l3
private theorem d636_l2_ok : checkDesubChildren certSigmaS10Tbl st_650 (A0.setP 0 2) 0 T 2 d636_l2 = true := checkDesubChildren_cons_of d643_ok d636_l3_ok
private def d644 : DesubTree := (DL 0)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl st_650 ((A0.setP 0 2).setS 0 1) d644 = true := rfl
private def d636_l1 : List DesubTree := d644 :: d636_l2
private theorem d636_l1_ok : checkDesubChildren certSigmaS10Tbl st_650 (A0.setP 0 2) 0 T 1 d636_l1 = true := checkDesubChildren_cons_of d644_ok d636_l2_ok
private def d645 : DesubTree := (DL 0)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl st_650 ((A0.setP 0 2).setS 0 0) d645 = true := rfl
private def d636_l0 : List DesubTree := d645 :: d636_l1
private theorem d636_l0_ok : checkDesubChildren certSigmaS10Tbl st_650 (A0.setP 0 2) 0 T 0 d636_l0 = true := checkDesubChildren_cons_of d645_ok d636_l1_ok
private def d636 : DesubTree := BS 0 d636_l0
private theorem d636_ok : checkDesubTree certSigmaS10Tbl st_650 (A0.setP 0 2) d636 = true := checkDesubTree_branchS_of rfl d636_l0_ok
private def d635_l2 : List DesubTree := d636 :: d635_tl
private theorem d635_l2_ok : checkDesubChildren certSigmaS10Tbl st_650 A0 0 F 2 d635_l2 = true := checkDesubChildren_cons_of d636_ok d635_tl_ok
private def d646 : DesubTree := (DR 0)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl st_650 (A0.setP 0 1) d646 = true := rfl
private def d635_l1 : List DesubTree := d646 :: d635_l2
private theorem d635_l1_ok : checkDesubChildren certSigmaS10Tbl st_650 A0 0 F 1 d635_l1 = true := checkDesubChildren_cons_of d646_ok d635_l2_ok
private def d647 : DesubTree := (DR 0)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl st_650 (A0.setP 0 0) d647 = true := rfl
private def d635_l0 : List DesubTree := d647 :: d635_l1
private theorem d635_l0_ok : checkDesubChildren certSigmaS10Tbl st_650 A0 0 F 0 d635_l0 = true := checkDesubChildren_cons_of d647_ok d635_l1_ok
private def d635 : DesubTree := BP 0 d635_l0
private theorem d635_ok : checkDesubTree certSigmaS10Tbl st_650 A0 d635 = true := checkDesubTree_branchP_of rfl d635_l0_ok
private theorem st_650_ok : ∃ st mv, certSigmaS10Tbl.get 650 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_650) (mv := MD d635) rfl (checkSigmaMove_desub_of rfl d635_ok)

private def st_651 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d648_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d648_tl_ok : checkDesubChildren certSigmaS10Tbl st_651 A0 0 F 3 d648_tl = true := rfl
private def d649_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 754 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 756 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d649_tl_ok : checkDesubChildren certSigmaS10Tbl st_651 (A0.setP 0 2) 1 T 9 d649_tl = true := rfl
private def d650 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 755 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d650_ok : checkDesubTree certSigmaS10Tbl st_651 ((A0.setP 0 2).setS 1 8) d650 = true := rfl
private def d649_l8 : List DesubTree := d650 :: d649_tl
private theorem d649_l8_ok : checkDesubChildren certSigmaS10Tbl st_651 (A0.setP 0 2) 1 T 8 d649_l8 = true := checkDesubChildren_cons_of d650_ok d649_tl_ok
private def d651 : DesubTree := (DG 3 0)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl st_651 ((A0.setP 0 2).setS 1 7) d651 = true := rfl
private def d649_l7 : List DesubTree := d651 :: d649_l8
private theorem d649_l7_ok : checkDesubChildren certSigmaS10Tbl st_651 (A0.setP 0 2) 1 T 7 d649_l7 = true := checkDesubChildren_cons_of d651_ok d649_l8_ok
private def d652 : DesubTree := (DG 3 0)
private theorem d652_ok : checkDesubTree certSigmaS10Tbl st_651 ((A0.setP 0 2).setS 1 6) d652 = true := rfl
private def d649_l6 : List DesubTree := d652 :: d649_l7
private theorem d649_l6_ok : checkDesubChildren certSigmaS10Tbl st_651 (A0.setP 0 2) 1 T 6 d649_l6 = true := checkDesubChildren_cons_of d652_ok d649_l7_ok
private def d653 : DesubTree := (DG 3 0)
private theorem d653_ok : checkDesubTree certSigmaS10Tbl st_651 ((A0.setP 0 2).setS 1 5) d653 = true := rfl
private def d649_l5 : List DesubTree := d653 :: d649_l6
private theorem d649_l5_ok : checkDesubChildren certSigmaS10Tbl st_651 (A0.setP 0 2) 1 T 5 d649_l5 = true := checkDesubChildren_cons_of d653_ok d649_l6_ok
private def d654 : DesubTree := (DG 3 0)
private theorem d654_ok : checkDesubTree certSigmaS10Tbl st_651 ((A0.setP 0 2).setS 1 4) d654 = true := rfl
private def d649_l4 : List DesubTree := d654 :: d649_l5
private theorem d649_l4_ok : checkDesubChildren certSigmaS10Tbl st_651 (A0.setP 0 2) 1 T 4 d649_l4 = true := checkDesubChildren_cons_of d654_ok d649_l5_ok
private def d655 : DesubTree := (DG 3 0)
private theorem d655_ok : checkDesubTree certSigmaS10Tbl st_651 ((A0.setP 0 2).setS 1 3) d655 = true := rfl
private def d649_l3 : List DesubTree := d655 :: d649_l4
private theorem d649_l3_ok : checkDesubChildren certSigmaS10Tbl st_651 (A0.setP 0 2) 1 T 3 d649_l3 = true := checkDesubChildren_cons_of d655_ok d649_l4_ok
private def d656 : DesubTree := (DG 3 0)
private theorem d656_ok : checkDesubTree certSigmaS10Tbl st_651 ((A0.setP 0 2).setS 1 2) d656 = true := rfl
private def d649_l2 : List DesubTree := d656 :: d649_l3
private theorem d649_l2_ok : checkDesubChildren certSigmaS10Tbl st_651 (A0.setP 0 2) 1 T 2 d649_l2 = true := checkDesubChildren_cons_of d656_ok d649_l3_ok
private def d657 : DesubTree := (DG 3 0)
private theorem d657_ok : checkDesubTree certSigmaS10Tbl st_651 ((A0.setP 0 2).setS 1 1) d657 = true := rfl
private def d649_l1 : List DesubTree := d657 :: d649_l2
private theorem d649_l1_ok : checkDesubChildren certSigmaS10Tbl st_651 (A0.setP 0 2) 1 T 1 d649_l1 = true := checkDesubChildren_cons_of d657_ok d649_l2_ok
private def d658 : DesubTree := (DG 3 0)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl st_651 ((A0.setP 0 2).setS 1 0) d658 = true := rfl
private def d649_l0 : List DesubTree := d658 :: d649_l1
private theorem d649_l0_ok : checkDesubChildren certSigmaS10Tbl st_651 (A0.setP 0 2) 1 T 0 d649_l0 = true := checkDesubChildren_cons_of d658_ok d649_l1_ok
private def d649 : DesubTree := BS 1 d649_l0
private theorem d649_ok : checkDesubTree certSigmaS10Tbl st_651 (A0.setP 0 2) d649 = true := checkDesubTree_branchS_of rfl d649_l0_ok
private def d648_l2 : List DesubTree := d649 :: d648_tl
private theorem d648_l2_ok : checkDesubChildren certSigmaS10Tbl st_651 A0 0 F 2 d648_l2 = true := checkDesubChildren_cons_of d649_ok d648_tl_ok
private def d659 : DesubTree := (DR 0)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl st_651 (A0.setP 0 1) d659 = true := rfl
private def d648_l1 : List DesubTree := d659 :: d648_l2
private theorem d648_l1_ok : checkDesubChildren certSigmaS10Tbl st_651 A0 0 F 1 d648_l1 = true := checkDesubChildren_cons_of d659_ok d648_l2_ok
private def d660 : DesubTree := (DR 0)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl st_651 (A0.setP 0 0) d660 = true := rfl
private def d648_l0 : List DesubTree := d660 :: d648_l1
private theorem d648_l0_ok : checkDesubChildren certSigmaS10Tbl st_651 A0 0 F 0 d648_l0 = true := checkDesubChildren_cons_of d660_ok d648_l1_ok
private def d648 : DesubTree := BP 0 d648_l0
private theorem d648_ok : checkDesubTree certSigmaS10Tbl st_651 A0 d648 = true := checkDesubTree_branchP_of rfl d648_l0_ok
private theorem st_651_ok : ∃ st mv, certSigmaS10Tbl.get 651 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_651) (mv := MD d648) rfl (checkSigmaMove_desub_of rfl d648_ok)

private def st_652 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] [])] 7)
private def d661_tl : List DesubTree := []
private theorem d661_tl_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 11 d661_tl = true := rfl
private def d662_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d662_tl_ok : checkDesubChildren certSigmaS10Tbl st_652 (A0.setS 0 10) 1 F 3 d662_tl = true := rfl
private def d663_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DL 7),(DG 6 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DN (SW 757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d663_tl_ok : checkDesubChildren certSigmaS10Tbl st_652 ((A0.setS 0 10).setP 1 2) 2 T 0 d663_tl = true := rfl
private def d663 : DesubTree := BS 2 d663_tl
private theorem d663_ok : checkDesubTree certSigmaS10Tbl st_652 ((A0.setS 0 10).setP 1 2) d663 = true := checkDesubTree_branchS_of rfl d663_tl_ok
private def d662_l2 : List DesubTree := d663 :: d662_tl
private theorem d662_l2_ok : checkDesubChildren certSigmaS10Tbl st_652 (A0.setS 0 10) 1 F 2 d662_l2 = true := checkDesubChildren_cons_of d663_ok d662_tl_ok
private def d664 : DesubTree := (DG 2 1)
private theorem d664_ok : checkDesubTree certSigmaS10Tbl st_652 ((A0.setS 0 10).setP 1 1) d664 = true := rfl
private def d662_l1 : List DesubTree := d664 :: d662_l2
private theorem d662_l1_ok : checkDesubChildren certSigmaS10Tbl st_652 (A0.setS 0 10) 1 F 1 d662_l1 = true := checkDesubChildren_cons_of d664_ok d662_l2_ok
private def d665 : DesubTree := (DG 2 1)
private theorem d665_ok : checkDesubTree certSigmaS10Tbl st_652 ((A0.setS 0 10).setP 1 0) d665 = true := rfl
private def d662_l0 : List DesubTree := d665 :: d662_l1
private theorem d662_l0_ok : checkDesubChildren certSigmaS10Tbl st_652 (A0.setS 0 10) 1 F 0 d662_l0 = true := checkDesubChildren_cons_of d665_ok d662_l1_ok
private def d662 : DesubTree := BP 1 d662_l0
private theorem d662_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 10) d662 = true := checkDesubTree_branchP_of rfl d662_l0_ok
private def d661_l10 : List DesubTree := d662 :: d661_tl
private theorem d661_l10_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 10 d661_l10 = true := checkDesubChildren_cons_of d662_ok d661_tl_ok
private def d666 : DesubTree := (DL 0)
private theorem d666_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 9) d666 = true := rfl
private def d661_l9 : List DesubTree := d666 :: d661_l10
private theorem d661_l9_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 9 d661_l9 = true := checkDesubChildren_cons_of d666_ok d661_l10_ok
private def d667 : DesubTree := (DL 0)
private theorem d667_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 8) d667 = true := rfl
private def d661_l8 : List DesubTree := d667 :: d661_l9
private theorem d661_l8_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 8 d661_l8 = true := checkDesubChildren_cons_of d667_ok d661_l9_ok
private def d668 : DesubTree := (DL 0)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 7) d668 = true := rfl
private def d661_l7 : List DesubTree := d668 :: d661_l8
private theorem d661_l7_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 7 d661_l7 = true := checkDesubChildren_cons_of d668_ok d661_l8_ok
private def d669 : DesubTree := (DL 0)
private theorem d669_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 6) d669 = true := rfl
private def d661_l6 : List DesubTree := d669 :: d661_l7
private theorem d661_l6_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 6 d661_l6 = true := checkDesubChildren_cons_of d669_ok d661_l7_ok
private def d670 : DesubTree := (DL 0)
private theorem d670_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 5) d670 = true := rfl
private def d661_l5 : List DesubTree := d670 :: d661_l6
private theorem d661_l5_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 5 d661_l5 = true := checkDesubChildren_cons_of d670_ok d661_l6_ok
private def d671 : DesubTree := (DL 0)
private theorem d671_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 4) d671 = true := rfl
private def d661_l4 : List DesubTree := d671 :: d661_l5
private theorem d661_l4_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 4 d661_l4 = true := checkDesubChildren_cons_of d671_ok d661_l5_ok
private def d672 : DesubTree := (DL 0)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 3) d672 = true := rfl
private def d661_l3 : List DesubTree := d672 :: d661_l4
private theorem d661_l3_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 3 d661_l3 = true := checkDesubChildren_cons_of d672_ok d661_l4_ok
private def d673 : DesubTree := (DL 0)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 2) d673 = true := rfl
private def d661_l2 : List DesubTree := d673 :: d661_l3
private theorem d661_l2_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 2 d661_l2 = true := checkDesubChildren_cons_of d673_ok d661_l3_ok
private def d674 : DesubTree := (DL 0)
private theorem d674_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 1) d674 = true := rfl
private def d661_l1 : List DesubTree := d674 :: d661_l2
private theorem d661_l1_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 1 d661_l1 = true := checkDesubChildren_cons_of d674_ok d661_l2_ok
private def d675 : DesubTree := (DL 0)
private theorem d675_ok : checkDesubTree certSigmaS10Tbl st_652 (A0.setS 0 0) d675 = true := rfl
private def d661_l0 : List DesubTree := d675 :: d661_l1
private theorem d661_l0_ok : checkDesubChildren certSigmaS10Tbl st_652 A0 0 T 0 d661_l0 = true := checkDesubChildren_cons_of d675_ok d661_l1_ok
private def d661 : DesubTree := BS 0 d661_l0
private theorem d661_ok : checkDesubTree certSigmaS10Tbl st_652 A0 d661 = true := checkDesubTree_branchS_of rfl d661_l0_ok
private theorem st_652_ok : ∃ st mv, certSigmaS10Tbl.get 652 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_652) (mv := MD d661) rfl (checkSigmaMove_desub_of rfl d661_ok)

private def st_653 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d676_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DN (SW 758 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d676_tl_ok : checkDesubChildren certSigmaS10Tbl st_653 A0 0 T 0 d676_tl = true := rfl
private def d676 : DesubTree := BS 0 d676_tl
private theorem d676_ok : checkDesubTree certSigmaS10Tbl st_653 A0 d676 = true := checkDesubTree_branchS_of rfl d676_tl_ok
private theorem st_653_ok : ∃ st mv, certSigmaS10Tbl.get 653 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_653) (mv := MD d676) rfl (checkSigmaMove_desub_of rfl d676_ok)

private def st_654 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d677_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DN (SW 759 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d677_tl_ok : checkDesubChildren certSigmaS10Tbl st_654 A0 0 T 0 d677_tl = true := rfl
private def d677 : DesubTree := BS 0 d677_tl
private theorem d677_ok : checkDesubTree certSigmaS10Tbl st_654 A0 d677 = true := checkDesubTree_branchS_of rfl d677_tl_ok
private theorem st_654_ok : ∃ st mv, certSigmaS10Tbl.get 654 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_654) (mv := MD d677) rfl (checkSigmaMove_desub_of rfl d677_ok)

private def st_655 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d678_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DN (SW 760 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d678_tl_ok : checkDesubChildren certSigmaS10Tbl st_655 A0 0 T 0 d678_tl = true := rfl
private def d678 : DesubTree := BS 0 d678_tl
private theorem d678_ok : checkDesubTree certSigmaS10Tbl st_655 A0 d678 = true := checkDesubTree_branchS_of rfl d678_tl_ok
private theorem st_655_ok : ∃ st mv, certSigmaS10Tbl.get 655 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_655) (mv := MD d678) rfl (checkSigmaMove_desub_of rfl d678_ok)

private def st_656 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [0,0] [[T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F] [T,T,F,F,T,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F]] [] [])] 7)
private def d679_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d679_tl_ok : checkDesubChildren certSigmaS10Tbl st_656 A0 0 F 5 d679_tl = true := rfl
private def d680_tl : List DesubTree := [(DG 2 0)]
private theorem d680_tl_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 10 d680_tl = true := rfl
private def d681_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d681_tl_ok : checkDesubChildren certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 9) 2 F 0 d681_tl = true := rfl
private def d681 : DesubTree := BP 2 d681_tl
private theorem d681_ok : checkDesubTree certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 9) d681 = true := checkDesubTree_branchP_of rfl d681_tl_ok
private def d680_l9 : List DesubTree := d681 :: d680_tl
private theorem d680_l9_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 9 d680_l9 = true := checkDesubChildren_cons_of d681_ok d680_tl_ok
private def d682 : DesubTree := (DG 2 0)
private theorem d682_ok : checkDesubTree certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 8) d682 = true := rfl
private def d680_l8 : List DesubTree := d682 :: d680_l9
private theorem d680_l8_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 8 d680_l8 = true := checkDesubChildren_cons_of d682_ok d680_l9_ok
private def d683 : DesubTree := (DG 2 0)
private theorem d683_ok : checkDesubTree certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 7) d683 = true := rfl
private def d680_l7 : List DesubTree := d683 :: d680_l8
private theorem d680_l7_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 7 d680_l7 = true := checkDesubChildren_cons_of d683_ok d680_l8_ok
private def d684 : DesubTree := (DG 2 0)
private theorem d684_ok : checkDesubTree certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 6) d684 = true := rfl
private def d680_l6 : List DesubTree := d684 :: d680_l7
private theorem d680_l6_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 6 d680_l6 = true := checkDesubChildren_cons_of d684_ok d680_l7_ok
private def d685 : DesubTree := (DG 2 0)
private theorem d685_ok : checkDesubTree certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 5) d685 = true := rfl
private def d680_l5 : List DesubTree := d685 :: d680_l6
private theorem d680_l5_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 5 d680_l5 = true := checkDesubChildren_cons_of d685_ok d680_l6_ok
private def d686 : DesubTree := (DG 2 0)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 4) d686 = true := rfl
private def d680_l4 : List DesubTree := d686 :: d680_l5
private theorem d680_l4_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 4 d680_l4 = true := checkDesubChildren_cons_of d686_ok d680_l5_ok
private def d687 : DesubTree := (DG 2 0)
private theorem d687_ok : checkDesubTree certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 3) d687 = true := rfl
private def d680_l3 : List DesubTree := d687 :: d680_l4
private theorem d680_l3_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 3 d680_l3 = true := checkDesubChildren_cons_of d687_ok d680_l4_ok
private def d688 : DesubTree := (DG 2 0)
private theorem d688_ok : checkDesubTree certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 2) d688 = true := rfl
private def d680_l2 : List DesubTree := d688 :: d680_l3
private theorem d680_l2_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 2 d680_l2 = true := checkDesubChildren_cons_of d688_ok d680_l3_ok
private def d689 : DesubTree := (DG 2 0)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 1) d689 = true := rfl
private def d680_l1 : List DesubTree := d689 :: d680_l2
private theorem d680_l1_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 1 d680_l1 = true := checkDesubChildren_cons_of d689_ok d680_l2_ok
private def d690 : DesubTree := (DG 2 0)
private theorem d690_ok : checkDesubTree certSigmaS10Tbl st_656 ((A0.setP 0 4).setS 1 0) d690 = true := rfl
private def d680_l0 : List DesubTree := d690 :: d680_l1
private theorem d680_l0_ok : checkDesubChildren certSigmaS10Tbl st_656 (A0.setP 0 4) 1 T 0 d680_l0 = true := checkDesubChildren_cons_of d690_ok d680_l1_ok
private def d680 : DesubTree := BS 1 d680_l0
private theorem d680_ok : checkDesubTree certSigmaS10Tbl st_656 (A0.setP 0 4) d680 = true := checkDesubTree_branchS_of rfl d680_l0_ok
private def d679_l4 : List DesubTree := d680 :: d679_tl
private theorem d679_l4_ok : checkDesubChildren certSigmaS10Tbl st_656 A0 0 F 4 d679_l4 = true := checkDesubChildren_cons_of d680_ok d679_tl_ok
private def d691 : DesubTree := (DR 0)
private theorem d691_ok : checkDesubTree certSigmaS10Tbl st_656 (A0.setP 0 3) d691 = true := rfl
private def d679_l3 : List DesubTree := d691 :: d679_l4
private theorem d679_l3_ok : checkDesubChildren certSigmaS10Tbl st_656 A0 0 F 3 d679_l3 = true := checkDesubChildren_cons_of d691_ok d679_l4_ok
private def d692 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)])
private theorem d692_ok : checkDesubTree certSigmaS10Tbl st_656 (A0.setP 0 2) d692 = true := rfl
private def d679_l2 : List DesubTree := d692 :: d679_l3
private theorem d679_l2_ok : checkDesubChildren certSigmaS10Tbl st_656 A0 0 F 2 d679_l2 = true := checkDesubChildren_cons_of d692_ok d679_l3_ok
private def d693 : DesubTree := (DR 0)
private theorem d693_ok : checkDesubTree certSigmaS10Tbl st_656 (A0.setP 0 1) d693 = true := rfl
private def d679_l1 : List DesubTree := d693 :: d679_l2
private theorem d679_l1_ok : checkDesubChildren certSigmaS10Tbl st_656 A0 0 F 1 d679_l1 = true := checkDesubChildren_cons_of d693_ok d679_l2_ok
private def d694 : DesubTree := (DR 0)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl st_656 (A0.setP 0 0) d694 = true := rfl
private def d679_l0 : List DesubTree := d694 :: d679_l1
private theorem d679_l0_ok : checkDesubChildren certSigmaS10Tbl st_656 A0 0 F 0 d679_l0 = true := checkDesubChildren_cons_of d694_ok d679_l1_ok
private def d679 : DesubTree := BP 0 d679_l0
private theorem d679_ok : checkDesubTree certSigmaS10Tbl st_656 A0 d679 = true := checkDesubTree_branchP_of rfl d679_l0_ok
private theorem st_656_ok : ∃ st mv, certSigmaS10Tbl.get 656 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_656) (mv := MD d679) rfl (checkSigmaMove_desub_of rfl d679_ok)

private def st_657 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F]] [] [])] 7)
private def d695_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d695_tl_ok : checkDesubChildren certSigmaS10Tbl st_657 A0 0 F 3 d695_tl = true := rfl
private def d696_tl : List DesubTree := []
private theorem d696_tl_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 11 d696_tl = true := rfl
private def d697_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d697_tl_ok : checkDesubChildren certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 10) 2 F 3 d697_tl = true := rfl
private def d698_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 766 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d698_tl_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 9 d698_tl = true := rfl
private def d699 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 762 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d699_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 8) d699 = true := rfl
private def d698_l8 : List DesubTree := d699 :: d698_tl
private theorem d698_l8_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 8 d698_l8 = true := checkDesubChildren_cons_of d699_ok d698_tl_ok
private def d700 : DesubTree := (DL 0)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 7) d700 = true := rfl
private def d698_l7 : List DesubTree := d700 :: d698_l8
private theorem d698_l7_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 7 d698_l7 = true := checkDesubChildren_cons_of d700_ok d698_l8_ok
private def d701 : DesubTree := (DL 0)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 6) d701 = true := rfl
private def d698_l6 : List DesubTree := d701 :: d698_l7
private theorem d698_l6_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 6 d698_l6 = true := checkDesubChildren_cons_of d701_ok d698_l7_ok
private def d702 : DesubTree := (DL 0)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 5) d702 = true := rfl
private def d698_l5 : List DesubTree := d702 :: d698_l6
private theorem d698_l5_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 5 d698_l5 = true := checkDesubChildren_cons_of d702_ok d698_l6_ok
private def d703 : DesubTree := (DL 0)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 4) d703 = true := rfl
private def d698_l4 : List DesubTree := d703 :: d698_l5
private theorem d698_l4_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 4 d698_l4 = true := checkDesubChildren_cons_of d703_ok d698_l5_ok
private def d704 : DesubTree := (DL 0)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 3) d704 = true := rfl
private def d698_l3 : List DesubTree := d704 :: d698_l4
private theorem d698_l3_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 3 d698_l3 = true := checkDesubChildren_cons_of d704_ok d698_l4_ok
private def d705 : DesubTree := (DL 0)
private theorem d705_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 2) d705 = true := rfl
private def d698_l2 : List DesubTree := d705 :: d698_l3
private theorem d698_l2_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 2 d698_l2 = true := checkDesubChildren_cons_of d705_ok d698_l3_ok
private def d706 : DesubTree := (DL 0)
private theorem d706_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 1) d706 = true := rfl
private def d698_l1 : List DesubTree := d706 :: d698_l2
private theorem d698_l1_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 1 d698_l1 = true := checkDesubChildren_cons_of d706_ok d698_l2_ok
private def d707 : DesubTree := (DL 0)
private theorem d707_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 10).setP 2 2).setS 0 0) d707 = true := rfl
private def d698_l0 : List DesubTree := d707 :: d698_l1
private theorem d698_l0_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) 0 T 0 d698_l0 = true := checkDesubChildren_cons_of d707_ok d698_l1_ok
private def d698 : DesubTree := BS 0 d698_l0
private theorem d698_ok : checkDesubTree certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 2) d698 = true := checkDesubTree_branchS_of rfl d698_l0_ok
private def d697_l2 : List DesubTree := d698 :: d697_tl
private theorem d697_l2_ok : checkDesubChildren certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 10) 2 F 2 d697_l2 = true := checkDesubChildren_cons_of d698_ok d697_tl_ok
private def d708 : DesubTree := (DG 6 1)
private theorem d708_ok : checkDesubTree certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 1) d708 = true := rfl
private def d697_l1 : List DesubTree := d708 :: d697_l2
private theorem d697_l1_ok : checkDesubChildren certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 10) 2 F 1 d697_l1 = true := checkDesubChildren_cons_of d708_ok d697_l2_ok
private def d709 : DesubTree := (DG 6 1)
private theorem d709_ok : checkDesubTree certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 10).setP 2 0) d709 = true := rfl
private def d697_l0 : List DesubTree := d709 :: d697_l1
private theorem d697_l0_ok : checkDesubChildren certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 10) 2 F 0 d697_l0 = true := checkDesubChildren_cons_of d709_ok d697_l1_ok
private def d697 : DesubTree := BP 2 d697_l0
private theorem d697_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 10) d697 = true := checkDesubTree_branchP_of rfl d697_l0_ok
private def d696_l10 : List DesubTree := d697 :: d696_tl
private theorem d696_l10_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 10 d696_l10 = true := checkDesubChildren_cons_of d697_ok d696_tl_ok
private def d710 : DesubTree := (DG 2 0)
private theorem d710_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 9) d710 = true := rfl
private def d696_l9 : List DesubTree := d710 :: d696_l10
private theorem d696_l9_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 9 d696_l9 = true := checkDesubChildren_cons_of d710_ok d696_l10_ok
private def d711_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d711_tl_ok : checkDesubChildren certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 8) 2 F 3 d711_tl = true := rfl
private def d712_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 765 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 767 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d712_tl_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 9 d712_tl = true := rfl
private def d713 : DesubTree := (BP 1 [(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d713_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 8) d713 = true := rfl
private def d712_l8 : List DesubTree := d713 :: d712_tl
private theorem d712_l8_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 8 d712_l8 = true := checkDesubChildren_cons_of d713_ok d712_tl_ok
private def d714 : DesubTree := (DL 0)
private theorem d714_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 7) d714 = true := rfl
private def d712_l7 : List DesubTree := d714 :: d712_l8
private theorem d712_l7_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 7 d712_l7 = true := checkDesubChildren_cons_of d714_ok d712_l8_ok
private def d715 : DesubTree := (DL 0)
private theorem d715_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 6) d715 = true := rfl
private def d712_l6 : List DesubTree := d715 :: d712_l7
private theorem d712_l6_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 6 d712_l6 = true := checkDesubChildren_cons_of d715_ok d712_l7_ok
private def d716 : DesubTree := (DL 0)
private theorem d716_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 5) d716 = true := rfl
private def d712_l5 : List DesubTree := d716 :: d712_l6
private theorem d712_l5_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 5 d712_l5 = true := checkDesubChildren_cons_of d716_ok d712_l6_ok
private def d717 : DesubTree := (DL 0)
private theorem d717_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 4) d717 = true := rfl
private def d712_l4 : List DesubTree := d717 :: d712_l5
private theorem d712_l4_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 4 d712_l4 = true := checkDesubChildren_cons_of d717_ok d712_l5_ok
private def d718 : DesubTree := (DL 0)
private theorem d718_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 3) d718 = true := rfl
private def d712_l3 : List DesubTree := d718 :: d712_l4
private theorem d712_l3_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 3 d712_l3 = true := checkDesubChildren_cons_of d718_ok d712_l4_ok
private def d719 : DesubTree := (DL 0)
private theorem d719_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 2) d719 = true := rfl
private def d712_l2 : List DesubTree := d719 :: d712_l3
private theorem d712_l2_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 2 d712_l2 = true := checkDesubChildren_cons_of d719_ok d712_l3_ok
private def d720 : DesubTree := (DL 0)
private theorem d720_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 1) d720 = true := rfl
private def d712_l1 : List DesubTree := d720 :: d712_l2
private theorem d712_l1_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 1 d712_l1 = true := checkDesubChildren_cons_of d720_ok d712_l2_ok
private def d721 : DesubTree := (DL 0)
private theorem d721_ok : checkDesubTree certSigmaS10Tbl st_657 ((((A0.setP 0 2).setS 1 8).setP 2 2).setS 0 0) d721 = true := rfl
private def d712_l0 : List DesubTree := d721 :: d712_l1
private theorem d712_l0_ok : checkDesubChildren certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) 0 T 0 d712_l0 = true := checkDesubChildren_cons_of d721_ok d712_l1_ok
private def d712 : DesubTree := BS 0 d712_l0
private theorem d712_ok : checkDesubTree certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 2) d712 = true := checkDesubTree_branchS_of rfl d712_l0_ok
private def d711_l2 : List DesubTree := d712 :: d711_tl
private theorem d711_l2_ok : checkDesubChildren certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 8) 2 F 2 d711_l2 = true := checkDesubChildren_cons_of d712_ok d711_tl_ok
private def d722 : DesubTree := (DG 6 1)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 1) d722 = true := rfl
private def d711_l1 : List DesubTree := d722 :: d711_l2
private theorem d711_l1_ok : checkDesubChildren certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 8) 2 F 1 d711_l1 = true := checkDesubChildren_cons_of d722_ok d711_l2_ok
private def d723 : DesubTree := (DG 6 1)
private theorem d723_ok : checkDesubTree certSigmaS10Tbl st_657 (((A0.setP 0 2).setS 1 8).setP 2 0) d723 = true := rfl
private def d711_l0 : List DesubTree := d723 :: d711_l1
private theorem d711_l0_ok : checkDesubChildren certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 8) 2 F 0 d711_l0 = true := checkDesubChildren_cons_of d723_ok d711_l1_ok
private def d711 : DesubTree := BP 2 d711_l0
private theorem d711_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 8) d711 = true := checkDesubTree_branchP_of rfl d711_l0_ok
private def d696_l8 : List DesubTree := d711 :: d696_l9
private theorem d696_l8_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 8 d696_l8 = true := checkDesubChildren_cons_of d711_ok d696_l9_ok
private def d724 : DesubTree := (DG 2 0)
private theorem d724_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 7) d724 = true := rfl
private def d696_l7 : List DesubTree := d724 :: d696_l8
private theorem d696_l7_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 7 d696_l7 = true := checkDesubChildren_cons_of d724_ok d696_l8_ok
private def d725 : DesubTree := (DG 2 0)
private theorem d725_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 6) d725 = true := rfl
private def d696_l6 : List DesubTree := d725 :: d696_l7
private theorem d696_l6_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 6 d696_l6 = true := checkDesubChildren_cons_of d725_ok d696_l7_ok
private def d726 : DesubTree := (DG 2 0)
private theorem d726_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 5) d726 = true := rfl
private def d696_l5 : List DesubTree := d726 :: d696_l6
private theorem d696_l5_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 5 d696_l5 = true := checkDesubChildren_cons_of d726_ok d696_l6_ok
private def d727 : DesubTree := (DG 2 0)
private theorem d727_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 4) d727 = true := rfl
private def d696_l4 : List DesubTree := d727 :: d696_l5
private theorem d696_l4_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 4 d696_l4 = true := checkDesubChildren_cons_of d727_ok d696_l5_ok
private def d728 : DesubTree := (DG 2 0)
private theorem d728_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 3) d728 = true := rfl
private def d696_l3 : List DesubTree := d728 :: d696_l4
private theorem d696_l3_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 3 d696_l3 = true := checkDesubChildren_cons_of d728_ok d696_l4_ok
private def d729 : DesubTree := (DG 2 0)
private theorem d729_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 2) d729 = true := rfl
private def d696_l2 : List DesubTree := d729 :: d696_l3
private theorem d696_l2_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 2 d696_l2 = true := checkDesubChildren_cons_of d729_ok d696_l3_ok
private def d730 : DesubTree := (DG 2 0)
private theorem d730_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 1) d730 = true := rfl
private def d696_l1 : List DesubTree := d730 :: d696_l2
private theorem d696_l1_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 1 d696_l1 = true := checkDesubChildren_cons_of d730_ok d696_l2_ok
private def d731 : DesubTree := (DG 2 0)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl st_657 ((A0.setP 0 2).setS 1 0) d731 = true := rfl
private def d696_l0 : List DesubTree := d731 :: d696_l1
private theorem d696_l0_ok : checkDesubChildren certSigmaS10Tbl st_657 (A0.setP 0 2) 1 T 0 d696_l0 = true := checkDesubChildren_cons_of d731_ok d696_l1_ok
private def d696 : DesubTree := BS 1 d696_l0
private theorem d696_ok : checkDesubTree certSigmaS10Tbl st_657 (A0.setP 0 2) d696 = true := checkDesubTree_branchS_of rfl d696_l0_ok
private def d695_l2 : List DesubTree := d696 :: d695_tl
private theorem d695_l2_ok : checkDesubChildren certSigmaS10Tbl st_657 A0 0 F 2 d695_l2 = true := checkDesubChildren_cons_of d696_ok d695_tl_ok
private def d732 : DesubTree := (DR 0)
private theorem d732_ok : checkDesubTree certSigmaS10Tbl st_657 (A0.setP 0 1) d732 = true := rfl
private def d695_l1 : List DesubTree := d732 :: d695_l2
private theorem d695_l1_ok : checkDesubChildren certSigmaS10Tbl st_657 A0 0 F 1 d695_l1 = true := checkDesubChildren_cons_of d732_ok d695_l2_ok
private def d733 : DesubTree := (DR 0)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl st_657 (A0.setP 0 0) d733 = true := rfl
private def d695_l0 : List DesubTree := d733 :: d695_l1
private theorem d695_l0_ok : checkDesubChildren certSigmaS10Tbl st_657 A0 0 F 0 d695_l0 = true := checkDesubChildren_cons_of d733_ok d695_l1_ok
private def d695 : DesubTree := BP 0 d695_l0
private theorem d695_ok : checkDesubTree certSigmaS10Tbl st_657 A0 d695 = true := checkDesubTree_branchP_of rfl d695_l0_ok
private theorem st_657_ok : ∃ st mv, certSigmaS10Tbl.get 657 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_657) (mv := MD d695) rfl (checkSigmaMove_desub_of rfl d695_ok)

private def st_658 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d734_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d734_tl_ok : checkDesubChildren certSigmaS10Tbl st_658 A0 0 F 3 d734_tl = true := rfl
private def d735_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 770 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 772 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d735_tl_ok : checkDesubChildren certSigmaS10Tbl st_658 (A0.setP 0 2) 1 T 9 d735_tl = true := rfl
private def d736 : DesubTree := (BP 1 [(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 769 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 771 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d736_ok : checkDesubTree certSigmaS10Tbl st_658 ((A0.setP 0 2).setS 1 8) d736 = true := rfl
private def d735_l8 : List DesubTree := d736 :: d735_tl
private theorem d735_l8_ok : checkDesubChildren certSigmaS10Tbl st_658 (A0.setP 0 2) 1 T 8 d735_l8 = true := checkDesubChildren_cons_of d736_ok d735_tl_ok
private def d737 : DesubTree := (DG 3 0)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl st_658 ((A0.setP 0 2).setS 1 7) d737 = true := rfl
private def d735_l7 : List DesubTree := d737 :: d735_l8
private theorem d735_l7_ok : checkDesubChildren certSigmaS10Tbl st_658 (A0.setP 0 2) 1 T 7 d735_l7 = true := checkDesubChildren_cons_of d737_ok d735_l8_ok
private def d738 : DesubTree := (DG 3 0)
private theorem d738_ok : checkDesubTree certSigmaS10Tbl st_658 ((A0.setP 0 2).setS 1 6) d738 = true := rfl
private def d735_l6 : List DesubTree := d738 :: d735_l7
private theorem d735_l6_ok : checkDesubChildren certSigmaS10Tbl st_658 (A0.setP 0 2) 1 T 6 d735_l6 = true := checkDesubChildren_cons_of d738_ok d735_l7_ok
private def d739 : DesubTree := (DG 3 0)
private theorem d739_ok : checkDesubTree certSigmaS10Tbl st_658 ((A0.setP 0 2).setS 1 5) d739 = true := rfl
private def d735_l5 : List DesubTree := d739 :: d735_l6
private theorem d735_l5_ok : checkDesubChildren certSigmaS10Tbl st_658 (A0.setP 0 2) 1 T 5 d735_l5 = true := checkDesubChildren_cons_of d739_ok d735_l6_ok
private def d740 : DesubTree := (DG 3 0)
private theorem d740_ok : checkDesubTree certSigmaS10Tbl st_658 ((A0.setP 0 2).setS 1 4) d740 = true := rfl
private def d735_l4 : List DesubTree := d740 :: d735_l5
private theorem d735_l4_ok : checkDesubChildren certSigmaS10Tbl st_658 (A0.setP 0 2) 1 T 4 d735_l4 = true := checkDesubChildren_cons_of d740_ok d735_l5_ok
private def d741 : DesubTree := (DG 3 0)
private theorem d741_ok : checkDesubTree certSigmaS10Tbl st_658 ((A0.setP 0 2).setS 1 3) d741 = true := rfl
private def d735_l3 : List DesubTree := d741 :: d735_l4
private theorem d735_l3_ok : checkDesubChildren certSigmaS10Tbl st_658 (A0.setP 0 2) 1 T 3 d735_l3 = true := checkDesubChildren_cons_of d741_ok d735_l4_ok
private def d742 : DesubTree := (DG 3 0)
private theorem d742_ok : checkDesubTree certSigmaS10Tbl st_658 ((A0.setP 0 2).setS 1 2) d742 = true := rfl
private def d735_l2 : List DesubTree := d742 :: d735_l3
private theorem d735_l2_ok : checkDesubChildren certSigmaS10Tbl st_658 (A0.setP 0 2) 1 T 2 d735_l2 = true := checkDesubChildren_cons_of d742_ok d735_l3_ok
private def d743 : DesubTree := (DG 3 0)
private theorem d743_ok : checkDesubTree certSigmaS10Tbl st_658 ((A0.setP 0 2).setS 1 1) d743 = true := rfl
private def d735_l1 : List DesubTree := d743 :: d735_l2
private theorem d735_l1_ok : checkDesubChildren certSigmaS10Tbl st_658 (A0.setP 0 2) 1 T 1 d735_l1 = true := checkDesubChildren_cons_of d743_ok d735_l2_ok
private def d744 : DesubTree := (DG 3 0)
private theorem d744_ok : checkDesubTree certSigmaS10Tbl st_658 ((A0.setP 0 2).setS 1 0) d744 = true := rfl
private def d735_l0 : List DesubTree := d744 :: d735_l1
private theorem d735_l0_ok : checkDesubChildren certSigmaS10Tbl st_658 (A0.setP 0 2) 1 T 0 d735_l0 = true := checkDesubChildren_cons_of d744_ok d735_l1_ok
private def d735 : DesubTree := BS 1 d735_l0
private theorem d735_ok : checkDesubTree certSigmaS10Tbl st_658 (A0.setP 0 2) d735 = true := checkDesubTree_branchS_of rfl d735_l0_ok
private def d734_l2 : List DesubTree := d735 :: d734_tl
private theorem d734_l2_ok : checkDesubChildren certSigmaS10Tbl st_658 A0 0 F 2 d734_l2 = true := checkDesubChildren_cons_of d735_ok d734_tl_ok
private def d745 : DesubTree := (DR 0)
private theorem d745_ok : checkDesubTree certSigmaS10Tbl st_658 (A0.setP 0 1) d745 = true := rfl
private def d734_l1 : List DesubTree := d745 :: d734_l2
private theorem d734_l1_ok : checkDesubChildren certSigmaS10Tbl st_658 A0 0 F 1 d734_l1 = true := checkDesubChildren_cons_of d745_ok d734_l2_ok
private def d746 : DesubTree := (DR 0)
private theorem d746_ok : checkDesubTree certSigmaS10Tbl st_658 (A0.setP 0 0) d746 = true := rfl
private def d734_l0 : List DesubTree := d746 :: d734_l1
private theorem d734_l0_ok : checkDesubChildren certSigmaS10Tbl st_658 A0 0 F 0 d734_l0 = true := checkDesubChildren_cons_of d746_ok d734_l1_ok
private def d734 : DesubTree := BP 0 d734_l0
private theorem d734_ok : checkDesubTree certSigmaS10Tbl st_658 A0 d734 = true := checkDesubTree_branchP_of rfl d734_l0_ok
private theorem st_658_ok : ∃ st mv, certSigmaS10Tbl.get 658 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_658) (mv := MD d734) rfl (checkSigmaMove_desub_of rfl d734_ok)

private def st_659 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,1] [[T,T,F,F,T,F,F]] [] [])] 3)
private def d747_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(BP 0 [(DR 0),(DR 0),(DN (SW 773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d747_tl_ok : checkDesubChildren certSigmaS10Tbl st_659 A0 0 T 0 d747_tl = true := rfl
private def d747 : DesubTree := BS 0 d747_tl
private theorem d747_ok : checkDesubTree certSigmaS10Tbl st_659 A0 d747 = true := checkDesubTree_branchS_of rfl d747_tl_ok
private theorem st_659_ok : ∃ st mv, certSigmaS10Tbl.get 659 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_659) (mv := MD d747) rfl (checkSigmaMove_desub_of rfl d747_ok)

private def st_660 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[F],[F]] [F] [])] 0)
private def h750 : HereWit := (DF 0)
private theorem h750_ok : checkHereWit certSigmaS10Tbl st_660 0 [F] h750 = true := rfl
private def t751 : ShortTree := (PR 0 1)
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F] t751 = true := rfl
private def h753 : HereWit := (HS (SW 812 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h753_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,F] h753 = true := rfl
private def h755 : HereWit := (HS (SW 813 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h755_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,T,F] h755 = true := rfl
private def h757 : HereWit := (DF 0)
private theorem h757_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,F,T,F] h757 = true := rfl
private def t758 : ShortTree := PF
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,F,T,F] t758 = true := rfl
private def h760 : HereWit := (DF 0)
private theorem h760_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,F,F,T,F] h760 = true := rfl
private def t761 : ShortTree := (PR 0 1)
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,F,F,T,F] t761 = true := rfl
private def t762 : ShortTree := (SN (some (HS (SW 814 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 815 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 816 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 817 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 818 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SL (HS (SW 819 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))) PF))) (PR 0 1)) PF)
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,F,F,T,F] t762 = true := rfl
private def t759 : ShortTree := SN (some h760) t761 t762
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,F,T,F] t759 = true := checkShortTree_node_of h760_ok t761_ok t762_ok
private def t756 : ShortTree := SN (some h757) t758 t759
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,T,F] t756 = true := checkShortTree_node_of h757_ok t758_ok t759_ok
private def t763 : ShortTree := PF
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,T,F] t763 = true := rfl
private def t754 : ShortTree := SN (some h755) t756 t763
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,F] t754 = true := checkShortTree_node_of h755_ok t756_ok t763_ok
private def h765 : HereWit := (HS (SW 820 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h765_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,T,F] h765 = true := rfl
private def h767 : HereWit := (HS (SW 821 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h767_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,T,T,F] h767 = true := rfl
private def h769 : HereWit := (DF 0)
private theorem h769_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,F,T,T,F] h769 = true := rfl
private def t770 : ShortTree := PF
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,F,T,T,F] t770 = true := rfl
private def h772 : HereWit := (HS (SW 822 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h772_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,F,F,T,T,F] h772 = true := rfl
private def t773 : ShortTree := (SN (some (HS (SW 823 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 824 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 825 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (DF 0)) PF) PF))) PF)
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,F,F,T,T,F] t773 = true := rfl
private def t774 : ShortTree := (SN (some (HS (SW 826 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 827 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 828 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SL (HS (SW 829 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))) PF) PF)) PF)
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,F,F,T,T,F] t774 = true := rfl
private def t771 : ShortTree := SN (some h772) t773 t774
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,F,T,T,F] t771 = true := checkShortTree_node_of h772_ok t773_ok t774_ok
private def t768 : ShortTree := SN (some h769) t770 t771
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,T,T,F] t768 = true := checkShortTree_node_of h769_ok t770_ok t771_ok
private def h776 : HereWit := (HS (SW 830 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h776_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,F,T,T,F] h776 = true := rfl
private def h778 : HereWit := (HS (SW 831 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h778_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,T,F,T,T,F] h778 = true := rfl
private def t779 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 832 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 833 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 834 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))))) PF) (SN (some (HS (SW 835 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 836 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 837 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF)) PF)))
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,T,F,T,T,F] t779 = true := rfl
private def t780 : ShortTree := PF
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,T,F,T,T,F] t780 = true := rfl
private def t777 : ShortTree := SN (some h778) t779 t780
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,F,T,T,F] t777 = true := checkShortTree_node_of h778_ok t779_ok t780_ok
private def t781 : ShortTree := PF
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,F,T,T,F] t781 = true := rfl
private def t775 : ShortTree := SN (some h776) t777 t781
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,T,T,F] t775 = true := checkShortTree_node_of h776_ok t777_ok t781_ok
private def t766 : ShortTree := SN (some h767) t768 t775
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,T,F] t766 = true := checkShortTree_node_of h767_ok t768_ok t775_ok
private def t782 : ShortTree := PF
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,T,F] t782 = true := rfl
private def t764 : ShortTree := SN (some h765) t766 t782
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,F] t764 = true := checkShortTree_node_of h765_ok t766_ok t782_ok
private def t752 : ShortTree := SN (some h753) t754 t764
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F] t752 = true := checkShortTree_node_of h753_ok t754_ok t764_ok
private def t749 : ShortTree := SN (some h750) t751 t752
private theorem t749_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F] t749 = true := checkShortTree_node_of h750_ok t751_ok t752_ok
private def h784 : HereWit := (HS (SW 838 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h784_ok : checkHereWit certSigmaS10Tbl st_660 0 [T] h784 = true := rfl
private def h786 : HereWit := (HS (SW 839 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h786_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,T] h786 = true := rfl
private def h788 : HereWit := (DF 0)
private theorem h788_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,F,T] h788 = true := rfl
private def t789 : ShortTree := PF
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,F,T] t789 = true := rfl
private def h791 : HereWit := (HS (SW 840 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h791_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,F,F,T] h791 = true := rfl
private def t792 : ShortTree := (SN (some (HS (SW 841 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 842 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 843 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 844 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 845 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 846 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))))) PF) PF))) PF)
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,F,F,T] t792 = true := rfl
private def h794 : HereWit := (HS (SW 847 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h794_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,T,F,F,T] h794 = true := rfl
private def h796 : HereWit := (HS (SW 848 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h796_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,T,T,F,F,T] h796 = true := rfl
private def t797 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 849 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 850 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 851 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))))) PF) (SN (some (HS (SW 852 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 853 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 854 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF)) PF)))
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,T,T,F,F,T] t797 = true := rfl
private def t798 : ShortTree := (SN (some (HS (SW 855 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 856 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 857 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 858 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (DF 0)) PF) (PR 0 1))) PF) PF)
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,T,T,F,F,T] t798 = true := rfl
private def t795 : ShortTree := SN (some h796) t797 t798
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,T,F,F,T] t795 = true := checkShortTree_node_of h796_ok t797_ok t798_ok
private def t799 : ShortTree := PF
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,T,F,F,T] t799 = true := rfl
private def t793 : ShortTree := SN (some h794) t795 t799
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,F,F,T] t793 = true := checkShortTree_node_of h794_ok t795_ok t799_ok
private def t790 : ShortTree := SN (some h791) t792 t793
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,F,T] t790 = true := checkShortTree_node_of h791_ok t792_ok t793_ok
private def t787 : ShortTree := SN (some h788) t789 t790
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,T] t787 = true := checkShortTree_node_of h788_ok t789_ok t790_ok
private def t800 : ShortTree := (PR 0 1)
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,T] t800 = true := rfl
private def t785 : ShortTree := SN (some h786) t787 t800
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T] t785 = true := checkShortTree_node_of h786_ok t787_ok t800_ok
private def h802 : HereWit := (HS (SW 859 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h802_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,T] h802 = true := rfl
private def h804 : HereWit := (HS (SW 860 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h804_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,T,T] h804 = true := rfl
private def h806 : HereWit := (DF 0)
private theorem h806_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,F,T,T] h806 = true := rfl
private def t807 : ShortTree := PF
private theorem t807_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,F,T,T] t807 = true := rfl
private def h809 : HereWit := (HS (SW 861 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h809_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,F,F,T,T] h809 = true := rfl
private def t810 : ShortTree := (SN (some (HS (SW 862 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 863 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 864 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t810_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,F,F,T,T] t810 = true := rfl
private def t811 : ShortTree := (SN (some (HS (SW 865 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 866 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 867 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 868 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 869 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 870 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))))) PF) PF)) PF)
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,F,F,T,T] t811 = true := rfl
private def t808 : ShortTree := SN (some h809) t810 t811
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,F,T,T] t808 = true := checkShortTree_node_of h809_ok t810_ok t811_ok
private def t805 : ShortTree := SN (some h806) t807 t808
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,T,T] t805 = true := checkShortTree_node_of h806_ok t807_ok t808_ok
private def h813 : HereWit := (HS (SW 871 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h813_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,F,T,T] h813 = true := rfl
private def h815 : HereWit := (HS (SW 872 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h815_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,T,F,T,T] h815 = true := rfl
private def h817 : HereWit := (DF 0)
private theorem h817_ok : checkHereWit certSigmaS10Tbl st_660 0 [F,F,T,F,T,T] h817 = true := rfl
private def t818 : ShortTree := PF
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,F,T,F,T,T] t818 = true := rfl
private def h820 : HereWit := (HS (SW 873 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h820_ok : checkHereWit certSigmaS10Tbl st_660 0 [T,F,F,T,F,T,T] h820 = true := rfl
private def t821 : ShortTree := (SN (some (HS (SW 874 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 875 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 876 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF))) PF)
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,F,F,T,F,T,T] t821 = true := rfl
private def t822 : ShortTree := (SN (some (HS (SW 877 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 878 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 879 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (DF 0)) PF) PF)) PF)
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,F,F,T,F,T,T] t822 = true := rfl
private def t819 : ShortTree := SN (some h820) t821 t822
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,F,T,F,T,T] t819 = true := checkShortTree_node_of h820_ok t821_ok t822_ok
private def t816 : ShortTree := SN (some h817) t818 t819
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,F,T,F,T,T] t816 = true := checkShortTree_node_of h817_ok t818_ok t819_ok
private def t823 : ShortTree := PF
private theorem t823_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,T,F,T,T] t823 = true := rfl
private def t814 : ShortTree := SN (some h815) t816 t823
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,F,T,T] t814 = true := checkShortTree_node_of h815_ok t816_ok t823_ok
private def t824 : ShortTree := PF
private theorem t824_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,F,T,T] t824 = true := rfl
private def t812 : ShortTree := SN (some h813) t814 t824
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,F,T,T] t812 = true := checkShortTree_node_of h813_ok t814_ok t824_ok
private def t803 : ShortTree := SN (some h804) t805 t812
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_660 0 F [F,T,T] t803 = true := checkShortTree_node_of h804_ok t805_ok t812_ok
private def t825 : ShortTree := PF
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T,T] t825 = true := rfl
private def t801 : ShortTree := SN (some h802) t803 t825
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T,T] t801 = true := checkShortTree_node_of h802_ok t803_ok t825_ok
private def t783 : ShortTree := SN (some h784) t785 t801
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_660 0 F [T] t783 = true := checkShortTree_node_of h784_ok t785_ok t801_ok
private def t748 : ShortTree := SN none t749 t783
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_660 0 F [] t748 = true := checkShortTree_node_of rfl t749_ok t783_ok
private theorem st_660_ok : ∃ st mv, certSigmaS10Tbl.get 660 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_660) (mv := MF 0 F (LS (SW 811 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t748) rfl (checkSigmaMove_freeze_of rfl rfl t748_ok)

private def st_661 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 0)
private def t827 : ShortTree := (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 881 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (HS (SW 882 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 883 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 2)) (PR 2 1) (PR 0 1)) PF))) PF) (PR 2 1)))
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_661 0 F [F] t827 = true := rfl
private def h829 : HereWit := (HS (SW 884 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))
private theorem h829_ok : checkHereWit certSigmaS10Tbl st_661 0 [T] h829 = true := rfl
private def h831 : HereWit := (HS (SW 885 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))
private theorem h831_ok : checkHereWit certSigmaS10Tbl st_661 0 [F,T] h831 = true := rfl
private def h833 : HereWit := (DF 0)
private theorem h833_ok : checkHereWit certSigmaS10Tbl st_661 0 [F,F,T] h833 = true := rfl
private def t834 : ShortTree := PF
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_661 0 F [F,F,F,T] t834 = true := rfl
private def h836 : HereWit := (HS (SW 886 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))
private theorem h836_ok : checkHereWit certSigmaS10Tbl st_661 0 [T,F,F,T] h836 = true := rfl
private def t837 : ShortTree := (SN (some (HS (SW 887 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 888 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (HS (SW 889 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 2 1) (SL (HS (SW 890 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))))) PF) PF))) PF)
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_661 0 F [F,T,F,F,T] t837 = true := rfl
private def t838 : ShortTree := (SN (some (HS (SW 891 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 2)) (PR 2 1) (SN (some (HS (SW 892 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (HS (SW 893 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 0)) PF (SN (some (HS (SW 894 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (HS (SW 895 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SL (DF 0)) PF) (PR 0 1))) PF) PF)) PF)
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_661 0 F [T,T,F,F,T] t838 = true := rfl
private def t835 : ShortTree := SN (some h836) t837 t838
private theorem t835_ok : checkShortTree certSigmaS10Tbl st_661 0 F [T,F,F,T] t835 = true := checkShortTree_node_of h836_ok t837_ok t838_ok
private def t832 : ShortTree := SN (some h833) t834 t835
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_661 0 F [F,F,T] t832 = true := checkShortTree_node_of h833_ok t834_ok t835_ok
private def t839 : ShortTree := (PR 0 1)
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_661 0 F [T,F,T] t839 = true := rfl
private def t830 : ShortTree := SN (some h831) t832 t839
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_661 0 F [F,T] t830 = true := checkShortTree_node_of h831_ok t832_ok t839_ok
private def t840 : ShortTree := (PR 2 1)
private theorem t840_ok : checkShortTree certSigmaS10Tbl st_661 0 F [T,T] t840 = true := rfl
private def t828 : ShortTree := SN (some h829) t830 t840
private theorem t828_ok : checkShortTree certSigmaS10Tbl st_661 0 F [T] t828 = true := checkShortTree_node_of h829_ok t830_ok t840_ok
private def t826 : ShortTree := SN none t827 t828
private theorem t826_ok : checkShortTree certSigmaS10Tbl st_661 0 F [] t826 = true := checkShortTree_node_of rfl t827_ok t828_ok
private theorem st_661_ok : ∃ st mv, certSigmaS10Tbl.get 661 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_661) (mv := MF 0 F (LS (SW 880 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t826) rfl (checkSigmaMove_freeze_of rfl rfl t826_ok)

private def st_662 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 0)
private def t842 : ShortTree := (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 897 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (HS (SW 898 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 899 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 2)) (PR 2 1) (PR 0 1)) PF))) PF) (PR 2 1)))
private theorem t842_ok : checkShortTree certSigmaS10Tbl st_662 0 F [F] t842 = true := rfl
private def h844 : HereWit := (HS (SW 900 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem h844_ok : checkHereWit certSigmaS10Tbl st_662 0 [T] h844 = true := rfl
private def h846 : HereWit := (HS (SW 901 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem h846_ok : checkHereWit certSigmaS10Tbl st_662 0 [F,T] h846 = true := rfl
private def h848 : HereWit := (DF 0)
private theorem h848_ok : checkHereWit certSigmaS10Tbl st_662 0 [F,F,T] h848 = true := rfl
private def t849 : ShortTree := PF
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_662 0 F [F,F,F,T] t849 = true := rfl
private def h851 : HereWit := (HS (SW 902 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem h851_ok : checkHereWit certSigmaS10Tbl st_662 0 [T,F,F,T] h851 = true := rfl
private def t852 : ShortTree := (SN (some (HS (SW 903 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 904 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (HS (SW 905 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 2 1) (SL (HS (SW 906 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))))) PF) PF))) PF)
private theorem t852_ok : checkShortTree certSigmaS10Tbl st_662 0 F [F,T,F,F,T] t852 = true := rfl
private def t853 : ShortTree := (SN (some (HS (SW 907 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 2)) (PR 2 1) (SN (some (HS (SW 908 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (HS (SW 909 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 0)) PF (SN (some (HS (SW 910 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (HS (SW 911 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SL (DF 0)) PF) (PR 0 1))) PF) PF)) PF)
private theorem t853_ok : checkShortTree certSigmaS10Tbl st_662 0 F [T,T,F,F,T] t853 = true := rfl
private def t850 : ShortTree := SN (some h851) t852 t853
private theorem t850_ok : checkShortTree certSigmaS10Tbl st_662 0 F [T,F,F,T] t850 = true := checkShortTree_node_of h851_ok t852_ok t853_ok
private def t847 : ShortTree := SN (some h848) t849 t850
private theorem t847_ok : checkShortTree certSigmaS10Tbl st_662 0 F [F,F,T] t847 = true := checkShortTree_node_of h848_ok t849_ok t850_ok
private def t854 : ShortTree := (PR 0 1)
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_662 0 F [T,F,T] t854 = true := rfl
private def t845 : ShortTree := SN (some h846) t847 t854
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_662 0 F [F,T] t845 = true := checkShortTree_node_of h846_ok t847_ok t854_ok
private def t855 : ShortTree := (PR 2 1)
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_662 0 F [T,T] t855 = true := rfl
private def t843 : ShortTree := SN (some h844) t845 t855
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_662 0 F [T] t843 = true := checkShortTree_node_of h844_ok t845_ok t855_ok
private def t841 : ShortTree := SN none t842 t843
private theorem t841_ok : checkShortTree certSigmaS10Tbl st_662 0 F [] t841 = true := checkShortTree_node_of rfl t842_ok t843_ok
private theorem st_662_ok : ∃ st mv, certSigmaS10Tbl.get 662 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_662) (mv := MF 0 F (LS (SW 896 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t841) rfl (checkSigmaMove_freeze_of rfl rfl t841_ok)

private def st_663 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 0)
private def t857 : ShortTree := (SN (some (HS (SW 913 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (PR 1 2) (SN (some (DF 6)) (SN (some (DF 1)) (SN (some (HS (SW 914 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF (SN (some (HS (SW 915 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 6 1) (PR 1 2)) PF))) PF) (PR 6 1)))
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_663 2 F [F] t857 = true := rfl
private def h859 : HereWit := (DF 6)
private theorem h859_ok : checkHereWit certSigmaS10Tbl st_663 2 [T] h859 = true := rfl
private def h861 : HereWit := (DF 1)
private theorem h861_ok : checkHereWit certSigmaS10Tbl st_663 2 [F,T] h861 = true := rfl
private def h863 : HereWit := (HS (SW 916 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))
private theorem h863_ok : checkHereWit certSigmaS10Tbl st_663 2 [F,F,T] h863 = true := rfl
private def t864 : ShortTree := PF
private theorem t864_ok : checkShortTree certSigmaS10Tbl st_663 2 F [F,F,F,T] t864 = true := rfl
private def h866 : HereWit := (HS (SW 917 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))
private theorem h866_ok : checkHereWit certSigmaS10Tbl st_663 2 [T,F,F,T] h866 = true := rfl
private def t867 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 918 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF (SN (some (HS (SW 919 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 920 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF (SN (some (HS (SW 921 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (PR 6 1) (SL (DF 1)))) PF) PF))) PF)
private theorem t867_ok : checkShortTree certSigmaS10Tbl st_663 2 F [F,T,F,F,T] t867 = true := rfl
private def t868 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 922 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (PR 6 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 923 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 924 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF) (PR 1 2))) PF) PF)) PF)
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_663 2 F [T,T,F,F,T] t868 = true := rfl
private def t865 : ShortTree := SN (some h866) t867 t868
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_663 2 F [T,F,F,T] t865 = true := checkShortTree_node_of h866_ok t867_ok t868_ok
private def t862 : ShortTree := SN (some h863) t864 t865
private theorem t862_ok : checkShortTree certSigmaS10Tbl st_663 2 F [F,F,T] t862 = true := checkShortTree_node_of h863_ok t864_ok t865_ok
private def t869 : ShortTree := (PR 1 2)
private theorem t869_ok : checkShortTree certSigmaS10Tbl st_663 2 F [T,F,T] t869 = true := rfl
private def t860 : ShortTree := SN (some h861) t862 t869
private theorem t860_ok : checkShortTree certSigmaS10Tbl st_663 2 F [F,T] t860 = true := checkShortTree_node_of h861_ok t862_ok t869_ok
private def t870 : ShortTree := (PR 6 1)
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_663 2 F [T,T] t870 = true := rfl
private def t858 : ShortTree := SN (some h859) t860 t870
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_663 2 F [T] t858 = true := checkShortTree_node_of h859_ok t860_ok t870_ok
private def t856 : ShortTree := SN none t857 t858
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_663 2 F [] t856 = true := checkShortTree_node_of rfl t857_ok t858_ok
private theorem st_663_ok : ∃ st mv, certSigmaS10Tbl.get 663 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_663) (mv := MF 2 F (LS (SW 912 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) t856) rfl (checkSigmaMove_freeze_of rfl rfl t856_ok)

private def st_664 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 0)
private def t872 : ShortTree := (SN (some (HS (SW 926 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PR 1 2) (SN (some (DF 7)) (SN (some (DF 1)) (SN (some (HS (SW 927 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (HS (SW 928 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 7 1) (PR 1 2)) PF))) PF) (PR 7 1)))
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_664 2 F [F] t872 = true := rfl
private def h874 : HereWit := (DF 7)
private theorem h874_ok : checkHereWit certSigmaS10Tbl st_664 2 [T] h874 = true := rfl
private def h876 : HereWit := (DF 1)
private theorem h876_ok : checkHereWit certSigmaS10Tbl st_664 2 [F,T] h876 = true := rfl
private def h878 : HereWit := (HS (SW 929 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h878_ok : checkHereWit certSigmaS10Tbl st_664 2 [F,F,T] h878 = true := rfl
private def t879 : ShortTree := PF
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_664 2 F [F,F,F,T] t879 = true := rfl
private def h881 : HereWit := (HS (SW 930 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h881_ok : checkHereWit certSigmaS10Tbl st_664 2 [T,F,F,T] h881 = true := rfl
private def t882 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 931 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (HS (SW 932 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 933 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (HS (SW 934 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PR 7 1) (SL (DF 1)))) PF) PF))) PF)
private theorem t882_ok : checkShortTree certSigmaS10Tbl st_664 2 F [F,T,F,F,T] t882 = true := rfl
private def t883 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 935 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PR 7 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 936 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 937 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF) (PR 1 2))) PF) PF)) PF)
private theorem t883_ok : checkShortTree certSigmaS10Tbl st_664 2 F [T,T,F,F,T] t883 = true := rfl
private def t880 : ShortTree := SN (some h881) t882 t883
private theorem t880_ok : checkShortTree certSigmaS10Tbl st_664 2 F [T,F,F,T] t880 = true := checkShortTree_node_of h881_ok t882_ok t883_ok
private def t877 : ShortTree := SN (some h878) t879 t880
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_664 2 F [F,F,T] t877 = true := checkShortTree_node_of h878_ok t879_ok t880_ok
private def t884 : ShortTree := (PR 1 2)
private theorem t884_ok : checkShortTree certSigmaS10Tbl st_664 2 F [T,F,T] t884 = true := rfl
private def t875 : ShortTree := SN (some h876) t877 t884
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_664 2 F [F,T] t875 = true := checkShortTree_node_of h876_ok t877_ok t884_ok
private def t885 : ShortTree := (PR 7 1)
private theorem t885_ok : checkShortTree certSigmaS10Tbl st_664 2 F [T,T] t885 = true := rfl
private def t873 : ShortTree := SN (some h874) t875 t885
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_664 2 F [T] t873 = true := checkShortTree_node_of h874_ok t875_ok t885_ok
private def t871 : ShortTree := SN none t872 t873
private theorem t871_ok : checkShortTree certSigmaS10Tbl st_664 2 F [] t871 = true := checkShortTree_node_of rfl t872_ok t873_ok
private theorem st_664_ok : ∃ st mv, certSigmaS10Tbl.get 664 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_664) (mv := MF 2 F (LS (SW 925 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])) t871) rfl (checkSigmaMove_freeze_of rfl rfl t871_ok)

private def st_665 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] [])] 0)
private def t887 : ShortTree := (SN (some (HS (SW 939 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (PR 1 2) (SN (some (DF 7)) (SN (some (DF 1)) (SN (some (HS (SW 940 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF (SN (some (HS (SW 941 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 7 1) (PR 1 2)) PF))) PF) (PR 7 1)))
private theorem t887_ok : checkShortTree certSigmaS10Tbl st_665 2 F [F] t887 = true := rfl
private def h889 : HereWit := (DF 7)
private theorem h889_ok : checkHereWit certSigmaS10Tbl st_665 2 [T] h889 = true := rfl
private def h891 : HereWit := (DF 1)
private theorem h891_ok : checkHereWit certSigmaS10Tbl st_665 2 [F,T] h891 = true := rfl
private def h893 : HereWit := (HS (SW 942 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))
private theorem h893_ok : checkHereWit certSigmaS10Tbl st_665 2 [F,F,T] h893 = true := rfl
private def t894 : ShortTree := PF
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_665 2 F [F,F,F,T] t894 = true := rfl
private def h896 : HereWit := (HS (SW 943 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))
private theorem h896_ok : checkHereWit certSigmaS10Tbl st_665 2 [T,F,F,T] h896 = true := rfl
private def t897 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 944 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF (SN (some (HS (SW 945 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 946 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF (SN (some (HS (SW 947 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (PR 7 1) (SL (DF 1)))) PF) PF))) PF)
private theorem t897_ok : checkShortTree certSigmaS10Tbl st_665 2 F [F,T,F,F,T] t897 = true := rfl
private def t898 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 948 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (PR 7 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 949 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 950 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF) (PR 1 2))) PF) PF)) PF)
private theorem t898_ok : checkShortTree certSigmaS10Tbl st_665 2 F [T,T,F,F,T] t898 = true := rfl
private def t895 : ShortTree := SN (some h896) t897 t898
private theorem t895_ok : checkShortTree certSigmaS10Tbl st_665 2 F [T,F,F,T] t895 = true := checkShortTree_node_of h896_ok t897_ok t898_ok
private def t892 : ShortTree := SN (some h893) t894 t895
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_665 2 F [F,F,T] t892 = true := checkShortTree_node_of h893_ok t894_ok t895_ok
private def t899 : ShortTree := (PR 1 2)
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_665 2 F [T,F,T] t899 = true := rfl
private def t890 : ShortTree := SN (some h891) t892 t899
private theorem t890_ok : checkShortTree certSigmaS10Tbl st_665 2 F [F,T] t890 = true := checkShortTree_node_of h891_ok t892_ok t899_ok
private def t900 : ShortTree := (PR 7 1)
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_665 2 F [T,T] t900 = true := rfl
private def t888 : ShortTree := SN (some h889) t890 t900
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_665 2 F [T] t888 = true := checkShortTree_node_of h889_ok t890_ok t900_ok
private def t886 : ShortTree := SN none t887 t888
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_665 2 F [] t886 = true := checkShortTree_node_of rfl t887_ok t888_ok
private theorem st_665_ok : ∃ st mv, certSigmaS10Tbl.get 665 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_665) (mv := MF 2 F (LS (SW 938 2 0 1 3 [5,6,7,1,0,2,3,4,8,9])) t886) rfl (checkSigmaMove_freeze_of rfl rfl t886_ok)

private def st_666 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 0)
private def t902 : ShortTree := (SN (some (HS (SW 952 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (PR 0 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (HS (SW 953 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 954 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 1) (PR 0 1)) PF))) PF) (PR 1 1)))
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_666 0 F [F] t902 = true := rfl
private def h904 : HereWit := (DF 1)
private theorem h904_ok : checkHereWit certSigmaS10Tbl st_666 0 [T] h904 = true := rfl
private def h906 : HereWit := (DF 0)
private theorem h906_ok : checkHereWit certSigmaS10Tbl st_666 0 [F,T] h906 = true := rfl
private def h908 : HereWit := (HS (SW 955 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h908_ok : checkHereWit certSigmaS10Tbl st_666 0 [F,F,T] h908 = true := rfl
private def t909 : ShortTree := PF
private theorem t909_ok : checkShortTree certSigmaS10Tbl st_666 0 F [F,F,F,T] t909 = true := rfl
private def h911 : HereWit := (HS (SW 956 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h911_ok : checkHereWit certSigmaS10Tbl st_666 0 [T,F,F,T] h911 = true := rfl
private def t912 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 957 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 958 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 959 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 960 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (PR 1 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_666 0 F [F,T,F,F,T] t912 = true := rfl
private def t913 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 961 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 962 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 963 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF) (PR 0 1))) PF) PF)) PF)
private theorem t913_ok : checkShortTree certSigmaS10Tbl st_666 0 F [T,T,F,F,T] t913 = true := rfl
private def t910 : ShortTree := SN (some h911) t912 t913
private theorem t910_ok : checkShortTree certSigmaS10Tbl st_666 0 F [T,F,F,T] t910 = true := checkShortTree_node_of h911_ok t912_ok t913_ok
private def t907 : ShortTree := SN (some h908) t909 t910
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_666 0 F [F,F,T] t907 = true := checkShortTree_node_of h908_ok t909_ok t910_ok
private def t914 : ShortTree := (PR 0 1)
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_666 0 F [T,F,T] t914 = true := rfl
private def t905 : ShortTree := SN (some h906) t907 t914
private theorem t905_ok : checkShortTree certSigmaS10Tbl st_666 0 F [F,T] t905 = true := checkShortTree_node_of h906_ok t907_ok t914_ok
private def t915 : ShortTree := (PR 1 1)
private theorem t915_ok : checkShortTree certSigmaS10Tbl st_666 0 F [T,T] t915 = true := rfl
private def t903 : ShortTree := SN (some h904) t905 t915
private theorem t903_ok : checkShortTree certSigmaS10Tbl st_666 0 F [T] t903 = true := checkShortTree_node_of h904_ok t905_ok t915_ok
private def t901 : ShortTree := SN none t902 t903
private theorem t901_ok : checkShortTree certSigmaS10Tbl st_666 0 F [] t901 = true := checkShortTree_node_of rfl t902_ok t903_ok
private theorem st_666_ok : ∃ st mv, certSigmaS10Tbl.get 666 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_666) (mv := MF 0 F (LS (SW 951 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t901) rfl (checkSigmaMove_freeze_of rfl rfl t901_ok)

private def st_667 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 0)
private def t917 : ShortTree := (SN (some (HS (SW 965 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PR 1 2) (SN (some (DF 6)) (SN (some (DF 1)) (SN (some (HS (SW 966 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (HS (SW 967 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 6 1) (PR 1 2)) PF))) PF) (PR 6 1)))
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_667 2 F [F] t917 = true := rfl
private def h919 : HereWit := (DF 6)
private theorem h919_ok : checkHereWit certSigmaS10Tbl st_667 2 [T] h919 = true := rfl
private def h921 : HereWit := (DF 1)
private theorem h921_ok : checkHereWit certSigmaS10Tbl st_667 2 [F,T] h921 = true := rfl
private def h923 : HereWit := (HS (SW 968 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))
private theorem h923_ok : checkHereWit certSigmaS10Tbl st_667 2 [F,F,T] h923 = true := rfl
private def t924 : ShortTree := PF
private theorem t924_ok : checkShortTree certSigmaS10Tbl st_667 2 F [F,F,F,T] t924 = true := rfl
private def h926 : HereWit := (HS (SW 969 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))
private theorem h926_ok : checkHereWit certSigmaS10Tbl st_667 2 [T,F,F,T] h926 = true := rfl
private def t927 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 970 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (HS (SW 971 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 972 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (HS (SW 973 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PR 6 1) (SL (DF 1)))) PF) PF))) PF)
private theorem t927_ok : checkShortTree certSigmaS10Tbl st_667 2 F [F,T,F,F,T] t927 = true := rfl
private def t928 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 974 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PR 6 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 975 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 976 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF) (PR 1 2))) PF) PF)) PF)
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_667 2 F [T,T,F,F,T] t928 = true := rfl
private def t925 : ShortTree := SN (some h926) t927 t928
private theorem t925_ok : checkShortTree certSigmaS10Tbl st_667 2 F [T,F,F,T] t925 = true := checkShortTree_node_of h926_ok t927_ok t928_ok
private def t922 : ShortTree := SN (some h923) t924 t925
private theorem t922_ok : checkShortTree certSigmaS10Tbl st_667 2 F [F,F,T] t922 = true := checkShortTree_node_of h923_ok t924_ok t925_ok
private def t929 : ShortTree := (PR 1 2)
private theorem t929_ok : checkShortTree certSigmaS10Tbl st_667 2 F [T,F,T] t929 = true := rfl
private def t920 : ShortTree := SN (some h921) t922 t929
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_667 2 F [F,T] t920 = true := checkShortTree_node_of h921_ok t922_ok t929_ok
private def t930 : ShortTree := (PR 6 1)
private theorem t930_ok : checkShortTree certSigmaS10Tbl st_667 2 F [T,T] t930 = true := rfl
private def t918 : ShortTree := SN (some h919) t920 t930
private theorem t918_ok : checkShortTree certSigmaS10Tbl st_667 2 F [T] t918 = true := checkShortTree_node_of h919_ok t920_ok t930_ok
private def t916 : ShortTree := SN none t917 t918
private theorem t916_ok : checkShortTree certSigmaS10Tbl st_667 2 F [] t916 = true := checkShortTree_node_of rfl t917_ok t918_ok
private theorem st_667_ok : ∃ st mv, certSigmaS10Tbl.get 667 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_667) (mv := MF 2 F (LS (SW 964 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) t916) rfl (checkSigmaMove_freeze_of rfl rfl t916_ok)

private def st_668 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 0)
private def t932 : ShortTree := (SN (some (HS (SW 978 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (PR 0 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (HS (SW 979 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) PF (SN (some (HS (SW 980 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 1) (PR 0 1)) PF))) PF) (PR 1 1)))
private theorem t932_ok : checkShortTree certSigmaS10Tbl st_668 0 F [F] t932 = true := rfl
private def h934 : HereWit := (DF 1)
private theorem h934_ok : checkHereWit certSigmaS10Tbl st_668 0 [T] h934 = true := rfl
private def h936 : HereWit := (DF 0)
private theorem h936_ok : checkHereWit certSigmaS10Tbl st_668 0 [F,T] h936 = true := rfl
private def h938 : HereWit := (HS (SW 981 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem h938_ok : checkHereWit certSigmaS10Tbl st_668 0 [F,F,T] h938 = true := rfl
private def t939 : ShortTree := PF
private theorem t939_ok : checkShortTree certSigmaS10Tbl st_668 0 F [F,F,F,T] t939 = true := rfl
private def h941 : HereWit := (HS (SW 982 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem h941_ok : checkHereWit certSigmaS10Tbl st_668 0 [T,F,F,T] h941 = true := rfl
private def t942 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 983 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) PF (SN (some (HS (SW 984 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 985 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) PF (SN (some (HS (SW 986 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (PR 1 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t942_ok : checkShortTree certSigmaS10Tbl st_668 0 F [F,T,F,F,T] t942 = true := rfl
private def t943 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 987 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 988 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 989 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) PF) (PR 0 1))) PF) PF)) PF)
private theorem t943_ok : checkShortTree certSigmaS10Tbl st_668 0 F [T,T,F,F,T] t943 = true := rfl
private def t940 : ShortTree := SN (some h941) t942 t943
private theorem t940_ok : checkShortTree certSigmaS10Tbl st_668 0 F [T,F,F,T] t940 = true := checkShortTree_node_of h941_ok t942_ok t943_ok
private def t937 : ShortTree := SN (some h938) t939 t940
private theorem t937_ok : checkShortTree certSigmaS10Tbl st_668 0 F [F,F,T] t937 = true := checkShortTree_node_of h938_ok t939_ok t940_ok
private def t944 : ShortTree := (PR 0 1)
private theorem t944_ok : checkShortTree certSigmaS10Tbl st_668 0 F [T,F,T] t944 = true := rfl
private def t935 : ShortTree := SN (some h936) t937 t944
private theorem t935_ok : checkShortTree certSigmaS10Tbl st_668 0 F [F,T] t935 = true := checkShortTree_node_of h936_ok t937_ok t944_ok
private def t945 : ShortTree := (PR 1 1)
private theorem t945_ok : checkShortTree certSigmaS10Tbl st_668 0 F [T,T] t945 = true := rfl
private def t933 : ShortTree := SN (some h934) t935 t945
private theorem t933_ok : checkShortTree certSigmaS10Tbl st_668 0 F [T] t933 = true := checkShortTree_node_of h934_ok t935_ok t945_ok
private def t931 : ShortTree := SN none t932 t933
private theorem t931_ok : checkShortTree certSigmaS10Tbl st_668 0 F [] t931 = true := checkShortTree_node_of rfl t932_ok t933_ok
private theorem st_668_ok : ∃ st mv, certSigmaS10Tbl.get 668 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_668) (mv := MF 0 F (LS (SW 977 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t931) rfl (checkSigmaMove_freeze_of rfl rfl t931_ok)

private def st_669 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,1,3] [[T],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 0)
private def h948 : HereWit := (HS (SW 991 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h948_ok : checkHereWit certSigmaS10Tbl st_669 0 [F] h948 = true := rfl
private def h950 : HereWit := (HS (SW 992 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h950_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,F] h950 = true := rfl
private def t951 : ShortTree := PF
private theorem t951_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,F] t951 = true := rfl
private def h953 : HereWit := (HS (SW 993 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h953_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,F,T] h953 = true := rfl
private def h955 : HereWit := (HS (SW 994 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h955_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,F,T,F] h955 = true := rfl
private def h957 : HereWit := (HS (SW 995 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h957_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,F,T,F,F] h957 = true := rfl
private def t958 : ShortTree := PF
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T,F,F,F] t958 = true := rfl
private def h960 : HereWit := (HS (SW 996 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h960_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,F,T,F,F,T] h960 = true := rfl
private def t961 : ShortTree := (SN (some (HS (SW 997 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 998 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 999 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SL (HS (SW 1000 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))) PF) PF)))
private theorem t961_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T,F,F,T,F] t961 = true := rfl
private def t962 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1001 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1002 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF) PF)) PF) PF)
private theorem t962_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T,F,F,T,T] t962 = true := rfl
private def t959 : ShortTree := SN (some h960) t961 t962
private theorem t959_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T,F,F,T] t959 = true := checkShortTree_node_of h960_ok t961_ok t962_ok
private def t956 : ShortTree := SN (some h957) t958 t959
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T,F,F] t956 = true := checkShortTree_node_of h957_ok t958_ok t959_ok
private def h964 : HereWit := (HS (SW 1003 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h964_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,F,T,F,T] h964 = true := rfl
private def t965 : ShortTree := PF
private theorem t965_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T,F,T,F] t965 = true := rfl
private def t966 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1004 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1005 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1006 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1007 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1008 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF) PF))) PF) PF)
private theorem t966_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T,F,T,T] t966 = true := rfl
private def t963 : ShortTree := SN (some h964) t965 t966
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T,F,T] t963 = true := checkShortTree_node_of h964_ok t965_ok t966_ok
private def t954 : ShortTree := SN (some h955) t956 t963
private theorem t954_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T,F] t954 = true := checkShortTree_node_of h955_ok t956_ok t963_ok
private def t967 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1009 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1010 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1011 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1012 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SL (HS (SW 1013 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t967_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T,T] t967 = true := rfl
private def t952 : ShortTree := SN (some h953) t954 t967
private theorem t952_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F,T] t952 = true := checkShortTree_node_of h953_ok t954_ok t967_ok
private def t949 : ShortTree := SN (some h950) t951 t952
private theorem t949_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,F] t949 = true := checkShortTree_node_of h950_ok t951_ok t952_ok
private def h969 : HereWit := (HS (SW 1014 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h969_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,T] h969 = true := rfl
private def t970 : ShortTree := (PL 0 0)
private theorem t970_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T,F] t970 = true := rfl
private def h972 : HereWit := (DF 0)
private theorem h972_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,T,T] h972 = true := rfl
private def h974 : HereWit := (DF 0)
private theorem h974_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,T,T,F] h974 = true := rfl
private def h976 : HereWit := (HS (SW 1015 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h976_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,T,T,F,F] h976 = true := rfl
private def t977 : ShortTree := PF
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T,T,F,F,F] t977 = true := rfl
private def h979 : HereWit := (HS (SW 1016 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h979_ok : checkHereWit certSigmaS10Tbl st_669 0 [F,T,T,F,F,T] h979 = true := rfl
private def t980 : ShortTree := (SN (some (HS (SW 1017 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (PL 0 0) (SN (some (HS (SW 1018 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1019 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SL (HS (SW 1020 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))) PF) PF)))
private theorem t980_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T,T,F,F,T,F] t980 = true := rfl
private def t981 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1021 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1022 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF) PF)) PF) PF)
private theorem t981_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T,T,F,F,T,T] t981 = true := rfl
private def t978 : ShortTree := SN (some h979) t980 t981
private theorem t978_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T,T,F,F,T] t978 = true := checkShortTree_node_of h979_ok t980_ok t981_ok
private def t975 : ShortTree := SN (some h976) t977 t978
private theorem t975_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T,T,F,F] t975 = true := checkShortTree_node_of h976_ok t977_ok t978_ok
private def t982 : ShortTree := PF
private theorem t982_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T,T,F,T] t982 = true := rfl
private def t973 : ShortTree := SN (some h974) t975 t982
private theorem t973_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T,T,F] t973 = true := checkShortTree_node_of h974_ok t975_ok t982_ok
private def t983 : ShortTree := PF
private theorem t983_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T,T,T] t983 = true := rfl
private def t971 : ShortTree := SN (some h972) t973 t983
private theorem t971_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T,T] t971 = true := checkShortTree_node_of h972_ok t973_ok t983_ok
private def t968 : ShortTree := SN (some h969) t970 t971
private theorem t968_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F,T] t968 = true := checkShortTree_node_of h969_ok t970_ok t971_ok
private def t947 : ShortTree := SN (some h948) t949 t968
private theorem t947_ok : checkShortTree certSigmaS10Tbl st_669 0 T [F] t947 = true := checkShortTree_node_of h948_ok t949_ok t968_ok
private def h985 : HereWit := (DF 0)
private theorem h985_ok : checkHereWit certSigmaS10Tbl st_669 0 [T] h985 = true := rfl
private def h987 : HereWit := (DF 0)
private theorem h987_ok : checkHereWit certSigmaS10Tbl st_669 0 [T,F] h987 = true := rfl
private def h989 : HereWit := (HS (SW 1023 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h989_ok : checkHereWit certSigmaS10Tbl st_669 0 [T,F,F] h989 = true := rfl
private def t990 : ShortTree := PF
private theorem t990_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F,F,F] t990 = true := rfl
private def h992 : HereWit := (HS (SW 1024 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h992_ok : checkHereWit certSigmaS10Tbl st_669 0 [T,F,F,T] h992 = true := rfl
private def h994 : HereWit := (HS (SW 1025 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h994_ok : checkHereWit certSigmaS10Tbl st_669 0 [T,F,F,T,F] h994 = true := rfl
private def h996 : HereWit := (HS (SW 1026 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h996_ok : checkHereWit certSigmaS10Tbl st_669 0 [T,F,F,T,F,F] h996 = true := rfl
private def t997 : ShortTree := PF
private theorem t997_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F,F,T,F,F,F] t997 = true := rfl
private def t998 : ShortTree := (SN (some (HS (SW 1027 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1028 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1029 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1030 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1031 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))
private theorem t998_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F,F,T,F,F,T] t998 = true := rfl
private def t995 : ShortTree := SN (some h996) t997 t998
private theorem t995_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F,F,T,F,F] t995 = true := checkShortTree_node_of h996_ok t997_ok t998_ok
private def t999 : ShortTree := (SN (some (HS (SW 1032 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1033 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1034 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t999_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F,F,T,F,T] t999 = true := rfl
private def t993 : ShortTree := SN (some h994) t995 t999
private theorem t993_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F,F,T,F] t993 = true := checkShortTree_node_of h994_ok t995_ok t999_ok
private def t1000 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1035 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1036 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF (SN (some (HS (SW 1037 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 1038 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t1000_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F,F,T,T] t1000 = true := rfl
private def t991 : ShortTree := SN (some h992) t993 t1000
private theorem t991_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F,F,T] t991 = true := checkShortTree_node_of h992_ok t993_ok t1000_ok
private def t988 : ShortTree := SN (some h989) t990 t991
private theorem t988_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F,F] t988 = true := checkShortTree_node_of h989_ok t990_ok t991_ok
private def t1001 : ShortTree := (PL 0 0)
private theorem t1001_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F,T] t1001 = true := rfl
private def t986 : ShortTree := SN (some h987) t988 t1001
private theorem t986_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,F] t986 = true := checkShortTree_node_of h987_ok t988_ok t1001_ok
private def t1002 : ShortTree := (PL 0 0)
private theorem t1002_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T,T] t1002 = true := rfl
private def t984 : ShortTree := SN (some h985) t986 t1002
private theorem t984_ok : checkShortTree certSigmaS10Tbl st_669 0 T [T] t984 = true := checkShortTree_node_of h985_ok t986_ok t1002_ok
private def t946 : ShortTree := SN none t947 t984
private theorem t946_ok : checkShortTree certSigmaS10Tbl st_669 0 T [] t946 = true := checkShortTree_node_of rfl t947_ok t984_ok
private theorem st_669_ok : ∃ st mv, certSigmaS10Tbl.get 669 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_669) (mv := MF 0 T (LS (SW 990 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t946) rfl (checkSigmaMove_freeze_of rfl rfl t946_ok)

private def st_670 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,2,3] [[F],[F]] [] [F])] 0)
private def h1005 : HereWit := (DF 0)
private theorem h1005_ok : checkHereWit certSigmaS10Tbl st_670 0 [F] h1005 = true := rfl
private def t1006 : ShortTree := (PR 0 0)
private theorem t1006_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F] t1006 = true := rfl
private def h1008 : HereWit := (HS (SW 1040 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1008_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,F] h1008 = true := rfl
private def h1010 : HereWit := (HS (SW 1041 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1010_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,T,F] h1010 = true := rfl
private def h1012 : HereWit := (DF 0)
private theorem h1012_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,F,T,F] h1012 = true := rfl
private def t1013 : ShortTree := PF
private theorem t1013_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,F,T,F] t1013 = true := rfl
private def h1015 : HereWit := (DF 0)
private theorem h1015_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,F,F,T,F] h1015 = true := rfl
private def t1016 : ShortTree := (PR 0 0)
private theorem t1016_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,F,F,T,F] t1016 = true := rfl
private def t1017 : ShortTree := (SN (some (HS (SW 1042 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1043 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1044 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1045 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 1046 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SL (HS (SW 1047 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))) PF))) (PR 0 0)) PF)
private theorem t1017_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,F,F,T,F] t1017 = true := rfl
private def t1014 : ShortTree := SN (some h1015) t1016 t1017
private theorem t1014_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,F,T,F] t1014 = true := checkShortTree_node_of h1015_ok t1016_ok t1017_ok
private def t1011 : ShortTree := SN (some h1012) t1013 t1014
private theorem t1011_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,T,F] t1011 = true := checkShortTree_node_of h1012_ok t1013_ok t1014_ok
private def t1018 : ShortTree := PF
private theorem t1018_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,T,F] t1018 = true := rfl
private def t1009 : ShortTree := SN (some h1010) t1011 t1018
private theorem t1009_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,F] t1009 = true := checkShortTree_node_of h1010_ok t1011_ok t1018_ok
private def h1020 : HereWit := (HS (SW 1048 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1020_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,T,F] h1020 = true := rfl
private def h1022 : HereWit := (HS (SW 1049 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1022_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,T,T,F] h1022 = true := rfl
private def h1024 : HereWit := (DF 0)
private theorem h1024_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,F,T,T,F] h1024 = true := rfl
private def t1025 : ShortTree := PF
private theorem t1025_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,F,T,T,F] t1025 = true := rfl
private def h1027 : HereWit := (HS (SW 1050 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1027_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,F,F,T,T,F] h1027 = true := rfl
private def t1028 : ShortTree := (SN (some (HS (SW 1051 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1052 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1053 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (DF 0)) PF) PF))) PF)
private theorem t1028_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,F,F,T,T,F] t1028 = true := rfl
private def t1029 : ShortTree := (SN (some (HS (SW 1054 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1055 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1056 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SL (HS (SW 1057 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))) PF) PF)) PF)
private theorem t1029_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,F,F,T,T,F] t1029 = true := rfl
private def t1026 : ShortTree := SN (some h1027) t1028 t1029
private theorem t1026_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,F,T,T,F] t1026 = true := checkShortTree_node_of h1027_ok t1028_ok t1029_ok
private def t1023 : ShortTree := SN (some h1024) t1025 t1026
private theorem t1023_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,T,T,F] t1023 = true := checkShortTree_node_of h1024_ok t1025_ok t1026_ok
private def h1031 : HereWit := (HS (SW 1058 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1031_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,F,T,T,F] h1031 = true := rfl
private def h1033 : HereWit := (HS (SW 1059 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1033_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,T,F,T,T,F] h1033 = true := rfl
private def t1034 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 1060 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1061 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1062 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))))) PF) (SN (some (HS (SW 1063 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1064 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 1065 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF)) PF)))
private theorem t1034_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,T,F,T,T,F] t1034 = true := rfl
private def t1035 : ShortTree := PF
private theorem t1035_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,T,F,T,T,F] t1035 = true := rfl
private def t1032 : ShortTree := SN (some h1033) t1034 t1035
private theorem t1032_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,F,T,T,F] t1032 = true := checkShortTree_node_of h1033_ok t1034_ok t1035_ok
private def t1036 : ShortTree := PF
private theorem t1036_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,F,T,T,F] t1036 = true := rfl
private def t1030 : ShortTree := SN (some h1031) t1032 t1036
private theorem t1030_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,T,T,F] t1030 = true := checkShortTree_node_of h1031_ok t1032_ok t1036_ok
private def t1021 : ShortTree := SN (some h1022) t1023 t1030
private theorem t1021_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,T,F] t1021 = true := checkShortTree_node_of h1022_ok t1023_ok t1030_ok
private def t1037 : ShortTree := PF
private theorem t1037_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,T,F] t1037 = true := rfl
private def t1019 : ShortTree := SN (some h1020) t1021 t1037
private theorem t1019_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,F] t1019 = true := checkShortTree_node_of h1020_ok t1021_ok t1037_ok
private def t1007 : ShortTree := SN (some h1008) t1009 t1019
private theorem t1007_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F] t1007 = true := checkShortTree_node_of h1008_ok t1009_ok t1019_ok
private def t1004 : ShortTree := SN (some h1005) t1006 t1007
private theorem t1004_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F] t1004 = true := checkShortTree_node_of h1005_ok t1006_ok t1007_ok
private def h1039 : HereWit := (HS (SW 1066 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1039_ok : checkHereWit certSigmaS10Tbl st_670 0 [T] h1039 = true := rfl
private def h1041 : HereWit := (HS (SW 1067 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1041_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,T] h1041 = true := rfl
private def h1043 : HereWit := (DF 0)
private theorem h1043_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,F,T] h1043 = true := rfl
private def t1044 : ShortTree := PF
private theorem t1044_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,F,T] t1044 = true := rfl
private def h1046 : HereWit := (HS (SW 1068 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1046_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,F,F,T] h1046 = true := rfl
private def t1047 : ShortTree := (SN (some (HS (SW 1069 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1070 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1071 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1072 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 1073 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 1074 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))))) PF) PF))) PF)
private theorem t1047_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,F,F,T] t1047 = true := rfl
private def h1049 : HereWit := (HS (SW 1075 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1049_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,T,F,F,T] h1049 = true := rfl
private def h1051 : HereWit := (HS (SW 1076 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1051_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,T,T,F,F,T] h1051 = true := rfl
private def t1052 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 1077 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1078 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1079 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))))) PF) (SN (some (HS (SW 1080 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1081 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 1082 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF)) PF)))
private theorem t1052_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,T,T,F,F,T] t1052 = true := rfl
private def t1053 : ShortTree := (SN (some (HS (SW 1083 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1084 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1085 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1086 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (DF 0)) PF) (PR 0 0))) PF) PF)
private theorem t1053_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,T,T,F,F,T] t1053 = true := rfl
private def t1050 : ShortTree := SN (some h1051) t1052 t1053
private theorem t1050_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,T,F,F,T] t1050 = true := checkShortTree_node_of h1051_ok t1052_ok t1053_ok
private def t1054 : ShortTree := PF
private theorem t1054_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,T,F,F,T] t1054 = true := rfl
private def t1048 : ShortTree := SN (some h1049) t1050 t1054
private theorem t1048_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,F,F,T] t1048 = true := checkShortTree_node_of h1049_ok t1050_ok t1054_ok
private def t1045 : ShortTree := SN (some h1046) t1047 t1048
private theorem t1045_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,F,T] t1045 = true := checkShortTree_node_of h1046_ok t1047_ok t1048_ok
private def t1042 : ShortTree := SN (some h1043) t1044 t1045
private theorem t1042_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,T] t1042 = true := checkShortTree_node_of h1043_ok t1044_ok t1045_ok
private def t1055 : ShortTree := (PR 0 0)
private theorem t1055_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,T] t1055 = true := rfl
private def t1040 : ShortTree := SN (some h1041) t1042 t1055
private theorem t1040_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T] t1040 = true := checkShortTree_node_of h1041_ok t1042_ok t1055_ok
private def h1057 : HereWit := (HS (SW 1087 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1057_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,T] h1057 = true := rfl
private def h1059 : HereWit := (HS (SW 1088 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1059_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,T,T] h1059 = true := rfl
private def h1061 : HereWit := (DF 0)
private theorem h1061_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,F,T,T] h1061 = true := rfl
private def t1062 : ShortTree := PF
private theorem t1062_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,F,T,T] t1062 = true := rfl
private def h1064 : HereWit := (HS (SW 1089 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1064_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,F,F,T,T] h1064 = true := rfl
private def t1065 : ShortTree := (SN (some (HS (SW 1090 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1091 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1092 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t1065_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,F,F,T,T] t1065 = true := rfl
private def t1066 : ShortTree := (SN (some (HS (SW 1093 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1094 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1095 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1096 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 1097 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 1098 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))))) PF) PF)) PF)
private theorem t1066_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,F,F,T,T] t1066 = true := rfl
private def t1063 : ShortTree := SN (some h1064) t1065 t1066
private theorem t1063_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,F,T,T] t1063 = true := checkShortTree_node_of h1064_ok t1065_ok t1066_ok
private def t1060 : ShortTree := SN (some h1061) t1062 t1063
private theorem t1060_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,T,T] t1060 = true := checkShortTree_node_of h1061_ok t1062_ok t1063_ok
private def h1068 : HereWit := (HS (SW 1099 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1068_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,F,T,T] h1068 = true := rfl
private def h1070 : HereWit := (HS (SW 1100 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1070_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,T,F,T,T] h1070 = true := rfl
private def h1072 : HereWit := (DF 0)
private theorem h1072_ok : checkHereWit certSigmaS10Tbl st_670 0 [F,F,T,F,T,T] h1072 = true := rfl
private def t1073 : ShortTree := PF
private theorem t1073_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,F,T,F,T,T] t1073 = true := rfl
private def h1075 : HereWit := (HS (SW 1101 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem h1075_ok : checkHereWit certSigmaS10Tbl st_670 0 [T,F,F,T,F,T,T] h1075 = true := rfl
private def t1076 : ShortTree := (SN (some (HS (SW 1102 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1103 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (HS (SW 1104 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) PF))) PF)
private theorem t1076_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,F,F,T,F,T,T] t1076 = true := rfl
private def t1077 : ShortTree := (SN (some (HS (SW 1105 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1106 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SN (some (HS (SW 1107 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))) (SL (DF 0)) PF) PF)) PF)
private theorem t1077_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,F,F,T,F,T,T] t1077 = true := rfl
private def t1074 : ShortTree := SN (some h1075) t1076 t1077
private theorem t1074_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,F,T,F,T,T] t1074 = true := checkShortTree_node_of h1075_ok t1076_ok t1077_ok
private def t1071 : ShortTree := SN (some h1072) t1073 t1074
private theorem t1071_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,F,T,F,T,T] t1071 = true := checkShortTree_node_of h1072_ok t1073_ok t1074_ok
private def t1078 : ShortTree := PF
private theorem t1078_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,T,F,T,T] t1078 = true := rfl
private def t1069 : ShortTree := SN (some h1070) t1071 t1078
private theorem t1069_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,F,T,T] t1069 = true := checkShortTree_node_of h1070_ok t1071_ok t1078_ok
private def t1079 : ShortTree := PF
private theorem t1079_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,F,T,T] t1079 = true := rfl
private def t1067 : ShortTree := SN (some h1068) t1069 t1079
private theorem t1067_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,F,T,T] t1067 = true := checkShortTree_node_of h1068_ok t1069_ok t1079_ok
private def t1058 : ShortTree := SN (some h1059) t1060 t1067
private theorem t1058_ok : checkShortTree certSigmaS10Tbl st_670 0 F [F,T,T] t1058 = true := checkShortTree_node_of h1059_ok t1060_ok t1067_ok
private def t1080 : ShortTree := PF
private theorem t1080_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T,T] t1080 = true := rfl
private def t1056 : ShortTree := SN (some h1057) t1058 t1080
private theorem t1056_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T,T] t1056 = true := checkShortTree_node_of h1057_ok t1058_ok t1080_ok
private def t1038 : ShortTree := SN (some h1039) t1040 t1056
private theorem t1038_ok : checkShortTree certSigmaS10Tbl st_670 0 F [T] t1038 = true := checkShortTree_node_of h1039_ok t1040_ok t1056_ok
private def t1003 : ShortTree := SN none t1004 t1038
private theorem t1003_ok : checkShortTree certSigmaS10Tbl st_670 0 F [] t1003 = true := checkShortTree_node_of rfl t1004_ok t1038_ok
private theorem st_670_ok : ∃ st mv, certSigmaS10Tbl.get 670 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_670) (mv := MF 0 F (LS (SW 1039 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t1003) rfl (checkSigmaMove_freeze_of rfl rfl t1003_ok)

private def st_671 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 0)
private def t1082 : ShortTree := (SN (some (DF 0)) (PL 0 2) (SN (some (DF 2)) (PL 2 2) (SN (some (HS (SW 1109 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (HS (SW 1110 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1111 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 2)) (PL 2 2) (PL 0 2)) (PL 0 2))) PF) PF)))
private theorem t1082_ok : checkShortTree certSigmaS10Tbl st_671 0 T [F] t1082 = true := rfl
private def h1084 : HereWit := (HS (SW 1112 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))
private theorem h1084_ok : checkHereWit certSigmaS10Tbl st_671 0 [T] h1084 = true := rfl
private def h1086 : HereWit := (HS (SW 1113 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))
private theorem h1086_ok : checkHereWit certSigmaS10Tbl st_671 0 [T,F] h1086 = true := rfl
private def h1088 : HereWit := (DF 0)
private theorem h1088_ok : checkHereWit certSigmaS10Tbl st_671 0 [T,F,F] h1088 = true := rfl
private def t1089 : ShortTree := PF
private theorem t1089_ok : checkShortTree certSigmaS10Tbl st_671 0 T [T,F,F,F] t1089 = true := rfl
private def h1091 : HereWit := (HS (SW 1114 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))
private theorem h1091_ok : checkHereWit certSigmaS10Tbl st_671 0 [T,F,F,T] h1091 = true := rfl
private def t1092 : ShortTree := (SN (some (DF 0)) (PL 0 2) (SN (some (DF 0)) PF (SN (some (HS (SW 1115 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (HS (SW 1116 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 2 2) (SN (some (HS (SW 1117 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SL (HS (SW 1118 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) PF))) PF) PF)))
private theorem t1092_ok : checkShortTree certSigmaS10Tbl st_671 0 T [T,F,F,T,F] t1092 = true := rfl
private def t1093 : ShortTree := (SN (some (HS (SW 1119 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (HS (SW 1120 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1121 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (HS (SW 1122 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1123 1 2 3 0 [0,3,4,5,1,6,7,2,8,9]))) (SL (DF 0)) (PL 0 2))) PF) PF)) PF) PF)
private theorem t1093_ok : checkShortTree certSigmaS10Tbl st_671 0 T [T,F,F,T,T] t1093 = true := rfl
private def t1090 : ShortTree := SN (some h1091) t1092 t1093
private theorem t1090_ok : checkShortTree certSigmaS10Tbl st_671 0 T [T,F,F,T] t1090 = true := checkShortTree_node_of h1091_ok t1092_ok t1093_ok
private def t1087 : ShortTree := SN (some h1088) t1089 t1090
private theorem t1087_ok : checkShortTree certSigmaS10Tbl st_671 0 T [T,F,F] t1087 = true := checkShortTree_node_of h1088_ok t1089_ok t1090_ok
private def t1094 : ShortTree := (PL 2 2)
private theorem t1094_ok : checkShortTree certSigmaS10Tbl st_671 0 T [T,F,T] t1094 = true := rfl
private def t1085 : ShortTree := SN (some h1086) t1087 t1094
private theorem t1085_ok : checkShortTree certSigmaS10Tbl st_671 0 T [T,F] t1085 = true := checkShortTree_node_of h1086_ok t1087_ok t1094_ok
private def t1095 : ShortTree := (PL 2 2)
private theorem t1095_ok : checkShortTree certSigmaS10Tbl st_671 0 T [T,T] t1095 = true := rfl
private def t1083 : ShortTree := SN (some h1084) t1085 t1095
private theorem t1083_ok : checkShortTree certSigmaS10Tbl st_671 0 T [T] t1083 = true := checkShortTree_node_of h1084_ok t1085_ok t1095_ok
private def t1081 : ShortTree := SN none t1082 t1083
private theorem t1081_ok : checkShortTree certSigmaS10Tbl st_671 0 T [] t1081 = true := checkShortTree_node_of rfl t1082_ok t1083_ok
private theorem st_671_ok : ∃ st mv, certSigmaS10Tbl.get 671 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_671) (mv := MF 0 T (LS (SW 1108 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t1081) rfl (checkSigmaMove_freeze_of rfl rfl t1081_ok)

private def st_672 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 0)
private def t1097 : ShortTree := (SN (some (DF 0)) (PL 0 2) (SN (some (DF 2)) (PL 2 2) (SN (some (HS (SW 1125 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (HS (SW 1126 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1127 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 2)) (PL 2 2) (PL 0 2)) (PL 0 2))) PF) PF)))
private theorem t1097_ok : checkShortTree certSigmaS10Tbl st_672 0 T [F] t1097 = true := rfl
private def h1099 : HereWit := (HS (SW 1128 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem h1099_ok : checkHereWit certSigmaS10Tbl st_672 0 [T] h1099 = true := rfl
private def h1101 : HereWit := (HS (SW 1129 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem h1101_ok : checkHereWit certSigmaS10Tbl st_672 0 [T,F] h1101 = true := rfl
private def h1103 : HereWit := (DF 0)
private theorem h1103_ok : checkHereWit certSigmaS10Tbl st_672 0 [T,F,F] h1103 = true := rfl
private def t1104 : ShortTree := PF
private theorem t1104_ok : checkShortTree certSigmaS10Tbl st_672 0 T [T,F,F,F] t1104 = true := rfl
private def h1106 : HereWit := (HS (SW 1130 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem h1106_ok : checkHereWit certSigmaS10Tbl st_672 0 [T,F,F,T] h1106 = true := rfl
private def t1107 : ShortTree := (SN (some (DF 0)) (PL 0 2) (SN (some (DF 0)) PF (SN (some (HS (SW 1131 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (HS (SW 1132 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 2 2) (SN (some (HS (SW 1133 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SL (HS (SW 1134 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) PF))) PF) PF)))
private theorem t1107_ok : checkShortTree certSigmaS10Tbl st_672 0 T [T,F,F,T,F] t1107 = true := rfl
private def t1108 : ShortTree := (SN (some (HS (SW 1135 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (HS (SW 1136 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1137 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (HS (SW 1138 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SN (some (DF 0)) PF (SN (some (HS (SW 1139 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))) (SL (DF 0)) (PL 0 2))) PF) PF)) PF) PF)
private theorem t1108_ok : checkShortTree certSigmaS10Tbl st_672 0 T [T,F,F,T,T] t1108 = true := rfl
private def t1105 : ShortTree := SN (some h1106) t1107 t1108
private theorem t1105_ok : checkShortTree certSigmaS10Tbl st_672 0 T [T,F,F,T] t1105 = true := checkShortTree_node_of h1106_ok t1107_ok t1108_ok
private def t1102 : ShortTree := SN (some h1103) t1104 t1105
private theorem t1102_ok : checkShortTree certSigmaS10Tbl st_672 0 T [T,F,F] t1102 = true := checkShortTree_node_of h1103_ok t1104_ok t1105_ok
private def t1109 : ShortTree := (PL 2 2)
private theorem t1109_ok : checkShortTree certSigmaS10Tbl st_672 0 T [T,F,T] t1109 = true := rfl
private def t1100 : ShortTree := SN (some h1101) t1102 t1109
private theorem t1100_ok : checkShortTree certSigmaS10Tbl st_672 0 T [T,F] t1100 = true := checkShortTree_node_of h1101_ok t1102_ok t1109_ok
private def t1110 : ShortTree := (PL 2 2)
private theorem t1110_ok : checkShortTree certSigmaS10Tbl st_672 0 T [T,T] t1110 = true := rfl
private def t1098 : ShortTree := SN (some h1099) t1100 t1110
private theorem t1098_ok : checkShortTree certSigmaS10Tbl st_672 0 T [T] t1098 = true := checkShortTree_node_of h1099_ok t1100_ok t1110_ok
private def t1096 : ShortTree := SN none t1097 t1098
private theorem t1096_ok : checkShortTree certSigmaS10Tbl st_672 0 T [] t1096 = true := checkShortTree_node_of rfl t1097_ok t1098_ok
private theorem st_672_ok : ∃ st mv, certSigmaS10Tbl.get 672 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_672) (mv := MF 0 T (LS (SW 1124 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t1096) rfl (checkSigmaMove_freeze_of rfl rfl t1096_ok)

private def st_673 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 0)
private def t1112 : ShortTree := (SN (some (HS (SW 1141 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (PL 1 1) (SN (some (HS (SW 1142 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (PL 6 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1143 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 6 2) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t1112_ok : checkShortTree certSigmaS10Tbl st_673 2 T [F] t1112 = true := rfl
private def h1114 : HereWit := (DF 6)
private theorem h1114_ok : checkHereWit certSigmaS10Tbl st_673 2 [T] h1114 = true := rfl
private def h1116 : HereWit := (DF 6)
private theorem h1116_ok : checkHereWit certSigmaS10Tbl st_673 2 [T,F] h1116 = true := rfl
private def h1118 : HereWit := (HS (SW 1144 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))
private theorem h1118_ok : checkHereWit certSigmaS10Tbl st_673 2 [T,F,F] h1118 = true := rfl
private def t1119 : ShortTree := PF
private theorem t1119_ok : checkShortTree certSigmaS10Tbl st_673 2 T [T,F,F,F] t1119 = true := rfl
private def h1121 : HereWit := (HS (SW 1145 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))
private theorem h1121_ok : checkHereWit certSigmaS10Tbl st_673 2 [T,F,F,T] h1121 = true := rfl
private def t1122 : ShortTree := (SN (some (HS (SW 1146 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (PL 1 1) (SN (some (HS (SW 1147 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1148 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF (SN (some (HS (SW 1149 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (PL 6 2) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t1122_ok : checkShortTree certSigmaS10Tbl st_673 2 T [T,F,F,T,F] t1122 = true := rfl
private def t1123 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1150 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1151 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) PF (SN (some (DF 1)) (SL (HS (SW 1152 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (PL 1 1))) PF) PF)) PF) PF)
private theorem t1123_ok : checkShortTree certSigmaS10Tbl st_673 2 T [T,F,F,T,T] t1123 = true := rfl
private def t1120 : ShortTree := SN (some h1121) t1122 t1123
private theorem t1120_ok : checkShortTree certSigmaS10Tbl st_673 2 T [T,F,F,T] t1120 = true := checkShortTree_node_of h1121_ok t1122_ok t1123_ok
private def t1117 : ShortTree := SN (some h1118) t1119 t1120
private theorem t1117_ok : checkShortTree certSigmaS10Tbl st_673 2 T [T,F,F] t1117 = true := checkShortTree_node_of h1118_ok t1119_ok t1120_ok
private def t1124 : ShortTree := (PL 6 2)
private theorem t1124_ok : checkShortTree certSigmaS10Tbl st_673 2 T [T,F,T] t1124 = true := rfl
private def t1115 : ShortTree := SN (some h1116) t1117 t1124
private theorem t1115_ok : checkShortTree certSigmaS10Tbl st_673 2 T [T,F] t1115 = true := checkShortTree_node_of h1116_ok t1117_ok t1124_ok
private def t1125 : ShortTree := (PL 6 2)
private theorem t1125_ok : checkShortTree certSigmaS10Tbl st_673 2 T [T,T] t1125 = true := rfl
private def t1113 : ShortTree := SN (some h1114) t1115 t1125
private theorem t1113_ok : checkShortTree certSigmaS10Tbl st_673 2 T [T] t1113 = true := checkShortTree_node_of h1114_ok t1115_ok t1125_ok
private def t1111 : ShortTree := SN none t1112 t1113
private theorem t1111_ok : checkShortTree certSigmaS10Tbl st_673 2 T [] t1111 = true := checkShortTree_node_of rfl t1112_ok t1113_ok
private theorem st_673_ok : ∃ st mv, certSigmaS10Tbl.get 673 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_673) (mv := MF 2 T (LS (SW 1140 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) t1111) rfl (checkSigmaMove_freeze_of rfl rfl t1111_ok)

private def st_674 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 0)
private def t1127 : ShortTree := (SN (some (HS (SW 1154 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PL 1 1) (SN (some (HS (SW 1155 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PL 7 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1156 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 7 2) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t1127_ok : checkShortTree certSigmaS10Tbl st_674 2 T [F] t1127 = true := rfl
private def h1129 : HereWit := (DF 7)
private theorem h1129_ok : checkHereWit certSigmaS10Tbl st_674 2 [T] h1129 = true := rfl
private def h1131 : HereWit := (DF 7)
private theorem h1131_ok : checkHereWit certSigmaS10Tbl st_674 2 [T,F] h1131 = true := rfl
private def h1133 : HereWit := (HS (SW 1157 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h1133_ok : checkHereWit certSigmaS10Tbl st_674 2 [T,F,F] h1133 = true := rfl
private def t1134 : ShortTree := PF
private theorem t1134_ok : checkShortTree certSigmaS10Tbl st_674 2 T [T,F,F,F] t1134 = true := rfl
private def h1136 : HereWit := (HS (SW 1158 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h1136_ok : checkHereWit certSigmaS10Tbl st_674 2 [T,F,F,T] h1136 = true := rfl
private def t1137 : ShortTree := (SN (some (HS (SW 1159 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PL 1 1) (SN (some (HS (SW 1160 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1161 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (HS (SW 1162 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PL 7 2) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t1137_ok : checkShortTree certSigmaS10Tbl st_674 2 T [T,F,F,T,F] t1137 = true := rfl
private def t1138 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1163 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1164 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) PF (SN (some (DF 1)) (SL (HS (SW 1165 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (PL 1 1))) PF) PF)) PF) PF)
private theorem t1138_ok : checkShortTree certSigmaS10Tbl st_674 2 T [T,F,F,T,T] t1138 = true := rfl
private def t1135 : ShortTree := SN (some h1136) t1137 t1138
private theorem t1135_ok : checkShortTree certSigmaS10Tbl st_674 2 T [T,F,F,T] t1135 = true := checkShortTree_node_of h1136_ok t1137_ok t1138_ok
private def t1132 : ShortTree := SN (some h1133) t1134 t1135
private theorem t1132_ok : checkShortTree certSigmaS10Tbl st_674 2 T [T,F,F] t1132 = true := checkShortTree_node_of h1133_ok t1134_ok t1135_ok
private def t1139 : ShortTree := (PL 7 2)
private theorem t1139_ok : checkShortTree certSigmaS10Tbl st_674 2 T [T,F,T] t1139 = true := rfl
private def t1130 : ShortTree := SN (some h1131) t1132 t1139
private theorem t1130_ok : checkShortTree certSigmaS10Tbl st_674 2 T [T,F] t1130 = true := checkShortTree_node_of h1131_ok t1132_ok t1139_ok
private def t1140 : ShortTree := (PL 7 2)
private theorem t1140_ok : checkShortTree certSigmaS10Tbl st_674 2 T [T,T] t1140 = true := rfl
private def t1128 : ShortTree := SN (some h1129) t1130 t1140
private theorem t1128_ok : checkShortTree certSigmaS10Tbl st_674 2 T [T] t1128 = true := checkShortTree_node_of h1129_ok t1130_ok t1140_ok
private def t1126 : ShortTree := SN none t1127 t1128
private theorem t1126_ok : checkShortTree certSigmaS10Tbl st_674 2 T [] t1126 = true := checkShortTree_node_of rfl t1127_ok t1128_ok
private theorem st_674_ok : ∃ st mv, certSigmaS10Tbl.get 674 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_674) (mv := MF 2 T (LS (SW 1153 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])) t1126) rfl (checkSigmaMove_freeze_of rfl rfl t1126_ok)

private def st_675 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T])] 0)
private def t1142 : ShortTree := (SN (some (HS (SW 1167 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (PL 1 1) (SN (some (HS (SW 1168 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (PL 7 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1169 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 7 2) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t1142_ok : checkShortTree certSigmaS10Tbl st_675 2 T [F] t1142 = true := rfl
private def h1144 : HereWit := (DF 7)
private theorem h1144_ok : checkHereWit certSigmaS10Tbl st_675 2 [T] h1144 = true := rfl
private def h1146 : HereWit := (DF 7)
private theorem h1146_ok : checkHereWit certSigmaS10Tbl st_675 2 [T,F] h1146 = true := rfl
private def h1148 : HereWit := (HS (SW 1170 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))
private theorem h1148_ok : checkHereWit certSigmaS10Tbl st_675 2 [T,F,F] h1148 = true := rfl
private def t1149 : ShortTree := PF
private theorem t1149_ok : checkShortTree certSigmaS10Tbl st_675 2 T [T,F,F,F] t1149 = true := rfl
private def h1151 : HereWit := (HS (SW 1171 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))
private theorem h1151_ok : checkHereWit certSigmaS10Tbl st_675 2 [T,F,F,T] h1151 = true := rfl
private def t1152 : ShortTree := (SN (some (HS (SW 1172 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (PL 1 1) (SN (some (HS (SW 1173 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1174 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF (SN (some (HS (SW 1175 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (PL 7 2) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t1152_ok : checkShortTree certSigmaS10Tbl st_675 2 T [T,F,F,T,F] t1152 = true := rfl
private def t1153 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1176 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1177 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) PF (SN (some (DF 1)) (SL (HS (SW 1178 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (PL 1 1))) PF) PF)) PF) PF)
private theorem t1153_ok : checkShortTree certSigmaS10Tbl st_675 2 T [T,F,F,T,T] t1153 = true := rfl
private def t1150 : ShortTree := SN (some h1151) t1152 t1153
private theorem t1150_ok : checkShortTree certSigmaS10Tbl st_675 2 T [T,F,F,T] t1150 = true := checkShortTree_node_of h1151_ok t1152_ok t1153_ok
private def t1147 : ShortTree := SN (some h1148) t1149 t1150
private theorem t1147_ok : checkShortTree certSigmaS10Tbl st_675 2 T [T,F,F] t1147 = true := checkShortTree_node_of h1148_ok t1149_ok t1150_ok
private def t1154 : ShortTree := (PL 7 2)
private theorem t1154_ok : checkShortTree certSigmaS10Tbl st_675 2 T [T,F,T] t1154 = true := rfl
private def t1145 : ShortTree := SN (some h1146) t1147 t1154
private theorem t1145_ok : checkShortTree certSigmaS10Tbl st_675 2 T [T,F] t1145 = true := checkShortTree_node_of h1146_ok t1147_ok t1154_ok
private def t1155 : ShortTree := (PL 7 2)
private theorem t1155_ok : checkShortTree certSigmaS10Tbl st_675 2 T [T,T] t1155 = true := rfl
private def t1143 : ShortTree := SN (some h1144) t1145 t1155
private theorem t1143_ok : checkShortTree certSigmaS10Tbl st_675 2 T [T] t1143 = true := checkShortTree_node_of h1144_ok t1145_ok t1155_ok
private def t1141 : ShortTree := SN none t1142 t1143
private theorem t1141_ok : checkShortTree certSigmaS10Tbl st_675 2 T [] t1141 = true := checkShortTree_node_of rfl t1142_ok t1143_ok
private theorem st_675_ok : ∃ st mv, certSigmaS10Tbl.get 675 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_675) (mv := MF 2 T (LS (SW 1166 2 0 1 3 [5,6,7,1,0,2,3,4,8,9])) t1141) rfl (checkSigmaMove_freeze_of rfl rfl t1141_ok)

private def st_676 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 0)
private def t1157 : ShortTree := (SN (some (HS (SW 1180 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (PL 0 1) (SN (some (HS (SW 1181 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (PL 4 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1182 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 4 2) (PL 0 1)) (PL 0 1))) PF) PF)))
private theorem t1157_ok : checkShortTree certSigmaS10Tbl st_676 1 T [F] t1157 = true := rfl
private def h1159 : HereWit := (DF 4)
private theorem h1159_ok : checkHereWit certSigmaS10Tbl st_676 1 [T] h1159 = true := rfl
private def h1161 : HereWit := (DF 4)
private theorem h1161_ok : checkHereWit certSigmaS10Tbl st_676 1 [T,F] h1161 = true := rfl
private def h1163 : HereWit := (HS (SW 1183 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h1163_ok : checkHereWit certSigmaS10Tbl st_676 1 [T,F,F] h1163 = true := rfl
private def t1164 : ShortTree := PF
private theorem t1164_ok : checkShortTree certSigmaS10Tbl st_676 1 T [T,F,F,F] t1164 = true := rfl
private def h1166 : HereWit := (HS (SW 1184 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))
private theorem h1166_ok : checkHereWit certSigmaS10Tbl st_676 1 [T,F,F,T] h1166 = true := rfl
private def t1167 : ShortTree := (SN (some (HS (SW 1185 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (PL 0 1) (SN (some (HS (SW 1186 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1187 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (HS (SW 1188 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (PL 4 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t1167_ok : checkShortTree certSigmaS10Tbl st_676 1 T [T,F,F,T,F] t1167 = true := rfl
private def t1168 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1189 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1190 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) PF (SN (some (DF 0)) (SL (HS (SW 1191 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (PL 0 1))) PF) PF)) PF) PF)
private theorem t1168_ok : checkShortTree certSigmaS10Tbl st_676 1 T [T,F,F,T,T] t1168 = true := rfl
private def t1165 : ShortTree := SN (some h1166) t1167 t1168
private theorem t1165_ok : checkShortTree certSigmaS10Tbl st_676 1 T [T,F,F,T] t1165 = true := checkShortTree_node_of h1166_ok t1167_ok t1168_ok
private def t1162 : ShortTree := SN (some h1163) t1164 t1165
private theorem t1162_ok : checkShortTree certSigmaS10Tbl st_676 1 T [T,F,F] t1162 = true := checkShortTree_node_of h1163_ok t1164_ok t1165_ok
private def t1169 : ShortTree := (PL 4 2)
private theorem t1169_ok : checkShortTree certSigmaS10Tbl st_676 1 T [T,F,T] t1169 = true := rfl
private def t1160 : ShortTree := SN (some h1161) t1162 t1169
private theorem t1160_ok : checkShortTree certSigmaS10Tbl st_676 1 T [T,F] t1160 = true := checkShortTree_node_of h1161_ok t1162_ok t1169_ok
private def t1170 : ShortTree := (PL 4 2)
private theorem t1170_ok : checkShortTree certSigmaS10Tbl st_676 1 T [T,T] t1170 = true := rfl
private def t1158 : ShortTree := SN (some h1159) t1160 t1170
private theorem t1158_ok : checkShortTree certSigmaS10Tbl st_676 1 T [T] t1158 = true := checkShortTree_node_of h1159_ok t1160_ok t1170_ok
private def t1156 : ShortTree := SN none t1157 t1158
private theorem t1156_ok : checkShortTree certSigmaS10Tbl st_676 1 T [] t1156 = true := checkShortTree_node_of rfl t1157_ok t1158_ok
private theorem st_676_ok : ∃ st mv, certSigmaS10Tbl.get 676 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_676) (mv := MF 1 T (LS (SW 1179 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) t1156) rfl (checkSigmaMove_freeze_of rfl rfl t1156_ok)

private def st_677 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 0)
private def t1172 : ShortTree := (SN (some (HS (SW 1193 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PL 1 1) (SN (some (HS (SW 1194 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PL 6 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1195 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 6 2) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t1172_ok : checkShortTree certSigmaS10Tbl st_677 2 T [F] t1172 = true := rfl
private def h1174 : HereWit := (DF 6)
private theorem h1174_ok : checkHereWit certSigmaS10Tbl st_677 2 [T] h1174 = true := rfl
private def h1176 : HereWit := (DF 6)
private theorem h1176_ok : checkHereWit certSigmaS10Tbl st_677 2 [T,F] h1176 = true := rfl
private def h1178 : HereWit := (HS (SW 1196 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))
private theorem h1178_ok : checkHereWit certSigmaS10Tbl st_677 2 [T,F,F] h1178 = true := rfl
private def t1179 : ShortTree := PF
private theorem t1179_ok : checkShortTree certSigmaS10Tbl st_677 2 T [T,F,F,F] t1179 = true := rfl
private def h1181 : HereWit := (HS (SW 1197 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))
private theorem h1181_ok : checkHereWit certSigmaS10Tbl st_677 2 [T,F,F,T] h1181 = true := rfl
private def t1182 : ShortTree := (SN (some (HS (SW 1198 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PL 1 1) (SN (some (HS (SW 1199 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1200 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (HS (SW 1201 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PL 6 2) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t1182_ok : checkShortTree certSigmaS10Tbl st_677 2 T [T,F,F,T,F] t1182 = true := rfl
private def t1183 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1202 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1203 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) PF (SN (some (DF 1)) (SL (HS (SW 1204 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (PL 1 1))) PF) PF)) PF) PF)
private theorem t1183_ok : checkShortTree certSigmaS10Tbl st_677 2 T [T,F,F,T,T] t1183 = true := rfl
private def t1180 : ShortTree := SN (some h1181) t1182 t1183
private theorem t1180_ok : checkShortTree certSigmaS10Tbl st_677 2 T [T,F,F,T] t1180 = true := checkShortTree_node_of h1181_ok t1182_ok t1183_ok
private def t1177 : ShortTree := SN (some h1178) t1179 t1180
private theorem t1177_ok : checkShortTree certSigmaS10Tbl st_677 2 T [T,F,F] t1177 = true := checkShortTree_node_of h1178_ok t1179_ok t1180_ok
private def t1184 : ShortTree := (PL 6 2)
private theorem t1184_ok : checkShortTree certSigmaS10Tbl st_677 2 T [T,F,T] t1184 = true := rfl
private def t1175 : ShortTree := SN (some h1176) t1177 t1184
private theorem t1175_ok : checkShortTree certSigmaS10Tbl st_677 2 T [T,F] t1175 = true := checkShortTree_node_of h1176_ok t1177_ok t1184_ok
private def t1185 : ShortTree := (PL 6 2)
private theorem t1185_ok : checkShortTree certSigmaS10Tbl st_677 2 T [T,T] t1185 = true := rfl
private def t1173 : ShortTree := SN (some h1174) t1175 t1185
private theorem t1173_ok : checkShortTree certSigmaS10Tbl st_677 2 T [T] t1173 = true := checkShortTree_node_of h1174_ok t1175_ok t1185_ok
private def t1171 : ShortTree := SN none t1172 t1173
private theorem t1171_ok : checkShortTree certSigmaS10Tbl st_677 2 T [] t1171 = true := checkShortTree_node_of rfl t1172_ok t1173_ok
private theorem st_677_ok : ∃ st mv, certSigmaS10Tbl.get 677 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_677) (mv := MF 2 T (LS (SW 1192 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) t1171) rfl (checkSigmaMove_freeze_of rfl rfl t1171_ok)

private def st_678 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 0)
private def t1187 : ShortTree := (SN (some (HS (SW 1206 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))) (PL 0 1) (SN (some (HS (SW 1207 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))) (PL 3 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1208 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 3 2) (PL 0 1)) (PL 0 1))) PF) PF)))
private theorem t1187_ok : checkShortTree certSigmaS10Tbl st_678 1 T [F] t1187 = true := rfl
private def h1189 : HereWit := (DF 3)
private theorem h1189_ok : checkHereWit certSigmaS10Tbl st_678 1 [T] h1189 = true := rfl
private def h1191 : HereWit := (DF 3)
private theorem h1191_ok : checkHereWit certSigmaS10Tbl st_678 1 [T,F] h1191 = true := rfl
private def h1193 : HereWit := (HS (SW 1209 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))
private theorem h1193_ok : checkHereWit certSigmaS10Tbl st_678 1 [T,F,F] h1193 = true := rfl
private def t1194 : ShortTree := PF
private theorem t1194_ok : checkShortTree certSigmaS10Tbl st_678 1 T [T,F,F,F] t1194 = true := rfl
private def h1196 : HereWit := (HS (SW 1210 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))
private theorem h1196_ok : checkHereWit certSigmaS10Tbl st_678 1 [T,F,F,T] h1196 = true := rfl
private def t1197 : ShortTree := (SN (some (HS (SW 1211 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))) (PL 0 1) (SN (some (HS (SW 1212 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1213 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))) PF (SN (some (HS (SW 1214 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))) (PL 3 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t1197_ok : checkShortTree certSigmaS10Tbl st_678 1 T [T,F,F,T,F] t1197 = true := rfl
private def t1198 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1215 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1216 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))) PF (SN (some (DF 0)) (SL (HS (SW 1217 0 2 3 0 [2,0,1,3,5,6,4,7,9,8]))) (PL 0 1))) PF) PF)) PF) PF)
private theorem t1198_ok : checkShortTree certSigmaS10Tbl st_678 1 T [T,F,F,T,T] t1198 = true := rfl
private def t1195 : ShortTree := SN (some h1196) t1197 t1198
private theorem t1195_ok : checkShortTree certSigmaS10Tbl st_678 1 T [T,F,F,T] t1195 = true := checkShortTree_node_of h1196_ok t1197_ok t1198_ok
private def t1192 : ShortTree := SN (some h1193) t1194 t1195
private theorem t1192_ok : checkShortTree certSigmaS10Tbl st_678 1 T [T,F,F] t1192 = true := checkShortTree_node_of h1193_ok t1194_ok t1195_ok
private def t1199 : ShortTree := (PL 3 2)
private theorem t1199_ok : checkShortTree certSigmaS10Tbl st_678 1 T [T,F,T] t1199 = true := rfl
private def t1190 : ShortTree := SN (some h1191) t1192 t1199
private theorem t1190_ok : checkShortTree certSigmaS10Tbl st_678 1 T [T,F] t1190 = true := checkShortTree_node_of h1191_ok t1192_ok t1199_ok
private def t1200 : ShortTree := (PL 3 2)
private theorem t1200_ok : checkShortTree certSigmaS10Tbl st_678 1 T [T,T] t1200 = true := rfl
private def t1188 : ShortTree := SN (some h1189) t1190 t1200
private theorem t1188_ok : checkShortTree certSigmaS10Tbl st_678 1 T [T] t1188 = true := checkShortTree_node_of h1189_ok t1190_ok t1200_ok
private def t1186 : ShortTree := SN none t1187 t1188
private theorem t1186_ok : checkShortTree certSigmaS10Tbl st_678 1 T [] t1186 = true := checkShortTree_node_of rfl t1187_ok t1188_ok
private theorem st_678_ok : ∃ st mv, certSigmaS10Tbl.get 678 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_678) (mv := MF 1 T (LS (SW 1205 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) t1186) rfl (checkSigmaMove_freeze_of rfl rfl t1186_ok)

theorem sigmaS10P9_ok :
    ∀ i, 595 ≤ i → i < 679 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 637
  · 
    by_cases h1 : i < 616
    · 
      by_cases h2 : i < 605
      · 
        by_cases h3 : i < 600
        · 
          by_cases h4 : i < 597
          · 
            by_cases h5 : i < 596
            · exact (by omega : 595 = i) ▸ st_595_ok
            · exact (by omega : 596 = i) ▸ st_596_ok
          · 
            by_cases h6 : i < 598
            · exact (by omega : 597 = i) ▸ st_597_ok
            · 
              by_cases h7 : i < 599
              · exact (by omega : 598 = i) ▸ st_598_ok
              · exact (by omega : 599 = i) ▸ st_599_ok
        · 
          by_cases h8 : i < 602
          · 
            by_cases h9 : i < 601
            · exact (by omega : 600 = i) ▸ st_600_ok
            · exact (by omega : 601 = i) ▸ st_601_ok
          · 
            by_cases h10 : i < 603
            · exact (by omega : 602 = i) ▸ st_602_ok
            · 
              by_cases h11 : i < 604
              · exact (by omega : 603 = i) ▸ st_603_ok
              · exact (by omega : 604 = i) ▸ st_604_ok
      · 
        by_cases h12 : i < 610
        · 
          by_cases h13 : i < 607
          · 
            by_cases h14 : i < 606
            · exact (by omega : 605 = i) ▸ st_605_ok
            · exact (by omega : 606 = i) ▸ st_606_ok
          · 
            by_cases h15 : i < 608
            · exact (by omega : 607 = i) ▸ st_607_ok
            · 
              by_cases h16 : i < 609
              · exact (by omega : 608 = i) ▸ st_608_ok
              · exact (by omega : 609 = i) ▸ st_609_ok
        · 
          by_cases h17 : i < 613
          · 
            by_cases h18 : i < 611
            · exact (by omega : 610 = i) ▸ st_610_ok
            · 
              by_cases h19 : i < 612
              · exact (by omega : 611 = i) ▸ st_611_ok
              · exact (by omega : 612 = i) ▸ st_612_ok
          · 
            by_cases h20 : i < 614
            · exact (by omega : 613 = i) ▸ st_613_ok
            · 
              by_cases h21 : i < 615
              · exact (by omega : 614 = i) ▸ st_614_ok
              · exact (by omega : 615 = i) ▸ st_615_ok
    · 
      by_cases h22 : i < 626
      · 
        by_cases h23 : i < 621
        · 
          by_cases h24 : i < 618
          · 
            by_cases h25 : i < 617
            · exact (by omega : 616 = i) ▸ st_616_ok
            · exact (by omega : 617 = i) ▸ st_617_ok
          · 
            by_cases h26 : i < 619
            · exact (by omega : 618 = i) ▸ st_618_ok
            · 
              by_cases h27 : i < 620
              · exact (by omega : 619 = i) ▸ st_619_ok
              · exact (by omega : 620 = i) ▸ st_620_ok
        · 
          by_cases h28 : i < 623
          · 
            by_cases h29 : i < 622
            · exact (by omega : 621 = i) ▸ st_621_ok
            · exact (by omega : 622 = i) ▸ st_622_ok
          · 
            by_cases h30 : i < 624
            · exact (by omega : 623 = i) ▸ st_623_ok
            · 
              by_cases h31 : i < 625
              · exact (by omega : 624 = i) ▸ st_624_ok
              · exact (by omega : 625 = i) ▸ st_625_ok
      · 
        by_cases h32 : i < 631
        · 
          by_cases h33 : i < 628
          · 
            by_cases h34 : i < 627
            · exact (by omega : 626 = i) ▸ st_626_ok
            · exact (by omega : 627 = i) ▸ st_627_ok
          · 
            by_cases h35 : i < 629
            · exact (by omega : 628 = i) ▸ st_628_ok
            · 
              by_cases h36 : i < 630
              · exact (by omega : 629 = i) ▸ st_629_ok
              · exact (by omega : 630 = i) ▸ st_630_ok
        · 
          by_cases h37 : i < 634
          · 
            by_cases h38 : i < 632
            · exact (by omega : 631 = i) ▸ st_631_ok
            · 
              by_cases h39 : i < 633
              · exact (by omega : 632 = i) ▸ st_632_ok
              · exact (by omega : 633 = i) ▸ st_633_ok
          · 
            by_cases h40 : i < 635
            · exact (by omega : 634 = i) ▸ st_634_ok
            · 
              by_cases h41 : i < 636
              · exact (by omega : 635 = i) ▸ st_635_ok
              · exact (by omega : 636 = i) ▸ st_636_ok
  · 
    by_cases h42 : i < 658
    · 
      by_cases h43 : i < 647
      · 
        by_cases h44 : i < 642
        · 
          by_cases h45 : i < 639
          · 
            by_cases h46 : i < 638
            · exact (by omega : 637 = i) ▸ st_637_ok
            · exact (by omega : 638 = i) ▸ st_638_ok
          · 
            by_cases h47 : i < 640
            · exact (by omega : 639 = i) ▸ st_639_ok
            · 
              by_cases h48 : i < 641
              · exact (by omega : 640 = i) ▸ st_640_ok
              · exact (by omega : 641 = i) ▸ st_641_ok
        · 
          by_cases h49 : i < 644
          · 
            by_cases h50 : i < 643
            · exact (by omega : 642 = i) ▸ st_642_ok
            · exact (by omega : 643 = i) ▸ st_643_ok
          · 
            by_cases h51 : i < 645
            · exact (by omega : 644 = i) ▸ st_644_ok
            · 
              by_cases h52 : i < 646
              · exact (by omega : 645 = i) ▸ st_645_ok
              · exact (by omega : 646 = i) ▸ st_646_ok
      · 
        by_cases h53 : i < 652
        · 
          by_cases h54 : i < 649
          · 
            by_cases h55 : i < 648
            · exact (by omega : 647 = i) ▸ st_647_ok
            · exact (by omega : 648 = i) ▸ st_648_ok
          · 
            by_cases h56 : i < 650
            · exact (by omega : 649 = i) ▸ st_649_ok
            · 
              by_cases h57 : i < 651
              · exact (by omega : 650 = i) ▸ st_650_ok
              · exact (by omega : 651 = i) ▸ st_651_ok
        · 
          by_cases h58 : i < 655
          · 
            by_cases h59 : i < 653
            · exact (by omega : 652 = i) ▸ st_652_ok
            · 
              by_cases h60 : i < 654
              · exact (by omega : 653 = i) ▸ st_653_ok
              · exact (by omega : 654 = i) ▸ st_654_ok
          · 
            by_cases h61 : i < 656
            · exact (by omega : 655 = i) ▸ st_655_ok
            · 
              by_cases h62 : i < 657
              · exact (by omega : 656 = i) ▸ st_656_ok
              · exact (by omega : 657 = i) ▸ st_657_ok
    · 
      by_cases h63 : i < 668
      · 
        by_cases h64 : i < 663
        · 
          by_cases h65 : i < 660
          · 
            by_cases h66 : i < 659
            · exact (by omega : 658 = i) ▸ st_658_ok
            · exact (by omega : 659 = i) ▸ st_659_ok
          · 
            by_cases h67 : i < 661
            · exact (by omega : 660 = i) ▸ st_660_ok
            · 
              by_cases h68 : i < 662
              · exact (by omega : 661 = i) ▸ st_661_ok
              · exact (by omega : 662 = i) ▸ st_662_ok
        · 
          by_cases h69 : i < 665
          · 
            by_cases h70 : i < 664
            · exact (by omega : 663 = i) ▸ st_663_ok
            · exact (by omega : 664 = i) ▸ st_664_ok
          · 
            by_cases h71 : i < 666
            · exact (by omega : 665 = i) ▸ st_665_ok
            · 
              by_cases h72 : i < 667
              · exact (by omega : 666 = i) ▸ st_666_ok
              · exact (by omega : 667 = i) ▸ st_667_ok
      · 
        by_cases h73 : i < 673
        · 
          by_cases h74 : i < 670
          · 
            by_cases h75 : i < 669
            · exact (by omega : 668 = i) ▸ st_668_ok
            · exact (by omega : 669 = i) ▸ st_669_ok
          · 
            by_cases h76 : i < 671
            · exact (by omega : 670 = i) ▸ st_670_ok
            · 
              by_cases h77 : i < 672
              · exact (by omega : 671 = i) ▸ st_671_ok
              · exact (by omega : 672 = i) ▸ st_672_ok
        · 
          by_cases h78 : i < 676
          · 
            by_cases h79 : i < 674
            · exact (by omega : 673 = i) ▸ st_673_ok
            · 
              by_cases h80 : i < 675
              · exact (by omega : 674 = i) ▸ st_674_ok
              · exact (by omega : 675 = i) ▸ st_675_ok
          · 
            by_cases h81 : i < 677
            · exact (by omega : 676 = i) ▸ st_676_ok
            · 
              by_cases h82 : i < 678
              · exact (by omega : 677 = i) ▸ st_677_ok
              · exact (by omega : 678 = i) ▸ st_678_ok

end SigmaS10P9

end XYXAvoid
