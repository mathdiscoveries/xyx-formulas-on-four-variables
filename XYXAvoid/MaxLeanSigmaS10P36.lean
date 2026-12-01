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
# Pure-Kernel `W_sigma` Verification Part 36 for `S10` (states 3228..3325)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P36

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

private def st_3228 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F]),(SF [3,1,3] [[F],[F]] [] [F]),(SF [3,2,3] [[F],[F]] [] [F])] 15)
private def d0_tl : List DesubTree := [(DR 0)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 A0 0 F 8 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 7) 1 T 7 d1_tl = true := rfl
private def d2_tl : List DesubTree := [(DG 5 1)]
private theorem d2_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 6) 3 F 8 d2_tl = true := rfl
private def d3_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d3_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 7) 2 T 7 d3_tl = true := rfl
private def d4_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 679 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]
private theorem d4_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 7).setS 1 6).setP 3 7).setS 2 6) 1 F 0 d4_tl = true := rfl
private def d4 : DesubTree := BP 1 d4_tl
private theorem d4_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 7).setS 1 6).setP 3 7).setS 2 6) d4 = true := checkDesubTree_branchP_of rfl d4_tl_ok
private def d3_l6 : List DesubTree := d4 :: d3_tl
private theorem d3_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 7) 2 T 6 d3_l6 = true := checkDesubChildren_cons_of d4_ok d3_tl_ok
private def d5 : DesubTree := (DG 1 0)
private theorem d5_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 7).setS 1 6).setP 3 7).setS 2 5) d5 = true := rfl
private def d3_l5 : List DesubTree := d5 :: d3_l6
private theorem d3_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 7) 2 T 5 d3_l5 = true := checkDesubChildren_cons_of d5_ok d3_l6_ok
private def d6 : DesubTree := (DG 1 0)
private theorem d6_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 7).setS 1 6).setP 3 7).setS 2 4) d6 = true := rfl
private def d3_l4 : List DesubTree := d6 :: d3_l5
private theorem d3_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 7) 2 T 4 d3_l4 = true := checkDesubChildren_cons_of d6_ok d3_l5_ok
private def d7 : DesubTree := (DG 1 0)
private theorem d7_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 7).setS 1 6).setP 3 7).setS 2 3) d7 = true := rfl
private def d3_l3 : List DesubTree := d7 :: d3_l4
private theorem d3_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 7) 2 T 3 d3_l3 = true := checkDesubChildren_cons_of d7_ok d3_l4_ok
private def d8 : DesubTree := (DG 1 0)
private theorem d8_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 7).setS 1 6).setP 3 7).setS 2 2) d8 = true := rfl
private def d3_l2 : List DesubTree := d8 :: d3_l3
private theorem d3_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 7) 2 T 2 d3_l2 = true := checkDesubChildren_cons_of d8_ok d3_l3_ok
private def d9 : DesubTree := (DG 1 0)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 7).setS 1 6).setP 3 7).setS 2 1) d9 = true := rfl
private def d3_l1 : List DesubTree := d9 :: d3_l2
private theorem d3_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 7) 2 T 1 d3_l1 = true := checkDesubChildren_cons_of d9_ok d3_l2_ok
private def d10 : DesubTree := (DG 1 0)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 7).setS 1 6).setP 3 7).setS 2 0) d10 = true := rfl
private def d3_l0 : List DesubTree := d10 :: d3_l1
private theorem d3_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 7) 2 T 0 d3_l0 = true := checkDesubChildren_cons_of d10_ok d3_l1_ok
private def d3 : DesubTree := BS 2 d3_l0
private theorem d3_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 7) d3 = true := checkDesubTree_branchS_of rfl d3_l0_ok
private def d2_l7 : List DesubTree := d3 :: d2_tl
private theorem d2_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 6) 3 F 7 d2_l7 = true := checkDesubChildren_cons_of d3_ok d2_tl_ok
private def d11 : DesubTree := (DG 5 1)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 6) d11 = true := rfl
private def d2_l6 : List DesubTree := d11 :: d2_l7
private theorem d2_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 6) 3 F 6 d2_l6 = true := checkDesubChildren_cons_of d11_ok d2_l7_ok
private def d12 : DesubTree := (DG 5 1)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 5) d12 = true := rfl
private def d2_l5 : List DesubTree := d12 :: d2_l6
private theorem d2_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 6) 3 F 5 d2_l5 = true := checkDesubChildren_cons_of d12_ok d2_l6_ok
private def d13 : DesubTree := (DG 5 1)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 4) d13 = true := rfl
private def d2_l4 : List DesubTree := d13 :: d2_l5
private theorem d2_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 6) 3 F 4 d2_l4 = true := checkDesubChildren_cons_of d13_ok d2_l5_ok
private def d14 : DesubTree := (DG 5 1)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 3) d14 = true := rfl
private def d2_l3 : List DesubTree := d14 :: d2_l4
private theorem d2_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 6) 3 F 3 d2_l3 = true := checkDesubChildren_cons_of d14_ok d2_l4_ok
private def d15 : DesubTree := (DG 5 1)
private theorem d15_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 2) d15 = true := rfl
private def d2_l2 : List DesubTree := d15 :: d2_l3
private theorem d2_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 6) 3 F 2 d2_l2 = true := checkDesubChildren_cons_of d15_ok d2_l3_ok
private def d16 : DesubTree := (DG 5 1)
private theorem d16_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 1) d16 = true := rfl
private def d2_l1 : List DesubTree := d16 :: d2_l2
private theorem d2_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 6) 3 F 1 d2_l1 = true := checkDesubChildren_cons_of d16_ok d2_l2_ok
private def d17 : DesubTree := (DG 5 1)
private theorem d17_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 7).setS 1 6).setP 3 0) d17 = true := rfl
private def d2_l0 : List DesubTree := d17 :: d2_l1
private theorem d2_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 6) 3 F 0 d2_l0 = true := checkDesubChildren_cons_of d17_ok d2_l1_ok
private def d2 : DesubTree := BP 3 d2_l0
private theorem d2_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 6) d2 = true := checkDesubTree_branchP_of rfl d2_l0_ok
private def d1_l6 : List DesubTree := d2 :: d1_tl
private theorem d1_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 7) 1 T 6 d1_l6 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d18 : DesubTree := (DG 0 0)
private theorem d18_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 5) d18 = true := rfl
private def d1_l5 : List DesubTree := d18 :: d1_l6
private theorem d1_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 7) 1 T 5 d1_l5 = true := checkDesubChildren_cons_of d18_ok d1_l6_ok
private def d19 : DesubTree := (DG 0 0)
private theorem d19_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 4) d19 = true := rfl
private def d1_l4 : List DesubTree := d19 :: d1_l5
private theorem d1_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 7) 1 T 4 d1_l4 = true := checkDesubChildren_cons_of d19_ok d1_l5_ok
private def d20 : DesubTree := (DG 0 0)
private theorem d20_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 3) d20 = true := rfl
private def d1_l3 : List DesubTree := d20 :: d1_l4
private theorem d1_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 7) 1 T 3 d1_l3 = true := checkDesubChildren_cons_of d20_ok d1_l4_ok
private def d21 : DesubTree := (DG 0 0)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 2) d21 = true := rfl
private def d1_l2 : List DesubTree := d21 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 7) 1 T 2 d1_l2 = true := checkDesubChildren_cons_of d21_ok d1_l3_ok
private def d22 : DesubTree := (DG 0 0)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 1) d22 = true := rfl
private def d1_l1 : List DesubTree := d22 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 7) 1 T 1 d1_l1 = true := checkDesubChildren_cons_of d22_ok d1_l2_ok
private def d23 : DesubTree := (DG 0 0)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 7).setS 1 0) d23 = true := rfl
private def d1_l0 : List DesubTree := d23 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 7) 1 T 0 d1_l0 = true := checkDesubChildren_cons_of d23_ok d1_l1_ok
private def d1 : DesubTree := BS 1 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS10Tbl st_3228 (A0.setP 0 7) d1 = true := checkDesubTree_branchS_of rfl d1_l0_ok
private def d0_l7 : List DesubTree := d1 :: d0_tl
private theorem d0_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 A0 0 F 7 d0_l7 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d24_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d24_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 6) 1 T 3 d24_tl = true := rfl
private def d25_tl : List DesubTree := [(DG 5 1),(DG 5 1)]
private theorem d25_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 2) 3 F 7 d25_tl = true := rfl
private def d26_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d26_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 6) 2 T 3 d26_tl = true := rfl
private def d27_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3)]
private theorem d27_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 6).setS 1 2).setP 3 6).setS 2 2) 1 F 0 d27_tl = true := rfl
private def d27 : DesubTree := BP 1 d27_tl
private theorem d27_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 6).setS 1 2).setP 3 6).setS 2 2) d27 = true := checkDesubTree_branchP_of rfl d27_tl_ok
private def d26_l2 : List DesubTree := d27 :: d26_tl
private theorem d26_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 6) 2 T 2 d26_l2 = true := checkDesubChildren_cons_of d27_ok d26_tl_ok
private def d28 : DesubTree := (DG 1 0)
private theorem d28_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 6).setS 1 2).setP 3 6).setS 2 1) d28 = true := rfl
private def d26_l1 : List DesubTree := d28 :: d26_l2
private theorem d26_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 6) 2 T 1 d26_l1 = true := checkDesubChildren_cons_of d28_ok d26_l2_ok
private def d29 : DesubTree := (DG 1 0)
private theorem d29_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 6).setS 1 2).setP 3 6).setS 2 0) d29 = true := rfl
private def d26_l0 : List DesubTree := d29 :: d26_l1
private theorem d26_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 6) 2 T 0 d26_l0 = true := checkDesubChildren_cons_of d29_ok d26_l1_ok
private def d26 : DesubTree := BS 2 d26_l0
private theorem d26_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 6) d26 = true := checkDesubTree_branchS_of rfl d26_l0_ok
private def d25_l6 : List DesubTree := d26 :: d25_tl
private theorem d25_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 2) 3 F 6 d25_l6 = true := checkDesubChildren_cons_of d26_ok d25_tl_ok
private def d30 : DesubTree := (DG 5 1)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 5) d30 = true := rfl
private def d25_l5 : List DesubTree := d30 :: d25_l6
private theorem d25_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 2) 3 F 5 d25_l5 = true := checkDesubChildren_cons_of d30_ok d25_l6_ok
private def d31 : DesubTree := (DG 5 1)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 4) d31 = true := rfl
private def d25_l4 : List DesubTree := d31 :: d25_l5
private theorem d25_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 2) 3 F 4 d25_l4 = true := checkDesubChildren_cons_of d31_ok d25_l5_ok
private def d32 : DesubTree := (DG 5 1)
private theorem d32_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 3) d32 = true := rfl
private def d25_l3 : List DesubTree := d32 :: d25_l4
private theorem d25_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 2) 3 F 3 d25_l3 = true := checkDesubChildren_cons_of d32_ok d25_l4_ok
private def d33 : DesubTree := (DG 5 1)
private theorem d33_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 2) d33 = true := rfl
private def d25_l2 : List DesubTree := d33 :: d25_l3
private theorem d25_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 2) 3 F 2 d25_l2 = true := checkDesubChildren_cons_of d33_ok d25_l3_ok
private def d34 : DesubTree := (DG 5 1)
private theorem d34_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 1) d34 = true := rfl
private def d25_l1 : List DesubTree := d34 :: d25_l2
private theorem d25_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 2) 3 F 1 d25_l1 = true := checkDesubChildren_cons_of d34_ok d25_l2_ok
private def d35 : DesubTree := (DG 5 1)
private theorem d35_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 6).setS 1 2).setP 3 0) d35 = true := rfl
private def d25_l0 : List DesubTree := d35 :: d25_l1
private theorem d25_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 2) 3 F 0 d25_l0 = true := checkDesubChildren_cons_of d35_ok d25_l1_ok
private def d25 : DesubTree := BP 3 d25_l0
private theorem d25_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 2) d25 = true := checkDesubTree_branchP_of rfl d25_l0_ok
private def d24_l2 : List DesubTree := d25 :: d24_tl
private theorem d24_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 6) 1 T 2 d24_l2 = true := checkDesubChildren_cons_of d25_ok d24_tl_ok
private def d36 : DesubTree := (DG 0 0)
private theorem d36_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 1) d36 = true := rfl
private def d24_l1 : List DesubTree := d36 :: d24_l2
private theorem d24_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 6) 1 T 1 d24_l1 = true := checkDesubChildren_cons_of d36_ok d24_l2_ok
private def d37 : DesubTree := (DG 0 0)
private theorem d37_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 6).setS 1 0) d37 = true := rfl
private def d24_l0 : List DesubTree := d37 :: d24_l1
private theorem d24_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 6) 1 T 0 d24_l0 = true := checkDesubChildren_cons_of d37_ok d24_l1_ok
private def d24 : DesubTree := BS 1 d24_l0
private theorem d24_ok : checkDesubTree certSigmaS10Tbl st_3228 (A0.setP 0 6) d24 = true := checkDesubTree_branchS_of rfl d24_l0_ok
private def d0_l6 : List DesubTree := d24 :: d0_l7
private theorem d0_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 A0 0 F 6 d0_l6 = true := checkDesubChildren_cons_of d24_ok d0_l7_ok
private def d38 : DesubTree := (DR 0)
private theorem d38_ok : checkDesubTree certSigmaS10Tbl st_3228 (A0.setP 0 5) d38 = true := rfl
private def d0_l5 : List DesubTree := d38 :: d0_l6
private theorem d0_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 A0 0 F 5 d0_l5 = true := checkDesubChildren_cons_of d38_ok d0_l6_ok
private def d39 : DesubTree := (DR 0)
private theorem d39_ok : checkDesubTree certSigmaS10Tbl st_3228 (A0.setP 0 4) d39 = true := rfl
private def d0_l4 : List DesubTree := d39 :: d0_l5
private theorem d0_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 A0 0 F 4 d0_l4 = true := checkDesubChildren_cons_of d39_ok d0_l5_ok
private def d40_tl : List DesubTree := [(DG 0 0)]
private theorem d40_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 10 d40_tl = true := rfl
private def d41_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d41_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 9) 3 F 4 d41_tl = true := rfl
private def d42_tl : List DesubTree := [(DG 1 0)]
private theorem d42_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 10 d42_tl = true := rfl
private def d43_tl : List DesubTree := [(DG 4 0),(DG 4 0),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]
private theorem d43_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 9) 1 F 0 d43_tl = true := rfl
private def d43 : DesubTree := BP 1 d43_tl
private theorem d43_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 9) d43 = true := checkDesubTree_branchP_of rfl d43_tl_ok
private def d42_l9 : List DesubTree := d43 :: d42_tl
private theorem d42_l9_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 9 d42_l9 = true := checkDesubChildren_cons_of d43_ok d42_tl_ok
private def d44 : DesubTree := (DG 1 0)
private theorem d44_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 8) d44 = true := rfl
private def d42_l8 : List DesubTree := d44 :: d42_l9
private theorem d42_l8_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 8 d42_l8 = true := checkDesubChildren_cons_of d44_ok d42_l9_ok
private def d45 : DesubTree := (DG 1 0)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 7) d45 = true := rfl
private def d42_l7 : List DesubTree := d45 :: d42_l8
private theorem d42_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 7 d42_l7 = true := checkDesubChildren_cons_of d45_ok d42_l8_ok
private def d46 : DesubTree := (DG 1 0)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 6) d46 = true := rfl
private def d42_l6 : List DesubTree := d46 :: d42_l7
private theorem d42_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 6 d42_l6 = true := checkDesubChildren_cons_of d46_ok d42_l7_ok
private def d47 : DesubTree := (DG 1 0)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 5) d47 = true := rfl
private def d42_l5 : List DesubTree := d47 :: d42_l6
private theorem d42_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 5 d42_l5 = true := checkDesubChildren_cons_of d47_ok d42_l6_ok
private def d48 : DesubTree := (DG 1 0)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 4) d48 = true := rfl
private def d42_l4 : List DesubTree := d48 :: d42_l5
private theorem d42_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 4 d42_l4 = true := checkDesubChildren_cons_of d48_ok d42_l5_ok
private def d49 : DesubTree := (DG 1 0)
private theorem d49_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 3) d49 = true := rfl
private def d42_l3 : List DesubTree := d49 :: d42_l4
private theorem d42_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 3 d42_l3 = true := checkDesubChildren_cons_of d49_ok d42_l4_ok
private def d50 : DesubTree := (DG 1 0)
private theorem d50_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 2) d50 = true := rfl
private def d42_l2 : List DesubTree := d50 :: d42_l3
private theorem d42_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 2 d42_l2 = true := checkDesubChildren_cons_of d50_ok d42_l3_ok
private def d51 : DesubTree := (DG 1 0)
private theorem d51_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 1) d51 = true := rfl
private def d42_l1 : List DesubTree := d51 :: d42_l2
private theorem d42_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 1 d42_l1 = true := checkDesubChildren_cons_of d51_ok d42_l2_ok
private def d52 : DesubTree := (DG 1 0)
private theorem d52_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 3).setS 1 9).setP 3 3).setS 2 0) d52 = true := rfl
private def d42_l0 : List DesubTree := d52 :: d42_l1
private theorem d42_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) 2 T 0 d42_l0 = true := checkDesubChildren_cons_of d52_ok d42_l1_ok
private def d42 : DesubTree := BS 2 d42_l0
private theorem d42_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 3) d42 = true := checkDesubTree_branchS_of rfl d42_l0_ok
private def d41_l3 : List DesubTree := d42 :: d41_tl
private theorem d41_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 9) 3 F 3 d41_l3 = true := checkDesubChildren_cons_of d42_ok d41_tl_ok
private def d53 : DesubTree := (DG 5 1)
private theorem d53_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 2) d53 = true := rfl
private def d41_l2 : List DesubTree := d53 :: d41_l3
private theorem d41_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 9) 3 F 2 d41_l2 = true := checkDesubChildren_cons_of d53_ok d41_l3_ok
private def d54 : DesubTree := (DG 5 1)
private theorem d54_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 1) d54 = true := rfl
private def d41_l1 : List DesubTree := d54 :: d41_l2
private theorem d41_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 9) 3 F 1 d41_l1 = true := checkDesubChildren_cons_of d54_ok d41_l2_ok
private def d55 : DesubTree := (DG 5 1)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 3).setS 1 9).setP 3 0) d55 = true := rfl
private def d41_l0 : List DesubTree := d55 :: d41_l1
private theorem d41_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 9) 3 F 0 d41_l0 = true := checkDesubChildren_cons_of d55_ok d41_l1_ok
private def d41 : DesubTree := BP 3 d41_l0
private theorem d41_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 9) d41 = true := checkDesubTree_branchP_of rfl d41_l0_ok
private def d40_l9 : List DesubTree := d41 :: d40_tl
private theorem d40_l9_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 9 d40_l9 = true := checkDesubChildren_cons_of d41_ok d40_tl_ok
private def d56 : DesubTree := (DG 0 0)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 8) d56 = true := rfl
private def d40_l8 : List DesubTree := d56 :: d40_l9
private theorem d40_l8_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 8 d40_l8 = true := checkDesubChildren_cons_of d56_ok d40_l9_ok
private def d57 : DesubTree := (DG 0 0)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 7) d57 = true := rfl
private def d40_l7 : List DesubTree := d57 :: d40_l8
private theorem d40_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 7 d40_l7 = true := checkDesubChildren_cons_of d57_ok d40_l8_ok
private def d58 : DesubTree := (DG 0 0)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 6) d58 = true := rfl
private def d40_l6 : List DesubTree := d58 :: d40_l7
private theorem d40_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 6 d40_l6 = true := checkDesubChildren_cons_of d58_ok d40_l7_ok
private def d59 : DesubTree := (DG 0 0)
private theorem d59_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 5) d59 = true := rfl
private def d40_l5 : List DesubTree := d59 :: d40_l6
private theorem d40_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 5 d40_l5 = true := checkDesubChildren_cons_of d59_ok d40_l6_ok
private def d60 : DesubTree := (DG 0 0)
private theorem d60_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 4) d60 = true := rfl
private def d40_l4 : List DesubTree := d60 :: d40_l5
private theorem d40_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 4 d40_l4 = true := checkDesubChildren_cons_of d60_ok d40_l5_ok
private def d61 : DesubTree := (DG 0 0)
private theorem d61_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 3) d61 = true := rfl
private def d40_l3 : List DesubTree := d61 :: d40_l4
private theorem d40_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 3 d40_l3 = true := checkDesubChildren_cons_of d61_ok d40_l4_ok
private def d62 : DesubTree := (DG 0 0)
private theorem d62_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 2) d62 = true := rfl
private def d40_l2 : List DesubTree := d62 :: d40_l3
private theorem d40_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 2 d40_l2 = true := checkDesubChildren_cons_of d62_ok d40_l3_ok
private def d63 : DesubTree := (DG 0 0)
private theorem d63_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 1) d63 = true := rfl
private def d40_l1 : List DesubTree := d63 :: d40_l2
private theorem d40_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 1 d40_l1 = true := checkDesubChildren_cons_of d63_ok d40_l2_ok
private def d64 : DesubTree := (DG 0 0)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 3).setS 1 0) d64 = true := rfl
private def d40_l0 : List DesubTree := d64 :: d40_l1
private theorem d40_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 3) 1 T 0 d40_l0 = true := checkDesubChildren_cons_of d64_ok d40_l1_ok
private def d40 : DesubTree := BS 1 d40_l0
private theorem d40_ok : checkDesubTree certSigmaS10Tbl st_3228 (A0.setP 0 3) d40 = true := checkDesubTree_branchS_of rfl d40_l0_ok
private def d0_l3 : List DesubTree := d40 :: d0_l4
private theorem d0_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 A0 0 F 3 d0_l3 = true := checkDesubChildren_cons_of d40_ok d0_l4_ok
private def d65 : DesubTree := (DR 0)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl st_3228 (A0.setP 0 2) d65 = true := rfl
private def d0_l2 : List DesubTree := d65 :: d0_l3
private theorem d0_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 A0 0 F 2 d0_l2 = true := checkDesubChildren_cons_of d65_ok d0_l3_ok
private def d66_tl : List DesubTree := []
private theorem d66_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 11 d66_tl = true := rfl
private def d67_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d67_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 10) 3 F 2 d67_tl = true := rfl
private def d68_tl : List DesubTree := []
private theorem d68_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 11 d68_tl = true := rfl
private def d69_tl : List DesubTree := [(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]
private theorem d69_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10) 1 F 2 d69_tl = true := rfl
private def d70_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 668 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d70_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) 0 T 9 d70_tl = true := rfl
private def d71 : DesubTree := (BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 665 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 0),(DN (SW 666 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d71_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1).setS 0 8) d71 = true := rfl
private def d70_l8 : List DesubTree := d71 :: d70_tl
private theorem d70_l8_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) 0 T 8 d70_l8 = true := checkDesubChildren_cons_of d71_ok d70_tl_ok
private def d72 : DesubTree := (DG 0 1)
private theorem d72_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1).setS 0 7) d72 = true := rfl
private def d70_l7 : List DesubTree := d72 :: d70_l8
private theorem d70_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) 0 T 7 d70_l7 = true := checkDesubChildren_cons_of d72_ok d70_l8_ok
private def d73 : DesubTree := (DG 0 1)
private theorem d73_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1).setS 0 6) d73 = true := rfl
private def d70_l6 : List DesubTree := d73 :: d70_l7
private theorem d70_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) 0 T 6 d70_l6 = true := checkDesubChildren_cons_of d73_ok d70_l7_ok
private def d74 : DesubTree := (DG 0 1)
private theorem d74_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1).setS 0 5) d74 = true := rfl
private def d70_l5 : List DesubTree := d74 :: d70_l6
private theorem d70_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) 0 T 5 d70_l5 = true := checkDesubChildren_cons_of d74_ok d70_l6_ok
private def d75 : DesubTree := (DG 0 1)
private theorem d75_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1).setS 0 4) d75 = true := rfl
private def d70_l4 : List DesubTree := d75 :: d70_l5
private theorem d70_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) 0 T 4 d70_l4 = true := checkDesubChildren_cons_of d75_ok d70_l5_ok
private def d76 : DesubTree := (DG 0 1)
private theorem d76_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1).setS 0 3) d76 = true := rfl
private def d70_l3 : List DesubTree := d76 :: d70_l4
private theorem d70_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) 0 T 3 d70_l3 = true := checkDesubChildren_cons_of d76_ok d70_l4_ok
private def d77 : DesubTree := (DG 0 1)
private theorem d77_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1).setS 0 2) d77 = true := rfl
private def d70_l2 : List DesubTree := d77 :: d70_l3
private theorem d70_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) 0 T 2 d70_l2 = true := checkDesubChildren_cons_of d77_ok d70_l3_ok
private def d78 : DesubTree := (DG 0 1)
private theorem d78_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1).setS 0 1) d78 = true := rfl
private def d70_l1 : List DesubTree := d78 :: d70_l2
private theorem d70_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) 0 T 1 d70_l1 = true := checkDesubChildren_cons_of d78_ok d70_l2_ok
private def d79 : DesubTree := (DG 0 1)
private theorem d79_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1).setS 0 0) d79 = true := rfl
private def d70_l0 : List DesubTree := d79 :: d70_l1
private theorem d70_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) 0 T 0 d70_l0 = true := checkDesubChildren_cons_of d79_ok d70_l1_ok
private def d70 : DesubTree := BS 0 d70_l0
private theorem d70_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 1) d70 = true := checkDesubTree_branchS_of rfl d70_l0_ok
private def d69_l1 : List DesubTree := d70 :: d69_tl
private theorem d69_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10) 1 F 1 d69_l1 = true := checkDesubChildren_cons_of d70_ok d69_tl_ok
private def d80 : DesubTree := (DG 4 0)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10).setP 1 0) d80 = true := rfl
private def d69_l0 : List DesubTree := d80 :: d69_l1
private theorem d69_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10) 1 F 0 d69_l0 = true := checkDesubChildren_cons_of d80_ok d69_l1_ok
private def d69 : DesubTree := BP 1 d69_l0
private theorem d69_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 10) d69 = true := checkDesubTree_branchP_of rfl d69_l0_ok
private def d68_l10 : List DesubTree := d69 :: d68_tl
private theorem d68_l10_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 10 d68_l10 = true := checkDesubChildren_cons_of d69_ok d68_tl_ok
private def d81 : DesubTree := (DG 1 0)
private theorem d81_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 9) d81 = true := rfl
private def d68_l9 : List DesubTree := d81 :: d68_l10
private theorem d68_l9_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 9 d68_l9 = true := checkDesubChildren_cons_of d81_ok d68_l10_ok
private def d82_tl : List DesubTree := [(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]
private theorem d82_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8) 1 F 2 d82_tl = true := rfl
private def d83_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 667 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 0),(DN (SW 668 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d83_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) 0 T 9 d83_tl = true := rfl
private def d84 : DesubTree := (BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DN (SW 663 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d84_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1).setS 0 8) d84 = true := rfl
private def d83_l8 : List DesubTree := d84 :: d83_tl
private theorem d83_l8_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) 0 T 8 d83_l8 = true := checkDesubChildren_cons_of d84_ok d83_tl_ok
private def d85 : DesubTree := (DG 0 1)
private theorem d85_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1).setS 0 7) d85 = true := rfl
private def d83_l7 : List DesubTree := d85 :: d83_l8
private theorem d83_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) 0 T 7 d83_l7 = true := checkDesubChildren_cons_of d85_ok d83_l8_ok
private def d86 : DesubTree := (DG 0 1)
private theorem d86_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1).setS 0 6) d86 = true := rfl
private def d83_l6 : List DesubTree := d86 :: d83_l7
private theorem d83_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) 0 T 6 d83_l6 = true := checkDesubChildren_cons_of d86_ok d83_l7_ok
private def d87 : DesubTree := (DG 0 1)
private theorem d87_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1).setS 0 5) d87 = true := rfl
private def d83_l5 : List DesubTree := d87 :: d83_l6
private theorem d83_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) 0 T 5 d83_l5 = true := checkDesubChildren_cons_of d87_ok d83_l6_ok
private def d88 : DesubTree := (DG 0 1)
private theorem d88_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1).setS 0 4) d88 = true := rfl
private def d83_l4 : List DesubTree := d88 :: d83_l5
private theorem d83_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) 0 T 4 d83_l4 = true := checkDesubChildren_cons_of d88_ok d83_l5_ok
private def d89 : DesubTree := (DG 0 1)
private theorem d89_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1).setS 0 3) d89 = true := rfl
private def d83_l3 : List DesubTree := d89 :: d83_l4
private theorem d83_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) 0 T 3 d83_l3 = true := checkDesubChildren_cons_of d89_ok d83_l4_ok
private def d90 : DesubTree := (DG 0 1)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1).setS 0 2) d90 = true := rfl
private def d83_l2 : List DesubTree := d90 :: d83_l3
private theorem d83_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) 0 T 2 d83_l2 = true := checkDesubChildren_cons_of d90_ok d83_l3_ok
private def d91 : DesubTree := (DG 0 1)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1).setS 0 1) d91 = true := rfl
private def d83_l1 : List DesubTree := d91 :: d83_l2
private theorem d83_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) 0 T 1 d83_l1 = true := checkDesubChildren_cons_of d91_ok d83_l2_ok
private def d92 : DesubTree := (DG 0 1)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1).setS 0 0) d92 = true := rfl
private def d83_l0 : List DesubTree := d92 :: d83_l1
private theorem d83_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) 0 T 0 d83_l0 = true := checkDesubChildren_cons_of d92_ok d83_l1_ok
private def d83 : DesubTree := BS 0 d83_l0
private theorem d83_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 1) d83 = true := checkDesubTree_branchS_of rfl d83_l0_ok
private def d82_l1 : List DesubTree := d83 :: d82_tl
private theorem d82_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8) 1 F 1 d82_l1 = true := checkDesubChildren_cons_of d83_ok d82_tl_ok
private def d93 : DesubTree := (DG 4 0)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8).setP 1 0) d93 = true := rfl
private def d82_l0 : List DesubTree := d93 :: d82_l1
private theorem d82_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8) 1 F 0 d82_l0 = true := checkDesubChildren_cons_of d93_ok d82_l1_ok
private def d82 : DesubTree := BP 1 d82_l0
private theorem d82_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 8) d82 = true := checkDesubTree_branchP_of rfl d82_l0_ok
private def d68_l8 : List DesubTree := d82 :: d68_l9
private theorem d68_l8_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 8 d68_l8 = true := checkDesubChildren_cons_of d82_ok d68_l9_ok
private def d94 : DesubTree := (DG 1 0)
private theorem d94_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 7) d94 = true := rfl
private def d68_l7 : List DesubTree := d94 :: d68_l8
private theorem d68_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 7 d68_l7 = true := checkDesubChildren_cons_of d94_ok d68_l8_ok
private def d95 : DesubTree := (DG 1 0)
private theorem d95_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 6) d95 = true := rfl
private def d68_l6 : List DesubTree := d95 :: d68_l7
private theorem d68_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 6 d68_l6 = true := checkDesubChildren_cons_of d95_ok d68_l7_ok
private def d96 : DesubTree := (DG 1 0)
private theorem d96_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 5) d96 = true := rfl
private def d68_l5 : List DesubTree := d96 :: d68_l6
private theorem d68_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 5 d68_l5 = true := checkDesubChildren_cons_of d96_ok d68_l6_ok
private def d97 : DesubTree := (DG 1 0)
private theorem d97_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 4) d97 = true := rfl
private def d68_l4 : List DesubTree := d97 :: d68_l5
private theorem d68_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 4 d68_l4 = true := checkDesubChildren_cons_of d97_ok d68_l5_ok
private def d98 : DesubTree := (DG 1 0)
private theorem d98_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 3) d98 = true := rfl
private def d68_l3 : List DesubTree := d98 :: d68_l4
private theorem d68_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 3 d68_l3 = true := checkDesubChildren_cons_of d98_ok d68_l4_ok
private def d99 : DesubTree := (DG 1 0)
private theorem d99_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 2) d99 = true := rfl
private def d68_l2 : List DesubTree := d99 :: d68_l3
private theorem d68_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 2 d68_l2 = true := checkDesubChildren_cons_of d99_ok d68_l3_ok
private def d100 : DesubTree := (DG 1 0)
private theorem d100_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 1) d100 = true := rfl
private def d68_l1 : List DesubTree := d100 :: d68_l2
private theorem d68_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 1 d68_l1 = true := checkDesubChildren_cons_of d100_ok d68_l2_ok
private def d101 : DesubTree := (DG 1 0)
private theorem d101_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 10).setP 3 1).setS 2 0) d101 = true := rfl
private def d68_l0 : List DesubTree := d101 :: d68_l1
private theorem d68_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) 2 T 0 d68_l0 = true := checkDesubChildren_cons_of d101_ok d68_l1_ok
private def d68 : DesubTree := BS 2 d68_l0
private theorem d68_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 1) d68 = true := checkDesubTree_branchS_of rfl d68_l0_ok
private def d67_l1 : List DesubTree := d68 :: d67_tl
private theorem d67_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 10) 3 F 1 d67_l1 = true := checkDesubChildren_cons_of d68_ok d67_tl_ok
private def d102 : DesubTree := (DG 5 1)
private theorem d102_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 10).setP 3 0) d102 = true := rfl
private def d67_l0 : List DesubTree := d102 :: d67_l1
private theorem d67_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 10) 3 F 0 d67_l0 = true := checkDesubChildren_cons_of d102_ok d67_l1_ok
private def d67 : DesubTree := BP 3 d67_l0
private theorem d67_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 10) d67 = true := checkDesubTree_branchP_of rfl d67_l0_ok
private def d66_l10 : List DesubTree := d67 :: d66_tl
private theorem d66_l10_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 10 d66_l10 = true := checkDesubChildren_cons_of d67_ok d66_tl_ok
private def d103 : DesubTree := (DG 0 0)
private theorem d103_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 9) d103 = true := rfl
private def d66_l9 : List DesubTree := d103 :: d66_l10
private theorem d66_l9_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 9 d66_l9 = true := checkDesubChildren_cons_of d103_ok d66_l10_ok
private def d104_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d104_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 8) 3 F 2 d104_tl = true := rfl
private def d105_tl : List DesubTree := []
private theorem d105_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 11 d105_tl = true := rfl
private def d106_tl : List DesubTree := [(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]
private theorem d106_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10) 1 F 2 d106_tl = true := rfl
private def d107_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 663 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d107_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) 0 T 9 d107_tl = true := rfl
private def d108 : DesubTree := (BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 661 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DN (SW 664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d108_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1).setS 0 8) d108 = true := rfl
private def d107_l8 : List DesubTree := d108 :: d107_tl
private theorem d107_l8_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) 0 T 8 d107_l8 = true := checkDesubChildren_cons_of d108_ok d107_tl_ok
private def d109 : DesubTree := (DG 0 1)
private theorem d109_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1).setS 0 7) d109 = true := rfl
private def d107_l7 : List DesubTree := d109 :: d107_l8
private theorem d107_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) 0 T 7 d107_l7 = true := checkDesubChildren_cons_of d109_ok d107_l8_ok
private def d110 : DesubTree := (DG 0 1)
private theorem d110_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1).setS 0 6) d110 = true := rfl
private def d107_l6 : List DesubTree := d110 :: d107_l7
private theorem d107_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) 0 T 6 d107_l6 = true := checkDesubChildren_cons_of d110_ok d107_l7_ok
private def d111 : DesubTree := (DG 0 1)
private theorem d111_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1).setS 0 5) d111 = true := rfl
private def d107_l5 : List DesubTree := d111 :: d107_l6
private theorem d107_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) 0 T 5 d107_l5 = true := checkDesubChildren_cons_of d111_ok d107_l6_ok
private def d112 : DesubTree := (DG 0 1)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1).setS 0 4) d112 = true := rfl
private def d107_l4 : List DesubTree := d112 :: d107_l5
private theorem d107_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) 0 T 4 d107_l4 = true := checkDesubChildren_cons_of d112_ok d107_l5_ok
private def d113 : DesubTree := (DG 0 1)
private theorem d113_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1).setS 0 3) d113 = true := rfl
private def d107_l3 : List DesubTree := d113 :: d107_l4
private theorem d107_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) 0 T 3 d107_l3 = true := checkDesubChildren_cons_of d113_ok d107_l4_ok
private def d114 : DesubTree := (DG 0 1)
private theorem d114_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1).setS 0 2) d114 = true := rfl
private def d107_l2 : List DesubTree := d114 :: d107_l3
private theorem d107_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) 0 T 2 d107_l2 = true := checkDesubChildren_cons_of d114_ok d107_l3_ok
private def d115 : DesubTree := (DG 0 1)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1).setS 0 1) d115 = true := rfl
private def d107_l1 : List DesubTree := d115 :: d107_l2
private theorem d107_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) 0 T 1 d107_l1 = true := checkDesubChildren_cons_of d115_ok d107_l2_ok
private def d116 : DesubTree := (DG 0 1)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1).setS 0 0) d116 = true := rfl
private def d107_l0 : List DesubTree := d116 :: d107_l1
private theorem d107_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) 0 T 0 d107_l0 = true := checkDesubChildren_cons_of d116_ok d107_l1_ok
private def d107 : DesubTree := BS 0 d107_l0
private theorem d107_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 1) d107 = true := checkDesubTree_branchS_of rfl d107_l0_ok
private def d106_l1 : List DesubTree := d107 :: d106_tl
private theorem d106_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10) 1 F 1 d106_l1 = true := checkDesubChildren_cons_of d107_ok d106_tl_ok
private def d117 : DesubTree := (DG 4 0)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10).setP 1 0) d117 = true := rfl
private def d106_l0 : List DesubTree := d117 :: d106_l1
private theorem d106_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10) 1 F 0 d106_l0 = true := checkDesubChildren_cons_of d117_ok d106_l1_ok
private def d106 : DesubTree := BP 1 d106_l0
private theorem d106_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 10) d106 = true := checkDesubTree_branchP_of rfl d106_l0_ok
private def d105_l10 : List DesubTree := d106 :: d105_tl
private theorem d105_l10_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 10 d105_l10 = true := checkDesubChildren_cons_of d106_ok d105_tl_ok
private def d118 : DesubTree := (DG 1 0)
private theorem d118_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 9) d118 = true := rfl
private def d105_l9 : List DesubTree := d118 :: d105_l10
private theorem d105_l9_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 9 d105_l9 = true := checkDesubChildren_cons_of d118_ok d105_l10_ok
private def d119_tl : List DesubTree := [(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]
private theorem d119_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8) 1 F 2 d119_tl = true := rfl
private def d120_tl : List DesubTree := [(DG 0 1),(BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 665 1 2 0 3 [4,3,5,6,7,0,1,2,8,9]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d120_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) 0 T 9 d120_tl = true := rfl
private def d121 : DesubTree := (BP 2 [(DG 1 1),(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d121_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1).setS 0 8) d121 = true := rfl
private def d120_l8 : List DesubTree := d121 :: d120_tl
private theorem d120_l8_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) 0 T 8 d120_l8 = true := checkDesubChildren_cons_of d121_ok d120_tl_ok
private def d122 : DesubTree := (DG 0 1)
private theorem d122_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1).setS 0 7) d122 = true := rfl
private def d120_l7 : List DesubTree := d122 :: d120_l8
private theorem d120_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) 0 T 7 d120_l7 = true := checkDesubChildren_cons_of d122_ok d120_l8_ok
private def d123 : DesubTree := (DG 0 1)
private theorem d123_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1).setS 0 6) d123 = true := rfl
private def d120_l6 : List DesubTree := d123 :: d120_l7
private theorem d120_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) 0 T 6 d120_l6 = true := checkDesubChildren_cons_of d123_ok d120_l7_ok
private def d124 : DesubTree := (DG 0 1)
private theorem d124_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1).setS 0 5) d124 = true := rfl
private def d120_l5 : List DesubTree := d124 :: d120_l6
private theorem d120_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) 0 T 5 d120_l5 = true := checkDesubChildren_cons_of d124_ok d120_l6_ok
private def d125 : DesubTree := (DG 0 1)
private theorem d125_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1).setS 0 4) d125 = true := rfl
private def d120_l4 : List DesubTree := d125 :: d120_l5
private theorem d120_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) 0 T 4 d120_l4 = true := checkDesubChildren_cons_of d125_ok d120_l5_ok
private def d126 : DesubTree := (DG 0 1)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1).setS 0 3) d126 = true := rfl
private def d120_l3 : List DesubTree := d126 :: d120_l4
private theorem d120_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) 0 T 3 d120_l3 = true := checkDesubChildren_cons_of d126_ok d120_l4_ok
private def d127 : DesubTree := (DG 0 1)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1).setS 0 2) d127 = true := rfl
private def d120_l2 : List DesubTree := d127 :: d120_l3
private theorem d120_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) 0 T 2 d120_l2 = true := checkDesubChildren_cons_of d127_ok d120_l3_ok
private def d128 : DesubTree := (DG 0 1)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1).setS 0 1) d128 = true := rfl
private def d120_l1 : List DesubTree := d128 :: d120_l2
private theorem d120_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) 0 T 1 d120_l1 = true := checkDesubChildren_cons_of d128_ok d120_l2_ok
private def d129 : DesubTree := (DG 0 1)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1).setS 0 0) d129 = true := rfl
private def d120_l0 : List DesubTree := d129 :: d120_l1
private theorem d120_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) 0 T 0 d120_l0 = true := checkDesubChildren_cons_of d129_ok d120_l1_ok
private def d120 : DesubTree := BS 0 d120_l0
private theorem d120_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 1) d120 = true := checkDesubTree_branchS_of rfl d120_l0_ok
private def d119_l1 : List DesubTree := d120 :: d119_tl
private theorem d119_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8) 1 F 1 d119_l1 = true := checkDesubChildren_cons_of d120_ok d119_tl_ok
private def d130 : DesubTree := (DG 4 0)
private theorem d130_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8).setP 1 0) d130 = true := rfl
private def d119_l0 : List DesubTree := d130 :: d119_l1
private theorem d119_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8) 1 F 0 d119_l0 = true := checkDesubChildren_cons_of d130_ok d119_l1_ok
private def d119 : DesubTree := BP 1 d119_l0
private theorem d119_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 8) d119 = true := checkDesubTree_branchP_of rfl d119_l0_ok
private def d105_l8 : List DesubTree := d119 :: d105_l9
private theorem d105_l8_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 8 d105_l8 = true := checkDesubChildren_cons_of d119_ok d105_l9_ok
private def d131 : DesubTree := (DG 1 0)
private theorem d131_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 7) d131 = true := rfl
private def d105_l7 : List DesubTree := d131 :: d105_l8
private theorem d105_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 7 d105_l7 = true := checkDesubChildren_cons_of d131_ok d105_l8_ok
private def d132 : DesubTree := (DG 1 0)
private theorem d132_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 6) d132 = true := rfl
private def d105_l6 : List DesubTree := d132 :: d105_l7
private theorem d105_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 6 d105_l6 = true := checkDesubChildren_cons_of d132_ok d105_l7_ok
private def d133 : DesubTree := (DG 1 0)
private theorem d133_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 5) d133 = true := rfl
private def d105_l5 : List DesubTree := d133 :: d105_l6
private theorem d105_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 5 d105_l5 = true := checkDesubChildren_cons_of d133_ok d105_l6_ok
private def d134 : DesubTree := (DG 1 0)
private theorem d134_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 4) d134 = true := rfl
private def d105_l4 : List DesubTree := d134 :: d105_l5
private theorem d105_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 4 d105_l4 = true := checkDesubChildren_cons_of d134_ok d105_l5_ok
private def d135 : DesubTree := (DG 1 0)
private theorem d135_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 3) d135 = true := rfl
private def d105_l3 : List DesubTree := d135 :: d105_l4
private theorem d105_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 3 d105_l3 = true := checkDesubChildren_cons_of d135_ok d105_l4_ok
private def d136 : DesubTree := (DG 1 0)
private theorem d136_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 2) d136 = true := rfl
private def d105_l2 : List DesubTree := d136 :: d105_l3
private theorem d105_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 2 d105_l2 = true := checkDesubChildren_cons_of d136_ok d105_l3_ok
private def d137 : DesubTree := (DG 1 0)
private theorem d137_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 1) d137 = true := rfl
private def d105_l1 : List DesubTree := d137 :: d105_l2
private theorem d105_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 1 d105_l1 = true := checkDesubChildren_cons_of d137_ok d105_l2_ok
private def d138 : DesubTree := (DG 1 0)
private theorem d138_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 1).setS 1 8).setP 3 1).setS 2 0) d138 = true := rfl
private def d105_l0 : List DesubTree := d138 :: d105_l1
private theorem d105_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) 2 T 0 d105_l0 = true := checkDesubChildren_cons_of d138_ok d105_l1_ok
private def d105 : DesubTree := BS 2 d105_l0
private theorem d105_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 1) d105 = true := checkDesubTree_branchS_of rfl d105_l0_ok
private def d104_l1 : List DesubTree := d105 :: d104_tl
private theorem d104_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 8) 3 F 1 d104_l1 = true := checkDesubChildren_cons_of d105_ok d104_tl_ok
private def d139 : DesubTree := (DG 5 1)
private theorem d139_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 1).setS 1 8).setP 3 0) d139 = true := rfl
private def d104_l0 : List DesubTree := d139 :: d104_l1
private theorem d104_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 8) 3 F 0 d104_l0 = true := checkDesubChildren_cons_of d139_ok d104_l1_ok
private def d104 : DesubTree := BP 3 d104_l0
private theorem d104_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 8) d104 = true := checkDesubTree_branchP_of rfl d104_l0_ok
private def d66_l8 : List DesubTree := d104 :: d66_l9
private theorem d66_l8_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 8 d66_l8 = true := checkDesubChildren_cons_of d104_ok d66_l9_ok
private def d140 : DesubTree := (DG 0 0)
private theorem d140_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 7) d140 = true := rfl
private def d66_l7 : List DesubTree := d140 :: d66_l8
private theorem d66_l7_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 7 d66_l7 = true := checkDesubChildren_cons_of d140_ok d66_l8_ok
private def d141 : DesubTree := (DG 0 0)
private theorem d141_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 6) d141 = true := rfl
private def d66_l6 : List DesubTree := d141 :: d66_l7
private theorem d66_l6_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 6 d66_l6 = true := checkDesubChildren_cons_of d141_ok d66_l7_ok
private def d142 : DesubTree := (DG 0 0)
private theorem d142_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 5) d142 = true := rfl
private def d66_l5 : List DesubTree := d142 :: d66_l6
private theorem d66_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 5 d66_l5 = true := checkDesubChildren_cons_of d142_ok d66_l6_ok
private def d143 : DesubTree := (DG 0 0)
private theorem d143_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 4) d143 = true := rfl
private def d66_l4 : List DesubTree := d143 :: d66_l5
private theorem d66_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 4 d66_l4 = true := checkDesubChildren_cons_of d143_ok d66_l5_ok
private def d144 : DesubTree := (DG 0 0)
private theorem d144_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 3) d144 = true := rfl
private def d66_l3 : List DesubTree := d144 :: d66_l4
private theorem d66_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 3 d66_l3 = true := checkDesubChildren_cons_of d144_ok d66_l4_ok
private def d145 : DesubTree := (DG 0 0)
private theorem d145_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 2) d145 = true := rfl
private def d66_l2 : List DesubTree := d145 :: d66_l3
private theorem d66_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 2 d66_l2 = true := checkDesubChildren_cons_of d145_ok d66_l3_ok
private def d146 : DesubTree := (DG 0 0)
private theorem d146_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 1) d146 = true := rfl
private def d66_l1 : List DesubTree := d146 :: d66_l2
private theorem d66_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 1 d66_l1 = true := checkDesubChildren_cons_of d146_ok d66_l2_ok
private def d147 : DesubTree := (DG 0 0)
private theorem d147_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 1).setS 1 0) d147 = true := rfl
private def d66_l0 : List DesubTree := d147 :: d66_l1
private theorem d66_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 1) 1 T 0 d66_l0 = true := checkDesubChildren_cons_of d147_ok d66_l1_ok
private def d66 : DesubTree := BS 1 d66_l0
private theorem d66_ok : checkDesubTree certSigmaS10Tbl st_3228 (A0.setP 0 1) d66 = true := checkDesubTree_branchS_of rfl d66_l0_ok
private def d0_l1 : List DesubTree := d66 :: d0_l2
private theorem d0_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 A0 0 F 1 d0_l1 = true := checkDesubChildren_cons_of d66_ok d0_l2_ok
private def d148_tl : List DesubTree := [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d148_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 0) 1 T 6 d148_tl = true := rfl
private def d149_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d149_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 0).setS 1 5) 3 F 1 d149_tl = true := rfl
private def d150_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d150_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 5).setP 3 0) 2 T 6 d150_tl = true := rfl
private def d151_tl : List DesubTree := [(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]
private theorem d151_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5) 1 F 1 d151_tl = true := rfl
private def d152_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 668 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 669 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d152_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5).setP 1 0) 0 T 4 d152_tl = true := rfl
private def d153 : DesubTree := (BP 2 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 665 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])),(DG 2 0),(DN (SW 666 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d153_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5).setP 1 0).setS 0 3) d153 = true := rfl
private def d152_l3 : List DesubTree := d153 :: d152_tl
private theorem d152_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5).setP 1 0) 0 T 3 d152_l3 = true := checkDesubChildren_cons_of d153_ok d152_tl_ok
private def d154 : DesubTree := (DG 0 1)
private theorem d154_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5).setP 1 0).setS 0 2) d154 = true := rfl
private def d152_l2 : List DesubTree := d154 :: d152_l3
private theorem d152_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5).setP 1 0) 0 T 2 d152_l2 = true := checkDesubChildren_cons_of d154_ok d152_l3_ok
private def d155 : DesubTree := (DG 0 1)
private theorem d155_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5).setP 1 0).setS 0 1) d155 = true := rfl
private def d152_l1 : List DesubTree := d155 :: d152_l2
private theorem d152_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5).setP 1 0) 0 T 1 d152_l1 = true := checkDesubChildren_cons_of d155_ok d152_l2_ok
private def d156 : DesubTree := (DG 0 1)
private theorem d156_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5).setP 1 0).setS 0 0) d156 = true := rfl
private def d152_l0 : List DesubTree := d156 :: d152_l1
private theorem d152_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5).setP 1 0) 0 T 0 d152_l0 = true := checkDesubChildren_cons_of d156_ok d152_l1_ok
private def d152 : DesubTree := BS 0 d152_l0
private theorem d152_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5).setP 1 0) d152 = true := checkDesubTree_branchS_of rfl d152_l0_ok
private def d151_l0 : List DesubTree := d152 :: d151_tl
private theorem d151_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5) 1 F 0 d151_l0 = true := checkDesubChildren_cons_of d152_ok d151_tl_ok
private def d151 : DesubTree := BP 1 d151_l0
private theorem d151_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 5) d151 = true := checkDesubTree_branchP_of rfl d151_l0_ok
private def d150_l5 : List DesubTree := d151 :: d150_tl
private theorem d150_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 5).setP 3 0) 2 T 5 d150_l5 = true := checkDesubChildren_cons_of d151_ok d150_tl_ok
private def d157 : DesubTree := (DG 1 0)
private theorem d157_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 4) d157 = true := rfl
private def d150_l4 : List DesubTree := d157 :: d150_l5
private theorem d150_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 5).setP 3 0) 2 T 4 d150_l4 = true := checkDesubChildren_cons_of d157_ok d150_l5_ok
private def d158_tl : List DesubTree := [(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]
private theorem d158_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3) 1 F 1 d158_tl = true := rfl
private def d159_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 667 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])),(DG 2 0),(DN (SW 668 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d159_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3).setP 1 0) 0 T 4 d159_tl = true := rfl
private def d160 : DesubTree := (BP 2 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DN (SW 663 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d160_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3).setP 1 0).setS 0 3) d160 = true := rfl
private def d159_l3 : List DesubTree := d160 :: d159_tl
private theorem d159_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3).setP 1 0) 0 T 3 d159_l3 = true := checkDesubChildren_cons_of d160_ok d159_tl_ok
private def d161 : DesubTree := (DG 0 1)
private theorem d161_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3).setP 1 0).setS 0 2) d161 = true := rfl
private def d159_l2 : List DesubTree := d161 :: d159_l3
private theorem d159_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3).setP 1 0) 0 T 2 d159_l2 = true := checkDesubChildren_cons_of d161_ok d159_l3_ok
private def d162 : DesubTree := (DG 0 1)
private theorem d162_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3).setP 1 0).setS 0 1) d162 = true := rfl
private def d159_l1 : List DesubTree := d162 :: d159_l2
private theorem d159_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3).setP 1 0) 0 T 1 d159_l1 = true := checkDesubChildren_cons_of d162_ok d159_l2_ok
private def d163 : DesubTree := (DG 0 1)
private theorem d163_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3).setP 1 0).setS 0 0) d163 = true := rfl
private def d159_l0 : List DesubTree := d163 :: d159_l1
private theorem d159_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3).setP 1 0) 0 T 0 d159_l0 = true := checkDesubChildren_cons_of d163_ok d159_l1_ok
private def d159 : DesubTree := BS 0 d159_l0
private theorem d159_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3).setP 1 0) d159 = true := checkDesubTree_branchS_of rfl d159_l0_ok
private def d158_l0 : List DesubTree := d159 :: d158_tl
private theorem d158_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3) 1 F 0 d158_l0 = true := checkDesubChildren_cons_of d159_ok d158_tl_ok
private def d158 : DesubTree := BP 1 d158_l0
private theorem d158_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 3) d158 = true := checkDesubTree_branchP_of rfl d158_l0_ok
private def d150_l3 : List DesubTree := d158 :: d150_l4
private theorem d150_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 5).setP 3 0) 2 T 3 d150_l3 = true := checkDesubChildren_cons_of d158_ok d150_l4_ok
private def d164 : DesubTree := (DG 1 0)
private theorem d164_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 2) d164 = true := rfl
private def d150_l2 : List DesubTree := d164 :: d150_l3
private theorem d150_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 5).setP 3 0) 2 T 2 d150_l2 = true := checkDesubChildren_cons_of d164_ok d150_l3_ok
private def d165 : DesubTree := (DG 1 0)
private theorem d165_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 1) d165 = true := rfl
private def d150_l1 : List DesubTree := d165 :: d150_l2
private theorem d150_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 5).setP 3 0) 2 T 1 d150_l1 = true := checkDesubChildren_cons_of d165_ok d150_l2_ok
private def d166 : DesubTree := (DG 1 0)
private theorem d166_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 5).setP 3 0).setS 2 0) d166 = true := rfl
private def d150_l0 : List DesubTree := d166 :: d150_l1
private theorem d150_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 5).setP 3 0) 2 T 0 d150_l0 = true := checkDesubChildren_cons_of d166_ok d150_l1_ok
private def d150 : DesubTree := BS 2 d150_l0
private theorem d150_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 5).setP 3 0) d150 = true := checkDesubTree_branchS_of rfl d150_l0_ok
private def d149_l0 : List DesubTree := d150 :: d149_tl
private theorem d149_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 0).setS 1 5) 3 F 0 d149_l0 = true := checkDesubChildren_cons_of d150_ok d149_tl_ok
private def d149 : DesubTree := BP 3 d149_l0
private theorem d149_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 0).setS 1 5) d149 = true := checkDesubTree_branchP_of rfl d149_l0_ok
private def d148_l5 : List DesubTree := d149 :: d148_tl
private theorem d148_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 0) 1 T 5 d148_l5 = true := checkDesubChildren_cons_of d149_ok d148_tl_ok
private def d167 : DesubTree := (DG 0 0)
private theorem d167_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 0).setS 1 4) d167 = true := rfl
private def d148_l4 : List DesubTree := d167 :: d148_l5
private theorem d148_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 0) 1 T 4 d148_l4 = true := checkDesubChildren_cons_of d167_ok d148_l5_ok
private def d168_tl : List DesubTree := [(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1),(DG 5 1)]
private theorem d168_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 0).setS 1 3) 3 F 1 d168_tl = true := rfl
private def d169_tl : List DesubTree := [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d169_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 3).setP 3 0) 2 T 6 d169_tl = true := rfl
private def d170_tl : List DesubTree := [(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]
private theorem d170_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5) 1 F 1 d170_tl = true := rfl
private def d171_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 663 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d171_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5).setP 1 0) 0 T 4 d171_tl = true := rfl
private def d172 : DesubTree := (BP 2 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 661 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])),(DG 2 0),(DN (SW 664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d172_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5).setP 1 0).setS 0 3) d172 = true := rfl
private def d171_l3 : List DesubTree := d172 :: d171_tl
private theorem d171_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5).setP 1 0) 0 T 3 d171_l3 = true := checkDesubChildren_cons_of d172_ok d171_tl_ok
private def d173 : DesubTree := (DG 0 1)
private theorem d173_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5).setP 1 0).setS 0 2) d173 = true := rfl
private def d171_l2 : List DesubTree := d173 :: d171_l3
private theorem d171_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5).setP 1 0) 0 T 2 d171_l2 = true := checkDesubChildren_cons_of d173_ok d171_l3_ok
private def d174 : DesubTree := (DG 0 1)
private theorem d174_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5).setP 1 0).setS 0 1) d174 = true := rfl
private def d171_l1 : List DesubTree := d174 :: d171_l2
private theorem d171_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5).setP 1 0) 0 T 1 d171_l1 = true := checkDesubChildren_cons_of d174_ok d171_l2_ok
private def d175 : DesubTree := (DG 0 1)
private theorem d175_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5).setP 1 0).setS 0 0) d175 = true := rfl
private def d171_l0 : List DesubTree := d175 :: d171_l1
private theorem d171_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5).setP 1 0) 0 T 0 d171_l0 = true := checkDesubChildren_cons_of d175_ok d171_l1_ok
private def d171 : DesubTree := BS 0 d171_l0
private theorem d171_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5).setP 1 0) d171 = true := checkDesubTree_branchS_of rfl d171_l0_ok
private def d170_l0 : List DesubTree := d171 :: d170_tl
private theorem d170_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5) 1 F 0 d170_l0 = true := checkDesubChildren_cons_of d171_ok d170_tl_ok
private def d170 : DesubTree := BP 1 d170_l0
private theorem d170_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 5) d170 = true := checkDesubTree_branchP_of rfl d170_l0_ok
private def d169_l5 : List DesubTree := d170 :: d169_tl
private theorem d169_l5_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 3).setP 3 0) 2 T 5 d169_l5 = true := checkDesubChildren_cons_of d170_ok d169_tl_ok
private def d176 : DesubTree := (DG 1 0)
private theorem d176_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 4) d176 = true := rfl
private def d169_l4 : List DesubTree := d176 :: d169_l5
private theorem d169_l4_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 3).setP 3 0) 2 T 4 d169_l4 = true := checkDesubChildren_cons_of d176_ok d169_l5_ok
private def d177_tl : List DesubTree := [(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]
private theorem d177_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3) 1 F 1 d177_tl = true := rfl
private def d178_tl : List DesubTree := [(DG 0 1),(BP 2 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 662 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])),(DG 2 0),(DN (SW 665 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d178_tl_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3).setP 1 0) 0 T 4 d178_tl = true := rfl
private def d179 : DesubTree := (BP 2 [(BS 3 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d179_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3).setP 1 0).setS 0 3) d179 = true := rfl
private def d178_l3 : List DesubTree := d179 :: d178_tl
private theorem d178_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3).setP 1 0) 0 T 3 d178_l3 = true := checkDesubChildren_cons_of d179_ok d178_tl_ok
private def d180 : DesubTree := (DG 0 1)
private theorem d180_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3).setP 1 0).setS 0 2) d180 = true := rfl
private def d178_l2 : List DesubTree := d180 :: d178_l3
private theorem d178_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3).setP 1 0) 0 T 2 d178_l2 = true := checkDesubChildren_cons_of d180_ok d178_l3_ok
private def d181 : DesubTree := (DG 0 1)
private theorem d181_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3).setP 1 0).setS 0 1) d181 = true := rfl
private def d178_l1 : List DesubTree := d181 :: d178_l2
private theorem d178_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3).setP 1 0) 0 T 1 d178_l1 = true := checkDesubChildren_cons_of d181_ok d178_l2_ok
private def d182 : DesubTree := (DG 0 1)
private theorem d182_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3).setP 1 0).setS 0 0) d182 = true := rfl
private def d178_l0 : List DesubTree := d182 :: d178_l1
private theorem d178_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3).setP 1 0) 0 T 0 d178_l0 = true := checkDesubChildren_cons_of d182_ok d178_l1_ok
private def d178 : DesubTree := BS 0 d178_l0
private theorem d178_ok : checkDesubTree certSigmaS10Tbl st_3228 (((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3).setP 1 0) d178 = true := checkDesubTree_branchS_of rfl d178_l0_ok
private def d177_l0 : List DesubTree := d178 :: d177_tl
private theorem d177_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3) 1 F 0 d177_l0 = true := checkDesubChildren_cons_of d178_ok d177_tl_ok
private def d177 : DesubTree := BP 1 d177_l0
private theorem d177_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 3) d177 = true := checkDesubTree_branchP_of rfl d177_l0_ok
private def d169_l3 : List DesubTree := d177 :: d169_l4
private theorem d169_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 3).setP 3 0) 2 T 3 d169_l3 = true := checkDesubChildren_cons_of d177_ok d169_l4_ok
private def d183 : DesubTree := (DG 1 0)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 2) d183 = true := rfl
private def d169_l2 : List DesubTree := d183 :: d169_l3
private theorem d169_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 3).setP 3 0) 2 T 2 d169_l2 = true := checkDesubChildren_cons_of d183_ok d169_l3_ok
private def d184 : DesubTree := (DG 1 0)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 1) d184 = true := rfl
private def d169_l1 : List DesubTree := d184 :: d169_l2
private theorem d169_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 3).setP 3 0) 2 T 1 d169_l1 = true := checkDesubChildren_cons_of d184_ok d169_l2_ok
private def d185 : DesubTree := (DG 1 0)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl st_3228 ((((A0.setP 0 0).setS 1 3).setP 3 0).setS 2 0) d185 = true := rfl
private def d169_l0 : List DesubTree := d185 :: d169_l1
private theorem d169_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 3).setP 3 0) 2 T 0 d169_l0 = true := checkDesubChildren_cons_of d185_ok d169_l1_ok
private def d169 : DesubTree := BS 2 d169_l0
private theorem d169_ok : checkDesubTree certSigmaS10Tbl st_3228 (((A0.setP 0 0).setS 1 3).setP 3 0) d169 = true := checkDesubTree_branchS_of rfl d169_l0_ok
private def d168_l0 : List DesubTree := d169 :: d168_tl
private theorem d168_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 ((A0.setP 0 0).setS 1 3) 3 F 0 d168_l0 = true := checkDesubChildren_cons_of d169_ok d168_tl_ok
private def d168 : DesubTree := BP 3 d168_l0
private theorem d168_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 0).setS 1 3) d168 = true := checkDesubTree_branchP_of rfl d168_l0_ok
private def d148_l3 : List DesubTree := d168 :: d148_l4
private theorem d148_l3_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 0) 1 T 3 d148_l3 = true := checkDesubChildren_cons_of d168_ok d148_l4_ok
private def d186 : DesubTree := (DG 0 0)
private theorem d186_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 0).setS 1 2) d186 = true := rfl
private def d148_l2 : List DesubTree := d186 :: d148_l3
private theorem d148_l2_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 0) 1 T 2 d148_l2 = true := checkDesubChildren_cons_of d186_ok d148_l3_ok
private def d187 : DesubTree := (DG 0 0)
private theorem d187_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 0).setS 1 1) d187 = true := rfl
private def d148_l1 : List DesubTree := d187 :: d148_l2
private theorem d148_l1_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 0) 1 T 1 d148_l1 = true := checkDesubChildren_cons_of d187_ok d148_l2_ok
private def d188 : DesubTree := (DG 0 0)
private theorem d188_ok : checkDesubTree certSigmaS10Tbl st_3228 ((A0.setP 0 0).setS 1 0) d188 = true := rfl
private def d148_l0 : List DesubTree := d188 :: d148_l1
private theorem d148_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 (A0.setP 0 0) 1 T 0 d148_l0 = true := checkDesubChildren_cons_of d188_ok d148_l1_ok
private def d148 : DesubTree := BS 1 d148_l0
private theorem d148_ok : checkDesubTree certSigmaS10Tbl st_3228 (A0.setP 0 0) d148 = true := checkDesubTree_branchS_of rfl d148_l0_ok
private def d0_l0 : List DesubTree := d148 :: d0_l1
private theorem d0_l0_ok : checkDesubChildren certSigmaS10Tbl st_3228 A0 0 F 0 d0_l0 = true := checkDesubChildren_cons_of d148_ok d0_l1_ok
private def d0 : DesubTree := BP 0 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS10Tbl st_3228 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private theorem st_3228_ok : ∃ st mv, certSigmaS10Tbl.get 3228 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3228) (mv := MD d0) rfl (checkSigmaMove_desub_of rfl d0_ok)

private def st_3229 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F]] [] [F])] 7)
private def d189_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d189_tl_ok : checkDesubChildren certSigmaS10Tbl st_3229 A0 0 F 2 d189_tl = true := rfl
private def d190_tl : List DesubTree := []
private theorem d190_tl_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 11 d190_tl = true := rfl
private def d191_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d191_tl_ok : checkDesubChildren certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 10) 1 F 2 d191_tl = true := rfl
private def d192_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 705 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 707 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d192_tl_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 9 d192_tl = true := rfl
private def d193 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d193_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 8) d193 = true := rfl
private def d192_l8 : List DesubTree := d193 :: d192_tl
private theorem d192_l8_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 8 d192_l8 = true := checkDesubChildren_cons_of d193_ok d192_tl_ok
private def d194 : DesubTree := (DL 0)
private theorem d194_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 7) d194 = true := rfl
private def d192_l7 : List DesubTree := d194 :: d192_l8
private theorem d192_l7_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 7 d192_l7 = true := checkDesubChildren_cons_of d194_ok d192_l8_ok
private def d195 : DesubTree := (DL 0)
private theorem d195_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 6) d195 = true := rfl
private def d192_l6 : List DesubTree := d195 :: d192_l7
private theorem d192_l6_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 6 d192_l6 = true := checkDesubChildren_cons_of d195_ok d192_l7_ok
private def d196 : DesubTree := (DL 0)
private theorem d196_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 5) d196 = true := rfl
private def d192_l5 : List DesubTree := d196 :: d192_l6
private theorem d192_l5_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 5 d192_l5 = true := checkDesubChildren_cons_of d196_ok d192_l6_ok
private def d197 : DesubTree := (DL 0)
private theorem d197_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 4) d197 = true := rfl
private def d192_l4 : List DesubTree := d197 :: d192_l5
private theorem d192_l4_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 4 d192_l4 = true := checkDesubChildren_cons_of d197_ok d192_l5_ok
private def d198 : DesubTree := (DL 0)
private theorem d198_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 3) d198 = true := rfl
private def d192_l3 : List DesubTree := d198 :: d192_l4
private theorem d192_l3_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 3 d192_l3 = true := checkDesubChildren_cons_of d198_ok d192_l4_ok
private def d199 : DesubTree := (DL 0)
private theorem d199_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 2) d199 = true := rfl
private def d192_l2 : List DesubTree := d199 :: d192_l3
private theorem d192_l2_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 2 d192_l2 = true := checkDesubChildren_cons_of d199_ok d192_l3_ok
private def d200 : DesubTree := (DL 0)
private theorem d200_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 1) d200 = true := rfl
private def d192_l1 : List DesubTree := d200 :: d192_l2
private theorem d192_l1_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 1 d192_l1 = true := checkDesubChildren_cons_of d200_ok d192_l2_ok
private def d201 : DesubTree := (DL 0)
private theorem d201_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 0) d201 = true := rfl
private def d192_l0 : List DesubTree := d201 :: d192_l1
private theorem d192_l0_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 0 d192_l0 = true := checkDesubChildren_cons_of d201_ok d192_l1_ok
private def d192 : DesubTree := BS 0 d192_l0
private theorem d192_ok : checkDesubTree certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 1) d192 = true := checkDesubTree_branchS_of rfl d192_l0_ok
private def d191_l1 : List DesubTree := d192 :: d191_tl
private theorem d191_l1_ok : checkDesubChildren certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 10) 1 F 1 d191_l1 = true := checkDesubChildren_cons_of d192_ok d191_tl_ok
private def d202 : DesubTree := (DR 4)
private theorem d202_ok : checkDesubTree certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 10).setP 1 0) d202 = true := rfl
private def d191_l0 : List DesubTree := d202 :: d191_l1
private theorem d191_l0_ok : checkDesubChildren certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 10) 1 F 0 d191_l0 = true := checkDesubChildren_cons_of d202_ok d191_l1_ok
private def d191 : DesubTree := BP 1 d191_l0
private theorem d191_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 10) d191 = true := checkDesubTree_branchP_of rfl d191_l0_ok
private def d190_l10 : List DesubTree := d191 :: d190_tl
private theorem d190_l10_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 10 d190_l10 = true := checkDesubChildren_cons_of d191_ok d190_tl_ok
private def d203 : DesubTree := (DG 3 0)
private theorem d203_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 9) d203 = true := rfl
private def d190_l9 : List DesubTree := d203 :: d190_l10
private theorem d190_l9_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 9 d190_l9 = true := checkDesubChildren_cons_of d203_ok d190_l10_ok
private def d204_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d204_tl_ok : checkDesubChildren certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 8) 1 F 2 d204_tl = true := rfl
private def d205_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 704 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d205_tl_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 9 d205_tl = true := rfl
private def d206 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 702 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d206_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 8) d206 = true := rfl
private def d205_l8 : List DesubTree := d206 :: d205_tl
private theorem d205_l8_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 8 d205_l8 = true := checkDesubChildren_cons_of d206_ok d205_tl_ok
private def d207 : DesubTree := (DL 0)
private theorem d207_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 7) d207 = true := rfl
private def d205_l7 : List DesubTree := d207 :: d205_l8
private theorem d205_l7_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 7 d205_l7 = true := checkDesubChildren_cons_of d207_ok d205_l8_ok
private def d208 : DesubTree := (DL 0)
private theorem d208_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 6) d208 = true := rfl
private def d205_l6 : List DesubTree := d208 :: d205_l7
private theorem d205_l6_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 6 d205_l6 = true := checkDesubChildren_cons_of d208_ok d205_l7_ok
private def d209 : DesubTree := (DL 0)
private theorem d209_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 5) d209 = true := rfl
private def d205_l5 : List DesubTree := d209 :: d205_l6
private theorem d205_l5_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 5 d205_l5 = true := checkDesubChildren_cons_of d209_ok d205_l6_ok
private def d210 : DesubTree := (DL 0)
private theorem d210_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 4) d210 = true := rfl
private def d205_l4 : List DesubTree := d210 :: d205_l5
private theorem d205_l4_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 4 d205_l4 = true := checkDesubChildren_cons_of d210_ok d205_l5_ok
private def d211 : DesubTree := (DL 0)
private theorem d211_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 3) d211 = true := rfl
private def d205_l3 : List DesubTree := d211 :: d205_l4
private theorem d205_l3_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 3 d205_l3 = true := checkDesubChildren_cons_of d211_ok d205_l4_ok
private def d212 : DesubTree := (DL 0)
private theorem d212_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 2) d212 = true := rfl
private def d205_l2 : List DesubTree := d212 :: d205_l3
private theorem d205_l2_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 2 d205_l2 = true := checkDesubChildren_cons_of d212_ok d205_l3_ok
private def d213 : DesubTree := (DL 0)
private theorem d213_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 1) d213 = true := rfl
private def d205_l1 : List DesubTree := d213 :: d205_l2
private theorem d205_l1_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 1 d205_l1 = true := checkDesubChildren_cons_of d213_ok d205_l2_ok
private def d214 : DesubTree := (DL 0)
private theorem d214_ok : checkDesubTree certSigmaS10Tbl st_3229 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 0) d214 = true := rfl
private def d205_l0 : List DesubTree := d214 :: d205_l1
private theorem d205_l0_ok : checkDesubChildren certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 0 d205_l0 = true := checkDesubChildren_cons_of d214_ok d205_l1_ok
private def d205 : DesubTree := BS 0 d205_l0
private theorem d205_ok : checkDesubTree certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 1) d205 = true := checkDesubTree_branchS_of rfl d205_l0_ok
private def d204_l1 : List DesubTree := d205 :: d204_tl
private theorem d204_l1_ok : checkDesubChildren certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 8) 1 F 1 d204_l1 = true := checkDesubChildren_cons_of d205_ok d204_tl_ok
private def d215 : DesubTree := (DR 4)
private theorem d215_ok : checkDesubTree certSigmaS10Tbl st_3229 (((A0.setP 0 1).setS 2 8).setP 1 0) d215 = true := rfl
private def d204_l0 : List DesubTree := d215 :: d204_l1
private theorem d204_l0_ok : checkDesubChildren certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 8) 1 F 0 d204_l0 = true := checkDesubChildren_cons_of d215_ok d204_l1_ok
private def d204 : DesubTree := BP 1 d204_l0
private theorem d204_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 8) d204 = true := checkDesubTree_branchP_of rfl d204_l0_ok
private def d190_l8 : List DesubTree := d204 :: d190_l9
private theorem d190_l8_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 8 d190_l8 = true := checkDesubChildren_cons_of d204_ok d190_l9_ok
private def d216 : DesubTree := (DG 3 0)
private theorem d216_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 7) d216 = true := rfl
private def d190_l7 : List DesubTree := d216 :: d190_l8
private theorem d190_l7_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 7 d190_l7 = true := checkDesubChildren_cons_of d216_ok d190_l8_ok
private def d217 : DesubTree := (DG 3 0)
private theorem d217_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 6) d217 = true := rfl
private def d190_l6 : List DesubTree := d217 :: d190_l7
private theorem d190_l6_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 6 d190_l6 = true := checkDesubChildren_cons_of d217_ok d190_l7_ok
private def d218 : DesubTree := (DG 3 0)
private theorem d218_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 5) d218 = true := rfl
private def d190_l5 : List DesubTree := d218 :: d190_l6
private theorem d190_l5_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 5 d190_l5 = true := checkDesubChildren_cons_of d218_ok d190_l6_ok
private def d219 : DesubTree := (DG 3 0)
private theorem d219_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 4) d219 = true := rfl
private def d190_l4 : List DesubTree := d219 :: d190_l5
private theorem d190_l4_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 4 d190_l4 = true := checkDesubChildren_cons_of d219_ok d190_l5_ok
private def d220 : DesubTree := (DG 3 0)
private theorem d220_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 3) d220 = true := rfl
private def d190_l3 : List DesubTree := d220 :: d190_l4
private theorem d190_l3_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 3 d190_l3 = true := checkDesubChildren_cons_of d220_ok d190_l4_ok
private def d221 : DesubTree := (DG 3 0)
private theorem d221_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 2) d221 = true := rfl
private def d190_l2 : List DesubTree := d221 :: d190_l3
private theorem d190_l2_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 2 d190_l2 = true := checkDesubChildren_cons_of d221_ok d190_l3_ok
private def d222 : DesubTree := (DG 3 0)
private theorem d222_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 1) d222 = true := rfl
private def d190_l1 : List DesubTree := d222 :: d190_l2
private theorem d190_l1_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 1 d190_l1 = true := checkDesubChildren_cons_of d222_ok d190_l2_ok
private def d223 : DesubTree := (DG 3 0)
private theorem d223_ok : checkDesubTree certSigmaS10Tbl st_3229 ((A0.setP 0 1).setS 2 0) d223 = true := rfl
private def d190_l0 : List DesubTree := d223 :: d190_l1
private theorem d190_l0_ok : checkDesubChildren certSigmaS10Tbl st_3229 (A0.setP 0 1) 2 T 0 d190_l0 = true := checkDesubChildren_cons_of d223_ok d190_l1_ok
private def d190 : DesubTree := BS 2 d190_l0
private theorem d190_ok : checkDesubTree certSigmaS10Tbl st_3229 (A0.setP 0 1) d190 = true := checkDesubTree_branchS_of rfl d190_l0_ok
private def d189_l1 : List DesubTree := d190 :: d189_tl
private theorem d189_l1_ok : checkDesubChildren certSigmaS10Tbl st_3229 A0 0 F 1 d189_l1 = true := checkDesubChildren_cons_of d190_ok d189_tl_ok
private def d224 : DesubTree := (DR 0)
private theorem d224_ok : checkDesubTree certSigmaS10Tbl st_3229 (A0.setP 0 0) d224 = true := rfl
private def d189_l0 : List DesubTree := d224 :: d189_l1
private theorem d189_l0_ok : checkDesubChildren certSigmaS10Tbl st_3229 A0 0 F 0 d189_l0 = true := checkDesubChildren_cons_of d224_ok d189_l1_ok
private def d189 : DesubTree := BP 0 d189_l0
private theorem d189_ok : checkDesubTree certSigmaS10Tbl st_3229 A0 d189 = true := checkDesubTree_branchP_of rfl d189_l0_ok
private theorem st_3229_ok : ∃ st mv, certSigmaS10Tbl.get 3229 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3229) (mv := MD d189) rfl (checkSigmaMove_desub_of rfl d189_ok)

private def st_3230 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d225_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d225_tl_ok : checkDesubChildren certSigmaS10Tbl st_3230 A0 0 F 2 d225_tl = true := rfl
private def d226_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 697 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d226_tl_ok : checkDesubChildren certSigmaS10Tbl st_3230 (A0.setP 0 1) 0 T 9 d226_tl = true := rfl
private def d227 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 695 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d227_ok : checkDesubTree certSigmaS10Tbl st_3230 ((A0.setP 0 1).setS 0 8) d227 = true := rfl
private def d226_l8 : List DesubTree := d227 :: d226_tl
private theorem d226_l8_ok : checkDesubChildren certSigmaS10Tbl st_3230 (A0.setP 0 1) 0 T 8 d226_l8 = true := checkDesubChildren_cons_of d227_ok d226_tl_ok
private def d228 : DesubTree := (DL 0)
private theorem d228_ok : checkDesubTree certSigmaS10Tbl st_3230 ((A0.setP 0 1).setS 0 7) d228 = true := rfl
private def d226_l7 : List DesubTree := d228 :: d226_l8
private theorem d226_l7_ok : checkDesubChildren certSigmaS10Tbl st_3230 (A0.setP 0 1) 0 T 7 d226_l7 = true := checkDesubChildren_cons_of d228_ok d226_l8_ok
private def d229 : DesubTree := (DL 0)
private theorem d229_ok : checkDesubTree certSigmaS10Tbl st_3230 ((A0.setP 0 1).setS 0 6) d229 = true := rfl
private def d226_l6 : List DesubTree := d229 :: d226_l7
private theorem d226_l6_ok : checkDesubChildren certSigmaS10Tbl st_3230 (A0.setP 0 1) 0 T 6 d226_l6 = true := checkDesubChildren_cons_of d229_ok d226_l7_ok
private def d230 : DesubTree := (DL 0)
private theorem d230_ok : checkDesubTree certSigmaS10Tbl st_3230 ((A0.setP 0 1).setS 0 5) d230 = true := rfl
private def d226_l5 : List DesubTree := d230 :: d226_l6
private theorem d226_l5_ok : checkDesubChildren certSigmaS10Tbl st_3230 (A0.setP 0 1) 0 T 5 d226_l5 = true := checkDesubChildren_cons_of d230_ok d226_l6_ok
private def d231 : DesubTree := (DL 0)
private theorem d231_ok : checkDesubTree certSigmaS10Tbl st_3230 ((A0.setP 0 1).setS 0 4) d231 = true := rfl
private def d226_l4 : List DesubTree := d231 :: d226_l5
private theorem d226_l4_ok : checkDesubChildren certSigmaS10Tbl st_3230 (A0.setP 0 1) 0 T 4 d226_l4 = true := checkDesubChildren_cons_of d231_ok d226_l5_ok
private def d232 : DesubTree := (DL 0)
private theorem d232_ok : checkDesubTree certSigmaS10Tbl st_3230 ((A0.setP 0 1).setS 0 3) d232 = true := rfl
private def d226_l3 : List DesubTree := d232 :: d226_l4
private theorem d226_l3_ok : checkDesubChildren certSigmaS10Tbl st_3230 (A0.setP 0 1) 0 T 3 d226_l3 = true := checkDesubChildren_cons_of d232_ok d226_l4_ok
private def d233 : DesubTree := (DL 0)
private theorem d233_ok : checkDesubTree certSigmaS10Tbl st_3230 ((A0.setP 0 1).setS 0 2) d233 = true := rfl
private def d226_l2 : List DesubTree := d233 :: d226_l3
private theorem d226_l2_ok : checkDesubChildren certSigmaS10Tbl st_3230 (A0.setP 0 1) 0 T 2 d226_l2 = true := checkDesubChildren_cons_of d233_ok d226_l3_ok
private def d234 : DesubTree := (DL 0)
private theorem d234_ok : checkDesubTree certSigmaS10Tbl st_3230 ((A0.setP 0 1).setS 0 1) d234 = true := rfl
private def d226_l1 : List DesubTree := d234 :: d226_l2
private theorem d226_l1_ok : checkDesubChildren certSigmaS10Tbl st_3230 (A0.setP 0 1) 0 T 1 d226_l1 = true := checkDesubChildren_cons_of d234_ok d226_l2_ok
private def d235 : DesubTree := (DL 0)
private theorem d235_ok : checkDesubTree certSigmaS10Tbl st_3230 ((A0.setP 0 1).setS 0 0) d235 = true := rfl
private def d226_l0 : List DesubTree := d235 :: d226_l1
private theorem d226_l0_ok : checkDesubChildren certSigmaS10Tbl st_3230 (A0.setP 0 1) 0 T 0 d226_l0 = true := checkDesubChildren_cons_of d235_ok d226_l1_ok
private def d226 : DesubTree := BS 0 d226_l0
private theorem d226_ok : checkDesubTree certSigmaS10Tbl st_3230 (A0.setP 0 1) d226 = true := checkDesubTree_branchS_of rfl d226_l0_ok
private def d225_l1 : List DesubTree := d226 :: d225_tl
private theorem d225_l1_ok : checkDesubChildren certSigmaS10Tbl st_3230 A0 0 F 1 d225_l1 = true := checkDesubChildren_cons_of d226_ok d225_tl_ok
private def d236 : DesubTree := (DR 0)
private theorem d236_ok : checkDesubTree certSigmaS10Tbl st_3230 (A0.setP 0 0) d236 = true := rfl
private def d225_l0 : List DesubTree := d236 :: d225_l1
private theorem d225_l0_ok : checkDesubChildren certSigmaS10Tbl st_3230 A0 0 F 0 d225_l0 = true := checkDesubChildren_cons_of d236_ok d225_l1_ok
private def d225 : DesubTree := BP 0 d225_l0
private theorem d225_ok : checkDesubTree certSigmaS10Tbl st_3230 A0 d225 = true := checkDesubTree_branchP_of rfl d225_l0_ok
private theorem st_3230_ok : ∃ st mv, certSigmaS10Tbl.get 3230 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3230) (mv := MD d225) rfl (checkSigmaMove_desub_of rfl d225_ok)

private def st_3231 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d237_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DN (SW 699 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d237_tl_ok : checkDesubChildren certSigmaS10Tbl st_3231 A0 0 T 0 d237_tl = true := rfl
private def d237 : DesubTree := BS 0 d237_tl
private theorem d237_ok : checkDesubTree certSigmaS10Tbl st_3231 A0 d237 = true := checkDesubTree_branchS_of rfl d237_tl_ok
private theorem st_3231_ok : ∃ st mv, certSigmaS10Tbl.get 3231 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3231) (mv := MD d237) rfl (checkSigmaMove_desub_of rfl d237_ok)

private def st_3232 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 7)
private def d238_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d238_tl_ok : checkDesubChildren certSigmaS10Tbl st_3232 A0 0 F 2 d238_tl = true := rfl
private def d239_tl : List DesubTree := []
private theorem d239_tl_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 11 d239_tl = true := rfl
private def d240_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d240_tl_ok : checkDesubChildren certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 10) 1 F 2 d240_tl = true := rfl
private def d241_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3627 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3629 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d241_tl_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 9 d241_tl = true := rfl
private def d242 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3623 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3625 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d242_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 8) d242 = true := rfl
private def d241_l8 : List DesubTree := d242 :: d241_tl
private theorem d241_l8_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 8 d241_l8 = true := checkDesubChildren_cons_of d242_ok d241_tl_ok
private def d243 : DesubTree := (DL 0)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 7) d243 = true := rfl
private def d241_l7 : List DesubTree := d243 :: d241_l8
private theorem d241_l7_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 7 d241_l7 = true := checkDesubChildren_cons_of d243_ok d241_l8_ok
private def d244 : DesubTree := (DL 0)
private theorem d244_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 6) d244 = true := rfl
private def d241_l6 : List DesubTree := d244 :: d241_l7
private theorem d241_l6_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 6 d241_l6 = true := checkDesubChildren_cons_of d244_ok d241_l7_ok
private def d245 : DesubTree := (DL 0)
private theorem d245_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 5) d245 = true := rfl
private def d241_l5 : List DesubTree := d245 :: d241_l6
private theorem d241_l5_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 5 d241_l5 = true := checkDesubChildren_cons_of d245_ok d241_l6_ok
private def d246 : DesubTree := (DL 0)
private theorem d246_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 4) d246 = true := rfl
private def d241_l4 : List DesubTree := d246 :: d241_l5
private theorem d241_l4_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 4 d241_l4 = true := checkDesubChildren_cons_of d246_ok d241_l5_ok
private def d247 : DesubTree := (DL 0)
private theorem d247_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 3) d247 = true := rfl
private def d241_l3 : List DesubTree := d247 :: d241_l4
private theorem d241_l3_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 3 d241_l3 = true := checkDesubChildren_cons_of d247_ok d241_l4_ok
private def d248 : DesubTree := (DL 0)
private theorem d248_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 2) d248 = true := rfl
private def d241_l2 : List DesubTree := d248 :: d241_l3
private theorem d241_l2_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 2 d241_l2 = true := checkDesubChildren_cons_of d248_ok d241_l3_ok
private def d249 : DesubTree := (DL 0)
private theorem d249_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 1) d249 = true := rfl
private def d241_l1 : List DesubTree := d249 :: d241_l2
private theorem d241_l1_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 1 d241_l1 = true := checkDesubChildren_cons_of d249_ok d241_l2_ok
private def d250 : DesubTree := (DL 0)
private theorem d250_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 0) d250 = true := rfl
private def d241_l0 : List DesubTree := d250 :: d241_l1
private theorem d241_l0_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 0 d241_l0 = true := checkDesubChildren_cons_of d250_ok d241_l1_ok
private def d241 : DesubTree := BS 0 d241_l0
private theorem d241_ok : checkDesubTree certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 1) d241 = true := checkDesubTree_branchS_of rfl d241_l0_ok
private def d240_l1 : List DesubTree := d241 :: d240_tl
private theorem d240_l1_ok : checkDesubChildren certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 10) 1 F 1 d240_l1 = true := checkDesubChildren_cons_of d241_ok d240_tl_ok
private def d251 : DesubTree := (DR 4)
private theorem d251_ok : checkDesubTree certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 10).setP 1 0) d251 = true := rfl
private def d240_l0 : List DesubTree := d251 :: d240_l1
private theorem d240_l0_ok : checkDesubChildren certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 10) 1 F 0 d240_l0 = true := checkDesubChildren_cons_of d251_ok d240_l1_ok
private def d240 : DesubTree := BP 1 d240_l0
private theorem d240_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 10) d240 = true := checkDesubTree_branchP_of rfl d240_l0_ok
private def d239_l10 : List DesubTree := d240 :: d239_tl
private theorem d239_l10_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 10 d239_l10 = true := checkDesubChildren_cons_of d240_ok d239_tl_ok
private def d252 : DesubTree := (DG 3 0)
private theorem d252_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 9) d252 = true := rfl
private def d239_l9 : List DesubTree := d252 :: d239_l10
private theorem d239_l9_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 9 d239_l9 = true := checkDesubChildren_cons_of d252_ok d239_l10_ok
private def d253_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d253_tl_ok : checkDesubChildren certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 8) 1 F 2 d253_tl = true := rfl
private def d254_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3626 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3628 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d254_tl_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 9 d254_tl = true := rfl
private def d255 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3622 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3624 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d255_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 8) d255 = true := rfl
private def d254_l8 : List DesubTree := d255 :: d254_tl
private theorem d254_l8_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 8 d254_l8 = true := checkDesubChildren_cons_of d255_ok d254_tl_ok
private def d256 : DesubTree := (DL 0)
private theorem d256_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 7) d256 = true := rfl
private def d254_l7 : List DesubTree := d256 :: d254_l8
private theorem d254_l7_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 7 d254_l7 = true := checkDesubChildren_cons_of d256_ok d254_l8_ok
private def d257 : DesubTree := (DL 0)
private theorem d257_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 6) d257 = true := rfl
private def d254_l6 : List DesubTree := d257 :: d254_l7
private theorem d254_l6_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 6 d254_l6 = true := checkDesubChildren_cons_of d257_ok d254_l7_ok
private def d258 : DesubTree := (DL 0)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 5) d258 = true := rfl
private def d254_l5 : List DesubTree := d258 :: d254_l6
private theorem d254_l5_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 5 d254_l5 = true := checkDesubChildren_cons_of d258_ok d254_l6_ok
private def d259 : DesubTree := (DL 0)
private theorem d259_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 4) d259 = true := rfl
private def d254_l4 : List DesubTree := d259 :: d254_l5
private theorem d254_l4_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 4 d254_l4 = true := checkDesubChildren_cons_of d259_ok d254_l5_ok
private def d260 : DesubTree := (DL 0)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 3) d260 = true := rfl
private def d254_l3 : List DesubTree := d260 :: d254_l4
private theorem d254_l3_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 3 d254_l3 = true := checkDesubChildren_cons_of d260_ok d254_l4_ok
private def d261 : DesubTree := (DL 0)
private theorem d261_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 2) d261 = true := rfl
private def d254_l2 : List DesubTree := d261 :: d254_l3
private theorem d254_l2_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 2 d254_l2 = true := checkDesubChildren_cons_of d261_ok d254_l3_ok
private def d262 : DesubTree := (DL 0)
private theorem d262_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 1) d262 = true := rfl
private def d254_l1 : List DesubTree := d262 :: d254_l2
private theorem d254_l1_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 1 d254_l1 = true := checkDesubChildren_cons_of d262_ok d254_l2_ok
private def d263 : DesubTree := (DL 0)
private theorem d263_ok : checkDesubTree certSigmaS10Tbl st_3232 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 0) d263 = true := rfl
private def d254_l0 : List DesubTree := d263 :: d254_l1
private theorem d254_l0_ok : checkDesubChildren certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 0 d254_l0 = true := checkDesubChildren_cons_of d263_ok d254_l1_ok
private def d254 : DesubTree := BS 0 d254_l0
private theorem d254_ok : checkDesubTree certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 1) d254 = true := checkDesubTree_branchS_of rfl d254_l0_ok
private def d253_l1 : List DesubTree := d254 :: d253_tl
private theorem d253_l1_ok : checkDesubChildren certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 8) 1 F 1 d253_l1 = true := checkDesubChildren_cons_of d254_ok d253_tl_ok
private def d264 : DesubTree := (DR 4)
private theorem d264_ok : checkDesubTree certSigmaS10Tbl st_3232 (((A0.setP 0 1).setS 2 8).setP 1 0) d264 = true := rfl
private def d253_l0 : List DesubTree := d264 :: d253_l1
private theorem d253_l0_ok : checkDesubChildren certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 8) 1 F 0 d253_l0 = true := checkDesubChildren_cons_of d264_ok d253_l1_ok
private def d253 : DesubTree := BP 1 d253_l0
private theorem d253_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 8) d253 = true := checkDesubTree_branchP_of rfl d253_l0_ok
private def d239_l8 : List DesubTree := d253 :: d239_l9
private theorem d239_l8_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 8 d239_l8 = true := checkDesubChildren_cons_of d253_ok d239_l9_ok
private def d265 : DesubTree := (DG 3 0)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 7) d265 = true := rfl
private def d239_l7 : List DesubTree := d265 :: d239_l8
private theorem d239_l7_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 7 d239_l7 = true := checkDesubChildren_cons_of d265_ok d239_l8_ok
private def d266 : DesubTree := (DG 3 0)
private theorem d266_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 6) d266 = true := rfl
private def d239_l6 : List DesubTree := d266 :: d239_l7
private theorem d239_l6_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 6 d239_l6 = true := checkDesubChildren_cons_of d266_ok d239_l7_ok
private def d267 : DesubTree := (DG 3 0)
private theorem d267_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 5) d267 = true := rfl
private def d239_l5 : List DesubTree := d267 :: d239_l6
private theorem d239_l5_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 5 d239_l5 = true := checkDesubChildren_cons_of d267_ok d239_l6_ok
private def d268 : DesubTree := (DG 3 0)
private theorem d268_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 4) d268 = true := rfl
private def d239_l4 : List DesubTree := d268 :: d239_l5
private theorem d239_l4_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 4 d239_l4 = true := checkDesubChildren_cons_of d268_ok d239_l5_ok
private def d269 : DesubTree := (DG 3 0)
private theorem d269_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 3) d269 = true := rfl
private def d239_l3 : List DesubTree := d269 :: d239_l4
private theorem d239_l3_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 3 d239_l3 = true := checkDesubChildren_cons_of d269_ok d239_l4_ok
private def d270 : DesubTree := (DG 3 0)
private theorem d270_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 2) d270 = true := rfl
private def d239_l2 : List DesubTree := d270 :: d239_l3
private theorem d239_l2_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 2 d239_l2 = true := checkDesubChildren_cons_of d270_ok d239_l3_ok
private def d271 : DesubTree := (DG 3 0)
private theorem d271_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 1) d271 = true := rfl
private def d239_l1 : List DesubTree := d271 :: d239_l2
private theorem d239_l1_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 1 d239_l1 = true := checkDesubChildren_cons_of d271_ok d239_l2_ok
private def d272 : DesubTree := (DG 3 0)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl st_3232 ((A0.setP 0 1).setS 2 0) d272 = true := rfl
private def d239_l0 : List DesubTree := d272 :: d239_l1
private theorem d239_l0_ok : checkDesubChildren certSigmaS10Tbl st_3232 (A0.setP 0 1) 2 T 0 d239_l0 = true := checkDesubChildren_cons_of d272_ok d239_l1_ok
private def d239 : DesubTree := BS 2 d239_l0
private theorem d239_ok : checkDesubTree certSigmaS10Tbl st_3232 (A0.setP 0 1) d239 = true := checkDesubTree_branchS_of rfl d239_l0_ok
private def d238_l1 : List DesubTree := d239 :: d238_tl
private theorem d238_l1_ok : checkDesubChildren certSigmaS10Tbl st_3232 A0 0 F 1 d238_l1 = true := checkDesubChildren_cons_of d239_ok d238_tl_ok
private def d273 : DesubTree := (DR 0)
private theorem d273_ok : checkDesubTree certSigmaS10Tbl st_3232 (A0.setP 0 0) d273 = true := rfl
private def d238_l0 : List DesubTree := d273 :: d238_l1
private theorem d238_l0_ok : checkDesubChildren certSigmaS10Tbl st_3232 A0 0 F 0 d238_l0 = true := checkDesubChildren_cons_of d273_ok d238_l1_ok
private def d238 : DesubTree := BP 0 d238_l0
private theorem d238_ok : checkDesubTree certSigmaS10Tbl st_3232 A0 d238 = true := checkDesubTree_branchP_of rfl d238_l0_ok
private theorem st_3232_ok : ∃ st mv, certSigmaS10Tbl.get 3232 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3232) (mv := MD d238) rfl (checkSigmaMove_desub_of rfl d238_ok)

private def st_3233 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d274_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d274_tl_ok : checkDesubChildren certSigmaS10Tbl st_3233 A0 0 F 2 d274_tl = true := rfl
private def d275_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1320 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1323 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d275_tl_ok : checkDesubChildren certSigmaS10Tbl st_3233 (A0.setP 0 1) 0 T 9 d275_tl = true := rfl
private def d276 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3630 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3631 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d276_ok : checkDesubTree certSigmaS10Tbl st_3233 ((A0.setP 0 1).setS 0 8) d276 = true := rfl
private def d275_l8 : List DesubTree := d276 :: d275_tl
private theorem d275_l8_ok : checkDesubChildren certSigmaS10Tbl st_3233 (A0.setP 0 1) 0 T 8 d275_l8 = true := checkDesubChildren_cons_of d276_ok d275_tl_ok
private def d277 : DesubTree := (DL 0)
private theorem d277_ok : checkDesubTree certSigmaS10Tbl st_3233 ((A0.setP 0 1).setS 0 7) d277 = true := rfl
private def d275_l7 : List DesubTree := d277 :: d275_l8
private theorem d275_l7_ok : checkDesubChildren certSigmaS10Tbl st_3233 (A0.setP 0 1) 0 T 7 d275_l7 = true := checkDesubChildren_cons_of d277_ok d275_l8_ok
private def d278 : DesubTree := (DL 0)
private theorem d278_ok : checkDesubTree certSigmaS10Tbl st_3233 ((A0.setP 0 1).setS 0 6) d278 = true := rfl
private def d275_l6 : List DesubTree := d278 :: d275_l7
private theorem d275_l6_ok : checkDesubChildren certSigmaS10Tbl st_3233 (A0.setP 0 1) 0 T 6 d275_l6 = true := checkDesubChildren_cons_of d278_ok d275_l7_ok
private def d279 : DesubTree := (DL 0)
private theorem d279_ok : checkDesubTree certSigmaS10Tbl st_3233 ((A0.setP 0 1).setS 0 5) d279 = true := rfl
private def d275_l5 : List DesubTree := d279 :: d275_l6
private theorem d275_l5_ok : checkDesubChildren certSigmaS10Tbl st_3233 (A0.setP 0 1) 0 T 5 d275_l5 = true := checkDesubChildren_cons_of d279_ok d275_l6_ok
private def d280 : DesubTree := (DL 0)
private theorem d280_ok : checkDesubTree certSigmaS10Tbl st_3233 ((A0.setP 0 1).setS 0 4) d280 = true := rfl
private def d275_l4 : List DesubTree := d280 :: d275_l5
private theorem d275_l4_ok : checkDesubChildren certSigmaS10Tbl st_3233 (A0.setP 0 1) 0 T 4 d275_l4 = true := checkDesubChildren_cons_of d280_ok d275_l5_ok
private def d281 : DesubTree := (DL 0)
private theorem d281_ok : checkDesubTree certSigmaS10Tbl st_3233 ((A0.setP 0 1).setS 0 3) d281 = true := rfl
private def d275_l3 : List DesubTree := d281 :: d275_l4
private theorem d275_l3_ok : checkDesubChildren certSigmaS10Tbl st_3233 (A0.setP 0 1) 0 T 3 d275_l3 = true := checkDesubChildren_cons_of d281_ok d275_l4_ok
private def d282 : DesubTree := (DL 0)
private theorem d282_ok : checkDesubTree certSigmaS10Tbl st_3233 ((A0.setP 0 1).setS 0 2) d282 = true := rfl
private def d275_l2 : List DesubTree := d282 :: d275_l3
private theorem d275_l2_ok : checkDesubChildren certSigmaS10Tbl st_3233 (A0.setP 0 1) 0 T 2 d275_l2 = true := checkDesubChildren_cons_of d282_ok d275_l3_ok
private def d283 : DesubTree := (DL 0)
private theorem d283_ok : checkDesubTree certSigmaS10Tbl st_3233 ((A0.setP 0 1).setS 0 1) d283 = true := rfl
private def d275_l1 : List DesubTree := d283 :: d275_l2
private theorem d275_l1_ok : checkDesubChildren certSigmaS10Tbl st_3233 (A0.setP 0 1) 0 T 1 d275_l1 = true := checkDesubChildren_cons_of d283_ok d275_l2_ok
private def d284 : DesubTree := (DL 0)
private theorem d284_ok : checkDesubTree certSigmaS10Tbl st_3233 ((A0.setP 0 1).setS 0 0) d284 = true := rfl
private def d275_l0 : List DesubTree := d284 :: d275_l1
private theorem d275_l0_ok : checkDesubChildren certSigmaS10Tbl st_3233 (A0.setP 0 1) 0 T 0 d275_l0 = true := checkDesubChildren_cons_of d284_ok d275_l1_ok
private def d275 : DesubTree := BS 0 d275_l0
private theorem d275_ok : checkDesubTree certSigmaS10Tbl st_3233 (A0.setP 0 1) d275 = true := checkDesubTree_branchS_of rfl d275_l0_ok
private def d274_l1 : List DesubTree := d275 :: d274_tl
private theorem d274_l1_ok : checkDesubChildren certSigmaS10Tbl st_3233 A0 0 F 1 d274_l1 = true := checkDesubChildren_cons_of d275_ok d274_tl_ok
private def d285 : DesubTree := (DR 0)
private theorem d285_ok : checkDesubTree certSigmaS10Tbl st_3233 (A0.setP 0 0) d285 = true := rfl
private def d274_l0 : List DesubTree := d285 :: d274_l1
private theorem d274_l0_ok : checkDesubChildren certSigmaS10Tbl st_3233 A0 0 F 0 d274_l0 = true := checkDesubChildren_cons_of d285_ok d274_l1_ok
private def d274 : DesubTree := BP 0 d274_l0
private theorem d274_ok : checkDesubTree certSigmaS10Tbl st_3233 A0 d274 = true := checkDesubTree_branchP_of rfl d274_l0_ok
private theorem st_3233_ok : ∃ st mv, certSigmaS10Tbl.get 3233 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3233) (mv := MD d274) rfl (checkSigmaMove_desub_of rfl d274_ok)

private def st_3234 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d286_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d286_tl_ok : checkDesubChildren certSigmaS10Tbl st_3234 A0 0 F 2 d286_tl = true := rfl
private def d287_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3634 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3635 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d287_tl_ok : checkDesubChildren certSigmaS10Tbl st_3234 (A0.setP 0 1) 0 T 9 d287_tl = true := rfl
private def d288 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3632 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3633 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d288_ok : checkDesubTree certSigmaS10Tbl st_3234 ((A0.setP 0 1).setS 0 8) d288 = true := rfl
private def d287_l8 : List DesubTree := d288 :: d287_tl
private theorem d287_l8_ok : checkDesubChildren certSigmaS10Tbl st_3234 (A0.setP 0 1) 0 T 8 d287_l8 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d289 : DesubTree := (DL 0)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl st_3234 ((A0.setP 0 1).setS 0 7) d289 = true := rfl
private def d287_l7 : List DesubTree := d289 :: d287_l8
private theorem d287_l7_ok : checkDesubChildren certSigmaS10Tbl st_3234 (A0.setP 0 1) 0 T 7 d287_l7 = true := checkDesubChildren_cons_of d289_ok d287_l8_ok
private def d290 : DesubTree := (DL 0)
private theorem d290_ok : checkDesubTree certSigmaS10Tbl st_3234 ((A0.setP 0 1).setS 0 6) d290 = true := rfl
private def d287_l6 : List DesubTree := d290 :: d287_l7
private theorem d287_l6_ok : checkDesubChildren certSigmaS10Tbl st_3234 (A0.setP 0 1) 0 T 6 d287_l6 = true := checkDesubChildren_cons_of d290_ok d287_l7_ok
private def d291 : DesubTree := (DL 0)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl st_3234 ((A0.setP 0 1).setS 0 5) d291 = true := rfl
private def d287_l5 : List DesubTree := d291 :: d287_l6
private theorem d287_l5_ok : checkDesubChildren certSigmaS10Tbl st_3234 (A0.setP 0 1) 0 T 5 d287_l5 = true := checkDesubChildren_cons_of d291_ok d287_l6_ok
private def d292 : DesubTree := (DL 0)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl st_3234 ((A0.setP 0 1).setS 0 4) d292 = true := rfl
private def d287_l4 : List DesubTree := d292 :: d287_l5
private theorem d287_l4_ok : checkDesubChildren certSigmaS10Tbl st_3234 (A0.setP 0 1) 0 T 4 d287_l4 = true := checkDesubChildren_cons_of d292_ok d287_l5_ok
private def d293 : DesubTree := (DL 0)
private theorem d293_ok : checkDesubTree certSigmaS10Tbl st_3234 ((A0.setP 0 1).setS 0 3) d293 = true := rfl
private def d287_l3 : List DesubTree := d293 :: d287_l4
private theorem d287_l3_ok : checkDesubChildren certSigmaS10Tbl st_3234 (A0.setP 0 1) 0 T 3 d287_l3 = true := checkDesubChildren_cons_of d293_ok d287_l4_ok
private def d294 : DesubTree := (DL 0)
private theorem d294_ok : checkDesubTree certSigmaS10Tbl st_3234 ((A0.setP 0 1).setS 0 2) d294 = true := rfl
private def d287_l2 : List DesubTree := d294 :: d287_l3
private theorem d287_l2_ok : checkDesubChildren certSigmaS10Tbl st_3234 (A0.setP 0 1) 0 T 2 d287_l2 = true := checkDesubChildren_cons_of d294_ok d287_l3_ok
private def d295 : DesubTree := (DL 0)
private theorem d295_ok : checkDesubTree certSigmaS10Tbl st_3234 ((A0.setP 0 1).setS 0 1) d295 = true := rfl
private def d287_l1 : List DesubTree := d295 :: d287_l2
private theorem d287_l1_ok : checkDesubChildren certSigmaS10Tbl st_3234 (A0.setP 0 1) 0 T 1 d287_l1 = true := checkDesubChildren_cons_of d295_ok d287_l2_ok
private def d296 : DesubTree := (DL 0)
private theorem d296_ok : checkDesubTree certSigmaS10Tbl st_3234 ((A0.setP 0 1).setS 0 0) d296 = true := rfl
private def d287_l0 : List DesubTree := d296 :: d287_l1
private theorem d287_l0_ok : checkDesubChildren certSigmaS10Tbl st_3234 (A0.setP 0 1) 0 T 0 d287_l0 = true := checkDesubChildren_cons_of d296_ok d287_l1_ok
private def d287 : DesubTree := BS 0 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS10Tbl st_3234 (A0.setP 0 1) d287 = true := checkDesubTree_branchS_of rfl d287_l0_ok
private def d286_l1 : List DesubTree := d287 :: d286_tl
private theorem d286_l1_ok : checkDesubChildren certSigmaS10Tbl st_3234 A0 0 F 1 d286_l1 = true := checkDesubChildren_cons_of d287_ok d286_tl_ok
private def d297 : DesubTree := (DR 0)
private theorem d297_ok : checkDesubTree certSigmaS10Tbl st_3234 (A0.setP 0 0) d297 = true := rfl
private def d286_l0 : List DesubTree := d297 :: d286_l1
private theorem d286_l0_ok : checkDesubChildren certSigmaS10Tbl st_3234 A0 0 F 0 d286_l0 = true := checkDesubChildren_cons_of d297_ok d286_l1_ok
private def d286 : DesubTree := BP 0 d286_l0
private theorem d286_ok : checkDesubTree certSigmaS10Tbl st_3234 A0 d286 = true := checkDesubTree_branchP_of rfl d286_l0_ok
private theorem st_3234_ok : ∃ st mv, certSigmaS10Tbl.get 3234 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3234) (mv := MD d286) rfl (checkSigmaMove_desub_of rfl d286_ok)

private def st_3235 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F]] [] [F])] 7)
private def d298_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d298_tl_ok : checkDesubChildren certSigmaS10Tbl st_3235 A0 0 T 7 d298_tl = true := rfl
private def d299_tl : List DesubTree := [(DG 3 1)]
private theorem d299_tl_ok : checkDesubChildren certSigmaS10Tbl st_3235 (A0.setS 0 6) 2 F 8 d299_tl = true := rfl
private def d300_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 729 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d300_tl_ok : checkDesubChildren certSigmaS10Tbl st_3235 ((A0.setS 0 6).setP 2 7) 1 T 0 d300_tl = true := rfl
private def d300 : DesubTree := BS 1 d300_tl
private theorem d300_ok : checkDesubTree certSigmaS10Tbl st_3235 ((A0.setS 0 6).setP 2 7) d300 = true := checkDesubTree_branchS_of rfl d300_tl_ok
private def d299_l7 : List DesubTree := d300 :: d299_tl
private theorem d299_l7_ok : checkDesubChildren certSigmaS10Tbl st_3235 (A0.setS 0 6) 2 F 7 d299_l7 = true := checkDesubChildren_cons_of d300_ok d299_tl_ok
private def d301 : DesubTree := (DG 3 1)
private theorem d301_ok : checkDesubTree certSigmaS10Tbl st_3235 ((A0.setS 0 6).setP 2 6) d301 = true := rfl
private def d299_l6 : List DesubTree := d301 :: d299_l7
private theorem d299_l6_ok : checkDesubChildren certSigmaS10Tbl st_3235 (A0.setS 0 6) 2 F 6 d299_l6 = true := checkDesubChildren_cons_of d301_ok d299_l7_ok
private def d302 : DesubTree := (DG 3 1)
private theorem d302_ok : checkDesubTree certSigmaS10Tbl st_3235 ((A0.setS 0 6).setP 2 5) d302 = true := rfl
private def d299_l5 : List DesubTree := d302 :: d299_l6
private theorem d299_l5_ok : checkDesubChildren certSigmaS10Tbl st_3235 (A0.setS 0 6) 2 F 5 d299_l5 = true := checkDesubChildren_cons_of d302_ok d299_l6_ok
private def d303 : DesubTree := (DG 3 1)
private theorem d303_ok : checkDesubTree certSigmaS10Tbl st_3235 ((A0.setS 0 6).setP 2 4) d303 = true := rfl
private def d299_l4 : List DesubTree := d303 :: d299_l5
private theorem d299_l4_ok : checkDesubChildren certSigmaS10Tbl st_3235 (A0.setS 0 6) 2 F 4 d299_l4 = true := checkDesubChildren_cons_of d303_ok d299_l5_ok
private def d304 : DesubTree := (DG 3 1)
private theorem d304_ok : checkDesubTree certSigmaS10Tbl st_3235 ((A0.setS 0 6).setP 2 3) d304 = true := rfl
private def d299_l3 : List DesubTree := d304 :: d299_l4
private theorem d299_l3_ok : checkDesubChildren certSigmaS10Tbl st_3235 (A0.setS 0 6) 2 F 3 d299_l3 = true := checkDesubChildren_cons_of d304_ok d299_l4_ok
private def d305 : DesubTree := (DG 3 1)
private theorem d305_ok : checkDesubTree certSigmaS10Tbl st_3235 ((A0.setS 0 6).setP 2 2) d305 = true := rfl
private def d299_l2 : List DesubTree := d305 :: d299_l3
private theorem d299_l2_ok : checkDesubChildren certSigmaS10Tbl st_3235 (A0.setS 0 6) 2 F 2 d299_l2 = true := checkDesubChildren_cons_of d305_ok d299_l3_ok
private def d306 : DesubTree := (DG 3 1)
private theorem d306_ok : checkDesubTree certSigmaS10Tbl st_3235 ((A0.setS 0 6).setP 2 1) d306 = true := rfl
private def d299_l1 : List DesubTree := d306 :: d299_l2
private theorem d299_l1_ok : checkDesubChildren certSigmaS10Tbl st_3235 (A0.setS 0 6) 2 F 1 d299_l1 = true := checkDesubChildren_cons_of d306_ok d299_l2_ok
private def d307 : DesubTree := (DG 3 1)
private theorem d307_ok : checkDesubTree certSigmaS10Tbl st_3235 ((A0.setS 0 6).setP 2 0) d307 = true := rfl
private def d299_l0 : List DesubTree := d307 :: d299_l1
private theorem d299_l0_ok : checkDesubChildren certSigmaS10Tbl st_3235 (A0.setS 0 6) 2 F 0 d299_l0 = true := checkDesubChildren_cons_of d307_ok d299_l1_ok
private def d299 : DesubTree := BP 2 d299_l0
private theorem d299_ok : checkDesubTree certSigmaS10Tbl st_3235 (A0.setS 0 6) d299 = true := checkDesubTree_branchP_of rfl d299_l0_ok
private def d298_l6 : List DesubTree := d299 :: d298_tl
private theorem d298_l6_ok : checkDesubChildren certSigmaS10Tbl st_3235 A0 0 T 6 d298_l6 = true := checkDesubChildren_cons_of d299_ok d298_tl_ok
private def d308 : DesubTree := (DL 0)
private theorem d308_ok : checkDesubTree certSigmaS10Tbl st_3235 (A0.setS 0 5) d308 = true := rfl
private def d298_l5 : List DesubTree := d308 :: d298_l6
private theorem d298_l5_ok : checkDesubChildren certSigmaS10Tbl st_3235 A0 0 T 5 d298_l5 = true := checkDesubChildren_cons_of d308_ok d298_l6_ok
private def d309 : DesubTree := (DL 0)
private theorem d309_ok : checkDesubTree certSigmaS10Tbl st_3235 (A0.setS 0 4) d309 = true := rfl
private def d298_l4 : List DesubTree := d309 :: d298_l5
private theorem d298_l4_ok : checkDesubChildren certSigmaS10Tbl st_3235 A0 0 T 4 d298_l4 = true := checkDesubChildren_cons_of d309_ok d298_l5_ok
private def d310 : DesubTree := (DL 0)
private theorem d310_ok : checkDesubTree certSigmaS10Tbl st_3235 (A0.setS 0 3) d310 = true := rfl
private def d298_l3 : List DesubTree := d310 :: d298_l4
private theorem d298_l3_ok : checkDesubChildren certSigmaS10Tbl st_3235 A0 0 T 3 d298_l3 = true := checkDesubChildren_cons_of d310_ok d298_l4_ok
private def d311 : DesubTree := (DL 0)
private theorem d311_ok : checkDesubTree certSigmaS10Tbl st_3235 (A0.setS 0 2) d311 = true := rfl
private def d298_l2 : List DesubTree := d311 :: d298_l3
private theorem d298_l2_ok : checkDesubChildren certSigmaS10Tbl st_3235 A0 0 T 2 d298_l2 = true := checkDesubChildren_cons_of d311_ok d298_l3_ok
private def d312 : DesubTree := (DL 0)
private theorem d312_ok : checkDesubTree certSigmaS10Tbl st_3235 (A0.setS 0 1) d312 = true := rfl
private def d298_l1 : List DesubTree := d312 :: d298_l2
private theorem d298_l1_ok : checkDesubChildren certSigmaS10Tbl st_3235 A0 0 T 1 d298_l1 = true := checkDesubChildren_cons_of d312_ok d298_l2_ok
private def d313 : DesubTree := (DL 0)
private theorem d313_ok : checkDesubTree certSigmaS10Tbl st_3235 (A0.setS 0 0) d313 = true := rfl
private def d298_l0 : List DesubTree := d313 :: d298_l1
private theorem d298_l0_ok : checkDesubChildren certSigmaS10Tbl st_3235 A0 0 T 0 d298_l0 = true := checkDesubChildren_cons_of d313_ok d298_l1_ok
private def d298 : DesubTree := BS 0 d298_l0
private theorem d298_ok : checkDesubTree certSigmaS10Tbl st_3235 A0 d298 = true := checkDesubTree_branchS_of rfl d298_l0_ok
private theorem st_3235_ok : ∃ st mv, certSigmaS10Tbl.get 3235 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3235) (mv := MD d298) rfl (checkSigmaMove_desub_of rfl d298_ok)

private def st_3236 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 7)
private def d314_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d314_tl_ok : checkDesubChildren certSigmaS10Tbl st_3236 A0 0 T 7 d314_tl = true := rfl
private def d315_tl : List DesubTree := [(DG 3 1)]
private theorem d315_tl_ok : checkDesubChildren certSigmaS10Tbl st_3236 (A0.setS 0 6) 2 F 8 d315_tl = true := rfl
private def d316_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3731 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d316_tl_ok : checkDesubChildren certSigmaS10Tbl st_3236 ((A0.setS 0 6).setP 2 7) 1 T 0 d316_tl = true := rfl
private def d316 : DesubTree := BS 1 d316_tl
private theorem d316_ok : checkDesubTree certSigmaS10Tbl st_3236 ((A0.setS 0 6).setP 2 7) d316 = true := checkDesubTree_branchS_of rfl d316_tl_ok
private def d315_l7 : List DesubTree := d316 :: d315_tl
private theorem d315_l7_ok : checkDesubChildren certSigmaS10Tbl st_3236 (A0.setS 0 6) 2 F 7 d315_l7 = true := checkDesubChildren_cons_of d316_ok d315_tl_ok
private def d317 : DesubTree := (DG 3 1)
private theorem d317_ok : checkDesubTree certSigmaS10Tbl st_3236 ((A0.setS 0 6).setP 2 6) d317 = true := rfl
private def d315_l6 : List DesubTree := d317 :: d315_l7
private theorem d315_l6_ok : checkDesubChildren certSigmaS10Tbl st_3236 (A0.setS 0 6) 2 F 6 d315_l6 = true := checkDesubChildren_cons_of d317_ok d315_l7_ok
private def d318 : DesubTree := (DG 3 1)
private theorem d318_ok : checkDesubTree certSigmaS10Tbl st_3236 ((A0.setS 0 6).setP 2 5) d318 = true := rfl
private def d315_l5 : List DesubTree := d318 :: d315_l6
private theorem d315_l5_ok : checkDesubChildren certSigmaS10Tbl st_3236 (A0.setS 0 6) 2 F 5 d315_l5 = true := checkDesubChildren_cons_of d318_ok d315_l6_ok
private def d319 : DesubTree := (DG 3 1)
private theorem d319_ok : checkDesubTree certSigmaS10Tbl st_3236 ((A0.setS 0 6).setP 2 4) d319 = true := rfl
private def d315_l4 : List DesubTree := d319 :: d315_l5
private theorem d315_l4_ok : checkDesubChildren certSigmaS10Tbl st_3236 (A0.setS 0 6) 2 F 4 d315_l4 = true := checkDesubChildren_cons_of d319_ok d315_l5_ok
private def d320 : DesubTree := (DG 3 1)
private theorem d320_ok : checkDesubTree certSigmaS10Tbl st_3236 ((A0.setS 0 6).setP 2 3) d320 = true := rfl
private def d315_l3 : List DesubTree := d320 :: d315_l4
private theorem d315_l3_ok : checkDesubChildren certSigmaS10Tbl st_3236 (A0.setS 0 6) 2 F 3 d315_l3 = true := checkDesubChildren_cons_of d320_ok d315_l4_ok
private def d321 : DesubTree := (DG 3 1)
private theorem d321_ok : checkDesubTree certSigmaS10Tbl st_3236 ((A0.setS 0 6).setP 2 2) d321 = true := rfl
private def d315_l2 : List DesubTree := d321 :: d315_l3
private theorem d315_l2_ok : checkDesubChildren certSigmaS10Tbl st_3236 (A0.setS 0 6) 2 F 2 d315_l2 = true := checkDesubChildren_cons_of d321_ok d315_l3_ok
private def d322 : DesubTree := (DG 3 1)
private theorem d322_ok : checkDesubTree certSigmaS10Tbl st_3236 ((A0.setS 0 6).setP 2 1) d322 = true := rfl
private def d315_l1 : List DesubTree := d322 :: d315_l2
private theorem d315_l1_ok : checkDesubChildren certSigmaS10Tbl st_3236 (A0.setS 0 6) 2 F 1 d315_l1 = true := checkDesubChildren_cons_of d322_ok d315_l2_ok
private def d323 : DesubTree := (DG 3 1)
private theorem d323_ok : checkDesubTree certSigmaS10Tbl st_3236 ((A0.setS 0 6).setP 2 0) d323 = true := rfl
private def d315_l0 : List DesubTree := d323 :: d315_l1
private theorem d315_l0_ok : checkDesubChildren certSigmaS10Tbl st_3236 (A0.setS 0 6) 2 F 0 d315_l0 = true := checkDesubChildren_cons_of d323_ok d315_l1_ok
private def d315 : DesubTree := BP 2 d315_l0
private theorem d315_ok : checkDesubTree certSigmaS10Tbl st_3236 (A0.setS 0 6) d315 = true := checkDesubTree_branchP_of rfl d315_l0_ok
private def d314_l6 : List DesubTree := d315 :: d314_tl
private theorem d314_l6_ok : checkDesubChildren certSigmaS10Tbl st_3236 A0 0 T 6 d314_l6 = true := checkDesubChildren_cons_of d315_ok d314_tl_ok
private def d324 : DesubTree := (DL 0)
private theorem d324_ok : checkDesubTree certSigmaS10Tbl st_3236 (A0.setS 0 5) d324 = true := rfl
private def d314_l5 : List DesubTree := d324 :: d314_l6
private theorem d314_l5_ok : checkDesubChildren certSigmaS10Tbl st_3236 A0 0 T 5 d314_l5 = true := checkDesubChildren_cons_of d324_ok d314_l6_ok
private def d325 : DesubTree := (DL 0)
private theorem d325_ok : checkDesubTree certSigmaS10Tbl st_3236 (A0.setS 0 4) d325 = true := rfl
private def d314_l4 : List DesubTree := d325 :: d314_l5
private theorem d314_l4_ok : checkDesubChildren certSigmaS10Tbl st_3236 A0 0 T 4 d314_l4 = true := checkDesubChildren_cons_of d325_ok d314_l5_ok
private def d326 : DesubTree := (DL 0)
private theorem d326_ok : checkDesubTree certSigmaS10Tbl st_3236 (A0.setS 0 3) d326 = true := rfl
private def d314_l3 : List DesubTree := d326 :: d314_l4
private theorem d314_l3_ok : checkDesubChildren certSigmaS10Tbl st_3236 A0 0 T 3 d314_l3 = true := checkDesubChildren_cons_of d326_ok d314_l4_ok
private def d327 : DesubTree := (DL 0)
private theorem d327_ok : checkDesubTree certSigmaS10Tbl st_3236 (A0.setS 0 2) d327 = true := rfl
private def d314_l2 : List DesubTree := d327 :: d314_l3
private theorem d314_l2_ok : checkDesubChildren certSigmaS10Tbl st_3236 A0 0 T 2 d314_l2 = true := checkDesubChildren_cons_of d327_ok d314_l3_ok
private def d328 : DesubTree := (DL 0)
private theorem d328_ok : checkDesubTree certSigmaS10Tbl st_3236 (A0.setS 0 1) d328 = true := rfl
private def d314_l1 : List DesubTree := d328 :: d314_l2
private theorem d314_l1_ok : checkDesubChildren certSigmaS10Tbl st_3236 A0 0 T 1 d314_l1 = true := checkDesubChildren_cons_of d328_ok d314_l2_ok
private def d329 : DesubTree := (DL 0)
private theorem d329_ok : checkDesubTree certSigmaS10Tbl st_3236 (A0.setS 0 0) d329 = true := rfl
private def d314_l0 : List DesubTree := d329 :: d314_l1
private theorem d314_l0_ok : checkDesubChildren certSigmaS10Tbl st_3236 A0 0 T 0 d314_l0 = true := checkDesubChildren_cons_of d329_ok d314_l1_ok
private def d314 : DesubTree := BS 0 d314_l0
private theorem d314_ok : checkDesubTree certSigmaS10Tbl st_3236 A0 d314 = true := checkDesubTree_branchS_of rfl d314_l0_ok
private theorem st_3236_ok : ∃ st mv, certSigmaS10Tbl.get 3236 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3236) (mv := MD d314) rfl (checkSigmaMove_desub_of rfl d314_ok)

private def st_3237 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F]] [] [F])] 7)
private def d330_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d330_tl_ok : checkDesubChildren certSigmaS10Tbl st_3237 A0 0 F 2 d330_tl = true := rfl
private def d331_tl : List DesubTree := []
private theorem d331_tl_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 11 d331_tl = true := rfl
private def d332_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d332_tl_ok : checkDesubChildren certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 10) 1 F 2 d332_tl = true := rfl
private def d333_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 691 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d333_tl_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 9 d333_tl = true := rfl
private def d334 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d334_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 8) d334 = true := rfl
private def d333_l8 : List DesubTree := d334 :: d333_tl
private theorem d333_l8_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 8 d333_l8 = true := checkDesubChildren_cons_of d334_ok d333_tl_ok
private def d335 : DesubTree := (DL 0)
private theorem d335_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 7) d335 = true := rfl
private def d333_l7 : List DesubTree := d335 :: d333_l8
private theorem d333_l7_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 7 d333_l7 = true := checkDesubChildren_cons_of d335_ok d333_l8_ok
private def d336 : DesubTree := (DL 0)
private theorem d336_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 6) d336 = true := rfl
private def d333_l6 : List DesubTree := d336 :: d333_l7
private theorem d333_l6_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 6 d333_l6 = true := checkDesubChildren_cons_of d336_ok d333_l7_ok
private def d337 : DesubTree := (DL 0)
private theorem d337_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 5) d337 = true := rfl
private def d333_l5 : List DesubTree := d337 :: d333_l6
private theorem d333_l5_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 5 d333_l5 = true := checkDesubChildren_cons_of d337_ok d333_l6_ok
private def d338 : DesubTree := (DL 0)
private theorem d338_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 4) d338 = true := rfl
private def d333_l4 : List DesubTree := d338 :: d333_l5
private theorem d333_l4_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 4 d333_l4 = true := checkDesubChildren_cons_of d338_ok d333_l5_ok
private def d339 : DesubTree := (DL 0)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 3) d339 = true := rfl
private def d333_l3 : List DesubTree := d339 :: d333_l4
private theorem d333_l3_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 3 d333_l3 = true := checkDesubChildren_cons_of d339_ok d333_l4_ok
private def d340 : DesubTree := (DL 0)
private theorem d340_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 2) d340 = true := rfl
private def d333_l2 : List DesubTree := d340 :: d333_l3
private theorem d333_l2_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 2 d333_l2 = true := checkDesubChildren_cons_of d340_ok d333_l3_ok
private def d341 : DesubTree := (DL 0)
private theorem d341_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 1) d341 = true := rfl
private def d333_l1 : List DesubTree := d341 :: d333_l2
private theorem d333_l1_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 1 d333_l1 = true := checkDesubChildren_cons_of d341_ok d333_l2_ok
private def d342 : DesubTree := (DL 0)
private theorem d342_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 0) d342 = true := rfl
private def d333_l0 : List DesubTree := d342 :: d333_l1
private theorem d333_l0_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 0 d333_l0 = true := checkDesubChildren_cons_of d342_ok d333_l1_ok
private def d333 : DesubTree := BS 0 d333_l0
private theorem d333_ok : checkDesubTree certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 1) d333 = true := checkDesubTree_branchS_of rfl d333_l0_ok
private def d332_l1 : List DesubTree := d333 :: d332_tl
private theorem d332_l1_ok : checkDesubChildren certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 10) 1 F 1 d332_l1 = true := checkDesubChildren_cons_of d333_ok d332_tl_ok
private def d343 : DesubTree := (DR 4)
private theorem d343_ok : checkDesubTree certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 10).setP 1 0) d343 = true := rfl
private def d332_l0 : List DesubTree := d343 :: d332_l1
private theorem d332_l0_ok : checkDesubChildren certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 10) 1 F 0 d332_l0 = true := checkDesubChildren_cons_of d343_ok d332_l1_ok
private def d332 : DesubTree := BP 1 d332_l0
private theorem d332_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 10) d332 = true := checkDesubTree_branchP_of rfl d332_l0_ok
private def d331_l10 : List DesubTree := d332 :: d331_tl
private theorem d331_l10_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 10 d331_l10 = true := checkDesubChildren_cons_of d332_ok d331_tl_ok
private def d344 : DesubTree := (DG 3 0)
private theorem d344_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 9) d344 = true := rfl
private def d331_l9 : List DesubTree := d344 :: d331_l10
private theorem d331_l9_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 9 d331_l9 = true := checkDesubChildren_cons_of d344_ok d331_l10_ok
private def d345_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d345_tl_ok : checkDesubChildren certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 8) 1 F 2 d345_tl = true := rfl
private def d346_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 690 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 692 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d346_tl_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 9 d346_tl = true := rfl
private def d347 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 688 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d347_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 8) d347 = true := rfl
private def d346_l8 : List DesubTree := d347 :: d346_tl
private theorem d346_l8_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 8 d346_l8 = true := checkDesubChildren_cons_of d347_ok d346_tl_ok
private def d348 : DesubTree := (DL 0)
private theorem d348_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 7) d348 = true := rfl
private def d346_l7 : List DesubTree := d348 :: d346_l8
private theorem d346_l7_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 7 d346_l7 = true := checkDesubChildren_cons_of d348_ok d346_l8_ok
private def d349 : DesubTree := (DL 0)
private theorem d349_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 6) d349 = true := rfl
private def d346_l6 : List DesubTree := d349 :: d346_l7
private theorem d346_l6_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 6 d346_l6 = true := checkDesubChildren_cons_of d349_ok d346_l7_ok
private def d350 : DesubTree := (DL 0)
private theorem d350_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 5) d350 = true := rfl
private def d346_l5 : List DesubTree := d350 :: d346_l6
private theorem d346_l5_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 5 d346_l5 = true := checkDesubChildren_cons_of d350_ok d346_l6_ok
private def d351 : DesubTree := (DL 0)
private theorem d351_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 4) d351 = true := rfl
private def d346_l4 : List DesubTree := d351 :: d346_l5
private theorem d346_l4_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 4 d346_l4 = true := checkDesubChildren_cons_of d351_ok d346_l5_ok
private def d352 : DesubTree := (DL 0)
private theorem d352_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 3) d352 = true := rfl
private def d346_l3 : List DesubTree := d352 :: d346_l4
private theorem d346_l3_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 3 d346_l3 = true := checkDesubChildren_cons_of d352_ok d346_l4_ok
private def d353 : DesubTree := (DL 0)
private theorem d353_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 2) d353 = true := rfl
private def d346_l2 : List DesubTree := d353 :: d346_l3
private theorem d346_l2_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 2 d346_l2 = true := checkDesubChildren_cons_of d353_ok d346_l3_ok
private def d354 : DesubTree := (DL 0)
private theorem d354_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 1) d354 = true := rfl
private def d346_l1 : List DesubTree := d354 :: d346_l2
private theorem d346_l1_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 1 d346_l1 = true := checkDesubChildren_cons_of d354_ok d346_l2_ok
private def d355 : DesubTree := (DL 0)
private theorem d355_ok : checkDesubTree certSigmaS10Tbl st_3237 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 0) d355 = true := rfl
private def d346_l0 : List DesubTree := d355 :: d346_l1
private theorem d346_l0_ok : checkDesubChildren certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 0 d346_l0 = true := checkDesubChildren_cons_of d355_ok d346_l1_ok
private def d346 : DesubTree := BS 0 d346_l0
private theorem d346_ok : checkDesubTree certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 1) d346 = true := checkDesubTree_branchS_of rfl d346_l0_ok
private def d345_l1 : List DesubTree := d346 :: d345_tl
private theorem d345_l1_ok : checkDesubChildren certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 8) 1 F 1 d345_l1 = true := checkDesubChildren_cons_of d346_ok d345_tl_ok
private def d356 : DesubTree := (DR 4)
private theorem d356_ok : checkDesubTree certSigmaS10Tbl st_3237 (((A0.setP 0 1).setS 2 8).setP 1 0) d356 = true := rfl
private def d345_l0 : List DesubTree := d356 :: d345_l1
private theorem d345_l0_ok : checkDesubChildren certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 8) 1 F 0 d345_l0 = true := checkDesubChildren_cons_of d356_ok d345_l1_ok
private def d345 : DesubTree := BP 1 d345_l0
private theorem d345_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 8) d345 = true := checkDesubTree_branchP_of rfl d345_l0_ok
private def d331_l8 : List DesubTree := d345 :: d331_l9
private theorem d331_l8_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 8 d331_l8 = true := checkDesubChildren_cons_of d345_ok d331_l9_ok
private def d357 : DesubTree := (DG 3 0)
private theorem d357_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 7) d357 = true := rfl
private def d331_l7 : List DesubTree := d357 :: d331_l8
private theorem d331_l7_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 7 d331_l7 = true := checkDesubChildren_cons_of d357_ok d331_l8_ok
private def d358 : DesubTree := (DG 3 0)
private theorem d358_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 6) d358 = true := rfl
private def d331_l6 : List DesubTree := d358 :: d331_l7
private theorem d331_l6_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 6 d331_l6 = true := checkDesubChildren_cons_of d358_ok d331_l7_ok
private def d359 : DesubTree := (DG 3 0)
private theorem d359_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 5) d359 = true := rfl
private def d331_l5 : List DesubTree := d359 :: d331_l6
private theorem d331_l5_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 5 d331_l5 = true := checkDesubChildren_cons_of d359_ok d331_l6_ok
private def d360 : DesubTree := (DG 3 0)
private theorem d360_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 4) d360 = true := rfl
private def d331_l4 : List DesubTree := d360 :: d331_l5
private theorem d331_l4_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 4 d331_l4 = true := checkDesubChildren_cons_of d360_ok d331_l5_ok
private def d361 : DesubTree := (DG 3 0)
private theorem d361_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 3) d361 = true := rfl
private def d331_l3 : List DesubTree := d361 :: d331_l4
private theorem d331_l3_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 3 d331_l3 = true := checkDesubChildren_cons_of d361_ok d331_l4_ok
private def d362 : DesubTree := (DG 3 0)
private theorem d362_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 2) d362 = true := rfl
private def d331_l2 : List DesubTree := d362 :: d331_l3
private theorem d331_l2_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 2 d331_l2 = true := checkDesubChildren_cons_of d362_ok d331_l3_ok
private def d363 : DesubTree := (DG 3 0)
private theorem d363_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 1) d363 = true := rfl
private def d331_l1 : List DesubTree := d363 :: d331_l2
private theorem d331_l1_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 1 d331_l1 = true := checkDesubChildren_cons_of d363_ok d331_l2_ok
private def d364 : DesubTree := (DG 3 0)
private theorem d364_ok : checkDesubTree certSigmaS10Tbl st_3237 ((A0.setP 0 1).setS 2 0) d364 = true := rfl
private def d331_l0 : List DesubTree := d364 :: d331_l1
private theorem d331_l0_ok : checkDesubChildren certSigmaS10Tbl st_3237 (A0.setP 0 1) 2 T 0 d331_l0 = true := checkDesubChildren_cons_of d364_ok d331_l1_ok
private def d331 : DesubTree := BS 2 d331_l0
private theorem d331_ok : checkDesubTree certSigmaS10Tbl st_3237 (A0.setP 0 1) d331 = true := checkDesubTree_branchS_of rfl d331_l0_ok
private def d330_l1 : List DesubTree := d331 :: d330_tl
private theorem d330_l1_ok : checkDesubChildren certSigmaS10Tbl st_3237 A0 0 F 1 d330_l1 = true := checkDesubChildren_cons_of d331_ok d330_tl_ok
private def d365 : DesubTree := (DR 0)
private theorem d365_ok : checkDesubTree certSigmaS10Tbl st_3237 (A0.setP 0 0) d365 = true := rfl
private def d330_l0 : List DesubTree := d365 :: d330_l1
private theorem d330_l0_ok : checkDesubChildren certSigmaS10Tbl st_3237 A0 0 F 0 d330_l0 = true := checkDesubChildren_cons_of d365_ok d330_l1_ok
private def d330 : DesubTree := BP 0 d330_l0
private theorem d330_ok : checkDesubTree certSigmaS10Tbl st_3237 A0 d330 = true := checkDesubTree_branchP_of rfl d330_l0_ok
private theorem st_3237_ok : ∃ st mv, certSigmaS10Tbl.get 3237 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3237) (mv := MD d330) rfl (checkSigmaMove_desub_of rfl d330_ok)

private def st_3238 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d366_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d366_tl_ok : checkDesubChildren certSigmaS10Tbl st_3238 A0 0 F 2 d366_tl = true := rfl
private def d367_tl : List DesubTree := [(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3639 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3640 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d367_tl_ok : checkDesubChildren certSigmaS10Tbl st_3238 (A0.setP 0 1) 0 T 9 d367_tl = true := rfl
private def d368 : DesubTree := (BP 1 [(DG 3 1),(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3637 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3638 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d368_ok : checkDesubTree certSigmaS10Tbl st_3238 ((A0.setP 0 1).setS 0 8) d368 = true := rfl
private def d367_l8 : List DesubTree := d368 :: d367_tl
private theorem d367_l8_ok : checkDesubChildren certSigmaS10Tbl st_3238 (A0.setP 0 1) 0 T 8 d367_l8 = true := checkDesubChildren_cons_of d368_ok d367_tl_ok
private def d369 : DesubTree := (DL 0)
private theorem d369_ok : checkDesubTree certSigmaS10Tbl st_3238 ((A0.setP 0 1).setS 0 7) d369 = true := rfl
private def d367_l7 : List DesubTree := d369 :: d367_l8
private theorem d367_l7_ok : checkDesubChildren certSigmaS10Tbl st_3238 (A0.setP 0 1) 0 T 7 d367_l7 = true := checkDesubChildren_cons_of d369_ok d367_l8_ok
private def d370 : DesubTree := (DL 0)
private theorem d370_ok : checkDesubTree certSigmaS10Tbl st_3238 ((A0.setP 0 1).setS 0 6) d370 = true := rfl
private def d367_l6 : List DesubTree := d370 :: d367_l7
private theorem d367_l6_ok : checkDesubChildren certSigmaS10Tbl st_3238 (A0.setP 0 1) 0 T 6 d367_l6 = true := checkDesubChildren_cons_of d370_ok d367_l7_ok
private def d371 : DesubTree := (DL 0)
private theorem d371_ok : checkDesubTree certSigmaS10Tbl st_3238 ((A0.setP 0 1).setS 0 5) d371 = true := rfl
private def d367_l5 : List DesubTree := d371 :: d367_l6
private theorem d367_l5_ok : checkDesubChildren certSigmaS10Tbl st_3238 (A0.setP 0 1) 0 T 5 d367_l5 = true := checkDesubChildren_cons_of d371_ok d367_l6_ok
private def d372 : DesubTree := (DL 0)
private theorem d372_ok : checkDesubTree certSigmaS10Tbl st_3238 ((A0.setP 0 1).setS 0 4) d372 = true := rfl
private def d367_l4 : List DesubTree := d372 :: d367_l5
private theorem d367_l4_ok : checkDesubChildren certSigmaS10Tbl st_3238 (A0.setP 0 1) 0 T 4 d367_l4 = true := checkDesubChildren_cons_of d372_ok d367_l5_ok
private def d373 : DesubTree := (DL 0)
private theorem d373_ok : checkDesubTree certSigmaS10Tbl st_3238 ((A0.setP 0 1).setS 0 3) d373 = true := rfl
private def d367_l3 : List DesubTree := d373 :: d367_l4
private theorem d367_l3_ok : checkDesubChildren certSigmaS10Tbl st_3238 (A0.setP 0 1) 0 T 3 d367_l3 = true := checkDesubChildren_cons_of d373_ok d367_l4_ok
private def d374 : DesubTree := (DL 0)
private theorem d374_ok : checkDesubTree certSigmaS10Tbl st_3238 ((A0.setP 0 1).setS 0 2) d374 = true := rfl
private def d367_l2 : List DesubTree := d374 :: d367_l3
private theorem d367_l2_ok : checkDesubChildren certSigmaS10Tbl st_3238 (A0.setP 0 1) 0 T 2 d367_l2 = true := checkDesubChildren_cons_of d374_ok d367_l3_ok
private def d375 : DesubTree := (DL 0)
private theorem d375_ok : checkDesubTree certSigmaS10Tbl st_3238 ((A0.setP 0 1).setS 0 1) d375 = true := rfl
private def d367_l1 : List DesubTree := d375 :: d367_l2
private theorem d367_l1_ok : checkDesubChildren certSigmaS10Tbl st_3238 (A0.setP 0 1) 0 T 1 d367_l1 = true := checkDesubChildren_cons_of d375_ok d367_l2_ok
private def d376 : DesubTree := (DL 0)
private theorem d376_ok : checkDesubTree certSigmaS10Tbl st_3238 ((A0.setP 0 1).setS 0 0) d376 = true := rfl
private def d367_l0 : List DesubTree := d376 :: d367_l1
private theorem d367_l0_ok : checkDesubChildren certSigmaS10Tbl st_3238 (A0.setP 0 1) 0 T 0 d367_l0 = true := checkDesubChildren_cons_of d376_ok d367_l1_ok
private def d367 : DesubTree := BS 0 d367_l0
private theorem d367_ok : checkDesubTree certSigmaS10Tbl st_3238 (A0.setP 0 1) d367 = true := checkDesubTree_branchS_of rfl d367_l0_ok
private def d366_l1 : List DesubTree := d367 :: d366_tl
private theorem d366_l1_ok : checkDesubChildren certSigmaS10Tbl st_3238 A0 0 F 1 d366_l1 = true := checkDesubChildren_cons_of d367_ok d366_tl_ok
private def d377 : DesubTree := (DR 0)
private theorem d377_ok : checkDesubTree certSigmaS10Tbl st_3238 (A0.setP 0 0) d377 = true := rfl
private def d366_l0 : List DesubTree := d377 :: d366_l1
private theorem d366_l0_ok : checkDesubChildren certSigmaS10Tbl st_3238 A0 0 F 0 d366_l0 = true := checkDesubChildren_cons_of d377_ok d366_l1_ok
private def d366 : DesubTree := BP 0 d366_l0
private theorem d366_ok : checkDesubTree certSigmaS10Tbl st_3238 A0 d366 = true := checkDesubTree_branchP_of rfl d366_l0_ok
private theorem st_3238_ok : ∃ st mv, certSigmaS10Tbl.get 3238 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3238) (mv := MD d366) rfl (checkSigmaMove_desub_of rfl d366_ok)

private def st_3239 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d378_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d378_tl_ok : checkDesubChildren certSigmaS10Tbl st_3239 A0 0 F 2 d378_tl = true := rfl
private def d379_tl : List DesubTree := []
private theorem d379_tl_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 11 d379_tl = true := rfl
private def d380_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d380_tl_ok : checkDesubChildren certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 10) 1 F 2 d380_tl = true := rfl
private def d381_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3644 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3646 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d381_tl_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 9 d381_tl = true := rfl
private def d382 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3642 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3643 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d382_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 8) d382 = true := rfl
private def d381_l8 : List DesubTree := d382 :: d381_tl
private theorem d381_l8_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 8 d381_l8 = true := checkDesubChildren_cons_of d382_ok d381_tl_ok
private def d383 : DesubTree := (DL 0)
private theorem d383_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 7) d383 = true := rfl
private def d381_l7 : List DesubTree := d383 :: d381_l8
private theorem d381_l7_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 7 d381_l7 = true := checkDesubChildren_cons_of d383_ok d381_l8_ok
private def d384 : DesubTree := (DL 0)
private theorem d384_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 6) d384 = true := rfl
private def d381_l6 : List DesubTree := d384 :: d381_l7
private theorem d381_l6_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 6 d381_l6 = true := checkDesubChildren_cons_of d384_ok d381_l7_ok
private def d385 : DesubTree := (DL 0)
private theorem d385_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 5) d385 = true := rfl
private def d381_l5 : List DesubTree := d385 :: d381_l6
private theorem d381_l5_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 5 d381_l5 = true := checkDesubChildren_cons_of d385_ok d381_l6_ok
private def d386 : DesubTree := (DL 0)
private theorem d386_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 4) d386 = true := rfl
private def d381_l4 : List DesubTree := d386 :: d381_l5
private theorem d381_l4_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 4 d381_l4 = true := checkDesubChildren_cons_of d386_ok d381_l5_ok
private def d387 : DesubTree := (DL 0)
private theorem d387_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 3) d387 = true := rfl
private def d381_l3 : List DesubTree := d387 :: d381_l4
private theorem d381_l3_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 3 d381_l3 = true := checkDesubChildren_cons_of d387_ok d381_l4_ok
private def d388 : DesubTree := (DL 0)
private theorem d388_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 2) d388 = true := rfl
private def d381_l2 : List DesubTree := d388 :: d381_l3
private theorem d381_l2_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 2 d381_l2 = true := checkDesubChildren_cons_of d388_ok d381_l3_ok
private def d389 : DesubTree := (DL 0)
private theorem d389_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 1) d389 = true := rfl
private def d381_l1 : List DesubTree := d389 :: d381_l2
private theorem d381_l1_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 1 d381_l1 = true := checkDesubChildren_cons_of d389_ok d381_l2_ok
private def d390 : DesubTree := (DL 0)
private theorem d390_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 10).setP 1 1).setS 0 0) d390 = true := rfl
private def d381_l0 : List DesubTree := d390 :: d381_l1
private theorem d381_l0_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) 0 T 0 d381_l0 = true := checkDesubChildren_cons_of d390_ok d381_l1_ok
private def d381 : DesubTree := BS 0 d381_l0
private theorem d381_ok : checkDesubTree certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 1) d381 = true := checkDesubTree_branchS_of rfl d381_l0_ok
private def d380_l1 : List DesubTree := d381 :: d380_tl
private theorem d380_l1_ok : checkDesubChildren certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 10) 1 F 1 d380_l1 = true := checkDesubChildren_cons_of d381_ok d380_tl_ok
private def d391 : DesubTree := (DR 4)
private theorem d391_ok : checkDesubTree certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 10).setP 1 0) d391 = true := rfl
private def d380_l0 : List DesubTree := d391 :: d380_l1
private theorem d380_l0_ok : checkDesubChildren certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 10) 1 F 0 d380_l0 = true := checkDesubChildren_cons_of d391_ok d380_l1_ok
private def d380 : DesubTree := BP 1 d380_l0
private theorem d380_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 10) d380 = true := checkDesubTree_branchP_of rfl d380_l0_ok
private def d379_l10 : List DesubTree := d380 :: d379_tl
private theorem d379_l10_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 10 d379_l10 = true := checkDesubChildren_cons_of d380_ok d379_tl_ok
private def d392 : DesubTree := (DG 3 0)
private theorem d392_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 9) d392 = true := rfl
private def d379_l9 : List DesubTree := d392 :: d379_l10
private theorem d379_l9_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 9 d379_l9 = true := checkDesubChildren_cons_of d392_ok d379_l10_ok
private def d393_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d393_tl_ok : checkDesubChildren certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 8) 1 F 2 d393_tl = true := rfl
private def d394_tl : List DesubTree := [(DL 0),(BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 913 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3645 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d394_tl_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 9 d394_tl = true := rfl
private def d395 : DesubTree := (BP 2 [(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3641 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 926 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d395_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 8) d395 = true := rfl
private def d394_l8 : List DesubTree := d395 :: d394_tl
private theorem d394_l8_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 8 d394_l8 = true := checkDesubChildren_cons_of d395_ok d394_tl_ok
private def d396 : DesubTree := (DL 0)
private theorem d396_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 7) d396 = true := rfl
private def d394_l7 : List DesubTree := d396 :: d394_l8
private theorem d394_l7_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 7 d394_l7 = true := checkDesubChildren_cons_of d396_ok d394_l8_ok
private def d397 : DesubTree := (DL 0)
private theorem d397_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 6) d397 = true := rfl
private def d394_l6 : List DesubTree := d397 :: d394_l7
private theorem d394_l6_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 6 d394_l6 = true := checkDesubChildren_cons_of d397_ok d394_l7_ok
private def d398 : DesubTree := (DL 0)
private theorem d398_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 5) d398 = true := rfl
private def d394_l5 : List DesubTree := d398 :: d394_l6
private theorem d394_l5_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 5 d394_l5 = true := checkDesubChildren_cons_of d398_ok d394_l6_ok
private def d399 : DesubTree := (DL 0)
private theorem d399_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 4) d399 = true := rfl
private def d394_l4 : List DesubTree := d399 :: d394_l5
private theorem d394_l4_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 4 d394_l4 = true := checkDesubChildren_cons_of d399_ok d394_l5_ok
private def d400 : DesubTree := (DL 0)
private theorem d400_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 3) d400 = true := rfl
private def d394_l3 : List DesubTree := d400 :: d394_l4
private theorem d394_l3_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 3 d394_l3 = true := checkDesubChildren_cons_of d400_ok d394_l4_ok
private def d401 : DesubTree := (DL 0)
private theorem d401_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 2) d401 = true := rfl
private def d394_l2 : List DesubTree := d401 :: d394_l3
private theorem d394_l2_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 2 d394_l2 = true := checkDesubChildren_cons_of d401_ok d394_l3_ok
private def d402 : DesubTree := (DL 0)
private theorem d402_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 1) d402 = true := rfl
private def d394_l1 : List DesubTree := d402 :: d394_l2
private theorem d394_l1_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 1 d394_l1 = true := checkDesubChildren_cons_of d402_ok d394_l2_ok
private def d403 : DesubTree := (DL 0)
private theorem d403_ok : checkDesubTree certSigmaS10Tbl st_3239 ((((A0.setP 0 1).setS 2 8).setP 1 1).setS 0 0) d403 = true := rfl
private def d394_l0 : List DesubTree := d403 :: d394_l1
private theorem d394_l0_ok : checkDesubChildren certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) 0 T 0 d394_l0 = true := checkDesubChildren_cons_of d403_ok d394_l1_ok
private def d394 : DesubTree := BS 0 d394_l0
private theorem d394_ok : checkDesubTree certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 1) d394 = true := checkDesubTree_branchS_of rfl d394_l0_ok
private def d393_l1 : List DesubTree := d394 :: d393_tl
private theorem d393_l1_ok : checkDesubChildren certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 8) 1 F 1 d393_l1 = true := checkDesubChildren_cons_of d394_ok d393_tl_ok
private def d404 : DesubTree := (DR 4)
private theorem d404_ok : checkDesubTree certSigmaS10Tbl st_3239 (((A0.setP 0 1).setS 2 8).setP 1 0) d404 = true := rfl
private def d393_l0 : List DesubTree := d404 :: d393_l1
private theorem d393_l0_ok : checkDesubChildren certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 8) 1 F 0 d393_l0 = true := checkDesubChildren_cons_of d404_ok d393_l1_ok
private def d393 : DesubTree := BP 1 d393_l0
private theorem d393_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 8) d393 = true := checkDesubTree_branchP_of rfl d393_l0_ok
private def d379_l8 : List DesubTree := d393 :: d379_l9
private theorem d379_l8_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 8 d379_l8 = true := checkDesubChildren_cons_of d393_ok d379_l9_ok
private def d405 : DesubTree := (DG 3 0)
private theorem d405_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 7) d405 = true := rfl
private def d379_l7 : List DesubTree := d405 :: d379_l8
private theorem d379_l7_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 7 d379_l7 = true := checkDesubChildren_cons_of d405_ok d379_l8_ok
private def d406 : DesubTree := (DG 3 0)
private theorem d406_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 6) d406 = true := rfl
private def d379_l6 : List DesubTree := d406 :: d379_l7
private theorem d379_l6_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 6 d379_l6 = true := checkDesubChildren_cons_of d406_ok d379_l7_ok
private def d407 : DesubTree := (DG 3 0)
private theorem d407_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 5) d407 = true := rfl
private def d379_l5 : List DesubTree := d407 :: d379_l6
private theorem d379_l5_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 5 d379_l5 = true := checkDesubChildren_cons_of d407_ok d379_l6_ok
private def d408 : DesubTree := (DG 3 0)
private theorem d408_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 4) d408 = true := rfl
private def d379_l4 : List DesubTree := d408 :: d379_l5
private theorem d379_l4_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 4 d379_l4 = true := checkDesubChildren_cons_of d408_ok d379_l5_ok
private def d409 : DesubTree := (DG 3 0)
private theorem d409_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 3) d409 = true := rfl
private def d379_l3 : List DesubTree := d409 :: d379_l4
private theorem d379_l3_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 3 d379_l3 = true := checkDesubChildren_cons_of d409_ok d379_l4_ok
private def d410 : DesubTree := (DG 3 0)
private theorem d410_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 2) d410 = true := rfl
private def d379_l2 : List DesubTree := d410 :: d379_l3
private theorem d379_l2_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 2 d379_l2 = true := checkDesubChildren_cons_of d410_ok d379_l3_ok
private def d411 : DesubTree := (DG 3 0)
private theorem d411_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 1) d411 = true := rfl
private def d379_l1 : List DesubTree := d411 :: d379_l2
private theorem d379_l1_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 1 d379_l1 = true := checkDesubChildren_cons_of d411_ok d379_l2_ok
private def d412 : DesubTree := (DG 3 0)
private theorem d412_ok : checkDesubTree certSigmaS10Tbl st_3239 ((A0.setP 0 1).setS 2 0) d412 = true := rfl
private def d379_l0 : List DesubTree := d412 :: d379_l1
private theorem d379_l0_ok : checkDesubChildren certSigmaS10Tbl st_3239 (A0.setP 0 1) 2 T 0 d379_l0 = true := checkDesubChildren_cons_of d412_ok d379_l1_ok
private def d379 : DesubTree := BS 2 d379_l0
private theorem d379_ok : checkDesubTree certSigmaS10Tbl st_3239 (A0.setP 0 1) d379 = true := checkDesubTree_branchS_of rfl d379_l0_ok
private def d378_l1 : List DesubTree := d379 :: d378_tl
private theorem d378_l1_ok : checkDesubChildren certSigmaS10Tbl st_3239 A0 0 F 1 d378_l1 = true := checkDesubChildren_cons_of d379_ok d378_tl_ok
private def d413 : DesubTree := (DR 0)
private theorem d413_ok : checkDesubTree certSigmaS10Tbl st_3239 (A0.setP 0 0) d413 = true := rfl
private def d378_l0 : List DesubTree := d413 :: d378_l1
private theorem d378_l0_ok : checkDesubChildren certSigmaS10Tbl st_3239 A0 0 F 0 d378_l0 = true := checkDesubChildren_cons_of d413_ok d378_l1_ok
private def d378 : DesubTree := BP 0 d378_l0
private theorem d378_ok : checkDesubTree certSigmaS10Tbl st_3239 A0 d378 = true := checkDesubTree_branchP_of rfl d378_l0_ok
private theorem st_3239_ok : ∃ st mv, certSigmaS10Tbl.get 3239 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3239) (mv := MD d378) rfl (checkSigmaMove_desub_of rfl d378_ok)

private def st_3240 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d414_tl : List DesubTree := []
private theorem d414_tl_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 11 d414_tl = true := rfl
private def d415_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d415_tl_ok : checkDesubChildren certSigmaS10Tbl st_3240 (A0.setS 0 10) 2 F 2 d415_tl = true := rfl
private def d416_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 9 0),(DG 3 0),(BP 1 [(DG 2 1),(DN (SW 698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d416_tl_ok : checkDesubChildren certSigmaS10Tbl st_3240 ((A0.setS 0 10).setP 2 1) 1 T 0 d416_tl = true := rfl
private def d416 : DesubTree := BS 1 d416_tl
private theorem d416_ok : checkDesubTree certSigmaS10Tbl st_3240 ((A0.setS 0 10).setP 2 1) d416 = true := checkDesubTree_branchS_of rfl d416_tl_ok
private def d415_l1 : List DesubTree := d416 :: d415_tl
private theorem d415_l1_ok : checkDesubChildren certSigmaS10Tbl st_3240 (A0.setS 0 10) 2 F 1 d415_l1 = true := checkDesubChildren_cons_of d416_ok d415_tl_ok
private def d417 : DesubTree := (DG 3 1)
private theorem d417_ok : checkDesubTree certSigmaS10Tbl st_3240 ((A0.setS 0 10).setP 2 0) d417 = true := rfl
private def d415_l0 : List DesubTree := d417 :: d415_l1
private theorem d415_l0_ok : checkDesubChildren certSigmaS10Tbl st_3240 (A0.setS 0 10) 2 F 0 d415_l0 = true := checkDesubChildren_cons_of d417_ok d415_l1_ok
private def d415 : DesubTree := BP 2 d415_l0
private theorem d415_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 10) d415 = true := checkDesubTree_branchP_of rfl d415_l0_ok
private def d414_l10 : List DesubTree := d415 :: d414_tl
private theorem d414_l10_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 10 d414_l10 = true := checkDesubChildren_cons_of d415_ok d414_tl_ok
private def d418 : DesubTree := (DL 0)
private theorem d418_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 9) d418 = true := rfl
private def d414_l9 : List DesubTree := d418 :: d414_l10
private theorem d414_l9_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 9 d414_l9 = true := checkDesubChildren_cons_of d418_ok d414_l10_ok
private def d419 : DesubTree := (DL 0)
private theorem d419_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 8) d419 = true := rfl
private def d414_l8 : List DesubTree := d419 :: d414_l9
private theorem d414_l8_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 8 d414_l8 = true := checkDesubChildren_cons_of d419_ok d414_l9_ok
private def d420 : DesubTree := (DL 0)
private theorem d420_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 7) d420 = true := rfl
private def d414_l7 : List DesubTree := d420 :: d414_l8
private theorem d414_l7_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 7 d414_l7 = true := checkDesubChildren_cons_of d420_ok d414_l8_ok
private def d421 : DesubTree := (DL 0)
private theorem d421_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 6) d421 = true := rfl
private def d414_l6 : List DesubTree := d421 :: d414_l7
private theorem d414_l6_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 6 d414_l6 = true := checkDesubChildren_cons_of d421_ok d414_l7_ok
private def d422 : DesubTree := (DL 0)
private theorem d422_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 5) d422 = true := rfl
private def d414_l5 : List DesubTree := d422 :: d414_l6
private theorem d414_l5_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 5 d414_l5 = true := checkDesubChildren_cons_of d422_ok d414_l6_ok
private def d423 : DesubTree := (DL 0)
private theorem d423_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 4) d423 = true := rfl
private def d414_l4 : List DesubTree := d423 :: d414_l5
private theorem d414_l4_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 4 d414_l4 = true := checkDesubChildren_cons_of d423_ok d414_l5_ok
private def d424 : DesubTree := (DL 0)
private theorem d424_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 3) d424 = true := rfl
private def d414_l3 : List DesubTree := d424 :: d414_l4
private theorem d414_l3_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 3 d414_l3 = true := checkDesubChildren_cons_of d424_ok d414_l4_ok
private def d425 : DesubTree := (DL 0)
private theorem d425_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 2) d425 = true := rfl
private def d414_l2 : List DesubTree := d425 :: d414_l3
private theorem d414_l2_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 2 d414_l2 = true := checkDesubChildren_cons_of d425_ok d414_l3_ok
private def d426 : DesubTree := (DL 0)
private theorem d426_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 1) d426 = true := rfl
private def d414_l1 : List DesubTree := d426 :: d414_l2
private theorem d414_l1_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 1 d414_l1 = true := checkDesubChildren_cons_of d426_ok d414_l2_ok
private def d427 : DesubTree := (DL 0)
private theorem d427_ok : checkDesubTree certSigmaS10Tbl st_3240 (A0.setS 0 0) d427 = true := rfl
private def d414_l0 : List DesubTree := d427 :: d414_l1
private theorem d414_l0_ok : checkDesubChildren certSigmaS10Tbl st_3240 A0 0 T 0 d414_l0 = true := checkDesubChildren_cons_of d427_ok d414_l1_ok
private def d414 : DesubTree := BS 0 d414_l0
private theorem d414_ok : checkDesubTree certSigmaS10Tbl st_3240 A0 d414 = true := checkDesubTree_branchS_of rfl d414_l0_ok
private theorem st_3240_ok : ∃ st mv, certSigmaS10Tbl.get 3240 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3240) (mv := MD d414) rfl (checkSigmaMove_desub_of rfl d414_ok)

private def st_3241 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 7)
private def d428_tl : List DesubTree := [(DL 0)]
private theorem d428_tl_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 10 d428_tl = true := rfl
private def d429_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d429_tl_ok : checkDesubChildren certSigmaS10Tbl st_3241 (A0.setS 0 9) 2 F 4 d429_tl = true := rfl
private def d430_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3622 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]
private theorem d430_tl_ok : checkDesubChildren certSigmaS10Tbl st_3241 ((A0.setS 0 9).setP 2 3) 1 T 0 d430_tl = true := rfl
private def d430 : DesubTree := BS 1 d430_tl
private theorem d430_ok : checkDesubTree certSigmaS10Tbl st_3241 ((A0.setS 0 9).setP 2 3) d430 = true := checkDesubTree_branchS_of rfl d430_tl_ok
private def d429_l3 : List DesubTree := d430 :: d429_tl
private theorem d429_l3_ok : checkDesubChildren certSigmaS10Tbl st_3241 (A0.setS 0 9) 2 F 3 d429_l3 = true := checkDesubChildren_cons_of d430_ok d429_tl_ok
private def d431 : DesubTree := (DG 3 1)
private theorem d431_ok : checkDesubTree certSigmaS10Tbl st_3241 ((A0.setS 0 9).setP 2 2) d431 = true := rfl
private def d429_l2 : List DesubTree := d431 :: d429_l3
private theorem d429_l2_ok : checkDesubChildren certSigmaS10Tbl st_3241 (A0.setS 0 9) 2 F 2 d429_l2 = true := checkDesubChildren_cons_of d431_ok d429_l3_ok
private def d432 : DesubTree := (DG 3 1)
private theorem d432_ok : checkDesubTree certSigmaS10Tbl st_3241 ((A0.setS 0 9).setP 2 1) d432 = true := rfl
private def d429_l1 : List DesubTree := d432 :: d429_l2
private theorem d429_l1_ok : checkDesubChildren certSigmaS10Tbl st_3241 (A0.setS 0 9) 2 F 1 d429_l1 = true := checkDesubChildren_cons_of d432_ok d429_l2_ok
private def d433 : DesubTree := (DG 3 1)
private theorem d433_ok : checkDesubTree certSigmaS10Tbl st_3241 ((A0.setS 0 9).setP 2 0) d433 = true := rfl
private def d429_l0 : List DesubTree := d433 :: d429_l1
private theorem d429_l0_ok : checkDesubChildren certSigmaS10Tbl st_3241 (A0.setS 0 9) 2 F 0 d429_l0 = true := checkDesubChildren_cons_of d433_ok d429_l1_ok
private def d429 : DesubTree := BP 2 d429_l0
private theorem d429_ok : checkDesubTree certSigmaS10Tbl st_3241 (A0.setS 0 9) d429 = true := checkDesubTree_branchP_of rfl d429_l0_ok
private def d428_l9 : List DesubTree := d429 :: d428_tl
private theorem d428_l9_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 9 d428_l9 = true := checkDesubChildren_cons_of d429_ok d428_tl_ok
private def d434 : DesubTree := (DL 0)
private theorem d434_ok : checkDesubTree certSigmaS10Tbl st_3241 (A0.setS 0 8) d434 = true := rfl
private def d428_l8 : List DesubTree := d434 :: d428_l9
private theorem d428_l8_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 8 d428_l8 = true := checkDesubChildren_cons_of d434_ok d428_l9_ok
private def d435 : DesubTree := (DL 0)
private theorem d435_ok : checkDesubTree certSigmaS10Tbl st_3241 (A0.setS 0 7) d435 = true := rfl
private def d428_l7 : List DesubTree := d435 :: d428_l8
private theorem d428_l7_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 7 d428_l7 = true := checkDesubChildren_cons_of d435_ok d428_l8_ok
private def d436 : DesubTree := (DL 0)
private theorem d436_ok : checkDesubTree certSigmaS10Tbl st_3241 (A0.setS 0 6) d436 = true := rfl
private def d428_l6 : List DesubTree := d436 :: d428_l7
private theorem d428_l6_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 6 d428_l6 = true := checkDesubChildren_cons_of d436_ok d428_l7_ok
private def d437 : DesubTree := (DL 0)
private theorem d437_ok : checkDesubTree certSigmaS10Tbl st_3241 (A0.setS 0 5) d437 = true := rfl
private def d428_l5 : List DesubTree := d437 :: d428_l6
private theorem d428_l5_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 5 d428_l5 = true := checkDesubChildren_cons_of d437_ok d428_l6_ok
private def d438 : DesubTree := (DL 0)
private theorem d438_ok : checkDesubTree certSigmaS10Tbl st_3241 (A0.setS 0 4) d438 = true := rfl
private def d428_l4 : List DesubTree := d438 :: d428_l5
private theorem d428_l4_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 4 d428_l4 = true := checkDesubChildren_cons_of d438_ok d428_l5_ok
private def d439 : DesubTree := (DL 0)
private theorem d439_ok : checkDesubTree certSigmaS10Tbl st_3241 (A0.setS 0 3) d439 = true := rfl
private def d428_l3 : List DesubTree := d439 :: d428_l4
private theorem d428_l3_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 3 d428_l3 = true := checkDesubChildren_cons_of d439_ok d428_l4_ok
private def d440 : DesubTree := (DL 0)
private theorem d440_ok : checkDesubTree certSigmaS10Tbl st_3241 (A0.setS 0 2) d440 = true := rfl
private def d428_l2 : List DesubTree := d440 :: d428_l3
private theorem d428_l2_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 2 d428_l2 = true := checkDesubChildren_cons_of d440_ok d428_l3_ok
private def d441 : DesubTree := (DL 0)
private theorem d441_ok : checkDesubTree certSigmaS10Tbl st_3241 (A0.setS 0 1) d441 = true := rfl
private def d428_l1 : List DesubTree := d441 :: d428_l2
private theorem d428_l1_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 1 d428_l1 = true := checkDesubChildren_cons_of d441_ok d428_l2_ok
private def d442 : DesubTree := (DL 0)
private theorem d442_ok : checkDesubTree certSigmaS10Tbl st_3241 (A0.setS 0 0) d442 = true := rfl
private def d428_l0 : List DesubTree := d442 :: d428_l1
private theorem d428_l0_ok : checkDesubChildren certSigmaS10Tbl st_3241 A0 0 T 0 d428_l0 = true := checkDesubChildren_cons_of d442_ok d428_l1_ok
private def d428 : DesubTree := BS 0 d428_l0
private theorem d428_ok : checkDesubTree certSigmaS10Tbl st_3241 A0 d428 = true := checkDesubTree_branchS_of rfl d428_l0_ok
private theorem st_3241_ok : ∃ st mv, certSigmaS10Tbl.get 3241 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3241) (mv := MD d428) rfl (checkSigmaMove_desub_of rfl d428_ok)

private def st_3242 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 3)
private def d443_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 1 [(DR 4),(DR 4),(DR 4),(BP 0 [(DR 0),(DG 3 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DN (SW 3630 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DL 4)]
private theorem d443_tl_ok : checkDesubChildren certSigmaS10Tbl st_3242 A0 1 T 0 d443_tl = true := rfl
private def d443 : DesubTree := BS 1 d443_tl
private theorem d443_ok : checkDesubTree certSigmaS10Tbl st_3242 A0 d443 = true := checkDesubTree_branchS_of rfl d443_tl_ok
private theorem st_3242_ok : ∃ st mv, certSigmaS10Tbl.get 3242 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3242) (mv := MD d443) rfl (checkSigmaMove_desub_of rfl d443_ok)

private def st_3243 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F]] [] [F])] 7)
private def d444_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d444_tl_ok : checkDesubChildren certSigmaS10Tbl st_3243 A0 0 F 4 d444_tl = true := rfl
private def d445_tl : List DesubTree := [(DG 3 0)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 10 d445_tl = true := rfl
private def d446_tl : List DesubTree := [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d446_tl_ok : checkDesubChildren certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 9) 1 F 0 d446_tl = true := rfl
private def d446 : DesubTree := BP 1 d446_tl
private theorem d446_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 9) d446 = true := checkDesubTree_branchP_of rfl d446_tl_ok
private def d445_l9 : List DesubTree := d446 :: d445_tl
private theorem d445_l9_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 9 d445_l9 = true := checkDesubChildren_cons_of d446_ok d445_tl_ok
private def d447 : DesubTree := (DG 3 0)
private theorem d447_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 8) d447 = true := rfl
private def d445_l8 : List DesubTree := d447 :: d445_l9
private theorem d445_l8_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 8 d445_l8 = true := checkDesubChildren_cons_of d447_ok d445_l9_ok
private def d448 : DesubTree := (DG 3 0)
private theorem d448_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 7) d448 = true := rfl
private def d445_l7 : List DesubTree := d448 :: d445_l8
private theorem d445_l7_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 7 d445_l7 = true := checkDesubChildren_cons_of d448_ok d445_l8_ok
private def d449 : DesubTree := (DG 3 0)
private theorem d449_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 6) d449 = true := rfl
private def d445_l6 : List DesubTree := d449 :: d445_l7
private theorem d445_l6_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 6 d445_l6 = true := checkDesubChildren_cons_of d449_ok d445_l7_ok
private def d450 : DesubTree := (DG 3 0)
private theorem d450_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 5) d450 = true := rfl
private def d445_l5 : List DesubTree := d450 :: d445_l6
private theorem d445_l5_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 5 d445_l5 = true := checkDesubChildren_cons_of d450_ok d445_l6_ok
private def d451 : DesubTree := (DG 3 0)
private theorem d451_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 4) d451 = true := rfl
private def d445_l4 : List DesubTree := d451 :: d445_l5
private theorem d445_l4_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 4 d445_l4 = true := checkDesubChildren_cons_of d451_ok d445_l5_ok
private def d452 : DesubTree := (DG 3 0)
private theorem d452_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 3) d452 = true := rfl
private def d445_l3 : List DesubTree := d452 :: d445_l4
private theorem d445_l3_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 3 d445_l3 = true := checkDesubChildren_cons_of d452_ok d445_l4_ok
private def d453 : DesubTree := (DG 3 0)
private theorem d453_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 2) d453 = true := rfl
private def d445_l2 : List DesubTree := d453 :: d445_l3
private theorem d445_l2_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 2 d445_l2 = true := checkDesubChildren_cons_of d453_ok d445_l3_ok
private def d454 : DesubTree := (DG 3 0)
private theorem d454_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 1) d454 = true := rfl
private def d445_l1 : List DesubTree := d454 :: d445_l2
private theorem d445_l1_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 1 d445_l1 = true := checkDesubChildren_cons_of d454_ok d445_l2_ok
private def d455 : DesubTree := (DG 3 0)
private theorem d455_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 3).setS 2 0) d455 = true := rfl
private def d445_l0 : List DesubTree := d455 :: d445_l1
private theorem d445_l0_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 3) 2 T 0 d445_l0 = true := checkDesubChildren_cons_of d455_ok d445_l1_ok
private def d445 : DesubTree := BS 2 d445_l0
private theorem d445_ok : checkDesubTree certSigmaS10Tbl st_3243 (A0.setP 0 3) d445 = true := checkDesubTree_branchS_of rfl d445_l0_ok
private def d444_l3 : List DesubTree := d445 :: d444_tl
private theorem d444_l3_ok : checkDesubChildren certSigmaS10Tbl st_3243 A0 0 F 3 d444_l3 = true := checkDesubChildren_cons_of d445_ok d444_tl_ok
private def d456 : DesubTree := (DR 0)
private theorem d456_ok : checkDesubTree certSigmaS10Tbl st_3243 (A0.setP 0 2) d456 = true := rfl
private def d444_l2 : List DesubTree := d456 :: d444_l3
private theorem d444_l2_ok : checkDesubChildren certSigmaS10Tbl st_3243 A0 0 F 2 d444_l2 = true := checkDesubChildren_cons_of d456_ok d444_l3_ok
private def d457_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d457_tl_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 1) 2 T 6 d457_tl = true := rfl
private def d458 : DesubTree := (DG 3 0)
private theorem d458_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 1).setS 2 5) d458 = true := rfl
private def d457_l5 : List DesubTree := d458 :: d457_tl
private theorem d457_l5_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 1) 2 T 5 d457_l5 = true := checkDesubChildren_cons_of d458_ok d457_tl_ok
private def d459 : DesubTree := (DG 3 0)
private theorem d459_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 1).setS 2 4) d459 = true := rfl
private def d457_l4 : List DesubTree := d459 :: d457_l5
private theorem d457_l4_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 1) 2 T 4 d457_l4 = true := checkDesubChildren_cons_of d459_ok d457_l5_ok
private def d460 : DesubTree := (DG 3 0)
private theorem d460_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 1).setS 2 3) d460 = true := rfl
private def d457_l3 : List DesubTree := d460 :: d457_l4
private theorem d457_l3_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 1) 2 T 3 d457_l3 = true := checkDesubChildren_cons_of d460_ok d457_l4_ok
private def d461 : DesubTree := (DG 3 0)
private theorem d461_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 1).setS 2 2) d461 = true := rfl
private def d457_l2 : List DesubTree := d461 :: d457_l3
private theorem d457_l2_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 1) 2 T 2 d457_l2 = true := checkDesubChildren_cons_of d461_ok d457_l3_ok
private def d462 : DesubTree := (DG 3 0)
private theorem d462_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 1).setS 2 1) d462 = true := rfl
private def d457_l1 : List DesubTree := d462 :: d457_l2
private theorem d457_l1_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 1) 2 T 1 d457_l1 = true := checkDesubChildren_cons_of d462_ok d457_l2_ok
private def d463 : DesubTree := (DG 3 0)
private theorem d463_ok : checkDesubTree certSigmaS10Tbl st_3243 ((A0.setP 0 1).setS 2 0) d463 = true := rfl
private def d457_l0 : List DesubTree := d463 :: d457_l1
private theorem d457_l0_ok : checkDesubChildren certSigmaS10Tbl st_3243 (A0.setP 0 1) 2 T 0 d457_l0 = true := checkDesubChildren_cons_of d463_ok d457_l1_ok
private def d457 : DesubTree := BS 2 d457_l0
private theorem d457_ok : checkDesubTree certSigmaS10Tbl st_3243 (A0.setP 0 1) d457 = true := checkDesubTree_branchS_of rfl d457_l0_ok
private def d444_l1 : List DesubTree := d457 :: d444_l2
private theorem d444_l1_ok : checkDesubChildren certSigmaS10Tbl st_3243 A0 0 F 1 d444_l1 = true := checkDesubChildren_cons_of d457_ok d444_l2_ok
private def d464 : DesubTree := (DR 0)
private theorem d464_ok : checkDesubTree certSigmaS10Tbl st_3243 (A0.setP 0 0) d464 = true := rfl
private def d444_l0 : List DesubTree := d464 :: d444_l1
private theorem d444_l0_ok : checkDesubChildren certSigmaS10Tbl st_3243 A0 0 F 0 d444_l0 = true := checkDesubChildren_cons_of d464_ok d444_l1_ok
private def d444 : DesubTree := BP 0 d444_l0
private theorem d444_ok : checkDesubTree certSigmaS10Tbl st_3243 A0 d444 = true := checkDesubTree_branchP_of rfl d444_l0_ok
private theorem st_3243_ok : ∃ st mv, certSigmaS10Tbl.get 3243 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3243) (mv := MD d444) rfl (checkSigmaMove_desub_of rfl d444_ok)

private def st_3244 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d465_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d465_tl_ok : checkDesubChildren certSigmaS10Tbl st_3244 A0 0 F 1 d465_tl = true := rfl
private def d466_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d466_tl_ok : checkDesubChildren certSigmaS10Tbl st_3244 (A0.setP 0 0) 2 T 6 d466_tl = true := rfl
private def d467_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d467_tl_ok : checkDesubChildren certSigmaS10Tbl st_3244 ((A0.setP 0 0).setS 2 5) 1 F 1 d467_tl = true := rfl
private def d468_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 705 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 707 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d468_tl_ok : checkDesubChildren certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 4 d468_tl = true := rfl
private def d469 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 703 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d469_ok : checkDesubTree certSigmaS10Tbl st_3244 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 3) d469 = true := rfl
private def d468_l3 : List DesubTree := d469 :: d468_tl
private theorem d468_l3_ok : checkDesubChildren certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 3 d468_l3 = true := checkDesubChildren_cons_of d469_ok d468_tl_ok
private def d470 : DesubTree := (DL 0)
private theorem d470_ok : checkDesubTree certSigmaS10Tbl st_3244 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 2) d470 = true := rfl
private def d468_l2 : List DesubTree := d470 :: d468_l3
private theorem d468_l2_ok : checkDesubChildren certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 2 d468_l2 = true := checkDesubChildren_cons_of d470_ok d468_l3_ok
private def d471 : DesubTree := (DL 0)
private theorem d471_ok : checkDesubTree certSigmaS10Tbl st_3244 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 1) d471 = true := rfl
private def d468_l1 : List DesubTree := d471 :: d468_l2
private theorem d468_l1_ok : checkDesubChildren certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 1 d468_l1 = true := checkDesubChildren_cons_of d471_ok d468_l2_ok
private def d472 : DesubTree := (DL 0)
private theorem d472_ok : checkDesubTree certSigmaS10Tbl st_3244 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 0) d472 = true := rfl
private def d468_l0 : List DesubTree := d472 :: d468_l1
private theorem d468_l0_ok : checkDesubChildren certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 0 d468_l0 = true := checkDesubChildren_cons_of d472_ok d468_l1_ok
private def d468 : DesubTree := BS 0 d468_l0
private theorem d468_ok : checkDesubTree certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 5).setP 1 0) d468 = true := checkDesubTree_branchS_of rfl d468_l0_ok
private def d467_l0 : List DesubTree := d468 :: d467_tl
private theorem d467_l0_ok : checkDesubChildren certSigmaS10Tbl st_3244 ((A0.setP 0 0).setS 2 5) 1 F 0 d467_l0 = true := checkDesubChildren_cons_of d468_ok d467_tl_ok
private def d467 : DesubTree := BP 1 d467_l0
private theorem d467_ok : checkDesubTree certSigmaS10Tbl st_3244 ((A0.setP 0 0).setS 2 5) d467 = true := checkDesubTree_branchP_of rfl d467_l0_ok
private def d466_l5 : List DesubTree := d467 :: d466_tl
private theorem d466_l5_ok : checkDesubChildren certSigmaS10Tbl st_3244 (A0.setP 0 0) 2 T 5 d466_l5 = true := checkDesubChildren_cons_of d467_ok d466_tl_ok
private def d473 : DesubTree := (DG 3 0)
private theorem d473_ok : checkDesubTree certSigmaS10Tbl st_3244 ((A0.setP 0 0).setS 2 4) d473 = true := rfl
private def d466_l4 : List DesubTree := d473 :: d466_l5
private theorem d466_l4_ok : checkDesubChildren certSigmaS10Tbl st_3244 (A0.setP 0 0) 2 T 4 d466_l4 = true := checkDesubChildren_cons_of d473_ok d466_l5_ok
private def d474_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d474_tl_ok : checkDesubChildren certSigmaS10Tbl st_3244 ((A0.setP 0 0).setS 2 3) 1 F 1 d474_tl = true := rfl
private def d475_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 704 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 706 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d475_tl_ok : checkDesubChildren certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 4 d475_tl = true := rfl
private def d476 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 702 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d476_ok : checkDesubTree certSigmaS10Tbl st_3244 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 3) d476 = true := rfl
private def d475_l3 : List DesubTree := d476 :: d475_tl
private theorem d475_l3_ok : checkDesubChildren certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 3 d475_l3 = true := checkDesubChildren_cons_of d476_ok d475_tl_ok
private def d477 : DesubTree := (DL 0)
private theorem d477_ok : checkDesubTree certSigmaS10Tbl st_3244 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 2) d477 = true := rfl
private def d475_l2 : List DesubTree := d477 :: d475_l3
private theorem d475_l2_ok : checkDesubChildren certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 2 d475_l2 = true := checkDesubChildren_cons_of d477_ok d475_l3_ok
private def d478 : DesubTree := (DL 0)
private theorem d478_ok : checkDesubTree certSigmaS10Tbl st_3244 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 1) d478 = true := rfl
private def d475_l1 : List DesubTree := d478 :: d475_l2
private theorem d475_l1_ok : checkDesubChildren certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 1 d475_l1 = true := checkDesubChildren_cons_of d478_ok d475_l2_ok
private def d479 : DesubTree := (DL 0)
private theorem d479_ok : checkDesubTree certSigmaS10Tbl st_3244 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 0) d479 = true := rfl
private def d475_l0 : List DesubTree := d479 :: d475_l1
private theorem d475_l0_ok : checkDesubChildren certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 0 d475_l0 = true := checkDesubChildren_cons_of d479_ok d475_l1_ok
private def d475 : DesubTree := BS 0 d475_l0
private theorem d475_ok : checkDesubTree certSigmaS10Tbl st_3244 (((A0.setP 0 0).setS 2 3).setP 1 0) d475 = true := checkDesubTree_branchS_of rfl d475_l0_ok
private def d474_l0 : List DesubTree := d475 :: d474_tl
private theorem d474_l0_ok : checkDesubChildren certSigmaS10Tbl st_3244 ((A0.setP 0 0).setS 2 3) 1 F 0 d474_l0 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d474 : DesubTree := BP 1 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS10Tbl st_3244 ((A0.setP 0 0).setS 2 3) d474 = true := checkDesubTree_branchP_of rfl d474_l0_ok
private def d466_l3 : List DesubTree := d474 :: d466_l4
private theorem d466_l3_ok : checkDesubChildren certSigmaS10Tbl st_3244 (A0.setP 0 0) 2 T 3 d466_l3 = true := checkDesubChildren_cons_of d474_ok d466_l4_ok
private def d480 : DesubTree := (DG 3 0)
private theorem d480_ok : checkDesubTree certSigmaS10Tbl st_3244 ((A0.setP 0 0).setS 2 2) d480 = true := rfl
private def d466_l2 : List DesubTree := d480 :: d466_l3
private theorem d466_l2_ok : checkDesubChildren certSigmaS10Tbl st_3244 (A0.setP 0 0) 2 T 2 d466_l2 = true := checkDesubChildren_cons_of d480_ok d466_l3_ok
private def d481 : DesubTree := (DG 3 0)
private theorem d481_ok : checkDesubTree certSigmaS10Tbl st_3244 ((A0.setP 0 0).setS 2 1) d481 = true := rfl
private def d466_l1 : List DesubTree := d481 :: d466_l2
private theorem d466_l1_ok : checkDesubChildren certSigmaS10Tbl st_3244 (A0.setP 0 0) 2 T 1 d466_l1 = true := checkDesubChildren_cons_of d481_ok d466_l2_ok
private def d482 : DesubTree := (DG 3 0)
private theorem d482_ok : checkDesubTree certSigmaS10Tbl st_3244 ((A0.setP 0 0).setS 2 0) d482 = true := rfl
private def d466_l0 : List DesubTree := d482 :: d466_l1
private theorem d466_l0_ok : checkDesubChildren certSigmaS10Tbl st_3244 (A0.setP 0 0) 2 T 0 d466_l0 = true := checkDesubChildren_cons_of d482_ok d466_l1_ok
private def d466 : DesubTree := BS 2 d466_l0
private theorem d466_ok : checkDesubTree certSigmaS10Tbl st_3244 (A0.setP 0 0) d466 = true := checkDesubTree_branchS_of rfl d466_l0_ok
private def d465_l0 : List DesubTree := d466 :: d465_tl
private theorem d465_l0_ok : checkDesubChildren certSigmaS10Tbl st_3244 A0 0 F 0 d465_l0 = true := checkDesubChildren_cons_of d466_ok d465_tl_ok
private def d465 : DesubTree := BP 0 d465_l0
private theorem d465_ok : checkDesubTree certSigmaS10Tbl st_3244 A0 d465 = true := checkDesubTree_branchP_of rfl d465_l0_ok
private theorem st_3244_ok : ∃ st mv, certSigmaS10Tbl.get 3244 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3244) (mv := MD d465) rfl (checkSigmaMove_desub_of rfl d465_ok)

private def st_3245 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d483_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d483_tl_ok : checkDesubChildren certSigmaS10Tbl st_3245 A0 0 F 1 d483_tl = true := rfl
private def d484_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 697 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d484_tl_ok : checkDesubChildren certSigmaS10Tbl st_3245 (A0.setP 0 0) 0 T 4 d484_tl = true := rfl
private def d485 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 694 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d485_ok : checkDesubTree certSigmaS10Tbl st_3245 ((A0.setP 0 0).setS 0 3) d485 = true := rfl
private def d484_l3 : List DesubTree := d485 :: d484_tl
private theorem d484_l3_ok : checkDesubChildren certSigmaS10Tbl st_3245 (A0.setP 0 0) 0 T 3 d484_l3 = true := checkDesubChildren_cons_of d485_ok d484_tl_ok
private def d486 : DesubTree := (DL 0)
private theorem d486_ok : checkDesubTree certSigmaS10Tbl st_3245 ((A0.setP 0 0).setS 0 2) d486 = true := rfl
private def d484_l2 : List DesubTree := d486 :: d484_l3
private theorem d484_l2_ok : checkDesubChildren certSigmaS10Tbl st_3245 (A0.setP 0 0) 0 T 2 d484_l2 = true := checkDesubChildren_cons_of d486_ok d484_l3_ok
private def d487 : DesubTree := (DL 0)
private theorem d487_ok : checkDesubTree certSigmaS10Tbl st_3245 ((A0.setP 0 0).setS 0 1) d487 = true := rfl
private def d484_l1 : List DesubTree := d487 :: d484_l2
private theorem d484_l1_ok : checkDesubChildren certSigmaS10Tbl st_3245 (A0.setP 0 0) 0 T 1 d484_l1 = true := checkDesubChildren_cons_of d487_ok d484_l2_ok
private def d488 : DesubTree := (DL 0)
private theorem d488_ok : checkDesubTree certSigmaS10Tbl st_3245 ((A0.setP 0 0).setS 0 0) d488 = true := rfl
private def d484_l0 : List DesubTree := d488 :: d484_l1
private theorem d484_l0_ok : checkDesubChildren certSigmaS10Tbl st_3245 (A0.setP 0 0) 0 T 0 d484_l0 = true := checkDesubChildren_cons_of d488_ok d484_l1_ok
private def d484 : DesubTree := BS 0 d484_l0
private theorem d484_ok : checkDesubTree certSigmaS10Tbl st_3245 (A0.setP 0 0) d484 = true := checkDesubTree_branchS_of rfl d484_l0_ok
private def d483_l0 : List DesubTree := d484 :: d483_tl
private theorem d483_l0_ok : checkDesubChildren certSigmaS10Tbl st_3245 A0 0 F 0 d483_l0 = true := checkDesubChildren_cons_of d484_ok d483_tl_ok
private def d483 : DesubTree := BP 0 d483_l0
private theorem d483_ok : checkDesubTree certSigmaS10Tbl st_3245 A0 d483 = true := checkDesubTree_branchP_of rfl d483_l0_ok
private theorem st_3245_ok : ∃ st mv, certSigmaS10Tbl.get 3245 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3245) (mv := MD d483) rfl (checkSigmaMove_desub_of rfl d483_ok)

private def st_3246 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d489_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 6 0),(DG 3 0),(DN (SW 699 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d489_tl_ok : checkDesubChildren certSigmaS10Tbl st_3246 A0 0 T 0 d489_tl = true := rfl
private def d489 : DesubTree := BS 0 d489_tl
private theorem d489_ok : checkDesubTree certSigmaS10Tbl st_3246 A0 d489 = true := checkDesubTree_branchS_of rfl d489_tl_ok
private theorem st_3246_ok : ∃ st mv, certSigmaS10Tbl.get 3246 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3246) (mv := MD d489) rfl (checkSigmaMove_desub_of rfl d489_ok)

private def st_3247 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d490_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d490_tl_ok : checkDesubChildren certSigmaS10Tbl st_3247 A0 0 F 1 d490_tl = true := rfl
private def d491_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d491_tl_ok : checkDesubChildren certSigmaS10Tbl st_3247 (A0.setP 0 0) 2 T 6 d491_tl = true := rfl
private def d492_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d492_tl_ok : checkDesubChildren certSigmaS10Tbl st_3247 ((A0.setP 0 0).setS 2 5) 1 F 1 d492_tl = true := rfl
private def d493_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3627 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3629 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d493_tl_ok : checkDesubChildren certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 4 d493_tl = true := rfl
private def d494 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3623 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3625 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d494_ok : checkDesubTree certSigmaS10Tbl st_3247 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 3) d494 = true := rfl
private def d493_l3 : List DesubTree := d494 :: d493_tl
private theorem d493_l3_ok : checkDesubChildren certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 3 d493_l3 = true := checkDesubChildren_cons_of d494_ok d493_tl_ok
private def d495 : DesubTree := (DL 0)
private theorem d495_ok : checkDesubTree certSigmaS10Tbl st_3247 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 2) d495 = true := rfl
private def d493_l2 : List DesubTree := d495 :: d493_l3
private theorem d493_l2_ok : checkDesubChildren certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 2 d493_l2 = true := checkDesubChildren_cons_of d495_ok d493_l3_ok
private def d496 : DesubTree := (DL 0)
private theorem d496_ok : checkDesubTree certSigmaS10Tbl st_3247 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 1) d496 = true := rfl
private def d493_l1 : List DesubTree := d496 :: d493_l2
private theorem d493_l1_ok : checkDesubChildren certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 1 d493_l1 = true := checkDesubChildren_cons_of d496_ok d493_l2_ok
private def d497 : DesubTree := (DL 0)
private theorem d497_ok : checkDesubTree certSigmaS10Tbl st_3247 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 0) d497 = true := rfl
private def d493_l0 : List DesubTree := d497 :: d493_l1
private theorem d493_l0_ok : checkDesubChildren certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 0 d493_l0 = true := checkDesubChildren_cons_of d497_ok d493_l1_ok
private def d493 : DesubTree := BS 0 d493_l0
private theorem d493_ok : checkDesubTree certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 5).setP 1 0) d493 = true := checkDesubTree_branchS_of rfl d493_l0_ok
private def d492_l0 : List DesubTree := d493 :: d492_tl
private theorem d492_l0_ok : checkDesubChildren certSigmaS10Tbl st_3247 ((A0.setP 0 0).setS 2 5) 1 F 0 d492_l0 = true := checkDesubChildren_cons_of d493_ok d492_tl_ok
private def d492 : DesubTree := BP 1 d492_l0
private theorem d492_ok : checkDesubTree certSigmaS10Tbl st_3247 ((A0.setP 0 0).setS 2 5) d492 = true := checkDesubTree_branchP_of rfl d492_l0_ok
private def d491_l5 : List DesubTree := d492 :: d491_tl
private theorem d491_l5_ok : checkDesubChildren certSigmaS10Tbl st_3247 (A0.setP 0 0) 2 T 5 d491_l5 = true := checkDesubChildren_cons_of d492_ok d491_tl_ok
private def d498 : DesubTree := (DG 3 0)
private theorem d498_ok : checkDesubTree certSigmaS10Tbl st_3247 ((A0.setP 0 0).setS 2 4) d498 = true := rfl
private def d491_l4 : List DesubTree := d498 :: d491_l5
private theorem d491_l4_ok : checkDesubChildren certSigmaS10Tbl st_3247 (A0.setP 0 0) 2 T 4 d491_l4 = true := checkDesubChildren_cons_of d498_ok d491_l5_ok
private def d499_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d499_tl_ok : checkDesubChildren certSigmaS10Tbl st_3247 ((A0.setP 0 0).setS 2 3) 1 F 1 d499_tl = true := rfl
private def d500_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3626 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3628 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d500_tl_ok : checkDesubChildren certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 4 d500_tl = true := rfl
private def d501 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3622 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3624 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d501_ok : checkDesubTree certSigmaS10Tbl st_3247 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 3) d501 = true := rfl
private def d500_l3 : List DesubTree := d501 :: d500_tl
private theorem d500_l3_ok : checkDesubChildren certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 3 d500_l3 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d502 : DesubTree := (DL 0)
private theorem d502_ok : checkDesubTree certSigmaS10Tbl st_3247 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 2) d502 = true := rfl
private def d500_l2 : List DesubTree := d502 :: d500_l3
private theorem d500_l2_ok : checkDesubChildren certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 2 d500_l2 = true := checkDesubChildren_cons_of d502_ok d500_l3_ok
private def d503 : DesubTree := (DL 0)
private theorem d503_ok : checkDesubTree certSigmaS10Tbl st_3247 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 1) d503 = true := rfl
private def d500_l1 : List DesubTree := d503 :: d500_l2
private theorem d500_l1_ok : checkDesubChildren certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 1 d500_l1 = true := checkDesubChildren_cons_of d503_ok d500_l2_ok
private def d504 : DesubTree := (DL 0)
private theorem d504_ok : checkDesubTree certSigmaS10Tbl st_3247 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 0) d504 = true := rfl
private def d500_l0 : List DesubTree := d504 :: d500_l1
private theorem d500_l0_ok : checkDesubChildren certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 0 d500_l0 = true := checkDesubChildren_cons_of d504_ok d500_l1_ok
private def d500 : DesubTree := BS 0 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS10Tbl st_3247 (((A0.setP 0 0).setS 2 3).setP 1 0) d500 = true := checkDesubTree_branchS_of rfl d500_l0_ok
private def d499_l0 : List DesubTree := d500 :: d499_tl
private theorem d499_l0_ok : checkDesubChildren certSigmaS10Tbl st_3247 ((A0.setP 0 0).setS 2 3) 1 F 0 d499_l0 = true := checkDesubChildren_cons_of d500_ok d499_tl_ok
private def d499 : DesubTree := BP 1 d499_l0
private theorem d499_ok : checkDesubTree certSigmaS10Tbl st_3247 ((A0.setP 0 0).setS 2 3) d499 = true := checkDesubTree_branchP_of rfl d499_l0_ok
private def d491_l3 : List DesubTree := d499 :: d491_l4
private theorem d491_l3_ok : checkDesubChildren certSigmaS10Tbl st_3247 (A0.setP 0 0) 2 T 3 d491_l3 = true := checkDesubChildren_cons_of d499_ok d491_l4_ok
private def d505 : DesubTree := (DG 3 0)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl st_3247 ((A0.setP 0 0).setS 2 2) d505 = true := rfl
private def d491_l2 : List DesubTree := d505 :: d491_l3
private theorem d491_l2_ok : checkDesubChildren certSigmaS10Tbl st_3247 (A0.setP 0 0) 2 T 2 d491_l2 = true := checkDesubChildren_cons_of d505_ok d491_l3_ok
private def d506 : DesubTree := (DG 3 0)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl st_3247 ((A0.setP 0 0).setS 2 1) d506 = true := rfl
private def d491_l1 : List DesubTree := d506 :: d491_l2
private theorem d491_l1_ok : checkDesubChildren certSigmaS10Tbl st_3247 (A0.setP 0 0) 2 T 1 d491_l1 = true := checkDesubChildren_cons_of d506_ok d491_l2_ok
private def d507 : DesubTree := (DG 3 0)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl st_3247 ((A0.setP 0 0).setS 2 0) d507 = true := rfl
private def d491_l0 : List DesubTree := d507 :: d491_l1
private theorem d491_l0_ok : checkDesubChildren certSigmaS10Tbl st_3247 (A0.setP 0 0) 2 T 0 d491_l0 = true := checkDesubChildren_cons_of d507_ok d491_l1_ok
private def d491 : DesubTree := BS 2 d491_l0
private theorem d491_ok : checkDesubTree certSigmaS10Tbl st_3247 (A0.setP 0 0) d491 = true := checkDesubTree_branchS_of rfl d491_l0_ok
private def d490_l0 : List DesubTree := d491 :: d490_tl
private theorem d490_l0_ok : checkDesubChildren certSigmaS10Tbl st_3247 A0 0 F 0 d490_l0 = true := checkDesubChildren_cons_of d491_ok d490_tl_ok
private def d490 : DesubTree := BP 0 d490_l0
private theorem d490_ok : checkDesubTree certSigmaS10Tbl st_3247 A0 d490 = true := checkDesubTree_branchP_of rfl d490_l0_ok
private theorem st_3247_ok : ∃ st mv, certSigmaS10Tbl.get 3247 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3247) (mv := MD d490) rfl (checkSigmaMove_desub_of rfl d490_ok)

private def st_3248 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d508_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d508_tl_ok : checkDesubChildren certSigmaS10Tbl st_3248 A0 0 F 1 d508_tl = true := rfl
private def d509_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 1320 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 1323 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d509_tl_ok : checkDesubChildren certSigmaS10Tbl st_3248 (A0.setP 0 0) 0 T 4 d509_tl = true := rfl
private def d510 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3630 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3631 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d510_ok : checkDesubTree certSigmaS10Tbl st_3248 ((A0.setP 0 0).setS 0 3) d510 = true := rfl
private def d509_l3 : List DesubTree := d510 :: d509_tl
private theorem d509_l3_ok : checkDesubChildren certSigmaS10Tbl st_3248 (A0.setP 0 0) 0 T 3 d509_l3 = true := checkDesubChildren_cons_of d510_ok d509_tl_ok
private def d511 : DesubTree := (DL 0)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl st_3248 ((A0.setP 0 0).setS 0 2) d511 = true := rfl
private def d509_l2 : List DesubTree := d511 :: d509_l3
private theorem d509_l2_ok : checkDesubChildren certSigmaS10Tbl st_3248 (A0.setP 0 0) 0 T 2 d509_l2 = true := checkDesubChildren_cons_of d511_ok d509_l3_ok
private def d512 : DesubTree := (DL 0)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl st_3248 ((A0.setP 0 0).setS 0 1) d512 = true := rfl
private def d509_l1 : List DesubTree := d512 :: d509_l2
private theorem d509_l1_ok : checkDesubChildren certSigmaS10Tbl st_3248 (A0.setP 0 0) 0 T 1 d509_l1 = true := checkDesubChildren_cons_of d512_ok d509_l2_ok
private def d513 : DesubTree := (DL 0)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl st_3248 ((A0.setP 0 0).setS 0 0) d513 = true := rfl
private def d509_l0 : List DesubTree := d513 :: d509_l1
private theorem d509_l0_ok : checkDesubChildren certSigmaS10Tbl st_3248 (A0.setP 0 0) 0 T 0 d509_l0 = true := checkDesubChildren_cons_of d513_ok d509_l1_ok
private def d509 : DesubTree := BS 0 d509_l0
private theorem d509_ok : checkDesubTree certSigmaS10Tbl st_3248 (A0.setP 0 0) d509 = true := checkDesubTree_branchS_of rfl d509_l0_ok
private def d508_l0 : List DesubTree := d509 :: d508_tl
private theorem d508_l0_ok : checkDesubChildren certSigmaS10Tbl st_3248 A0 0 F 0 d508_l0 = true := checkDesubChildren_cons_of d509_ok d508_tl_ok
private def d508 : DesubTree := BP 0 d508_l0
private theorem d508_ok : checkDesubTree certSigmaS10Tbl st_3248 A0 d508 = true := checkDesubTree_branchP_of rfl d508_l0_ok
private theorem st_3248_ok : ∃ st mv, certSigmaS10Tbl.get 3248 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3248) (mv := MD d508) rfl (checkSigmaMove_desub_of rfl d508_ok)

private def st_3249 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d514_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d514_tl_ok : checkDesubChildren certSigmaS10Tbl st_3249 A0 0 F 1 d514_tl = true := rfl
private def d515_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3634 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3635 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d515_tl_ok : checkDesubChildren certSigmaS10Tbl st_3249 (A0.setP 0 0) 0 T 4 d515_tl = true := rfl
private def d516 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3632 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3633 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d516_ok : checkDesubTree certSigmaS10Tbl st_3249 ((A0.setP 0 0).setS 0 3) d516 = true := rfl
private def d515_l3 : List DesubTree := d516 :: d515_tl
private theorem d515_l3_ok : checkDesubChildren certSigmaS10Tbl st_3249 (A0.setP 0 0) 0 T 3 d515_l3 = true := checkDesubChildren_cons_of d516_ok d515_tl_ok
private def d517 : DesubTree := (DL 0)
private theorem d517_ok : checkDesubTree certSigmaS10Tbl st_3249 ((A0.setP 0 0).setS 0 2) d517 = true := rfl
private def d515_l2 : List DesubTree := d517 :: d515_l3
private theorem d515_l2_ok : checkDesubChildren certSigmaS10Tbl st_3249 (A0.setP 0 0) 0 T 2 d515_l2 = true := checkDesubChildren_cons_of d517_ok d515_l3_ok
private def d518 : DesubTree := (DL 0)
private theorem d518_ok : checkDesubTree certSigmaS10Tbl st_3249 ((A0.setP 0 0).setS 0 1) d518 = true := rfl
private def d515_l1 : List DesubTree := d518 :: d515_l2
private theorem d515_l1_ok : checkDesubChildren certSigmaS10Tbl st_3249 (A0.setP 0 0) 0 T 1 d515_l1 = true := checkDesubChildren_cons_of d518_ok d515_l2_ok
private def d519 : DesubTree := (DL 0)
private theorem d519_ok : checkDesubTree certSigmaS10Tbl st_3249 ((A0.setP 0 0).setS 0 0) d519 = true := rfl
private def d515_l0 : List DesubTree := d519 :: d515_l1
private theorem d515_l0_ok : checkDesubChildren certSigmaS10Tbl st_3249 (A0.setP 0 0) 0 T 0 d515_l0 = true := checkDesubChildren_cons_of d519_ok d515_l1_ok
private def d515 : DesubTree := BS 0 d515_l0
private theorem d515_ok : checkDesubTree certSigmaS10Tbl st_3249 (A0.setP 0 0) d515 = true := checkDesubTree_branchS_of rfl d515_l0_ok
private def d514_l0 : List DesubTree := d515 :: d514_tl
private theorem d514_l0_ok : checkDesubChildren certSigmaS10Tbl st_3249 A0 0 F 0 d514_l0 = true := checkDesubChildren_cons_of d515_ok d514_tl_ok
private def d514 : DesubTree := BP 0 d514_l0
private theorem d514_ok : checkDesubTree certSigmaS10Tbl st_3249 A0 d514 = true := checkDesubTree_branchP_of rfl d514_l0_ok
private theorem st_3249_ok : ∃ st mv, certSigmaS10Tbl.get 3249 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3249) (mv := MD d514) rfl (checkSigmaMove_desub_of rfl d514_ok)

private def st_3250 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [1,1] [[F,F,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F]] [] [F])] 7)
private def d520_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d520_tl_ok : checkDesubChildren certSigmaS10Tbl st_3250 A0 0 T 3 d520_tl = true := rfl
private def d521_tl : List DesubTree := [(DG 3 1),(DG 3 1)]
private theorem d521_tl_ok : checkDesubChildren certSigmaS10Tbl st_3250 (A0.setS 0 2) 2 F 7 d521_tl = true := rfl
private def d522_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 680 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d522_tl_ok : checkDesubChildren certSigmaS10Tbl st_3250 ((A0.setS 0 2).setP 2 6) 1 T 0 d522_tl = true := rfl
private def d522 : DesubTree := BS 1 d522_tl
private theorem d522_ok : checkDesubTree certSigmaS10Tbl st_3250 ((A0.setS 0 2).setP 2 6) d522 = true := checkDesubTree_branchS_of rfl d522_tl_ok
private def d521_l6 : List DesubTree := d522 :: d521_tl
private theorem d521_l6_ok : checkDesubChildren certSigmaS10Tbl st_3250 (A0.setS 0 2) 2 F 6 d521_l6 = true := checkDesubChildren_cons_of d522_ok d521_tl_ok
private def d523 : DesubTree := (DG 3 1)
private theorem d523_ok : checkDesubTree certSigmaS10Tbl st_3250 ((A0.setS 0 2).setP 2 5) d523 = true := rfl
private def d521_l5 : List DesubTree := d523 :: d521_l6
private theorem d521_l5_ok : checkDesubChildren certSigmaS10Tbl st_3250 (A0.setS 0 2) 2 F 5 d521_l5 = true := checkDesubChildren_cons_of d523_ok d521_l6_ok
private def d524 : DesubTree := (DG 3 1)
private theorem d524_ok : checkDesubTree certSigmaS10Tbl st_3250 ((A0.setS 0 2).setP 2 4) d524 = true := rfl
private def d521_l4 : List DesubTree := d524 :: d521_l5
private theorem d521_l4_ok : checkDesubChildren certSigmaS10Tbl st_3250 (A0.setS 0 2) 2 F 4 d521_l4 = true := checkDesubChildren_cons_of d524_ok d521_l5_ok
private def d525 : DesubTree := (DG 3 1)
private theorem d525_ok : checkDesubTree certSigmaS10Tbl st_3250 ((A0.setS 0 2).setP 2 3) d525 = true := rfl
private def d521_l3 : List DesubTree := d525 :: d521_l4
private theorem d521_l3_ok : checkDesubChildren certSigmaS10Tbl st_3250 (A0.setS 0 2) 2 F 3 d521_l3 = true := checkDesubChildren_cons_of d525_ok d521_l4_ok
private def d526 : DesubTree := (DG 3 1)
private theorem d526_ok : checkDesubTree certSigmaS10Tbl st_3250 ((A0.setS 0 2).setP 2 2) d526 = true := rfl
private def d521_l2 : List DesubTree := d526 :: d521_l3
private theorem d521_l2_ok : checkDesubChildren certSigmaS10Tbl st_3250 (A0.setS 0 2) 2 F 2 d521_l2 = true := checkDesubChildren_cons_of d526_ok d521_l3_ok
private def d527 : DesubTree := (DG 3 1)
private theorem d527_ok : checkDesubTree certSigmaS10Tbl st_3250 ((A0.setS 0 2).setP 2 1) d527 = true := rfl
private def d521_l1 : List DesubTree := d527 :: d521_l2
private theorem d521_l1_ok : checkDesubChildren certSigmaS10Tbl st_3250 (A0.setS 0 2) 2 F 1 d521_l1 = true := checkDesubChildren_cons_of d527_ok d521_l2_ok
private def d528 : DesubTree := (DG 3 1)
private theorem d528_ok : checkDesubTree certSigmaS10Tbl st_3250 ((A0.setS 0 2).setP 2 0) d528 = true := rfl
private def d521_l0 : List DesubTree := d528 :: d521_l1
private theorem d521_l0_ok : checkDesubChildren certSigmaS10Tbl st_3250 (A0.setS 0 2) 2 F 0 d521_l0 = true := checkDesubChildren_cons_of d528_ok d521_l1_ok
private def d521 : DesubTree := BP 2 d521_l0
private theorem d521_ok : checkDesubTree certSigmaS10Tbl st_3250 (A0.setS 0 2) d521 = true := checkDesubTree_branchP_of rfl d521_l0_ok
private def d520_l2 : List DesubTree := d521 :: d520_tl
private theorem d520_l2_ok : checkDesubChildren certSigmaS10Tbl st_3250 A0 0 T 2 d520_l2 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d529 : DesubTree := (DL 0)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl st_3250 (A0.setS 0 1) d529 = true := rfl
private def d520_l1 : List DesubTree := d529 :: d520_l2
private theorem d520_l1_ok : checkDesubChildren certSigmaS10Tbl st_3250 A0 0 T 1 d520_l1 = true := checkDesubChildren_cons_of d529_ok d520_l2_ok
private def d530 : DesubTree := (DL 0)
private theorem d530_ok : checkDesubTree certSigmaS10Tbl st_3250 (A0.setS 0 0) d530 = true := rfl
private def d520_l0 : List DesubTree := d530 :: d520_l1
private theorem d520_l0_ok : checkDesubChildren certSigmaS10Tbl st_3250 A0 0 T 0 d520_l0 = true := checkDesubChildren_cons_of d530_ok d520_l1_ok
private def d520 : DesubTree := BS 0 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS10Tbl st_3250 A0 d520 = true := checkDesubTree_branchS_of rfl d520_l0_ok
private theorem st_3250_ok : ∃ st mv, certSigmaS10Tbl.get 3250 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3250) (mv := MD d520) rfl (checkSigmaMove_desub_of rfl d520_ok)

private def st_3251 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 7)
private def d531_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d531_tl_ok : checkDesubChildren certSigmaS10Tbl st_3251 A0 0 T 3 d531_tl = true := rfl
private def d532_tl : List DesubTree := [(DG 3 1),(DG 3 1)]
private theorem d532_tl_ok : checkDesubChildren certSigmaS10Tbl st_3251 (A0.setS 0 2) 2 F 7 d532_tl = true := rfl
private def d533_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DN (SW 3636 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d533_tl_ok : checkDesubChildren certSigmaS10Tbl st_3251 ((A0.setS 0 2).setP 2 6) 1 T 0 d533_tl = true := rfl
private def d533 : DesubTree := BS 1 d533_tl
private theorem d533_ok : checkDesubTree certSigmaS10Tbl st_3251 ((A0.setS 0 2).setP 2 6) d533 = true := checkDesubTree_branchS_of rfl d533_tl_ok
private def d532_l6 : List DesubTree := d533 :: d532_tl
private theorem d532_l6_ok : checkDesubChildren certSigmaS10Tbl st_3251 (A0.setS 0 2) 2 F 6 d532_l6 = true := checkDesubChildren_cons_of d533_ok d532_tl_ok
private def d534 : DesubTree := (DG 3 1)
private theorem d534_ok : checkDesubTree certSigmaS10Tbl st_3251 ((A0.setS 0 2).setP 2 5) d534 = true := rfl
private def d532_l5 : List DesubTree := d534 :: d532_l6
private theorem d532_l5_ok : checkDesubChildren certSigmaS10Tbl st_3251 (A0.setS 0 2) 2 F 5 d532_l5 = true := checkDesubChildren_cons_of d534_ok d532_l6_ok
private def d535 : DesubTree := (DG 3 1)
private theorem d535_ok : checkDesubTree certSigmaS10Tbl st_3251 ((A0.setS 0 2).setP 2 4) d535 = true := rfl
private def d532_l4 : List DesubTree := d535 :: d532_l5
private theorem d532_l4_ok : checkDesubChildren certSigmaS10Tbl st_3251 (A0.setS 0 2) 2 F 4 d532_l4 = true := checkDesubChildren_cons_of d535_ok d532_l5_ok
private def d536 : DesubTree := (DG 3 1)
private theorem d536_ok : checkDesubTree certSigmaS10Tbl st_3251 ((A0.setS 0 2).setP 2 3) d536 = true := rfl
private def d532_l3 : List DesubTree := d536 :: d532_l4
private theorem d532_l3_ok : checkDesubChildren certSigmaS10Tbl st_3251 (A0.setS 0 2) 2 F 3 d532_l3 = true := checkDesubChildren_cons_of d536_ok d532_l4_ok
private def d537 : DesubTree := (DG 3 1)
private theorem d537_ok : checkDesubTree certSigmaS10Tbl st_3251 ((A0.setS 0 2).setP 2 2) d537 = true := rfl
private def d532_l2 : List DesubTree := d537 :: d532_l3
private theorem d532_l2_ok : checkDesubChildren certSigmaS10Tbl st_3251 (A0.setS 0 2) 2 F 2 d532_l2 = true := checkDesubChildren_cons_of d537_ok d532_l3_ok
private def d538 : DesubTree := (DG 3 1)
private theorem d538_ok : checkDesubTree certSigmaS10Tbl st_3251 ((A0.setS 0 2).setP 2 1) d538 = true := rfl
private def d532_l1 : List DesubTree := d538 :: d532_l2
private theorem d532_l1_ok : checkDesubChildren certSigmaS10Tbl st_3251 (A0.setS 0 2) 2 F 1 d532_l1 = true := checkDesubChildren_cons_of d538_ok d532_l2_ok
private def d539 : DesubTree := (DG 3 1)
private theorem d539_ok : checkDesubTree certSigmaS10Tbl st_3251 ((A0.setS 0 2).setP 2 0) d539 = true := rfl
private def d532_l0 : List DesubTree := d539 :: d532_l1
private theorem d532_l0_ok : checkDesubChildren certSigmaS10Tbl st_3251 (A0.setS 0 2) 2 F 0 d532_l0 = true := checkDesubChildren_cons_of d539_ok d532_l1_ok
private def d532 : DesubTree := BP 2 d532_l0
private theorem d532_ok : checkDesubTree certSigmaS10Tbl st_3251 (A0.setS 0 2) d532 = true := checkDesubTree_branchP_of rfl d532_l0_ok
private def d531_l2 : List DesubTree := d532 :: d531_tl
private theorem d531_l2_ok : checkDesubChildren certSigmaS10Tbl st_3251 A0 0 T 2 d531_l2 = true := checkDesubChildren_cons_of d532_ok d531_tl_ok
private def d540 : DesubTree := (DL 0)
private theorem d540_ok : checkDesubTree certSigmaS10Tbl st_3251 (A0.setS 0 1) d540 = true := rfl
private def d531_l1 : List DesubTree := d540 :: d531_l2
private theorem d531_l1_ok : checkDesubChildren certSigmaS10Tbl st_3251 A0 0 T 1 d531_l1 = true := checkDesubChildren_cons_of d540_ok d531_l2_ok
private def d541 : DesubTree := (DL 0)
private theorem d541_ok : checkDesubTree certSigmaS10Tbl st_3251 (A0.setS 0 0) d541 = true := rfl
private def d531_l0 : List DesubTree := d541 :: d531_l1
private theorem d531_l0_ok : checkDesubChildren certSigmaS10Tbl st_3251 A0 0 T 0 d531_l0 = true := checkDesubChildren_cons_of d541_ok d531_l1_ok
private def d531 : DesubTree := BS 0 d531_l0
private theorem d531_ok : checkDesubTree certSigmaS10Tbl st_3251 A0 d531 = true := checkDesubTree_branchS_of rfl d531_l0_ok
private theorem st_3251_ok : ∃ st mv, certSigmaS10Tbl.get 3251 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3251) (mv := MD d531) rfl (checkSigmaMove_desub_of rfl d531_ok)

private def st_3252 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F]] [] [F])] 7)
private def d542_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d542_tl_ok : checkDesubChildren certSigmaS10Tbl st_3252 A0 0 F 1 d542_tl = true := rfl
private def d543_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d543_tl_ok : checkDesubChildren certSigmaS10Tbl st_3252 (A0.setP 0 0) 2 T 6 d543_tl = true := rfl
private def d544_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d544_tl_ok : checkDesubChildren certSigmaS10Tbl st_3252 ((A0.setP 0 0).setS 2 5) 1 F 1 d544_tl = true := rfl
private def d545_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 691 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 693 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d545_tl_ok : checkDesubChildren certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 4 d545_tl = true := rfl
private def d546 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 687 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 689 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d546_ok : checkDesubTree certSigmaS10Tbl st_3252 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 3) d546 = true := rfl
private def d545_l3 : List DesubTree := d546 :: d545_tl
private theorem d545_l3_ok : checkDesubChildren certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 3 d545_l3 = true := checkDesubChildren_cons_of d546_ok d545_tl_ok
private def d547 : DesubTree := (DL 0)
private theorem d547_ok : checkDesubTree certSigmaS10Tbl st_3252 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 2) d547 = true := rfl
private def d545_l2 : List DesubTree := d547 :: d545_l3
private theorem d545_l2_ok : checkDesubChildren certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 2 d545_l2 = true := checkDesubChildren_cons_of d547_ok d545_l3_ok
private def d548 : DesubTree := (DL 0)
private theorem d548_ok : checkDesubTree certSigmaS10Tbl st_3252 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 1) d548 = true := rfl
private def d545_l1 : List DesubTree := d548 :: d545_l2
private theorem d545_l1_ok : checkDesubChildren certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 1 d545_l1 = true := checkDesubChildren_cons_of d548_ok d545_l2_ok
private def d549 : DesubTree := (DL 0)
private theorem d549_ok : checkDesubTree certSigmaS10Tbl st_3252 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 0) d549 = true := rfl
private def d545_l0 : List DesubTree := d549 :: d545_l1
private theorem d545_l0_ok : checkDesubChildren certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 0 d545_l0 = true := checkDesubChildren_cons_of d549_ok d545_l1_ok
private def d545 : DesubTree := BS 0 d545_l0
private theorem d545_ok : checkDesubTree certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 5).setP 1 0) d545 = true := checkDesubTree_branchS_of rfl d545_l0_ok
private def d544_l0 : List DesubTree := d545 :: d544_tl
private theorem d544_l0_ok : checkDesubChildren certSigmaS10Tbl st_3252 ((A0.setP 0 0).setS 2 5) 1 F 0 d544_l0 = true := checkDesubChildren_cons_of d545_ok d544_tl_ok
private def d544 : DesubTree := BP 1 d544_l0
private theorem d544_ok : checkDesubTree certSigmaS10Tbl st_3252 ((A0.setP 0 0).setS 2 5) d544 = true := checkDesubTree_branchP_of rfl d544_l0_ok
private def d543_l5 : List DesubTree := d544 :: d543_tl
private theorem d543_l5_ok : checkDesubChildren certSigmaS10Tbl st_3252 (A0.setP 0 0) 2 T 5 d543_l5 = true := checkDesubChildren_cons_of d544_ok d543_tl_ok
private def d550 : DesubTree := (DG 3 0)
private theorem d550_ok : checkDesubTree certSigmaS10Tbl st_3252 ((A0.setP 0 0).setS 2 4) d550 = true := rfl
private def d543_l4 : List DesubTree := d550 :: d543_l5
private theorem d543_l4_ok : checkDesubChildren certSigmaS10Tbl st_3252 (A0.setP 0 0) 2 T 4 d543_l4 = true := checkDesubChildren_cons_of d550_ok d543_l5_ok
private def d551_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d551_tl_ok : checkDesubChildren certSigmaS10Tbl st_3252 ((A0.setP 0 0).setS 2 3) 1 F 1 d551_tl = true := rfl
private def d552_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 690 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 692 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d552_tl_ok : checkDesubChildren certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 4 d552_tl = true := rfl
private def d553 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 686 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 688 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d553_ok : checkDesubTree certSigmaS10Tbl st_3252 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 3) d553 = true := rfl
private def d552_l3 : List DesubTree := d553 :: d552_tl
private theorem d552_l3_ok : checkDesubChildren certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 3 d552_l3 = true := checkDesubChildren_cons_of d553_ok d552_tl_ok
private def d554 : DesubTree := (DL 0)
private theorem d554_ok : checkDesubTree certSigmaS10Tbl st_3252 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 2) d554 = true := rfl
private def d552_l2 : List DesubTree := d554 :: d552_l3
private theorem d552_l2_ok : checkDesubChildren certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 2 d552_l2 = true := checkDesubChildren_cons_of d554_ok d552_l3_ok
private def d555 : DesubTree := (DL 0)
private theorem d555_ok : checkDesubTree certSigmaS10Tbl st_3252 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 1) d555 = true := rfl
private def d552_l1 : List DesubTree := d555 :: d552_l2
private theorem d552_l1_ok : checkDesubChildren certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 1 d552_l1 = true := checkDesubChildren_cons_of d555_ok d552_l2_ok
private def d556 : DesubTree := (DL 0)
private theorem d556_ok : checkDesubTree certSigmaS10Tbl st_3252 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 0) d556 = true := rfl
private def d552_l0 : List DesubTree := d556 :: d552_l1
private theorem d552_l0_ok : checkDesubChildren certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 0 d552_l0 = true := checkDesubChildren_cons_of d556_ok d552_l1_ok
private def d552 : DesubTree := BS 0 d552_l0
private theorem d552_ok : checkDesubTree certSigmaS10Tbl st_3252 (((A0.setP 0 0).setS 2 3).setP 1 0) d552 = true := checkDesubTree_branchS_of rfl d552_l0_ok
private def d551_l0 : List DesubTree := d552 :: d551_tl
private theorem d551_l0_ok : checkDesubChildren certSigmaS10Tbl st_3252 ((A0.setP 0 0).setS 2 3) 1 F 0 d551_l0 = true := checkDesubChildren_cons_of d552_ok d551_tl_ok
private def d551 : DesubTree := BP 1 d551_l0
private theorem d551_ok : checkDesubTree certSigmaS10Tbl st_3252 ((A0.setP 0 0).setS 2 3) d551 = true := checkDesubTree_branchP_of rfl d551_l0_ok
private def d543_l3 : List DesubTree := d551 :: d543_l4
private theorem d543_l3_ok : checkDesubChildren certSigmaS10Tbl st_3252 (A0.setP 0 0) 2 T 3 d543_l3 = true := checkDesubChildren_cons_of d551_ok d543_l4_ok
private def d557 : DesubTree := (DG 3 0)
private theorem d557_ok : checkDesubTree certSigmaS10Tbl st_3252 ((A0.setP 0 0).setS 2 2) d557 = true := rfl
private def d543_l2 : List DesubTree := d557 :: d543_l3
private theorem d543_l2_ok : checkDesubChildren certSigmaS10Tbl st_3252 (A0.setP 0 0) 2 T 2 d543_l2 = true := checkDesubChildren_cons_of d557_ok d543_l3_ok
private def d558 : DesubTree := (DG 3 0)
private theorem d558_ok : checkDesubTree certSigmaS10Tbl st_3252 ((A0.setP 0 0).setS 2 1) d558 = true := rfl
private def d543_l1 : List DesubTree := d558 :: d543_l2
private theorem d543_l1_ok : checkDesubChildren certSigmaS10Tbl st_3252 (A0.setP 0 0) 2 T 1 d543_l1 = true := checkDesubChildren_cons_of d558_ok d543_l2_ok
private def d559 : DesubTree := (DG 3 0)
private theorem d559_ok : checkDesubTree certSigmaS10Tbl st_3252 ((A0.setP 0 0).setS 2 0) d559 = true := rfl
private def d543_l0 : List DesubTree := d559 :: d543_l1
private theorem d543_l0_ok : checkDesubChildren certSigmaS10Tbl st_3252 (A0.setP 0 0) 2 T 0 d543_l0 = true := checkDesubChildren_cons_of d559_ok d543_l1_ok
private def d543 : DesubTree := BS 2 d543_l0
private theorem d543_ok : checkDesubTree certSigmaS10Tbl st_3252 (A0.setP 0 0) d543 = true := checkDesubTree_branchS_of rfl d543_l0_ok
private def d542_l0 : List DesubTree := d543 :: d542_tl
private theorem d542_l0_ok : checkDesubChildren certSigmaS10Tbl st_3252 A0 0 F 0 d542_l0 = true := checkDesubChildren_cons_of d543_ok d542_tl_ok
private def d542 : DesubTree := BP 0 d542_l0
private theorem d542_ok : checkDesubTree certSigmaS10Tbl st_3252 A0 d542 = true := checkDesubTree_branchP_of rfl d542_l0_ok
private theorem st_3252_ok : ∃ st mv, certSigmaS10Tbl.get 3252 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3252) (mv := MD d542) rfl (checkSigmaMove_desub_of rfl d542_ok)

private def st_3253 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d560_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d560_tl_ok : checkDesubChildren certSigmaS10Tbl st_3253 A0 0 F 1 d560_tl = true := rfl
private def d561_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3639 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3640 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d561_tl_ok : checkDesubChildren certSigmaS10Tbl st_3253 (A0.setP 0 0) 0 T 4 d561_tl = true := rfl
private def d562 : DesubTree := (BP 1 [(BS 1 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3637 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DN (SW 3638 0 1 0 0 [0,1,2,3,4,5,6,7])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d562_ok : checkDesubTree certSigmaS10Tbl st_3253 ((A0.setP 0 0).setS 0 3) d562 = true := rfl
private def d561_l3 : List DesubTree := d562 :: d561_tl
private theorem d561_l3_ok : checkDesubChildren certSigmaS10Tbl st_3253 (A0.setP 0 0) 0 T 3 d561_l3 = true := checkDesubChildren_cons_of d562_ok d561_tl_ok
private def d563 : DesubTree := (DL 0)
private theorem d563_ok : checkDesubTree certSigmaS10Tbl st_3253 ((A0.setP 0 0).setS 0 2) d563 = true := rfl
private def d561_l2 : List DesubTree := d563 :: d561_l3
private theorem d561_l2_ok : checkDesubChildren certSigmaS10Tbl st_3253 (A0.setP 0 0) 0 T 2 d561_l2 = true := checkDesubChildren_cons_of d563_ok d561_l3_ok
private def d564 : DesubTree := (DL 0)
private theorem d564_ok : checkDesubTree certSigmaS10Tbl st_3253 ((A0.setP 0 0).setS 0 1) d564 = true := rfl
private def d561_l1 : List DesubTree := d564 :: d561_l2
private theorem d561_l1_ok : checkDesubChildren certSigmaS10Tbl st_3253 (A0.setP 0 0) 0 T 1 d561_l1 = true := checkDesubChildren_cons_of d564_ok d561_l2_ok
private def d565 : DesubTree := (DL 0)
private theorem d565_ok : checkDesubTree certSigmaS10Tbl st_3253 ((A0.setP 0 0).setS 0 0) d565 = true := rfl
private def d561_l0 : List DesubTree := d565 :: d561_l1
private theorem d561_l0_ok : checkDesubChildren certSigmaS10Tbl st_3253 (A0.setP 0 0) 0 T 0 d561_l0 = true := checkDesubChildren_cons_of d565_ok d561_l1_ok
private def d561 : DesubTree := BS 0 d561_l0
private theorem d561_ok : checkDesubTree certSigmaS10Tbl st_3253 (A0.setP 0 0) d561 = true := checkDesubTree_branchS_of rfl d561_l0_ok
private def d560_l0 : List DesubTree := d561 :: d560_tl
private theorem d560_l0_ok : checkDesubChildren certSigmaS10Tbl st_3253 A0 0 F 0 d560_l0 = true := checkDesubChildren_cons_of d561_ok d560_tl_ok
private def d560 : DesubTree := BP 0 d560_l0
private theorem d560_ok : checkDesubTree certSigmaS10Tbl st_3253 A0 d560 = true := checkDesubTree_branchP_of rfl d560_l0_ok
private theorem st_3253_ok : ∃ st mv, certSigmaS10Tbl.get 3253 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3253) (mv := MD d560) rfl (checkSigmaMove_desub_of rfl d560_ok)

private def st_3254 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d566_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d566_tl_ok : checkDesubChildren certSigmaS10Tbl st_3254 A0 0 F 1 d566_tl = true := rfl
private def d567_tl : List DesubTree := [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS10Tbl st_3254 (A0.setP 0 0) 2 T 6 d567_tl = true := rfl
private def d568_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d568_tl_ok : checkDesubChildren certSigmaS10Tbl st_3254 ((A0.setP 0 0).setS 2 5) 1 F 1 d568_tl = true := rfl
private def d569_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3644 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3646 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d569_tl_ok : checkDesubChildren certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 4 d569_tl = true := rfl
private def d570 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3642 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 3643 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d570_ok : checkDesubTree certSigmaS10Tbl st_3254 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 3) d570 = true := rfl
private def d569_l3 : List DesubTree := d570 :: d569_tl
private theorem d569_l3_ok : checkDesubChildren certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 3 d569_l3 = true := checkDesubChildren_cons_of d570_ok d569_tl_ok
private def d571 : DesubTree := (DL 0)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl st_3254 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 2) d571 = true := rfl
private def d569_l2 : List DesubTree := d571 :: d569_l3
private theorem d569_l2_ok : checkDesubChildren certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 2 d569_l2 = true := checkDesubChildren_cons_of d571_ok d569_l3_ok
private def d572 : DesubTree := (DL 0)
private theorem d572_ok : checkDesubTree certSigmaS10Tbl st_3254 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 1) d572 = true := rfl
private def d569_l1 : List DesubTree := d572 :: d569_l2
private theorem d569_l1_ok : checkDesubChildren certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 1 d569_l1 = true := checkDesubChildren_cons_of d572_ok d569_l2_ok
private def d573 : DesubTree := (DL 0)
private theorem d573_ok : checkDesubTree certSigmaS10Tbl st_3254 ((((A0.setP 0 0).setS 2 5).setP 1 0).setS 0 0) d573 = true := rfl
private def d569_l0 : List DesubTree := d573 :: d569_l1
private theorem d569_l0_ok : checkDesubChildren certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 5).setP 1 0) 0 T 0 d569_l0 = true := checkDesubChildren_cons_of d573_ok d569_l1_ok
private def d569 : DesubTree := BS 0 d569_l0
private theorem d569_ok : checkDesubTree certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 5).setP 1 0) d569 = true := checkDesubTree_branchS_of rfl d569_l0_ok
private def d568_l0 : List DesubTree := d569 :: d568_tl
private theorem d568_l0_ok : checkDesubChildren certSigmaS10Tbl st_3254 ((A0.setP 0 0).setS 2 5) 1 F 0 d568_l0 = true := checkDesubChildren_cons_of d569_ok d568_tl_ok
private def d568 : DesubTree := BP 1 d568_l0
private theorem d568_ok : checkDesubTree certSigmaS10Tbl st_3254 ((A0.setP 0 0).setS 2 5) d568 = true := checkDesubTree_branchP_of rfl d568_l0_ok
private def d567_l5 : List DesubTree := d568 :: d567_tl
private theorem d567_l5_ok : checkDesubChildren certSigmaS10Tbl st_3254 (A0.setP 0 0) 2 T 5 d567_l5 = true := checkDesubChildren_cons_of d568_ok d567_tl_ok
private def d574 : DesubTree := (DG 3 0)
private theorem d574_ok : checkDesubTree certSigmaS10Tbl st_3254 ((A0.setP 0 0).setS 2 4) d574 = true := rfl
private def d567_l4 : List DesubTree := d574 :: d567_l5
private theorem d567_l4_ok : checkDesubChildren certSigmaS10Tbl st_3254 (A0.setP 0 0) 2 T 4 d567_l4 = true := checkDesubChildren_cons_of d574_ok d567_l5_ok
private def d575_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]
private theorem d575_tl_ok : checkDesubChildren certSigmaS10Tbl st_3254 ((A0.setP 0 0).setS 2 3) 1 F 1 d575_tl = true := rfl
private def d576_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 913 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])),(DG 2 0),(DN (SW 3645 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d576_tl_ok : checkDesubChildren certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 4 d576_tl = true := rfl
private def d577 : DesubTree := (BP 2 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DN (SW 3641 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 0),(DN (SW 926 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d577_ok : checkDesubTree certSigmaS10Tbl st_3254 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 3) d577 = true := rfl
private def d576_l3 : List DesubTree := d577 :: d576_tl
private theorem d576_l3_ok : checkDesubChildren certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 3 d576_l3 = true := checkDesubChildren_cons_of d577_ok d576_tl_ok
private def d578 : DesubTree := (DL 0)
private theorem d578_ok : checkDesubTree certSigmaS10Tbl st_3254 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 2) d578 = true := rfl
private def d576_l2 : List DesubTree := d578 :: d576_l3
private theorem d576_l2_ok : checkDesubChildren certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 2 d576_l2 = true := checkDesubChildren_cons_of d578_ok d576_l3_ok
private def d579 : DesubTree := (DL 0)
private theorem d579_ok : checkDesubTree certSigmaS10Tbl st_3254 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 1) d579 = true := rfl
private def d576_l1 : List DesubTree := d579 :: d576_l2
private theorem d576_l1_ok : checkDesubChildren certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 1 d576_l1 = true := checkDesubChildren_cons_of d579_ok d576_l2_ok
private def d580 : DesubTree := (DL 0)
private theorem d580_ok : checkDesubTree certSigmaS10Tbl st_3254 ((((A0.setP 0 0).setS 2 3).setP 1 0).setS 0 0) d580 = true := rfl
private def d576_l0 : List DesubTree := d580 :: d576_l1
private theorem d576_l0_ok : checkDesubChildren certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 3).setP 1 0) 0 T 0 d576_l0 = true := checkDesubChildren_cons_of d580_ok d576_l1_ok
private def d576 : DesubTree := BS 0 d576_l0
private theorem d576_ok : checkDesubTree certSigmaS10Tbl st_3254 (((A0.setP 0 0).setS 2 3).setP 1 0) d576 = true := checkDesubTree_branchS_of rfl d576_l0_ok
private def d575_l0 : List DesubTree := d576 :: d575_tl
private theorem d575_l0_ok : checkDesubChildren certSigmaS10Tbl st_3254 ((A0.setP 0 0).setS 2 3) 1 F 0 d575_l0 = true := checkDesubChildren_cons_of d576_ok d575_tl_ok
private def d575 : DesubTree := BP 1 d575_l0
private theorem d575_ok : checkDesubTree certSigmaS10Tbl st_3254 ((A0.setP 0 0).setS 2 3) d575 = true := checkDesubTree_branchP_of rfl d575_l0_ok
private def d567_l3 : List DesubTree := d575 :: d567_l4
private theorem d567_l3_ok : checkDesubChildren certSigmaS10Tbl st_3254 (A0.setP 0 0) 2 T 3 d567_l3 = true := checkDesubChildren_cons_of d575_ok d567_l4_ok
private def d581 : DesubTree := (DG 3 0)
private theorem d581_ok : checkDesubTree certSigmaS10Tbl st_3254 ((A0.setP 0 0).setS 2 2) d581 = true := rfl
private def d567_l2 : List DesubTree := d581 :: d567_l3
private theorem d567_l2_ok : checkDesubChildren certSigmaS10Tbl st_3254 (A0.setP 0 0) 2 T 2 d567_l2 = true := checkDesubChildren_cons_of d581_ok d567_l3_ok
private def d582 : DesubTree := (DG 3 0)
private theorem d582_ok : checkDesubTree certSigmaS10Tbl st_3254 ((A0.setP 0 0).setS 2 1) d582 = true := rfl
private def d567_l1 : List DesubTree := d582 :: d567_l2
private theorem d567_l1_ok : checkDesubChildren certSigmaS10Tbl st_3254 (A0.setP 0 0) 2 T 1 d567_l1 = true := checkDesubChildren_cons_of d582_ok d567_l2_ok
private def d583 : DesubTree := (DG 3 0)
private theorem d583_ok : checkDesubTree certSigmaS10Tbl st_3254 ((A0.setP 0 0).setS 2 0) d583 = true := rfl
private def d567_l0 : List DesubTree := d583 :: d567_l1
private theorem d567_l0_ok : checkDesubChildren certSigmaS10Tbl st_3254 (A0.setP 0 0) 2 T 0 d567_l0 = true := checkDesubChildren_cons_of d583_ok d567_l1_ok
private def d567 : DesubTree := BS 2 d567_l0
private theorem d567_ok : checkDesubTree certSigmaS10Tbl st_3254 (A0.setP 0 0) d567 = true := checkDesubTree_branchS_of rfl d567_l0_ok
private def d566_l0 : List DesubTree := d567 :: d566_tl
private theorem d566_l0_ok : checkDesubChildren certSigmaS10Tbl st_3254 A0 0 F 0 d566_l0 = true := checkDesubChildren_cons_of d567_ok d566_tl_ok
private def d566 : DesubTree := BP 0 d566_l0
private theorem d566_ok : checkDesubTree certSigmaS10Tbl st_3254 A0 d566 = true := checkDesubTree_branchP_of rfl d566_l0_ok
private theorem st_3254_ok : ∃ st mv, certSigmaS10Tbl.get 3254 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3254) (mv := MD d566) rfl (checkSigmaMove_desub_of rfl d566_ok)

private def st_3255 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d584_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d584_tl_ok : checkDesubChildren certSigmaS10Tbl st_3255 A0 0 T 6 d584_tl = true := rfl
private def d585_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS10Tbl st_3255 (A0.setS 0 5) 2 F 1 d585_tl = true := rfl
private def d586_tl : List DesubTree := [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 9 0),(DG 3 0),(BP 1 [(DN (SW 698 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]
private theorem d586_tl_ok : checkDesubChildren certSigmaS10Tbl st_3255 ((A0.setS 0 5).setP 2 0) 1 T 0 d586_tl = true := rfl
private def d586 : DesubTree := BS 1 d586_tl
private theorem d586_ok : checkDesubTree certSigmaS10Tbl st_3255 ((A0.setS 0 5).setP 2 0) d586 = true := checkDesubTree_branchS_of rfl d586_tl_ok
private def d585_l0 : List DesubTree := d586 :: d585_tl
private theorem d585_l0_ok : checkDesubChildren certSigmaS10Tbl st_3255 (A0.setS 0 5) 2 F 0 d585_l0 = true := checkDesubChildren_cons_of d586_ok d585_tl_ok
private def d585 : DesubTree := BP 2 d585_l0
private theorem d585_ok : checkDesubTree certSigmaS10Tbl st_3255 (A0.setS 0 5) d585 = true := checkDesubTree_branchP_of rfl d585_l0_ok
private def d584_l5 : List DesubTree := d585 :: d584_tl
private theorem d584_l5_ok : checkDesubChildren certSigmaS10Tbl st_3255 A0 0 T 5 d584_l5 = true := checkDesubChildren_cons_of d585_ok d584_tl_ok
private def d587 : DesubTree := (DL 0)
private theorem d587_ok : checkDesubTree certSigmaS10Tbl st_3255 (A0.setS 0 4) d587 = true := rfl
private def d584_l4 : List DesubTree := d587 :: d584_l5
private theorem d584_l4_ok : checkDesubChildren certSigmaS10Tbl st_3255 A0 0 T 4 d584_l4 = true := checkDesubChildren_cons_of d587_ok d584_l5_ok
private def d588 : DesubTree := (DL 0)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl st_3255 (A0.setS 0 3) d588 = true := rfl
private def d584_l3 : List DesubTree := d588 :: d584_l4
private theorem d584_l3_ok : checkDesubChildren certSigmaS10Tbl st_3255 A0 0 T 3 d584_l3 = true := checkDesubChildren_cons_of d588_ok d584_l4_ok
private def d589 : DesubTree := (DL 0)
private theorem d589_ok : checkDesubTree certSigmaS10Tbl st_3255 (A0.setS 0 2) d589 = true := rfl
private def d584_l2 : List DesubTree := d589 :: d584_l3
private theorem d584_l2_ok : checkDesubChildren certSigmaS10Tbl st_3255 A0 0 T 2 d584_l2 = true := checkDesubChildren_cons_of d589_ok d584_l3_ok
private def d590 : DesubTree := (DL 0)
private theorem d590_ok : checkDesubTree certSigmaS10Tbl st_3255 (A0.setS 0 1) d590 = true := rfl
private def d584_l1 : List DesubTree := d590 :: d584_l2
private theorem d584_l1_ok : checkDesubChildren certSigmaS10Tbl st_3255 A0 0 T 1 d584_l1 = true := checkDesubChildren_cons_of d590_ok d584_l2_ok
private def d591 : DesubTree := (DL 0)
private theorem d591_ok : checkDesubTree certSigmaS10Tbl st_3255 (A0.setS 0 0) d591 = true := rfl
private def d584_l0 : List DesubTree := d591 :: d584_l1
private theorem d584_l0_ok : checkDesubChildren certSigmaS10Tbl st_3255 A0 0 T 0 d584_l0 = true := checkDesubChildren_cons_of d591_ok d584_l1_ok
private def d584 : DesubTree := BS 0 d584_l0
private theorem d584_ok : checkDesubTree certSigmaS10Tbl st_3255 A0 d584 = true := checkDesubTree_branchS_of rfl d584_l0_ok
private theorem st_3255_ok : ∃ st mv, certSigmaS10Tbl.get 3255 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3255) (mv := MD d584) rfl (checkSigmaMove_desub_of rfl d584_ok)

private def st_3256 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F]] [] [F])] 7)
private def d592_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d592_tl_ok : checkDesubChildren certSigmaS10Tbl st_3256 A0 0 F 2 d592_tl = true := rfl
private def d593_tl : List DesubTree := []
private theorem d593_tl_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 11 d593_tl = true := rfl
private def d594_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d594_tl_ok : checkDesubChildren certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 10) 2 F 2 d594_tl = true := rfl
private def d595_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 766 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d595_tl_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d595_tl = true := rfl
private def d596 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 762 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d596_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d596 = true := rfl
private def d595_l8 : List DesubTree := d596 :: d595_tl
private theorem d595_l8_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d595_l8 = true := checkDesubChildren_cons_of d596_ok d595_tl_ok
private def d597 : DesubTree := (DL 0)
private theorem d597_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d597 = true := rfl
private def d595_l7 : List DesubTree := d597 :: d595_l8
private theorem d595_l7_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d595_l7 = true := checkDesubChildren_cons_of d597_ok d595_l8_ok
private def d598 : DesubTree := (DL 0)
private theorem d598_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d598 = true := rfl
private def d595_l6 : List DesubTree := d598 :: d595_l7
private theorem d595_l6_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d595_l6 = true := checkDesubChildren_cons_of d598_ok d595_l7_ok
private def d599 : DesubTree := (DL 0)
private theorem d599_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d599 = true := rfl
private def d595_l5 : List DesubTree := d599 :: d595_l6
private theorem d595_l5_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d595_l5 = true := checkDesubChildren_cons_of d599_ok d595_l6_ok
private def d600 : DesubTree := (DL 0)
private theorem d600_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d600 = true := rfl
private def d595_l4 : List DesubTree := d600 :: d595_l5
private theorem d595_l4_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d595_l4 = true := checkDesubChildren_cons_of d600_ok d595_l5_ok
private def d601 : DesubTree := (DL 0)
private theorem d601_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d601 = true := rfl
private def d595_l3 : List DesubTree := d601 :: d595_l4
private theorem d595_l3_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d595_l3 = true := checkDesubChildren_cons_of d601_ok d595_l4_ok
private def d602 : DesubTree := (DL 0)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d602 = true := rfl
private def d595_l2 : List DesubTree := d602 :: d595_l3
private theorem d595_l2_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d595_l2 = true := checkDesubChildren_cons_of d602_ok d595_l3_ok
private def d603 : DesubTree := (DL 0)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d603 = true := rfl
private def d595_l1 : List DesubTree := d603 :: d595_l2
private theorem d595_l1_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d595_l1 = true := checkDesubChildren_cons_of d603_ok d595_l2_ok
private def d604 : DesubTree := (DL 0)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d604 = true := rfl
private def d595_l0 : List DesubTree := d604 :: d595_l1
private theorem d595_l0_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d595_l0 = true := checkDesubChildren_cons_of d604_ok d595_l1_ok
private def d595 : DesubTree := BS 0 d595_l0
private theorem d595_ok : checkDesubTree certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 1) d595 = true := checkDesubTree_branchS_of rfl d595_l0_ok
private def d594_l1 : List DesubTree := d595 :: d594_tl
private theorem d594_l1_ok : checkDesubChildren certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 10) 2 F 1 d594_l1 = true := checkDesubChildren_cons_of d595_ok d594_tl_ok
private def d605 : DesubTree := (DG 6 1)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 10).setP 2 0) d605 = true := rfl
private def d594_l0 : List DesubTree := d605 :: d594_l1
private theorem d594_l0_ok : checkDesubChildren certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 10) 2 F 0 d594_l0 = true := checkDesubChildren_cons_of d605_ok d594_l1_ok
private def d594 : DesubTree := BP 2 d594_l0
private theorem d594_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 10) d594 = true := checkDesubTree_branchP_of rfl d594_l0_ok
private def d593_l10 : List DesubTree := d594 :: d593_tl
private theorem d593_l10_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 10 d593_l10 = true := checkDesubChildren_cons_of d594_ok d593_tl_ok
private def d606 : DesubTree := (DG 2 0)
private theorem d606_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 9) d606 = true := rfl
private def d593_l9 : List DesubTree := d606 :: d593_l10
private theorem d593_l9_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 9 d593_l9 = true := checkDesubChildren_cons_of d606_ok d593_l10_ok
private def d607_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d607_tl_ok : checkDesubChildren certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 8) 2 F 2 d607_tl = true := rfl
private def d608_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 765 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 767 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d608_tl_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d608_tl = true := rfl
private def d609 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d609_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d609 = true := rfl
private def d608_l8 : List DesubTree := d609 :: d608_tl
private theorem d608_l8_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d608_l8 = true := checkDesubChildren_cons_of d609_ok d608_tl_ok
private def d610 : DesubTree := (DL 0)
private theorem d610_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d610 = true := rfl
private def d608_l7 : List DesubTree := d610 :: d608_l8
private theorem d608_l7_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d608_l7 = true := checkDesubChildren_cons_of d610_ok d608_l8_ok
private def d611 : DesubTree := (DL 0)
private theorem d611_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d611 = true := rfl
private def d608_l6 : List DesubTree := d611 :: d608_l7
private theorem d608_l6_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d608_l6 = true := checkDesubChildren_cons_of d611_ok d608_l7_ok
private def d612 : DesubTree := (DL 0)
private theorem d612_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d612 = true := rfl
private def d608_l5 : List DesubTree := d612 :: d608_l6
private theorem d608_l5_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d608_l5 = true := checkDesubChildren_cons_of d612_ok d608_l6_ok
private def d613 : DesubTree := (DL 0)
private theorem d613_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d613 = true := rfl
private def d608_l4 : List DesubTree := d613 :: d608_l5
private theorem d608_l4_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d608_l4 = true := checkDesubChildren_cons_of d613_ok d608_l5_ok
private def d614 : DesubTree := (DL 0)
private theorem d614_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d614 = true := rfl
private def d608_l3 : List DesubTree := d614 :: d608_l4
private theorem d608_l3_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d608_l3 = true := checkDesubChildren_cons_of d614_ok d608_l4_ok
private def d615 : DesubTree := (DL 0)
private theorem d615_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d615 = true := rfl
private def d608_l2 : List DesubTree := d615 :: d608_l3
private theorem d608_l2_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d608_l2 = true := checkDesubChildren_cons_of d615_ok d608_l3_ok
private def d616 : DesubTree := (DL 0)
private theorem d616_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d616 = true := rfl
private def d608_l1 : List DesubTree := d616 :: d608_l2
private theorem d608_l1_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d608_l1 = true := checkDesubChildren_cons_of d616_ok d608_l2_ok
private def d617 : DesubTree := (DL 0)
private theorem d617_ok : checkDesubTree certSigmaS10Tbl st_3256 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d617 = true := rfl
private def d608_l0 : List DesubTree := d617 :: d608_l1
private theorem d608_l0_ok : checkDesubChildren certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d608_l0 = true := checkDesubChildren_cons_of d617_ok d608_l1_ok
private def d608 : DesubTree := BS 0 d608_l0
private theorem d608_ok : checkDesubTree certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 1) d608 = true := checkDesubTree_branchS_of rfl d608_l0_ok
private def d607_l1 : List DesubTree := d608 :: d607_tl
private theorem d607_l1_ok : checkDesubChildren certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 8) 2 F 1 d607_l1 = true := checkDesubChildren_cons_of d608_ok d607_tl_ok
private def d618 : DesubTree := (DG 6 1)
private theorem d618_ok : checkDesubTree certSigmaS10Tbl st_3256 (((A0.setP 0 1).setS 1 8).setP 2 0) d618 = true := rfl
private def d607_l0 : List DesubTree := d618 :: d607_l1
private theorem d607_l0_ok : checkDesubChildren certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 8) 2 F 0 d607_l0 = true := checkDesubChildren_cons_of d618_ok d607_l1_ok
private def d607 : DesubTree := BP 2 d607_l0
private theorem d607_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 8) d607 = true := checkDesubTree_branchP_of rfl d607_l0_ok
private def d593_l8 : List DesubTree := d607 :: d593_l9
private theorem d593_l8_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 8 d593_l8 = true := checkDesubChildren_cons_of d607_ok d593_l9_ok
private def d619 : DesubTree := (DG 2 0)
private theorem d619_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 7) d619 = true := rfl
private def d593_l7 : List DesubTree := d619 :: d593_l8
private theorem d593_l7_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 7 d593_l7 = true := checkDesubChildren_cons_of d619_ok d593_l8_ok
private def d620 : DesubTree := (DG 2 0)
private theorem d620_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 6) d620 = true := rfl
private def d593_l6 : List DesubTree := d620 :: d593_l7
private theorem d593_l6_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 6 d593_l6 = true := checkDesubChildren_cons_of d620_ok d593_l7_ok
private def d621 : DesubTree := (DG 2 0)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 5) d621 = true := rfl
private def d593_l5 : List DesubTree := d621 :: d593_l6
private theorem d593_l5_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 5 d593_l5 = true := checkDesubChildren_cons_of d621_ok d593_l6_ok
private def d622 : DesubTree := (DG 2 0)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 4) d622 = true := rfl
private def d593_l4 : List DesubTree := d622 :: d593_l5
private theorem d593_l4_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 4 d593_l4 = true := checkDesubChildren_cons_of d622_ok d593_l5_ok
private def d623 : DesubTree := (DG 2 0)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 3) d623 = true := rfl
private def d593_l3 : List DesubTree := d623 :: d593_l4
private theorem d593_l3_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 3 d593_l3 = true := checkDesubChildren_cons_of d623_ok d593_l4_ok
private def d624 : DesubTree := (DG 2 0)
private theorem d624_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 2) d624 = true := rfl
private def d593_l2 : List DesubTree := d624 :: d593_l3
private theorem d593_l2_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 2 d593_l2 = true := checkDesubChildren_cons_of d624_ok d593_l3_ok
private def d625 : DesubTree := (DG 2 0)
private theorem d625_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 1) d625 = true := rfl
private def d593_l1 : List DesubTree := d625 :: d593_l2
private theorem d593_l1_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 1 d593_l1 = true := checkDesubChildren_cons_of d625_ok d593_l2_ok
private def d626 : DesubTree := (DG 2 0)
private theorem d626_ok : checkDesubTree certSigmaS10Tbl st_3256 ((A0.setP 0 1).setS 1 0) d626 = true := rfl
private def d593_l0 : List DesubTree := d626 :: d593_l1
private theorem d593_l0_ok : checkDesubChildren certSigmaS10Tbl st_3256 (A0.setP 0 1) 1 T 0 d593_l0 = true := checkDesubChildren_cons_of d626_ok d593_l1_ok
private def d593 : DesubTree := BS 1 d593_l0
private theorem d593_ok : checkDesubTree certSigmaS10Tbl st_3256 (A0.setP 0 1) d593 = true := checkDesubTree_branchS_of rfl d593_l0_ok
private def d592_l1 : List DesubTree := d593 :: d592_tl
private theorem d592_l1_ok : checkDesubChildren certSigmaS10Tbl st_3256 A0 0 F 1 d592_l1 = true := checkDesubChildren_cons_of d593_ok d592_tl_ok
private def d627 : DesubTree := (DR 0)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl st_3256 (A0.setP 0 0) d627 = true := rfl
private def d592_l0 : List DesubTree := d627 :: d592_l1
private theorem d592_l0_ok : checkDesubChildren certSigmaS10Tbl st_3256 A0 0 F 0 d592_l0 = true := checkDesubChildren_cons_of d627_ok d592_l1_ok
private def d592 : DesubTree := BP 0 d592_l0
private theorem d592_ok : checkDesubTree certSigmaS10Tbl st_3256 A0 d592 = true := checkDesubTree_branchP_of rfl d592_l0_ok
private theorem st_3256_ok : ∃ st mv, certSigmaS10Tbl.get 3256 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3256) (mv := MD d592) rfl (checkSigmaMove_desub_of rfl d592_ok)

private def st_3257 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d628_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d628_tl_ok : checkDesubChildren certSigmaS10Tbl st_3257 A0 0 F 2 d628_tl = true := rfl
private def d629_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3651 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3652 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d629_tl_ok : checkDesubChildren certSigmaS10Tbl st_3257 (A0.setP 0 1) 0 T 9 d629_tl = true := rfl
private def d630 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3649 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3650 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d630_ok : checkDesubTree certSigmaS10Tbl st_3257 ((A0.setP 0 1).setS 0 8) d630 = true := rfl
private def d629_l8 : List DesubTree := d630 :: d629_tl
private theorem d629_l8_ok : checkDesubChildren certSigmaS10Tbl st_3257 (A0.setP 0 1) 0 T 8 d629_l8 = true := checkDesubChildren_cons_of d630_ok d629_tl_ok
private def d631 : DesubTree := (DL 0)
private theorem d631_ok : checkDesubTree certSigmaS10Tbl st_3257 ((A0.setP 0 1).setS 0 7) d631 = true := rfl
private def d629_l7 : List DesubTree := d631 :: d629_l8
private theorem d629_l7_ok : checkDesubChildren certSigmaS10Tbl st_3257 (A0.setP 0 1) 0 T 7 d629_l7 = true := checkDesubChildren_cons_of d631_ok d629_l8_ok
private def d632 : DesubTree := (DL 0)
private theorem d632_ok : checkDesubTree certSigmaS10Tbl st_3257 ((A0.setP 0 1).setS 0 6) d632 = true := rfl
private def d629_l6 : List DesubTree := d632 :: d629_l7
private theorem d629_l6_ok : checkDesubChildren certSigmaS10Tbl st_3257 (A0.setP 0 1) 0 T 6 d629_l6 = true := checkDesubChildren_cons_of d632_ok d629_l7_ok
private def d633 : DesubTree := (DL 0)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl st_3257 ((A0.setP 0 1).setS 0 5) d633 = true := rfl
private def d629_l5 : List DesubTree := d633 :: d629_l6
private theorem d629_l5_ok : checkDesubChildren certSigmaS10Tbl st_3257 (A0.setP 0 1) 0 T 5 d629_l5 = true := checkDesubChildren_cons_of d633_ok d629_l6_ok
private def d634 : DesubTree := (DL 0)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl st_3257 ((A0.setP 0 1).setS 0 4) d634 = true := rfl
private def d629_l4 : List DesubTree := d634 :: d629_l5
private theorem d629_l4_ok : checkDesubChildren certSigmaS10Tbl st_3257 (A0.setP 0 1) 0 T 4 d629_l4 = true := checkDesubChildren_cons_of d634_ok d629_l5_ok
private def d635 : DesubTree := (DL 0)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl st_3257 ((A0.setP 0 1).setS 0 3) d635 = true := rfl
private def d629_l3 : List DesubTree := d635 :: d629_l4
private theorem d629_l3_ok : checkDesubChildren certSigmaS10Tbl st_3257 (A0.setP 0 1) 0 T 3 d629_l3 = true := checkDesubChildren_cons_of d635_ok d629_l4_ok
private def d636 : DesubTree := (DL 0)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl st_3257 ((A0.setP 0 1).setS 0 2) d636 = true := rfl
private def d629_l2 : List DesubTree := d636 :: d629_l3
private theorem d629_l2_ok : checkDesubChildren certSigmaS10Tbl st_3257 (A0.setP 0 1) 0 T 2 d629_l2 = true := checkDesubChildren_cons_of d636_ok d629_l3_ok
private def d637 : DesubTree := (DL 0)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl st_3257 ((A0.setP 0 1).setS 0 1) d637 = true := rfl
private def d629_l1 : List DesubTree := d637 :: d629_l2
private theorem d629_l1_ok : checkDesubChildren certSigmaS10Tbl st_3257 (A0.setP 0 1) 0 T 1 d629_l1 = true := checkDesubChildren_cons_of d637_ok d629_l2_ok
private def d638 : DesubTree := (DL 0)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl st_3257 ((A0.setP 0 1).setS 0 0) d638 = true := rfl
private def d629_l0 : List DesubTree := d638 :: d629_l1
private theorem d629_l0_ok : checkDesubChildren certSigmaS10Tbl st_3257 (A0.setP 0 1) 0 T 0 d629_l0 = true := checkDesubChildren_cons_of d638_ok d629_l1_ok
private def d629 : DesubTree := BS 0 d629_l0
private theorem d629_ok : checkDesubTree certSigmaS10Tbl st_3257 (A0.setP 0 1) d629 = true := checkDesubTree_branchS_of rfl d629_l0_ok
private def d628_l1 : List DesubTree := d629 :: d628_tl
private theorem d628_l1_ok : checkDesubChildren certSigmaS10Tbl st_3257 A0 0 F 1 d628_l1 = true := checkDesubChildren_cons_of d629_ok d628_tl_ok
private def d639 : DesubTree := (DR 0)
private theorem d639_ok : checkDesubTree certSigmaS10Tbl st_3257 (A0.setP 0 0) d639 = true := rfl
private def d628_l0 : List DesubTree := d639 :: d628_l1
private theorem d628_l0_ok : checkDesubChildren certSigmaS10Tbl st_3257 A0 0 F 0 d628_l0 = true := checkDesubChildren_cons_of d639_ok d628_l1_ok
private def d628 : DesubTree := BP 0 d628_l0
private theorem d628_ok : checkDesubTree certSigmaS10Tbl st_3257 A0 d628 = true := checkDesubTree_branchP_of rfl d628_l0_ok
private theorem st_3257_ok : ∃ st mv, certSigmaS10Tbl.get 3257 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3257) (mv := MD d628) rfl (checkSigmaMove_desub_of rfl d628_ok)

private def st_3258 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d640_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d640_tl_ok : checkDesubChildren certSigmaS10Tbl st_3258 A0 0 F 2 d640_tl = true := rfl
private def d641_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 770 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 772 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d641_tl_ok : checkDesubChildren certSigmaS10Tbl st_3258 (A0.setP 0 1) 1 T 9 d641_tl = true := rfl
private def d642 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 769 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 771 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d642_ok : checkDesubTree certSigmaS10Tbl st_3258 ((A0.setP 0 1).setS 1 8) d642 = true := rfl
private def d641_l8 : List DesubTree := d642 :: d641_tl
private theorem d641_l8_ok : checkDesubChildren certSigmaS10Tbl st_3258 (A0.setP 0 1) 1 T 8 d641_l8 = true := checkDesubChildren_cons_of d642_ok d641_tl_ok
private def d643 : DesubTree := (DG 3 0)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl st_3258 ((A0.setP 0 1).setS 1 7) d643 = true := rfl
private def d641_l7 : List DesubTree := d643 :: d641_l8
private theorem d641_l7_ok : checkDesubChildren certSigmaS10Tbl st_3258 (A0.setP 0 1) 1 T 7 d641_l7 = true := checkDesubChildren_cons_of d643_ok d641_l8_ok
private def d644 : DesubTree := (DG 3 0)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl st_3258 ((A0.setP 0 1).setS 1 6) d644 = true := rfl
private def d641_l6 : List DesubTree := d644 :: d641_l7
private theorem d641_l6_ok : checkDesubChildren certSigmaS10Tbl st_3258 (A0.setP 0 1) 1 T 6 d641_l6 = true := checkDesubChildren_cons_of d644_ok d641_l7_ok
private def d645 : DesubTree := (DG 3 0)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl st_3258 ((A0.setP 0 1).setS 1 5) d645 = true := rfl
private def d641_l5 : List DesubTree := d645 :: d641_l6
private theorem d641_l5_ok : checkDesubChildren certSigmaS10Tbl st_3258 (A0.setP 0 1) 1 T 5 d641_l5 = true := checkDesubChildren_cons_of d645_ok d641_l6_ok
private def d646 : DesubTree := (DG 3 0)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl st_3258 ((A0.setP 0 1).setS 1 4) d646 = true := rfl
private def d641_l4 : List DesubTree := d646 :: d641_l5
private theorem d641_l4_ok : checkDesubChildren certSigmaS10Tbl st_3258 (A0.setP 0 1) 1 T 4 d641_l4 = true := checkDesubChildren_cons_of d646_ok d641_l5_ok
private def d647 : DesubTree := (DG 3 0)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl st_3258 ((A0.setP 0 1).setS 1 3) d647 = true := rfl
private def d641_l3 : List DesubTree := d647 :: d641_l4
private theorem d641_l3_ok : checkDesubChildren certSigmaS10Tbl st_3258 (A0.setP 0 1) 1 T 3 d641_l3 = true := checkDesubChildren_cons_of d647_ok d641_l4_ok
private def d648 : DesubTree := (DG 3 0)
private theorem d648_ok : checkDesubTree certSigmaS10Tbl st_3258 ((A0.setP 0 1).setS 1 2) d648 = true := rfl
private def d641_l2 : List DesubTree := d648 :: d641_l3
private theorem d641_l2_ok : checkDesubChildren certSigmaS10Tbl st_3258 (A0.setP 0 1) 1 T 2 d641_l2 = true := checkDesubChildren_cons_of d648_ok d641_l3_ok
private def d649 : DesubTree := (DG 3 0)
private theorem d649_ok : checkDesubTree certSigmaS10Tbl st_3258 ((A0.setP 0 1).setS 1 1) d649 = true := rfl
private def d641_l1 : List DesubTree := d649 :: d641_l2
private theorem d641_l1_ok : checkDesubChildren certSigmaS10Tbl st_3258 (A0.setP 0 1) 1 T 1 d641_l1 = true := checkDesubChildren_cons_of d649_ok d641_l2_ok
private def d650 : DesubTree := (DG 3 0)
private theorem d650_ok : checkDesubTree certSigmaS10Tbl st_3258 ((A0.setP 0 1).setS 1 0) d650 = true := rfl
private def d641_l0 : List DesubTree := d650 :: d641_l1
private theorem d641_l0_ok : checkDesubChildren certSigmaS10Tbl st_3258 (A0.setP 0 1) 1 T 0 d641_l0 = true := checkDesubChildren_cons_of d650_ok d641_l1_ok
private def d641 : DesubTree := BS 1 d641_l0
private theorem d641_ok : checkDesubTree certSigmaS10Tbl st_3258 (A0.setP 0 1) d641 = true := checkDesubTree_branchS_of rfl d641_l0_ok
private def d640_l1 : List DesubTree := d641 :: d640_tl
private theorem d640_l1_ok : checkDesubChildren certSigmaS10Tbl st_3258 A0 0 F 1 d640_l1 = true := checkDesubChildren_cons_of d641_ok d640_tl_ok
private def d651 : DesubTree := (DR 0)
private theorem d651_ok : checkDesubTree certSigmaS10Tbl st_3258 (A0.setP 0 0) d651 = true := rfl
private def d640_l0 : List DesubTree := d651 :: d640_l1
private theorem d640_l0_ok : checkDesubChildren certSigmaS10Tbl st_3258 A0 0 F 0 d640_l0 = true := checkDesubChildren_cons_of d651_ok d640_l1_ok
private def d640 : DesubTree := BP 0 d640_l0
private theorem d640_ok : checkDesubTree certSigmaS10Tbl st_3258 A0 d640 = true := checkDesubTree_branchP_of rfl d640_l0_ok
private theorem st_3258_ok : ∃ st mv, certSigmaS10Tbl.get 3258 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3258) (mv := MD d640) rfl (checkSigmaMove_desub_of rfl d640_ok)

private def sl0 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3653 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3654 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 3259 sl0 = true := rfl

private def st_3260 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d652_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(BP 0 [(DR 0),(DN (SW 773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d652_tl_ok : checkDesubChildren certSigmaS10Tbl st_3260 A0 0 T 0 d652_tl = true := rfl
private def d652 : DesubTree := BS 0 d652_tl
private theorem d652_ok : checkDesubTree certSigmaS10Tbl st_3260 A0 d652 = true := checkDesubTree_branchS_of rfl d652_tl_ok
private theorem st_3260_ok : ∃ st mv, certSigmaS10Tbl.get 3260 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3260) (mv := MD d652) rfl (checkSigmaMove_desub_of rfl d652_ok)

private def st_3261 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d653_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d653_tl_ok : checkDesubChildren certSigmaS10Tbl st_3261 A0 0 F 2 d653_tl = true := rfl
private def d654_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 754 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 756 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d654_tl_ok : checkDesubChildren certSigmaS10Tbl st_3261 (A0.setP 0 1) 1 T 9 d654_tl = true := rfl
private def d655 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 755 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d655_ok : checkDesubTree certSigmaS10Tbl st_3261 ((A0.setP 0 1).setS 1 8) d655 = true := rfl
private def d654_l8 : List DesubTree := d655 :: d654_tl
private theorem d654_l8_ok : checkDesubChildren certSigmaS10Tbl st_3261 (A0.setP 0 1) 1 T 8 d654_l8 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d656 : DesubTree := (DG 3 0)
private theorem d656_ok : checkDesubTree certSigmaS10Tbl st_3261 ((A0.setP 0 1).setS 1 7) d656 = true := rfl
private def d654_l7 : List DesubTree := d656 :: d654_l8
private theorem d654_l7_ok : checkDesubChildren certSigmaS10Tbl st_3261 (A0.setP 0 1) 1 T 7 d654_l7 = true := checkDesubChildren_cons_of d656_ok d654_l8_ok
private def d657 : DesubTree := (DG 3 0)
private theorem d657_ok : checkDesubTree certSigmaS10Tbl st_3261 ((A0.setP 0 1).setS 1 6) d657 = true := rfl
private def d654_l6 : List DesubTree := d657 :: d654_l7
private theorem d654_l6_ok : checkDesubChildren certSigmaS10Tbl st_3261 (A0.setP 0 1) 1 T 6 d654_l6 = true := checkDesubChildren_cons_of d657_ok d654_l7_ok
private def d658 : DesubTree := (DG 3 0)
private theorem d658_ok : checkDesubTree certSigmaS10Tbl st_3261 ((A0.setP 0 1).setS 1 5) d658 = true := rfl
private def d654_l5 : List DesubTree := d658 :: d654_l6
private theorem d654_l5_ok : checkDesubChildren certSigmaS10Tbl st_3261 (A0.setP 0 1) 1 T 5 d654_l5 = true := checkDesubChildren_cons_of d658_ok d654_l6_ok
private def d659 : DesubTree := (DG 3 0)
private theorem d659_ok : checkDesubTree certSigmaS10Tbl st_3261 ((A0.setP 0 1).setS 1 4) d659 = true := rfl
private def d654_l4 : List DesubTree := d659 :: d654_l5
private theorem d654_l4_ok : checkDesubChildren certSigmaS10Tbl st_3261 (A0.setP 0 1) 1 T 4 d654_l4 = true := checkDesubChildren_cons_of d659_ok d654_l5_ok
private def d660 : DesubTree := (DG 3 0)
private theorem d660_ok : checkDesubTree certSigmaS10Tbl st_3261 ((A0.setP 0 1).setS 1 3) d660 = true := rfl
private def d654_l3 : List DesubTree := d660 :: d654_l4
private theorem d654_l3_ok : checkDesubChildren certSigmaS10Tbl st_3261 (A0.setP 0 1) 1 T 3 d654_l3 = true := checkDesubChildren_cons_of d660_ok d654_l4_ok
private def d661 : DesubTree := (DG 3 0)
private theorem d661_ok : checkDesubTree certSigmaS10Tbl st_3261 ((A0.setP 0 1).setS 1 2) d661 = true := rfl
private def d654_l2 : List DesubTree := d661 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS10Tbl st_3261 (A0.setP 0 1) 1 T 2 d654_l2 = true := checkDesubChildren_cons_of d661_ok d654_l3_ok
private def d662 : DesubTree := (DG 3 0)
private theorem d662_ok : checkDesubTree certSigmaS10Tbl st_3261 ((A0.setP 0 1).setS 1 1) d662 = true := rfl
private def d654_l1 : List DesubTree := d662 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS10Tbl st_3261 (A0.setP 0 1) 1 T 1 d654_l1 = true := checkDesubChildren_cons_of d662_ok d654_l2_ok
private def d663 : DesubTree := (DG 3 0)
private theorem d663_ok : checkDesubTree certSigmaS10Tbl st_3261 ((A0.setP 0 1).setS 1 0) d663 = true := rfl
private def d654_l0 : List DesubTree := d663 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS10Tbl st_3261 (A0.setP 0 1) 1 T 0 d654_l0 = true := checkDesubChildren_cons_of d663_ok d654_l1_ok
private def d654 : DesubTree := BS 1 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS10Tbl st_3261 (A0.setP 0 1) d654 = true := checkDesubTree_branchS_of rfl d654_l0_ok
private def d653_l1 : List DesubTree := d654 :: d653_tl
private theorem d653_l1_ok : checkDesubChildren certSigmaS10Tbl st_3261 A0 0 F 1 d653_l1 = true := checkDesubChildren_cons_of d654_ok d653_tl_ok
private def d664 : DesubTree := (DR 0)
private theorem d664_ok : checkDesubTree certSigmaS10Tbl st_3261 (A0.setP 0 0) d664 = true := rfl
private def d653_l0 : List DesubTree := d664 :: d653_l1
private theorem d653_l0_ok : checkDesubChildren certSigmaS10Tbl st_3261 A0 0 F 0 d653_l0 = true := checkDesubChildren_cons_of d664_ok d653_l1_ok
private def d653 : DesubTree := BP 0 d653_l0
private theorem d653_ok : checkDesubTree certSigmaS10Tbl st_3261 A0 d653 = true := checkDesubTree_branchP_of rfl d653_l0_ok
private theorem st_3261_ok : ∃ st mv, certSigmaS10Tbl.get 3261 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3261) (mv := MD d653) rfl (checkSigmaMove_desub_of rfl d653_ok)

private def sl1 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3655 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3656 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 3262 sl1 = true := rfl

private def st_3263 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d665_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DN (SW 760 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d665_tl_ok : checkDesubChildren certSigmaS10Tbl st_3263 A0 0 T 0 d665_tl = true := rfl
private def d665 : DesubTree := BS 0 d665_tl
private theorem d665_ok : checkDesubTree certSigmaS10Tbl st_3263 A0 d665 = true := checkDesubTree_branchS_of rfl d665_tl_ok
private theorem st_3263_ok : ∃ st mv, certSigmaS10Tbl.get 3263 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3263) (mv := MD d665) rfl (checkSigmaMove_desub_of rfl d665_ok)

private def st_3264 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 7)
private def d666_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d666_tl_ok : checkDesubChildren certSigmaS10Tbl st_3264 A0 0 F 2 d666_tl = true := rfl
private def d667_tl : List DesubTree := []
private theorem d667_tl_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 11 d667_tl = true := rfl
private def d668_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d668_tl_ok : checkDesubChildren certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 10) 2 F 2 d668_tl = true := rfl
private def d669_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3659 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3661 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d669_tl_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d669_tl = true := rfl
private def d670 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 884 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 3658 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d670_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d670 = true := rfl
private def d669_l8 : List DesubTree := d670 :: d669_tl
private theorem d669_l8_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d669_l8 = true := checkDesubChildren_cons_of d670_ok d669_tl_ok
private def d671 : DesubTree := (DL 0)
private theorem d671_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d671 = true := rfl
private def d669_l7 : List DesubTree := d671 :: d669_l8
private theorem d669_l7_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d669_l7 = true := checkDesubChildren_cons_of d671_ok d669_l8_ok
private def d672 : DesubTree := (DL 0)
private theorem d672_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d672 = true := rfl
private def d669_l6 : List DesubTree := d672 :: d669_l7
private theorem d669_l6_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d669_l6 = true := checkDesubChildren_cons_of d672_ok d669_l7_ok
private def d673 : DesubTree := (DL 0)
private theorem d673_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d673 = true := rfl
private def d669_l5 : List DesubTree := d673 :: d669_l6
private theorem d669_l5_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d669_l5 = true := checkDesubChildren_cons_of d673_ok d669_l6_ok
private def d674 : DesubTree := (DL 0)
private theorem d674_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d674 = true := rfl
private def d669_l4 : List DesubTree := d674 :: d669_l5
private theorem d669_l4_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d669_l4 = true := checkDesubChildren_cons_of d674_ok d669_l5_ok
private def d675 : DesubTree := (DL 0)
private theorem d675_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d675 = true := rfl
private def d669_l3 : List DesubTree := d675 :: d669_l4
private theorem d669_l3_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d669_l3 = true := checkDesubChildren_cons_of d675_ok d669_l4_ok
private def d676 : DesubTree := (DL 0)
private theorem d676_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d676 = true := rfl
private def d669_l2 : List DesubTree := d676 :: d669_l3
private theorem d669_l2_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d669_l2 = true := checkDesubChildren_cons_of d676_ok d669_l3_ok
private def d677 : DesubTree := (DL 0)
private theorem d677_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d677 = true := rfl
private def d669_l1 : List DesubTree := d677 :: d669_l2
private theorem d669_l1_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d669_l1 = true := checkDesubChildren_cons_of d677_ok d669_l2_ok
private def d678 : DesubTree := (DL 0)
private theorem d678_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d678 = true := rfl
private def d669_l0 : List DesubTree := d678 :: d669_l1
private theorem d669_l0_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d669_l0 = true := checkDesubChildren_cons_of d678_ok d669_l1_ok
private def d669 : DesubTree := BS 0 d669_l0
private theorem d669_ok : checkDesubTree certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 1) d669 = true := checkDesubTree_branchS_of rfl d669_l0_ok
private def d668_l1 : List DesubTree := d669 :: d668_tl
private theorem d668_l1_ok : checkDesubChildren certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 10) 2 F 1 d668_l1 = true := checkDesubChildren_cons_of d669_ok d668_tl_ok
private def d679 : DesubTree := (DG 6 1)
private theorem d679_ok : checkDesubTree certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 10).setP 2 0) d679 = true := rfl
private def d668_l0 : List DesubTree := d679 :: d668_l1
private theorem d668_l0_ok : checkDesubChildren certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 10) 2 F 0 d668_l0 = true := checkDesubChildren_cons_of d679_ok d668_l1_ok
private def d668 : DesubTree := BP 2 d668_l0
private theorem d668_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 10) d668 = true := checkDesubTree_branchP_of rfl d668_l0_ok
private def d667_l10 : List DesubTree := d668 :: d667_tl
private theorem d667_l10_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 10 d667_l10 = true := checkDesubChildren_cons_of d668_ok d667_tl_ok
private def d680 : DesubTree := (DG 2 0)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 9) d680 = true := rfl
private def d667_l9 : List DesubTree := d680 :: d667_l10
private theorem d667_l9_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 9 d667_l9 = true := checkDesubChildren_cons_of d680_ok d667_l10_ok
private def d681_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d681_tl_ok : checkDesubChildren certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 8) 2 F 2 d681_tl = true := rfl
private def d682_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 900 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3660 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d682_tl_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d682_tl = true := rfl
private def d683 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 3657 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d683_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d683 = true := rfl
private def d682_l8 : List DesubTree := d683 :: d682_tl
private theorem d682_l8_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d682_l8 = true := checkDesubChildren_cons_of d683_ok d682_tl_ok
private def d684 : DesubTree := (DL 0)
private theorem d684_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d684 = true := rfl
private def d682_l7 : List DesubTree := d684 :: d682_l8
private theorem d682_l7_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d682_l7 = true := checkDesubChildren_cons_of d684_ok d682_l8_ok
private def d685 : DesubTree := (DL 0)
private theorem d685_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d685 = true := rfl
private def d682_l6 : List DesubTree := d685 :: d682_l7
private theorem d682_l6_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d682_l6 = true := checkDesubChildren_cons_of d685_ok d682_l7_ok
private def d686 : DesubTree := (DL 0)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d686 = true := rfl
private def d682_l5 : List DesubTree := d686 :: d682_l6
private theorem d682_l5_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d682_l5 = true := checkDesubChildren_cons_of d686_ok d682_l6_ok
private def d687 : DesubTree := (DL 0)
private theorem d687_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d687 = true := rfl
private def d682_l4 : List DesubTree := d687 :: d682_l5
private theorem d682_l4_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d682_l4 = true := checkDesubChildren_cons_of d687_ok d682_l5_ok
private def d688 : DesubTree := (DL 0)
private theorem d688_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d688 = true := rfl
private def d682_l3 : List DesubTree := d688 :: d682_l4
private theorem d682_l3_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d682_l3 = true := checkDesubChildren_cons_of d688_ok d682_l4_ok
private def d689 : DesubTree := (DL 0)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d689 = true := rfl
private def d682_l2 : List DesubTree := d689 :: d682_l3
private theorem d682_l2_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d682_l2 = true := checkDesubChildren_cons_of d689_ok d682_l3_ok
private def d690 : DesubTree := (DL 0)
private theorem d690_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d690 = true := rfl
private def d682_l1 : List DesubTree := d690 :: d682_l2
private theorem d682_l1_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d682_l1 = true := checkDesubChildren_cons_of d690_ok d682_l2_ok
private def d691 : DesubTree := (DL 0)
private theorem d691_ok : checkDesubTree certSigmaS10Tbl st_3264 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d691 = true := rfl
private def d682_l0 : List DesubTree := d691 :: d682_l1
private theorem d682_l0_ok : checkDesubChildren certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d682_l0 = true := checkDesubChildren_cons_of d691_ok d682_l1_ok
private def d682 : DesubTree := BS 0 d682_l0
private theorem d682_ok : checkDesubTree certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 1) d682 = true := checkDesubTree_branchS_of rfl d682_l0_ok
private def d681_l1 : List DesubTree := d682 :: d681_tl
private theorem d681_l1_ok : checkDesubChildren certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 8) 2 F 1 d681_l1 = true := checkDesubChildren_cons_of d682_ok d681_tl_ok
private def d692 : DesubTree := (DG 6 1)
private theorem d692_ok : checkDesubTree certSigmaS10Tbl st_3264 (((A0.setP 0 1).setS 1 8).setP 2 0) d692 = true := rfl
private def d681_l0 : List DesubTree := d692 :: d681_l1
private theorem d681_l0_ok : checkDesubChildren certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 8) 2 F 0 d681_l0 = true := checkDesubChildren_cons_of d692_ok d681_l1_ok
private def d681 : DesubTree := BP 2 d681_l0
private theorem d681_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 8) d681 = true := checkDesubTree_branchP_of rfl d681_l0_ok
private def d667_l8 : List DesubTree := d681 :: d667_l9
private theorem d667_l8_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 8 d667_l8 = true := checkDesubChildren_cons_of d681_ok d667_l9_ok
private def d693 : DesubTree := (DG 2 0)
private theorem d693_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 7) d693 = true := rfl
private def d667_l7 : List DesubTree := d693 :: d667_l8
private theorem d667_l7_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 7 d667_l7 = true := checkDesubChildren_cons_of d693_ok d667_l8_ok
private def d694 : DesubTree := (DG 2 0)
private theorem d694_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 6) d694 = true := rfl
private def d667_l6 : List DesubTree := d694 :: d667_l7
private theorem d667_l6_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 6 d667_l6 = true := checkDesubChildren_cons_of d694_ok d667_l7_ok
private def d695 : DesubTree := (DG 2 0)
private theorem d695_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 5) d695 = true := rfl
private def d667_l5 : List DesubTree := d695 :: d667_l6
private theorem d667_l5_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 5 d667_l5 = true := checkDesubChildren_cons_of d695_ok d667_l6_ok
private def d696 : DesubTree := (DG 2 0)
private theorem d696_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 4) d696 = true := rfl
private def d667_l4 : List DesubTree := d696 :: d667_l5
private theorem d667_l4_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 4 d667_l4 = true := checkDesubChildren_cons_of d696_ok d667_l5_ok
private def d697 : DesubTree := (DG 2 0)
private theorem d697_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 3) d697 = true := rfl
private def d667_l3 : List DesubTree := d697 :: d667_l4
private theorem d667_l3_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 3 d667_l3 = true := checkDesubChildren_cons_of d697_ok d667_l4_ok
private def d698 : DesubTree := (DG 2 0)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 2) d698 = true := rfl
private def d667_l2 : List DesubTree := d698 :: d667_l3
private theorem d667_l2_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 2 d667_l2 = true := checkDesubChildren_cons_of d698_ok d667_l3_ok
private def d699 : DesubTree := (DG 2 0)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 1) d699 = true := rfl
private def d667_l1 : List DesubTree := d699 :: d667_l2
private theorem d667_l1_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 1 d667_l1 = true := checkDesubChildren_cons_of d699_ok d667_l2_ok
private def d700 : DesubTree := (DG 2 0)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl st_3264 ((A0.setP 0 1).setS 1 0) d700 = true := rfl
private def d667_l0 : List DesubTree := d700 :: d667_l1
private theorem d667_l0_ok : checkDesubChildren certSigmaS10Tbl st_3264 (A0.setP 0 1) 1 T 0 d667_l0 = true := checkDesubChildren_cons_of d700_ok d667_l1_ok
private def d667 : DesubTree := BS 1 d667_l0
private theorem d667_ok : checkDesubTree certSigmaS10Tbl st_3264 (A0.setP 0 1) d667 = true := checkDesubTree_branchS_of rfl d667_l0_ok
private def d666_l1 : List DesubTree := d667 :: d666_tl
private theorem d666_l1_ok : checkDesubChildren certSigmaS10Tbl st_3264 A0 0 F 1 d666_l1 = true := checkDesubChildren_cons_of d667_ok d666_tl_ok
private def d701 : DesubTree := (DR 0)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl st_3264 (A0.setP 0 0) d701 = true := rfl
private def d666_l0 : List DesubTree := d701 :: d666_l1
private theorem d666_l0_ok : checkDesubChildren certSigmaS10Tbl st_3264 A0 0 F 0 d666_l0 = true := checkDesubChildren_cons_of d701_ok d666_l1_ok
private def d666 : DesubTree := BP 0 d666_l0
private theorem d666_ok : checkDesubTree certSigmaS10Tbl st_3264 A0 d666 = true := checkDesubTree_branchP_of rfl d666_l0_ok
private theorem st_3264_ok : ∃ st mv, certSigmaS10Tbl.get 3264 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3264) (mv := MD d666) rfl (checkSigmaMove_desub_of rfl d666_ok)

private def st_3265 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d702_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d702_tl_ok : checkDesubChildren certSigmaS10Tbl st_3265 A0 0 F 2 d702_tl = true := rfl
private def d703_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1311 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1317 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d703_tl_ok : checkDesubChildren certSigmaS10Tbl st_3265 (A0.setP 0 1) 1 T 9 d703_tl = true := rfl
private def d704 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1305 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1314 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d704_ok : checkDesubTree certSigmaS10Tbl st_3265 ((A0.setP 0 1).setS 1 8) d704 = true := rfl
private def d703_l8 : List DesubTree := d704 :: d703_tl
private theorem d703_l8_ok : checkDesubChildren certSigmaS10Tbl st_3265 (A0.setP 0 1) 1 T 8 d703_l8 = true := checkDesubChildren_cons_of d704_ok d703_tl_ok
private def d705 : DesubTree := (DG 3 0)
private theorem d705_ok : checkDesubTree certSigmaS10Tbl st_3265 ((A0.setP 0 1).setS 1 7) d705 = true := rfl
private def d703_l7 : List DesubTree := d705 :: d703_l8
private theorem d703_l7_ok : checkDesubChildren certSigmaS10Tbl st_3265 (A0.setP 0 1) 1 T 7 d703_l7 = true := checkDesubChildren_cons_of d705_ok d703_l8_ok
private def d706 : DesubTree := (DG 3 0)
private theorem d706_ok : checkDesubTree certSigmaS10Tbl st_3265 ((A0.setP 0 1).setS 1 6) d706 = true := rfl
private def d703_l6 : List DesubTree := d706 :: d703_l7
private theorem d703_l6_ok : checkDesubChildren certSigmaS10Tbl st_3265 (A0.setP 0 1) 1 T 6 d703_l6 = true := checkDesubChildren_cons_of d706_ok d703_l7_ok
private def d707 : DesubTree := (DG 3 0)
private theorem d707_ok : checkDesubTree certSigmaS10Tbl st_3265 ((A0.setP 0 1).setS 1 5) d707 = true := rfl
private def d703_l5 : List DesubTree := d707 :: d703_l6
private theorem d703_l5_ok : checkDesubChildren certSigmaS10Tbl st_3265 (A0.setP 0 1) 1 T 5 d703_l5 = true := checkDesubChildren_cons_of d707_ok d703_l6_ok
private def d708 : DesubTree := (DG 3 0)
private theorem d708_ok : checkDesubTree certSigmaS10Tbl st_3265 ((A0.setP 0 1).setS 1 4) d708 = true := rfl
private def d703_l4 : List DesubTree := d708 :: d703_l5
private theorem d703_l4_ok : checkDesubChildren certSigmaS10Tbl st_3265 (A0.setP 0 1) 1 T 4 d703_l4 = true := checkDesubChildren_cons_of d708_ok d703_l5_ok
private def d709 : DesubTree := (DG 3 0)
private theorem d709_ok : checkDesubTree certSigmaS10Tbl st_3265 ((A0.setP 0 1).setS 1 3) d709 = true := rfl
private def d703_l3 : List DesubTree := d709 :: d703_l4
private theorem d703_l3_ok : checkDesubChildren certSigmaS10Tbl st_3265 (A0.setP 0 1) 1 T 3 d703_l3 = true := checkDesubChildren_cons_of d709_ok d703_l4_ok
private def d710 : DesubTree := (DG 3 0)
private theorem d710_ok : checkDesubTree certSigmaS10Tbl st_3265 ((A0.setP 0 1).setS 1 2) d710 = true := rfl
private def d703_l2 : List DesubTree := d710 :: d703_l3
private theorem d703_l2_ok : checkDesubChildren certSigmaS10Tbl st_3265 (A0.setP 0 1) 1 T 2 d703_l2 = true := checkDesubChildren_cons_of d710_ok d703_l3_ok
private def d711 : DesubTree := (DG 3 0)
private theorem d711_ok : checkDesubTree certSigmaS10Tbl st_3265 ((A0.setP 0 1).setS 1 1) d711 = true := rfl
private def d703_l1 : List DesubTree := d711 :: d703_l2
private theorem d703_l1_ok : checkDesubChildren certSigmaS10Tbl st_3265 (A0.setP 0 1) 1 T 1 d703_l1 = true := checkDesubChildren_cons_of d711_ok d703_l2_ok
private def d712 : DesubTree := (DG 3 0)
private theorem d712_ok : checkDesubTree certSigmaS10Tbl st_3265 ((A0.setP 0 1).setS 1 0) d712 = true := rfl
private def d703_l0 : List DesubTree := d712 :: d703_l1
private theorem d703_l0_ok : checkDesubChildren certSigmaS10Tbl st_3265 (A0.setP 0 1) 1 T 0 d703_l0 = true := checkDesubChildren_cons_of d712_ok d703_l1_ok
private def d703 : DesubTree := BS 1 d703_l0
private theorem d703_ok : checkDesubTree certSigmaS10Tbl st_3265 (A0.setP 0 1) d703 = true := checkDesubTree_branchS_of rfl d703_l0_ok
private def d702_l1 : List DesubTree := d703 :: d702_tl
private theorem d702_l1_ok : checkDesubChildren certSigmaS10Tbl st_3265 A0 0 F 1 d702_l1 = true := checkDesubChildren_cons_of d703_ok d702_tl_ok
private def d713 : DesubTree := (DR 0)
private theorem d713_ok : checkDesubTree certSigmaS10Tbl st_3265 (A0.setP 0 0) d713 = true := rfl
private def d702_l0 : List DesubTree := d713 :: d702_l1
private theorem d702_l0_ok : checkDesubChildren certSigmaS10Tbl st_3265 A0 0 F 0 d702_l0 = true := checkDesubChildren_cons_of d713_ok d702_l1_ok
private def d702 : DesubTree := BP 0 d702_l0
private theorem d702_ok : checkDesubTree certSigmaS10Tbl st_3265 A0 d702 = true := checkDesubTree_branchP_of rfl d702_l0_ok
private theorem st_3265_ok : ∃ st mv, certSigmaS10Tbl.get 3265 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3265) (mv := MD d702) rfl (checkSigmaMove_desub_of rfl d702_ok)

private def st_3266 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d714_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d714_tl_ok : checkDesubChildren certSigmaS10Tbl st_3266 A0 0 F 2 d714_tl = true := rfl
private def d715_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3663 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3665 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d715_tl_ok : checkDesubChildren certSigmaS10Tbl st_3266 (A0.setP 0 1) 1 T 9 d715_tl = true := rfl
private def d716 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3662 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3664 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d716_ok : checkDesubTree certSigmaS10Tbl st_3266 ((A0.setP 0 1).setS 1 8) d716 = true := rfl
private def d715_l8 : List DesubTree := d716 :: d715_tl
private theorem d715_l8_ok : checkDesubChildren certSigmaS10Tbl st_3266 (A0.setP 0 1) 1 T 8 d715_l8 = true := checkDesubChildren_cons_of d716_ok d715_tl_ok
private def d717 : DesubTree := (DG 3 0)
private theorem d717_ok : checkDesubTree certSigmaS10Tbl st_3266 ((A0.setP 0 1).setS 1 7) d717 = true := rfl
private def d715_l7 : List DesubTree := d717 :: d715_l8
private theorem d715_l7_ok : checkDesubChildren certSigmaS10Tbl st_3266 (A0.setP 0 1) 1 T 7 d715_l7 = true := checkDesubChildren_cons_of d717_ok d715_l8_ok
private def d718 : DesubTree := (DG 3 0)
private theorem d718_ok : checkDesubTree certSigmaS10Tbl st_3266 ((A0.setP 0 1).setS 1 6) d718 = true := rfl
private def d715_l6 : List DesubTree := d718 :: d715_l7
private theorem d715_l6_ok : checkDesubChildren certSigmaS10Tbl st_3266 (A0.setP 0 1) 1 T 6 d715_l6 = true := checkDesubChildren_cons_of d718_ok d715_l7_ok
private def d719 : DesubTree := (DG 3 0)
private theorem d719_ok : checkDesubTree certSigmaS10Tbl st_3266 ((A0.setP 0 1).setS 1 5) d719 = true := rfl
private def d715_l5 : List DesubTree := d719 :: d715_l6
private theorem d715_l5_ok : checkDesubChildren certSigmaS10Tbl st_3266 (A0.setP 0 1) 1 T 5 d715_l5 = true := checkDesubChildren_cons_of d719_ok d715_l6_ok
private def d720 : DesubTree := (DG 3 0)
private theorem d720_ok : checkDesubTree certSigmaS10Tbl st_3266 ((A0.setP 0 1).setS 1 4) d720 = true := rfl
private def d715_l4 : List DesubTree := d720 :: d715_l5
private theorem d715_l4_ok : checkDesubChildren certSigmaS10Tbl st_3266 (A0.setP 0 1) 1 T 4 d715_l4 = true := checkDesubChildren_cons_of d720_ok d715_l5_ok
private def d721 : DesubTree := (DG 3 0)
private theorem d721_ok : checkDesubTree certSigmaS10Tbl st_3266 ((A0.setP 0 1).setS 1 3) d721 = true := rfl
private def d715_l3 : List DesubTree := d721 :: d715_l4
private theorem d715_l3_ok : checkDesubChildren certSigmaS10Tbl st_3266 (A0.setP 0 1) 1 T 3 d715_l3 = true := checkDesubChildren_cons_of d721_ok d715_l4_ok
private def d722 : DesubTree := (DG 3 0)
private theorem d722_ok : checkDesubTree certSigmaS10Tbl st_3266 ((A0.setP 0 1).setS 1 2) d722 = true := rfl
private def d715_l2 : List DesubTree := d722 :: d715_l3
private theorem d715_l2_ok : checkDesubChildren certSigmaS10Tbl st_3266 (A0.setP 0 1) 1 T 2 d715_l2 = true := checkDesubChildren_cons_of d722_ok d715_l3_ok
private def d723 : DesubTree := (DG 3 0)
private theorem d723_ok : checkDesubTree certSigmaS10Tbl st_3266 ((A0.setP 0 1).setS 1 1) d723 = true := rfl
private def d715_l1 : List DesubTree := d723 :: d715_l2
private theorem d715_l1_ok : checkDesubChildren certSigmaS10Tbl st_3266 (A0.setP 0 1) 1 T 1 d715_l1 = true := checkDesubChildren_cons_of d723_ok d715_l2_ok
private def d724 : DesubTree := (DG 3 0)
private theorem d724_ok : checkDesubTree certSigmaS10Tbl st_3266 ((A0.setP 0 1).setS 1 0) d724 = true := rfl
private def d715_l0 : List DesubTree := d724 :: d715_l1
private theorem d715_l0_ok : checkDesubChildren certSigmaS10Tbl st_3266 (A0.setP 0 1) 1 T 0 d715_l0 = true := checkDesubChildren_cons_of d724_ok d715_l1_ok
private def d715 : DesubTree := BS 1 d715_l0
private theorem d715_ok : checkDesubTree certSigmaS10Tbl st_3266 (A0.setP 0 1) d715 = true := checkDesubTree_branchS_of rfl d715_l0_ok
private def d714_l1 : List DesubTree := d715 :: d714_tl
private theorem d714_l1_ok : checkDesubChildren certSigmaS10Tbl st_3266 A0 0 F 1 d714_l1 = true := checkDesubChildren_cons_of d715_ok d714_tl_ok
private def d725 : DesubTree := (DR 0)
private theorem d725_ok : checkDesubTree certSigmaS10Tbl st_3266 (A0.setP 0 0) d725 = true := rfl
private def d714_l0 : List DesubTree := d725 :: d714_l1
private theorem d714_l0_ok : checkDesubChildren certSigmaS10Tbl st_3266 A0 0 F 0 d714_l0 = true := checkDesubChildren_cons_of d725_ok d714_l1_ok
private def d714 : DesubTree := BP 0 d714_l0
private theorem d714_ok : checkDesubTree certSigmaS10Tbl st_3266 A0 d714 = true := checkDesubTree_branchP_of rfl d714_l0_ok
private theorem st_3266_ok : ∃ st mv, certSigmaS10Tbl.get 3266 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3266) (mv := MD d714) rfl (checkSigmaMove_desub_of rfl d714_ok)

private def st_3267 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d726_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d726_tl_ok : checkDesubChildren certSigmaS10Tbl st_3267 A0 0 F 2 d726_tl = true := rfl
private def d727_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3668 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 1326 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d727_tl_ok : checkDesubChildren certSigmaS10Tbl st_3267 (A0.setP 0 1) 0 T 9 d727_tl = true := rfl
private def d728 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3666 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3667 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d728_ok : checkDesubTree certSigmaS10Tbl st_3267 ((A0.setP 0 1).setS 0 8) d728 = true := rfl
private def d727_l8 : List DesubTree := d728 :: d727_tl
private theorem d727_l8_ok : checkDesubChildren certSigmaS10Tbl st_3267 (A0.setP 0 1) 0 T 8 d727_l8 = true := checkDesubChildren_cons_of d728_ok d727_tl_ok
private def d729 : DesubTree := (DL 0)
private theorem d729_ok : checkDesubTree certSigmaS10Tbl st_3267 ((A0.setP 0 1).setS 0 7) d729 = true := rfl
private def d727_l7 : List DesubTree := d729 :: d727_l8
private theorem d727_l7_ok : checkDesubChildren certSigmaS10Tbl st_3267 (A0.setP 0 1) 0 T 7 d727_l7 = true := checkDesubChildren_cons_of d729_ok d727_l8_ok
private def d730 : DesubTree := (DL 0)
private theorem d730_ok : checkDesubTree certSigmaS10Tbl st_3267 ((A0.setP 0 1).setS 0 6) d730 = true := rfl
private def d727_l6 : List DesubTree := d730 :: d727_l7
private theorem d727_l6_ok : checkDesubChildren certSigmaS10Tbl st_3267 (A0.setP 0 1) 0 T 6 d727_l6 = true := checkDesubChildren_cons_of d730_ok d727_l7_ok
private def d731 : DesubTree := (DL 0)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl st_3267 ((A0.setP 0 1).setS 0 5) d731 = true := rfl
private def d727_l5 : List DesubTree := d731 :: d727_l6
private theorem d727_l5_ok : checkDesubChildren certSigmaS10Tbl st_3267 (A0.setP 0 1) 0 T 5 d727_l5 = true := checkDesubChildren_cons_of d731_ok d727_l6_ok
private def d732 : DesubTree := (DL 0)
private theorem d732_ok : checkDesubTree certSigmaS10Tbl st_3267 ((A0.setP 0 1).setS 0 4) d732 = true := rfl
private def d727_l4 : List DesubTree := d732 :: d727_l5
private theorem d727_l4_ok : checkDesubChildren certSigmaS10Tbl st_3267 (A0.setP 0 1) 0 T 4 d727_l4 = true := checkDesubChildren_cons_of d732_ok d727_l5_ok
private def d733 : DesubTree := (DL 0)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl st_3267 ((A0.setP 0 1).setS 0 3) d733 = true := rfl
private def d727_l3 : List DesubTree := d733 :: d727_l4
private theorem d727_l3_ok : checkDesubChildren certSigmaS10Tbl st_3267 (A0.setP 0 1) 0 T 3 d727_l3 = true := checkDesubChildren_cons_of d733_ok d727_l4_ok
private def d734 : DesubTree := (DL 0)
private theorem d734_ok : checkDesubTree certSigmaS10Tbl st_3267 ((A0.setP 0 1).setS 0 2) d734 = true := rfl
private def d727_l2 : List DesubTree := d734 :: d727_l3
private theorem d727_l2_ok : checkDesubChildren certSigmaS10Tbl st_3267 (A0.setP 0 1) 0 T 2 d727_l2 = true := checkDesubChildren_cons_of d734_ok d727_l3_ok
private def d735 : DesubTree := (DL 0)
private theorem d735_ok : checkDesubTree certSigmaS10Tbl st_3267 ((A0.setP 0 1).setS 0 1) d735 = true := rfl
private def d727_l1 : List DesubTree := d735 :: d727_l2
private theorem d727_l1_ok : checkDesubChildren certSigmaS10Tbl st_3267 (A0.setP 0 1) 0 T 1 d727_l1 = true := checkDesubChildren_cons_of d735_ok d727_l2_ok
private def d736 : DesubTree := (DL 0)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl st_3267 ((A0.setP 0 1).setS 0 0) d736 = true := rfl
private def d727_l0 : List DesubTree := d736 :: d727_l1
private theorem d727_l0_ok : checkDesubChildren certSigmaS10Tbl st_3267 (A0.setP 0 1) 0 T 0 d727_l0 = true := checkDesubChildren_cons_of d736_ok d727_l1_ok
private def d727 : DesubTree := BS 0 d727_l0
private theorem d727_ok : checkDesubTree certSigmaS10Tbl st_3267 (A0.setP 0 1) d727 = true := checkDesubTree_branchS_of rfl d727_l0_ok
private def d726_l1 : List DesubTree := d727 :: d726_tl
private theorem d726_l1_ok : checkDesubChildren certSigmaS10Tbl st_3267 A0 0 F 1 d726_l1 = true := checkDesubChildren_cons_of d727_ok d726_tl_ok
private def d737 : DesubTree := (DR 0)
private theorem d737_ok : checkDesubTree certSigmaS10Tbl st_3267 (A0.setP 0 0) d737 = true := rfl
private def d726_l0 : List DesubTree := d737 :: d726_l1
private theorem d726_l0_ok : checkDesubChildren certSigmaS10Tbl st_3267 A0 0 F 0 d726_l0 = true := checkDesubChildren_cons_of d737_ok d726_l1_ok
private def d726 : DesubTree := BP 0 d726_l0
private theorem d726_ok : checkDesubTree certSigmaS10Tbl st_3267 A0 d726 = true := checkDesubTree_branchP_of rfl d726_l0_ok
private theorem st_3267_ok : ∃ st mv, certSigmaS10Tbl.get 3267 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3267) (mv := MD d726) rfl (checkSigmaMove_desub_of rfl d726_ok)

private def sl2 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3669 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3670 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 3268 sl2 = true := rfl

private def st_3269 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d738_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d738_tl_ok : checkDesubChildren certSigmaS10Tbl st_3269 A0 0 F 2 d738_tl = true := rfl
private def d739_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3673 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3674 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d739_tl_ok : checkDesubChildren certSigmaS10Tbl st_3269 (A0.setP 0 1) 0 T 9 d739_tl = true := rfl
private def d740 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3671 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3672 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d740_ok : checkDesubTree certSigmaS10Tbl st_3269 ((A0.setP 0 1).setS 0 8) d740 = true := rfl
private def d739_l8 : List DesubTree := d740 :: d739_tl
private theorem d739_l8_ok : checkDesubChildren certSigmaS10Tbl st_3269 (A0.setP 0 1) 0 T 8 d739_l8 = true := checkDesubChildren_cons_of d740_ok d739_tl_ok
private def d741 : DesubTree := (DL 0)
private theorem d741_ok : checkDesubTree certSigmaS10Tbl st_3269 ((A0.setP 0 1).setS 0 7) d741 = true := rfl
private def d739_l7 : List DesubTree := d741 :: d739_l8
private theorem d739_l7_ok : checkDesubChildren certSigmaS10Tbl st_3269 (A0.setP 0 1) 0 T 7 d739_l7 = true := checkDesubChildren_cons_of d741_ok d739_l8_ok
private def d742 : DesubTree := (DL 0)
private theorem d742_ok : checkDesubTree certSigmaS10Tbl st_3269 ((A0.setP 0 1).setS 0 6) d742 = true := rfl
private def d739_l6 : List DesubTree := d742 :: d739_l7
private theorem d739_l6_ok : checkDesubChildren certSigmaS10Tbl st_3269 (A0.setP 0 1) 0 T 6 d739_l6 = true := checkDesubChildren_cons_of d742_ok d739_l7_ok
private def d743 : DesubTree := (DL 0)
private theorem d743_ok : checkDesubTree certSigmaS10Tbl st_3269 ((A0.setP 0 1).setS 0 5) d743 = true := rfl
private def d739_l5 : List DesubTree := d743 :: d739_l6
private theorem d739_l5_ok : checkDesubChildren certSigmaS10Tbl st_3269 (A0.setP 0 1) 0 T 5 d739_l5 = true := checkDesubChildren_cons_of d743_ok d739_l6_ok
private def d744 : DesubTree := (DL 0)
private theorem d744_ok : checkDesubTree certSigmaS10Tbl st_3269 ((A0.setP 0 1).setS 0 4) d744 = true := rfl
private def d739_l4 : List DesubTree := d744 :: d739_l5
private theorem d739_l4_ok : checkDesubChildren certSigmaS10Tbl st_3269 (A0.setP 0 1) 0 T 4 d739_l4 = true := checkDesubChildren_cons_of d744_ok d739_l5_ok
private def d745 : DesubTree := (DL 0)
private theorem d745_ok : checkDesubTree certSigmaS10Tbl st_3269 ((A0.setP 0 1).setS 0 3) d745 = true := rfl
private def d739_l3 : List DesubTree := d745 :: d739_l4
private theorem d739_l3_ok : checkDesubChildren certSigmaS10Tbl st_3269 (A0.setP 0 1) 0 T 3 d739_l3 = true := checkDesubChildren_cons_of d745_ok d739_l4_ok
private def d746 : DesubTree := (DL 0)
private theorem d746_ok : checkDesubTree certSigmaS10Tbl st_3269 ((A0.setP 0 1).setS 0 2) d746 = true := rfl
private def d739_l2 : List DesubTree := d746 :: d739_l3
private theorem d739_l2_ok : checkDesubChildren certSigmaS10Tbl st_3269 (A0.setP 0 1) 0 T 2 d739_l2 = true := checkDesubChildren_cons_of d746_ok d739_l3_ok
private def d747 : DesubTree := (DL 0)
private theorem d747_ok : checkDesubTree certSigmaS10Tbl st_3269 ((A0.setP 0 1).setS 0 1) d747 = true := rfl
private def d739_l1 : List DesubTree := d747 :: d739_l2
private theorem d739_l1_ok : checkDesubChildren certSigmaS10Tbl st_3269 (A0.setP 0 1) 0 T 1 d739_l1 = true := checkDesubChildren_cons_of d747_ok d739_l2_ok
private def d748 : DesubTree := (DL 0)
private theorem d748_ok : checkDesubTree certSigmaS10Tbl st_3269 ((A0.setP 0 1).setS 0 0) d748 = true := rfl
private def d739_l0 : List DesubTree := d748 :: d739_l1
private theorem d739_l0_ok : checkDesubChildren certSigmaS10Tbl st_3269 (A0.setP 0 1) 0 T 0 d739_l0 = true := checkDesubChildren_cons_of d748_ok d739_l1_ok
private def d739 : DesubTree := BS 0 d739_l0
private theorem d739_ok : checkDesubTree certSigmaS10Tbl st_3269 (A0.setP 0 1) d739 = true := checkDesubTree_branchS_of rfl d739_l0_ok
private def d738_l1 : List DesubTree := d739 :: d738_tl
private theorem d738_l1_ok : checkDesubChildren certSigmaS10Tbl st_3269 A0 0 F 1 d738_l1 = true := checkDesubChildren_cons_of d739_ok d738_tl_ok
private def d749 : DesubTree := (DR 0)
private theorem d749_ok : checkDesubTree certSigmaS10Tbl st_3269 (A0.setP 0 0) d749 = true := rfl
private def d738_l0 : List DesubTree := d749 :: d738_l1
private theorem d738_l0_ok : checkDesubChildren certSigmaS10Tbl st_3269 A0 0 F 0 d738_l0 = true := checkDesubChildren_cons_of d749_ok d738_l1_ok
private def d738 : DesubTree := BP 0 d738_l0
private theorem d738_ok : checkDesubTree certSigmaS10Tbl st_3269 A0 d738 = true := checkDesubTree_branchP_of rfl d738_l0_ok
private theorem st_3269_ok : ∃ st mv, certSigmaS10Tbl.get 3269 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3269) (mv := MD d738) rfl (checkSigmaMove_desub_of rfl d738_ok)

private def sl3 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3675 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2341 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 3270 sl3 = true := rfl

private def st_3271 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d750_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d750_tl_ok : checkDesubChildren certSigmaS10Tbl st_3271 A0 0 F 2 d750_tl = true := rfl
private def d751_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1419 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1425 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d751_tl_ok : checkDesubChildren certSigmaS10Tbl st_3271 (A0.setP 0 1) 1 T 9 d751_tl = true := rfl
private def d752 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1413 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1422 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d752_ok : checkDesubTree certSigmaS10Tbl st_3271 ((A0.setP 0 1).setS 1 8) d752 = true := rfl
private def d751_l8 : List DesubTree := d752 :: d751_tl
private theorem d751_l8_ok : checkDesubChildren certSigmaS10Tbl st_3271 (A0.setP 0 1) 1 T 8 d751_l8 = true := checkDesubChildren_cons_of d752_ok d751_tl_ok
private def d753 : DesubTree := (DG 3 0)
private theorem d753_ok : checkDesubTree certSigmaS10Tbl st_3271 ((A0.setP 0 1).setS 1 7) d753 = true := rfl
private def d751_l7 : List DesubTree := d753 :: d751_l8
private theorem d751_l7_ok : checkDesubChildren certSigmaS10Tbl st_3271 (A0.setP 0 1) 1 T 7 d751_l7 = true := checkDesubChildren_cons_of d753_ok d751_l8_ok
private def d754 : DesubTree := (DG 3 0)
private theorem d754_ok : checkDesubTree certSigmaS10Tbl st_3271 ((A0.setP 0 1).setS 1 6) d754 = true := rfl
private def d751_l6 : List DesubTree := d754 :: d751_l7
private theorem d751_l6_ok : checkDesubChildren certSigmaS10Tbl st_3271 (A0.setP 0 1) 1 T 6 d751_l6 = true := checkDesubChildren_cons_of d754_ok d751_l7_ok
private def d755 : DesubTree := (DG 3 0)
private theorem d755_ok : checkDesubTree certSigmaS10Tbl st_3271 ((A0.setP 0 1).setS 1 5) d755 = true := rfl
private def d751_l5 : List DesubTree := d755 :: d751_l6
private theorem d751_l5_ok : checkDesubChildren certSigmaS10Tbl st_3271 (A0.setP 0 1) 1 T 5 d751_l5 = true := checkDesubChildren_cons_of d755_ok d751_l6_ok
private def d756 : DesubTree := (DG 3 0)
private theorem d756_ok : checkDesubTree certSigmaS10Tbl st_3271 ((A0.setP 0 1).setS 1 4) d756 = true := rfl
private def d751_l4 : List DesubTree := d756 :: d751_l5
private theorem d751_l4_ok : checkDesubChildren certSigmaS10Tbl st_3271 (A0.setP 0 1) 1 T 4 d751_l4 = true := checkDesubChildren_cons_of d756_ok d751_l5_ok
private def d757 : DesubTree := (DG 3 0)
private theorem d757_ok : checkDesubTree certSigmaS10Tbl st_3271 ((A0.setP 0 1).setS 1 3) d757 = true := rfl
private def d751_l3 : List DesubTree := d757 :: d751_l4
private theorem d751_l3_ok : checkDesubChildren certSigmaS10Tbl st_3271 (A0.setP 0 1) 1 T 3 d751_l3 = true := checkDesubChildren_cons_of d757_ok d751_l4_ok
private def d758 : DesubTree := (DG 3 0)
private theorem d758_ok : checkDesubTree certSigmaS10Tbl st_3271 ((A0.setP 0 1).setS 1 2) d758 = true := rfl
private def d751_l2 : List DesubTree := d758 :: d751_l3
private theorem d751_l2_ok : checkDesubChildren certSigmaS10Tbl st_3271 (A0.setP 0 1) 1 T 2 d751_l2 = true := checkDesubChildren_cons_of d758_ok d751_l3_ok
private def d759 : DesubTree := (DG 3 0)
private theorem d759_ok : checkDesubTree certSigmaS10Tbl st_3271 ((A0.setP 0 1).setS 1 1) d759 = true := rfl
private def d751_l1 : List DesubTree := d759 :: d751_l2
private theorem d751_l1_ok : checkDesubChildren certSigmaS10Tbl st_3271 (A0.setP 0 1) 1 T 1 d751_l1 = true := checkDesubChildren_cons_of d759_ok d751_l2_ok
private def d760 : DesubTree := (DG 3 0)
private theorem d760_ok : checkDesubTree certSigmaS10Tbl st_3271 ((A0.setP 0 1).setS 1 0) d760 = true := rfl
private def d751_l0 : List DesubTree := d760 :: d751_l1
private theorem d751_l0_ok : checkDesubChildren certSigmaS10Tbl st_3271 (A0.setP 0 1) 1 T 0 d751_l0 = true := checkDesubChildren_cons_of d760_ok d751_l1_ok
private def d751 : DesubTree := BS 1 d751_l0
private theorem d751_ok : checkDesubTree certSigmaS10Tbl st_3271 (A0.setP 0 1) d751 = true := checkDesubTree_branchS_of rfl d751_l0_ok
private def d750_l1 : List DesubTree := d751 :: d750_tl
private theorem d750_l1_ok : checkDesubChildren certSigmaS10Tbl st_3271 A0 0 F 1 d750_l1 = true := checkDesubChildren_cons_of d751_ok d750_tl_ok
private def d761 : DesubTree := (DR 0)
private theorem d761_ok : checkDesubTree certSigmaS10Tbl st_3271 (A0.setP 0 0) d761 = true := rfl
private def d750_l0 : List DesubTree := d761 :: d750_l1
private theorem d750_l0_ok : checkDesubChildren certSigmaS10Tbl st_3271 A0 0 F 0 d750_l0 = true := checkDesubChildren_cons_of d761_ok d750_l1_ok
private def d750 : DesubTree := BP 0 d750_l0
private theorem d750_ok : checkDesubTree certSigmaS10Tbl st_3271 A0 d750 = true := checkDesubTree_branchP_of rfl d750_l0_ok
private theorem st_3271_ok : ∃ st mv, certSigmaS10Tbl.get 3271 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3271) (mv := MD d750) rfl (checkSigmaMove_desub_of rfl d750_ok)

private def sl4 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2347 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 3272 sl4 = true := rfl

private def st_3273 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d762_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d762_tl_ok : checkDesubChildren certSigmaS10Tbl st_3273 A0 0 F 2 d762_tl = true := rfl
private def d763_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3678 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3680 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d763_tl_ok : checkDesubChildren certSigmaS10Tbl st_3273 (A0.setP 0 1) 1 T 9 d763_tl = true := rfl
private def d764 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3677 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3679 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d764_ok : checkDesubTree certSigmaS10Tbl st_3273 ((A0.setP 0 1).setS 1 8) d764 = true := rfl
private def d763_l8 : List DesubTree := d764 :: d763_tl
private theorem d763_l8_ok : checkDesubChildren certSigmaS10Tbl st_3273 (A0.setP 0 1) 1 T 8 d763_l8 = true := checkDesubChildren_cons_of d764_ok d763_tl_ok
private def d765 : DesubTree := (DG 3 0)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl st_3273 ((A0.setP 0 1).setS 1 7) d765 = true := rfl
private def d763_l7 : List DesubTree := d765 :: d763_l8
private theorem d763_l7_ok : checkDesubChildren certSigmaS10Tbl st_3273 (A0.setP 0 1) 1 T 7 d763_l7 = true := checkDesubChildren_cons_of d765_ok d763_l8_ok
private def d766 : DesubTree := (DG 3 0)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl st_3273 ((A0.setP 0 1).setS 1 6) d766 = true := rfl
private def d763_l6 : List DesubTree := d766 :: d763_l7
private theorem d763_l6_ok : checkDesubChildren certSigmaS10Tbl st_3273 (A0.setP 0 1) 1 T 6 d763_l6 = true := checkDesubChildren_cons_of d766_ok d763_l7_ok
private def d767 : DesubTree := (DG 3 0)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl st_3273 ((A0.setP 0 1).setS 1 5) d767 = true := rfl
private def d763_l5 : List DesubTree := d767 :: d763_l6
private theorem d763_l5_ok : checkDesubChildren certSigmaS10Tbl st_3273 (A0.setP 0 1) 1 T 5 d763_l5 = true := checkDesubChildren_cons_of d767_ok d763_l6_ok
private def d768 : DesubTree := (DG 3 0)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl st_3273 ((A0.setP 0 1).setS 1 4) d768 = true := rfl
private def d763_l4 : List DesubTree := d768 :: d763_l5
private theorem d763_l4_ok : checkDesubChildren certSigmaS10Tbl st_3273 (A0.setP 0 1) 1 T 4 d763_l4 = true := checkDesubChildren_cons_of d768_ok d763_l5_ok
private def d769 : DesubTree := (DG 3 0)
private theorem d769_ok : checkDesubTree certSigmaS10Tbl st_3273 ((A0.setP 0 1).setS 1 3) d769 = true := rfl
private def d763_l3 : List DesubTree := d769 :: d763_l4
private theorem d763_l3_ok : checkDesubChildren certSigmaS10Tbl st_3273 (A0.setP 0 1) 1 T 3 d763_l3 = true := checkDesubChildren_cons_of d769_ok d763_l4_ok
private def d770 : DesubTree := (DG 3 0)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl st_3273 ((A0.setP 0 1).setS 1 2) d770 = true := rfl
private def d763_l2 : List DesubTree := d770 :: d763_l3
private theorem d763_l2_ok : checkDesubChildren certSigmaS10Tbl st_3273 (A0.setP 0 1) 1 T 2 d763_l2 = true := checkDesubChildren_cons_of d770_ok d763_l3_ok
private def d771 : DesubTree := (DG 3 0)
private theorem d771_ok : checkDesubTree certSigmaS10Tbl st_3273 ((A0.setP 0 1).setS 1 1) d771 = true := rfl
private def d763_l1 : List DesubTree := d771 :: d763_l2
private theorem d763_l1_ok : checkDesubChildren certSigmaS10Tbl st_3273 (A0.setP 0 1) 1 T 1 d763_l1 = true := checkDesubChildren_cons_of d771_ok d763_l2_ok
private def d772 : DesubTree := (DG 3 0)
private theorem d772_ok : checkDesubTree certSigmaS10Tbl st_3273 ((A0.setP 0 1).setS 1 0) d772 = true := rfl
private def d763_l0 : List DesubTree := d772 :: d763_l1
private theorem d763_l0_ok : checkDesubChildren certSigmaS10Tbl st_3273 (A0.setP 0 1) 1 T 0 d763_l0 = true := checkDesubChildren_cons_of d772_ok d763_l1_ok
private def d763 : DesubTree := BS 1 d763_l0
private theorem d763_ok : checkDesubTree certSigmaS10Tbl st_3273 (A0.setP 0 1) d763 = true := checkDesubTree_branchS_of rfl d763_l0_ok
private def d762_l1 : List DesubTree := d763 :: d762_tl
private theorem d762_l1_ok : checkDesubChildren certSigmaS10Tbl st_3273 A0 0 F 1 d762_l1 = true := checkDesubChildren_cons_of d763_ok d762_tl_ok
private def d773 : DesubTree := (DR 0)
private theorem d773_ok : checkDesubTree certSigmaS10Tbl st_3273 (A0.setP 0 0) d773 = true := rfl
private def d762_l0 : List DesubTree := d773 :: d762_l1
private theorem d762_l0_ok : checkDesubChildren certSigmaS10Tbl st_3273 A0 0 F 0 d762_l0 = true := checkDesubChildren_cons_of d773_ok d762_l1_ok
private def d762 : DesubTree := BP 0 d762_l0
private theorem d762_ok : checkDesubTree certSigmaS10Tbl st_3273 A0 d762 = true := checkDesubTree_branchP_of rfl d762_l0_ok
private theorem st_3273_ok : ∃ st mv, certSigmaS10Tbl.get 3273 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3273) (mv := MD d762) rfl (checkSigmaMove_desub_of rfl d762_ok)

private def sl5 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3681 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3682 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 3274 sl5 = true := rfl

private def st_3275 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F]] [] [F])] 7)
private def d774_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d774_tl_ok : checkDesubChildren certSigmaS10Tbl st_3275 A0 0 T 7 d774_tl = true := rfl
private def d775_tl : List DesubTree := [(DG 2 1)]
private theorem d775_tl_ok : checkDesubChildren certSigmaS10Tbl st_3275 (A0.setS 0 6) 1 F 8 d775_tl = true := rfl
private def d776_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 805 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d776_tl_ok : checkDesubChildren certSigmaS10Tbl st_3275 ((A0.setS 0 6).setP 1 7) 2 T 0 d776_tl = true := rfl
private def d776 : DesubTree := BS 2 d776_tl
private theorem d776_ok : checkDesubTree certSigmaS10Tbl st_3275 ((A0.setS 0 6).setP 1 7) d776 = true := checkDesubTree_branchS_of rfl d776_tl_ok
private def d775_l7 : List DesubTree := d776 :: d775_tl
private theorem d775_l7_ok : checkDesubChildren certSigmaS10Tbl st_3275 (A0.setS 0 6) 1 F 7 d775_l7 = true := checkDesubChildren_cons_of d776_ok d775_tl_ok
private def d777 : DesubTree := (DG 2 1)
private theorem d777_ok : checkDesubTree certSigmaS10Tbl st_3275 ((A0.setS 0 6).setP 1 6) d777 = true := rfl
private def d775_l6 : List DesubTree := d777 :: d775_l7
private theorem d775_l6_ok : checkDesubChildren certSigmaS10Tbl st_3275 (A0.setS 0 6) 1 F 6 d775_l6 = true := checkDesubChildren_cons_of d777_ok d775_l7_ok
private def d778 : DesubTree := (DG 2 1)
private theorem d778_ok : checkDesubTree certSigmaS10Tbl st_3275 ((A0.setS 0 6).setP 1 5) d778 = true := rfl
private def d775_l5 : List DesubTree := d778 :: d775_l6
private theorem d775_l5_ok : checkDesubChildren certSigmaS10Tbl st_3275 (A0.setS 0 6) 1 F 5 d775_l5 = true := checkDesubChildren_cons_of d778_ok d775_l6_ok
private def d779 : DesubTree := (DG 2 1)
private theorem d779_ok : checkDesubTree certSigmaS10Tbl st_3275 ((A0.setS 0 6).setP 1 4) d779 = true := rfl
private def d775_l4 : List DesubTree := d779 :: d775_l5
private theorem d775_l4_ok : checkDesubChildren certSigmaS10Tbl st_3275 (A0.setS 0 6) 1 F 4 d775_l4 = true := checkDesubChildren_cons_of d779_ok d775_l5_ok
private def d780 : DesubTree := (DG 2 1)
private theorem d780_ok : checkDesubTree certSigmaS10Tbl st_3275 ((A0.setS 0 6).setP 1 3) d780 = true := rfl
private def d775_l3 : List DesubTree := d780 :: d775_l4
private theorem d775_l3_ok : checkDesubChildren certSigmaS10Tbl st_3275 (A0.setS 0 6) 1 F 3 d775_l3 = true := checkDesubChildren_cons_of d780_ok d775_l4_ok
private def d781 : DesubTree := (DG 2 1)
private theorem d781_ok : checkDesubTree certSigmaS10Tbl st_3275 ((A0.setS 0 6).setP 1 2) d781 = true := rfl
private def d775_l2 : List DesubTree := d781 :: d775_l3
private theorem d775_l2_ok : checkDesubChildren certSigmaS10Tbl st_3275 (A0.setS 0 6) 1 F 2 d775_l2 = true := checkDesubChildren_cons_of d781_ok d775_l3_ok
private def d782 : DesubTree := (DG 2 1)
private theorem d782_ok : checkDesubTree certSigmaS10Tbl st_3275 ((A0.setS 0 6).setP 1 1) d782 = true := rfl
private def d775_l1 : List DesubTree := d782 :: d775_l2
private theorem d775_l1_ok : checkDesubChildren certSigmaS10Tbl st_3275 (A0.setS 0 6) 1 F 1 d775_l1 = true := checkDesubChildren_cons_of d782_ok d775_l2_ok
private def d783 : DesubTree := (DG 2 1)
private theorem d783_ok : checkDesubTree certSigmaS10Tbl st_3275 ((A0.setS 0 6).setP 1 0) d783 = true := rfl
private def d775_l0 : List DesubTree := d783 :: d775_l1
private theorem d775_l0_ok : checkDesubChildren certSigmaS10Tbl st_3275 (A0.setS 0 6) 1 F 0 d775_l0 = true := checkDesubChildren_cons_of d783_ok d775_l1_ok
private def d775 : DesubTree := BP 1 d775_l0
private theorem d775_ok : checkDesubTree certSigmaS10Tbl st_3275 (A0.setS 0 6) d775 = true := checkDesubTree_branchP_of rfl d775_l0_ok
private def d774_l6 : List DesubTree := d775 :: d774_tl
private theorem d774_l6_ok : checkDesubChildren certSigmaS10Tbl st_3275 A0 0 T 6 d774_l6 = true := checkDesubChildren_cons_of d775_ok d774_tl_ok
private def d784 : DesubTree := (DL 0)
private theorem d784_ok : checkDesubTree certSigmaS10Tbl st_3275 (A0.setS 0 5) d784 = true := rfl
private def d774_l5 : List DesubTree := d784 :: d774_l6
private theorem d774_l5_ok : checkDesubChildren certSigmaS10Tbl st_3275 A0 0 T 5 d774_l5 = true := checkDesubChildren_cons_of d784_ok d774_l6_ok
private def d785 : DesubTree := (DL 0)
private theorem d785_ok : checkDesubTree certSigmaS10Tbl st_3275 (A0.setS 0 4) d785 = true := rfl
private def d774_l4 : List DesubTree := d785 :: d774_l5
private theorem d774_l4_ok : checkDesubChildren certSigmaS10Tbl st_3275 A0 0 T 4 d774_l4 = true := checkDesubChildren_cons_of d785_ok d774_l5_ok
private def d786 : DesubTree := (DL 0)
private theorem d786_ok : checkDesubTree certSigmaS10Tbl st_3275 (A0.setS 0 3) d786 = true := rfl
private def d774_l3 : List DesubTree := d786 :: d774_l4
private theorem d774_l3_ok : checkDesubChildren certSigmaS10Tbl st_3275 A0 0 T 3 d774_l3 = true := checkDesubChildren_cons_of d786_ok d774_l4_ok
private def d787 : DesubTree := (DL 0)
private theorem d787_ok : checkDesubTree certSigmaS10Tbl st_3275 (A0.setS 0 2) d787 = true := rfl
private def d774_l2 : List DesubTree := d787 :: d774_l3
private theorem d774_l2_ok : checkDesubChildren certSigmaS10Tbl st_3275 A0 0 T 2 d774_l2 = true := checkDesubChildren_cons_of d787_ok d774_l3_ok
private def d788 : DesubTree := (DL 0)
private theorem d788_ok : checkDesubTree certSigmaS10Tbl st_3275 (A0.setS 0 1) d788 = true := rfl
private def d774_l1 : List DesubTree := d788 :: d774_l2
private theorem d774_l1_ok : checkDesubChildren certSigmaS10Tbl st_3275 A0 0 T 1 d774_l1 = true := checkDesubChildren_cons_of d788_ok d774_l2_ok
private def d789 : DesubTree := (DL 0)
private theorem d789_ok : checkDesubTree certSigmaS10Tbl st_3275 (A0.setS 0 0) d789 = true := rfl
private def d774_l0 : List DesubTree := d789 :: d774_l1
private theorem d774_l0_ok : checkDesubChildren certSigmaS10Tbl st_3275 A0 0 T 0 d774_l0 = true := checkDesubChildren_cons_of d789_ok d774_l1_ok
private def d774 : DesubTree := BS 0 d774_l0
private theorem d774_ok : checkDesubTree certSigmaS10Tbl st_3275 A0 d774 = true := checkDesubTree_branchS_of rfl d774_l0_ok
private theorem st_3275_ok : ∃ st mv, certSigmaS10Tbl.get 3275 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3275) (mv := MD d774) rfl (checkSigmaMove_desub_of rfl d774_ok)

private def st_3276 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] [F])] 3)
private def d790_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3792 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d790_tl_ok : checkDesubChildren certSigmaS10Tbl st_3276 A0 0 T 0 d790_tl = true := rfl
private def d790 : DesubTree := BS 0 d790_tl
private theorem d790_ok : checkDesubTree certSigmaS10Tbl st_3276 A0 d790 = true := checkDesubTree_branchS_of rfl d790_tl_ok
private theorem st_3276_ok : ∃ st mv, certSigmaS10Tbl.get 3276 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3276) (mv := MD d790) rfl (checkSigmaMove_desub_of rfl d790_ok)

private def st_3277 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 7)
private def d791_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d791_tl_ok : checkDesubChildren certSigmaS10Tbl st_3277 A0 0 T 7 d791_tl = true := rfl
private def d792_tl : List DesubTree := [(DG 2 1)]
private theorem d792_tl_ok : checkDesubChildren certSigmaS10Tbl st_3277 (A0.setS 0 6) 1 F 8 d792_tl = true := rfl
private def d793_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 1219 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d793_tl_ok : checkDesubChildren certSigmaS10Tbl st_3277 ((A0.setS 0 6).setP 1 7) 2 T 0 d793_tl = true := rfl
private def d793 : DesubTree := BS 2 d793_tl
private theorem d793_ok : checkDesubTree certSigmaS10Tbl st_3277 ((A0.setS 0 6).setP 1 7) d793 = true := checkDesubTree_branchS_of rfl d793_tl_ok
private def d792_l7 : List DesubTree := d793 :: d792_tl
private theorem d792_l7_ok : checkDesubChildren certSigmaS10Tbl st_3277 (A0.setS 0 6) 1 F 7 d792_l7 = true := checkDesubChildren_cons_of d793_ok d792_tl_ok
private def d794 : DesubTree := (DG 2 1)
private theorem d794_ok : checkDesubTree certSigmaS10Tbl st_3277 ((A0.setS 0 6).setP 1 6) d794 = true := rfl
private def d792_l6 : List DesubTree := d794 :: d792_l7
private theorem d792_l6_ok : checkDesubChildren certSigmaS10Tbl st_3277 (A0.setS 0 6) 1 F 6 d792_l6 = true := checkDesubChildren_cons_of d794_ok d792_l7_ok
private def d795 : DesubTree := (DG 2 1)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl st_3277 ((A0.setS 0 6).setP 1 5) d795 = true := rfl
private def d792_l5 : List DesubTree := d795 :: d792_l6
private theorem d792_l5_ok : checkDesubChildren certSigmaS10Tbl st_3277 (A0.setS 0 6) 1 F 5 d792_l5 = true := checkDesubChildren_cons_of d795_ok d792_l6_ok
private def d796 : DesubTree := (DG 2 1)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl st_3277 ((A0.setS 0 6).setP 1 4) d796 = true := rfl
private def d792_l4 : List DesubTree := d796 :: d792_l5
private theorem d792_l4_ok : checkDesubChildren certSigmaS10Tbl st_3277 (A0.setS 0 6) 1 F 4 d792_l4 = true := checkDesubChildren_cons_of d796_ok d792_l5_ok
private def d797 : DesubTree := (DG 2 1)
private theorem d797_ok : checkDesubTree certSigmaS10Tbl st_3277 ((A0.setS 0 6).setP 1 3) d797 = true := rfl
private def d792_l3 : List DesubTree := d797 :: d792_l4
private theorem d792_l3_ok : checkDesubChildren certSigmaS10Tbl st_3277 (A0.setS 0 6) 1 F 3 d792_l3 = true := checkDesubChildren_cons_of d797_ok d792_l4_ok
private def d798 : DesubTree := (DG 2 1)
private theorem d798_ok : checkDesubTree certSigmaS10Tbl st_3277 ((A0.setS 0 6).setP 1 2) d798 = true := rfl
private def d792_l2 : List DesubTree := d798 :: d792_l3
private theorem d792_l2_ok : checkDesubChildren certSigmaS10Tbl st_3277 (A0.setS 0 6) 1 F 2 d792_l2 = true := checkDesubChildren_cons_of d798_ok d792_l3_ok
private def d799 : DesubTree := (DG 2 1)
private theorem d799_ok : checkDesubTree certSigmaS10Tbl st_3277 ((A0.setS 0 6).setP 1 1) d799 = true := rfl
private def d792_l1 : List DesubTree := d799 :: d792_l2
private theorem d792_l1_ok : checkDesubChildren certSigmaS10Tbl st_3277 (A0.setS 0 6) 1 F 1 d792_l1 = true := checkDesubChildren_cons_of d799_ok d792_l2_ok
private def d800 : DesubTree := (DG 2 1)
private theorem d800_ok : checkDesubTree certSigmaS10Tbl st_3277 ((A0.setS 0 6).setP 1 0) d800 = true := rfl
private def d792_l0 : List DesubTree := d800 :: d792_l1
private theorem d792_l0_ok : checkDesubChildren certSigmaS10Tbl st_3277 (A0.setS 0 6) 1 F 0 d792_l0 = true := checkDesubChildren_cons_of d800_ok d792_l1_ok
private def d792 : DesubTree := BP 1 d792_l0
private theorem d792_ok : checkDesubTree certSigmaS10Tbl st_3277 (A0.setS 0 6) d792 = true := checkDesubTree_branchP_of rfl d792_l0_ok
private def d791_l6 : List DesubTree := d792 :: d791_tl
private theorem d791_l6_ok : checkDesubChildren certSigmaS10Tbl st_3277 A0 0 T 6 d791_l6 = true := checkDesubChildren_cons_of d792_ok d791_tl_ok
private def d801 : DesubTree := (DL 0)
private theorem d801_ok : checkDesubTree certSigmaS10Tbl st_3277 (A0.setS 0 5) d801 = true := rfl
private def d791_l5 : List DesubTree := d801 :: d791_l6
private theorem d791_l5_ok : checkDesubChildren certSigmaS10Tbl st_3277 A0 0 T 5 d791_l5 = true := checkDesubChildren_cons_of d801_ok d791_l6_ok
private def d802 : DesubTree := (DL 0)
private theorem d802_ok : checkDesubTree certSigmaS10Tbl st_3277 (A0.setS 0 4) d802 = true := rfl
private def d791_l4 : List DesubTree := d802 :: d791_l5
private theorem d791_l4_ok : checkDesubChildren certSigmaS10Tbl st_3277 A0 0 T 4 d791_l4 = true := checkDesubChildren_cons_of d802_ok d791_l5_ok
private def d803 : DesubTree := (DL 0)
private theorem d803_ok : checkDesubTree certSigmaS10Tbl st_3277 (A0.setS 0 3) d803 = true := rfl
private def d791_l3 : List DesubTree := d803 :: d791_l4
private theorem d791_l3_ok : checkDesubChildren certSigmaS10Tbl st_3277 A0 0 T 3 d791_l3 = true := checkDesubChildren_cons_of d803_ok d791_l4_ok
private def d804 : DesubTree := (DL 0)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl st_3277 (A0.setS 0 2) d804 = true := rfl
private def d791_l2 : List DesubTree := d804 :: d791_l3
private theorem d791_l2_ok : checkDesubChildren certSigmaS10Tbl st_3277 A0 0 T 2 d791_l2 = true := checkDesubChildren_cons_of d804_ok d791_l3_ok
private def d805 : DesubTree := (DL 0)
private theorem d805_ok : checkDesubTree certSigmaS10Tbl st_3277 (A0.setS 0 1) d805 = true := rfl
private def d791_l1 : List DesubTree := d805 :: d791_l2
private theorem d791_l1_ok : checkDesubChildren certSigmaS10Tbl st_3277 A0 0 T 1 d791_l1 = true := checkDesubChildren_cons_of d805_ok d791_l2_ok
private def d806 : DesubTree := (DL 0)
private theorem d806_ok : checkDesubTree certSigmaS10Tbl st_3277 (A0.setS 0 0) d806 = true := rfl
private def d791_l0 : List DesubTree := d806 :: d791_l1
private theorem d791_l0_ok : checkDesubChildren certSigmaS10Tbl st_3277 A0 0 T 0 d791_l0 = true := checkDesubChildren_cons_of d806_ok d791_l1_ok
private def d791 : DesubTree := BS 0 d791_l0
private theorem d791_ok : checkDesubTree certSigmaS10Tbl st_3277 A0 d791 = true := checkDesubTree_branchS_of rfl d791_l0_ok
private theorem st_3277_ok : ∃ st mv, certSigmaS10Tbl.get 3277 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3277) (mv := MD d791) rfl (checkSigmaMove_desub_of rfl d791_ok)

private def st_3278 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F]] [] [F])] 7)
private def d807_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d807_tl_ok : checkDesubChildren certSigmaS10Tbl st_3278 A0 0 F 2 d807_tl = true := rfl
private def d808_tl : List DesubTree := []
private theorem d808_tl_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 11 d808_tl = true := rfl
private def d809_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d809_tl_ok : checkDesubChildren certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 10) 2 F 2 d809_tl = true := rfl
private def d810_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 742 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d810_tl_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d810_tl = true := rfl
private def d811 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 738 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d811_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d811 = true := rfl
private def d810_l8 : List DesubTree := d811 :: d810_tl
private theorem d810_l8_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d810_l8 = true := checkDesubChildren_cons_of d811_ok d810_tl_ok
private def d812 : DesubTree := (DL 0)
private theorem d812_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d812 = true := rfl
private def d810_l7 : List DesubTree := d812 :: d810_l8
private theorem d810_l7_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d810_l7 = true := checkDesubChildren_cons_of d812_ok d810_l8_ok
private def d813 : DesubTree := (DL 0)
private theorem d813_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d813 = true := rfl
private def d810_l6 : List DesubTree := d813 :: d810_l7
private theorem d810_l6_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d810_l6 = true := checkDesubChildren_cons_of d813_ok d810_l7_ok
private def d814 : DesubTree := (DL 0)
private theorem d814_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d814 = true := rfl
private def d810_l5 : List DesubTree := d814 :: d810_l6
private theorem d810_l5_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d810_l5 = true := checkDesubChildren_cons_of d814_ok d810_l6_ok
private def d815 : DesubTree := (DL 0)
private theorem d815_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d815 = true := rfl
private def d810_l4 : List DesubTree := d815 :: d810_l5
private theorem d810_l4_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d810_l4 = true := checkDesubChildren_cons_of d815_ok d810_l5_ok
private def d816 : DesubTree := (DL 0)
private theorem d816_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d816 = true := rfl
private def d810_l3 : List DesubTree := d816 :: d810_l4
private theorem d810_l3_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d810_l3 = true := checkDesubChildren_cons_of d816_ok d810_l4_ok
private def d817 : DesubTree := (DL 0)
private theorem d817_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d817 = true := rfl
private def d810_l2 : List DesubTree := d817 :: d810_l3
private theorem d810_l2_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d810_l2 = true := checkDesubChildren_cons_of d817_ok d810_l3_ok
private def d818 : DesubTree := (DL 0)
private theorem d818_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d818 = true := rfl
private def d810_l1 : List DesubTree := d818 :: d810_l2
private theorem d810_l1_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d810_l1 = true := checkDesubChildren_cons_of d818_ok d810_l2_ok
private def d819 : DesubTree := (DL 0)
private theorem d819_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d819 = true := rfl
private def d810_l0 : List DesubTree := d819 :: d810_l1
private theorem d810_l0_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d810_l0 = true := checkDesubChildren_cons_of d819_ok d810_l1_ok
private def d810 : DesubTree := BS 0 d810_l0
private theorem d810_ok : checkDesubTree certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 1) d810 = true := checkDesubTree_branchS_of rfl d810_l0_ok
private def d809_l1 : List DesubTree := d810 :: d809_tl
private theorem d809_l1_ok : checkDesubChildren certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 10) 2 F 1 d809_l1 = true := checkDesubChildren_cons_of d810_ok d809_tl_ok
private def d820 : DesubTree := (DG 6 1)
private theorem d820_ok : checkDesubTree certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 10).setP 2 0) d820 = true := rfl
private def d809_l0 : List DesubTree := d820 :: d809_l1
private theorem d809_l0_ok : checkDesubChildren certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 10) 2 F 0 d809_l0 = true := checkDesubChildren_cons_of d820_ok d809_l1_ok
private def d809 : DesubTree := BP 2 d809_l0
private theorem d809_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 10) d809 = true := checkDesubTree_branchP_of rfl d809_l0_ok
private def d808_l10 : List DesubTree := d809 :: d808_tl
private theorem d808_l10_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 10 d808_l10 = true := checkDesubChildren_cons_of d809_ok d808_tl_ok
private def d821 : DesubTree := (DG 2 0)
private theorem d821_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 9) d821 = true := rfl
private def d808_l9 : List DesubTree := d821 :: d808_l10
private theorem d808_l9_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 9 d808_l9 = true := checkDesubChildren_cons_of d821_ok d808_l10_ok
private def d822_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d822_tl_ok : checkDesubChildren certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 8) 2 F 2 d822_tl = true := rfl
private def d823_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 741 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 743 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d823_tl_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d823_tl = true := rfl
private def d824 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d824_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d824 = true := rfl
private def d823_l8 : List DesubTree := d824 :: d823_tl
private theorem d823_l8_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d823_l8 = true := checkDesubChildren_cons_of d824_ok d823_tl_ok
private def d825 : DesubTree := (DL 0)
private theorem d825_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d825 = true := rfl
private def d823_l7 : List DesubTree := d825 :: d823_l8
private theorem d823_l7_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d823_l7 = true := checkDesubChildren_cons_of d825_ok d823_l8_ok
private def d826 : DesubTree := (DL 0)
private theorem d826_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d826 = true := rfl
private def d823_l6 : List DesubTree := d826 :: d823_l7
private theorem d823_l6_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d823_l6 = true := checkDesubChildren_cons_of d826_ok d823_l7_ok
private def d827 : DesubTree := (DL 0)
private theorem d827_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d827 = true := rfl
private def d823_l5 : List DesubTree := d827 :: d823_l6
private theorem d823_l5_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d823_l5 = true := checkDesubChildren_cons_of d827_ok d823_l6_ok
private def d828 : DesubTree := (DL 0)
private theorem d828_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d828 = true := rfl
private def d823_l4 : List DesubTree := d828 :: d823_l5
private theorem d823_l4_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d823_l4 = true := checkDesubChildren_cons_of d828_ok d823_l5_ok
private def d829 : DesubTree := (DL 0)
private theorem d829_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d829 = true := rfl
private def d823_l3 : List DesubTree := d829 :: d823_l4
private theorem d823_l3_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d823_l3 = true := checkDesubChildren_cons_of d829_ok d823_l4_ok
private def d830 : DesubTree := (DL 0)
private theorem d830_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d830 = true := rfl
private def d823_l2 : List DesubTree := d830 :: d823_l3
private theorem d823_l2_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d823_l2 = true := checkDesubChildren_cons_of d830_ok d823_l3_ok
private def d831 : DesubTree := (DL 0)
private theorem d831_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d831 = true := rfl
private def d823_l1 : List DesubTree := d831 :: d823_l2
private theorem d823_l1_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d823_l1 = true := checkDesubChildren_cons_of d831_ok d823_l2_ok
private def d832 : DesubTree := (DL 0)
private theorem d832_ok : checkDesubTree certSigmaS10Tbl st_3278 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d832 = true := rfl
private def d823_l0 : List DesubTree := d832 :: d823_l1
private theorem d823_l0_ok : checkDesubChildren certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d823_l0 = true := checkDesubChildren_cons_of d832_ok d823_l1_ok
private def d823 : DesubTree := BS 0 d823_l0
private theorem d823_ok : checkDesubTree certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 1) d823 = true := checkDesubTree_branchS_of rfl d823_l0_ok
private def d822_l1 : List DesubTree := d823 :: d822_tl
private theorem d822_l1_ok : checkDesubChildren certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 8) 2 F 1 d822_l1 = true := checkDesubChildren_cons_of d823_ok d822_tl_ok
private def d833 : DesubTree := (DG 6 1)
private theorem d833_ok : checkDesubTree certSigmaS10Tbl st_3278 (((A0.setP 0 1).setS 1 8).setP 2 0) d833 = true := rfl
private def d822_l0 : List DesubTree := d833 :: d822_l1
private theorem d822_l0_ok : checkDesubChildren certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 8) 2 F 0 d822_l0 = true := checkDesubChildren_cons_of d833_ok d822_l1_ok
private def d822 : DesubTree := BP 2 d822_l0
private theorem d822_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 8) d822 = true := checkDesubTree_branchP_of rfl d822_l0_ok
private def d808_l8 : List DesubTree := d822 :: d808_l9
private theorem d808_l8_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 8 d808_l8 = true := checkDesubChildren_cons_of d822_ok d808_l9_ok
private def d834 : DesubTree := (DG 2 0)
private theorem d834_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 7) d834 = true := rfl
private def d808_l7 : List DesubTree := d834 :: d808_l8
private theorem d808_l7_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 7 d808_l7 = true := checkDesubChildren_cons_of d834_ok d808_l8_ok
private def d835 : DesubTree := (DG 2 0)
private theorem d835_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 6) d835 = true := rfl
private def d808_l6 : List DesubTree := d835 :: d808_l7
private theorem d808_l6_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 6 d808_l6 = true := checkDesubChildren_cons_of d835_ok d808_l7_ok
private def d836 : DesubTree := (DG 2 0)
private theorem d836_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 5) d836 = true := rfl
private def d808_l5 : List DesubTree := d836 :: d808_l6
private theorem d808_l5_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 5 d808_l5 = true := checkDesubChildren_cons_of d836_ok d808_l6_ok
private def d837 : DesubTree := (DG 2 0)
private theorem d837_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 4) d837 = true := rfl
private def d808_l4 : List DesubTree := d837 :: d808_l5
private theorem d808_l4_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 4 d808_l4 = true := checkDesubChildren_cons_of d837_ok d808_l5_ok
private def d838 : DesubTree := (DG 2 0)
private theorem d838_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 3) d838 = true := rfl
private def d808_l3 : List DesubTree := d838 :: d808_l4
private theorem d808_l3_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 3 d808_l3 = true := checkDesubChildren_cons_of d838_ok d808_l4_ok
private def d839 : DesubTree := (DG 2 0)
private theorem d839_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 2) d839 = true := rfl
private def d808_l2 : List DesubTree := d839 :: d808_l3
private theorem d808_l2_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 2 d808_l2 = true := checkDesubChildren_cons_of d839_ok d808_l3_ok
private def d840 : DesubTree := (DG 2 0)
private theorem d840_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 1) d840 = true := rfl
private def d808_l1 : List DesubTree := d840 :: d808_l2
private theorem d808_l1_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 1 d808_l1 = true := checkDesubChildren_cons_of d840_ok d808_l2_ok
private def d841 : DesubTree := (DG 2 0)
private theorem d841_ok : checkDesubTree certSigmaS10Tbl st_3278 ((A0.setP 0 1).setS 1 0) d841 = true := rfl
private def d808_l0 : List DesubTree := d841 :: d808_l1
private theorem d808_l0_ok : checkDesubChildren certSigmaS10Tbl st_3278 (A0.setP 0 1) 1 T 0 d808_l0 = true := checkDesubChildren_cons_of d841_ok d808_l1_ok
private def d808 : DesubTree := BS 1 d808_l0
private theorem d808_ok : checkDesubTree certSigmaS10Tbl st_3278 (A0.setP 0 1) d808 = true := checkDesubTree_branchS_of rfl d808_l0_ok
private def d807_l1 : List DesubTree := d808 :: d807_tl
private theorem d807_l1_ok : checkDesubChildren certSigmaS10Tbl st_3278 A0 0 F 1 d807_l1 = true := checkDesubChildren_cons_of d808_ok d807_tl_ok
private def d842 : DesubTree := (DR 0)
private theorem d842_ok : checkDesubTree certSigmaS10Tbl st_3278 (A0.setP 0 0) d842 = true := rfl
private def d807_l0 : List DesubTree := d842 :: d807_l1
private theorem d807_l0_ok : checkDesubChildren certSigmaS10Tbl st_3278 A0 0 F 0 d807_l0 = true := checkDesubChildren_cons_of d842_ok d807_l1_ok
private def d807 : DesubTree := BP 0 d807_l0
private theorem d807_ok : checkDesubTree certSigmaS10Tbl st_3278 A0 d807 = true := checkDesubTree_branchP_of rfl d807_l0_ok
private theorem st_3278_ok : ∃ st mv, certSigmaS10Tbl.get 3278 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3278) (mv := MD d807) rfl (checkSigmaMove_desub_of rfl d807_ok)

private def st_3279 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d843_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d843_tl_ok : checkDesubChildren certSigmaS10Tbl st_3279 A0 0 F 2 d843_tl = true := rfl
private def d844_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 748 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d844_tl_ok : checkDesubChildren certSigmaS10Tbl st_3279 (A0.setP 0 1) 1 T 9 d844_tl = true := rfl
private def d845 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 747 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d845_ok : checkDesubTree certSigmaS10Tbl st_3279 ((A0.setP 0 1).setS 1 8) d845 = true := rfl
private def d844_l8 : List DesubTree := d845 :: d844_tl
private theorem d844_l8_ok : checkDesubChildren certSigmaS10Tbl st_3279 (A0.setP 0 1) 1 T 8 d844_l8 = true := checkDesubChildren_cons_of d845_ok d844_tl_ok
private def d846 : DesubTree := (DG 3 0)
private theorem d846_ok : checkDesubTree certSigmaS10Tbl st_3279 ((A0.setP 0 1).setS 1 7) d846 = true := rfl
private def d844_l7 : List DesubTree := d846 :: d844_l8
private theorem d844_l7_ok : checkDesubChildren certSigmaS10Tbl st_3279 (A0.setP 0 1) 1 T 7 d844_l7 = true := checkDesubChildren_cons_of d846_ok d844_l8_ok
private def d847 : DesubTree := (DG 3 0)
private theorem d847_ok : checkDesubTree certSigmaS10Tbl st_3279 ((A0.setP 0 1).setS 1 6) d847 = true := rfl
private def d844_l6 : List DesubTree := d847 :: d844_l7
private theorem d844_l6_ok : checkDesubChildren certSigmaS10Tbl st_3279 (A0.setP 0 1) 1 T 6 d844_l6 = true := checkDesubChildren_cons_of d847_ok d844_l7_ok
private def d848 : DesubTree := (DG 3 0)
private theorem d848_ok : checkDesubTree certSigmaS10Tbl st_3279 ((A0.setP 0 1).setS 1 5) d848 = true := rfl
private def d844_l5 : List DesubTree := d848 :: d844_l6
private theorem d844_l5_ok : checkDesubChildren certSigmaS10Tbl st_3279 (A0.setP 0 1) 1 T 5 d844_l5 = true := checkDesubChildren_cons_of d848_ok d844_l6_ok
private def d849 : DesubTree := (DG 3 0)
private theorem d849_ok : checkDesubTree certSigmaS10Tbl st_3279 ((A0.setP 0 1).setS 1 4) d849 = true := rfl
private def d844_l4 : List DesubTree := d849 :: d844_l5
private theorem d844_l4_ok : checkDesubChildren certSigmaS10Tbl st_3279 (A0.setP 0 1) 1 T 4 d844_l4 = true := checkDesubChildren_cons_of d849_ok d844_l5_ok
private def d850 : DesubTree := (DG 3 0)
private theorem d850_ok : checkDesubTree certSigmaS10Tbl st_3279 ((A0.setP 0 1).setS 1 3) d850 = true := rfl
private def d844_l3 : List DesubTree := d850 :: d844_l4
private theorem d844_l3_ok : checkDesubChildren certSigmaS10Tbl st_3279 (A0.setP 0 1) 1 T 3 d844_l3 = true := checkDesubChildren_cons_of d850_ok d844_l4_ok
private def d851 : DesubTree := (DG 3 0)
private theorem d851_ok : checkDesubTree certSigmaS10Tbl st_3279 ((A0.setP 0 1).setS 1 2) d851 = true := rfl
private def d844_l2 : List DesubTree := d851 :: d844_l3
private theorem d844_l2_ok : checkDesubChildren certSigmaS10Tbl st_3279 (A0.setP 0 1) 1 T 2 d844_l2 = true := checkDesubChildren_cons_of d851_ok d844_l3_ok
private def d852 : DesubTree := (DG 3 0)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl st_3279 ((A0.setP 0 1).setS 1 1) d852 = true := rfl
private def d844_l1 : List DesubTree := d852 :: d844_l2
private theorem d844_l1_ok : checkDesubChildren certSigmaS10Tbl st_3279 (A0.setP 0 1) 1 T 1 d844_l1 = true := checkDesubChildren_cons_of d852_ok d844_l2_ok
private def d853 : DesubTree := (DG 3 0)
private theorem d853_ok : checkDesubTree certSigmaS10Tbl st_3279 ((A0.setP 0 1).setS 1 0) d853 = true := rfl
private def d844_l0 : List DesubTree := d853 :: d844_l1
private theorem d844_l0_ok : checkDesubChildren certSigmaS10Tbl st_3279 (A0.setP 0 1) 1 T 0 d844_l0 = true := checkDesubChildren_cons_of d853_ok d844_l1_ok
private def d844 : DesubTree := BS 1 d844_l0
private theorem d844_ok : checkDesubTree certSigmaS10Tbl st_3279 (A0.setP 0 1) d844 = true := checkDesubTree_branchS_of rfl d844_l0_ok
private def d843_l1 : List DesubTree := d844 :: d843_tl
private theorem d843_l1_ok : checkDesubChildren certSigmaS10Tbl st_3279 A0 0 F 1 d843_l1 = true := checkDesubChildren_cons_of d844_ok d843_tl_ok
private def d854 : DesubTree := (DR 0)
private theorem d854_ok : checkDesubTree certSigmaS10Tbl st_3279 (A0.setP 0 0) d854 = true := rfl
private def d843_l0 : List DesubTree := d854 :: d843_l1
private theorem d843_l0_ok : checkDesubChildren certSigmaS10Tbl st_3279 A0 0 F 0 d843_l0 = true := checkDesubChildren_cons_of d854_ok d843_l1_ok
private def d843 : DesubTree := BP 0 d843_l0
private theorem d843_ok : checkDesubTree certSigmaS10Tbl st_3279 A0 d843 = true := checkDesubTree_branchP_of rfl d843_l0_ok
private theorem st_3279_ok : ∃ st mv, certSigmaS10Tbl.get 3279 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3279) (mv := MD d843) rfl (checkSigmaMove_desub_of rfl d843_ok)

private def st_3280 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d855_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d855_tl_ok : checkDesubChildren certSigmaS10Tbl st_3280 A0 0 F 2 d855_tl = true := rfl
private def d856_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 1428 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1431 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d856_tl_ok : checkDesubChildren certSigmaS10Tbl st_3280 (A0.setP 0 1) 1 T 9 d856_tl = true := rfl
private def d857 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3684 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d857_ok : checkDesubTree certSigmaS10Tbl st_3280 ((A0.setP 0 1).setS 1 8) d857 = true := rfl
private def d856_l8 : List DesubTree := d857 :: d856_tl
private theorem d856_l8_ok : checkDesubChildren certSigmaS10Tbl st_3280 (A0.setP 0 1) 1 T 8 d856_l8 = true := checkDesubChildren_cons_of d857_ok d856_tl_ok
private def d858 : DesubTree := (DG 3 0)
private theorem d858_ok : checkDesubTree certSigmaS10Tbl st_3280 ((A0.setP 0 1).setS 1 7) d858 = true := rfl
private def d856_l7 : List DesubTree := d858 :: d856_l8
private theorem d856_l7_ok : checkDesubChildren certSigmaS10Tbl st_3280 (A0.setP 0 1) 1 T 7 d856_l7 = true := checkDesubChildren_cons_of d858_ok d856_l8_ok
private def d859 : DesubTree := (DG 3 0)
private theorem d859_ok : checkDesubTree certSigmaS10Tbl st_3280 ((A0.setP 0 1).setS 1 6) d859 = true := rfl
private def d856_l6 : List DesubTree := d859 :: d856_l7
private theorem d856_l6_ok : checkDesubChildren certSigmaS10Tbl st_3280 (A0.setP 0 1) 1 T 6 d856_l6 = true := checkDesubChildren_cons_of d859_ok d856_l7_ok
private def d860 : DesubTree := (DG 3 0)
private theorem d860_ok : checkDesubTree certSigmaS10Tbl st_3280 ((A0.setP 0 1).setS 1 5) d860 = true := rfl
private def d856_l5 : List DesubTree := d860 :: d856_l6
private theorem d856_l5_ok : checkDesubChildren certSigmaS10Tbl st_3280 (A0.setP 0 1) 1 T 5 d856_l5 = true := checkDesubChildren_cons_of d860_ok d856_l6_ok
private def d861 : DesubTree := (DG 3 0)
private theorem d861_ok : checkDesubTree certSigmaS10Tbl st_3280 ((A0.setP 0 1).setS 1 4) d861 = true := rfl
private def d856_l4 : List DesubTree := d861 :: d856_l5
private theorem d856_l4_ok : checkDesubChildren certSigmaS10Tbl st_3280 (A0.setP 0 1) 1 T 4 d856_l4 = true := checkDesubChildren_cons_of d861_ok d856_l5_ok
private def d862 : DesubTree := (DG 3 0)
private theorem d862_ok : checkDesubTree certSigmaS10Tbl st_3280 ((A0.setP 0 1).setS 1 3) d862 = true := rfl
private def d856_l3 : List DesubTree := d862 :: d856_l4
private theorem d856_l3_ok : checkDesubChildren certSigmaS10Tbl st_3280 (A0.setP 0 1) 1 T 3 d856_l3 = true := checkDesubChildren_cons_of d862_ok d856_l4_ok
private def d863 : DesubTree := (DG 3 0)
private theorem d863_ok : checkDesubTree certSigmaS10Tbl st_3280 ((A0.setP 0 1).setS 1 2) d863 = true := rfl
private def d856_l2 : List DesubTree := d863 :: d856_l3
private theorem d856_l2_ok : checkDesubChildren certSigmaS10Tbl st_3280 (A0.setP 0 1) 1 T 2 d856_l2 = true := checkDesubChildren_cons_of d863_ok d856_l3_ok
private def d864 : DesubTree := (DG 3 0)
private theorem d864_ok : checkDesubTree certSigmaS10Tbl st_3280 ((A0.setP 0 1).setS 1 1) d864 = true := rfl
private def d856_l1 : List DesubTree := d864 :: d856_l2
private theorem d856_l1_ok : checkDesubChildren certSigmaS10Tbl st_3280 (A0.setP 0 1) 1 T 1 d856_l1 = true := checkDesubChildren_cons_of d864_ok d856_l2_ok
private def d865 : DesubTree := (DG 3 0)
private theorem d865_ok : checkDesubTree certSigmaS10Tbl st_3280 ((A0.setP 0 1).setS 1 0) d865 = true := rfl
private def d856_l0 : List DesubTree := d865 :: d856_l1
private theorem d856_l0_ok : checkDesubChildren certSigmaS10Tbl st_3280 (A0.setP 0 1) 1 T 0 d856_l0 = true := checkDesubChildren_cons_of d865_ok d856_l1_ok
private def d856 : DesubTree := BS 1 d856_l0
private theorem d856_ok : checkDesubTree certSigmaS10Tbl st_3280 (A0.setP 0 1) d856 = true := checkDesubTree_branchS_of rfl d856_l0_ok
private def d855_l1 : List DesubTree := d856 :: d855_tl
private theorem d855_l1_ok : checkDesubChildren certSigmaS10Tbl st_3280 A0 0 F 1 d855_l1 = true := checkDesubChildren_cons_of d856_ok d855_tl_ok
private def d866 : DesubTree := (DR 0)
private theorem d866_ok : checkDesubTree certSigmaS10Tbl st_3280 (A0.setP 0 0) d866 = true := rfl
private def d855_l0 : List DesubTree := d866 :: d855_l1
private theorem d855_l0_ok : checkDesubChildren certSigmaS10Tbl st_3280 A0 0 F 0 d855_l0 = true := checkDesubChildren_cons_of d866_ok d855_l1_ok
private def d855 : DesubTree := BP 0 d855_l0
private theorem d855_ok : checkDesubTree certSigmaS10Tbl st_3280 A0 d855 = true := checkDesubTree_branchP_of rfl d855_l0_ok
private theorem st_3280_ok : ∃ st mv, certSigmaS10Tbl.get 3280 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3280) (mv := MD d855) rfl (checkSigmaMove_desub_of rfl d855_ok)

private def st_3281 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d867_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d867_tl_ok : checkDesubChildren certSigmaS10Tbl st_3281 A0 0 F 2 d867_tl = true := rfl
private def d868_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3686 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3688 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d868_tl_ok : checkDesubChildren certSigmaS10Tbl st_3281 (A0.setP 0 1) 1 T 9 d868_tl = true := rfl
private def d869 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3685 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3687 1 0 0 0 [4,6,7,5,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d869_ok : checkDesubTree certSigmaS10Tbl st_3281 ((A0.setP 0 1).setS 1 8) d869 = true := rfl
private def d868_l8 : List DesubTree := d869 :: d868_tl
private theorem d868_l8_ok : checkDesubChildren certSigmaS10Tbl st_3281 (A0.setP 0 1) 1 T 8 d868_l8 = true := checkDesubChildren_cons_of d869_ok d868_tl_ok
private def d870 : DesubTree := (DG 3 0)
private theorem d870_ok : checkDesubTree certSigmaS10Tbl st_3281 ((A0.setP 0 1).setS 1 7) d870 = true := rfl
private def d868_l7 : List DesubTree := d870 :: d868_l8
private theorem d868_l7_ok : checkDesubChildren certSigmaS10Tbl st_3281 (A0.setP 0 1) 1 T 7 d868_l7 = true := checkDesubChildren_cons_of d870_ok d868_l8_ok
private def d871 : DesubTree := (DG 3 0)
private theorem d871_ok : checkDesubTree certSigmaS10Tbl st_3281 ((A0.setP 0 1).setS 1 6) d871 = true := rfl
private def d868_l6 : List DesubTree := d871 :: d868_l7
private theorem d868_l6_ok : checkDesubChildren certSigmaS10Tbl st_3281 (A0.setP 0 1) 1 T 6 d868_l6 = true := checkDesubChildren_cons_of d871_ok d868_l7_ok
private def d872 : DesubTree := (DG 3 0)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl st_3281 ((A0.setP 0 1).setS 1 5) d872 = true := rfl
private def d868_l5 : List DesubTree := d872 :: d868_l6
private theorem d868_l5_ok : checkDesubChildren certSigmaS10Tbl st_3281 (A0.setP 0 1) 1 T 5 d868_l5 = true := checkDesubChildren_cons_of d872_ok d868_l6_ok
private def d873 : DesubTree := (DG 3 0)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl st_3281 ((A0.setP 0 1).setS 1 4) d873 = true := rfl
private def d868_l4 : List DesubTree := d873 :: d868_l5
private theorem d868_l4_ok : checkDesubChildren certSigmaS10Tbl st_3281 (A0.setP 0 1) 1 T 4 d868_l4 = true := checkDesubChildren_cons_of d873_ok d868_l5_ok
private def d874 : DesubTree := (DG 3 0)
private theorem d874_ok : checkDesubTree certSigmaS10Tbl st_3281 ((A0.setP 0 1).setS 1 3) d874 = true := rfl
private def d868_l3 : List DesubTree := d874 :: d868_l4
private theorem d868_l3_ok : checkDesubChildren certSigmaS10Tbl st_3281 (A0.setP 0 1) 1 T 3 d868_l3 = true := checkDesubChildren_cons_of d874_ok d868_l4_ok
private def d875 : DesubTree := (DG 3 0)
private theorem d875_ok : checkDesubTree certSigmaS10Tbl st_3281 ((A0.setP 0 1).setS 1 2) d875 = true := rfl
private def d868_l2 : List DesubTree := d875 :: d868_l3
private theorem d868_l2_ok : checkDesubChildren certSigmaS10Tbl st_3281 (A0.setP 0 1) 1 T 2 d868_l2 = true := checkDesubChildren_cons_of d875_ok d868_l3_ok
private def d876 : DesubTree := (DG 3 0)
private theorem d876_ok : checkDesubTree certSigmaS10Tbl st_3281 ((A0.setP 0 1).setS 1 1) d876 = true := rfl
private def d868_l1 : List DesubTree := d876 :: d868_l2
private theorem d868_l1_ok : checkDesubChildren certSigmaS10Tbl st_3281 (A0.setP 0 1) 1 T 1 d868_l1 = true := checkDesubChildren_cons_of d876_ok d868_l2_ok
private def d877 : DesubTree := (DG 3 0)
private theorem d877_ok : checkDesubTree certSigmaS10Tbl st_3281 ((A0.setP 0 1).setS 1 0) d877 = true := rfl
private def d868_l0 : List DesubTree := d877 :: d868_l1
private theorem d868_l0_ok : checkDesubChildren certSigmaS10Tbl st_3281 (A0.setP 0 1) 1 T 0 d868_l0 = true := checkDesubChildren_cons_of d877_ok d868_l1_ok
private def d868 : DesubTree := BS 1 d868_l0
private theorem d868_ok : checkDesubTree certSigmaS10Tbl st_3281 (A0.setP 0 1) d868 = true := checkDesubTree_branchS_of rfl d868_l0_ok
private def d867_l1 : List DesubTree := d868 :: d867_tl
private theorem d867_l1_ok : checkDesubChildren certSigmaS10Tbl st_3281 A0 0 F 1 d867_l1 = true := checkDesubChildren_cons_of d868_ok d867_tl_ok
private def d878 : DesubTree := (DR 0)
private theorem d878_ok : checkDesubTree certSigmaS10Tbl st_3281 (A0.setP 0 0) d878 = true := rfl
private def d867_l0 : List DesubTree := d878 :: d867_l1
private theorem d867_l0_ok : checkDesubChildren certSigmaS10Tbl st_3281 A0 0 F 0 d867_l0 = true := checkDesubChildren_cons_of d878_ok d867_l1_ok
private def d867 : DesubTree := BP 0 d867_l0
private theorem d867_ok : checkDesubTree certSigmaS10Tbl st_3281 A0 d867 = true := checkDesubTree_branchP_of rfl d867_l0_ok
private theorem st_3281_ok : ∃ st mv, certSigmaS10Tbl.get 3281 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3281) (mv := MD d867) rfl (checkSigmaMove_desub_of rfl d867_ok)

private def st_3282 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d879_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d879_tl_ok : checkDesubChildren certSigmaS10Tbl st_3282 A0 0 F 2 d879_tl = true := rfl
private def d880_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 751 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 752 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d880_tl_ok : checkDesubChildren certSigmaS10Tbl st_3282 (A0.setP 0 1) 0 T 9 d880_tl = true := rfl
private def d881 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 749 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 750 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d881_ok : checkDesubTree certSigmaS10Tbl st_3282 ((A0.setP 0 1).setS 0 8) d881 = true := rfl
private def d880_l8 : List DesubTree := d881 :: d880_tl
private theorem d880_l8_ok : checkDesubChildren certSigmaS10Tbl st_3282 (A0.setP 0 1) 0 T 8 d880_l8 = true := checkDesubChildren_cons_of d881_ok d880_tl_ok
private def d882 : DesubTree := (DL 0)
private theorem d882_ok : checkDesubTree certSigmaS10Tbl st_3282 ((A0.setP 0 1).setS 0 7) d882 = true := rfl
private def d880_l7 : List DesubTree := d882 :: d880_l8
private theorem d880_l7_ok : checkDesubChildren certSigmaS10Tbl st_3282 (A0.setP 0 1) 0 T 7 d880_l7 = true := checkDesubChildren_cons_of d882_ok d880_l8_ok
private def d883 : DesubTree := (DL 0)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl st_3282 ((A0.setP 0 1).setS 0 6) d883 = true := rfl
private def d880_l6 : List DesubTree := d883 :: d880_l7
private theorem d880_l6_ok : checkDesubChildren certSigmaS10Tbl st_3282 (A0.setP 0 1) 0 T 6 d880_l6 = true := checkDesubChildren_cons_of d883_ok d880_l7_ok
private def d884 : DesubTree := (DL 0)
private theorem d884_ok : checkDesubTree certSigmaS10Tbl st_3282 ((A0.setP 0 1).setS 0 5) d884 = true := rfl
private def d880_l5 : List DesubTree := d884 :: d880_l6
private theorem d880_l5_ok : checkDesubChildren certSigmaS10Tbl st_3282 (A0.setP 0 1) 0 T 5 d880_l5 = true := checkDesubChildren_cons_of d884_ok d880_l6_ok
private def d885 : DesubTree := (DL 0)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl st_3282 ((A0.setP 0 1).setS 0 4) d885 = true := rfl
private def d880_l4 : List DesubTree := d885 :: d880_l5
private theorem d880_l4_ok : checkDesubChildren certSigmaS10Tbl st_3282 (A0.setP 0 1) 0 T 4 d880_l4 = true := checkDesubChildren_cons_of d885_ok d880_l5_ok
private def d886 : DesubTree := (DL 0)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl st_3282 ((A0.setP 0 1).setS 0 3) d886 = true := rfl
private def d880_l3 : List DesubTree := d886 :: d880_l4
private theorem d880_l3_ok : checkDesubChildren certSigmaS10Tbl st_3282 (A0.setP 0 1) 0 T 3 d880_l3 = true := checkDesubChildren_cons_of d886_ok d880_l4_ok
private def d887 : DesubTree := (DL 0)
private theorem d887_ok : checkDesubTree certSigmaS10Tbl st_3282 ((A0.setP 0 1).setS 0 2) d887 = true := rfl
private def d880_l2 : List DesubTree := d887 :: d880_l3
private theorem d880_l2_ok : checkDesubChildren certSigmaS10Tbl st_3282 (A0.setP 0 1) 0 T 2 d880_l2 = true := checkDesubChildren_cons_of d887_ok d880_l3_ok
private def d888 : DesubTree := (DL 0)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl st_3282 ((A0.setP 0 1).setS 0 1) d888 = true := rfl
private def d880_l1 : List DesubTree := d888 :: d880_l2
private theorem d880_l1_ok : checkDesubChildren certSigmaS10Tbl st_3282 (A0.setP 0 1) 0 T 1 d880_l1 = true := checkDesubChildren_cons_of d888_ok d880_l2_ok
private def d889 : DesubTree := (DL 0)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl st_3282 ((A0.setP 0 1).setS 0 0) d889 = true := rfl
private def d880_l0 : List DesubTree := d889 :: d880_l1
private theorem d880_l0_ok : checkDesubChildren certSigmaS10Tbl st_3282 (A0.setP 0 1) 0 T 0 d880_l0 = true := checkDesubChildren_cons_of d889_ok d880_l1_ok
private def d880 : DesubTree := BS 0 d880_l0
private theorem d880_ok : checkDesubTree certSigmaS10Tbl st_3282 (A0.setP 0 1) d880 = true := checkDesubTree_branchS_of rfl d880_l0_ok
private def d879_l1 : List DesubTree := d880 :: d879_tl
private theorem d879_l1_ok : checkDesubChildren certSigmaS10Tbl st_3282 A0 0 F 1 d879_l1 = true := checkDesubChildren_cons_of d880_ok d879_tl_ok
private def d890 : DesubTree := (DR 0)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl st_3282 (A0.setP 0 0) d890 = true := rfl
private def d879_l0 : List DesubTree := d890 :: d879_l1
private theorem d879_l0_ok : checkDesubChildren certSigmaS10Tbl st_3282 A0 0 F 0 d879_l0 = true := checkDesubChildren_cons_of d890_ok d879_l1_ok
private def d879 : DesubTree := BP 0 d879_l0
private theorem d879_ok : checkDesubTree certSigmaS10Tbl st_3282 A0 d879 = true := checkDesubTree_branchP_of rfl d879_l0_ok
private theorem st_3282_ok : ∃ st mv, certSigmaS10Tbl.get 3282 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3282) (mv := MD d879) rfl (checkSigmaMove_desub_of rfl d879_ok)

private def st_3283 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d891_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d891_tl_ok : checkDesubChildren certSigmaS10Tbl st_3283 A0 0 F 2 d891_tl = true := rfl
private def d892_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3691 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3692 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d892_tl_ok : checkDesubChildren certSigmaS10Tbl st_3283 (A0.setP 0 1) 0 T 9 d892_tl = true := rfl
private def d893 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3689 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3690 0 1 0 0 [0,1,2,3,4,5,6,7,8]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d893_ok : checkDesubTree certSigmaS10Tbl st_3283 ((A0.setP 0 1).setS 0 8) d893 = true := rfl
private def d892_l8 : List DesubTree := d893 :: d892_tl
private theorem d892_l8_ok : checkDesubChildren certSigmaS10Tbl st_3283 (A0.setP 0 1) 0 T 8 d892_l8 = true := checkDesubChildren_cons_of d893_ok d892_tl_ok
private def d894 : DesubTree := (DL 0)
private theorem d894_ok : checkDesubTree certSigmaS10Tbl st_3283 ((A0.setP 0 1).setS 0 7) d894 = true := rfl
private def d892_l7 : List DesubTree := d894 :: d892_l8
private theorem d892_l7_ok : checkDesubChildren certSigmaS10Tbl st_3283 (A0.setP 0 1) 0 T 7 d892_l7 = true := checkDesubChildren_cons_of d894_ok d892_l8_ok
private def d895 : DesubTree := (DL 0)
private theorem d895_ok : checkDesubTree certSigmaS10Tbl st_3283 ((A0.setP 0 1).setS 0 6) d895 = true := rfl
private def d892_l6 : List DesubTree := d895 :: d892_l7
private theorem d892_l6_ok : checkDesubChildren certSigmaS10Tbl st_3283 (A0.setP 0 1) 0 T 6 d892_l6 = true := checkDesubChildren_cons_of d895_ok d892_l7_ok
private def d896 : DesubTree := (DL 0)
private theorem d896_ok : checkDesubTree certSigmaS10Tbl st_3283 ((A0.setP 0 1).setS 0 5) d896 = true := rfl
private def d892_l5 : List DesubTree := d896 :: d892_l6
private theorem d892_l5_ok : checkDesubChildren certSigmaS10Tbl st_3283 (A0.setP 0 1) 0 T 5 d892_l5 = true := checkDesubChildren_cons_of d896_ok d892_l6_ok
private def d897 : DesubTree := (DL 0)
private theorem d897_ok : checkDesubTree certSigmaS10Tbl st_3283 ((A0.setP 0 1).setS 0 4) d897 = true := rfl
private def d892_l4 : List DesubTree := d897 :: d892_l5
private theorem d892_l4_ok : checkDesubChildren certSigmaS10Tbl st_3283 (A0.setP 0 1) 0 T 4 d892_l4 = true := checkDesubChildren_cons_of d897_ok d892_l5_ok
private def d898 : DesubTree := (DL 0)
private theorem d898_ok : checkDesubTree certSigmaS10Tbl st_3283 ((A0.setP 0 1).setS 0 3) d898 = true := rfl
private def d892_l3 : List DesubTree := d898 :: d892_l4
private theorem d892_l3_ok : checkDesubChildren certSigmaS10Tbl st_3283 (A0.setP 0 1) 0 T 3 d892_l3 = true := checkDesubChildren_cons_of d898_ok d892_l4_ok
private def d899 : DesubTree := (DL 0)
private theorem d899_ok : checkDesubTree certSigmaS10Tbl st_3283 ((A0.setP 0 1).setS 0 2) d899 = true := rfl
private def d892_l2 : List DesubTree := d899 :: d892_l3
private theorem d892_l2_ok : checkDesubChildren certSigmaS10Tbl st_3283 (A0.setP 0 1) 0 T 2 d892_l2 = true := checkDesubChildren_cons_of d899_ok d892_l3_ok
private def d900 : DesubTree := (DL 0)
private theorem d900_ok : checkDesubTree certSigmaS10Tbl st_3283 ((A0.setP 0 1).setS 0 1) d900 = true := rfl
private def d892_l1 : List DesubTree := d900 :: d892_l2
private theorem d892_l1_ok : checkDesubChildren certSigmaS10Tbl st_3283 (A0.setP 0 1) 0 T 1 d892_l1 = true := checkDesubChildren_cons_of d900_ok d892_l2_ok
private def d901 : DesubTree := (DL 0)
private theorem d901_ok : checkDesubTree certSigmaS10Tbl st_3283 ((A0.setP 0 1).setS 0 0) d901 = true := rfl
private def d892_l0 : List DesubTree := d901 :: d892_l1
private theorem d892_l0_ok : checkDesubChildren certSigmaS10Tbl st_3283 (A0.setP 0 1) 0 T 0 d892_l0 = true := checkDesubChildren_cons_of d901_ok d892_l1_ok
private def d892 : DesubTree := BS 0 d892_l0
private theorem d892_ok : checkDesubTree certSigmaS10Tbl st_3283 (A0.setP 0 1) d892 = true := checkDesubTree_branchS_of rfl d892_l0_ok
private def d891_l1 : List DesubTree := d892 :: d891_tl
private theorem d891_l1_ok : checkDesubChildren certSigmaS10Tbl st_3283 A0 0 F 1 d891_l1 = true := checkDesubChildren_cons_of d892_ok d891_tl_ok
private def d902 : DesubTree := (DR 0)
private theorem d902_ok : checkDesubTree certSigmaS10Tbl st_3283 (A0.setP 0 0) d902 = true := rfl
private def d891_l0 : List DesubTree := d902 :: d891_l1
private theorem d891_l0_ok : checkDesubChildren certSigmaS10Tbl st_3283 A0 0 F 0 d891_l0 = true := checkDesubChildren_cons_of d902_ok d891_l1_ok
private def d891 : DesubTree := BP 0 d891_l0
private theorem d891_ok : checkDesubTree certSigmaS10Tbl st_3283 A0 d891 = true := checkDesubTree_branchP_of rfl d891_l0_ok
private theorem st_3283_ok : ∃ st mv, certSigmaS10Tbl.get 3283 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3283) (mv := MD d891) rfl (checkSigmaMove_desub_of rfl d891_ok)

private def sl6 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3693 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3694 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 3284 sl6 = true := rfl

private def st_3285 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d903_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d903_tl_ok : checkDesubChildren certSigmaS10Tbl st_3285 A0 0 F 2 d903_tl = true := rfl
private def d904_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3696 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1439 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d904_tl_ok : checkDesubChildren certSigmaS10Tbl st_3285 (A0.setP 0 1) 1 T 9 d904_tl = true := rfl
private def d905 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3695 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1434 1 0 0 0 [4,5,7,6,0,1,3,2]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d905_ok : checkDesubTree certSigmaS10Tbl st_3285 ((A0.setP 0 1).setS 1 8) d905 = true := rfl
private def d904_l8 : List DesubTree := d905 :: d904_tl
private theorem d904_l8_ok : checkDesubChildren certSigmaS10Tbl st_3285 (A0.setP 0 1) 1 T 8 d904_l8 = true := checkDesubChildren_cons_of d905_ok d904_tl_ok
private def d906 : DesubTree := (DG 3 0)
private theorem d906_ok : checkDesubTree certSigmaS10Tbl st_3285 ((A0.setP 0 1).setS 1 7) d906 = true := rfl
private def d904_l7 : List DesubTree := d906 :: d904_l8
private theorem d904_l7_ok : checkDesubChildren certSigmaS10Tbl st_3285 (A0.setP 0 1) 1 T 7 d904_l7 = true := checkDesubChildren_cons_of d906_ok d904_l8_ok
private def d907 : DesubTree := (DG 3 0)
private theorem d907_ok : checkDesubTree certSigmaS10Tbl st_3285 ((A0.setP 0 1).setS 1 6) d907 = true := rfl
private def d904_l6 : List DesubTree := d907 :: d904_l7
private theorem d904_l6_ok : checkDesubChildren certSigmaS10Tbl st_3285 (A0.setP 0 1) 1 T 6 d904_l6 = true := checkDesubChildren_cons_of d907_ok d904_l7_ok
private def d908 : DesubTree := (DG 3 0)
private theorem d908_ok : checkDesubTree certSigmaS10Tbl st_3285 ((A0.setP 0 1).setS 1 5) d908 = true := rfl
private def d904_l5 : List DesubTree := d908 :: d904_l6
private theorem d904_l5_ok : checkDesubChildren certSigmaS10Tbl st_3285 (A0.setP 0 1) 1 T 5 d904_l5 = true := checkDesubChildren_cons_of d908_ok d904_l6_ok
private def d909 : DesubTree := (DG 3 0)
private theorem d909_ok : checkDesubTree certSigmaS10Tbl st_3285 ((A0.setP 0 1).setS 1 4) d909 = true := rfl
private def d904_l4 : List DesubTree := d909 :: d904_l5
private theorem d904_l4_ok : checkDesubChildren certSigmaS10Tbl st_3285 (A0.setP 0 1) 1 T 4 d904_l4 = true := checkDesubChildren_cons_of d909_ok d904_l5_ok
private def d910 : DesubTree := (DG 3 0)
private theorem d910_ok : checkDesubTree certSigmaS10Tbl st_3285 ((A0.setP 0 1).setS 1 3) d910 = true := rfl
private def d904_l3 : List DesubTree := d910 :: d904_l4
private theorem d904_l3_ok : checkDesubChildren certSigmaS10Tbl st_3285 (A0.setP 0 1) 1 T 3 d904_l3 = true := checkDesubChildren_cons_of d910_ok d904_l4_ok
private def d911 : DesubTree := (DG 3 0)
private theorem d911_ok : checkDesubTree certSigmaS10Tbl st_3285 ((A0.setP 0 1).setS 1 2) d911 = true := rfl
private def d904_l2 : List DesubTree := d911 :: d904_l3
private theorem d904_l2_ok : checkDesubChildren certSigmaS10Tbl st_3285 (A0.setP 0 1) 1 T 2 d904_l2 = true := checkDesubChildren_cons_of d911_ok d904_l3_ok
private def d912 : DesubTree := (DG 3 0)
private theorem d912_ok : checkDesubTree certSigmaS10Tbl st_3285 ((A0.setP 0 1).setS 1 1) d912 = true := rfl
private def d904_l1 : List DesubTree := d912 :: d904_l2
private theorem d904_l1_ok : checkDesubChildren certSigmaS10Tbl st_3285 (A0.setP 0 1) 1 T 1 d904_l1 = true := checkDesubChildren_cons_of d912_ok d904_l2_ok
private def d913 : DesubTree := (DG 3 0)
private theorem d913_ok : checkDesubTree certSigmaS10Tbl st_3285 ((A0.setP 0 1).setS 1 0) d913 = true := rfl
private def d904_l0 : List DesubTree := d913 :: d904_l1
private theorem d904_l0_ok : checkDesubChildren certSigmaS10Tbl st_3285 (A0.setP 0 1) 1 T 0 d904_l0 = true := checkDesubChildren_cons_of d913_ok d904_l1_ok
private def d904 : DesubTree := BS 1 d904_l0
private theorem d904_ok : checkDesubTree certSigmaS10Tbl st_3285 (A0.setP 0 1) d904 = true := checkDesubTree_branchS_of rfl d904_l0_ok
private def d903_l1 : List DesubTree := d904 :: d903_tl
private theorem d903_l1_ok : checkDesubChildren certSigmaS10Tbl st_3285 A0 0 F 1 d903_l1 = true := checkDesubChildren_cons_of d904_ok d903_tl_ok
private def d914 : DesubTree := (DR 0)
private theorem d914_ok : checkDesubTree certSigmaS10Tbl st_3285 (A0.setP 0 0) d914 = true := rfl
private def d903_l0 : List DesubTree := d914 :: d903_l1
private theorem d903_l0_ok : checkDesubChildren certSigmaS10Tbl st_3285 A0 0 F 0 d903_l0 = true := checkDesubChildren_cons_of d914_ok d903_l1_ok
private def d903 : DesubTree := BP 0 d903_l0
private theorem d903_ok : checkDesubTree certSigmaS10Tbl st_3285 A0 d903 = true := checkDesubTree_branchP_of rfl d903_l0_ok
private theorem st_3285_ok : ∃ st mv, certSigmaS10Tbl.get 3285 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3285) (mv := MD d903) rfl (checkSigmaMove_desub_of rfl d903_ok)

private def sl7 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3697 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3698 0 0 0 0 [0,2,1,4,3]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])),
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3699 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2342 0 0 0 0 [0,1,2,3,4]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 3286 sl7 = true := rfl

private def st_3288 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d915_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d915_tl_ok : checkDesubChildren certSigmaS10Tbl st_3288 A0 0 F 2 d915_tl = true := rfl
private def d916_tl : List DesubTree := []
private theorem d916_tl_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 11 d916_tl = true := rfl
private def d917_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d917_tl_ok : checkDesubChildren certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 10) 2 F 2 d917_tl = true := rfl
private def d918_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 978 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d918_tl_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 9 d918_tl = true := rfl
private def d919 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 939 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 952 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d919_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 8) d919 = true := rfl
private def d918_l8 : List DesubTree := d919 :: d918_tl
private theorem d918_l8_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 8 d918_l8 = true := checkDesubChildren_cons_of d919_ok d918_tl_ok
private def d920 : DesubTree := (DL 0)
private theorem d920_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 7) d920 = true := rfl
private def d918_l7 : List DesubTree := d920 :: d918_l8
private theorem d918_l7_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 7 d918_l7 = true := checkDesubChildren_cons_of d920_ok d918_l8_ok
private def d921 : DesubTree := (DL 0)
private theorem d921_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 6) d921 = true := rfl
private def d918_l6 : List DesubTree := d921 :: d918_l7
private theorem d918_l6_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 6 d918_l6 = true := checkDesubChildren_cons_of d921_ok d918_l7_ok
private def d922 : DesubTree := (DL 0)
private theorem d922_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 5) d922 = true := rfl
private def d918_l5 : List DesubTree := d922 :: d918_l6
private theorem d918_l5_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 5 d918_l5 = true := checkDesubChildren_cons_of d922_ok d918_l6_ok
private def d923 : DesubTree := (DL 0)
private theorem d923_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 4) d923 = true := rfl
private def d918_l4 : List DesubTree := d923 :: d918_l5
private theorem d918_l4_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 4 d918_l4 = true := checkDesubChildren_cons_of d923_ok d918_l5_ok
private def d924 : DesubTree := (DL 0)
private theorem d924_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 3) d924 = true := rfl
private def d918_l3 : List DesubTree := d924 :: d918_l4
private theorem d918_l3_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 3 d918_l3 = true := checkDesubChildren_cons_of d924_ok d918_l4_ok
private def d925 : DesubTree := (DL 0)
private theorem d925_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 2) d925 = true := rfl
private def d918_l2 : List DesubTree := d925 :: d918_l3
private theorem d918_l2_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 2 d918_l2 = true := checkDesubChildren_cons_of d925_ok d918_l3_ok
private def d926 : DesubTree := (DL 0)
private theorem d926_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 1) d926 = true := rfl
private def d918_l1 : List DesubTree := d926 :: d918_l2
private theorem d918_l1_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 1 d918_l1 = true := checkDesubChildren_cons_of d926_ok d918_l2_ok
private def d927 : DesubTree := (DL 0)
private theorem d927_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 10).setP 2 1).setS 0 0) d927 = true := rfl
private def d918_l0 : List DesubTree := d927 :: d918_l1
private theorem d918_l0_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) 0 T 0 d918_l0 = true := checkDesubChildren_cons_of d927_ok d918_l1_ok
private def d918 : DesubTree := BS 0 d918_l0
private theorem d918_ok : checkDesubTree certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 1) d918 = true := checkDesubTree_branchS_of rfl d918_l0_ok
private def d917_l1 : List DesubTree := d918 :: d917_tl
private theorem d917_l1_ok : checkDesubChildren certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 10) 2 F 1 d917_l1 = true := checkDesubChildren_cons_of d918_ok d917_tl_ok
private def d928 : DesubTree := (DG 6 1)
private theorem d928_ok : checkDesubTree certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 10).setP 2 0) d928 = true := rfl
private def d917_l0 : List DesubTree := d928 :: d917_l1
private theorem d917_l0_ok : checkDesubChildren certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 10) 2 F 0 d917_l0 = true := checkDesubChildren_cons_of d928_ok d917_l1_ok
private def d917 : DesubTree := BP 2 d917_l0
private theorem d917_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 10) d917 = true := checkDesubTree_branchP_of rfl d917_l0_ok
private def d916_l10 : List DesubTree := d917 :: d916_tl
private theorem d916_l10_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 10 d916_l10 = true := checkDesubChildren_cons_of d917_ok d916_tl_ok
private def d929 : DesubTree := (DG 2 0)
private theorem d929_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 9) d929 = true := rfl
private def d916_l9 : List DesubTree := d929 :: d916_l10
private theorem d916_l9_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 9 d916_l9 = true := checkDesubChildren_cons_of d929_ok d916_l10_ok
private def d930_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d930_tl_ok : checkDesubChildren certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 8) 2 F 2 d930_tl = true := rfl
private def d931_tl : List DesubTree := [(DL 0),(BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 965 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3702 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d931_tl_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 9 d931_tl = true := rfl
private def d932 : DesubTree := (BP 1 [(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3700 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 3701 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d932_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 8) d932 = true := rfl
private def d931_l8 : List DesubTree := d932 :: d931_tl
private theorem d931_l8_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 8 d931_l8 = true := checkDesubChildren_cons_of d932_ok d931_tl_ok
private def d933 : DesubTree := (DL 0)
private theorem d933_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 7) d933 = true := rfl
private def d931_l7 : List DesubTree := d933 :: d931_l8
private theorem d931_l7_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 7 d931_l7 = true := checkDesubChildren_cons_of d933_ok d931_l8_ok
private def d934 : DesubTree := (DL 0)
private theorem d934_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 6) d934 = true := rfl
private def d931_l6 : List DesubTree := d934 :: d931_l7
private theorem d931_l6_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 6 d931_l6 = true := checkDesubChildren_cons_of d934_ok d931_l7_ok
private def d935 : DesubTree := (DL 0)
private theorem d935_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 5) d935 = true := rfl
private def d931_l5 : List DesubTree := d935 :: d931_l6
private theorem d931_l5_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 5 d931_l5 = true := checkDesubChildren_cons_of d935_ok d931_l6_ok
private def d936 : DesubTree := (DL 0)
private theorem d936_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 4) d936 = true := rfl
private def d931_l4 : List DesubTree := d936 :: d931_l5
private theorem d931_l4_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 4 d931_l4 = true := checkDesubChildren_cons_of d936_ok d931_l5_ok
private def d937 : DesubTree := (DL 0)
private theorem d937_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 3) d937 = true := rfl
private def d931_l3 : List DesubTree := d937 :: d931_l4
private theorem d931_l3_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 3 d931_l3 = true := checkDesubChildren_cons_of d937_ok d931_l4_ok
private def d938 : DesubTree := (DL 0)
private theorem d938_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 2) d938 = true := rfl
private def d931_l2 : List DesubTree := d938 :: d931_l3
private theorem d931_l2_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 2 d931_l2 = true := checkDesubChildren_cons_of d938_ok d931_l3_ok
private def d939 : DesubTree := (DL 0)
private theorem d939_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 1) d939 = true := rfl
private def d931_l1 : List DesubTree := d939 :: d931_l2
private theorem d931_l1_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 1 d931_l1 = true := checkDesubChildren_cons_of d939_ok d931_l2_ok
private def d940 : DesubTree := (DL 0)
private theorem d940_ok : checkDesubTree certSigmaS10Tbl st_3288 ((((A0.setP 0 1).setS 1 8).setP 2 1).setS 0 0) d940 = true := rfl
private def d931_l0 : List DesubTree := d940 :: d931_l1
private theorem d931_l0_ok : checkDesubChildren certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) 0 T 0 d931_l0 = true := checkDesubChildren_cons_of d940_ok d931_l1_ok
private def d931 : DesubTree := BS 0 d931_l0
private theorem d931_ok : checkDesubTree certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 1) d931 = true := checkDesubTree_branchS_of rfl d931_l0_ok
private def d930_l1 : List DesubTree := d931 :: d930_tl
private theorem d930_l1_ok : checkDesubChildren certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 8) 2 F 1 d930_l1 = true := checkDesubChildren_cons_of d931_ok d930_tl_ok
private def d941 : DesubTree := (DG 6 1)
private theorem d941_ok : checkDesubTree certSigmaS10Tbl st_3288 (((A0.setP 0 1).setS 1 8).setP 2 0) d941 = true := rfl
private def d930_l0 : List DesubTree := d941 :: d930_l1
private theorem d930_l0_ok : checkDesubChildren certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 8) 2 F 0 d930_l0 = true := checkDesubChildren_cons_of d941_ok d930_l1_ok
private def d930 : DesubTree := BP 2 d930_l0
private theorem d930_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 8) d930 = true := checkDesubTree_branchP_of rfl d930_l0_ok
private def d916_l8 : List DesubTree := d930 :: d916_l9
private theorem d916_l8_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 8 d916_l8 = true := checkDesubChildren_cons_of d930_ok d916_l9_ok
private def d942 : DesubTree := (DG 2 0)
private theorem d942_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 7) d942 = true := rfl
private def d916_l7 : List DesubTree := d942 :: d916_l8
private theorem d916_l7_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 7 d916_l7 = true := checkDesubChildren_cons_of d942_ok d916_l8_ok
private def d943 : DesubTree := (DG 2 0)
private theorem d943_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 6) d943 = true := rfl
private def d916_l6 : List DesubTree := d943 :: d916_l7
private theorem d916_l6_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 6 d916_l6 = true := checkDesubChildren_cons_of d943_ok d916_l7_ok
private def d944 : DesubTree := (DG 2 0)
private theorem d944_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 5) d944 = true := rfl
private def d916_l5 : List DesubTree := d944 :: d916_l6
private theorem d916_l5_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 5 d916_l5 = true := checkDesubChildren_cons_of d944_ok d916_l6_ok
private def d945 : DesubTree := (DG 2 0)
private theorem d945_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 4) d945 = true := rfl
private def d916_l4 : List DesubTree := d945 :: d916_l5
private theorem d916_l4_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 4 d916_l4 = true := checkDesubChildren_cons_of d945_ok d916_l5_ok
private def d946 : DesubTree := (DG 2 0)
private theorem d946_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 3) d946 = true := rfl
private def d916_l3 : List DesubTree := d946 :: d916_l4
private theorem d916_l3_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 3 d916_l3 = true := checkDesubChildren_cons_of d946_ok d916_l4_ok
private def d947 : DesubTree := (DG 2 0)
private theorem d947_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 2) d947 = true := rfl
private def d916_l2 : List DesubTree := d947 :: d916_l3
private theorem d916_l2_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 2 d916_l2 = true := checkDesubChildren_cons_of d947_ok d916_l3_ok
private def d948 : DesubTree := (DG 2 0)
private theorem d948_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 1) d948 = true := rfl
private def d916_l1 : List DesubTree := d948 :: d916_l2
private theorem d916_l1_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 1 d916_l1 = true := checkDesubChildren_cons_of d948_ok d916_l2_ok
private def d949 : DesubTree := (DG 2 0)
private theorem d949_ok : checkDesubTree certSigmaS10Tbl st_3288 ((A0.setP 0 1).setS 1 0) d949 = true := rfl
private def d916_l0 : List DesubTree := d949 :: d916_l1
private theorem d916_l0_ok : checkDesubChildren certSigmaS10Tbl st_3288 (A0.setP 0 1) 1 T 0 d916_l0 = true := checkDesubChildren_cons_of d949_ok d916_l1_ok
private def d916 : DesubTree := BS 1 d916_l0
private theorem d916_ok : checkDesubTree certSigmaS10Tbl st_3288 (A0.setP 0 1) d916 = true := checkDesubTree_branchS_of rfl d916_l0_ok
private def d915_l1 : List DesubTree := d916 :: d915_tl
private theorem d915_l1_ok : checkDesubChildren certSigmaS10Tbl st_3288 A0 0 F 1 d915_l1 = true := checkDesubChildren_cons_of d916_ok d915_tl_ok
private def d950 : DesubTree := (DR 0)
private theorem d950_ok : checkDesubTree certSigmaS10Tbl st_3288 (A0.setP 0 0) d950 = true := rfl
private def d915_l0 : List DesubTree := d950 :: d915_l1
private theorem d915_l0_ok : checkDesubChildren certSigmaS10Tbl st_3288 A0 0 F 0 d915_l0 = true := checkDesubChildren_cons_of d950_ok d915_l1_ok
private def d915 : DesubTree := BP 0 d915_l0
private theorem d915_ok : checkDesubTree certSigmaS10Tbl st_3288 A0 d915 = true := checkDesubTree_branchP_of rfl d915_l0_ok
private theorem st_3288_ok : ∃ st mv, certSigmaS10Tbl.get 3288 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3288) (mv := MD d915) rfl (checkSigmaMove_desub_of rfl d915_ok)

private def st_3289 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d951_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d951_tl_ok : checkDesubChildren certSigmaS10Tbl st_3289 A0 0 F 2 d951_tl = true := rfl
private def d952_tl : List DesubTree := [(DL 0),(BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3704 1 0 0 0 [5,6,7,8,1,0,4,3,2])),(DG 4 0),(DN (SW 3705 0 1 0 0 [1,0,3,2,4,6,5,8,7]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d952_tl_ok : checkDesubChildren certSigmaS10Tbl st_3289 (A0.setP 0 1) 0 T 9 d952_tl = true := rfl
private def d953 : DesubTree := (BP 1 [(DG 4 1),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 1339 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3703 0 1 0 0 [0,1,2,3,4,6,5,8,7]))]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d953_ok : checkDesubTree certSigmaS10Tbl st_3289 ((A0.setP 0 1).setS 0 8) d953 = true := rfl
private def d952_l8 : List DesubTree := d953 :: d952_tl
private theorem d952_l8_ok : checkDesubChildren certSigmaS10Tbl st_3289 (A0.setP 0 1) 0 T 8 d952_l8 = true := checkDesubChildren_cons_of d953_ok d952_tl_ok
private def d954 : DesubTree := (DL 0)
private theorem d954_ok : checkDesubTree certSigmaS10Tbl st_3289 ((A0.setP 0 1).setS 0 7) d954 = true := rfl
private def d952_l7 : List DesubTree := d954 :: d952_l8
private theorem d952_l7_ok : checkDesubChildren certSigmaS10Tbl st_3289 (A0.setP 0 1) 0 T 7 d952_l7 = true := checkDesubChildren_cons_of d954_ok d952_l8_ok
private def d955 : DesubTree := (DL 0)
private theorem d955_ok : checkDesubTree certSigmaS10Tbl st_3289 ((A0.setP 0 1).setS 0 6) d955 = true := rfl
private def d952_l6 : List DesubTree := d955 :: d952_l7
private theorem d952_l6_ok : checkDesubChildren certSigmaS10Tbl st_3289 (A0.setP 0 1) 0 T 6 d952_l6 = true := checkDesubChildren_cons_of d955_ok d952_l7_ok
private def d956 : DesubTree := (DL 0)
private theorem d956_ok : checkDesubTree certSigmaS10Tbl st_3289 ((A0.setP 0 1).setS 0 5) d956 = true := rfl
private def d952_l5 : List DesubTree := d956 :: d952_l6
private theorem d952_l5_ok : checkDesubChildren certSigmaS10Tbl st_3289 (A0.setP 0 1) 0 T 5 d952_l5 = true := checkDesubChildren_cons_of d956_ok d952_l6_ok
private def d957 : DesubTree := (DL 0)
private theorem d957_ok : checkDesubTree certSigmaS10Tbl st_3289 ((A0.setP 0 1).setS 0 4) d957 = true := rfl
private def d952_l4 : List DesubTree := d957 :: d952_l5
private theorem d952_l4_ok : checkDesubChildren certSigmaS10Tbl st_3289 (A0.setP 0 1) 0 T 4 d952_l4 = true := checkDesubChildren_cons_of d957_ok d952_l5_ok
private def d958 : DesubTree := (DL 0)
private theorem d958_ok : checkDesubTree certSigmaS10Tbl st_3289 ((A0.setP 0 1).setS 0 3) d958 = true := rfl
private def d952_l3 : List DesubTree := d958 :: d952_l4
private theorem d952_l3_ok : checkDesubChildren certSigmaS10Tbl st_3289 (A0.setP 0 1) 0 T 3 d952_l3 = true := checkDesubChildren_cons_of d958_ok d952_l4_ok
private def d959 : DesubTree := (DL 0)
private theorem d959_ok : checkDesubTree certSigmaS10Tbl st_3289 ((A0.setP 0 1).setS 0 2) d959 = true := rfl
private def d952_l2 : List DesubTree := d959 :: d952_l3
private theorem d952_l2_ok : checkDesubChildren certSigmaS10Tbl st_3289 (A0.setP 0 1) 0 T 2 d952_l2 = true := checkDesubChildren_cons_of d959_ok d952_l3_ok
private def d960 : DesubTree := (DL 0)
private theorem d960_ok : checkDesubTree certSigmaS10Tbl st_3289 ((A0.setP 0 1).setS 0 1) d960 = true := rfl
private def d952_l1 : List DesubTree := d960 :: d952_l2
private theorem d952_l1_ok : checkDesubChildren certSigmaS10Tbl st_3289 (A0.setP 0 1) 0 T 1 d952_l1 = true := checkDesubChildren_cons_of d960_ok d952_l2_ok
private def d961 : DesubTree := (DL 0)
private theorem d961_ok : checkDesubTree certSigmaS10Tbl st_3289 ((A0.setP 0 1).setS 0 0) d961 = true := rfl
private def d952_l0 : List DesubTree := d961 :: d952_l1
private theorem d952_l0_ok : checkDesubChildren certSigmaS10Tbl st_3289 (A0.setP 0 1) 0 T 0 d952_l0 = true := checkDesubChildren_cons_of d961_ok d952_l1_ok
private def d952 : DesubTree := BS 0 d952_l0
private theorem d952_ok : checkDesubTree certSigmaS10Tbl st_3289 (A0.setP 0 1) d952 = true := checkDesubTree_branchS_of rfl d952_l0_ok
private def d951_l1 : List DesubTree := d952 :: d951_tl
private theorem d951_l1_ok : checkDesubChildren certSigmaS10Tbl st_3289 A0 0 F 1 d951_l1 = true := checkDesubChildren_cons_of d952_ok d951_tl_ok
private def d962 : DesubTree := (DR 0)
private theorem d962_ok : checkDesubTree certSigmaS10Tbl st_3289 (A0.setP 0 0) d962 = true := rfl
private def d951_l0 : List DesubTree := d962 :: d951_l1
private theorem d951_l0_ok : checkDesubChildren certSigmaS10Tbl st_3289 A0 0 F 0 d951_l0 = true := checkDesubChildren_cons_of d962_ok d951_l1_ok
private def d951 : DesubTree := BP 0 d951_l0
private theorem d951_ok : checkDesubTree certSigmaS10Tbl st_3289 A0 d951 = true := checkDesubTree_branchP_of rfl d951_l0_ok
private theorem st_3289_ok : ∃ st mv, certSigmaS10Tbl.get 3289 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3289) (mv := MD d951) rfl (checkSigmaMove_desub_of rfl d951_ok)

private def st_3290 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d963_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d963_tl_ok : checkDesubChildren certSigmaS10Tbl st_3290 A0 0 F 2 d963_tl = true := rfl
private def d964_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3707 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3709 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d964_tl_ok : checkDesubChildren certSigmaS10Tbl st_3290 (A0.setP 0 1) 1 T 9 d964_tl = true := rfl
private def d965 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3706 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3708 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d965_ok : checkDesubTree certSigmaS10Tbl st_3290 ((A0.setP 0 1).setS 1 8) d965 = true := rfl
private def d964_l8 : List DesubTree := d965 :: d964_tl
private theorem d964_l8_ok : checkDesubChildren certSigmaS10Tbl st_3290 (A0.setP 0 1) 1 T 8 d964_l8 = true := checkDesubChildren_cons_of d965_ok d964_tl_ok
private def d966 : DesubTree := (DG 3 0)
private theorem d966_ok : checkDesubTree certSigmaS10Tbl st_3290 ((A0.setP 0 1).setS 1 7) d966 = true := rfl
private def d964_l7 : List DesubTree := d966 :: d964_l8
private theorem d964_l7_ok : checkDesubChildren certSigmaS10Tbl st_3290 (A0.setP 0 1) 1 T 7 d964_l7 = true := checkDesubChildren_cons_of d966_ok d964_l8_ok
private def d967 : DesubTree := (DG 3 0)
private theorem d967_ok : checkDesubTree certSigmaS10Tbl st_3290 ((A0.setP 0 1).setS 1 6) d967 = true := rfl
private def d964_l6 : List DesubTree := d967 :: d964_l7
private theorem d964_l6_ok : checkDesubChildren certSigmaS10Tbl st_3290 (A0.setP 0 1) 1 T 6 d964_l6 = true := checkDesubChildren_cons_of d967_ok d964_l7_ok
private def d968 : DesubTree := (DG 3 0)
private theorem d968_ok : checkDesubTree certSigmaS10Tbl st_3290 ((A0.setP 0 1).setS 1 5) d968 = true := rfl
private def d964_l5 : List DesubTree := d968 :: d964_l6
private theorem d964_l5_ok : checkDesubChildren certSigmaS10Tbl st_3290 (A0.setP 0 1) 1 T 5 d964_l5 = true := checkDesubChildren_cons_of d968_ok d964_l6_ok
private def d969 : DesubTree := (DG 3 0)
private theorem d969_ok : checkDesubTree certSigmaS10Tbl st_3290 ((A0.setP 0 1).setS 1 4) d969 = true := rfl
private def d964_l4 : List DesubTree := d969 :: d964_l5
private theorem d964_l4_ok : checkDesubChildren certSigmaS10Tbl st_3290 (A0.setP 0 1) 1 T 4 d964_l4 = true := checkDesubChildren_cons_of d969_ok d964_l5_ok
private def d970 : DesubTree := (DG 3 0)
private theorem d970_ok : checkDesubTree certSigmaS10Tbl st_3290 ((A0.setP 0 1).setS 1 3) d970 = true := rfl
private def d964_l3 : List DesubTree := d970 :: d964_l4
private theorem d964_l3_ok : checkDesubChildren certSigmaS10Tbl st_3290 (A0.setP 0 1) 1 T 3 d964_l3 = true := checkDesubChildren_cons_of d970_ok d964_l4_ok
private def d971 : DesubTree := (DG 3 0)
private theorem d971_ok : checkDesubTree certSigmaS10Tbl st_3290 ((A0.setP 0 1).setS 1 2) d971 = true := rfl
private def d964_l2 : List DesubTree := d971 :: d964_l3
private theorem d964_l2_ok : checkDesubChildren certSigmaS10Tbl st_3290 (A0.setP 0 1) 1 T 2 d964_l2 = true := checkDesubChildren_cons_of d971_ok d964_l3_ok
private def d972 : DesubTree := (DG 3 0)
private theorem d972_ok : checkDesubTree certSigmaS10Tbl st_3290 ((A0.setP 0 1).setS 1 1) d972 = true := rfl
private def d964_l1 : List DesubTree := d972 :: d964_l2
private theorem d964_l1_ok : checkDesubChildren certSigmaS10Tbl st_3290 (A0.setP 0 1) 1 T 1 d964_l1 = true := checkDesubChildren_cons_of d972_ok d964_l2_ok
private def d973 : DesubTree := (DG 3 0)
private theorem d973_ok : checkDesubTree certSigmaS10Tbl st_3290 ((A0.setP 0 1).setS 1 0) d973 = true := rfl
private def d964_l0 : List DesubTree := d973 :: d964_l1
private theorem d964_l0_ok : checkDesubChildren certSigmaS10Tbl st_3290 (A0.setP 0 1) 1 T 0 d964_l0 = true := checkDesubChildren_cons_of d973_ok d964_l1_ok
private def d964 : DesubTree := BS 1 d964_l0
private theorem d964_ok : checkDesubTree certSigmaS10Tbl st_3290 (A0.setP 0 1) d964 = true := checkDesubTree_branchS_of rfl d964_l0_ok
private def d963_l1 : List DesubTree := d964 :: d963_tl
private theorem d963_l1_ok : checkDesubChildren certSigmaS10Tbl st_3290 A0 0 F 1 d963_l1 = true := checkDesubChildren_cons_of d964_ok d963_tl_ok
private def d974 : DesubTree := (DR 0)
private theorem d974_ok : checkDesubTree certSigmaS10Tbl st_3290 (A0.setP 0 0) d974 = true := rfl
private def d963_l0 : List DesubTree := d974 :: d963_l1
private theorem d963_l0_ok : checkDesubChildren certSigmaS10Tbl st_3290 A0 0 F 0 d963_l0 = true := checkDesubChildren_cons_of d974_ok d963_l1_ok
private def d963 : DesubTree := BP 0 d963_l0
private theorem d963_ok : checkDesubTree certSigmaS10Tbl st_3290 A0 d963 = true := checkDesubTree_branchP_of rfl d963_l0_ok
private theorem st_3290_ok : ∃ st mv, certSigmaS10Tbl.get 3290 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3290) (mv := MD d963) rfl (checkSigmaMove_desub_of rfl d963_ok)

private def st_3291 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 3)
private def d975_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d975_tl_ok : checkDesubChildren certSigmaS10Tbl st_3291 A0 0 F 2 d975_tl = true := rfl
private def d976_tl : List DesubTree := [(DG 3 0),(BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3711 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1329 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d976_tl_ok : checkDesubChildren certSigmaS10Tbl st_3291 (A0.setP 0 1) 1 T 9 d976_tl = true := rfl
private def d977 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3710 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3712 0 1 0 0 [0,1,2,3,4,5,6,7]))]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d977_ok : checkDesubTree certSigmaS10Tbl st_3291 ((A0.setP 0 1).setS 1 8) d977 = true := rfl
private def d976_l8 : List DesubTree := d977 :: d976_tl
private theorem d976_l8_ok : checkDesubChildren certSigmaS10Tbl st_3291 (A0.setP 0 1) 1 T 8 d976_l8 = true := checkDesubChildren_cons_of d977_ok d976_tl_ok
private def d978 : DesubTree := (DG 3 0)
private theorem d978_ok : checkDesubTree certSigmaS10Tbl st_3291 ((A0.setP 0 1).setS 1 7) d978 = true := rfl
private def d976_l7 : List DesubTree := d978 :: d976_l8
private theorem d976_l7_ok : checkDesubChildren certSigmaS10Tbl st_3291 (A0.setP 0 1) 1 T 7 d976_l7 = true := checkDesubChildren_cons_of d978_ok d976_l8_ok
private def d979 : DesubTree := (DG 3 0)
private theorem d979_ok : checkDesubTree certSigmaS10Tbl st_3291 ((A0.setP 0 1).setS 1 6) d979 = true := rfl
private def d976_l6 : List DesubTree := d979 :: d976_l7
private theorem d976_l6_ok : checkDesubChildren certSigmaS10Tbl st_3291 (A0.setP 0 1) 1 T 6 d976_l6 = true := checkDesubChildren_cons_of d979_ok d976_l7_ok
private def d980 : DesubTree := (DG 3 0)
private theorem d980_ok : checkDesubTree certSigmaS10Tbl st_3291 ((A0.setP 0 1).setS 1 5) d980 = true := rfl
private def d976_l5 : List DesubTree := d980 :: d976_l6
private theorem d976_l5_ok : checkDesubChildren certSigmaS10Tbl st_3291 (A0.setP 0 1) 1 T 5 d976_l5 = true := checkDesubChildren_cons_of d980_ok d976_l6_ok
private def d981 : DesubTree := (DG 3 0)
private theorem d981_ok : checkDesubTree certSigmaS10Tbl st_3291 ((A0.setP 0 1).setS 1 4) d981 = true := rfl
private def d976_l4 : List DesubTree := d981 :: d976_l5
private theorem d976_l4_ok : checkDesubChildren certSigmaS10Tbl st_3291 (A0.setP 0 1) 1 T 4 d976_l4 = true := checkDesubChildren_cons_of d981_ok d976_l5_ok
private def d982 : DesubTree := (DG 3 0)
private theorem d982_ok : checkDesubTree certSigmaS10Tbl st_3291 ((A0.setP 0 1).setS 1 3) d982 = true := rfl
private def d976_l3 : List DesubTree := d982 :: d976_l4
private theorem d976_l3_ok : checkDesubChildren certSigmaS10Tbl st_3291 (A0.setP 0 1) 1 T 3 d976_l3 = true := checkDesubChildren_cons_of d982_ok d976_l4_ok
private def d983 : DesubTree := (DG 3 0)
private theorem d983_ok : checkDesubTree certSigmaS10Tbl st_3291 ((A0.setP 0 1).setS 1 2) d983 = true := rfl
private def d976_l2 : List DesubTree := d983 :: d976_l3
private theorem d976_l2_ok : checkDesubChildren certSigmaS10Tbl st_3291 (A0.setP 0 1) 1 T 2 d976_l2 = true := checkDesubChildren_cons_of d983_ok d976_l3_ok
private def d984 : DesubTree := (DG 3 0)
private theorem d984_ok : checkDesubTree certSigmaS10Tbl st_3291 ((A0.setP 0 1).setS 1 1) d984 = true := rfl
private def d976_l1 : List DesubTree := d984 :: d976_l2
private theorem d976_l1_ok : checkDesubChildren certSigmaS10Tbl st_3291 (A0.setP 0 1) 1 T 1 d976_l1 = true := checkDesubChildren_cons_of d984_ok d976_l2_ok
private def d985 : DesubTree := (DG 3 0)
private theorem d985_ok : checkDesubTree certSigmaS10Tbl st_3291 ((A0.setP 0 1).setS 1 0) d985 = true := rfl
private def d976_l0 : List DesubTree := d985 :: d976_l1
private theorem d976_l0_ok : checkDesubChildren certSigmaS10Tbl st_3291 (A0.setP 0 1) 1 T 0 d976_l0 = true := checkDesubChildren_cons_of d985_ok d976_l1_ok
private def d976 : DesubTree := BS 1 d976_l0
private theorem d976_ok : checkDesubTree certSigmaS10Tbl st_3291 (A0.setP 0 1) d976 = true := checkDesubTree_branchS_of rfl d976_l0_ok
private def d975_l1 : List DesubTree := d976 :: d975_tl
private theorem d975_l1_ok : checkDesubChildren certSigmaS10Tbl st_3291 A0 0 F 1 d975_l1 = true := checkDesubChildren_cons_of d976_ok d975_tl_ok
private def d986 : DesubTree := (DR 0)
private theorem d986_ok : checkDesubTree certSigmaS10Tbl st_3291 (A0.setP 0 0) d986 = true := rfl
private def d975_l0 : List DesubTree := d986 :: d975_l1
private theorem d975_l0_ok : checkDesubChildren certSigmaS10Tbl st_3291 A0 0 F 0 d975_l0 = true := checkDesubChildren_cons_of d986_ok d975_l1_ok
private def d975 : DesubTree := BP 0 d975_l0
private theorem d975_ok : checkDesubTree certSigmaS10Tbl st_3291 A0 d975 = true := checkDesubTree_branchP_of rfl d975_l0_ok
private theorem st_3291_ok : ∃ st mv, certSigmaS10Tbl.get 3291 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3291) (mv := MD d975) rfl (checkSigmaMove_desub_of rfl d975_ok)

private def sl8 : List SigmaMove := [
  (MD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DN (SW 3713 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3714 0 0 0 0 [1,0,2,4,3]))]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 3292 sl8 = true := rfl

private def st_3293 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d987_tl : List DesubTree := []
private theorem d987_tl_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 11 d987_tl = true := rfl
private def d988_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d988_tl_ok : checkDesubChildren certSigmaS10Tbl st_3293 (A0.setS 0 10) 1 F 2 d988_tl = true := rfl
private def d989_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DL 7),(DG 6 0),(BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(BP 2 [(DG 3 1),(DN (SW 757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d989_tl_ok : checkDesubChildren certSigmaS10Tbl st_3293 ((A0.setS 0 10).setP 1 1) 2 T 0 d989_tl = true := rfl
private def d989 : DesubTree := BS 2 d989_tl
private theorem d989_ok : checkDesubTree certSigmaS10Tbl st_3293 ((A0.setS 0 10).setP 1 1) d989 = true := checkDesubTree_branchS_of rfl d989_tl_ok
private def d988_l1 : List DesubTree := d989 :: d988_tl
private theorem d988_l1_ok : checkDesubChildren certSigmaS10Tbl st_3293 (A0.setS 0 10) 1 F 1 d988_l1 = true := checkDesubChildren_cons_of d989_ok d988_tl_ok
private def d990 : DesubTree := (DG 2 1)
private theorem d990_ok : checkDesubTree certSigmaS10Tbl st_3293 ((A0.setS 0 10).setP 1 0) d990 = true := rfl
private def d988_l0 : List DesubTree := d990 :: d988_l1
private theorem d988_l0_ok : checkDesubChildren certSigmaS10Tbl st_3293 (A0.setS 0 10) 1 F 0 d988_l0 = true := checkDesubChildren_cons_of d990_ok d988_l1_ok
private def d988 : DesubTree := BP 1 d988_l0
private theorem d988_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 10) d988 = true := checkDesubTree_branchP_of rfl d988_l0_ok
private def d987_l10 : List DesubTree := d988 :: d987_tl
private theorem d987_l10_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 10 d987_l10 = true := checkDesubChildren_cons_of d988_ok d987_tl_ok
private def d991 : DesubTree := (DL 0)
private theorem d991_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 9) d991 = true := rfl
private def d987_l9 : List DesubTree := d991 :: d987_l10
private theorem d987_l9_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 9 d987_l9 = true := checkDesubChildren_cons_of d991_ok d987_l10_ok
private def d992 : DesubTree := (DL 0)
private theorem d992_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 8) d992 = true := rfl
private def d987_l8 : List DesubTree := d992 :: d987_l9
private theorem d987_l8_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 8 d987_l8 = true := checkDesubChildren_cons_of d992_ok d987_l9_ok
private def d993 : DesubTree := (DL 0)
private theorem d993_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 7) d993 = true := rfl
private def d987_l7 : List DesubTree := d993 :: d987_l8
private theorem d987_l7_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 7 d987_l7 = true := checkDesubChildren_cons_of d993_ok d987_l8_ok
private def d994 : DesubTree := (DL 0)
private theorem d994_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 6) d994 = true := rfl
private def d987_l6 : List DesubTree := d994 :: d987_l7
private theorem d987_l6_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 6 d987_l6 = true := checkDesubChildren_cons_of d994_ok d987_l7_ok
private def d995 : DesubTree := (DL 0)
private theorem d995_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 5) d995 = true := rfl
private def d987_l5 : List DesubTree := d995 :: d987_l6
private theorem d987_l5_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 5 d987_l5 = true := checkDesubChildren_cons_of d995_ok d987_l6_ok
private def d996 : DesubTree := (DL 0)
private theorem d996_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 4) d996 = true := rfl
private def d987_l4 : List DesubTree := d996 :: d987_l5
private theorem d987_l4_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 4 d987_l4 = true := checkDesubChildren_cons_of d996_ok d987_l5_ok
private def d997 : DesubTree := (DL 0)
private theorem d997_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 3) d997 = true := rfl
private def d987_l3 : List DesubTree := d997 :: d987_l4
private theorem d987_l3_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 3 d987_l3 = true := checkDesubChildren_cons_of d997_ok d987_l4_ok
private def d998 : DesubTree := (DL 0)
private theorem d998_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 2) d998 = true := rfl
private def d987_l2 : List DesubTree := d998 :: d987_l3
private theorem d987_l2_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 2 d987_l2 = true := checkDesubChildren_cons_of d998_ok d987_l3_ok
private def d999 : DesubTree := (DL 0)
private theorem d999_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 1) d999 = true := rfl
private def d987_l1 : List DesubTree := d999 :: d987_l2
private theorem d987_l1_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 1 d987_l1 = true := checkDesubChildren_cons_of d999_ok d987_l2_ok
private def d1000 : DesubTree := (DL 0)
private theorem d1000_ok : checkDesubTree certSigmaS10Tbl st_3293 (A0.setS 0 0) d1000 = true := rfl
private def d987_l0 : List DesubTree := d1000 :: d987_l1
private theorem d987_l0_ok : checkDesubChildren certSigmaS10Tbl st_3293 A0 0 T 0 d987_l0 = true := checkDesubChildren_cons_of d1000_ok d987_l1_ok
private def d987 : DesubTree := BS 0 d987_l0
private theorem d987_ok : checkDesubTree certSigmaS10Tbl st_3293 A0 d987 = true := checkDesubTree_branchS_of rfl d987_l0_ok
private theorem st_3293_ok : ∃ st mv, certSigmaS10Tbl.get 3293 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3293) (mv := MD d987) rfl (checkSigmaMove_desub_of rfl d987_ok)

private def st_3294 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d1001_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DN (SW 758 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])]
private theorem d1001_tl_ok : checkDesubChildren certSigmaS10Tbl st_3294 A0 0 T 0 d1001_tl = true := rfl
private def d1001 : DesubTree := BS 0 d1001_tl
private theorem d1001_ok : checkDesubTree certSigmaS10Tbl st_3294 A0 d1001 = true := checkDesubTree_branchS_of rfl d1001_tl_ok
private theorem st_3294_ok : ∃ st mv, certSigmaS10Tbl.get 3294 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3294) (mv := MD d1001) rfl (checkSigmaMove_desub_of rfl d1001_ok)

private def st_3295 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F])] 3)
private def d1002_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DL 5),(DG 4 0),(BP 1 [(DG 4 1),(DN (SW 759 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d1002_tl_ok : checkDesubChildren certSigmaS10Tbl st_3295 A0 0 T 0 d1002_tl = true := rfl
private def d1002 : DesubTree := BS 0 d1002_tl
private theorem d1002_ok : checkDesubTree certSigmaS10Tbl st_3295 A0 d1002 = true := checkDesubTree_branchS_of rfl d1002_tl_ok
private theorem st_3295_ok : ∃ st mv, certSigmaS10Tbl.get 3295 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3295) (mv := MD d1002) rfl (checkSigmaMove_desub_of rfl d1002_ok)

private def st_3296 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 7)
private def d1003_tl : List DesubTree := [(DL 0)]
private theorem d1003_tl_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 10 d1003_tl = true := rfl
private def d1004_tl : List DesubTree := [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d1004_tl_ok : checkDesubChildren certSigmaS10Tbl st_3296 (A0.setS 0 9) 1 F 4 d1004_tl = true := rfl
private def d1005_tl : List DesubTree := [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DG 6 0)]
private theorem d1005_tl_ok : checkDesubChildren certSigmaS10Tbl st_3296 ((A0.setS 0 9).setP 1 3) 2 T 0 d1005_tl = true := rfl
private def d1005 : DesubTree := BS 2 d1005_tl
private theorem d1005_ok : checkDesubTree certSigmaS10Tbl st_3296 ((A0.setS 0 9).setP 1 3) d1005 = true := checkDesubTree_branchS_of rfl d1005_tl_ok
private def d1004_l3 : List DesubTree := d1005 :: d1004_tl
private theorem d1004_l3_ok : checkDesubChildren certSigmaS10Tbl st_3296 (A0.setS 0 9) 1 F 3 d1004_l3 = true := checkDesubChildren_cons_of d1005_ok d1004_tl_ok
private def d1006 : DesubTree := (DG 2 1)
private theorem d1006_ok : checkDesubTree certSigmaS10Tbl st_3296 ((A0.setS 0 9).setP 1 2) d1006 = true := rfl
private def d1004_l2 : List DesubTree := d1006 :: d1004_l3
private theorem d1004_l2_ok : checkDesubChildren certSigmaS10Tbl st_3296 (A0.setS 0 9) 1 F 2 d1004_l2 = true := checkDesubChildren_cons_of d1006_ok d1004_l3_ok
private def d1007 : DesubTree := (DG 2 1)
private theorem d1007_ok : checkDesubTree certSigmaS10Tbl st_3296 ((A0.setS 0 9).setP 1 1) d1007 = true := rfl
private def d1004_l1 : List DesubTree := d1007 :: d1004_l2
private theorem d1004_l1_ok : checkDesubChildren certSigmaS10Tbl st_3296 (A0.setS 0 9) 1 F 1 d1004_l1 = true := checkDesubChildren_cons_of d1007_ok d1004_l2_ok
private def d1008 : DesubTree := (DG 2 1)
private theorem d1008_ok : checkDesubTree certSigmaS10Tbl st_3296 ((A0.setS 0 9).setP 1 0) d1008 = true := rfl
private def d1004_l0 : List DesubTree := d1008 :: d1004_l1
private theorem d1004_l0_ok : checkDesubChildren certSigmaS10Tbl st_3296 (A0.setS 0 9) 1 F 0 d1004_l0 = true := checkDesubChildren_cons_of d1008_ok d1004_l1_ok
private def d1004 : DesubTree := BP 1 d1004_l0
private theorem d1004_ok : checkDesubTree certSigmaS10Tbl st_3296 (A0.setS 0 9) d1004 = true := checkDesubTree_branchP_of rfl d1004_l0_ok
private def d1003_l9 : List DesubTree := d1004 :: d1003_tl
private theorem d1003_l9_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 9 d1003_l9 = true := checkDesubChildren_cons_of d1004_ok d1003_tl_ok
private def d1009 : DesubTree := (DL 0)
private theorem d1009_ok : checkDesubTree certSigmaS10Tbl st_3296 (A0.setS 0 8) d1009 = true := rfl
private def d1003_l8 : List DesubTree := d1009 :: d1003_l9
private theorem d1003_l8_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 8 d1003_l8 = true := checkDesubChildren_cons_of d1009_ok d1003_l9_ok
private def d1010 : DesubTree := (DL 0)
private theorem d1010_ok : checkDesubTree certSigmaS10Tbl st_3296 (A0.setS 0 7) d1010 = true := rfl
private def d1003_l7 : List DesubTree := d1010 :: d1003_l8
private theorem d1003_l7_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 7 d1003_l7 = true := checkDesubChildren_cons_of d1010_ok d1003_l8_ok
private def d1011 : DesubTree := (DL 0)
private theorem d1011_ok : checkDesubTree certSigmaS10Tbl st_3296 (A0.setS 0 6) d1011 = true := rfl
private def d1003_l6 : List DesubTree := d1011 :: d1003_l7
private theorem d1003_l6_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 6 d1003_l6 = true := checkDesubChildren_cons_of d1011_ok d1003_l7_ok
private def d1012 : DesubTree := (DL 0)
private theorem d1012_ok : checkDesubTree certSigmaS10Tbl st_3296 (A0.setS 0 5) d1012 = true := rfl
private def d1003_l5 : List DesubTree := d1012 :: d1003_l6
private theorem d1003_l5_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 5 d1003_l5 = true := checkDesubChildren_cons_of d1012_ok d1003_l6_ok
private def d1013 : DesubTree := (DL 0)
private theorem d1013_ok : checkDesubTree certSigmaS10Tbl st_3296 (A0.setS 0 4) d1013 = true := rfl
private def d1003_l4 : List DesubTree := d1013 :: d1003_l5
private theorem d1003_l4_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 4 d1003_l4 = true := checkDesubChildren_cons_of d1013_ok d1003_l5_ok
private def d1014 : DesubTree := (DL 0)
private theorem d1014_ok : checkDesubTree certSigmaS10Tbl st_3296 (A0.setS 0 3) d1014 = true := rfl
private def d1003_l3 : List DesubTree := d1014 :: d1003_l4
private theorem d1003_l3_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 3 d1003_l3 = true := checkDesubChildren_cons_of d1014_ok d1003_l4_ok
private def d1015 : DesubTree := (DL 0)
private theorem d1015_ok : checkDesubTree certSigmaS10Tbl st_3296 (A0.setS 0 2) d1015 = true := rfl
private def d1003_l2 : List DesubTree := d1015 :: d1003_l3
private theorem d1003_l2_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 2 d1003_l2 = true := checkDesubChildren_cons_of d1015_ok d1003_l3_ok
private def d1016 : DesubTree := (DL 0)
private theorem d1016_ok : checkDesubTree certSigmaS10Tbl st_3296 (A0.setS 0 1) d1016 = true := rfl
private def d1003_l1 : List DesubTree := d1016 :: d1003_l2
private theorem d1003_l1_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 1 d1003_l1 = true := checkDesubChildren_cons_of d1016_ok d1003_l2_ok
private def d1017 : DesubTree := (DL 0)
private theorem d1017_ok : checkDesubTree certSigmaS10Tbl st_3296 (A0.setS 0 0) d1017 = true := rfl
private def d1003_l0 : List DesubTree := d1017 :: d1003_l1
private theorem d1003_l0_ok : checkDesubChildren certSigmaS10Tbl st_3296 A0 0 T 0 d1003_l0 = true := checkDesubChildren_cons_of d1017_ok d1003_l1_ok
private def d1003 : DesubTree := BS 0 d1003_l0
private theorem d1003_ok : checkDesubTree certSigmaS10Tbl st_3296 A0 d1003 = true := checkDesubTree_branchS_of rfl d1003_l0_ok
private theorem st_3296_ok : ∃ st mv, certSigmaS10Tbl.get 3296 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3296) (mv := MD d1003) rfl (checkSigmaMove_desub_of rfl d1003_ok)

private def st_3297 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 3)
private def d1018_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1305 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d1018_tl_ok : checkDesubChildren certSigmaS10Tbl st_3297 A0 0 T 0 d1018_tl = true := rfl
private def d1018 : DesubTree := BS 0 d1018_tl
private theorem d1018_ok : checkDesubTree certSigmaS10Tbl st_3297 A0 d1018 = true := checkDesubTree_branchS_of rfl d1018_tl_ok
private theorem st_3297_ok : ∃ st mv, certSigmaS10Tbl.get 3297 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3297) (mv := MD d1018) rfl (checkSigmaMove_desub_of rfl d1018_ok)

private def st_3298 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 3)
private def d1019_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 1 [(DG 4 1),(DG 4 1),(DG 4 1),(DN (SW 3666 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 4 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]
private theorem d1019_tl_ok : checkDesubChildren certSigmaS10Tbl st_3298 A0 0 T 0 d1019_tl = true := rfl
private def d1019 : DesubTree := BS 0 d1019_tl
private theorem d1019_ok : checkDesubTree certSigmaS10Tbl st_3298 A0 d1019 = true := checkDesubTree_branchS_of rfl d1019_tl_ok
private theorem st_3298_ok : ∃ st mv, certSigmaS10Tbl.get 3298 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3298) (mv := MD d1019) rfl (checkSigmaMove_desub_of rfl d1019_ok)

private def st_3299 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 3)
private def d1020_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 5),(DL 4),(DL 5),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 1413 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d1020_tl_ok : checkDesubChildren certSigmaS10Tbl st_3299 A0 0 T 0 d1020_tl = true := rfl
private def d1020 : DesubTree := BS 0 d1020_tl
private theorem d1020_ok : checkDesubTree certSigmaS10Tbl st_3299 A0 d1020 = true := checkDesubTree_branchS_of rfl d1020_tl_ok
private theorem st_3299_ok : ∃ st mv, certSigmaS10Tbl.get 3299 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3299) (mv := MD d1020) rfl (checkSigmaMove_desub_of rfl d1020_ok)

private def st_3300 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F]] [] [F])] 7)
private def d1021_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1021_tl_ok : checkDesubChildren certSigmaS10Tbl st_3300 A0 0 F 4 d1021_tl = true := rfl
private def d1022_tl : List DesubTree := [(DG 2 0)]
private theorem d1022_tl_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 10 d1022_tl = true := rfl
private def d1023_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d1023_tl_ok : checkDesubChildren certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 9) 2 F 0 d1023_tl = true := rfl
private def d1023 : DesubTree := BP 2 d1023_tl
private theorem d1023_ok : checkDesubTree certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 9) d1023 = true := checkDesubTree_branchP_of rfl d1023_tl_ok
private def d1022_l9 : List DesubTree := d1023 :: d1022_tl
private theorem d1022_l9_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 9 d1022_l9 = true := checkDesubChildren_cons_of d1023_ok d1022_tl_ok
private def d1024 : DesubTree := (DG 2 0)
private theorem d1024_ok : checkDesubTree certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 8) d1024 = true := rfl
private def d1022_l8 : List DesubTree := d1024 :: d1022_l9
private theorem d1022_l8_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 8 d1022_l8 = true := checkDesubChildren_cons_of d1024_ok d1022_l9_ok
private def d1025 : DesubTree := (DG 2 0)
private theorem d1025_ok : checkDesubTree certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 7) d1025 = true := rfl
private def d1022_l7 : List DesubTree := d1025 :: d1022_l8
private theorem d1022_l7_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 7 d1022_l7 = true := checkDesubChildren_cons_of d1025_ok d1022_l8_ok
private def d1026 : DesubTree := (DG 2 0)
private theorem d1026_ok : checkDesubTree certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 6) d1026 = true := rfl
private def d1022_l6 : List DesubTree := d1026 :: d1022_l7
private theorem d1022_l6_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 6 d1022_l6 = true := checkDesubChildren_cons_of d1026_ok d1022_l7_ok
private def d1027 : DesubTree := (DG 2 0)
private theorem d1027_ok : checkDesubTree certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 5) d1027 = true := rfl
private def d1022_l5 : List DesubTree := d1027 :: d1022_l6
private theorem d1022_l5_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 5 d1022_l5 = true := checkDesubChildren_cons_of d1027_ok d1022_l6_ok
private def d1028 : DesubTree := (DG 2 0)
private theorem d1028_ok : checkDesubTree certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 4) d1028 = true := rfl
private def d1022_l4 : List DesubTree := d1028 :: d1022_l5
private theorem d1022_l4_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 4 d1022_l4 = true := checkDesubChildren_cons_of d1028_ok d1022_l5_ok
private def d1029 : DesubTree := (DG 2 0)
private theorem d1029_ok : checkDesubTree certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 3) d1029 = true := rfl
private def d1022_l3 : List DesubTree := d1029 :: d1022_l4
private theorem d1022_l3_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 3 d1022_l3 = true := checkDesubChildren_cons_of d1029_ok d1022_l4_ok
private def d1030 : DesubTree := (DG 2 0)
private theorem d1030_ok : checkDesubTree certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 2) d1030 = true := rfl
private def d1022_l2 : List DesubTree := d1030 :: d1022_l3
private theorem d1022_l2_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 2 d1022_l2 = true := checkDesubChildren_cons_of d1030_ok d1022_l3_ok
private def d1031 : DesubTree := (DG 2 0)
private theorem d1031_ok : checkDesubTree certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 1) d1031 = true := rfl
private def d1022_l1 : List DesubTree := d1031 :: d1022_l2
private theorem d1022_l1_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 1 d1022_l1 = true := checkDesubChildren_cons_of d1031_ok d1022_l2_ok
private def d1032 : DesubTree := (DG 2 0)
private theorem d1032_ok : checkDesubTree certSigmaS10Tbl st_3300 ((A0.setP 0 3).setS 1 0) d1032 = true := rfl
private def d1022_l0 : List DesubTree := d1032 :: d1022_l1
private theorem d1022_l0_ok : checkDesubChildren certSigmaS10Tbl st_3300 (A0.setP 0 3) 1 T 0 d1022_l0 = true := checkDesubChildren_cons_of d1032_ok d1022_l1_ok
private def d1022 : DesubTree := BS 1 d1022_l0
private theorem d1022_ok : checkDesubTree certSigmaS10Tbl st_3300 (A0.setP 0 3) d1022 = true := checkDesubTree_branchS_of rfl d1022_l0_ok
private def d1021_l3 : List DesubTree := d1022 :: d1021_tl
private theorem d1021_l3_ok : checkDesubChildren certSigmaS10Tbl st_3300 A0 0 F 3 d1021_l3 = true := checkDesubChildren_cons_of d1022_ok d1021_tl_ok
private def d1033 : DesubTree := (DR 0)
private theorem d1033_ok : checkDesubTree certSigmaS10Tbl st_3300 (A0.setP 0 2) d1033 = true := rfl
private def d1021_l2 : List DesubTree := d1033 :: d1021_l3
private theorem d1021_l2_ok : checkDesubChildren certSigmaS10Tbl st_3300 A0 0 F 2 d1021_l2 = true := checkDesubChildren_cons_of d1033_ok d1021_l3_ok
private def d1034 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)])
private theorem d1034_ok : checkDesubTree certSigmaS10Tbl st_3300 (A0.setP 0 1) d1034 = true := rfl
private def d1021_l1 : List DesubTree := d1034 :: d1021_l2
private theorem d1021_l1_ok : checkDesubChildren certSigmaS10Tbl st_3300 A0 0 F 1 d1021_l1 = true := checkDesubChildren_cons_of d1034_ok d1021_l2_ok
private def d1035 : DesubTree := (DR 0)
private theorem d1035_ok : checkDesubTree certSigmaS10Tbl st_3300 (A0.setP 0 0) d1035 = true := rfl
private def d1021_l0 : List DesubTree := d1035 :: d1021_l1
private theorem d1021_l0_ok : checkDesubChildren certSigmaS10Tbl st_3300 A0 0 F 0 d1021_l0 = true := checkDesubChildren_cons_of d1035_ok d1021_l1_ok
private def d1021 : DesubTree := BP 0 d1021_l0
private theorem d1021_ok : checkDesubTree certSigmaS10Tbl st_3300 A0 d1021 = true := checkDesubTree_branchP_of rfl d1021_l0_ok
private theorem st_3300_ok : ∃ st mv, certSigmaS10Tbl.get 3300 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3300) (mv := MD d1021) rfl (checkSigmaMove_desub_of rfl d1021_ok)

private def st_3301 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 3)
private def d1036_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 3 1),(DG 3 1),(DG 3 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 1),(DR 0),(DN (SW 3683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0)]
private theorem d1036_tl_ok : checkDesubChildren certSigmaS10Tbl st_3301 A0 0 T 0 d1036_tl = true := rfl
private def d1036 : DesubTree := BS 0 d1036_tl
private theorem d1036_ok : checkDesubTree certSigmaS10Tbl st_3301 A0 d1036 = true := checkDesubTree_branchS_of rfl d1036_tl_ok
private theorem st_3301_ok : ∃ st mv, certSigmaS10Tbl.get 3301 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3301) (mv := MD d1036) rfl (checkSigmaMove_desub_of rfl d1036_ok)

private def st_3302 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d1037_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1037_tl_ok : checkDesubChildren certSigmaS10Tbl st_3302 A0 0 F 1 d1037_tl = true := rfl
private def d1038_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d1038_tl_ok : checkDesubChildren certSigmaS10Tbl st_3302 (A0.setP 0 0) 1 T 6 d1038_tl = true := rfl
private def d1039_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d1039_tl_ok : checkDesubChildren certSigmaS10Tbl st_3302 ((A0.setP 0 0).setS 1 5) 2 F 1 d1039_tl = true := rfl
private def d1040_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 766 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d1040_tl_ok : checkDesubChildren certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d1040_tl = true := rfl
private def d1041 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 762 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d1041_ok : checkDesubTree certSigmaS10Tbl st_3302 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d1041 = true := rfl
private def d1040_l3 : List DesubTree := d1041 :: d1040_tl
private theorem d1040_l3_ok : checkDesubChildren certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d1040_l3 = true := checkDesubChildren_cons_of d1041_ok d1040_tl_ok
private def d1042 : DesubTree := (DL 0)
private theorem d1042_ok : checkDesubTree certSigmaS10Tbl st_3302 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d1042 = true := rfl
private def d1040_l2 : List DesubTree := d1042 :: d1040_l3
private theorem d1040_l2_ok : checkDesubChildren certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d1040_l2 = true := checkDesubChildren_cons_of d1042_ok d1040_l3_ok
private def d1043 : DesubTree := (DL 0)
private theorem d1043_ok : checkDesubTree certSigmaS10Tbl st_3302 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d1043 = true := rfl
private def d1040_l1 : List DesubTree := d1043 :: d1040_l2
private theorem d1040_l1_ok : checkDesubChildren certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d1040_l1 = true := checkDesubChildren_cons_of d1043_ok d1040_l2_ok
private def d1044 : DesubTree := (DL 0)
private theorem d1044_ok : checkDesubTree certSigmaS10Tbl st_3302 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d1044 = true := rfl
private def d1040_l0 : List DesubTree := d1044 :: d1040_l1
private theorem d1040_l0_ok : checkDesubChildren certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d1040_l0 = true := checkDesubChildren_cons_of d1044_ok d1040_l1_ok
private def d1040 : DesubTree := BS 0 d1040_l0
private theorem d1040_ok : checkDesubTree certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 5).setP 2 0) d1040 = true := checkDesubTree_branchS_of rfl d1040_l0_ok
private def d1039_l0 : List DesubTree := d1040 :: d1039_tl
private theorem d1039_l0_ok : checkDesubChildren certSigmaS10Tbl st_3302 ((A0.setP 0 0).setS 1 5) 2 F 0 d1039_l0 = true := checkDesubChildren_cons_of d1040_ok d1039_tl_ok
private def d1039 : DesubTree := BP 2 d1039_l0
private theorem d1039_ok : checkDesubTree certSigmaS10Tbl st_3302 ((A0.setP 0 0).setS 1 5) d1039 = true := checkDesubTree_branchP_of rfl d1039_l0_ok
private def d1038_l5 : List DesubTree := d1039 :: d1038_tl
private theorem d1038_l5_ok : checkDesubChildren certSigmaS10Tbl st_3302 (A0.setP 0 0) 1 T 5 d1038_l5 = true := checkDesubChildren_cons_of d1039_ok d1038_tl_ok
private def d1045 : DesubTree := (DG 2 0)
private theorem d1045_ok : checkDesubTree certSigmaS10Tbl st_3302 ((A0.setP 0 0).setS 1 4) d1045 = true := rfl
private def d1038_l4 : List DesubTree := d1045 :: d1038_l5
private theorem d1038_l4_ok : checkDesubChildren certSigmaS10Tbl st_3302 (A0.setP 0 0) 1 T 4 d1038_l4 = true := checkDesubChildren_cons_of d1045_ok d1038_l5_ok
private def d1046_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d1046_tl_ok : checkDesubChildren certSigmaS10Tbl st_3302 ((A0.setP 0 0).setS 1 3) 2 F 1 d1046_tl = true := rfl
private def d1047_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 765 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 767 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]
private theorem d1047_tl_ok : checkDesubChildren certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d1047_tl = true := rfl
private def d1048 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d1048_ok : checkDesubTree certSigmaS10Tbl st_3302 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d1048 = true := rfl
private def d1047_l3 : List DesubTree := d1048 :: d1047_tl
private theorem d1047_l3_ok : checkDesubChildren certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d1047_l3 = true := checkDesubChildren_cons_of d1048_ok d1047_tl_ok
private def d1049 : DesubTree := (DL 0)
private theorem d1049_ok : checkDesubTree certSigmaS10Tbl st_3302 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d1049 = true := rfl
private def d1047_l2 : List DesubTree := d1049 :: d1047_l3
private theorem d1047_l2_ok : checkDesubChildren certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d1047_l2 = true := checkDesubChildren_cons_of d1049_ok d1047_l3_ok
private def d1050 : DesubTree := (DL 0)
private theorem d1050_ok : checkDesubTree certSigmaS10Tbl st_3302 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d1050 = true := rfl
private def d1047_l1 : List DesubTree := d1050 :: d1047_l2
private theorem d1047_l1_ok : checkDesubChildren certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d1047_l1 = true := checkDesubChildren_cons_of d1050_ok d1047_l2_ok
private def d1051 : DesubTree := (DL 0)
private theorem d1051_ok : checkDesubTree certSigmaS10Tbl st_3302 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d1051 = true := rfl
private def d1047_l0 : List DesubTree := d1051 :: d1047_l1
private theorem d1047_l0_ok : checkDesubChildren certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d1047_l0 = true := checkDesubChildren_cons_of d1051_ok d1047_l1_ok
private def d1047 : DesubTree := BS 0 d1047_l0
private theorem d1047_ok : checkDesubTree certSigmaS10Tbl st_3302 (((A0.setP 0 0).setS 1 3).setP 2 0) d1047 = true := checkDesubTree_branchS_of rfl d1047_l0_ok
private def d1046_l0 : List DesubTree := d1047 :: d1046_tl
private theorem d1046_l0_ok : checkDesubChildren certSigmaS10Tbl st_3302 ((A0.setP 0 0).setS 1 3) 2 F 0 d1046_l0 = true := checkDesubChildren_cons_of d1047_ok d1046_tl_ok
private def d1046 : DesubTree := BP 2 d1046_l0
private theorem d1046_ok : checkDesubTree certSigmaS10Tbl st_3302 ((A0.setP 0 0).setS 1 3) d1046 = true := checkDesubTree_branchP_of rfl d1046_l0_ok
private def d1038_l3 : List DesubTree := d1046 :: d1038_l4
private theorem d1038_l3_ok : checkDesubChildren certSigmaS10Tbl st_3302 (A0.setP 0 0) 1 T 3 d1038_l3 = true := checkDesubChildren_cons_of d1046_ok d1038_l4_ok
private def d1052 : DesubTree := (DG 2 0)
private theorem d1052_ok : checkDesubTree certSigmaS10Tbl st_3302 ((A0.setP 0 0).setS 1 2) d1052 = true := rfl
private def d1038_l2 : List DesubTree := d1052 :: d1038_l3
private theorem d1038_l2_ok : checkDesubChildren certSigmaS10Tbl st_3302 (A0.setP 0 0) 1 T 2 d1038_l2 = true := checkDesubChildren_cons_of d1052_ok d1038_l3_ok
private def d1053 : DesubTree := (DG 2 0)
private theorem d1053_ok : checkDesubTree certSigmaS10Tbl st_3302 ((A0.setP 0 0).setS 1 1) d1053 = true := rfl
private def d1038_l1 : List DesubTree := d1053 :: d1038_l2
private theorem d1038_l1_ok : checkDesubChildren certSigmaS10Tbl st_3302 (A0.setP 0 0) 1 T 1 d1038_l1 = true := checkDesubChildren_cons_of d1053_ok d1038_l2_ok
private def d1054 : DesubTree := (DG 2 0)
private theorem d1054_ok : checkDesubTree certSigmaS10Tbl st_3302 ((A0.setP 0 0).setS 1 0) d1054 = true := rfl
private def d1038_l0 : List DesubTree := d1054 :: d1038_l1
private theorem d1038_l0_ok : checkDesubChildren certSigmaS10Tbl st_3302 (A0.setP 0 0) 1 T 0 d1038_l0 = true := checkDesubChildren_cons_of d1054_ok d1038_l1_ok
private def d1038 : DesubTree := BS 1 d1038_l0
private theorem d1038_ok : checkDesubTree certSigmaS10Tbl st_3302 (A0.setP 0 0) d1038 = true := checkDesubTree_branchS_of rfl d1038_l0_ok
private def d1037_l0 : List DesubTree := d1038 :: d1037_tl
private theorem d1037_l0_ok : checkDesubChildren certSigmaS10Tbl st_3302 A0 0 F 0 d1037_l0 = true := checkDesubChildren_cons_of d1038_ok d1037_tl_ok
private def d1037 : DesubTree := BP 0 d1037_l0
private theorem d1037_ok : checkDesubTree certSigmaS10Tbl st_3302 A0 d1037 = true := checkDesubTree_branchP_of rfl d1037_l0_ok
private theorem st_3302_ok : ∃ st mv, certSigmaS10Tbl.get 3302 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3302) (mv := MD d1037) rfl (checkSigmaMove_desub_of rfl d1037_ok)

private def st_3303 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d1055_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1055_tl_ok : checkDesubChildren certSigmaS10Tbl st_3303 A0 0 F 1 d1055_tl = true := rfl
private def d1056_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3651 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3652 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1056_tl_ok : checkDesubChildren certSigmaS10Tbl st_3303 (A0.setP 0 0) 0 T 4 d1056_tl = true := rfl
private def d1057 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3649 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3650 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1057_ok : checkDesubTree certSigmaS10Tbl st_3303 ((A0.setP 0 0).setS 0 3) d1057 = true := rfl
private def d1056_l3 : List DesubTree := d1057 :: d1056_tl
private theorem d1056_l3_ok : checkDesubChildren certSigmaS10Tbl st_3303 (A0.setP 0 0) 0 T 3 d1056_l3 = true := checkDesubChildren_cons_of d1057_ok d1056_tl_ok
private def d1058 : DesubTree := (DL 0)
private theorem d1058_ok : checkDesubTree certSigmaS10Tbl st_3303 ((A0.setP 0 0).setS 0 2) d1058 = true := rfl
private def d1056_l2 : List DesubTree := d1058 :: d1056_l3
private theorem d1056_l2_ok : checkDesubChildren certSigmaS10Tbl st_3303 (A0.setP 0 0) 0 T 2 d1056_l2 = true := checkDesubChildren_cons_of d1058_ok d1056_l3_ok
private def d1059 : DesubTree := (DL 0)
private theorem d1059_ok : checkDesubTree certSigmaS10Tbl st_3303 ((A0.setP 0 0).setS 0 1) d1059 = true := rfl
private def d1056_l1 : List DesubTree := d1059 :: d1056_l2
private theorem d1056_l1_ok : checkDesubChildren certSigmaS10Tbl st_3303 (A0.setP 0 0) 0 T 1 d1056_l1 = true := checkDesubChildren_cons_of d1059_ok d1056_l2_ok
private def d1060 : DesubTree := (DL 0)
private theorem d1060_ok : checkDesubTree certSigmaS10Tbl st_3303 ((A0.setP 0 0).setS 0 0) d1060 = true := rfl
private def d1056_l0 : List DesubTree := d1060 :: d1056_l1
private theorem d1056_l0_ok : checkDesubChildren certSigmaS10Tbl st_3303 (A0.setP 0 0) 0 T 0 d1056_l0 = true := checkDesubChildren_cons_of d1060_ok d1056_l1_ok
private def d1056 : DesubTree := BS 0 d1056_l0
private theorem d1056_ok : checkDesubTree certSigmaS10Tbl st_3303 (A0.setP 0 0) d1056 = true := checkDesubTree_branchS_of rfl d1056_l0_ok
private def d1055_l0 : List DesubTree := d1056 :: d1055_tl
private theorem d1055_l0_ok : checkDesubChildren certSigmaS10Tbl st_3303 A0 0 F 0 d1055_l0 = true := checkDesubChildren_cons_of d1056_ok d1055_tl_ok
private def d1055 : DesubTree := BP 0 d1055_l0
private theorem d1055_ok : checkDesubTree certSigmaS10Tbl st_3303 A0 d1055 = true := checkDesubTree_branchP_of rfl d1055_l0_ok
private theorem st_3303_ok : ∃ st mv, certSigmaS10Tbl.get 3303 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3303) (mv := MD d1055) rfl (checkSigmaMove_desub_of rfl d1055_ok)

private def st_3304 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d1061_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1061_tl_ok : checkDesubChildren certSigmaS10Tbl st_3304 A0 0 F 1 d1061_tl = true := rfl
private def d1062_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 770 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 772 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1062_tl_ok : checkDesubChildren certSigmaS10Tbl st_3304 (A0.setP 0 0) 1 T 4 d1062_tl = true := rfl
private def d1063 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 769 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 771 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1063_ok : checkDesubTree certSigmaS10Tbl st_3304 ((A0.setP 0 0).setS 1 3) d1063 = true := rfl
private def d1062_l3 : List DesubTree := d1063 :: d1062_tl
private theorem d1062_l3_ok : checkDesubChildren certSigmaS10Tbl st_3304 (A0.setP 0 0) 1 T 3 d1062_l3 = true := checkDesubChildren_cons_of d1063_ok d1062_tl_ok
private def d1064 : DesubTree := (DG 3 0)
private theorem d1064_ok : checkDesubTree certSigmaS10Tbl st_3304 ((A0.setP 0 0).setS 1 2) d1064 = true := rfl
private def d1062_l2 : List DesubTree := d1064 :: d1062_l3
private theorem d1062_l2_ok : checkDesubChildren certSigmaS10Tbl st_3304 (A0.setP 0 0) 1 T 2 d1062_l2 = true := checkDesubChildren_cons_of d1064_ok d1062_l3_ok
private def d1065 : DesubTree := (DG 3 0)
private theorem d1065_ok : checkDesubTree certSigmaS10Tbl st_3304 ((A0.setP 0 0).setS 1 1) d1065 = true := rfl
private def d1062_l1 : List DesubTree := d1065 :: d1062_l2
private theorem d1062_l1_ok : checkDesubChildren certSigmaS10Tbl st_3304 (A0.setP 0 0) 1 T 1 d1062_l1 = true := checkDesubChildren_cons_of d1065_ok d1062_l2_ok
private def d1066 : DesubTree := (DG 3 0)
private theorem d1066_ok : checkDesubTree certSigmaS10Tbl st_3304 ((A0.setP 0 0).setS 1 0) d1066 = true := rfl
private def d1062_l0 : List DesubTree := d1066 :: d1062_l1
private theorem d1062_l0_ok : checkDesubChildren certSigmaS10Tbl st_3304 (A0.setP 0 0) 1 T 0 d1062_l0 = true := checkDesubChildren_cons_of d1066_ok d1062_l1_ok
private def d1062 : DesubTree := BS 1 d1062_l0
private theorem d1062_ok : checkDesubTree certSigmaS10Tbl st_3304 (A0.setP 0 0) d1062 = true := checkDesubTree_branchS_of rfl d1062_l0_ok
private def d1061_l0 : List DesubTree := d1062 :: d1061_tl
private theorem d1061_l0_ok : checkDesubChildren certSigmaS10Tbl st_3304 A0 0 F 0 d1061_l0 = true := checkDesubChildren_cons_of d1062_ok d1061_tl_ok
private def d1061 : DesubTree := BP 0 d1061_l0
private theorem d1061_ok : checkDesubTree certSigmaS10Tbl st_3304 A0 d1061 = true := checkDesubTree_branchP_of rfl d1061_l0_ok
private theorem st_3304_ok : ∃ st mv, certSigmaS10Tbl.get 3304 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3304) (mv := MD d1061) rfl (checkSigmaMove_desub_of rfl d1061_ok)

private def sl9 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3653 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3654 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 3305 sl9 = true := rfl

private def st_3306 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d1067_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(BP 0 [(DN (SW 773 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1067_tl_ok : checkDesubChildren certSigmaS10Tbl st_3306 A0 0 T 0 d1067_tl = true := rfl
private def d1067 : DesubTree := BS 0 d1067_tl
private theorem d1067_ok : checkDesubTree certSigmaS10Tbl st_3306 A0 d1067 = true := checkDesubTree_branchS_of rfl d1067_tl_ok
private theorem st_3306_ok : ∃ st mv, certSigmaS10Tbl.get 3306 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3306) (mv := MD d1067) rfl (checkSigmaMove_desub_of rfl d1067_ok)

private def st_3307 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d1068_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1068_tl_ok : checkDesubChildren certSigmaS10Tbl st_3307 A0 0 F 1 d1068_tl = true := rfl
private def d1069_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 754 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 756 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1069_tl_ok : checkDesubChildren certSigmaS10Tbl st_3307 (A0.setP 0 0) 1 T 4 d1069_tl = true := rfl
private def d1070 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 753 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 755 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1070_ok : checkDesubTree certSigmaS10Tbl st_3307 ((A0.setP 0 0).setS 1 3) d1070 = true := rfl
private def d1069_l3 : List DesubTree := d1070 :: d1069_tl
private theorem d1069_l3_ok : checkDesubChildren certSigmaS10Tbl st_3307 (A0.setP 0 0) 1 T 3 d1069_l3 = true := checkDesubChildren_cons_of d1070_ok d1069_tl_ok
private def d1071 : DesubTree := (DG 3 0)
private theorem d1071_ok : checkDesubTree certSigmaS10Tbl st_3307 ((A0.setP 0 0).setS 1 2) d1071 = true := rfl
private def d1069_l2 : List DesubTree := d1071 :: d1069_l3
private theorem d1069_l2_ok : checkDesubChildren certSigmaS10Tbl st_3307 (A0.setP 0 0) 1 T 2 d1069_l2 = true := checkDesubChildren_cons_of d1071_ok d1069_l3_ok
private def d1072 : DesubTree := (DG 3 0)
private theorem d1072_ok : checkDesubTree certSigmaS10Tbl st_3307 ((A0.setP 0 0).setS 1 1) d1072 = true := rfl
private def d1069_l1 : List DesubTree := d1072 :: d1069_l2
private theorem d1069_l1_ok : checkDesubChildren certSigmaS10Tbl st_3307 (A0.setP 0 0) 1 T 1 d1069_l1 = true := checkDesubChildren_cons_of d1072_ok d1069_l2_ok
private def d1073 : DesubTree := (DG 3 0)
private theorem d1073_ok : checkDesubTree certSigmaS10Tbl st_3307 ((A0.setP 0 0).setS 1 0) d1073 = true := rfl
private def d1069_l0 : List DesubTree := d1073 :: d1069_l1
private theorem d1069_l0_ok : checkDesubChildren certSigmaS10Tbl st_3307 (A0.setP 0 0) 1 T 0 d1069_l0 = true := checkDesubChildren_cons_of d1073_ok d1069_l1_ok
private def d1069 : DesubTree := BS 1 d1069_l0
private theorem d1069_ok : checkDesubTree certSigmaS10Tbl st_3307 (A0.setP 0 0) d1069 = true := checkDesubTree_branchS_of rfl d1069_l0_ok
private def d1068_l0 : List DesubTree := d1069 :: d1068_tl
private theorem d1068_l0_ok : checkDesubChildren certSigmaS10Tbl st_3307 A0 0 F 0 d1068_l0 = true := checkDesubChildren_cons_of d1069_ok d1068_tl_ok
private def d1068 : DesubTree := BP 0 d1068_l0
private theorem d1068_ok : checkDesubTree certSigmaS10Tbl st_3307 A0 d1068 = true := checkDesubTree_branchP_of rfl d1068_l0_ok
private theorem st_3307_ok : ∃ st mv, certSigmaS10Tbl.get 3307 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3307) (mv := MD d1068) rfl (checkSigmaMove_desub_of rfl d1068_ok)

private def sl10 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3655 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3656 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 3308 sl10 = true := rfl

private def st_3309 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d1074_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(BP 0 [(DN (SW 760 0 1 0 0 [0,1,2,3,4,5,6,7])),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1074_tl_ok : checkDesubChildren certSigmaS10Tbl st_3309 A0 0 T 0 d1074_tl = true := rfl
private def d1074 : DesubTree := BS 0 d1074_tl
private theorem d1074_ok : checkDesubTree certSigmaS10Tbl st_3309 A0 d1074 = true := checkDesubTree_branchS_of rfl d1074_tl_ok
private theorem st_3309_ok : ∃ st mv, certSigmaS10Tbl.get 3309 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3309) (mv := MD d1074) rfl (checkSigmaMove_desub_of rfl d1074_ok)

private def st_3310 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d1075_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1075_tl_ok : checkDesubChildren certSigmaS10Tbl st_3310 A0 0 F 1 d1075_tl = true := rfl
private def d1076_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d1076_tl_ok : checkDesubChildren certSigmaS10Tbl st_3310 (A0.setP 0 0) 1 T 6 d1076_tl = true := rfl
private def d1077_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d1077_tl_ok : checkDesubChildren certSigmaS10Tbl st_3310 ((A0.setP 0 0).setS 1 5) 2 F 1 d1077_tl = true := rfl
private def d1078_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 3659 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3661 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1078_tl_ok : checkDesubChildren certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d1078_tl = true := rfl
private def d1079 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 884 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 3658 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d1079_ok : checkDesubTree certSigmaS10Tbl st_3310 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d1079 = true := rfl
private def d1078_l3 : List DesubTree := d1079 :: d1078_tl
private theorem d1078_l3_ok : checkDesubChildren certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d1078_l3 = true := checkDesubChildren_cons_of d1079_ok d1078_tl_ok
private def d1080 : DesubTree := (DL 0)
private theorem d1080_ok : checkDesubTree certSigmaS10Tbl st_3310 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d1080 = true := rfl
private def d1078_l2 : List DesubTree := d1080 :: d1078_l3
private theorem d1078_l2_ok : checkDesubChildren certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d1078_l2 = true := checkDesubChildren_cons_of d1080_ok d1078_l3_ok
private def d1081 : DesubTree := (DL 0)
private theorem d1081_ok : checkDesubTree certSigmaS10Tbl st_3310 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d1081 = true := rfl
private def d1078_l1 : List DesubTree := d1081 :: d1078_l2
private theorem d1078_l1_ok : checkDesubChildren certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d1078_l1 = true := checkDesubChildren_cons_of d1081_ok d1078_l2_ok
private def d1082 : DesubTree := (DL 0)
private theorem d1082_ok : checkDesubTree certSigmaS10Tbl st_3310 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d1082 = true := rfl
private def d1078_l0 : List DesubTree := d1082 :: d1078_l1
private theorem d1078_l0_ok : checkDesubChildren certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d1078_l0 = true := checkDesubChildren_cons_of d1082_ok d1078_l1_ok
private def d1078 : DesubTree := BS 0 d1078_l0
private theorem d1078_ok : checkDesubTree certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 5).setP 2 0) d1078 = true := checkDesubTree_branchS_of rfl d1078_l0_ok
private def d1077_l0 : List DesubTree := d1078 :: d1077_tl
private theorem d1077_l0_ok : checkDesubChildren certSigmaS10Tbl st_3310 ((A0.setP 0 0).setS 1 5) 2 F 0 d1077_l0 = true := checkDesubChildren_cons_of d1078_ok d1077_tl_ok
private def d1077 : DesubTree := BP 2 d1077_l0
private theorem d1077_ok : checkDesubTree certSigmaS10Tbl st_3310 ((A0.setP 0 0).setS 1 5) d1077 = true := checkDesubTree_branchP_of rfl d1077_l0_ok
private def d1076_l5 : List DesubTree := d1077 :: d1076_tl
private theorem d1076_l5_ok : checkDesubChildren certSigmaS10Tbl st_3310 (A0.setP 0 0) 1 T 5 d1076_l5 = true := checkDesubChildren_cons_of d1077_ok d1076_tl_ok
private def d1083 : DesubTree := (DG 2 0)
private theorem d1083_ok : checkDesubTree certSigmaS10Tbl st_3310 ((A0.setP 0 0).setS 1 4) d1083 = true := rfl
private def d1076_l4 : List DesubTree := d1083 :: d1076_l5
private theorem d1076_l4_ok : checkDesubChildren certSigmaS10Tbl st_3310 (A0.setP 0 0) 1 T 4 d1076_l4 = true := checkDesubChildren_cons_of d1083_ok d1076_l5_ok
private def d1084_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d1084_tl_ok : checkDesubChildren certSigmaS10Tbl st_3310 ((A0.setP 0 0).setS 1 3) 2 F 1 d1084_tl = true := rfl
private def d1085_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 900 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 3660 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1085_tl_ok : checkDesubChildren certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d1085_tl = true := rfl
private def d1086 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 3657 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d1086_ok : checkDesubTree certSigmaS10Tbl st_3310 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d1086 = true := rfl
private def d1085_l3 : List DesubTree := d1086 :: d1085_tl
private theorem d1085_l3_ok : checkDesubChildren certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d1085_l3 = true := checkDesubChildren_cons_of d1086_ok d1085_tl_ok
private def d1087 : DesubTree := (DL 0)
private theorem d1087_ok : checkDesubTree certSigmaS10Tbl st_3310 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d1087 = true := rfl
private def d1085_l2 : List DesubTree := d1087 :: d1085_l3
private theorem d1085_l2_ok : checkDesubChildren certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d1085_l2 = true := checkDesubChildren_cons_of d1087_ok d1085_l3_ok
private def d1088 : DesubTree := (DL 0)
private theorem d1088_ok : checkDesubTree certSigmaS10Tbl st_3310 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d1088 = true := rfl
private def d1085_l1 : List DesubTree := d1088 :: d1085_l2
private theorem d1085_l1_ok : checkDesubChildren certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d1085_l1 = true := checkDesubChildren_cons_of d1088_ok d1085_l2_ok
private def d1089 : DesubTree := (DL 0)
private theorem d1089_ok : checkDesubTree certSigmaS10Tbl st_3310 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d1089 = true := rfl
private def d1085_l0 : List DesubTree := d1089 :: d1085_l1
private theorem d1085_l0_ok : checkDesubChildren certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d1085_l0 = true := checkDesubChildren_cons_of d1089_ok d1085_l1_ok
private def d1085 : DesubTree := BS 0 d1085_l0
private theorem d1085_ok : checkDesubTree certSigmaS10Tbl st_3310 (((A0.setP 0 0).setS 1 3).setP 2 0) d1085 = true := checkDesubTree_branchS_of rfl d1085_l0_ok
private def d1084_l0 : List DesubTree := d1085 :: d1084_tl
private theorem d1084_l0_ok : checkDesubChildren certSigmaS10Tbl st_3310 ((A0.setP 0 0).setS 1 3) 2 F 0 d1084_l0 = true := checkDesubChildren_cons_of d1085_ok d1084_tl_ok
private def d1084 : DesubTree := BP 2 d1084_l0
private theorem d1084_ok : checkDesubTree certSigmaS10Tbl st_3310 ((A0.setP 0 0).setS 1 3) d1084 = true := checkDesubTree_branchP_of rfl d1084_l0_ok
private def d1076_l3 : List DesubTree := d1084 :: d1076_l4
private theorem d1076_l3_ok : checkDesubChildren certSigmaS10Tbl st_3310 (A0.setP 0 0) 1 T 3 d1076_l3 = true := checkDesubChildren_cons_of d1084_ok d1076_l4_ok
private def d1090 : DesubTree := (DG 2 0)
private theorem d1090_ok : checkDesubTree certSigmaS10Tbl st_3310 ((A0.setP 0 0).setS 1 2) d1090 = true := rfl
private def d1076_l2 : List DesubTree := d1090 :: d1076_l3
private theorem d1076_l2_ok : checkDesubChildren certSigmaS10Tbl st_3310 (A0.setP 0 0) 1 T 2 d1076_l2 = true := checkDesubChildren_cons_of d1090_ok d1076_l3_ok
private def d1091 : DesubTree := (DG 2 0)
private theorem d1091_ok : checkDesubTree certSigmaS10Tbl st_3310 ((A0.setP 0 0).setS 1 1) d1091 = true := rfl
private def d1076_l1 : List DesubTree := d1091 :: d1076_l2
private theorem d1076_l1_ok : checkDesubChildren certSigmaS10Tbl st_3310 (A0.setP 0 0) 1 T 1 d1076_l1 = true := checkDesubChildren_cons_of d1091_ok d1076_l2_ok
private def d1092 : DesubTree := (DG 2 0)
private theorem d1092_ok : checkDesubTree certSigmaS10Tbl st_3310 ((A0.setP 0 0).setS 1 0) d1092 = true := rfl
private def d1076_l0 : List DesubTree := d1092 :: d1076_l1
private theorem d1076_l0_ok : checkDesubChildren certSigmaS10Tbl st_3310 (A0.setP 0 0) 1 T 0 d1076_l0 = true := checkDesubChildren_cons_of d1092_ok d1076_l1_ok
private def d1076 : DesubTree := BS 1 d1076_l0
private theorem d1076_ok : checkDesubTree certSigmaS10Tbl st_3310 (A0.setP 0 0) d1076 = true := checkDesubTree_branchS_of rfl d1076_l0_ok
private def d1075_l0 : List DesubTree := d1076 :: d1075_tl
private theorem d1075_l0_ok : checkDesubChildren certSigmaS10Tbl st_3310 A0 0 F 0 d1075_l0 = true := checkDesubChildren_cons_of d1076_ok d1075_tl_ok
private def d1075 : DesubTree := BP 0 d1075_l0
private theorem d1075_ok : checkDesubTree certSigmaS10Tbl st_3310 A0 d1075 = true := checkDesubTree_branchP_of rfl d1075_l0_ok
private theorem st_3310_ok : ∃ st mv, certSigmaS10Tbl.get 3310 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3310) (mv := MD d1075) rfl (checkSigmaMove_desub_of rfl d1075_ok)

private def st_3311 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d1093_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1093_tl_ok : checkDesubChildren certSigmaS10Tbl st_3311 A0 0 F 1 d1093_tl = true := rfl
private def d1094_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 1311 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1317 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1094_tl_ok : checkDesubChildren certSigmaS10Tbl st_3311 (A0.setP 0 0) 1 T 4 d1094_tl = true := rfl
private def d1095 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 1305 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1314 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1095_ok : checkDesubTree certSigmaS10Tbl st_3311 ((A0.setP 0 0).setS 1 3) d1095 = true := rfl
private def d1094_l3 : List DesubTree := d1095 :: d1094_tl
private theorem d1094_l3_ok : checkDesubChildren certSigmaS10Tbl st_3311 (A0.setP 0 0) 1 T 3 d1094_l3 = true := checkDesubChildren_cons_of d1095_ok d1094_tl_ok
private def d1096 : DesubTree := (DG 3 0)
private theorem d1096_ok : checkDesubTree certSigmaS10Tbl st_3311 ((A0.setP 0 0).setS 1 2) d1096 = true := rfl
private def d1094_l2 : List DesubTree := d1096 :: d1094_l3
private theorem d1094_l2_ok : checkDesubChildren certSigmaS10Tbl st_3311 (A0.setP 0 0) 1 T 2 d1094_l2 = true := checkDesubChildren_cons_of d1096_ok d1094_l3_ok
private def d1097 : DesubTree := (DG 3 0)
private theorem d1097_ok : checkDesubTree certSigmaS10Tbl st_3311 ((A0.setP 0 0).setS 1 1) d1097 = true := rfl
private def d1094_l1 : List DesubTree := d1097 :: d1094_l2
private theorem d1094_l1_ok : checkDesubChildren certSigmaS10Tbl st_3311 (A0.setP 0 0) 1 T 1 d1094_l1 = true := checkDesubChildren_cons_of d1097_ok d1094_l2_ok
private def d1098 : DesubTree := (DG 3 0)
private theorem d1098_ok : checkDesubTree certSigmaS10Tbl st_3311 ((A0.setP 0 0).setS 1 0) d1098 = true := rfl
private def d1094_l0 : List DesubTree := d1098 :: d1094_l1
private theorem d1094_l0_ok : checkDesubChildren certSigmaS10Tbl st_3311 (A0.setP 0 0) 1 T 0 d1094_l0 = true := checkDesubChildren_cons_of d1098_ok d1094_l1_ok
private def d1094 : DesubTree := BS 1 d1094_l0
private theorem d1094_ok : checkDesubTree certSigmaS10Tbl st_3311 (A0.setP 0 0) d1094 = true := checkDesubTree_branchS_of rfl d1094_l0_ok
private def d1093_l0 : List DesubTree := d1094 :: d1093_tl
private theorem d1093_l0_ok : checkDesubChildren certSigmaS10Tbl st_3311 A0 0 F 0 d1093_l0 = true := checkDesubChildren_cons_of d1094_ok d1093_tl_ok
private def d1093 : DesubTree := BP 0 d1093_l0
private theorem d1093_ok : checkDesubTree certSigmaS10Tbl st_3311 A0 d1093 = true := checkDesubTree_branchP_of rfl d1093_l0_ok
private theorem st_3311_ok : ∃ st mv, certSigmaS10Tbl.get 3311 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3311) (mv := MD d1093) rfl (checkSigmaMove_desub_of rfl d1093_ok)

private def st_3312 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d1099_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1099_tl_ok : checkDesubChildren certSigmaS10Tbl st_3312 A0 0 F 1 d1099_tl = true := rfl
private def d1100_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3663 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3665 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1100_tl_ok : checkDesubChildren certSigmaS10Tbl st_3312 (A0.setP 0 0) 1 T 4 d1100_tl = true := rfl
private def d1101 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3662 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3664 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1101_ok : checkDesubTree certSigmaS10Tbl st_3312 ((A0.setP 0 0).setS 1 3) d1101 = true := rfl
private def d1100_l3 : List DesubTree := d1101 :: d1100_tl
private theorem d1100_l3_ok : checkDesubChildren certSigmaS10Tbl st_3312 (A0.setP 0 0) 1 T 3 d1100_l3 = true := checkDesubChildren_cons_of d1101_ok d1100_tl_ok
private def d1102 : DesubTree := (DG 3 0)
private theorem d1102_ok : checkDesubTree certSigmaS10Tbl st_3312 ((A0.setP 0 0).setS 1 2) d1102 = true := rfl
private def d1100_l2 : List DesubTree := d1102 :: d1100_l3
private theorem d1100_l2_ok : checkDesubChildren certSigmaS10Tbl st_3312 (A0.setP 0 0) 1 T 2 d1100_l2 = true := checkDesubChildren_cons_of d1102_ok d1100_l3_ok
private def d1103 : DesubTree := (DG 3 0)
private theorem d1103_ok : checkDesubTree certSigmaS10Tbl st_3312 ((A0.setP 0 0).setS 1 1) d1103 = true := rfl
private def d1100_l1 : List DesubTree := d1103 :: d1100_l2
private theorem d1100_l1_ok : checkDesubChildren certSigmaS10Tbl st_3312 (A0.setP 0 0) 1 T 1 d1100_l1 = true := checkDesubChildren_cons_of d1103_ok d1100_l2_ok
private def d1104 : DesubTree := (DG 3 0)
private theorem d1104_ok : checkDesubTree certSigmaS10Tbl st_3312 ((A0.setP 0 0).setS 1 0) d1104 = true := rfl
private def d1100_l0 : List DesubTree := d1104 :: d1100_l1
private theorem d1100_l0_ok : checkDesubChildren certSigmaS10Tbl st_3312 (A0.setP 0 0) 1 T 0 d1100_l0 = true := checkDesubChildren_cons_of d1104_ok d1100_l1_ok
private def d1100 : DesubTree := BS 1 d1100_l0
private theorem d1100_ok : checkDesubTree certSigmaS10Tbl st_3312 (A0.setP 0 0) d1100 = true := checkDesubTree_branchS_of rfl d1100_l0_ok
private def d1099_l0 : List DesubTree := d1100 :: d1099_tl
private theorem d1099_l0_ok : checkDesubChildren certSigmaS10Tbl st_3312 A0 0 F 0 d1099_l0 = true := checkDesubChildren_cons_of d1100_ok d1099_tl_ok
private def d1099 : DesubTree := BP 0 d1099_l0
private theorem d1099_ok : checkDesubTree certSigmaS10Tbl st_3312 A0 d1099 = true := checkDesubTree_branchP_of rfl d1099_l0_ok
private theorem st_3312_ok : ∃ st mv, certSigmaS10Tbl.get 3312 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3312) (mv := MD d1099) rfl (checkSigmaMove_desub_of rfl d1099_ok)

private def st_3313 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d1105_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1105_tl_ok : checkDesubChildren certSigmaS10Tbl st_3313 A0 0 F 1 d1105_tl = true := rfl
private def d1106_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3668 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 1326 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1106_tl_ok : checkDesubChildren certSigmaS10Tbl st_3313 (A0.setP 0 0) 0 T 4 d1106_tl = true := rfl
private def d1107 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3666 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3667 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1107_ok : checkDesubTree certSigmaS10Tbl st_3313 ((A0.setP 0 0).setS 0 3) d1107 = true := rfl
private def d1106_l3 : List DesubTree := d1107 :: d1106_tl
private theorem d1106_l3_ok : checkDesubChildren certSigmaS10Tbl st_3313 (A0.setP 0 0) 0 T 3 d1106_l3 = true := checkDesubChildren_cons_of d1107_ok d1106_tl_ok
private def d1108 : DesubTree := (DL 0)
private theorem d1108_ok : checkDesubTree certSigmaS10Tbl st_3313 ((A0.setP 0 0).setS 0 2) d1108 = true := rfl
private def d1106_l2 : List DesubTree := d1108 :: d1106_l3
private theorem d1106_l2_ok : checkDesubChildren certSigmaS10Tbl st_3313 (A0.setP 0 0) 0 T 2 d1106_l2 = true := checkDesubChildren_cons_of d1108_ok d1106_l3_ok
private def d1109 : DesubTree := (DL 0)
private theorem d1109_ok : checkDesubTree certSigmaS10Tbl st_3313 ((A0.setP 0 0).setS 0 1) d1109 = true := rfl
private def d1106_l1 : List DesubTree := d1109 :: d1106_l2
private theorem d1106_l1_ok : checkDesubChildren certSigmaS10Tbl st_3313 (A0.setP 0 0) 0 T 1 d1106_l1 = true := checkDesubChildren_cons_of d1109_ok d1106_l2_ok
private def d1110 : DesubTree := (DL 0)
private theorem d1110_ok : checkDesubTree certSigmaS10Tbl st_3313 ((A0.setP 0 0).setS 0 0) d1110 = true := rfl
private def d1106_l0 : List DesubTree := d1110 :: d1106_l1
private theorem d1106_l0_ok : checkDesubChildren certSigmaS10Tbl st_3313 (A0.setP 0 0) 0 T 0 d1106_l0 = true := checkDesubChildren_cons_of d1110_ok d1106_l1_ok
private def d1106 : DesubTree := BS 0 d1106_l0
private theorem d1106_ok : checkDesubTree certSigmaS10Tbl st_3313 (A0.setP 0 0) d1106 = true := checkDesubTree_branchS_of rfl d1106_l0_ok
private def d1105_l0 : List DesubTree := d1106 :: d1105_tl
private theorem d1105_l0_ok : checkDesubChildren certSigmaS10Tbl st_3313 A0 0 F 0 d1105_l0 = true := checkDesubChildren_cons_of d1106_ok d1105_tl_ok
private def d1105 : DesubTree := BP 0 d1105_l0
private theorem d1105_ok : checkDesubTree certSigmaS10Tbl st_3313 A0 d1105 = true := checkDesubTree_branchP_of rfl d1105_l0_ok
private theorem st_3313_ok : ∃ st mv, certSigmaS10Tbl.get 3313 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3313) (mv := MD d1105) rfl (checkSigmaMove_desub_of rfl d1105_ok)

private def sl11 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3669 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3670 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 3314 sl11 = true := rfl

private def st_3315 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d1111_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1111_tl_ok : checkDesubChildren certSigmaS10Tbl st_3315 A0 0 F 1 d1111_tl = true := rfl
private def d1112_tl : List DesubTree := [(DL 0),(BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3673 1 0 0 0 [5,6,7,8,0,1,4,2,3])),(DG 4 0),(DN (SW 3674 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1112_tl_ok : checkDesubChildren certSigmaS10Tbl st_3315 (A0.setP 0 0) 0 T 4 d1112_tl = true := rfl
private def d1113 : DesubTree := (BP 1 [(BS 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DN (SW 3671 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DN (SW 3672 0 1 0 0 [0,1,2,3,4,5,6,7,8])),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1113_ok : checkDesubTree certSigmaS10Tbl st_3315 ((A0.setP 0 0).setS 0 3) d1113 = true := rfl
private def d1112_l3 : List DesubTree := d1113 :: d1112_tl
private theorem d1112_l3_ok : checkDesubChildren certSigmaS10Tbl st_3315 (A0.setP 0 0) 0 T 3 d1112_l3 = true := checkDesubChildren_cons_of d1113_ok d1112_tl_ok
private def d1114 : DesubTree := (DL 0)
private theorem d1114_ok : checkDesubTree certSigmaS10Tbl st_3315 ((A0.setP 0 0).setS 0 2) d1114 = true := rfl
private def d1112_l2 : List DesubTree := d1114 :: d1112_l3
private theorem d1112_l2_ok : checkDesubChildren certSigmaS10Tbl st_3315 (A0.setP 0 0) 0 T 2 d1112_l2 = true := checkDesubChildren_cons_of d1114_ok d1112_l3_ok
private def d1115 : DesubTree := (DL 0)
private theorem d1115_ok : checkDesubTree certSigmaS10Tbl st_3315 ((A0.setP 0 0).setS 0 1) d1115 = true := rfl
private def d1112_l1 : List DesubTree := d1115 :: d1112_l2
private theorem d1112_l1_ok : checkDesubChildren certSigmaS10Tbl st_3315 (A0.setP 0 0) 0 T 1 d1112_l1 = true := checkDesubChildren_cons_of d1115_ok d1112_l2_ok
private def d1116 : DesubTree := (DL 0)
private theorem d1116_ok : checkDesubTree certSigmaS10Tbl st_3315 ((A0.setP 0 0).setS 0 0) d1116 = true := rfl
private def d1112_l0 : List DesubTree := d1116 :: d1112_l1
private theorem d1112_l0_ok : checkDesubChildren certSigmaS10Tbl st_3315 (A0.setP 0 0) 0 T 0 d1112_l0 = true := checkDesubChildren_cons_of d1116_ok d1112_l1_ok
private def d1112 : DesubTree := BS 0 d1112_l0
private theorem d1112_ok : checkDesubTree certSigmaS10Tbl st_3315 (A0.setP 0 0) d1112 = true := checkDesubTree_branchS_of rfl d1112_l0_ok
private def d1111_l0 : List DesubTree := d1112 :: d1111_tl
private theorem d1111_l0_ok : checkDesubChildren certSigmaS10Tbl st_3315 A0 0 F 0 d1111_l0 = true := checkDesubChildren_cons_of d1112_ok d1111_tl_ok
private def d1111 : DesubTree := BP 0 d1111_l0
private theorem d1111_ok : checkDesubTree certSigmaS10Tbl st_3315 A0 d1111 = true := checkDesubTree_branchP_of rfl d1111_l0_ok
private theorem st_3315_ok : ∃ st mv, certSigmaS10Tbl.get 3315 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3315) (mv := MD d1111) rfl (checkSigmaMove_desub_of rfl d1111_ok)

private def sl12 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3675 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2341 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 3316 sl12 = true := rfl

private def st_3317 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d1117_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1117_tl_ok : checkDesubChildren certSigmaS10Tbl st_3317 A0 0 F 1 d1117_tl = true := rfl
private def d1118_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 1419 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1425 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1118_tl_ok : checkDesubChildren certSigmaS10Tbl st_3317 (A0.setP 0 0) 1 T 4 d1118_tl = true := rfl
private def d1119 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 1413 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1422 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1119_ok : checkDesubTree certSigmaS10Tbl st_3317 ((A0.setP 0 0).setS 1 3) d1119 = true := rfl
private def d1118_l3 : List DesubTree := d1119 :: d1118_tl
private theorem d1118_l3_ok : checkDesubChildren certSigmaS10Tbl st_3317 (A0.setP 0 0) 1 T 3 d1118_l3 = true := checkDesubChildren_cons_of d1119_ok d1118_tl_ok
private def d1120 : DesubTree := (DG 3 0)
private theorem d1120_ok : checkDesubTree certSigmaS10Tbl st_3317 ((A0.setP 0 0).setS 1 2) d1120 = true := rfl
private def d1118_l2 : List DesubTree := d1120 :: d1118_l3
private theorem d1118_l2_ok : checkDesubChildren certSigmaS10Tbl st_3317 (A0.setP 0 0) 1 T 2 d1118_l2 = true := checkDesubChildren_cons_of d1120_ok d1118_l3_ok
private def d1121 : DesubTree := (DG 3 0)
private theorem d1121_ok : checkDesubTree certSigmaS10Tbl st_3317 ((A0.setP 0 0).setS 1 1) d1121 = true := rfl
private def d1118_l1 : List DesubTree := d1121 :: d1118_l2
private theorem d1118_l1_ok : checkDesubChildren certSigmaS10Tbl st_3317 (A0.setP 0 0) 1 T 1 d1118_l1 = true := checkDesubChildren_cons_of d1121_ok d1118_l2_ok
private def d1122 : DesubTree := (DG 3 0)
private theorem d1122_ok : checkDesubTree certSigmaS10Tbl st_3317 ((A0.setP 0 0).setS 1 0) d1122 = true := rfl
private def d1118_l0 : List DesubTree := d1122 :: d1118_l1
private theorem d1118_l0_ok : checkDesubChildren certSigmaS10Tbl st_3317 (A0.setP 0 0) 1 T 0 d1118_l0 = true := checkDesubChildren_cons_of d1122_ok d1118_l1_ok
private def d1118 : DesubTree := BS 1 d1118_l0
private theorem d1118_ok : checkDesubTree certSigmaS10Tbl st_3317 (A0.setP 0 0) d1118 = true := checkDesubTree_branchS_of rfl d1118_l0_ok
private def d1117_l0 : List DesubTree := d1118 :: d1117_tl
private theorem d1117_l0_ok : checkDesubChildren certSigmaS10Tbl st_3317 A0 0 F 0 d1117_l0 = true := checkDesubChildren_cons_of d1118_ok d1117_tl_ok
private def d1117 : DesubTree := BP 0 d1117_l0
private theorem d1117_ok : checkDesubTree certSigmaS10Tbl st_3317 A0 d1117 = true := checkDesubTree_branchP_of rfl d1117_l0_ok
private theorem st_3317_ok : ∃ st mv, certSigmaS10Tbl.get 3317 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3317) (mv := MD d1117) rfl (checkSigmaMove_desub_of rfl d1117_ok)

private def sl13 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3676 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 2347 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 3318 sl13 = true := rfl

private def st_3319 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 3)
private def d1123_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1123_tl_ok : checkDesubChildren certSigmaS10Tbl st_3319 A0 0 F 1 d1123_tl = true := rfl
private def d1124_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3678 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3680 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1124_tl_ok : checkDesubChildren certSigmaS10Tbl st_3319 (A0.setP 0 0) 1 T 4 d1124_tl = true := rfl
private def d1125 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3677 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3679 1 0 0 0 [4,5,7,6,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1125_ok : checkDesubTree certSigmaS10Tbl st_3319 ((A0.setP 0 0).setS 1 3) d1125 = true := rfl
private def d1124_l3 : List DesubTree := d1125 :: d1124_tl
private theorem d1124_l3_ok : checkDesubChildren certSigmaS10Tbl st_3319 (A0.setP 0 0) 1 T 3 d1124_l3 = true := checkDesubChildren_cons_of d1125_ok d1124_tl_ok
private def d1126 : DesubTree := (DG 3 0)
private theorem d1126_ok : checkDesubTree certSigmaS10Tbl st_3319 ((A0.setP 0 0).setS 1 2) d1126 = true := rfl
private def d1124_l2 : List DesubTree := d1126 :: d1124_l3
private theorem d1124_l2_ok : checkDesubChildren certSigmaS10Tbl st_3319 (A0.setP 0 0) 1 T 2 d1124_l2 = true := checkDesubChildren_cons_of d1126_ok d1124_l3_ok
private def d1127 : DesubTree := (DG 3 0)
private theorem d1127_ok : checkDesubTree certSigmaS10Tbl st_3319 ((A0.setP 0 0).setS 1 1) d1127 = true := rfl
private def d1124_l1 : List DesubTree := d1127 :: d1124_l2
private theorem d1124_l1_ok : checkDesubChildren certSigmaS10Tbl st_3319 (A0.setP 0 0) 1 T 1 d1124_l1 = true := checkDesubChildren_cons_of d1127_ok d1124_l2_ok
private def d1128 : DesubTree := (DG 3 0)
private theorem d1128_ok : checkDesubTree certSigmaS10Tbl st_3319 ((A0.setP 0 0).setS 1 0) d1128 = true := rfl
private def d1124_l0 : List DesubTree := d1128 :: d1124_l1
private theorem d1124_l0_ok : checkDesubChildren certSigmaS10Tbl st_3319 (A0.setP 0 0) 1 T 0 d1124_l0 = true := checkDesubChildren_cons_of d1128_ok d1124_l1_ok
private def d1124 : DesubTree := BS 1 d1124_l0
private theorem d1124_ok : checkDesubTree certSigmaS10Tbl st_3319 (A0.setP 0 0) d1124 = true := checkDesubTree_branchS_of rfl d1124_l0_ok
private def d1123_l0 : List DesubTree := d1124 :: d1123_tl
private theorem d1123_l0_ok : checkDesubChildren certSigmaS10Tbl st_3319 A0 0 F 0 d1123_l0 = true := checkDesubChildren_cons_of d1124_ok d1123_tl_ok
private def d1123 : DesubTree := BP 0 d1123_l0
private theorem d1123_ok : checkDesubTree certSigmaS10Tbl st_3319 A0 d1123 = true := checkDesubTree_branchP_of rfl d1123_l0_ok
private theorem st_3319_ok : ∃ st mv, certSigmaS10Tbl.get 3319 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3319) (mv := MD d1123) rfl (checkSigmaMove_desub_of rfl d1123_ok)

private def sl14 : List SigmaMove := [
  (MD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3681 0 0 0 0 [0,1,2,3,4])),(DL 0),(DN (SW 3682 0 0 0 0 [0,1,2,3,4])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 3320 sl14 = true := rfl

private def st_3321 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F] [F,F,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F]] [] [F])] 7)
private def d1129_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1129_tl_ok : checkDesubChildren certSigmaS10Tbl st_3321 A0 0 T 3 d1129_tl = true := rfl
private def d1130_tl : List DesubTree := [(DG 2 1),(DG 2 1)]
private theorem d1130_tl_ok : checkDesubChildren certSigmaS10Tbl st_3321 (A0.setS 0 2) 1 F 7 d1130_tl = true := rfl
private def d1131_tl : List DesubTree := [(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 730 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d1131_tl_ok : checkDesubChildren certSigmaS10Tbl st_3321 ((A0.setS 0 2).setP 1 6) 2 T 0 d1131_tl = true := rfl
private def d1131 : DesubTree := BS 2 d1131_tl
private theorem d1131_ok : checkDesubTree certSigmaS10Tbl st_3321 ((A0.setS 0 2).setP 1 6) d1131 = true := checkDesubTree_branchS_of rfl d1131_tl_ok
private def d1130_l6 : List DesubTree := d1131 :: d1130_tl
private theorem d1130_l6_ok : checkDesubChildren certSigmaS10Tbl st_3321 (A0.setS 0 2) 1 F 6 d1130_l6 = true := checkDesubChildren_cons_of d1131_ok d1130_tl_ok
private def d1132 : DesubTree := (DG 2 1)
private theorem d1132_ok : checkDesubTree certSigmaS10Tbl st_3321 ((A0.setS 0 2).setP 1 5) d1132 = true := rfl
private def d1130_l5 : List DesubTree := d1132 :: d1130_l6
private theorem d1130_l5_ok : checkDesubChildren certSigmaS10Tbl st_3321 (A0.setS 0 2) 1 F 5 d1130_l5 = true := checkDesubChildren_cons_of d1132_ok d1130_l6_ok
private def d1133 : DesubTree := (DG 2 1)
private theorem d1133_ok : checkDesubTree certSigmaS10Tbl st_3321 ((A0.setS 0 2).setP 1 4) d1133 = true := rfl
private def d1130_l4 : List DesubTree := d1133 :: d1130_l5
private theorem d1130_l4_ok : checkDesubChildren certSigmaS10Tbl st_3321 (A0.setS 0 2) 1 F 4 d1130_l4 = true := checkDesubChildren_cons_of d1133_ok d1130_l5_ok
private def d1134 : DesubTree := (DG 2 1)
private theorem d1134_ok : checkDesubTree certSigmaS10Tbl st_3321 ((A0.setS 0 2).setP 1 3) d1134 = true := rfl
private def d1130_l3 : List DesubTree := d1134 :: d1130_l4
private theorem d1130_l3_ok : checkDesubChildren certSigmaS10Tbl st_3321 (A0.setS 0 2) 1 F 3 d1130_l3 = true := checkDesubChildren_cons_of d1134_ok d1130_l4_ok
private def d1135 : DesubTree := (DG 2 1)
private theorem d1135_ok : checkDesubTree certSigmaS10Tbl st_3321 ((A0.setS 0 2).setP 1 2) d1135 = true := rfl
private def d1130_l2 : List DesubTree := d1135 :: d1130_l3
private theorem d1130_l2_ok : checkDesubChildren certSigmaS10Tbl st_3321 (A0.setS 0 2) 1 F 2 d1130_l2 = true := checkDesubChildren_cons_of d1135_ok d1130_l3_ok
private def d1136 : DesubTree := (DG 2 1)
private theorem d1136_ok : checkDesubTree certSigmaS10Tbl st_3321 ((A0.setS 0 2).setP 1 1) d1136 = true := rfl
private def d1130_l1 : List DesubTree := d1136 :: d1130_l2
private theorem d1130_l1_ok : checkDesubChildren certSigmaS10Tbl st_3321 (A0.setS 0 2) 1 F 1 d1130_l1 = true := checkDesubChildren_cons_of d1136_ok d1130_l2_ok
private def d1137 : DesubTree := (DG 2 1)
private theorem d1137_ok : checkDesubTree certSigmaS10Tbl st_3321 ((A0.setS 0 2).setP 1 0) d1137 = true := rfl
private def d1130_l0 : List DesubTree := d1137 :: d1130_l1
private theorem d1130_l0_ok : checkDesubChildren certSigmaS10Tbl st_3321 (A0.setS 0 2) 1 F 0 d1130_l0 = true := checkDesubChildren_cons_of d1137_ok d1130_l1_ok
private def d1130 : DesubTree := BP 1 d1130_l0
private theorem d1130_ok : checkDesubTree certSigmaS10Tbl st_3321 (A0.setS 0 2) d1130 = true := checkDesubTree_branchP_of rfl d1130_l0_ok
private def d1129_l2 : List DesubTree := d1130 :: d1129_tl
private theorem d1129_l2_ok : checkDesubChildren certSigmaS10Tbl st_3321 A0 0 T 2 d1129_l2 = true := checkDesubChildren_cons_of d1130_ok d1129_tl_ok
private def d1138 : DesubTree := (DL 0)
private theorem d1138_ok : checkDesubTree certSigmaS10Tbl st_3321 (A0.setS 0 1) d1138 = true := rfl
private def d1129_l1 : List DesubTree := d1138 :: d1129_l2
private theorem d1129_l1_ok : checkDesubChildren certSigmaS10Tbl st_3321 A0 0 T 1 d1129_l1 = true := checkDesubChildren_cons_of d1138_ok d1129_l2_ok
private def d1139 : DesubTree := (DL 0)
private theorem d1139_ok : checkDesubTree certSigmaS10Tbl st_3321 (A0.setS 0 0) d1139 = true := rfl
private def d1129_l0 : List DesubTree := d1139 :: d1129_l1
private theorem d1129_l0_ok : checkDesubChildren certSigmaS10Tbl st_3321 A0 0 T 0 d1129_l0 = true := checkDesubChildren_cons_of d1139_ok d1129_l1_ok
private def d1129 : DesubTree := BS 0 d1129_l0
private theorem d1129_ok : checkDesubTree certSigmaS10Tbl st_3321 A0 d1129 = true := checkDesubTree_branchS_of rfl d1129_l0_ok
private theorem st_3321_ok : ∃ st mv, certSigmaS10Tbl.get 3321 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3321) (mv := MD d1129) rfl (checkSigmaMove_desub_of rfl d1129_ok)

private def st_3322 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 7)
private def d1140_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1140_tl_ok : checkDesubChildren certSigmaS10Tbl st_3322 A0 0 T 3 d1140_tl = true := rfl
private def d1141_tl : List DesubTree := [(DG 2 1),(DG 2 1)]
private theorem d1141_tl_ok : checkDesubChildren certSigmaS10Tbl st_3322 (A0.setS 0 2) 1 F 7 d1141_tl = true := rfl
private def d1142_tl : List DesubTree := [(DG 6 0),(DG 6 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DN (SW 991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 1),(DG 3 1)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]
private theorem d1142_tl_ok : checkDesubChildren certSigmaS10Tbl st_3322 ((A0.setS 0 2).setP 1 6) 2 T 0 d1142_tl = true := rfl
private def d1142 : DesubTree := BS 2 d1142_tl
private theorem d1142_ok : checkDesubTree certSigmaS10Tbl st_3322 ((A0.setS 0 2).setP 1 6) d1142 = true := checkDesubTree_branchS_of rfl d1142_tl_ok
private def d1141_l6 : List DesubTree := d1142 :: d1141_tl
private theorem d1141_l6_ok : checkDesubChildren certSigmaS10Tbl st_3322 (A0.setS 0 2) 1 F 6 d1141_l6 = true := checkDesubChildren_cons_of d1142_ok d1141_tl_ok
private def d1143 : DesubTree := (DG 2 1)
private theorem d1143_ok : checkDesubTree certSigmaS10Tbl st_3322 ((A0.setS 0 2).setP 1 5) d1143 = true := rfl
private def d1141_l5 : List DesubTree := d1143 :: d1141_l6
private theorem d1141_l5_ok : checkDesubChildren certSigmaS10Tbl st_3322 (A0.setS 0 2) 1 F 5 d1141_l5 = true := checkDesubChildren_cons_of d1143_ok d1141_l6_ok
private def d1144 : DesubTree := (DG 2 1)
private theorem d1144_ok : checkDesubTree certSigmaS10Tbl st_3322 ((A0.setS 0 2).setP 1 4) d1144 = true := rfl
private def d1141_l4 : List DesubTree := d1144 :: d1141_l5
private theorem d1141_l4_ok : checkDesubChildren certSigmaS10Tbl st_3322 (A0.setS 0 2) 1 F 4 d1141_l4 = true := checkDesubChildren_cons_of d1144_ok d1141_l5_ok
private def d1145 : DesubTree := (DG 2 1)
private theorem d1145_ok : checkDesubTree certSigmaS10Tbl st_3322 ((A0.setS 0 2).setP 1 3) d1145 = true := rfl
private def d1141_l3 : List DesubTree := d1145 :: d1141_l4
private theorem d1141_l3_ok : checkDesubChildren certSigmaS10Tbl st_3322 (A0.setS 0 2) 1 F 3 d1141_l3 = true := checkDesubChildren_cons_of d1145_ok d1141_l4_ok
private def d1146 : DesubTree := (DG 2 1)
private theorem d1146_ok : checkDesubTree certSigmaS10Tbl st_3322 ((A0.setS 0 2).setP 1 2) d1146 = true := rfl
private def d1141_l2 : List DesubTree := d1146 :: d1141_l3
private theorem d1141_l2_ok : checkDesubChildren certSigmaS10Tbl st_3322 (A0.setS 0 2) 1 F 2 d1141_l2 = true := checkDesubChildren_cons_of d1146_ok d1141_l3_ok
private def d1147 : DesubTree := (DG 2 1)
private theorem d1147_ok : checkDesubTree certSigmaS10Tbl st_3322 ((A0.setS 0 2).setP 1 1) d1147 = true := rfl
private def d1141_l1 : List DesubTree := d1147 :: d1141_l2
private theorem d1141_l1_ok : checkDesubChildren certSigmaS10Tbl st_3322 (A0.setS 0 2) 1 F 1 d1141_l1 = true := checkDesubChildren_cons_of d1147_ok d1141_l2_ok
private def d1148 : DesubTree := (DG 2 1)
private theorem d1148_ok : checkDesubTree certSigmaS10Tbl st_3322 ((A0.setS 0 2).setP 1 0) d1148 = true := rfl
private def d1141_l0 : List DesubTree := d1148 :: d1141_l1
private theorem d1141_l0_ok : checkDesubChildren certSigmaS10Tbl st_3322 (A0.setS 0 2) 1 F 0 d1141_l0 = true := checkDesubChildren_cons_of d1148_ok d1141_l1_ok
private def d1141 : DesubTree := BP 1 d1141_l0
private theorem d1141_ok : checkDesubTree certSigmaS10Tbl st_3322 (A0.setS 0 2) d1141 = true := checkDesubTree_branchP_of rfl d1141_l0_ok
private def d1140_l2 : List DesubTree := d1141 :: d1140_tl
private theorem d1140_l2_ok : checkDesubChildren certSigmaS10Tbl st_3322 A0 0 T 2 d1140_l2 = true := checkDesubChildren_cons_of d1141_ok d1140_tl_ok
private def d1149 : DesubTree := (DL 0)
private theorem d1149_ok : checkDesubTree certSigmaS10Tbl st_3322 (A0.setS 0 1) d1149 = true := rfl
private def d1140_l1 : List DesubTree := d1149 :: d1140_l2
private theorem d1140_l1_ok : checkDesubChildren certSigmaS10Tbl st_3322 A0 0 T 1 d1140_l1 = true := checkDesubChildren_cons_of d1149_ok d1140_l2_ok
private def d1150 : DesubTree := (DL 0)
private theorem d1150_ok : checkDesubTree certSigmaS10Tbl st_3322 (A0.setS 0 0) d1150 = true := rfl
private def d1140_l0 : List DesubTree := d1150 :: d1140_l1
private theorem d1140_l0_ok : checkDesubChildren certSigmaS10Tbl st_3322 A0 0 T 0 d1140_l0 = true := checkDesubChildren_cons_of d1150_ok d1140_l1_ok
private def d1140 : DesubTree := BS 0 d1140_l0
private theorem d1140_ok : checkDesubTree certSigmaS10Tbl st_3322 A0 d1140 = true := checkDesubTree_branchS_of rfl d1140_l0_ok
private theorem st_3322_ok : ∃ st mv, certSigmaS10Tbl.get 3322 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3322) (mv := MD d1140) rfl (checkSigmaMove_desub_of rfl d1140_ok)

private def st_3323 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F]] [] [F])] 7)
private def d1151_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1151_tl_ok : checkDesubChildren certSigmaS10Tbl st_3323 A0 0 F 1 d1151_tl = true := rfl
private def d1152_tl : List DesubTree := [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d1152_tl_ok : checkDesubChildren certSigmaS10Tbl st_3323 (A0.setP 0 0) 1 T 6 d1152_tl = true := rfl
private def d1153_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d1153_tl_ok : checkDesubChildren certSigmaS10Tbl st_3323 ((A0.setP 0 0).setS 1 5) 2 F 1 d1153_tl = true := rfl
private def d1154_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 742 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1154_tl_ok : checkDesubChildren certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 4 d1154_tl = true := rfl
private def d1155 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 738 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])),(DG 3 0),(DN (SW 740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d1155_ok : checkDesubTree certSigmaS10Tbl st_3323 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 3) d1155 = true := rfl
private def d1154_l3 : List DesubTree := d1155 :: d1154_tl
private theorem d1154_l3_ok : checkDesubChildren certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 3 d1154_l3 = true := checkDesubChildren_cons_of d1155_ok d1154_tl_ok
private def d1156 : DesubTree := (DL 0)
private theorem d1156_ok : checkDesubTree certSigmaS10Tbl st_3323 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 2) d1156 = true := rfl
private def d1154_l2 : List DesubTree := d1156 :: d1154_l3
private theorem d1154_l2_ok : checkDesubChildren certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 2 d1154_l2 = true := checkDesubChildren_cons_of d1156_ok d1154_l3_ok
private def d1157 : DesubTree := (DL 0)
private theorem d1157_ok : checkDesubTree certSigmaS10Tbl st_3323 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 1) d1157 = true := rfl
private def d1154_l1 : List DesubTree := d1157 :: d1154_l2
private theorem d1154_l1_ok : checkDesubChildren certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 1 d1154_l1 = true := checkDesubChildren_cons_of d1157_ok d1154_l2_ok
private def d1158 : DesubTree := (DL 0)
private theorem d1158_ok : checkDesubTree certSigmaS10Tbl st_3323 ((((A0.setP 0 0).setS 1 5).setP 2 0).setS 0 0) d1158 = true := rfl
private def d1154_l0 : List DesubTree := d1158 :: d1154_l1
private theorem d1154_l0_ok : checkDesubChildren certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 5).setP 2 0) 0 T 0 d1154_l0 = true := checkDesubChildren_cons_of d1158_ok d1154_l1_ok
private def d1154 : DesubTree := BS 0 d1154_l0
private theorem d1154_ok : checkDesubTree certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 5).setP 2 0) d1154 = true := checkDesubTree_branchS_of rfl d1154_l0_ok
private def d1153_l0 : List DesubTree := d1154 :: d1153_tl
private theorem d1153_l0_ok : checkDesubChildren certSigmaS10Tbl st_3323 ((A0.setP 0 0).setS 1 5) 2 F 0 d1153_l0 = true := checkDesubChildren_cons_of d1154_ok d1153_tl_ok
private def d1153 : DesubTree := BP 2 d1153_l0
private theorem d1153_ok : checkDesubTree certSigmaS10Tbl st_3323 ((A0.setP 0 0).setS 1 5) d1153 = true := checkDesubTree_branchP_of rfl d1153_l0_ok
private def d1152_l5 : List DesubTree := d1153 :: d1152_tl
private theorem d1152_l5_ok : checkDesubChildren certSigmaS10Tbl st_3323 (A0.setP 0 0) 1 T 5 d1152_l5 = true := checkDesubChildren_cons_of d1153_ok d1152_tl_ok
private def d1159 : DesubTree := (DG 2 0)
private theorem d1159_ok : checkDesubTree certSigmaS10Tbl st_3323 ((A0.setP 0 0).setS 1 4) d1159 = true := rfl
private def d1152_l4 : List DesubTree := d1159 :: d1152_l5
private theorem d1152_l4_ok : checkDesubChildren certSigmaS10Tbl st_3323 (A0.setP 0 0) 1 T 4 d1152_l4 = true := checkDesubChildren_cons_of d1159_ok d1152_l5_ok
private def d1160_tl : List DesubTree := [(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1),(DG 6 1)]
private theorem d1160_tl_ok : checkDesubChildren certSigmaS10Tbl st_3323 ((A0.setP 0 0).setS 1 3) 2 F 1 d1160_tl = true := rfl
private def d1161_tl : List DesubTree := [(DL 0),(BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 741 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])),(DG 3 0),(DN (SW 743 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]
private theorem d1161_tl_ok : checkDesubChildren certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 4 d1161_tl = true := rfl
private def d1162 : DesubTree := (BP 1 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DN (SW 737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DN (SW 739 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d1162_ok : checkDesubTree certSigmaS10Tbl st_3323 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 3) d1162 = true := rfl
private def d1161_l3 : List DesubTree := d1162 :: d1161_tl
private theorem d1161_l3_ok : checkDesubChildren certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 3 d1161_l3 = true := checkDesubChildren_cons_of d1162_ok d1161_tl_ok
private def d1163 : DesubTree := (DL 0)
private theorem d1163_ok : checkDesubTree certSigmaS10Tbl st_3323 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 2) d1163 = true := rfl
private def d1161_l2 : List DesubTree := d1163 :: d1161_l3
private theorem d1161_l2_ok : checkDesubChildren certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 2 d1161_l2 = true := checkDesubChildren_cons_of d1163_ok d1161_l3_ok
private def d1164 : DesubTree := (DL 0)
private theorem d1164_ok : checkDesubTree certSigmaS10Tbl st_3323 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 1) d1164 = true := rfl
private def d1161_l1 : List DesubTree := d1164 :: d1161_l2
private theorem d1161_l1_ok : checkDesubChildren certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 1 d1161_l1 = true := checkDesubChildren_cons_of d1164_ok d1161_l2_ok
private def d1165 : DesubTree := (DL 0)
private theorem d1165_ok : checkDesubTree certSigmaS10Tbl st_3323 ((((A0.setP 0 0).setS 1 3).setP 2 0).setS 0 0) d1165 = true := rfl
private def d1161_l0 : List DesubTree := d1165 :: d1161_l1
private theorem d1161_l0_ok : checkDesubChildren certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 3).setP 2 0) 0 T 0 d1161_l0 = true := checkDesubChildren_cons_of d1165_ok d1161_l1_ok
private def d1161 : DesubTree := BS 0 d1161_l0
private theorem d1161_ok : checkDesubTree certSigmaS10Tbl st_3323 (((A0.setP 0 0).setS 1 3).setP 2 0) d1161 = true := checkDesubTree_branchS_of rfl d1161_l0_ok
private def d1160_l0 : List DesubTree := d1161 :: d1160_tl
private theorem d1160_l0_ok : checkDesubChildren certSigmaS10Tbl st_3323 ((A0.setP 0 0).setS 1 3) 2 F 0 d1160_l0 = true := checkDesubChildren_cons_of d1161_ok d1160_tl_ok
private def d1160 : DesubTree := BP 2 d1160_l0
private theorem d1160_ok : checkDesubTree certSigmaS10Tbl st_3323 ((A0.setP 0 0).setS 1 3) d1160 = true := checkDesubTree_branchP_of rfl d1160_l0_ok
private def d1152_l3 : List DesubTree := d1160 :: d1152_l4
private theorem d1152_l3_ok : checkDesubChildren certSigmaS10Tbl st_3323 (A0.setP 0 0) 1 T 3 d1152_l3 = true := checkDesubChildren_cons_of d1160_ok d1152_l4_ok
private def d1166 : DesubTree := (DG 2 0)
private theorem d1166_ok : checkDesubTree certSigmaS10Tbl st_3323 ((A0.setP 0 0).setS 1 2) d1166 = true := rfl
private def d1152_l2 : List DesubTree := d1166 :: d1152_l3
private theorem d1152_l2_ok : checkDesubChildren certSigmaS10Tbl st_3323 (A0.setP 0 0) 1 T 2 d1152_l2 = true := checkDesubChildren_cons_of d1166_ok d1152_l3_ok
private def d1167 : DesubTree := (DG 2 0)
private theorem d1167_ok : checkDesubTree certSigmaS10Tbl st_3323 ((A0.setP 0 0).setS 1 1) d1167 = true := rfl
private def d1152_l1 : List DesubTree := d1167 :: d1152_l2
private theorem d1152_l1_ok : checkDesubChildren certSigmaS10Tbl st_3323 (A0.setP 0 0) 1 T 1 d1152_l1 = true := checkDesubChildren_cons_of d1167_ok d1152_l2_ok
private def d1168 : DesubTree := (DG 2 0)
private theorem d1168_ok : checkDesubTree certSigmaS10Tbl st_3323 ((A0.setP 0 0).setS 1 0) d1168 = true := rfl
private def d1152_l0 : List DesubTree := d1168 :: d1152_l1
private theorem d1152_l0_ok : checkDesubChildren certSigmaS10Tbl st_3323 (A0.setP 0 0) 1 T 0 d1152_l0 = true := checkDesubChildren_cons_of d1168_ok d1152_l1_ok
private def d1152 : DesubTree := BS 1 d1152_l0
private theorem d1152_ok : checkDesubTree certSigmaS10Tbl st_3323 (A0.setP 0 0) d1152 = true := checkDesubTree_branchS_of rfl d1152_l0_ok
private def d1151_l0 : List DesubTree := d1152 :: d1151_tl
private theorem d1151_l0_ok : checkDesubChildren certSigmaS10Tbl st_3323 A0 0 F 0 d1151_l0 = true := checkDesubChildren_cons_of d1152_ok d1151_tl_ok
private def d1151 : DesubTree := BP 0 d1151_l0
private theorem d1151_ok : checkDesubTree certSigmaS10Tbl st_3323 A0 d1151 = true := checkDesubTree_branchP_of rfl d1151_l0_ok
private theorem st_3323_ok : ∃ st mv, certSigmaS10Tbl.get 3323 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3323) (mv := MD d1151) rfl (checkSigmaMove_desub_of rfl d1151_ok)

private def st_3324 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d1169_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1169_tl_ok : checkDesubChildren certSigmaS10Tbl st_3324 A0 0 F 1 d1169_tl = true := rfl
private def d1170_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 1428 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 1431 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1170_tl_ok : checkDesubChildren certSigmaS10Tbl st_3324 (A0.setP 0 0) 1 T 4 d1170_tl = true := rfl
private def d1171 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 3683 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 3684 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1171_ok : checkDesubTree certSigmaS10Tbl st_3324 ((A0.setP 0 0).setS 1 3) d1171 = true := rfl
private def d1170_l3 : List DesubTree := d1171 :: d1170_tl
private theorem d1170_l3_ok : checkDesubChildren certSigmaS10Tbl st_3324 (A0.setP 0 0) 1 T 3 d1170_l3 = true := checkDesubChildren_cons_of d1171_ok d1170_tl_ok
private def d1172 : DesubTree := (DG 3 0)
private theorem d1172_ok : checkDesubTree certSigmaS10Tbl st_3324 ((A0.setP 0 0).setS 1 2) d1172 = true := rfl
private def d1170_l2 : List DesubTree := d1172 :: d1170_l3
private theorem d1170_l2_ok : checkDesubChildren certSigmaS10Tbl st_3324 (A0.setP 0 0) 1 T 2 d1170_l2 = true := checkDesubChildren_cons_of d1172_ok d1170_l3_ok
private def d1173 : DesubTree := (DG 3 0)
private theorem d1173_ok : checkDesubTree certSigmaS10Tbl st_3324 ((A0.setP 0 0).setS 1 1) d1173 = true := rfl
private def d1170_l1 : List DesubTree := d1173 :: d1170_l2
private theorem d1170_l1_ok : checkDesubChildren certSigmaS10Tbl st_3324 (A0.setP 0 0) 1 T 1 d1170_l1 = true := checkDesubChildren_cons_of d1173_ok d1170_l2_ok
private def d1174 : DesubTree := (DG 3 0)
private theorem d1174_ok : checkDesubTree certSigmaS10Tbl st_3324 ((A0.setP 0 0).setS 1 0) d1174 = true := rfl
private def d1170_l0 : List DesubTree := d1174 :: d1170_l1
private theorem d1170_l0_ok : checkDesubChildren certSigmaS10Tbl st_3324 (A0.setP 0 0) 1 T 0 d1170_l0 = true := checkDesubChildren_cons_of d1174_ok d1170_l1_ok
private def d1170 : DesubTree := BS 1 d1170_l0
private theorem d1170_ok : checkDesubTree certSigmaS10Tbl st_3324 (A0.setP 0 0) d1170 = true := checkDesubTree_branchS_of rfl d1170_l0_ok
private def d1169_l0 : List DesubTree := d1170 :: d1169_tl
private theorem d1169_l0_ok : checkDesubChildren certSigmaS10Tbl st_3324 A0 0 F 0 d1169_l0 = true := checkDesubChildren_cons_of d1170_ok d1169_tl_ok
private def d1169 : DesubTree := BP 0 d1169_l0
private theorem d1169_ok : checkDesubTree certSigmaS10Tbl st_3324 A0 d1169 = true := checkDesubTree_branchP_of rfl d1169_l0_ok
private theorem st_3324_ok : ∃ st mv, certSigmaS10Tbl.get 3324 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3324) (mv := MD d1169) rfl (checkSigmaMove_desub_of rfl d1169_ok)

private def st_3325 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F])] 3)
private def d1175_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d1175_tl_ok : checkDesubChildren certSigmaS10Tbl st_3325 A0 0 F 1 d1175_tl = true := rfl
private def d1176_tl : List DesubTree := [(DG 3 0),(BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 746 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 748 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d1176_tl_ok : checkDesubChildren certSigmaS10Tbl st_3325 (A0.setP 0 0) 1 T 4 d1176_tl = true := rfl
private def d1177 : DesubTree := (BP 1 [(BS 0 [(DL 0),(DL 0),(DL 0),(DN (SW 745 0 1 0 0 [0,1,2,3,4,5,6,7])),(DL 0),(DN (SW 747 1 0 0 0 [4,6,7,5,0,1,3,2])),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d1177_ok : checkDesubTree certSigmaS10Tbl st_3325 ((A0.setP 0 0).setS 1 3) d1177 = true := rfl
private def d1176_l3 : List DesubTree := d1177 :: d1176_tl
private theorem d1176_l3_ok : checkDesubChildren certSigmaS10Tbl st_3325 (A0.setP 0 0) 1 T 3 d1176_l3 = true := checkDesubChildren_cons_of d1177_ok d1176_tl_ok
private def d1178 : DesubTree := (DG 3 0)
private theorem d1178_ok : checkDesubTree certSigmaS10Tbl st_3325 ((A0.setP 0 0).setS 1 2) d1178 = true := rfl
private def d1176_l2 : List DesubTree := d1178 :: d1176_l3
private theorem d1176_l2_ok : checkDesubChildren certSigmaS10Tbl st_3325 (A0.setP 0 0) 1 T 2 d1176_l2 = true := checkDesubChildren_cons_of d1178_ok d1176_l3_ok
private def d1179 : DesubTree := (DG 3 0)
private theorem d1179_ok : checkDesubTree certSigmaS10Tbl st_3325 ((A0.setP 0 0).setS 1 1) d1179 = true := rfl
private def d1176_l1 : List DesubTree := d1179 :: d1176_l2
private theorem d1176_l1_ok : checkDesubChildren certSigmaS10Tbl st_3325 (A0.setP 0 0) 1 T 1 d1176_l1 = true := checkDesubChildren_cons_of d1179_ok d1176_l2_ok
private def d1180 : DesubTree := (DG 3 0)
private theorem d1180_ok : checkDesubTree certSigmaS10Tbl st_3325 ((A0.setP 0 0).setS 1 0) d1180 = true := rfl
private def d1176_l0 : List DesubTree := d1180 :: d1176_l1
private theorem d1176_l0_ok : checkDesubChildren certSigmaS10Tbl st_3325 (A0.setP 0 0) 1 T 0 d1176_l0 = true := checkDesubChildren_cons_of d1180_ok d1176_l1_ok
private def d1176 : DesubTree := BS 1 d1176_l0
private theorem d1176_ok : checkDesubTree certSigmaS10Tbl st_3325 (A0.setP 0 0) d1176 = true := checkDesubTree_branchS_of rfl d1176_l0_ok
private def d1175_l0 : List DesubTree := d1176 :: d1175_tl
private theorem d1175_l0_ok : checkDesubChildren certSigmaS10Tbl st_3325 A0 0 F 0 d1175_l0 = true := checkDesubChildren_cons_of d1176_ok d1175_tl_ok
private def d1175 : DesubTree := BP 0 d1175_l0
private theorem d1175_ok : checkDesubTree certSigmaS10Tbl st_3325 A0 d1175 = true := checkDesubTree_branchP_of rfl d1175_l0_ok
private theorem st_3325_ok : ∃ st mv, certSigmaS10Tbl.get 3325 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3325) (mv := MD d1175) rfl (checkSigmaMove_desub_of rfl d1175_ok)

theorem sigmaS10P36_ok :
    ∀ i, 3228 ≤ i → i < 3326 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 3276
  · 
    by_cases h1 : i < 3252
    · 
      by_cases h2 : i < 3240
      · 
        by_cases h3 : i < 3234
        · 
          by_cases h4 : i < 3231
          · 
            by_cases h5 : i < 3229
            · exact (by omega : 3228 = i) ▸ st_3228_ok
            · 
              by_cases h6 : i < 3230
              · exact (by omega : 3229 = i) ▸ st_3229_ok
              · exact (by omega : 3230 = i) ▸ st_3230_ok
          · 
            by_cases h7 : i < 3232
            · exact (by omega : 3231 = i) ▸ st_3231_ok
            · 
              by_cases h8 : i < 3233
              · exact (by omega : 3232 = i) ▸ st_3232_ok
              · exact (by omega : 3233 = i) ▸ st_3233_ok
        · 
          by_cases h9 : i < 3237
          · 
            by_cases h10 : i < 3235
            · exact (by omega : 3234 = i) ▸ st_3234_ok
            · 
              by_cases h11 : i < 3236
              · exact (by omega : 3235 = i) ▸ st_3235_ok
              · exact (by omega : 3236 = i) ▸ st_3236_ok
          · 
            by_cases h12 : i < 3238
            · exact (by omega : 3237 = i) ▸ st_3237_ok
            · 
              by_cases h13 : i < 3239
              · exact (by omega : 3238 = i) ▸ st_3238_ok
              · exact (by omega : 3239 = i) ▸ st_3239_ok
      · 
        by_cases h14 : i < 3246
        · 
          by_cases h15 : i < 3243
          · 
            by_cases h16 : i < 3241
            · exact (by omega : 3240 = i) ▸ st_3240_ok
            · 
              by_cases h17 : i < 3242
              · exact (by omega : 3241 = i) ▸ st_3241_ok
              · exact (by omega : 3242 = i) ▸ st_3242_ok
          · 
            by_cases h18 : i < 3244
            · exact (by omega : 3243 = i) ▸ st_3243_ok
            · 
              by_cases h19 : i < 3245
              · exact (by omega : 3244 = i) ▸ st_3244_ok
              · exact (by omega : 3245 = i) ▸ st_3245_ok
        · 
          by_cases h20 : i < 3249
          · 
            by_cases h21 : i < 3247
            · exact (by omega : 3246 = i) ▸ st_3246_ok
            · 
              by_cases h22 : i < 3248
              · exact (by omega : 3247 = i) ▸ st_3247_ok
              · exact (by omega : 3248 = i) ▸ st_3248_ok
          · 
            by_cases h23 : i < 3250
            · exact (by omega : 3249 = i) ▸ st_3249_ok
            · 
              by_cases h24 : i < 3251
              · exact (by omega : 3250 = i) ▸ st_3250_ok
              · exact (by omega : 3251 = i) ▸ st_3251_ok
    · 
      by_cases h25 : i < 3264
      · 
        by_cases h26 : i < 3258
        · 
          by_cases h27 : i < 3255
          · 
            by_cases h28 : i < 3253
            · exact (by omega : 3252 = i) ▸ st_3252_ok
            · 
              by_cases h29 : i < 3254
              · exact (by omega : 3253 = i) ▸ st_3253_ok
              · exact (by omega : 3254 = i) ▸ st_3254_ok
          · 
            by_cases h30 : i < 3256
            · exact (by omega : 3255 = i) ▸ st_3255_ok
            · 
              by_cases h31 : i < 3257
              · exact (by omega : 3256 = i) ▸ st_3256_ok
              · exact (by omega : 3257 = i) ▸ st_3257_ok
        · 
          by_cases h32 : i < 3261
          · 
            by_cases h33 : i < 3259
            · exact (by omega : 3258 = i) ▸ st_3258_ok
            · 
              by_cases h34 : i < 3260
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 3260; omega)
              · exact (by omega : 3260 = i) ▸ st_3260_ok
          · 
            by_cases h35 : i < 3262
            · exact (by omega : 3261 = i) ▸ st_3261_ok
            · 
              by_cases h36 : i < 3263
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 3263; omega)
              · exact (by omega : 3263 = i) ▸ st_3263_ok
      · 
        by_cases h37 : i < 3270
        · 
          by_cases h38 : i < 3267
          · 
            by_cases h39 : i < 3265
            · exact (by omega : 3264 = i) ▸ st_3264_ok
            · 
              by_cases h40 : i < 3266
              · exact (by omega : 3265 = i) ▸ st_3265_ok
              · exact (by omega : 3266 = i) ▸ st_3266_ok
          · 
            by_cases h41 : i < 3268
            · exact (by omega : 3267 = i) ▸ st_3267_ok
            · 
              by_cases h42 : i < 3269
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 3269; omega)
              · exact (by omega : 3269 = i) ▸ st_3269_ok
        · 
          by_cases h43 : i < 3273
          · 
            by_cases h44 : i < 3271
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 3271; omega)
            · 
              by_cases h45 : i < 3272
              · exact (by omega : 3271 = i) ▸ st_3271_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 3273; omega)
          · 
            by_cases h46 : i < 3274
            · exact (by omega : 3273 = i) ▸ st_3273_ok
            · 
              by_cases h47 : i < 3275
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 3275; omega)
              · exact (by omega : 3275 = i) ▸ st_3275_ok
  · 
    by_cases h48 : i < 3301
    · 
      by_cases h49 : i < 3289
      · 
        by_cases h50 : i < 3282
        · 
          by_cases h51 : i < 3279
          · 
            by_cases h52 : i < 3277
            · exact (by omega : 3276 = i) ▸ st_3276_ok
            · 
              by_cases h53 : i < 3278
              · exact (by omega : 3277 = i) ▸ st_3277_ok
              · exact (by omega : 3278 = i) ▸ st_3278_ok
          · 
            by_cases h54 : i < 3280
            · exact (by omega : 3279 = i) ▸ st_3279_ok
            · 
              by_cases h55 : i < 3281
              · exact (by omega : 3280 = i) ▸ st_3280_ok
              · exact (by omega : 3281 = i) ▸ st_3281_ok
        · 
          by_cases h56 : i < 3285
          · 
            by_cases h57 : i < 3283
            · exact (by omega : 3282 = i) ▸ st_3282_ok
            · 
              by_cases h58 : i < 3284
              · exact (by omega : 3283 = i) ▸ st_3283_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 3285; omega)
          · 
            by_cases h59 : i < 3286
            · exact (by omega : 3285 = i) ▸ st_3285_ok
            · 
              by_cases h60 : i < 3288
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 3288; omega)
              · exact (by omega : 3288 = i) ▸ st_3288_ok
      · 
        by_cases h61 : i < 3295
        · 
          by_cases h62 : i < 3292
          · 
            by_cases h63 : i < 3290
            · exact (by omega : 3289 = i) ▸ st_3289_ok
            · 
              by_cases h64 : i < 3291
              · exact (by omega : 3290 = i) ▸ st_3290_ok
              · exact (by omega : 3291 = i) ▸ st_3291_ok
          · 
            by_cases h65 : i < 3293
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 3293; omega)
            · 
              by_cases h66 : i < 3294
              · exact (by omega : 3293 = i) ▸ st_3293_ok
              · exact (by omega : 3294 = i) ▸ st_3294_ok
        · 
          by_cases h67 : i < 3298
          · 
            by_cases h68 : i < 3296
            · exact (by omega : 3295 = i) ▸ st_3295_ok
            · 
              by_cases h69 : i < 3297
              · exact (by omega : 3296 = i) ▸ st_3296_ok
              · exact (by omega : 3297 = i) ▸ st_3297_ok
          · 
            by_cases h70 : i < 3299
            · exact (by omega : 3298 = i) ▸ st_3298_ok
            · 
              by_cases h71 : i < 3300
              · exact (by omega : 3299 = i) ▸ st_3299_ok
              · exact (by omega : 3300 = i) ▸ st_3300_ok
    · 
      by_cases h72 : i < 3313
      · 
        by_cases h73 : i < 3307
        · 
          by_cases h74 : i < 3304
          · 
            by_cases h75 : i < 3302
            · exact (by omega : 3301 = i) ▸ st_3301_ok
            · 
              by_cases h76 : i < 3303
              · exact (by omega : 3302 = i) ▸ st_3302_ok
              · exact (by omega : 3303 = i) ▸ st_3303_ok
          · 
            by_cases h77 : i < 3305
            · exact (by omega : 3304 = i) ▸ st_3304_ok
            · 
              by_cases h78 : i < 3306
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 3306; omega)
              · exact (by omega : 3306 = i) ▸ st_3306_ok
        · 
          by_cases h79 : i < 3310
          · 
            by_cases h80 : i < 3308
            · exact (by omega : 3307 = i) ▸ st_3307_ok
            · 
              by_cases h81 : i < 3309
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 3309; omega)
              · exact (by omega : 3309 = i) ▸ st_3309_ok
          · 
            by_cases h82 : i < 3311
            · exact (by omega : 3310 = i) ▸ st_3310_ok
            · 
              by_cases h83 : i < 3312
              · exact (by omega : 3311 = i) ▸ st_3311_ok
              · exact (by omega : 3312 = i) ▸ st_3312_ok
      · 
        by_cases h84 : i < 3319
        · 
          by_cases h85 : i < 3316
          · 
            by_cases h86 : i < 3314
            · exact (by omega : 3313 = i) ▸ st_3313_ok
            · 
              by_cases h87 : i < 3315
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 3315; omega)
              · exact (by omega : 3315 = i) ▸ st_3315_ok
          · 
            by_cases h88 : i < 3317
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 3317; omega)
            · 
              by_cases h89 : i < 3318
              · exact (by omega : 3317 = i) ▸ st_3317_ok
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 3319; omega)
        · 
          by_cases h90 : i < 3322
          · 
            by_cases h91 : i < 3320
            · exact (by omega : 3319 = i) ▸ st_3319_ok
            · 
              by_cases h92 : i < 3321
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 3321; omega)
              · exact (by omega : 3321 = i) ▸ st_3321_ok
          · 
            by_cases h93 : i < 3324
            · 
              by_cases h94 : i < 3323
              · exact (by omega : 3322 = i) ▸ st_3322_ok
              · exact (by omega : 3323 = i) ▸ st_3323_ok
            · 
              by_cases h95 : i < 3325
              · exact (by omega : 3324 = i) ▸ st_3324_ok
              · exact (by omega : 3325 = i) ▸ st_3325_ok

end SigmaS10P36

end XYXAvoid
