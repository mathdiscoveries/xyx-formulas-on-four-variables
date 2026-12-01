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
# Pure-Kernel `W_sigma` Verification Part 2 for `S10` (states 176..176)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P2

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

private def st_176 : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,3,2] [[],[]] [] []),(SF [3,1,3] [[],[]] [] []),(SF [3,2,3] [[],[]] [] [])] 3)
private def h2 : HereWit := (HS (SW 681 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_176 2 [F] h2 = true := rfl
private def h4 : HereWit := (HS (SW 683 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,F] t5 = true := rfl
private def h7_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T] [F,F,T]),(SF [3] [] [F,F,T] [F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T]] [] [])] 3)
private def d8_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(BS 0 [(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d8_tl_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 0 F 1 d8_tl = true := rfl
private def d9 : DesubTree := (BS 1 [(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d9_ok : checkDesubTree certSigmaS10Tbl h7_st (A0.setP 0 0) d9 = true := rfl
private def d8_l0 : List DesubTree := d9 :: d8_tl
private theorem d8_l0_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 0 F 0 d8_l0 = true := checkDesubChildren_cons_of d9_ok d8_tl_ok
private def d8 : DesubTree := BP 0 d8_l0
private theorem d8_ok : checkDesubTree certSigmaS10Tbl h7_st A0 d8 = true := checkDesubTree_branchP_of rfl d8_l0_ok
private def h7 : HereWit := HD d8
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T] h7 = true := checkHereWit_deadDesub_of (st' := h7_st) rfl d8_ok
private def h11_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F] [F,F,T,F]),(SF [3] [] [F,F,T,F] [F,F,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F]] [] [])] 3)
private def d12_tl : List DesubTree := [(DR 6),(DR 6),(BS 1 [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d12_tl_ok : checkDesubChildren certSigmaS10Tbl h11_st A0 0 F 4 d12_tl = true := rfl
private def d13 : DesubTree := (DR 6)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl h11_st (A0.setP 0 3) d13 = true := rfl
private def d12_l3 : List DesubTree := d13 :: d12_tl
private theorem d12_l3_ok : checkDesubChildren certSigmaS10Tbl h11_st A0 0 F 3 d12_l3 = true := checkDesubChildren_cons_of d13_ok d12_tl_ok
private def d14 : DesubTree := (DR 6)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl h11_st (A0.setP 0 2) d14 = true := rfl
private def d12_l2 : List DesubTree := d14 :: d12_l3
private theorem d12_l2_ok : checkDesubChildren certSigmaS10Tbl h11_st A0 0 F 2 d12_l2 = true := checkDesubChildren_cons_of d14_ok d12_l3_ok
private def d15 : DesubTree := (DR 6)
private theorem d15_ok : checkDesubTree certSigmaS10Tbl h11_st (A0.setP 0 1) d15 = true := rfl
private def d12_l1 : List DesubTree := d15 :: d12_l2
private theorem d12_l1_ok : checkDesubChildren certSigmaS10Tbl h11_st A0 0 F 1 d12_l1 = true := checkDesubChildren_cons_of d15_ok d12_l2_ok
private def d16 : DesubTree := (BS 1 [(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d16_ok : checkDesubTree certSigmaS10Tbl h11_st (A0.setP 0 0) d16 = true := rfl
private def d12_l0 : List DesubTree := d16 :: d12_l1
private theorem d12_l0_ok : checkDesubChildren certSigmaS10Tbl h11_st A0 0 F 0 d12_l0 = true := checkDesubChildren_cons_of d16_ok d12_l1_ok
private def d12 : DesubTree := BP 0 d12_l0
private theorem d12_ok : checkDesubTree certSigmaS10Tbl h11_st A0 d12 = true := checkDesubTree_branchP_of rfl d12_l0_ok
private def h11 : HereWit := HD d12
private theorem h11_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F] h11 = true := checkHereWit_deadDesub_of (st' := h11_st) rfl d12_ok
private def h18_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,F] [F,F,T,F,F]),(SF [3] [] [F,F,T,F,F] [F,F,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,F]] [] [])] 3)
private def d19_tl : List DesubTree := [(DR 6),(DR 6),(BS 1 [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS10Tbl h18_st A0 0 F 4 d19_tl = true := rfl
private def d20 : DesubTree := (DR 6)
private theorem d20_ok : checkDesubTree certSigmaS10Tbl h18_st (A0.setP 0 3) d20 = true := rfl
private def d19_l3 : List DesubTree := d20 :: d19_tl
private theorem d19_l3_ok : checkDesubChildren certSigmaS10Tbl h18_st A0 0 F 3 d19_l3 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DR 6)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl h18_st (A0.setP 0 2) d21 = true := rfl
private def d19_l2 : List DesubTree := d21 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS10Tbl h18_st A0 0 F 2 d19_l2 = true := checkDesubChildren_cons_of d21_ok d19_l3_ok
private def d22 : DesubTree := (DR 6)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl h18_st (A0.setP 0 1) d22 = true := rfl
private def d19_l1 : List DesubTree := d22 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS10Tbl h18_st A0 0 F 1 d19_l1 = true := checkDesubChildren_cons_of d22_ok d19_l2_ok
private def d23 : DesubTree := (DR 6)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl h18_st (A0.setP 0 0) d23 = true := rfl
private def d19_l0 : List DesubTree := d23 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS10Tbl h18_st A0 0 F 0 d19_l0 = true := checkDesubChildren_cons_of d23_ok d19_l1_ok
private def d19 : DesubTree := BP 0 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS10Tbl h18_st A0 d19 = true := checkDesubTree_branchP_of rfl d19_l0_ok
private def h18 : HereWit := HD d19
private theorem h18_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F] h18 = true := checkHereWit_deadDesub_of (st' := h18_st) rfl d19_ok
private def t24 : ShortTree := PF
private theorem t24_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,F] t24 = true := rfl
private def h26_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,F,T] [F,F,T,F,F,T]),(SF [3] [] [F,F,T,F,F,T] [F,F,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,F,T]] [] [])] 3)
private def d27_tl : List DesubTree := [(DR 6),(DR 6),(BS 1 [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d27_tl_ok : checkDesubChildren certSigmaS10Tbl h26_st A0 0 F 4 d27_tl = true := rfl
private def d28 : DesubTree := (DR 6)
private theorem d28_ok : checkDesubTree certSigmaS10Tbl h26_st (A0.setP 0 3) d28 = true := rfl
private def d27_l3 : List DesubTree := d28 :: d27_tl
private theorem d27_l3_ok : checkDesubChildren certSigmaS10Tbl h26_st A0 0 F 3 d27_l3 = true := checkDesubChildren_cons_of d28_ok d27_tl_ok
private def d29 : DesubTree := (DR 6)
private theorem d29_ok : checkDesubTree certSigmaS10Tbl h26_st (A0.setP 0 2) d29 = true := rfl
private def d27_l2 : List DesubTree := d29 :: d27_l3
private theorem d27_l2_ok : checkDesubChildren certSigmaS10Tbl h26_st A0 0 F 2 d27_l2 = true := checkDesubChildren_cons_of d29_ok d27_l3_ok
private def d30 : DesubTree := (DR 6)
private theorem d30_ok : checkDesubTree certSigmaS10Tbl h26_st (A0.setP 0 1) d30 = true := rfl
private def d27_l1 : List DesubTree := d30 :: d27_l2
private theorem d27_l1_ok : checkDesubChildren certSigmaS10Tbl h26_st A0 0 F 1 d27_l1 = true := checkDesubChildren_cons_of d30_ok d27_l2_ok
private def d31 : DesubTree := (DR 6)
private theorem d31_ok : checkDesubTree certSigmaS10Tbl h26_st (A0.setP 0 0) d31 = true := rfl
private def d27_l0 : List DesubTree := d31 :: d27_l1
private theorem d27_l0_ok : checkDesubChildren certSigmaS10Tbl h26_st A0 0 F 0 d27_l0 = true := checkDesubChildren_cons_of d31_ok d27_l1_ok
private def d27 : DesubTree := BP 0 d27_l0
private theorem d27_ok : checkDesubTree certSigmaS10Tbl h26_st A0 d27 = true := checkDesubTree_branchP_of rfl d27_l0_ok
private def h26 : HereWit := HD d27
private theorem h26_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T] h26 = true := checkHereWit_deadDesub_of (st' := h26_st) rfl d27_ok
private def h33 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h33_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,F] h33 = true := rfl
private def t34 : ShortTree := PF
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F,F] t34 = true := rfl
private def h36_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T]),(SF [3] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,F,T,F,T]] [] [])] 3)
private def d37_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d37_tl_ok : checkDesubChildren certSigmaS10Tbl h36_st A0 0 T 7 d37_tl = true := rfl
private def d38_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)])]
private theorem d38_tl_ok : checkDesubChildren certSigmaS10Tbl h36_st (A0.setS 0 6) 1 F 4 d38_tl = true := rfl
private def d39 : DesubTree := (DG 0 1)
private theorem d39_ok : checkDesubTree certSigmaS10Tbl h36_st ((A0.setS 0 6).setP 1 3) d39 = true := rfl
private def d38_l3 : List DesubTree := d39 :: d38_tl
private theorem d38_l3_ok : checkDesubChildren certSigmaS10Tbl h36_st (A0.setS 0 6) 1 F 3 d38_l3 = true := checkDesubChildren_cons_of d39_ok d38_tl_ok
private def d40 : DesubTree := (DG 0 1)
private theorem d40_ok : checkDesubTree certSigmaS10Tbl h36_st ((A0.setS 0 6).setP 1 2) d40 = true := rfl
private def d38_l2 : List DesubTree := d40 :: d38_l3
private theorem d38_l2_ok : checkDesubChildren certSigmaS10Tbl h36_st (A0.setS 0 6) 1 F 2 d38_l2 = true := checkDesubChildren_cons_of d40_ok d38_l3_ok
private def d41 : DesubTree := (DG 0 1)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl h36_st ((A0.setS 0 6).setP 1 1) d41 = true := rfl
private def d38_l1 : List DesubTree := d41 :: d38_l2
private theorem d38_l1_ok : checkDesubChildren certSigmaS10Tbl h36_st (A0.setS 0 6) 1 F 1 d38_l1 = true := checkDesubChildren_cons_of d41_ok d38_l2_ok
private def d42 : DesubTree := (DG 0 1)
private theorem d42_ok : checkDesubTree certSigmaS10Tbl h36_st ((A0.setS 0 6).setP 1 0) d42 = true := rfl
private def d38_l0 : List DesubTree := d42 :: d38_l1
private theorem d38_l0_ok : checkDesubChildren certSigmaS10Tbl h36_st (A0.setS 0 6) 1 F 0 d38_l0 = true := checkDesubChildren_cons_of d42_ok d38_l1_ok
private def d38 : DesubTree := BP 1 d38_l0
private theorem d38_ok : checkDesubTree certSigmaS10Tbl h36_st (A0.setS 0 6) d38 = true := checkDesubTree_branchP_of rfl d38_l0_ok
private def d37_l6 : List DesubTree := d38 :: d37_tl
private theorem d37_l6_ok : checkDesubChildren certSigmaS10Tbl h36_st A0 0 T 6 d37_l6 = true := checkDesubChildren_cons_of d38_ok d37_tl_ok
private def d43 : DesubTree := (DL 6)
private theorem d43_ok : checkDesubTree certSigmaS10Tbl h36_st (A0.setS 0 5) d43 = true := rfl
private def d37_l5 : List DesubTree := d43 :: d37_l6
private theorem d37_l5_ok : checkDesubChildren certSigmaS10Tbl h36_st A0 0 T 5 d37_l5 = true := checkDesubChildren_cons_of d43_ok d37_l6_ok
private def d44 : DesubTree := (DL 6)
private theorem d44_ok : checkDesubTree certSigmaS10Tbl h36_st (A0.setS 0 4) d44 = true := rfl
private def d37_l4 : List DesubTree := d44 :: d37_l5
private theorem d37_l4_ok : checkDesubChildren certSigmaS10Tbl h36_st A0 0 T 4 d37_l4 = true := checkDesubChildren_cons_of d44_ok d37_l5_ok
private def d45 : DesubTree := (DL 6)
private theorem d45_ok : checkDesubTree certSigmaS10Tbl h36_st (A0.setS 0 3) d45 = true := rfl
private def d37_l3 : List DesubTree := d45 :: d37_l4
private theorem d37_l3_ok : checkDesubChildren certSigmaS10Tbl h36_st A0 0 T 3 d37_l3 = true := checkDesubChildren_cons_of d45_ok d37_l4_ok
private def d46 : DesubTree := (DL 6)
private theorem d46_ok : checkDesubTree certSigmaS10Tbl h36_st (A0.setS 0 2) d46 = true := rfl
private def d37_l2 : List DesubTree := d46 :: d37_l3
private theorem d37_l2_ok : checkDesubChildren certSigmaS10Tbl h36_st A0 0 T 2 d37_l2 = true := checkDesubChildren_cons_of d46_ok d37_l3_ok
private def d47 : DesubTree := (DL 6)
private theorem d47_ok : checkDesubTree certSigmaS10Tbl h36_st (A0.setS 0 1) d47 = true := rfl
private def d37_l1 : List DesubTree := d47 :: d37_l2
private theorem d37_l1_ok : checkDesubChildren certSigmaS10Tbl h36_st A0 0 T 1 d37_l1 = true := checkDesubChildren_cons_of d47_ok d37_l2_ok
private def d48 : DesubTree := (DL 6)
private theorem d48_ok : checkDesubTree certSigmaS10Tbl h36_st (A0.setS 0 0) d48 = true := rfl
private def d37_l0 : List DesubTree := d48 :: d37_l1
private theorem d37_l0_ok : checkDesubChildren certSigmaS10Tbl h36_st A0 0 T 0 d37_l0 = true := checkDesubChildren_cons_of d48_ok d37_l1_ok
private def d37 : DesubTree := BS 0 d37_l0
private theorem d37_ok : checkDesubTree certSigmaS10Tbl h36_st A0 d37 = true := checkDesubTree_branchS_of rfl d37_l0_ok
private def h36 : HereWit := HD d37
private theorem h36_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,F,T] h36 = true := checkHereWit_deadDesub_of (st' := h36_st) rfl d37_ok
private def t49 : ShortTree := PF
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F,T,F] t49 = true := rfl
private def h51 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h51_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,F,T,T] h51 = true := rfl
private def h53_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [3] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,F,T,F,T,T,F]] [] [])] 3)
private def d54_tl : List DesubTree := [(DR 6),(DR 6),(BS 1 [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d54_tl_ok : checkDesubChildren certSigmaS10Tbl h53_st A0 0 F 4 d54_tl = true := rfl
private def d55 : DesubTree := (DR 6)
private theorem d55_ok : checkDesubTree certSigmaS10Tbl h53_st (A0.setP 0 3) d55 = true := rfl
private def d54_l3 : List DesubTree := d55 :: d54_tl
private theorem d54_l3_ok : checkDesubChildren certSigmaS10Tbl h53_st A0 0 F 3 d54_l3 = true := checkDesubChildren_cons_of d55_ok d54_tl_ok
private def d56 : DesubTree := (DR 6)
private theorem d56_ok : checkDesubTree certSigmaS10Tbl h53_st (A0.setP 0 2) d56 = true := rfl
private def d54_l2 : List DesubTree := d56 :: d54_l3
private theorem d54_l2_ok : checkDesubChildren certSigmaS10Tbl h53_st A0 0 F 2 d54_l2 = true := checkDesubChildren_cons_of d56_ok d54_l3_ok
private def d57 : DesubTree := (DR 6)
private theorem d57_ok : checkDesubTree certSigmaS10Tbl h53_st (A0.setP 0 1) d57 = true := rfl
private def d54_l1 : List DesubTree := d57 :: d54_l2
private theorem d54_l1_ok : checkDesubChildren certSigmaS10Tbl h53_st A0 0 F 1 d54_l1 = true := checkDesubChildren_cons_of d57_ok d54_l2_ok
private def d58 : DesubTree := (DR 6)
private theorem d58_ok : checkDesubTree certSigmaS10Tbl h53_st (A0.setP 0 0) d58 = true := rfl
private def d54_l0 : List DesubTree := d58 :: d54_l1
private theorem d54_l0_ok : checkDesubChildren certSigmaS10Tbl h53_st A0 0 F 0 d54_l0 = true := checkDesubChildren_cons_of d58_ok d54_l1_ok
private def d54 : DesubTree := BP 0 d54_l0
private theorem d54_ok : checkDesubTree certSigmaS10Tbl h53_st A0 d54 = true := checkDesubTree_branchP_of rfl d54_l0_ok
private def h53 : HereWit := HD d54
private theorem h53_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,F,T,T,F] h53 = true := checkHereWit_deadDesub_of (st' := h53_st) rfl d54_ok
private def h60_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [3] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,F,T,F,T,T,F,F]] [] [])] 3)
private def d61_tl : List DesubTree := [(DR 6),(DR 6),(BS 1 [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d61_tl_ok : checkDesubChildren certSigmaS10Tbl h60_st A0 0 F 4 d61_tl = true := rfl
private def d62 : DesubTree := (DR 6)
private theorem d62_ok : checkDesubTree certSigmaS10Tbl h60_st (A0.setP 0 3) d62 = true := rfl
private def d61_l3 : List DesubTree := d62 :: d61_tl
private theorem d61_l3_ok : checkDesubChildren certSigmaS10Tbl h60_st A0 0 F 3 d61_l3 = true := checkDesubChildren_cons_of d62_ok d61_tl_ok
private def d63 : DesubTree := (DR 6)
private theorem d63_ok : checkDesubTree certSigmaS10Tbl h60_st (A0.setP 0 2) d63 = true := rfl
private def d61_l2 : List DesubTree := d63 :: d61_l3
private theorem d61_l2_ok : checkDesubChildren certSigmaS10Tbl h60_st A0 0 F 2 d61_l2 = true := checkDesubChildren_cons_of d63_ok d61_l3_ok
private def d64 : DesubTree := (DR 6)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl h60_st (A0.setP 0 1) d64 = true := rfl
private def d61_l1 : List DesubTree := d64 :: d61_l2
private theorem d61_l1_ok : checkDesubChildren certSigmaS10Tbl h60_st A0 0 F 1 d61_l1 = true := checkDesubChildren_cons_of d64_ok d61_l2_ok
private def d65 : DesubTree := (DR 6)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl h60_st (A0.setP 0 0) d65 = true := rfl
private def d61_l0 : List DesubTree := d65 :: d61_l1
private theorem d61_l0_ok : checkDesubChildren certSigmaS10Tbl h60_st A0 0 F 0 d61_l0 = true := checkDesubChildren_cons_of d65_ok d61_l1_ok
private def d61 : DesubTree := BP 0 d61_l0
private theorem d61_ok : checkDesubTree certSigmaS10Tbl h60_st A0 d61 = true := checkDesubTree_branchP_of rfl d61_l0_ok
private def h60 : HereWit := HD d61
private theorem h60_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,F,T,T,F,F] h60 = true := checkHereWit_deadDesub_of (st' := h60_st) rfl d61_ok
private def t66 : ShortTree := PF
private theorem t66_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F,T,T,F,F,F] t66 = true := rfl
private def h68_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [3] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] [])] 3)
private def d69_tl : List DesubTree := [(DR 6),(DR 6),(BS 1 [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6)]
private theorem d69_tl_ok : checkDesubChildren certSigmaS10Tbl h68_st A0 0 F 4 d69_tl = true := rfl
private def d70 : DesubTree := (DR 6)
private theorem d70_ok : checkDesubTree certSigmaS10Tbl h68_st (A0.setP 0 3) d70 = true := rfl
private def d69_l3 : List DesubTree := d70 :: d69_tl
private theorem d69_l3_ok : checkDesubChildren certSigmaS10Tbl h68_st A0 0 F 3 d69_l3 = true := checkDesubChildren_cons_of d70_ok d69_tl_ok
private def d71 : DesubTree := (DR 6)
private theorem d71_ok : checkDesubTree certSigmaS10Tbl h68_st (A0.setP 0 2) d71 = true := rfl
private def d69_l2 : List DesubTree := d71 :: d69_l3
private theorem d69_l2_ok : checkDesubChildren certSigmaS10Tbl h68_st A0 0 F 2 d69_l2 = true := checkDesubChildren_cons_of d71_ok d69_l3_ok
private def d72 : DesubTree := (DR 6)
private theorem d72_ok : checkDesubTree certSigmaS10Tbl h68_st (A0.setP 0 1) d72 = true := rfl
private def d69_l1 : List DesubTree := d72 :: d69_l2
private theorem d69_l1_ok : checkDesubChildren certSigmaS10Tbl h68_st A0 0 F 1 d69_l1 = true := checkDesubChildren_cons_of d72_ok d69_l2_ok
private def d73 : DesubTree := (DR 6)
private theorem d73_ok : checkDesubTree certSigmaS10Tbl h68_st (A0.setP 0 0) d73 = true := rfl
private def d69_l0 : List DesubTree := d73 :: d69_l1
private theorem d69_l0_ok : checkDesubChildren certSigmaS10Tbl h68_st A0 0 F 0 d69_l0 = true := checkDesubChildren_cons_of d73_ok d69_l1_ok
private def d69 : DesubTree := BP 0 d69_l0
private theorem d69_ok : checkDesubTree certSigmaS10Tbl h68_st A0 d69 = true := checkDesubTree_branchP_of rfl d69_l0_ok
private def h68 : HereWit := HD d69
private theorem h68_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,F,T,T,F,F,T] h68 = true := checkHereWit_deadDesub_of (st' := h68_st) rfl d69_ok
private def t67 : ShortTree := SL h68
private theorem t67_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F,T,T,F,F,T] t67 = true := checkShortTree_leaf_of rfl h68_ok
private def t59 : ShortTree := SN (some h60) t66 t67
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F,T,T,F,F] t59 = true := checkShortTree_node_of h60_ok t66_ok t67_ok
private def t74 : ShortTree := PF
private theorem t74_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F,T,T,F,T] t74 = true := rfl
private def t52 : ShortTree := SN (some h53) t59 t74
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F,T,T,F] t52 = true := checkShortTree_node_of h53_ok t59_ok t74_ok
private def t75 : ShortTree := PF
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F,T,T,T] t75 = true := rfl
private def t50 : ShortTree := SN (some h51) t52 t75
private theorem t50_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F,T,T] t50 = true := checkShortTree_node_of h51_ok t52_ok t75_ok
private def t35 : ShortTree := SN (some h36) t49 t50
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F,T] t35 = true := checkShortTree_node_of h36_ok t49_ok t50_ok
private def t32 : ShortTree := SN (some h33) t34 t35
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,F] t32 = true := checkShortTree_node_of h33_ok t34_ok t35_ok
private def h77 : HereWit := (HS (SW 504 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h77_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,T] h77 = true := rfl
private def h79 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h79_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,T,F] h79 = true := rfl
private def h81_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [3] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,F,T,T,F,F]] [] [])] 3)
private def d82_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d82_tl_ok : checkDesubChildren certSigmaS10Tbl h81_st A0 0 T 7 d82_tl = true := rfl
private def d83_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)])]
private theorem d83_tl_ok : checkDesubChildren certSigmaS10Tbl h81_st (A0.setS 0 6) 1 F 4 d83_tl = true := rfl
private def d84 : DesubTree := (DG 0 1)
private theorem d84_ok : checkDesubTree certSigmaS10Tbl h81_st ((A0.setS 0 6).setP 1 3) d84 = true := rfl
private def d83_l3 : List DesubTree := d84 :: d83_tl
private theorem d83_l3_ok : checkDesubChildren certSigmaS10Tbl h81_st (A0.setS 0 6) 1 F 3 d83_l3 = true := checkDesubChildren_cons_of d84_ok d83_tl_ok
private def d85 : DesubTree := (DG 0 1)
private theorem d85_ok : checkDesubTree certSigmaS10Tbl h81_st ((A0.setS 0 6).setP 1 2) d85 = true := rfl
private def d83_l2 : List DesubTree := d85 :: d83_l3
private theorem d83_l2_ok : checkDesubChildren certSigmaS10Tbl h81_st (A0.setS 0 6) 1 F 2 d83_l2 = true := checkDesubChildren_cons_of d85_ok d83_l3_ok
private def d86 : DesubTree := (DG 0 1)
private theorem d86_ok : checkDesubTree certSigmaS10Tbl h81_st ((A0.setS 0 6).setP 1 1) d86 = true := rfl
private def d83_l1 : List DesubTree := d86 :: d83_l2
private theorem d83_l1_ok : checkDesubChildren certSigmaS10Tbl h81_st (A0.setS 0 6) 1 F 1 d83_l1 = true := checkDesubChildren_cons_of d86_ok d83_l2_ok
private def d87 : DesubTree := (DG 0 1)
private theorem d87_ok : checkDesubTree certSigmaS10Tbl h81_st ((A0.setS 0 6).setP 1 0) d87 = true := rfl
private def d83_l0 : List DesubTree := d87 :: d83_l1
private theorem d83_l0_ok : checkDesubChildren certSigmaS10Tbl h81_st (A0.setS 0 6) 1 F 0 d83_l0 = true := checkDesubChildren_cons_of d87_ok d83_l1_ok
private def d83 : DesubTree := BP 1 d83_l0
private theorem d83_ok : checkDesubTree certSigmaS10Tbl h81_st (A0.setS 0 6) d83 = true := checkDesubTree_branchP_of rfl d83_l0_ok
private def d82_l6 : List DesubTree := d83 :: d82_tl
private theorem d82_l6_ok : checkDesubChildren certSigmaS10Tbl h81_st A0 0 T 6 d82_l6 = true := checkDesubChildren_cons_of d83_ok d82_tl_ok
private def d88 : DesubTree := (DL 6)
private theorem d88_ok : checkDesubTree certSigmaS10Tbl h81_st (A0.setS 0 5) d88 = true := rfl
private def d82_l5 : List DesubTree := d88 :: d82_l6
private theorem d82_l5_ok : checkDesubChildren certSigmaS10Tbl h81_st A0 0 T 5 d82_l5 = true := checkDesubChildren_cons_of d88_ok d82_l6_ok
private def d89 : DesubTree := (DL 6)
private theorem d89_ok : checkDesubTree certSigmaS10Tbl h81_st (A0.setS 0 4) d89 = true := rfl
private def d82_l4 : List DesubTree := d89 :: d82_l5
private theorem d82_l4_ok : checkDesubChildren certSigmaS10Tbl h81_st A0 0 T 4 d82_l4 = true := checkDesubChildren_cons_of d89_ok d82_l5_ok
private def d90 : DesubTree := (DL 6)
private theorem d90_ok : checkDesubTree certSigmaS10Tbl h81_st (A0.setS 0 3) d90 = true := rfl
private def d82_l3 : List DesubTree := d90 :: d82_l4
private theorem d82_l3_ok : checkDesubChildren certSigmaS10Tbl h81_st A0 0 T 3 d82_l3 = true := checkDesubChildren_cons_of d90_ok d82_l4_ok
private def d91 : DesubTree := (DL 6)
private theorem d91_ok : checkDesubTree certSigmaS10Tbl h81_st (A0.setS 0 2) d91 = true := rfl
private def d82_l2 : List DesubTree := d91 :: d82_l3
private theorem d82_l2_ok : checkDesubChildren certSigmaS10Tbl h81_st A0 0 T 2 d82_l2 = true := checkDesubChildren_cons_of d91_ok d82_l3_ok
private def d92 : DesubTree := (DL 6)
private theorem d92_ok : checkDesubTree certSigmaS10Tbl h81_st (A0.setS 0 1) d92 = true := rfl
private def d82_l1 : List DesubTree := d92 :: d82_l2
private theorem d82_l1_ok : checkDesubChildren certSigmaS10Tbl h81_st A0 0 T 1 d82_l1 = true := checkDesubChildren_cons_of d92_ok d82_l2_ok
private def d93 : DesubTree := (DL 6)
private theorem d93_ok : checkDesubTree certSigmaS10Tbl h81_st (A0.setS 0 0) d93 = true := rfl
private def d82_l0 : List DesubTree := d93 :: d82_l1
private theorem d82_l0_ok : checkDesubChildren certSigmaS10Tbl h81_st A0 0 T 0 d82_l0 = true := checkDesubChildren_cons_of d93_ok d82_l1_ok
private def d82 : DesubTree := BS 0 d82_l0
private theorem d82_ok : checkDesubTree certSigmaS10Tbl h81_st A0 d82 = true := checkDesubTree_branchS_of rfl d82_l0_ok
private def h81 : HereWit := HD d82
private theorem h81_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,T,F,F] h81 = true := checkHereWit_deadDesub_of (st' := h81_st) rfl d82_ok
private def t94 : ShortTree := PF
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T,F,F,F] t94 = true := rfl
private def h96 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,T,F,F,T] h96 = true := rfl
private def h98 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h98_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,F,T,T,F,F,T,F] h98 = true := rfl
private def t99 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6)])))
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T,F,F,T,F,F] t99 = true := rfl
private def t100 : ShortTree := PF
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T,F,F,T,F,T] t100 = true := rfl
private def t97 : ShortTree := SN (some h98) t99 t100
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T,F,F,T,F] t97 = true := checkShortTree_node_of h98_ok t99_ok t100_ok
private def t101 : ShortTree := PF
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T,F,F,T,T] t101 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t101
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T,F,F,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t101_ok
private def t80 : ShortTree := SN (some h81) t94 t95
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T,F,F] t80 = true := checkShortTree_node_of h81_ok t94_ok t95_ok
private def t102 : ShortTree := PF
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T,F,T] t102 = true := rfl
private def t78 : ShortTree := SN (some h79) t80 t102
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T,F] t78 = true := checkShortTree_node_of h79_ok t80_ok t102_ok
private def t103 : ShortTree := PF
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T,T] t103 = true := rfl
private def t76 : ShortTree := SN (some h77) t78 t103
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T,T] t76 = true := checkShortTree_node_of h77_ok t78_ok t103_ok
private def t25 : ShortTree := SN (some h26) t32 t76
private theorem t25_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F,T] t25 = true := checkShortTree_node_of h26_ok t32_ok t76_ok
private def t17 : ShortTree := SN (some h18) t24 t25
private theorem t17_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,F] t17 = true := checkShortTree_node_of h18_ok t24_ok t25_ok
private def h105_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [3] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,T]] [] [])] 3)
private def d106_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d106_tl_ok : checkDesubChildren certSigmaS10Tbl h105_st A0 0 T 7 d106_tl = true := rfl
private def d107_tl : List DesubTree := [(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d107_tl_ok : checkDesubChildren certSigmaS10Tbl h105_st (A0.setS 0 6) 1 F 4 d107_tl = true := rfl
private def d108 : DesubTree := (DG 0 1)
private theorem d108_ok : checkDesubTree certSigmaS10Tbl h105_st ((A0.setS 0 6).setP 1 3) d108 = true := rfl
private def d107_l3 : List DesubTree := d108 :: d107_tl
private theorem d107_l3_ok : checkDesubChildren certSigmaS10Tbl h105_st (A0.setS 0 6) 1 F 3 d107_l3 = true := checkDesubChildren_cons_of d108_ok d107_tl_ok
private def d109 : DesubTree := (DG 0 1)
private theorem d109_ok : checkDesubTree certSigmaS10Tbl h105_st ((A0.setS 0 6).setP 1 2) d109 = true := rfl
private def d107_l2 : List DesubTree := d109 :: d107_l3
private theorem d107_l2_ok : checkDesubChildren certSigmaS10Tbl h105_st (A0.setS 0 6) 1 F 2 d107_l2 = true := checkDesubChildren_cons_of d109_ok d107_l3_ok
private def d110 : DesubTree := (DG 0 1)
private theorem d110_ok : checkDesubTree certSigmaS10Tbl h105_st ((A0.setS 0 6).setP 1 1) d110 = true := rfl
private def d107_l1 : List DesubTree := d110 :: d107_l2
private theorem d107_l1_ok : checkDesubChildren certSigmaS10Tbl h105_st (A0.setS 0 6) 1 F 1 d107_l1 = true := checkDesubChildren_cons_of d110_ok d107_l2_ok
private def d111 : DesubTree := (DG 0 1)
private theorem d111_ok : checkDesubTree certSigmaS10Tbl h105_st ((A0.setS 0 6).setP 1 0) d111 = true := rfl
private def d107_l0 : List DesubTree := d111 :: d107_l1
private theorem d107_l0_ok : checkDesubChildren certSigmaS10Tbl h105_st (A0.setS 0 6) 1 F 0 d107_l0 = true := checkDesubChildren_cons_of d111_ok d107_l1_ok
private def d107 : DesubTree := BP 1 d107_l0
private theorem d107_ok : checkDesubTree certSigmaS10Tbl h105_st (A0.setS 0 6) d107 = true := checkDesubTree_branchP_of rfl d107_l0_ok
private def d106_l6 : List DesubTree := d107 :: d106_tl
private theorem d106_l6_ok : checkDesubChildren certSigmaS10Tbl h105_st A0 0 T 6 d106_l6 = true := checkDesubChildren_cons_of d107_ok d106_tl_ok
private def d112 : DesubTree := (DL 6)
private theorem d112_ok : checkDesubTree certSigmaS10Tbl h105_st (A0.setS 0 5) d112 = true := rfl
private def d106_l5 : List DesubTree := d112 :: d106_l6
private theorem d106_l5_ok : checkDesubChildren certSigmaS10Tbl h105_st A0 0 T 5 d106_l5 = true := checkDesubChildren_cons_of d112_ok d106_l6_ok
private def d113 : DesubTree := (DL 6)
private theorem d113_ok : checkDesubTree certSigmaS10Tbl h105_st (A0.setS 0 4) d113 = true := rfl
private def d106_l4 : List DesubTree := d113 :: d106_l5
private theorem d106_l4_ok : checkDesubChildren certSigmaS10Tbl h105_st A0 0 T 4 d106_l4 = true := checkDesubChildren_cons_of d113_ok d106_l5_ok
private def d114 : DesubTree := (DL 6)
private theorem d114_ok : checkDesubTree certSigmaS10Tbl h105_st (A0.setS 0 3) d114 = true := rfl
private def d106_l3 : List DesubTree := d114 :: d106_l4
private theorem d106_l3_ok : checkDesubChildren certSigmaS10Tbl h105_st A0 0 T 3 d106_l3 = true := checkDesubChildren_cons_of d114_ok d106_l4_ok
private def d115 : DesubTree := (DL 6)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl h105_st (A0.setS 0 2) d115 = true := rfl
private def d106_l2 : List DesubTree := d115 :: d106_l3
private theorem d106_l2_ok : checkDesubChildren certSigmaS10Tbl h105_st A0 0 T 2 d106_l2 = true := checkDesubChildren_cons_of d115_ok d106_l3_ok
private def d116 : DesubTree := (DL 6)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl h105_st (A0.setS 0 1) d116 = true := rfl
private def d106_l1 : List DesubTree := d116 :: d106_l2
private theorem d106_l1_ok : checkDesubChildren certSigmaS10Tbl h105_st A0 0 T 1 d106_l1 = true := checkDesubChildren_cons_of d116_ok d106_l2_ok
private def d117 : DesubTree := (DL 6)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl h105_st (A0.setS 0 0) d117 = true := rfl
private def d106_l0 : List DesubTree := d117 :: d106_l1
private theorem d106_l0_ok : checkDesubChildren certSigmaS10Tbl h105_st A0 0 T 0 d106_l0 = true := checkDesubChildren_cons_of d117_ok d106_l1_ok
private def d106 : DesubTree := BS 0 d106_l0
private theorem d106_ok : checkDesubTree certSigmaS10Tbl h105_st A0 d106 = true := checkDesubTree_branchS_of rfl d106_l0_ok
private def h105 : HereWit := HD d106
private theorem h105_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,T] h105 = true := checkHereWit_deadDesub_of (st' := h105_st) rfl d106_ok
private def t118 : ShortTree := PF
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,F] t118 = true := rfl
private def h120 : HereWit := (HS (SW 505 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h120_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,T,T] h120 = true := rfl
private def h122_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [3] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,T,T,F]] [] [])] 3)
private def d123_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d123_tl_ok : checkDesubChildren certSigmaS10Tbl h122_st A0 0 F 1 d123_tl = true := rfl
private def d124 : DesubTree := (BS 1 [(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d124_ok : checkDesubTree certSigmaS10Tbl h122_st (A0.setP 0 0) d124 = true := rfl
private def d123_l0 : List DesubTree := d124 :: d123_tl
private theorem d123_l0_ok : checkDesubChildren certSigmaS10Tbl h122_st A0 0 F 0 d123_l0 = true := checkDesubChildren_cons_of d124_ok d123_tl_ok
private def d123 : DesubTree := BP 0 d123_l0
private theorem d123_ok : checkDesubTree certSigmaS10Tbl h122_st A0 d123 = true := checkDesubTree_branchP_of rfl d123_l0_ok
private def h122 : HereWit := HD d123
private theorem h122_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,T,T,F] h122 = true := checkHereWit_deadDesub_of (st' := h122_st) rfl d123_ok
private def h126_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [3] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,T,T,F,F]] [] [])] 3)
private def d127_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d127_tl_ok : checkDesubChildren certSigmaS10Tbl h126_st A0 0 F 1 d127_tl = true := rfl
private def d128 : DesubTree := (BS 1 [(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d128_ok : checkDesubTree certSigmaS10Tbl h126_st (A0.setP 0 0) d128 = true := rfl
private def d127_l0 : List DesubTree := d128 :: d127_tl
private theorem d127_l0_ok : checkDesubChildren certSigmaS10Tbl h126_st A0 0 F 0 d127_l0 = true := checkDesubChildren_cons_of d128_ok d127_tl_ok
private def d127 : DesubTree := BP 0 d127_l0
private theorem d127_ok : checkDesubTree certSigmaS10Tbl h126_st A0 d127 = true := checkDesubTree_branchP_of rfl d127_l0_ok
private def h126 : HereWit := HD d127
private theorem h126_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,T,T,F,F] h126 = true := checkHereWit_deadDesub_of (st' := h126_st) rfl d127_ok
private def t129 : ShortTree := PF
private theorem t129_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,F] t129 = true := rfl
private def h131_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T]),(SF [3] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,T,T,F,F,T]] [] [])] 3)
private def d132_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d132_tl_ok : checkDesubChildren certSigmaS10Tbl h131_st A0 0 F 1 d132_tl = true := rfl
private def d133 : DesubTree := (BS 1 [(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d133_ok : checkDesubTree certSigmaS10Tbl h131_st (A0.setP 0 0) d133 = true := rfl
private def d132_l0 : List DesubTree := d133 :: d132_tl
private theorem d132_l0_ok : checkDesubChildren certSigmaS10Tbl h131_st A0 0 F 0 d132_l0 = true := checkDesubChildren_cons_of d133_ok d132_tl_ok
private def d132 : DesubTree := BP 0 d132_l0
private theorem d132_ok : checkDesubTree certSigmaS10Tbl h131_st A0 d132 = true := checkDesubTree_branchP_of rfl d132_l0_ok
private def h131 : HereWit := HD d132
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,T,T,F,F,T] h131 = true := checkHereWit_deadDesub_of (st' := h131_st) rfl d132_ok
private def h135 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h135_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,T,T,F,F,T,F] h135 = true := rfl
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T,F,F] t136 = true := rfl
private def h138_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [3] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,T,T,F,F,T,F,T]] [] [])] 3)
private def d139_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d139_tl_ok : checkDesubChildren certSigmaS10Tbl h138_st A0 0 T 7 d139_tl = true := rfl
private def d140_tl : List DesubTree := [(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d140_tl_ok : checkDesubChildren certSigmaS10Tbl h138_st (A0.setS 0 6) 1 F 4 d140_tl = true := rfl
private def d141 : DesubTree := (DG 0 1)
private theorem d141_ok : checkDesubTree certSigmaS10Tbl h138_st ((A0.setS 0 6).setP 1 3) d141 = true := rfl
private def d140_l3 : List DesubTree := d141 :: d140_tl
private theorem d140_l3_ok : checkDesubChildren certSigmaS10Tbl h138_st (A0.setS 0 6) 1 F 3 d140_l3 = true := checkDesubChildren_cons_of d141_ok d140_tl_ok
private def d142 : DesubTree := (DG 0 1)
private theorem d142_ok : checkDesubTree certSigmaS10Tbl h138_st ((A0.setS 0 6).setP 1 2) d142 = true := rfl
private def d140_l2 : List DesubTree := d142 :: d140_l3
private theorem d140_l2_ok : checkDesubChildren certSigmaS10Tbl h138_st (A0.setS 0 6) 1 F 2 d140_l2 = true := checkDesubChildren_cons_of d142_ok d140_l3_ok
private def d143 : DesubTree := (DG 0 1)
private theorem d143_ok : checkDesubTree certSigmaS10Tbl h138_st ((A0.setS 0 6).setP 1 1) d143 = true := rfl
private def d140_l1 : List DesubTree := d143 :: d140_l2
private theorem d140_l1_ok : checkDesubChildren certSigmaS10Tbl h138_st (A0.setS 0 6) 1 F 1 d140_l1 = true := checkDesubChildren_cons_of d143_ok d140_l2_ok
private def d144 : DesubTree := (DG 0 1)
private theorem d144_ok : checkDesubTree certSigmaS10Tbl h138_st ((A0.setS 0 6).setP 1 0) d144 = true := rfl
private def d140_l0 : List DesubTree := d144 :: d140_l1
private theorem d140_l0_ok : checkDesubChildren certSigmaS10Tbl h138_st (A0.setS 0 6) 1 F 0 d140_l0 = true := checkDesubChildren_cons_of d144_ok d140_l1_ok
private def d140 : DesubTree := BP 1 d140_l0
private theorem d140_ok : checkDesubTree certSigmaS10Tbl h138_st (A0.setS 0 6) d140 = true := checkDesubTree_branchP_of rfl d140_l0_ok
private def d139_l6 : List DesubTree := d140 :: d139_tl
private theorem d139_l6_ok : checkDesubChildren certSigmaS10Tbl h138_st A0 0 T 6 d139_l6 = true := checkDesubChildren_cons_of d140_ok d139_tl_ok
private def d145 : DesubTree := (DL 6)
private theorem d145_ok : checkDesubTree certSigmaS10Tbl h138_st (A0.setS 0 5) d145 = true := rfl
private def d139_l5 : List DesubTree := d145 :: d139_l6
private theorem d139_l5_ok : checkDesubChildren certSigmaS10Tbl h138_st A0 0 T 5 d139_l5 = true := checkDesubChildren_cons_of d145_ok d139_l6_ok
private def d146 : DesubTree := (DL 6)
private theorem d146_ok : checkDesubTree certSigmaS10Tbl h138_st (A0.setS 0 4) d146 = true := rfl
private def d139_l4 : List DesubTree := d146 :: d139_l5
private theorem d139_l4_ok : checkDesubChildren certSigmaS10Tbl h138_st A0 0 T 4 d139_l4 = true := checkDesubChildren_cons_of d146_ok d139_l5_ok
private def d147 : DesubTree := (DL 6)
private theorem d147_ok : checkDesubTree certSigmaS10Tbl h138_st (A0.setS 0 3) d147 = true := rfl
private def d139_l3 : List DesubTree := d147 :: d139_l4
private theorem d139_l3_ok : checkDesubChildren certSigmaS10Tbl h138_st A0 0 T 3 d139_l3 = true := checkDesubChildren_cons_of d147_ok d139_l4_ok
private def d148 : DesubTree := (DL 6)
private theorem d148_ok : checkDesubTree certSigmaS10Tbl h138_st (A0.setS 0 2) d148 = true := rfl
private def d139_l2 : List DesubTree := d148 :: d139_l3
private theorem d139_l2_ok : checkDesubChildren certSigmaS10Tbl h138_st A0 0 T 2 d139_l2 = true := checkDesubChildren_cons_of d148_ok d139_l3_ok
private def d149 : DesubTree := (DL 6)
private theorem d149_ok : checkDesubTree certSigmaS10Tbl h138_st (A0.setS 0 1) d149 = true := rfl
private def d139_l1 : List DesubTree := d149 :: d139_l2
private theorem d139_l1_ok : checkDesubChildren certSigmaS10Tbl h138_st A0 0 T 1 d139_l1 = true := checkDesubChildren_cons_of d149_ok d139_l2_ok
private def d150 : DesubTree := (DL 6)
private theorem d150_ok : checkDesubTree certSigmaS10Tbl h138_st (A0.setS 0 0) d150 = true := rfl
private def d139_l0 : List DesubTree := d150 :: d139_l1
private theorem d139_l0_ok : checkDesubChildren certSigmaS10Tbl h138_st A0 0 T 0 d139_l0 = true := checkDesubChildren_cons_of d150_ok d139_l1_ok
private def d139 : DesubTree := BS 0 d139_l0
private theorem d139_ok : checkDesubTree certSigmaS10Tbl h138_st A0 d139 = true := checkDesubTree_branchS_of rfl d139_l0_ok
private def h138 : HereWit := HD d139
private theorem h138_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,T,T,F,F,T,F,T] h138 = true := checkHereWit_deadDesub_of (st' := h138_st) rfl d139_ok
private def t151 : ShortTree := PF
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T,F,T,F] t151 = true := rfl
private def t152 : ShortTree := (SL (HS (SW 506 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T,F,T,T] t152 = true := rfl
private def t137 : ShortTree := SN (some h138) t151 t152
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T,F,T] t137 = true := checkShortTree_node_of h138_ok t151_ok t152_ok
private def t134 : ShortTree := SN (some h135) t136 t137
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T,F] t134 = true := checkShortTree_node_of h135_ok t136_ok t137_ok
private def h154 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h154_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,T,T,F,F,T,T] h154 = true := rfl
private def h156 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h156_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,T,T,F,F,T,T,F] h156 = true := rfl
private def h158_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [3] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [])] 3)
private def d159_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d159_tl_ok : checkDesubChildren certSigmaS10Tbl h158_st A0 0 T 7 d159_tl = true := rfl
private def d160_tl : List DesubTree := [(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d160_tl_ok : checkDesubChildren certSigmaS10Tbl h158_st (A0.setS 0 6) 1 F 4 d160_tl = true := rfl
private def d161 : DesubTree := (DG 0 1)
private theorem d161_ok : checkDesubTree certSigmaS10Tbl h158_st ((A0.setS 0 6).setP 1 3) d161 = true := rfl
private def d160_l3 : List DesubTree := d161 :: d160_tl
private theorem d160_l3_ok : checkDesubChildren certSigmaS10Tbl h158_st (A0.setS 0 6) 1 F 3 d160_l3 = true := checkDesubChildren_cons_of d161_ok d160_tl_ok
private def d162 : DesubTree := (DG 0 1)
private theorem d162_ok : checkDesubTree certSigmaS10Tbl h158_st ((A0.setS 0 6).setP 1 2) d162 = true := rfl
private def d160_l2 : List DesubTree := d162 :: d160_l3
private theorem d160_l2_ok : checkDesubChildren certSigmaS10Tbl h158_st (A0.setS 0 6) 1 F 2 d160_l2 = true := checkDesubChildren_cons_of d162_ok d160_l3_ok
private def d163 : DesubTree := (DG 0 1)
private theorem d163_ok : checkDesubTree certSigmaS10Tbl h158_st ((A0.setS 0 6).setP 1 1) d163 = true := rfl
private def d160_l1 : List DesubTree := d163 :: d160_l2
private theorem d160_l1_ok : checkDesubChildren certSigmaS10Tbl h158_st (A0.setS 0 6) 1 F 1 d160_l1 = true := checkDesubChildren_cons_of d163_ok d160_l2_ok
private def d164 : DesubTree := (DG 0 1)
private theorem d164_ok : checkDesubTree certSigmaS10Tbl h158_st ((A0.setS 0 6).setP 1 0) d164 = true := rfl
private def d160_l0 : List DesubTree := d164 :: d160_l1
private theorem d160_l0_ok : checkDesubChildren certSigmaS10Tbl h158_st (A0.setS 0 6) 1 F 0 d160_l0 = true := checkDesubChildren_cons_of d164_ok d160_l1_ok
private def d160 : DesubTree := BP 1 d160_l0
private theorem d160_ok : checkDesubTree certSigmaS10Tbl h158_st (A0.setS 0 6) d160 = true := checkDesubTree_branchP_of rfl d160_l0_ok
private def d159_l6 : List DesubTree := d160 :: d159_tl
private theorem d159_l6_ok : checkDesubChildren certSigmaS10Tbl h158_st A0 0 T 6 d159_l6 = true := checkDesubChildren_cons_of d160_ok d159_tl_ok
private def d165 : DesubTree := (DL 6)
private theorem d165_ok : checkDesubTree certSigmaS10Tbl h158_st (A0.setS 0 5) d165 = true := rfl
private def d159_l5 : List DesubTree := d165 :: d159_l6
private theorem d159_l5_ok : checkDesubChildren certSigmaS10Tbl h158_st A0 0 T 5 d159_l5 = true := checkDesubChildren_cons_of d165_ok d159_l6_ok
private def d166 : DesubTree := (DL 6)
private theorem d166_ok : checkDesubTree certSigmaS10Tbl h158_st (A0.setS 0 4) d166 = true := rfl
private def d159_l4 : List DesubTree := d166 :: d159_l5
private theorem d159_l4_ok : checkDesubChildren certSigmaS10Tbl h158_st A0 0 T 4 d159_l4 = true := checkDesubChildren_cons_of d166_ok d159_l5_ok
private def d167 : DesubTree := (DL 6)
private theorem d167_ok : checkDesubTree certSigmaS10Tbl h158_st (A0.setS 0 3) d167 = true := rfl
private def d159_l3 : List DesubTree := d167 :: d159_l4
private theorem d159_l3_ok : checkDesubChildren certSigmaS10Tbl h158_st A0 0 T 3 d159_l3 = true := checkDesubChildren_cons_of d167_ok d159_l4_ok
private def d168 : DesubTree := (DL 6)
private theorem d168_ok : checkDesubTree certSigmaS10Tbl h158_st (A0.setS 0 2) d168 = true := rfl
private def d159_l2 : List DesubTree := d168 :: d159_l3
private theorem d159_l2_ok : checkDesubChildren certSigmaS10Tbl h158_st A0 0 T 2 d159_l2 = true := checkDesubChildren_cons_of d168_ok d159_l3_ok
private def d169 : DesubTree := (DL 6)
private theorem d169_ok : checkDesubTree certSigmaS10Tbl h158_st (A0.setS 0 1) d169 = true := rfl
private def d159_l1 : List DesubTree := d169 :: d159_l2
private theorem d159_l1_ok : checkDesubChildren certSigmaS10Tbl h158_st A0 0 T 1 d159_l1 = true := checkDesubChildren_cons_of d169_ok d159_l2_ok
private def d170 : DesubTree := (DL 6)
private theorem d170_ok : checkDesubTree certSigmaS10Tbl h158_st (A0.setS 0 0) d170 = true := rfl
private def d159_l0 : List DesubTree := d170 :: d159_l1
private theorem d159_l0_ok : checkDesubChildren certSigmaS10Tbl h158_st A0 0 T 0 d159_l0 = true := checkDesubChildren_cons_of d170_ok d159_l1_ok
private def d159 : DesubTree := BS 0 d159_l0
private theorem d159_ok : checkDesubTree certSigmaS10Tbl h158_st A0 d159 = true := checkDesubTree_branchS_of rfl d159_l0_ok
private def h158 : HereWit := HD d159
private theorem h158_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,F,T,T,F,F,T,T,F,F] h158 = true := checkHereWit_deadDesub_of (st' := h158_st) rfl d159_ok
private def t157 : ShortTree := SL h158
private theorem t157_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T,T,F,F] t157 = true := checkShortTree_leaf_of rfl h158_ok
private def t171 : ShortTree := PF
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T,T,F,T] t171 = true := rfl
private def t155 : ShortTree := SN (some h156) t157 t171
private theorem t155_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T,T,F] t155 = true := checkShortTree_node_of h156_ok t157_ok t171_ok
private def t172 : ShortTree := PF
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T,T,T] t172 = true := rfl
private def t153 : ShortTree := SN (some h154) t155 t172
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T,T] t153 = true := checkShortTree_node_of h154_ok t155_ok t172_ok
private def t130 : ShortTree := SN (some h131) t134 t153
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F,T] t130 = true := checkShortTree_node_of h131_ok t134_ok t153_ok
private def t125 : ShortTree := SN (some h126) t129 t130
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,F] t125 = true := checkShortTree_node_of h126_ok t129_ok t130_ok
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F,T] t173 = true := rfl
private def t121 : ShortTree := SN (some h122) t125 t173
private theorem t121_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,F] t121 = true := checkShortTree_node_of h122_ok t125_ok t173_ok
private def t174 : ShortTree := PF
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T,T] t174 = true := rfl
private def t119 : ShortTree := SN (some h120) t121 t174
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T,T] t119 = true := checkShortTree_node_of h120_ok t121_ok t174_ok
private def t104 : ShortTree := SN (some h105) t118 t119
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F,T] t104 = true := checkShortTree_node_of h105_ok t118_ok t119_ok
private def t10 : ShortTree := SN (some h11) t17 t104
private theorem t10_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,F] t10 = true := checkShortTree_node_of h11_ok t17_ok t104_ok
private def h176 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h176_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,T] h176 = true := rfl
private def h178 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h178_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,T,F] h178 = true := rfl
private def h180_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [3] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,T,F,F]] [] [])] 3)
private def d181_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d181_tl_ok : checkDesubChildren certSigmaS10Tbl h180_st A0 0 T 7 d181_tl = true := rfl
private def d182_tl : List DesubTree := [(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d182_tl_ok : checkDesubChildren certSigmaS10Tbl h180_st (A0.setS 0 6) 1 F 4 d182_tl = true := rfl
private def d183 : DesubTree := (DG 0 1)
private theorem d183_ok : checkDesubTree certSigmaS10Tbl h180_st ((A0.setS 0 6).setP 1 3) d183 = true := rfl
private def d182_l3 : List DesubTree := d183 :: d182_tl
private theorem d182_l3_ok : checkDesubChildren certSigmaS10Tbl h180_st (A0.setS 0 6) 1 F 3 d182_l3 = true := checkDesubChildren_cons_of d183_ok d182_tl_ok
private def d184 : DesubTree := (DG 0 1)
private theorem d184_ok : checkDesubTree certSigmaS10Tbl h180_st ((A0.setS 0 6).setP 1 2) d184 = true := rfl
private def d182_l2 : List DesubTree := d184 :: d182_l3
private theorem d182_l2_ok : checkDesubChildren certSigmaS10Tbl h180_st (A0.setS 0 6) 1 F 2 d182_l2 = true := checkDesubChildren_cons_of d184_ok d182_l3_ok
private def d185 : DesubTree := (DG 0 1)
private theorem d185_ok : checkDesubTree certSigmaS10Tbl h180_st ((A0.setS 0 6).setP 1 1) d185 = true := rfl
private def d182_l1 : List DesubTree := d185 :: d182_l2
private theorem d182_l1_ok : checkDesubChildren certSigmaS10Tbl h180_st (A0.setS 0 6) 1 F 1 d182_l1 = true := checkDesubChildren_cons_of d185_ok d182_l2_ok
private def d186 : DesubTree := (DG 0 1)
private theorem d186_ok : checkDesubTree certSigmaS10Tbl h180_st ((A0.setS 0 6).setP 1 0) d186 = true := rfl
private def d182_l0 : List DesubTree := d186 :: d182_l1
private theorem d182_l0_ok : checkDesubChildren certSigmaS10Tbl h180_st (A0.setS 0 6) 1 F 0 d182_l0 = true := checkDesubChildren_cons_of d186_ok d182_l1_ok
private def d182 : DesubTree := BP 1 d182_l0
private theorem d182_ok : checkDesubTree certSigmaS10Tbl h180_st (A0.setS 0 6) d182 = true := checkDesubTree_branchP_of rfl d182_l0_ok
private def d181_l6 : List DesubTree := d182 :: d181_tl
private theorem d181_l6_ok : checkDesubChildren certSigmaS10Tbl h180_st A0 0 T 6 d181_l6 = true := checkDesubChildren_cons_of d182_ok d181_tl_ok
private def d187 : DesubTree := (DL 6)
private theorem d187_ok : checkDesubTree certSigmaS10Tbl h180_st (A0.setS 0 5) d187 = true := rfl
private def d181_l5 : List DesubTree := d187 :: d181_l6
private theorem d181_l5_ok : checkDesubChildren certSigmaS10Tbl h180_st A0 0 T 5 d181_l5 = true := checkDesubChildren_cons_of d187_ok d181_l6_ok
private def d188 : DesubTree := (DL 6)
private theorem d188_ok : checkDesubTree certSigmaS10Tbl h180_st (A0.setS 0 4) d188 = true := rfl
private def d181_l4 : List DesubTree := d188 :: d181_l5
private theorem d181_l4_ok : checkDesubChildren certSigmaS10Tbl h180_st A0 0 T 4 d181_l4 = true := checkDesubChildren_cons_of d188_ok d181_l5_ok
private def d189 : DesubTree := (DL 6)
private theorem d189_ok : checkDesubTree certSigmaS10Tbl h180_st (A0.setS 0 3) d189 = true := rfl
private def d181_l3 : List DesubTree := d189 :: d181_l4
private theorem d181_l3_ok : checkDesubChildren certSigmaS10Tbl h180_st A0 0 T 3 d181_l3 = true := checkDesubChildren_cons_of d189_ok d181_l4_ok
private def d190 : DesubTree := (DL 6)
private theorem d190_ok : checkDesubTree certSigmaS10Tbl h180_st (A0.setS 0 2) d190 = true := rfl
private def d181_l2 : List DesubTree := d190 :: d181_l3
private theorem d181_l2_ok : checkDesubChildren certSigmaS10Tbl h180_st A0 0 T 2 d181_l2 = true := checkDesubChildren_cons_of d190_ok d181_l3_ok
private def d191 : DesubTree := (DL 6)
private theorem d191_ok : checkDesubTree certSigmaS10Tbl h180_st (A0.setS 0 1) d191 = true := rfl
private def d181_l1 : List DesubTree := d191 :: d181_l2
private theorem d181_l1_ok : checkDesubChildren certSigmaS10Tbl h180_st A0 0 T 1 d181_l1 = true := checkDesubChildren_cons_of d191_ok d181_l2_ok
private def d192 : DesubTree := (DL 6)
private theorem d192_ok : checkDesubTree certSigmaS10Tbl h180_st (A0.setS 0 0) d192 = true := rfl
private def d181_l0 : List DesubTree := d192 :: d181_l1
private theorem d181_l0_ok : checkDesubChildren certSigmaS10Tbl h180_st A0 0 T 0 d181_l0 = true := checkDesubChildren_cons_of d192_ok d181_l1_ok
private def d181 : DesubTree := BS 0 d181_l0
private theorem d181_ok : checkDesubTree certSigmaS10Tbl h180_st A0 d181 = true := checkDesubTree_branchS_of rfl d181_l0_ok
private def h180 : HereWit := HD d181
private theorem h180_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,T,F,F] h180 = true := checkHereWit_deadDesub_of (st' := h180_st) rfl d181_ok
private def t193 : ShortTree := PF
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,F] t193 = true := rfl
private def h195 : HereWit := (HS (SW 507 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h195_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,T,F,F,T] h195 = true := rfl
private def h197_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [3] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,T,F,F,T,F]] [] [])] 3)
private def d198_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d198_tl_ok : checkDesubChildren certSigmaS10Tbl h197_st A0 0 F 1 d198_tl = true := rfl
private def d199 : DesubTree := (BS 1 [(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d199_ok : checkDesubTree certSigmaS10Tbl h197_st (A0.setP 0 0) d199 = true := rfl
private def d198_l0 : List DesubTree := d199 :: d198_tl
private theorem d198_l0_ok : checkDesubChildren certSigmaS10Tbl h197_st A0 0 F 0 d198_l0 = true := checkDesubChildren_cons_of d199_ok d198_tl_ok
private def d198 : DesubTree := BP 0 d198_l0
private theorem d198_ok : checkDesubTree certSigmaS10Tbl h197_st A0 d198 = true := checkDesubTree_branchP_of rfl d198_l0_ok
private def h197 : HereWit := HD d198
private theorem h197_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,T,F,F,T,F] h197 = true := checkHereWit_deadDesub_of (st' := h197_st) rfl d198_ok
private def h201_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [3] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,T,F,F,T,F,F]] [] [])] 3)
private def d202_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d202_tl_ok : checkDesubChildren certSigmaS10Tbl h201_st A0 0 F 1 d202_tl = true := rfl
private def d203 : DesubTree := (BS 1 [(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d203_ok : checkDesubTree certSigmaS10Tbl h201_st (A0.setP 0 0) d203 = true := rfl
private def d202_l0 : List DesubTree := d203 :: d202_tl
private theorem d202_l0_ok : checkDesubChildren certSigmaS10Tbl h201_st A0 0 F 0 d202_l0 = true := checkDesubChildren_cons_of d203_ok d202_tl_ok
private def d202 : DesubTree := BP 0 d202_l0
private theorem d202_ok : checkDesubTree certSigmaS10Tbl h201_st A0 d202 = true := checkDesubTree_branchP_of rfl d202_l0_ok
private def h201 : HereWit := HD d202
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,T,F,F,T,F,F] h201 = true := checkHereWit_deadDesub_of (st' := h201_st) rfl d202_ok
private def t204 : ShortTree := PF
private theorem t204_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F,F,F] t204 = true := rfl
private def h206_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T]),(SF [3] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,T,F,F,T,F,F,T]] [] [])] 3)
private def d207_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d207_tl_ok : checkDesubChildren certSigmaS10Tbl h206_st A0 0 F 1 d207_tl = true := rfl
private def d208 : DesubTree := (BS 1 [(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d208_ok : checkDesubTree certSigmaS10Tbl h206_st (A0.setP 0 0) d208 = true := rfl
private def d207_l0 : List DesubTree := d208 :: d207_tl
private theorem d207_l0_ok : checkDesubChildren certSigmaS10Tbl h206_st A0 0 F 0 d207_l0 = true := checkDesubChildren_cons_of d208_ok d207_tl_ok
private def d207 : DesubTree := BP 0 d207_l0
private theorem d207_ok : checkDesubTree certSigmaS10Tbl h206_st A0 d207 = true := checkDesubTree_branchP_of rfl d207_l0_ok
private def h206 : HereWit := HD d207
private theorem h206_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,T,F,F,T,F,F,T] h206 = true := checkHereWit_deadDesub_of (st' := h206_st) rfl d207_ok
private def h210 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h210_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,T,F,F,T,F,F,T,F] h210 = true := rfl
private def t211 : ShortTree := PF
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F,F,T,F,F] t211 = true := rfl
private def h213_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [3] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] [])] 3)
private def d214_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d214_tl_ok : checkDesubChildren certSigmaS10Tbl h213_st A0 0 T 7 d214_tl = true := rfl
private def d215_tl : List DesubTree := [(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d215_tl_ok : checkDesubChildren certSigmaS10Tbl h213_st (A0.setS 0 6) 1 F 4 d215_tl = true := rfl
private def d216 : DesubTree := (DG 0 1)
private theorem d216_ok : checkDesubTree certSigmaS10Tbl h213_st ((A0.setS 0 6).setP 1 3) d216 = true := rfl
private def d215_l3 : List DesubTree := d216 :: d215_tl
private theorem d215_l3_ok : checkDesubChildren certSigmaS10Tbl h213_st (A0.setS 0 6) 1 F 3 d215_l3 = true := checkDesubChildren_cons_of d216_ok d215_tl_ok
private def d217 : DesubTree := (DG 0 1)
private theorem d217_ok : checkDesubTree certSigmaS10Tbl h213_st ((A0.setS 0 6).setP 1 2) d217 = true := rfl
private def d215_l2 : List DesubTree := d217 :: d215_l3
private theorem d215_l2_ok : checkDesubChildren certSigmaS10Tbl h213_st (A0.setS 0 6) 1 F 2 d215_l2 = true := checkDesubChildren_cons_of d217_ok d215_l3_ok
private def d218 : DesubTree := (DG 0 1)
private theorem d218_ok : checkDesubTree certSigmaS10Tbl h213_st ((A0.setS 0 6).setP 1 1) d218 = true := rfl
private def d215_l1 : List DesubTree := d218 :: d215_l2
private theorem d215_l1_ok : checkDesubChildren certSigmaS10Tbl h213_st (A0.setS 0 6) 1 F 1 d215_l1 = true := checkDesubChildren_cons_of d218_ok d215_l2_ok
private def d219 : DesubTree := (DG 0 1)
private theorem d219_ok : checkDesubTree certSigmaS10Tbl h213_st ((A0.setS 0 6).setP 1 0) d219 = true := rfl
private def d215_l0 : List DesubTree := d219 :: d215_l1
private theorem d215_l0_ok : checkDesubChildren certSigmaS10Tbl h213_st (A0.setS 0 6) 1 F 0 d215_l0 = true := checkDesubChildren_cons_of d219_ok d215_l1_ok
private def d215 : DesubTree := BP 1 d215_l0
private theorem d215_ok : checkDesubTree certSigmaS10Tbl h213_st (A0.setS 0 6) d215 = true := checkDesubTree_branchP_of rfl d215_l0_ok
private def d214_l6 : List DesubTree := d215 :: d214_tl
private theorem d214_l6_ok : checkDesubChildren certSigmaS10Tbl h213_st A0 0 T 6 d214_l6 = true := checkDesubChildren_cons_of d215_ok d214_tl_ok
private def d220 : DesubTree := (DL 6)
private theorem d220_ok : checkDesubTree certSigmaS10Tbl h213_st (A0.setS 0 5) d220 = true := rfl
private def d214_l5 : List DesubTree := d220 :: d214_l6
private theorem d214_l5_ok : checkDesubChildren certSigmaS10Tbl h213_st A0 0 T 5 d214_l5 = true := checkDesubChildren_cons_of d220_ok d214_l6_ok
private def d221 : DesubTree := (DL 6)
private theorem d221_ok : checkDesubTree certSigmaS10Tbl h213_st (A0.setS 0 4) d221 = true := rfl
private def d214_l4 : List DesubTree := d221 :: d214_l5
private theorem d214_l4_ok : checkDesubChildren certSigmaS10Tbl h213_st A0 0 T 4 d214_l4 = true := checkDesubChildren_cons_of d221_ok d214_l5_ok
private def d222 : DesubTree := (DL 6)
private theorem d222_ok : checkDesubTree certSigmaS10Tbl h213_st (A0.setS 0 3) d222 = true := rfl
private def d214_l3 : List DesubTree := d222 :: d214_l4
private theorem d214_l3_ok : checkDesubChildren certSigmaS10Tbl h213_st A0 0 T 3 d214_l3 = true := checkDesubChildren_cons_of d222_ok d214_l4_ok
private def d223 : DesubTree := (DL 6)
private theorem d223_ok : checkDesubTree certSigmaS10Tbl h213_st (A0.setS 0 2) d223 = true := rfl
private def d214_l2 : List DesubTree := d223 :: d214_l3
private theorem d214_l2_ok : checkDesubChildren certSigmaS10Tbl h213_st A0 0 T 2 d214_l2 = true := checkDesubChildren_cons_of d223_ok d214_l3_ok
private def d224 : DesubTree := (DL 6)
private theorem d224_ok : checkDesubTree certSigmaS10Tbl h213_st (A0.setS 0 1) d224 = true := rfl
private def d214_l1 : List DesubTree := d224 :: d214_l2
private theorem d214_l1_ok : checkDesubChildren certSigmaS10Tbl h213_st A0 0 T 1 d214_l1 = true := checkDesubChildren_cons_of d224_ok d214_l2_ok
private def d225 : DesubTree := (DL 6)
private theorem d225_ok : checkDesubTree certSigmaS10Tbl h213_st (A0.setS 0 0) d225 = true := rfl
private def d214_l0 : List DesubTree := d225 :: d214_l1
private theorem d214_l0_ok : checkDesubChildren certSigmaS10Tbl h213_st A0 0 T 0 d214_l0 = true := checkDesubChildren_cons_of d225_ok d214_l1_ok
private def d214 : DesubTree := BS 0 d214_l0
private theorem d214_ok : checkDesubTree certSigmaS10Tbl h213_st A0 d214 = true := checkDesubTree_branchS_of rfl d214_l0_ok
private def h213 : HereWit := HD d214
private theorem h213_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,T,F,F,T,F,F,T,F,T] h213 = true := checkHereWit_deadDesub_of (st' := h213_st) rfl d214_ok
private def t212 : ShortTree := SL h213
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F,F,T,F,T] t212 = true := checkShortTree_leaf_of rfl h213_ok
private def t209 : ShortTree := SN (some h210) t211 t212
private theorem t209_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F,F,T,F] t209 = true := checkShortTree_node_of h210_ok t211_ok t212_ok
private def h227 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h227_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,F,T,T,F,F,T,F,F,T,T] h227 = true := rfl
private def t228 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(BS 1 [(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F,F,T,T,F] t228 = true := rfl
private def t229 : ShortTree := PF
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F,F,T,T,T] t229 = true := rfl
private def t226 : ShortTree := SN (some h227) t228 t229
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F,F,T,T] t226 = true := checkShortTree_node_of h227_ok t228_ok t229_ok
private def t205 : ShortTree := SN (some h206) t209 t226
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F,F,T] t205 = true := checkShortTree_node_of h206_ok t209_ok t226_ok
private def t200 : ShortTree := SN (some h201) t204 t205
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F,F] t200 = true := checkShortTree_node_of h201_ok t204_ok t205_ok
private def t230 : ShortTree := PF
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F,T] t230 = true := rfl
private def t196 : ShortTree := SN (some h197) t200 t230
private theorem t196_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,F] t196 = true := checkShortTree_node_of h197_ok t200_ok t230_ok
private def t231 : ShortTree := PF
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T,T] t231 = true := rfl
private def t194 : ShortTree := SN (some h195) t196 t231
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F,T] t194 = true := checkShortTree_node_of h195_ok t196_ok t231_ok
private def t179 : ShortTree := SN (some h180) t193 t194
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,F] t179 = true := checkShortTree_node_of h180_ok t193_ok t194_ok
private def t232 : ShortTree := PF
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F,T] t232 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t232
private theorem t177_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,F] t177 = true := checkShortTree_node_of h178_ok t179_ok t232_ok
private def t233 : ShortTree := PF
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T,T] t233 = true := rfl
private def t175 : ShortTree := SN (some h176) t177 t233
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T,T] t175 = true := checkShortTree_node_of h176_ok t177_ok t233_ok
private def t6 : ShortTree := SN (some h7) t10 t175
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t10_ok t175_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h235_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T] [F,T]),(SF [3] [] [F,T] [F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T]] [] [])] 3)
private def d236_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]
private theorem d236_tl_ok : checkDesubChildren certSigmaS10Tbl h235_st A0 0 F 4 d236_tl = true := rfl
private def d237_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d237_tl_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 3) 1 T 5 d237_tl = true := rfl
private def d238 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d238_ok : checkDesubTree certSigmaS10Tbl h235_st ((A0.setP 0 3).setS 1 4) d238 = true := rfl
private def d237_l4 : List DesubTree := d238 :: d237_tl
private theorem d237_l4_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 3) 1 T 4 d237_l4 = true := checkDesubChildren_cons_of d238_ok d237_tl_ok
private def d239 : DesubTree := (DG 0 0)
private theorem d239_ok : checkDesubTree certSigmaS10Tbl h235_st ((A0.setP 0 3).setS 1 3) d239 = true := rfl
private def d237_l3 : List DesubTree := d239 :: d237_l4
private theorem d237_l3_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 3) 1 T 3 d237_l3 = true := checkDesubChildren_cons_of d239_ok d237_l4_ok
private def d240 : DesubTree := (DG 0 0)
private theorem d240_ok : checkDesubTree certSigmaS10Tbl h235_st ((A0.setP 0 3).setS 1 2) d240 = true := rfl
private def d237_l2 : List DesubTree := d240 :: d237_l3
private theorem d237_l2_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 3) 1 T 2 d237_l2 = true := checkDesubChildren_cons_of d240_ok d237_l3_ok
private def d241 : DesubTree := (DG 0 0)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl h235_st ((A0.setP 0 3).setS 1 1) d241 = true := rfl
private def d237_l1 : List DesubTree := d241 :: d237_l2
private theorem d237_l1_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 3) 1 T 1 d237_l1 = true := checkDesubChildren_cons_of d241_ok d237_l2_ok
private def d242 : DesubTree := (DG 0 0)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl h235_st ((A0.setP 0 3).setS 1 0) d242 = true := rfl
private def d237_l0 : List DesubTree := d242 :: d237_l1
private theorem d237_l0_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 3) 1 T 0 d237_l0 = true := checkDesubChildren_cons_of d242_ok d237_l1_ok
private def d237 : DesubTree := BS 1 d237_l0
private theorem d237_ok : checkDesubTree certSigmaS10Tbl h235_st (A0.setP 0 3) d237 = true := checkDesubTree_branchS_of rfl d237_l0_ok
private def d236_l3 : List DesubTree := d237 :: d236_tl
private theorem d236_l3_ok : checkDesubChildren certSigmaS10Tbl h235_st A0 0 F 3 d236_l3 = true := checkDesubChildren_cons_of d237_ok d236_tl_ok
private def d243 : DesubTree := (DR 6)
private theorem d243_ok : checkDesubTree certSigmaS10Tbl h235_st (A0.setP 0 2) d243 = true := rfl
private def d236_l2 : List DesubTree := d243 :: d236_l3
private theorem d236_l2_ok : checkDesubChildren certSigmaS10Tbl h235_st A0 0 F 2 d236_l2 = true := checkDesubChildren_cons_of d243_ok d236_l3_ok
private def d244_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d244_tl_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 1) 1 T 4 d244_tl = true := rfl
private def d245 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d245_ok : checkDesubTree certSigmaS10Tbl h235_st ((A0.setP 0 1).setS 1 3) d245 = true := rfl
private def d244_l3 : List DesubTree := d245 :: d244_tl
private theorem d244_l3_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 1) 1 T 3 d244_l3 = true := checkDesubChildren_cons_of d245_ok d244_tl_ok
private def d246 : DesubTree := (DG 0 0)
private theorem d246_ok : checkDesubTree certSigmaS10Tbl h235_st ((A0.setP 0 1).setS 1 2) d246 = true := rfl
private def d244_l2 : List DesubTree := d246 :: d244_l3
private theorem d244_l2_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 1) 1 T 2 d244_l2 = true := checkDesubChildren_cons_of d246_ok d244_l3_ok
private def d247 : DesubTree := (DG 0 0)
private theorem d247_ok : checkDesubTree certSigmaS10Tbl h235_st ((A0.setP 0 1).setS 1 1) d247 = true := rfl
private def d244_l1 : List DesubTree := d247 :: d244_l2
private theorem d244_l1_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 1) 1 T 1 d244_l1 = true := checkDesubChildren_cons_of d247_ok d244_l2_ok
private def d248 : DesubTree := (DG 0 0)
private theorem d248_ok : checkDesubTree certSigmaS10Tbl h235_st ((A0.setP 0 1).setS 1 0) d248 = true := rfl
private def d244_l0 : List DesubTree := d248 :: d244_l1
private theorem d244_l0_ok : checkDesubChildren certSigmaS10Tbl h235_st (A0.setP 0 1) 1 T 0 d244_l0 = true := checkDesubChildren_cons_of d248_ok d244_l1_ok
private def d244 : DesubTree := BS 1 d244_l0
private theorem d244_ok : checkDesubTree certSigmaS10Tbl h235_st (A0.setP 0 1) d244 = true := checkDesubTree_branchS_of rfl d244_l0_ok
private def d236_l1 : List DesubTree := d244 :: d236_l2
private theorem d236_l1_ok : checkDesubChildren certSigmaS10Tbl h235_st A0 0 F 1 d236_l1 = true := checkDesubChildren_cons_of d244_ok d236_l2_ok
private def d249 : DesubTree := (DR 6)
private theorem d249_ok : checkDesubTree certSigmaS10Tbl h235_st (A0.setP 0 0) d249 = true := rfl
private def d236_l0 : List DesubTree := d249 :: d236_l1
private theorem d236_l0_ok : checkDesubChildren certSigmaS10Tbl h235_st A0 0 F 0 d236_l0 = true := checkDesubChildren_cons_of d249_ok d236_l1_ok
private def d236 : DesubTree := BP 0 d236_l0
private theorem d236_ok : checkDesubTree certSigmaS10Tbl h235_st A0 d236 = true := checkDesubTree_branchP_of rfl d236_l0_ok
private def h235 : HereWit := HD d236
private theorem h235_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T] h235 = true := checkHereWit_deadDesub_of (st' := h235_st) rfl d236_ok
private def h251_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F] [F,T,F]),(SF [3] [] [F,T,F] [F,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F]] [] [])] 3)
private def d252_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]
private theorem d252_tl_ok : checkDesubChildren certSigmaS10Tbl h251_st A0 0 F 4 d252_tl = true := rfl
private def d253 : DesubTree := (DR 6)
private theorem d253_ok : checkDesubTree certSigmaS10Tbl h251_st (A0.setP 0 3) d253 = true := rfl
private def d252_l3 : List DesubTree := d253 :: d252_tl
private theorem d252_l3_ok : checkDesubChildren certSigmaS10Tbl h251_st A0 0 F 3 d252_l3 = true := checkDesubChildren_cons_of d253_ok d252_tl_ok
private def d254 : DesubTree := (DR 6)
private theorem d254_ok : checkDesubTree certSigmaS10Tbl h251_st (A0.setP 0 2) d254 = true := rfl
private def d252_l2 : List DesubTree := d254 :: d252_l3
private theorem d252_l2_ok : checkDesubChildren certSigmaS10Tbl h251_st A0 0 F 2 d252_l2 = true := checkDesubChildren_cons_of d254_ok d252_l3_ok
private def d255_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d255_tl_ok : checkDesubChildren certSigmaS10Tbl h251_st (A0.setP 0 1) 1 T 4 d255_tl = true := rfl
private def d256 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)])
private theorem d256_ok : checkDesubTree certSigmaS10Tbl h251_st ((A0.setP 0 1).setS 1 3) d256 = true := rfl
private def d255_l3 : List DesubTree := d256 :: d255_tl
private theorem d255_l3_ok : checkDesubChildren certSigmaS10Tbl h251_st (A0.setP 0 1) 1 T 3 d255_l3 = true := checkDesubChildren_cons_of d256_ok d255_tl_ok
private def d257 : DesubTree := (DG 0 0)
private theorem d257_ok : checkDesubTree certSigmaS10Tbl h251_st ((A0.setP 0 1).setS 1 2) d257 = true := rfl
private def d255_l2 : List DesubTree := d257 :: d255_l3
private theorem d255_l2_ok : checkDesubChildren certSigmaS10Tbl h251_st (A0.setP 0 1) 1 T 2 d255_l2 = true := checkDesubChildren_cons_of d257_ok d255_l3_ok
private def d258 : DesubTree := (DG 0 0)
private theorem d258_ok : checkDesubTree certSigmaS10Tbl h251_st ((A0.setP 0 1).setS 1 1) d258 = true := rfl
private def d255_l1 : List DesubTree := d258 :: d255_l2
private theorem d255_l1_ok : checkDesubChildren certSigmaS10Tbl h251_st (A0.setP 0 1) 1 T 1 d255_l1 = true := checkDesubChildren_cons_of d258_ok d255_l2_ok
private def d259 : DesubTree := (DG 0 0)
private theorem d259_ok : checkDesubTree certSigmaS10Tbl h251_st ((A0.setP 0 1).setS 1 0) d259 = true := rfl
private def d255_l0 : List DesubTree := d259 :: d255_l1
private theorem d255_l0_ok : checkDesubChildren certSigmaS10Tbl h251_st (A0.setP 0 1) 1 T 0 d255_l0 = true := checkDesubChildren_cons_of d259_ok d255_l1_ok
private def d255 : DesubTree := BS 1 d255_l0
private theorem d255_ok : checkDesubTree certSigmaS10Tbl h251_st (A0.setP 0 1) d255 = true := checkDesubTree_branchS_of rfl d255_l0_ok
private def d252_l1 : List DesubTree := d255 :: d252_l2
private theorem d252_l1_ok : checkDesubChildren certSigmaS10Tbl h251_st A0 0 F 1 d252_l1 = true := checkDesubChildren_cons_of d255_ok d252_l2_ok
private def d260 : DesubTree := (DR 6)
private theorem d260_ok : checkDesubTree certSigmaS10Tbl h251_st (A0.setP 0 0) d260 = true := rfl
private def d252_l0 : List DesubTree := d260 :: d252_l1
private theorem d252_l0_ok : checkDesubChildren certSigmaS10Tbl h251_st A0 0 F 0 d252_l0 = true := checkDesubChildren_cons_of d260_ok d252_l1_ok
private def d252 : DesubTree := BP 0 d252_l0
private theorem d252_ok : checkDesubTree certSigmaS10Tbl h251_st A0 d252 = true := checkDesubTree_branchP_of rfl d252_l0_ok
private def h251 : HereWit := HD d252
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F] h251 = true := checkHereWit_deadDesub_of (st' := h251_st) rfl d252_ok
private def h262_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,F] [F,T,F,F]),(SF [3] [] [F,T,F,F] [F,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,F]] [] [])] 3)
private def d263_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]
private theorem d263_tl_ok : checkDesubChildren certSigmaS10Tbl h262_st A0 0 F 4 d263_tl = true := rfl
private def d264 : DesubTree := (DR 6)
private theorem d264_ok : checkDesubTree certSigmaS10Tbl h262_st (A0.setP 0 3) d264 = true := rfl
private def d263_l3 : List DesubTree := d264 :: d263_tl
private theorem d263_l3_ok : checkDesubChildren certSigmaS10Tbl h262_st A0 0 F 3 d263_l3 = true := checkDesubChildren_cons_of d264_ok d263_tl_ok
private def d265 : DesubTree := (DR 6)
private theorem d265_ok : checkDesubTree certSigmaS10Tbl h262_st (A0.setP 0 2) d265 = true := rfl
private def d263_l2 : List DesubTree := d265 :: d263_l3
private theorem d263_l2_ok : checkDesubChildren certSigmaS10Tbl h262_st A0 0 F 2 d263_l2 = true := checkDesubChildren_cons_of d265_ok d263_l3_ok
private def d266 : DesubTree := (DR 6)
private theorem d266_ok : checkDesubTree certSigmaS10Tbl h262_st (A0.setP 0 1) d266 = true := rfl
private def d263_l1 : List DesubTree := d266 :: d263_l2
private theorem d263_l1_ok : checkDesubChildren certSigmaS10Tbl h262_st A0 0 F 1 d263_l1 = true := checkDesubChildren_cons_of d266_ok d263_l2_ok
private def d267 : DesubTree := (DR 6)
private theorem d267_ok : checkDesubTree certSigmaS10Tbl h262_st (A0.setP 0 0) d267 = true := rfl
private def d263_l0 : List DesubTree := d267 :: d263_l1
private theorem d263_l0_ok : checkDesubChildren certSigmaS10Tbl h262_st A0 0 F 0 d263_l0 = true := checkDesubChildren_cons_of d267_ok d263_l1_ok
private def d263 : DesubTree := BP 0 d263_l0
private theorem d263_ok : checkDesubTree certSigmaS10Tbl h262_st A0 d263 = true := checkDesubTree_branchP_of rfl d263_l0_ok
private def h262 : HereWit := HD d263
private theorem h262_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F] h262 = true := checkHereWit_deadDesub_of (st' := h262_st) rfl d263_ok
private def t268 : ShortTree := PF
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,F] t268 = true := rfl
private def h270_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,F,T] [F,T,F,F,T]),(SF [3] [] [F,T,F,F,T] [F,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,F,T]] [] [])] 3)
private def d271_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]
private theorem d271_tl_ok : checkDesubChildren certSigmaS10Tbl h270_st A0 0 F 4 d271_tl = true := rfl
private def d272 : DesubTree := (DR 6)
private theorem d272_ok : checkDesubTree certSigmaS10Tbl h270_st (A0.setP 0 3) d272 = true := rfl
private def d271_l3 : List DesubTree := d272 :: d271_tl
private theorem d271_l3_ok : checkDesubChildren certSigmaS10Tbl h270_st A0 0 F 3 d271_l3 = true := checkDesubChildren_cons_of d272_ok d271_tl_ok
private def d273 : DesubTree := (DR 6)
private theorem d273_ok : checkDesubTree certSigmaS10Tbl h270_st (A0.setP 0 2) d273 = true := rfl
private def d271_l2 : List DesubTree := d273 :: d271_l3
private theorem d271_l2_ok : checkDesubChildren certSigmaS10Tbl h270_st A0 0 F 2 d271_l2 = true := checkDesubChildren_cons_of d273_ok d271_l3_ok
private def d274 : DesubTree := (DR 6)
private theorem d274_ok : checkDesubTree certSigmaS10Tbl h270_st (A0.setP 0 1) d274 = true := rfl
private def d271_l1 : List DesubTree := d274 :: d271_l2
private theorem d271_l1_ok : checkDesubChildren certSigmaS10Tbl h270_st A0 0 F 1 d271_l1 = true := checkDesubChildren_cons_of d274_ok d271_l2_ok
private def d275 : DesubTree := (DR 6)
private theorem d275_ok : checkDesubTree certSigmaS10Tbl h270_st (A0.setP 0 0) d275 = true := rfl
private def d271_l0 : List DesubTree := d275 :: d271_l1
private theorem d271_l0_ok : checkDesubChildren certSigmaS10Tbl h270_st A0 0 F 0 d271_l0 = true := checkDesubChildren_cons_of d275_ok d271_l1_ok
private def d271 : DesubTree := BP 0 d271_l0
private theorem d271_ok : checkDesubTree certSigmaS10Tbl h270_st A0 d271 = true := checkDesubTree_branchP_of rfl d271_l0_ok
private def h270 : HereWit := HD d271
private theorem h270_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T] h270 = true := checkHereWit_deadDesub_of (st' := h270_st) rfl d271_ok
private def h277 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h277_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,F] h277 = true := rfl
private def t278 : ShortTree := PF
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,F] t278 = true := rfl
private def h280_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [3] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,F,T,F,T]] [] [])] 3)
private def d281_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d281_tl_ok : checkDesubChildren certSigmaS10Tbl h280_st A0 0 T 7 d281_tl = true := rfl
private def d282_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)])]
private theorem d282_tl_ok : checkDesubChildren certSigmaS10Tbl h280_st (A0.setS 0 6) 1 F 4 d282_tl = true := rfl
private def d283 : DesubTree := (DG 0 1)
private theorem d283_ok : checkDesubTree certSigmaS10Tbl h280_st ((A0.setS 0 6).setP 1 3) d283 = true := rfl
private def d282_l3 : List DesubTree := d283 :: d282_tl
private theorem d282_l3_ok : checkDesubChildren certSigmaS10Tbl h280_st (A0.setS 0 6) 1 F 3 d282_l3 = true := checkDesubChildren_cons_of d283_ok d282_tl_ok
private def d284 : DesubTree := (DG 0 1)
private theorem d284_ok : checkDesubTree certSigmaS10Tbl h280_st ((A0.setS 0 6).setP 1 2) d284 = true := rfl
private def d282_l2 : List DesubTree := d284 :: d282_l3
private theorem d282_l2_ok : checkDesubChildren certSigmaS10Tbl h280_st (A0.setS 0 6) 1 F 2 d282_l2 = true := checkDesubChildren_cons_of d284_ok d282_l3_ok
private def d285 : DesubTree := (DG 0 1)
private theorem d285_ok : checkDesubTree certSigmaS10Tbl h280_st ((A0.setS 0 6).setP 1 1) d285 = true := rfl
private def d282_l1 : List DesubTree := d285 :: d282_l2
private theorem d282_l1_ok : checkDesubChildren certSigmaS10Tbl h280_st (A0.setS 0 6) 1 F 1 d282_l1 = true := checkDesubChildren_cons_of d285_ok d282_l2_ok
private def d286 : DesubTree := (DG 0 1)
private theorem d286_ok : checkDesubTree certSigmaS10Tbl h280_st ((A0.setS 0 6).setP 1 0) d286 = true := rfl
private def d282_l0 : List DesubTree := d286 :: d282_l1
private theorem d282_l0_ok : checkDesubChildren certSigmaS10Tbl h280_st (A0.setS 0 6) 1 F 0 d282_l0 = true := checkDesubChildren_cons_of d286_ok d282_l1_ok
private def d282 : DesubTree := BP 1 d282_l0
private theorem d282_ok : checkDesubTree certSigmaS10Tbl h280_st (A0.setS 0 6) d282 = true := checkDesubTree_branchP_of rfl d282_l0_ok
private def d281_l6 : List DesubTree := d282 :: d281_tl
private theorem d281_l6_ok : checkDesubChildren certSigmaS10Tbl h280_st A0 0 T 6 d281_l6 = true := checkDesubChildren_cons_of d282_ok d281_tl_ok
private def d287 : DesubTree := (DL 6)
private theorem d287_ok : checkDesubTree certSigmaS10Tbl h280_st (A0.setS 0 5) d287 = true := rfl
private def d281_l5 : List DesubTree := d287 :: d281_l6
private theorem d281_l5_ok : checkDesubChildren certSigmaS10Tbl h280_st A0 0 T 5 d281_l5 = true := checkDesubChildren_cons_of d287_ok d281_l6_ok
private def d288 : DesubTree := (DL 6)
private theorem d288_ok : checkDesubTree certSigmaS10Tbl h280_st (A0.setS 0 4) d288 = true := rfl
private def d281_l4 : List DesubTree := d288 :: d281_l5
private theorem d281_l4_ok : checkDesubChildren certSigmaS10Tbl h280_st A0 0 T 4 d281_l4 = true := checkDesubChildren_cons_of d288_ok d281_l5_ok
private def d289 : DesubTree := (DL 6)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl h280_st (A0.setS 0 3) d289 = true := rfl
private def d281_l3 : List DesubTree := d289 :: d281_l4
private theorem d281_l3_ok : checkDesubChildren certSigmaS10Tbl h280_st A0 0 T 3 d281_l3 = true := checkDesubChildren_cons_of d289_ok d281_l4_ok
private def d290 : DesubTree := (DL 6)
private theorem d290_ok : checkDesubTree certSigmaS10Tbl h280_st (A0.setS 0 2) d290 = true := rfl
private def d281_l2 : List DesubTree := d290 :: d281_l3
private theorem d281_l2_ok : checkDesubChildren certSigmaS10Tbl h280_st A0 0 T 2 d281_l2 = true := checkDesubChildren_cons_of d290_ok d281_l3_ok
private def d291 : DesubTree := (DL 6)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl h280_st (A0.setS 0 1) d291 = true := rfl
private def d281_l1 : List DesubTree := d291 :: d281_l2
private theorem d281_l1_ok : checkDesubChildren certSigmaS10Tbl h280_st A0 0 T 1 d281_l1 = true := checkDesubChildren_cons_of d291_ok d281_l2_ok
private def d292 : DesubTree := (DL 6)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl h280_st (A0.setS 0 0) d292 = true := rfl
private def d281_l0 : List DesubTree := d292 :: d281_l1
private theorem d281_l0_ok : checkDesubChildren certSigmaS10Tbl h280_st A0 0 T 0 d281_l0 = true := checkDesubChildren_cons_of d292_ok d281_l1_ok
private def d281 : DesubTree := BS 0 d281_l0
private theorem d281_ok : checkDesubTree certSigmaS10Tbl h280_st A0 d281 = true := checkDesubTree_branchS_of rfl d281_l0_ok
private def h280 : HereWit := HD d281
private theorem h280_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,F,T] h280 = true := checkHereWit_deadDesub_of (st' := h280_st) rfl d281_ok
private def t293 : ShortTree := PF
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T,F] t293 = true := rfl
private def h295 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h295_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,F,T,T] h295 = true := rfl
private def h297_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [3] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,F,T,F,T,T,F]] [] [])] 3)
private def d298_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]
private theorem d298_tl_ok : checkDesubChildren certSigmaS10Tbl h297_st A0 0 F 4 d298_tl = true := rfl
private def d299 : DesubTree := (DR 6)
private theorem d299_ok : checkDesubTree certSigmaS10Tbl h297_st (A0.setP 0 3) d299 = true := rfl
private def d298_l3 : List DesubTree := d299 :: d298_tl
private theorem d298_l3_ok : checkDesubChildren certSigmaS10Tbl h297_st A0 0 F 3 d298_l3 = true := checkDesubChildren_cons_of d299_ok d298_tl_ok
private def d300 : DesubTree := (DR 6)
private theorem d300_ok : checkDesubTree certSigmaS10Tbl h297_st (A0.setP 0 2) d300 = true := rfl
private def d298_l2 : List DesubTree := d300 :: d298_l3
private theorem d298_l2_ok : checkDesubChildren certSigmaS10Tbl h297_st A0 0 F 2 d298_l2 = true := checkDesubChildren_cons_of d300_ok d298_l3_ok
private def d301 : DesubTree := (DR 6)
private theorem d301_ok : checkDesubTree certSigmaS10Tbl h297_st (A0.setP 0 1) d301 = true := rfl
private def d298_l1 : List DesubTree := d301 :: d298_l2
private theorem d298_l1_ok : checkDesubChildren certSigmaS10Tbl h297_st A0 0 F 1 d298_l1 = true := checkDesubChildren_cons_of d301_ok d298_l2_ok
private def d302 : DesubTree := (DR 6)
private theorem d302_ok : checkDesubTree certSigmaS10Tbl h297_st (A0.setP 0 0) d302 = true := rfl
private def d298_l0 : List DesubTree := d302 :: d298_l1
private theorem d298_l0_ok : checkDesubChildren certSigmaS10Tbl h297_st A0 0 F 0 d298_l0 = true := checkDesubChildren_cons_of d302_ok d298_l1_ok
private def d298 : DesubTree := BP 0 d298_l0
private theorem d298_ok : checkDesubTree certSigmaS10Tbl h297_st A0 d298 = true := checkDesubTree_branchP_of rfl d298_l0_ok
private def h297 : HereWit := HD d298
private theorem h297_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,F,T,T,F] h297 = true := checkHereWit_deadDesub_of (st' := h297_st) rfl d298_ok
private def h304_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [3] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,F,T,F,T,T,F,F]] [] [])] 3)
private def d305_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]
private theorem d305_tl_ok : checkDesubChildren certSigmaS10Tbl h304_st A0 0 F 4 d305_tl = true := rfl
private def d306 : DesubTree := (DR 6)
private theorem d306_ok : checkDesubTree certSigmaS10Tbl h304_st (A0.setP 0 3) d306 = true := rfl
private def d305_l3 : List DesubTree := d306 :: d305_tl
private theorem d305_l3_ok : checkDesubChildren certSigmaS10Tbl h304_st A0 0 F 3 d305_l3 = true := checkDesubChildren_cons_of d306_ok d305_tl_ok
private def d307 : DesubTree := (DR 6)
private theorem d307_ok : checkDesubTree certSigmaS10Tbl h304_st (A0.setP 0 2) d307 = true := rfl
private def d305_l2 : List DesubTree := d307 :: d305_l3
private theorem d305_l2_ok : checkDesubChildren certSigmaS10Tbl h304_st A0 0 F 2 d305_l2 = true := checkDesubChildren_cons_of d307_ok d305_l3_ok
private def d308 : DesubTree := (DR 6)
private theorem d308_ok : checkDesubTree certSigmaS10Tbl h304_st (A0.setP 0 1) d308 = true := rfl
private def d305_l1 : List DesubTree := d308 :: d305_l2
private theorem d305_l1_ok : checkDesubChildren certSigmaS10Tbl h304_st A0 0 F 1 d305_l1 = true := checkDesubChildren_cons_of d308_ok d305_l2_ok
private def d309 : DesubTree := (DR 6)
private theorem d309_ok : checkDesubTree certSigmaS10Tbl h304_st (A0.setP 0 0) d309 = true := rfl
private def d305_l0 : List DesubTree := d309 :: d305_l1
private theorem d305_l0_ok : checkDesubChildren certSigmaS10Tbl h304_st A0 0 F 0 d305_l0 = true := checkDesubChildren_cons_of d309_ok d305_l1_ok
private def d305 : DesubTree := BP 0 d305_l0
private theorem d305_ok : checkDesubTree certSigmaS10Tbl h304_st A0 d305 = true := checkDesubTree_branchP_of rfl d305_l0_ok
private def h304 : HereWit := HD d305
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,F,T,T,F,F] h304 = true := checkHereWit_deadDesub_of (st' := h304_st) rfl d305_ok
private def t310 : ShortTree := PF
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T,T,F,F,F] t310 = true := rfl
private def h312_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [3] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,F,T,F,T,T,F,F,T]] [] [])] 3)
private def d313_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6)]
private theorem d313_tl_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 0 F 4 d313_tl = true := rfl
private def d314 : DesubTree := (DR 6)
private theorem d314_ok : checkDesubTree certSigmaS10Tbl h312_st (A0.setP 0 3) d314 = true := rfl
private def d313_l3 : List DesubTree := d314 :: d313_tl
private theorem d313_l3_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 0 F 3 d313_l3 = true := checkDesubChildren_cons_of d314_ok d313_tl_ok
private def d315 : DesubTree := (DR 6)
private theorem d315_ok : checkDesubTree certSigmaS10Tbl h312_st (A0.setP 0 2) d315 = true := rfl
private def d313_l2 : List DesubTree := d315 :: d313_l3
private theorem d313_l2_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 0 F 2 d313_l2 = true := checkDesubChildren_cons_of d315_ok d313_l3_ok
private def d316 : DesubTree := (DR 6)
private theorem d316_ok : checkDesubTree certSigmaS10Tbl h312_st (A0.setP 0 1) d316 = true := rfl
private def d313_l1 : List DesubTree := d316 :: d313_l2
private theorem d313_l1_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 0 F 1 d313_l1 = true := checkDesubChildren_cons_of d316_ok d313_l2_ok
private def d317 : DesubTree := (DR 6)
private theorem d317_ok : checkDesubTree certSigmaS10Tbl h312_st (A0.setP 0 0) d317 = true := rfl
private def d313_l0 : List DesubTree := d317 :: d313_l1
private theorem d313_l0_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 0 F 0 d313_l0 = true := checkDesubChildren_cons_of d317_ok d313_l1_ok
private def d313 : DesubTree := BP 0 d313_l0
private theorem d313_ok : checkDesubTree certSigmaS10Tbl h312_st A0 d313 = true := checkDesubTree_branchP_of rfl d313_l0_ok
private def h312 : HereWit := HD d313
private theorem h312_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,F,T,T,F,F,T] h312 = true := checkHereWit_deadDesub_of (st' := h312_st) rfl d313_ok
private def t318 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)])))
private theorem t318_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T,T,F,F,T,F] t318 = true := rfl
private def t319 : ShortTree := (SL (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T,T,F,F,T,T] t319 = true := rfl
private def t311 : ShortTree := SN (some h312) t318 t319
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T,T,F,F,T] t311 = true := checkShortTree_node_of h312_ok t318_ok t319_ok
private def t303 : ShortTree := SN (some h304) t310 t311
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T,T,F,F] t303 = true := checkShortTree_node_of h304_ok t310_ok t311_ok
private def t320 : ShortTree := PF
private theorem t320_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T,T,F,T] t320 = true := rfl
private def t296 : ShortTree := SN (some h297) t303 t320
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T,T,F] t296 = true := checkShortTree_node_of h297_ok t303_ok t320_ok
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T,T,T] t321 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t321
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T,T] t294 = true := checkShortTree_node_of h295_ok t296_ok t321_ok
private def t279 : ShortTree := SN (some h280) t293 t294
private theorem t279_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F,T] t279 = true := checkShortTree_node_of h280_ok t293_ok t294_ok
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,F] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def h323 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h323_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,T] h323 = true := rfl
private def h325 : HereWit := (HS (SW 508 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h325_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,T,F] h325 = true := rfl
private def h327_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [3] [] [F,T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,F,T,T,F,F]] [] [])] 3)
private def d328_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d328_tl_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 0 T 7 d328_tl = true := rfl
private def d329_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)])]
private theorem d329_tl_ok : checkDesubChildren certSigmaS10Tbl h327_st (A0.setS 0 6) 1 F 4 d329_tl = true := rfl
private def d330 : DesubTree := (DG 0 1)
private theorem d330_ok : checkDesubTree certSigmaS10Tbl h327_st ((A0.setS 0 6).setP 1 3) d330 = true := rfl
private def d329_l3 : List DesubTree := d330 :: d329_tl
private theorem d329_l3_ok : checkDesubChildren certSigmaS10Tbl h327_st (A0.setS 0 6) 1 F 3 d329_l3 = true := checkDesubChildren_cons_of d330_ok d329_tl_ok
private def d331 : DesubTree := (DG 0 1)
private theorem d331_ok : checkDesubTree certSigmaS10Tbl h327_st ((A0.setS 0 6).setP 1 2) d331 = true := rfl
private def d329_l2 : List DesubTree := d331 :: d329_l3
private theorem d329_l2_ok : checkDesubChildren certSigmaS10Tbl h327_st (A0.setS 0 6) 1 F 2 d329_l2 = true := checkDesubChildren_cons_of d331_ok d329_l3_ok
private def d332 : DesubTree := (DG 0 1)
private theorem d332_ok : checkDesubTree certSigmaS10Tbl h327_st ((A0.setS 0 6).setP 1 1) d332 = true := rfl
private def d329_l1 : List DesubTree := d332 :: d329_l2
private theorem d329_l1_ok : checkDesubChildren certSigmaS10Tbl h327_st (A0.setS 0 6) 1 F 1 d329_l1 = true := checkDesubChildren_cons_of d332_ok d329_l2_ok
private def d333 : DesubTree := (DG 0 1)
private theorem d333_ok : checkDesubTree certSigmaS10Tbl h327_st ((A0.setS 0 6).setP 1 0) d333 = true := rfl
private def d329_l0 : List DesubTree := d333 :: d329_l1
private theorem d329_l0_ok : checkDesubChildren certSigmaS10Tbl h327_st (A0.setS 0 6) 1 F 0 d329_l0 = true := checkDesubChildren_cons_of d333_ok d329_l1_ok
private def d329 : DesubTree := BP 1 d329_l0
private theorem d329_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 0 6) d329 = true := checkDesubTree_branchP_of rfl d329_l0_ok
private def d328_l6 : List DesubTree := d329 :: d328_tl
private theorem d328_l6_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 0 T 6 d328_l6 = true := checkDesubChildren_cons_of d329_ok d328_tl_ok
private def d334 : DesubTree := (DL 6)
private theorem d334_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 0 5) d334 = true := rfl
private def d328_l5 : List DesubTree := d334 :: d328_l6
private theorem d328_l5_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 0 T 5 d328_l5 = true := checkDesubChildren_cons_of d334_ok d328_l6_ok
private def d335 : DesubTree := (DL 6)
private theorem d335_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 0 4) d335 = true := rfl
private def d328_l4 : List DesubTree := d335 :: d328_l5
private theorem d328_l4_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 0 T 4 d328_l4 = true := checkDesubChildren_cons_of d335_ok d328_l5_ok
private def d336 : DesubTree := (DL 6)
private theorem d336_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 0 3) d336 = true := rfl
private def d328_l3 : List DesubTree := d336 :: d328_l4
private theorem d328_l3_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 0 T 3 d328_l3 = true := checkDesubChildren_cons_of d336_ok d328_l4_ok
private def d337 : DesubTree := (DL 6)
private theorem d337_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 0 2) d337 = true := rfl
private def d328_l2 : List DesubTree := d337 :: d328_l3
private theorem d328_l2_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 0 T 2 d328_l2 = true := checkDesubChildren_cons_of d337_ok d328_l3_ok
private def d338 : DesubTree := (DL 6)
private theorem d338_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 0 1) d338 = true := rfl
private def d328_l1 : List DesubTree := d338 :: d328_l2
private theorem d328_l1_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 0 T 1 d328_l1 = true := checkDesubChildren_cons_of d338_ok d328_l2_ok
private def d339 : DesubTree := (DL 6)
private theorem d339_ok : checkDesubTree certSigmaS10Tbl h327_st (A0.setS 0 0) d339 = true := rfl
private def d328_l0 : List DesubTree := d339 :: d328_l1
private theorem d328_l0_ok : checkDesubChildren certSigmaS10Tbl h327_st A0 0 T 0 d328_l0 = true := checkDesubChildren_cons_of d339_ok d328_l1_ok
private def d328 : DesubTree := BS 0 d328_l0
private theorem d328_ok : checkDesubTree certSigmaS10Tbl h327_st A0 d328 = true := checkDesubTree_branchS_of rfl d328_l0_ok
private def h327 : HereWit := HD d328
private theorem h327_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,T,F,F] h327 = true := checkHereWit_deadDesub_of (st' := h327_st) rfl d328_ok
private def t340 : ShortTree := PF
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F,F,F] t340 = true := rfl
private def h342 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h342_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,T,F,F,T] h342 = true := rfl
private def h344 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h344_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,T,F,F,T,F] h344 = true := rfl
private def h346 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6)]))
private theorem h346_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,F,T,T,F,F,T,F,F] h346 = true := rfl
private def t347 : ShortTree := PF
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F,F,T,F,F,F] t347 = true := rfl
private def t348 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F,F,T,F,F,T] t348 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t348
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F,F,T,F,F] t345 = true := checkShortTree_node_of h346_ok t347_ok t348_ok
private def t349 : ShortTree := PF
private theorem t349_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F,F,T,F,T] t349 = true := rfl
private def t343 : ShortTree := SN (some h344) t345 t349
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F,F,T,F] t343 = true := checkShortTree_node_of h344_ok t345_ok t349_ok
private def t350 : ShortTree := PF
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F,F,T,T] t350 = true := rfl
private def t341 : ShortTree := SN (some h342) t343 t350
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F,F,T] t341 = true := checkShortTree_node_of h342_ok t343_ok t350_ok
private def t326 : ShortTree := SN (some h327) t340 t341
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F,F] t326 = true := checkShortTree_node_of h327_ok t340_ok t341_ok
private def t351 : ShortTree := PF
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F,T] t351 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t351
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,F] t324 = true := checkShortTree_node_of h325_ok t326_ok t351_ok
private def t352 : ShortTree := PF
private theorem t352_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T,T] t352 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t352
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T,T] t322 = true := checkShortTree_node_of h323_ok t324_ok t352_ok
private def t269 : ShortTree := SN (some h270) t276 t322
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F,T] t269 = true := checkShortTree_node_of h270_ok t276_ok t322_ok
private def t261 : ShortTree := SN (some h262) t268 t269
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,F] t261 = true := checkShortTree_node_of h262_ok t268_ok t269_ok
private def h354_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,T] [F,T,F,T]),(SF [3] [] [F,T,F,T] [F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,T]] [] [])] 3)
private def d355_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d355_tl_ok : checkDesubChildren certSigmaS10Tbl h354_st A0 0 T 7 d355_tl = true := rfl
private def d356_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d356_tl_ok : checkDesubChildren certSigmaS10Tbl h354_st (A0.setS 0 6) 1 F 4 d356_tl = true := rfl
private def d357 : DesubTree := (DG 0 1)
private theorem d357_ok : checkDesubTree certSigmaS10Tbl h354_st ((A0.setS 0 6).setP 1 3) d357 = true := rfl
private def d356_l3 : List DesubTree := d357 :: d356_tl
private theorem d356_l3_ok : checkDesubChildren certSigmaS10Tbl h354_st (A0.setS 0 6) 1 F 3 d356_l3 = true := checkDesubChildren_cons_of d357_ok d356_tl_ok
private def d358 : DesubTree := (DG 0 1)
private theorem d358_ok : checkDesubTree certSigmaS10Tbl h354_st ((A0.setS 0 6).setP 1 2) d358 = true := rfl
private def d356_l2 : List DesubTree := d358 :: d356_l3
private theorem d356_l2_ok : checkDesubChildren certSigmaS10Tbl h354_st (A0.setS 0 6) 1 F 2 d356_l2 = true := checkDesubChildren_cons_of d358_ok d356_l3_ok
private def d359 : DesubTree := (DG 0 1)
private theorem d359_ok : checkDesubTree certSigmaS10Tbl h354_st ((A0.setS 0 6).setP 1 1) d359 = true := rfl
private def d356_l1 : List DesubTree := d359 :: d356_l2
private theorem d356_l1_ok : checkDesubChildren certSigmaS10Tbl h354_st (A0.setS 0 6) 1 F 1 d356_l1 = true := checkDesubChildren_cons_of d359_ok d356_l2_ok
private def d360 : DesubTree := (DG 0 1)
private theorem d360_ok : checkDesubTree certSigmaS10Tbl h354_st ((A0.setS 0 6).setP 1 0) d360 = true := rfl
private def d356_l0 : List DesubTree := d360 :: d356_l1
private theorem d356_l0_ok : checkDesubChildren certSigmaS10Tbl h354_st (A0.setS 0 6) 1 F 0 d356_l0 = true := checkDesubChildren_cons_of d360_ok d356_l1_ok
private def d356 : DesubTree := BP 1 d356_l0
private theorem d356_ok : checkDesubTree certSigmaS10Tbl h354_st (A0.setS 0 6) d356 = true := checkDesubTree_branchP_of rfl d356_l0_ok
private def d355_l6 : List DesubTree := d356 :: d355_tl
private theorem d355_l6_ok : checkDesubChildren certSigmaS10Tbl h354_st A0 0 T 6 d355_l6 = true := checkDesubChildren_cons_of d356_ok d355_tl_ok
private def d361 : DesubTree := (DL 6)
private theorem d361_ok : checkDesubTree certSigmaS10Tbl h354_st (A0.setS 0 5) d361 = true := rfl
private def d355_l5 : List DesubTree := d361 :: d355_l6
private theorem d355_l5_ok : checkDesubChildren certSigmaS10Tbl h354_st A0 0 T 5 d355_l5 = true := checkDesubChildren_cons_of d361_ok d355_l6_ok
private def d362 : DesubTree := (DL 6)
private theorem d362_ok : checkDesubTree certSigmaS10Tbl h354_st (A0.setS 0 4) d362 = true := rfl
private def d355_l4 : List DesubTree := d362 :: d355_l5
private theorem d355_l4_ok : checkDesubChildren certSigmaS10Tbl h354_st A0 0 T 4 d355_l4 = true := checkDesubChildren_cons_of d362_ok d355_l5_ok
private def d363 : DesubTree := (DL 6)
private theorem d363_ok : checkDesubTree certSigmaS10Tbl h354_st (A0.setS 0 3) d363 = true := rfl
private def d355_l3 : List DesubTree := d363 :: d355_l4
private theorem d355_l3_ok : checkDesubChildren certSigmaS10Tbl h354_st A0 0 T 3 d355_l3 = true := checkDesubChildren_cons_of d363_ok d355_l4_ok
private def d364 : DesubTree := (DL 6)
private theorem d364_ok : checkDesubTree certSigmaS10Tbl h354_st (A0.setS 0 2) d364 = true := rfl
private def d355_l2 : List DesubTree := d364 :: d355_l3
private theorem d355_l2_ok : checkDesubChildren certSigmaS10Tbl h354_st A0 0 T 2 d355_l2 = true := checkDesubChildren_cons_of d364_ok d355_l3_ok
private def d365 : DesubTree := (DL 6)
private theorem d365_ok : checkDesubTree certSigmaS10Tbl h354_st (A0.setS 0 1) d365 = true := rfl
private def d355_l1 : List DesubTree := d365 :: d355_l2
private theorem d355_l1_ok : checkDesubChildren certSigmaS10Tbl h354_st A0 0 T 1 d355_l1 = true := checkDesubChildren_cons_of d365_ok d355_l2_ok
private def d366 : DesubTree := (DL 6)
private theorem d366_ok : checkDesubTree certSigmaS10Tbl h354_st (A0.setS 0 0) d366 = true := rfl
private def d355_l0 : List DesubTree := d366 :: d355_l1
private theorem d355_l0_ok : checkDesubChildren certSigmaS10Tbl h354_st A0 0 T 0 d355_l0 = true := checkDesubChildren_cons_of d366_ok d355_l1_ok
private def d355 : DesubTree := BS 0 d355_l0
private theorem d355_ok : checkDesubTree certSigmaS10Tbl h354_st A0 d355 = true := checkDesubTree_branchS_of rfl d355_l0_ok
private def h354 : HereWit := HD d355
private theorem h354_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T] h354 = true := checkHereWit_deadDesub_of (st' := h354_st) rfl d355_ok
private def t367 : ShortTree := PF
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,F] t367 = true := rfl
private def h369 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h369_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T,T] h369 = true := rfl
private def h371 : HereWit := (HS (SW 509 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h371_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T,T,F] h371 = true := rfl
private def h373_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [3] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,T,T,F,F]] [] [])] 3)
private def d374_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d374_tl_ok : checkDesubChildren certSigmaS10Tbl h373_st A0 0 F 2 d374_tl = true := rfl
private def d375_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d375_tl_ok : checkDesubChildren certSigmaS10Tbl h373_st (A0.setP 0 1) 1 T 4 d375_tl = true := rfl
private def d376 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d376_ok : checkDesubTree certSigmaS10Tbl h373_st ((A0.setP 0 1).setS 1 3) d376 = true := rfl
private def d375_l3 : List DesubTree := d376 :: d375_tl
private theorem d375_l3_ok : checkDesubChildren certSigmaS10Tbl h373_st (A0.setP 0 1) 1 T 3 d375_l3 = true := checkDesubChildren_cons_of d376_ok d375_tl_ok
private def d377 : DesubTree := (DG 0 0)
private theorem d377_ok : checkDesubTree certSigmaS10Tbl h373_st ((A0.setP 0 1).setS 1 2) d377 = true := rfl
private def d375_l2 : List DesubTree := d377 :: d375_l3
private theorem d375_l2_ok : checkDesubChildren certSigmaS10Tbl h373_st (A0.setP 0 1) 1 T 2 d375_l2 = true := checkDesubChildren_cons_of d377_ok d375_l3_ok
private def d378 : DesubTree := (DG 0 0)
private theorem d378_ok : checkDesubTree certSigmaS10Tbl h373_st ((A0.setP 0 1).setS 1 1) d378 = true := rfl
private def d375_l1 : List DesubTree := d378 :: d375_l2
private theorem d375_l1_ok : checkDesubChildren certSigmaS10Tbl h373_st (A0.setP 0 1) 1 T 1 d375_l1 = true := checkDesubChildren_cons_of d378_ok d375_l2_ok
private def d379 : DesubTree := (DG 0 0)
private theorem d379_ok : checkDesubTree certSigmaS10Tbl h373_st ((A0.setP 0 1).setS 1 0) d379 = true := rfl
private def d375_l0 : List DesubTree := d379 :: d375_l1
private theorem d375_l0_ok : checkDesubChildren certSigmaS10Tbl h373_st (A0.setP 0 1) 1 T 0 d375_l0 = true := checkDesubChildren_cons_of d379_ok d375_l1_ok
private def d375 : DesubTree := BS 1 d375_l0
private theorem d375_ok : checkDesubTree certSigmaS10Tbl h373_st (A0.setP 0 1) d375 = true := checkDesubTree_branchS_of rfl d375_l0_ok
private def d374_l1 : List DesubTree := d375 :: d374_tl
private theorem d374_l1_ok : checkDesubChildren certSigmaS10Tbl h373_st A0 0 F 1 d374_l1 = true := checkDesubChildren_cons_of d375_ok d374_tl_ok
private def d380 : DesubTree := (DR 6)
private theorem d380_ok : checkDesubTree certSigmaS10Tbl h373_st (A0.setP 0 0) d380 = true := rfl
private def d374_l0 : List DesubTree := d380 :: d374_l1
private theorem d374_l0_ok : checkDesubChildren certSigmaS10Tbl h373_st A0 0 F 0 d374_l0 = true := checkDesubChildren_cons_of d380_ok d374_l1_ok
private def d374 : DesubTree := BP 0 d374_l0
private theorem d374_ok : checkDesubTree certSigmaS10Tbl h373_st A0 d374 = true := checkDesubTree_branchP_of rfl d374_l0_ok
private def h373 : HereWit := HD d374
private theorem h373_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T,T,F,F] h373 = true := checkHereWit_deadDesub_of (st' := h373_st) rfl d374_ok
private def t381 : ShortTree := PF
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,F] t381 = true := rfl
private def h383_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [3] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,T,T,F,F,T]] [] [])] 3)
private def d384_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d384_tl_ok : checkDesubChildren certSigmaS10Tbl h383_st A0 0 F 2 d384_tl = true := rfl
private def d385_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d385_tl_ok : checkDesubChildren certSigmaS10Tbl h383_st (A0.setP 0 1) 1 T 4 d385_tl = true := rfl
private def d386 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d386_ok : checkDesubTree certSigmaS10Tbl h383_st ((A0.setP 0 1).setS 1 3) d386 = true := rfl
private def d385_l3 : List DesubTree := d386 :: d385_tl
private theorem d385_l3_ok : checkDesubChildren certSigmaS10Tbl h383_st (A0.setP 0 1) 1 T 3 d385_l3 = true := checkDesubChildren_cons_of d386_ok d385_tl_ok
private def d387 : DesubTree := (DG 0 0)
private theorem d387_ok : checkDesubTree certSigmaS10Tbl h383_st ((A0.setP 0 1).setS 1 2) d387 = true := rfl
private def d385_l2 : List DesubTree := d387 :: d385_l3
private theorem d385_l2_ok : checkDesubChildren certSigmaS10Tbl h383_st (A0.setP 0 1) 1 T 2 d385_l2 = true := checkDesubChildren_cons_of d387_ok d385_l3_ok
private def d388 : DesubTree := (DG 0 0)
private theorem d388_ok : checkDesubTree certSigmaS10Tbl h383_st ((A0.setP 0 1).setS 1 1) d388 = true := rfl
private def d385_l1 : List DesubTree := d388 :: d385_l2
private theorem d385_l1_ok : checkDesubChildren certSigmaS10Tbl h383_st (A0.setP 0 1) 1 T 1 d385_l1 = true := checkDesubChildren_cons_of d388_ok d385_l2_ok
private def d389 : DesubTree := (DG 0 0)
private theorem d389_ok : checkDesubTree certSigmaS10Tbl h383_st ((A0.setP 0 1).setS 1 0) d389 = true := rfl
private def d385_l0 : List DesubTree := d389 :: d385_l1
private theorem d385_l0_ok : checkDesubChildren certSigmaS10Tbl h383_st (A0.setP 0 1) 1 T 0 d385_l0 = true := checkDesubChildren_cons_of d389_ok d385_l1_ok
private def d385 : DesubTree := BS 1 d385_l0
private theorem d385_ok : checkDesubTree certSigmaS10Tbl h383_st (A0.setP 0 1) d385 = true := checkDesubTree_branchS_of rfl d385_l0_ok
private def d384_l1 : List DesubTree := d385 :: d384_tl
private theorem d384_l1_ok : checkDesubChildren certSigmaS10Tbl h383_st A0 0 F 1 d384_l1 = true := checkDesubChildren_cons_of d385_ok d384_tl_ok
private def d390 : DesubTree := (DR 6)
private theorem d390_ok : checkDesubTree certSigmaS10Tbl h383_st (A0.setP 0 0) d390 = true := rfl
private def d384_l0 : List DesubTree := d390 :: d384_l1
private theorem d384_l0_ok : checkDesubChildren certSigmaS10Tbl h383_st A0 0 F 0 d384_l0 = true := checkDesubChildren_cons_of d390_ok d384_l1_ok
private def d384 : DesubTree := BP 0 d384_l0
private theorem d384_ok : checkDesubTree certSigmaS10Tbl h383_st A0 d384 = true := checkDesubTree_branchP_of rfl d384_l0_ok
private def h383 : HereWit := HD d384
private theorem h383_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T,T,F,F,T] h383 = true := checkHereWit_deadDesub_of (st' := h383_st) rfl d384_ok
private def h392 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h392_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T,T,F,F,T,F] h392 = true := rfl
private def t393 : ShortTree := PF
private theorem t393_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,F,F] t393 = true := rfl
private def h395_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T]),(SF [3] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,T,T,F,F,T,F,T]] [] [])] 3)
private def d396_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d396_tl_ok : checkDesubChildren certSigmaS10Tbl h395_st A0 0 T 7 d396_tl = true := rfl
private def d397_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d397_tl_ok : checkDesubChildren certSigmaS10Tbl h395_st (A0.setS 0 6) 1 F 4 d397_tl = true := rfl
private def d398 : DesubTree := (DG 0 1)
private theorem d398_ok : checkDesubTree certSigmaS10Tbl h395_st ((A0.setS 0 6).setP 1 3) d398 = true := rfl
private def d397_l3 : List DesubTree := d398 :: d397_tl
private theorem d397_l3_ok : checkDesubChildren certSigmaS10Tbl h395_st (A0.setS 0 6) 1 F 3 d397_l3 = true := checkDesubChildren_cons_of d398_ok d397_tl_ok
private def d399 : DesubTree := (DG 0 1)
private theorem d399_ok : checkDesubTree certSigmaS10Tbl h395_st ((A0.setS 0 6).setP 1 2) d399 = true := rfl
private def d397_l2 : List DesubTree := d399 :: d397_l3
private theorem d397_l2_ok : checkDesubChildren certSigmaS10Tbl h395_st (A0.setS 0 6) 1 F 2 d397_l2 = true := checkDesubChildren_cons_of d399_ok d397_l3_ok
private def d400 : DesubTree := (DG 0 1)
private theorem d400_ok : checkDesubTree certSigmaS10Tbl h395_st ((A0.setS 0 6).setP 1 1) d400 = true := rfl
private def d397_l1 : List DesubTree := d400 :: d397_l2
private theorem d397_l1_ok : checkDesubChildren certSigmaS10Tbl h395_st (A0.setS 0 6) 1 F 1 d397_l1 = true := checkDesubChildren_cons_of d400_ok d397_l2_ok
private def d401 : DesubTree := (DG 0 1)
private theorem d401_ok : checkDesubTree certSigmaS10Tbl h395_st ((A0.setS 0 6).setP 1 0) d401 = true := rfl
private def d397_l0 : List DesubTree := d401 :: d397_l1
private theorem d397_l0_ok : checkDesubChildren certSigmaS10Tbl h395_st (A0.setS 0 6) 1 F 0 d397_l0 = true := checkDesubChildren_cons_of d401_ok d397_l1_ok
private def d397 : DesubTree := BP 1 d397_l0
private theorem d397_ok : checkDesubTree certSigmaS10Tbl h395_st (A0.setS 0 6) d397 = true := checkDesubTree_branchP_of rfl d397_l0_ok
private def d396_l6 : List DesubTree := d397 :: d396_tl
private theorem d396_l6_ok : checkDesubChildren certSigmaS10Tbl h395_st A0 0 T 6 d396_l6 = true := checkDesubChildren_cons_of d397_ok d396_tl_ok
private def d402 : DesubTree := (DL 6)
private theorem d402_ok : checkDesubTree certSigmaS10Tbl h395_st (A0.setS 0 5) d402 = true := rfl
private def d396_l5 : List DesubTree := d402 :: d396_l6
private theorem d396_l5_ok : checkDesubChildren certSigmaS10Tbl h395_st A0 0 T 5 d396_l5 = true := checkDesubChildren_cons_of d402_ok d396_l6_ok
private def d403 : DesubTree := (DL 6)
private theorem d403_ok : checkDesubTree certSigmaS10Tbl h395_st (A0.setS 0 4) d403 = true := rfl
private def d396_l4 : List DesubTree := d403 :: d396_l5
private theorem d396_l4_ok : checkDesubChildren certSigmaS10Tbl h395_st A0 0 T 4 d396_l4 = true := checkDesubChildren_cons_of d403_ok d396_l5_ok
private def d404 : DesubTree := (DL 6)
private theorem d404_ok : checkDesubTree certSigmaS10Tbl h395_st (A0.setS 0 3) d404 = true := rfl
private def d396_l3 : List DesubTree := d404 :: d396_l4
private theorem d396_l3_ok : checkDesubChildren certSigmaS10Tbl h395_st A0 0 T 3 d396_l3 = true := checkDesubChildren_cons_of d404_ok d396_l4_ok
private def d405 : DesubTree := (DL 6)
private theorem d405_ok : checkDesubTree certSigmaS10Tbl h395_st (A0.setS 0 2) d405 = true := rfl
private def d396_l2 : List DesubTree := d405 :: d396_l3
private theorem d396_l2_ok : checkDesubChildren certSigmaS10Tbl h395_st A0 0 T 2 d396_l2 = true := checkDesubChildren_cons_of d405_ok d396_l3_ok
private def d406 : DesubTree := (DL 6)
private theorem d406_ok : checkDesubTree certSigmaS10Tbl h395_st (A0.setS 0 1) d406 = true := rfl
private def d396_l1 : List DesubTree := d406 :: d396_l2
private theorem d396_l1_ok : checkDesubChildren certSigmaS10Tbl h395_st A0 0 T 1 d396_l1 = true := checkDesubChildren_cons_of d406_ok d396_l2_ok
private def d407 : DesubTree := (DL 6)
private theorem d407_ok : checkDesubTree certSigmaS10Tbl h395_st (A0.setS 0 0) d407 = true := rfl
private def d396_l0 : List DesubTree := d407 :: d396_l1
private theorem d396_l0_ok : checkDesubChildren certSigmaS10Tbl h395_st A0 0 T 0 d396_l0 = true := checkDesubChildren_cons_of d407_ok d396_l1_ok
private def d396 : DesubTree := BS 0 d396_l0
private theorem d396_ok : checkDesubTree certSigmaS10Tbl h395_st A0 d396 = true := checkDesubTree_branchS_of rfl d396_l0_ok
private def h395 : HereWit := HD d396
private theorem h395_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T,T,F,F,T,F,T] h395 = true := checkHereWit_deadDesub_of (st' := h395_st) rfl d396_ok
private def t408 : ShortTree := PF
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,F,T,F] t408 = true := rfl
private def h410 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T,T,F,F,T,F,T,T] h410 = true := rfl
private def t411 : ShortTree := (SL (HS (SW 510 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,F,T,T,F] t411 = true := rfl
private def t412 : ShortTree := PF
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,F,T,T,T] t412 = true := rfl
private def t409 : ShortTree := SN (some h410) t411 t412
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,F,T,T] t409 = true := checkShortTree_node_of h410_ok t411_ok t412_ok
private def t394 : ShortTree := SN (some h395) t408 t409
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,F,T] t394 = true := checkShortTree_node_of h395_ok t408_ok t409_ok
private def t391 : ShortTree := SN (some h392) t393 t394
private theorem t391_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,F] t391 = true := checkShortTree_node_of h392_ok t393_ok t394_ok
private def h414 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h414_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T,T,F,F,T,T] h414 = true := rfl
private def h416 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h416_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T,T,F,F,T,T,F] h416 = true := rfl
private def h418_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [3] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,F,T,T,F,F,T,T,F,F]] [] [])] 3)
private def d419_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d419_tl_ok : checkDesubChildren certSigmaS10Tbl h418_st A0 0 T 7 d419_tl = true := rfl
private def d420_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d420_tl_ok : checkDesubChildren certSigmaS10Tbl h418_st (A0.setS 0 6) 1 F 4 d420_tl = true := rfl
private def d421 : DesubTree := (DG 0 1)
private theorem d421_ok : checkDesubTree certSigmaS10Tbl h418_st ((A0.setS 0 6).setP 1 3) d421 = true := rfl
private def d420_l3 : List DesubTree := d421 :: d420_tl
private theorem d420_l3_ok : checkDesubChildren certSigmaS10Tbl h418_st (A0.setS 0 6) 1 F 3 d420_l3 = true := checkDesubChildren_cons_of d421_ok d420_tl_ok
private def d422 : DesubTree := (DG 0 1)
private theorem d422_ok : checkDesubTree certSigmaS10Tbl h418_st ((A0.setS 0 6).setP 1 2) d422 = true := rfl
private def d420_l2 : List DesubTree := d422 :: d420_l3
private theorem d420_l2_ok : checkDesubChildren certSigmaS10Tbl h418_st (A0.setS 0 6) 1 F 2 d420_l2 = true := checkDesubChildren_cons_of d422_ok d420_l3_ok
private def d423 : DesubTree := (DG 0 1)
private theorem d423_ok : checkDesubTree certSigmaS10Tbl h418_st ((A0.setS 0 6).setP 1 1) d423 = true := rfl
private def d420_l1 : List DesubTree := d423 :: d420_l2
private theorem d420_l1_ok : checkDesubChildren certSigmaS10Tbl h418_st (A0.setS 0 6) 1 F 1 d420_l1 = true := checkDesubChildren_cons_of d423_ok d420_l2_ok
private def d424 : DesubTree := (DG 0 1)
private theorem d424_ok : checkDesubTree certSigmaS10Tbl h418_st ((A0.setS 0 6).setP 1 0) d424 = true := rfl
private def d420_l0 : List DesubTree := d424 :: d420_l1
private theorem d420_l0_ok : checkDesubChildren certSigmaS10Tbl h418_st (A0.setS 0 6) 1 F 0 d420_l0 = true := checkDesubChildren_cons_of d424_ok d420_l1_ok
private def d420 : DesubTree := BP 1 d420_l0
private theorem d420_ok : checkDesubTree certSigmaS10Tbl h418_st (A0.setS 0 6) d420 = true := checkDesubTree_branchP_of rfl d420_l0_ok
private def d419_l6 : List DesubTree := d420 :: d419_tl
private theorem d419_l6_ok : checkDesubChildren certSigmaS10Tbl h418_st A0 0 T 6 d419_l6 = true := checkDesubChildren_cons_of d420_ok d419_tl_ok
private def d425 : DesubTree := (DL 6)
private theorem d425_ok : checkDesubTree certSigmaS10Tbl h418_st (A0.setS 0 5) d425 = true := rfl
private def d419_l5 : List DesubTree := d425 :: d419_l6
private theorem d419_l5_ok : checkDesubChildren certSigmaS10Tbl h418_st A0 0 T 5 d419_l5 = true := checkDesubChildren_cons_of d425_ok d419_l6_ok
private def d426 : DesubTree := (DL 6)
private theorem d426_ok : checkDesubTree certSigmaS10Tbl h418_st (A0.setS 0 4) d426 = true := rfl
private def d419_l4 : List DesubTree := d426 :: d419_l5
private theorem d419_l4_ok : checkDesubChildren certSigmaS10Tbl h418_st A0 0 T 4 d419_l4 = true := checkDesubChildren_cons_of d426_ok d419_l5_ok
private def d427 : DesubTree := (DL 6)
private theorem d427_ok : checkDesubTree certSigmaS10Tbl h418_st (A0.setS 0 3) d427 = true := rfl
private def d419_l3 : List DesubTree := d427 :: d419_l4
private theorem d419_l3_ok : checkDesubChildren certSigmaS10Tbl h418_st A0 0 T 3 d419_l3 = true := checkDesubChildren_cons_of d427_ok d419_l4_ok
private def d428 : DesubTree := (DL 6)
private theorem d428_ok : checkDesubTree certSigmaS10Tbl h418_st (A0.setS 0 2) d428 = true := rfl
private def d419_l2 : List DesubTree := d428 :: d419_l3
private theorem d419_l2_ok : checkDesubChildren certSigmaS10Tbl h418_st A0 0 T 2 d419_l2 = true := checkDesubChildren_cons_of d428_ok d419_l3_ok
private def d429 : DesubTree := (DL 6)
private theorem d429_ok : checkDesubTree certSigmaS10Tbl h418_st (A0.setS 0 1) d429 = true := rfl
private def d419_l1 : List DesubTree := d429 :: d419_l2
private theorem d419_l1_ok : checkDesubChildren certSigmaS10Tbl h418_st A0 0 T 1 d419_l1 = true := checkDesubChildren_cons_of d429_ok d419_l2_ok
private def d430 : DesubTree := (DL 6)
private theorem d430_ok : checkDesubTree certSigmaS10Tbl h418_st (A0.setS 0 0) d430 = true := rfl
private def d419_l0 : List DesubTree := d430 :: d419_l1
private theorem d419_l0_ok : checkDesubChildren certSigmaS10Tbl h418_st A0 0 T 0 d419_l0 = true := checkDesubChildren_cons_of d430_ok d419_l1_ok
private def d419 : DesubTree := BS 0 d419_l0
private theorem d419_ok : checkDesubTree certSigmaS10Tbl h418_st A0 d419 = true := checkDesubTree_branchS_of rfl d419_l0_ok
private def h418 : HereWit := HD d419
private theorem h418_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,F,T,T,F,F,T,T,F,F] h418 = true := checkHereWit_deadDesub_of (st' := h418_st) rfl d419_ok
private def t431 : ShortTree := PF
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,T,F,F,F] t431 = true := rfl
private def t432 : ShortTree := (SL (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,T,F,F,T] t432 = true := rfl
private def t417 : ShortTree := SN (some h418) t431 t432
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,T,F,F] t417 = true := checkShortTree_node_of h418_ok t431_ok t432_ok
private def t433 : ShortTree := PF
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,T,F,T] t433 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t433
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,T,F] t415 = true := checkShortTree_node_of h416_ok t417_ok t433_ok
private def t434 : ShortTree := PF
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,T,T] t434 = true := rfl
private def t413 : ShortTree := SN (some h414) t415 t434
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T,T] t413 = true := checkShortTree_node_of h414_ok t415_ok t434_ok
private def t382 : ShortTree := SN (some h383) t391 t413
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F,T] t382 = true := checkShortTree_node_of h383_ok t391_ok t413_ok
private def t372 : ShortTree := SN (some h373) t381 t382
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,F] t372 = true := checkShortTree_node_of h373_ok t381_ok t382_ok
private def t435 : ShortTree := PF
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F,T] t435 = true := rfl
private def t370 : ShortTree := SN (some h371) t372 t435
private theorem t370_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,F] t370 = true := checkShortTree_node_of h371_ok t372_ok t435_ok
private def t436 : ShortTree := PF
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T,T] t436 = true := rfl
private def t368 : ShortTree := SN (some h369) t370 t436
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T,T] t368 = true := checkShortTree_node_of h369_ok t370_ok t436_ok
private def t353 : ShortTree := SN (some h354) t367 t368
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F,T] t353 = true := checkShortTree_node_of h354_ok t367_ok t368_ok
private def t250 : ShortTree := SN (some h251) t261 t353
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,F] t250 = true := checkShortTree_node_of h251_ok t261_ok t353_ok
private def h438_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T] [F,T,T]),(SF [3] [] [F,T,T] [F,T,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T]] [] [])] 3)
private def d439_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d439_tl_ok : checkDesubChildren certSigmaS10Tbl h438_st A0 0 T 1 d439_tl = true := rfl
private def d440 : DesubTree := (BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d440_ok : checkDesubTree certSigmaS10Tbl h438_st (A0.setS 0 0) d440 = true := rfl
private def d439_l0 : List DesubTree := d440 :: d439_tl
private theorem d439_l0_ok : checkDesubChildren certSigmaS10Tbl h438_st A0 0 T 0 d439_l0 = true := checkDesubChildren_cons_of d440_ok d439_tl_ok
private def d439 : DesubTree := BS 0 d439_l0
private theorem d439_ok : checkDesubTree certSigmaS10Tbl h438_st A0 d439 = true := checkDesubTree_branchS_of rfl d439_l0_ok
private def h438 : HereWit := HD d439
private theorem h438_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T] h438 = true := checkHereWit_deadDesub_of (st' := h438_st) rfl d439_ok
private def h442_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T,F] [F,T,T,F]),(SF [3] [] [F,T,T,F] [F,T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T,F]] [] [])] 3)
private def d443_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d443_tl_ok : checkDesubChildren certSigmaS10Tbl h442_st A0 0 F 4 d443_tl = true := rfl
private def d444_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d444_tl_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 3) 1 T 5 d444_tl = true := rfl
private def d445 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d445_ok : checkDesubTree certSigmaS10Tbl h442_st ((A0.setP 0 3).setS 1 4) d445 = true := rfl
private def d444_l4 : List DesubTree := d445 :: d444_tl
private theorem d444_l4_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 3) 1 T 4 d444_l4 = true := checkDesubChildren_cons_of d445_ok d444_tl_ok
private def d446 : DesubTree := (DG 0 0)
private theorem d446_ok : checkDesubTree certSigmaS10Tbl h442_st ((A0.setP 0 3).setS 1 3) d446 = true := rfl
private def d444_l3 : List DesubTree := d446 :: d444_l4
private theorem d444_l3_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 3) 1 T 3 d444_l3 = true := checkDesubChildren_cons_of d446_ok d444_l4_ok
private def d447 : DesubTree := (DG 0 0)
private theorem d447_ok : checkDesubTree certSigmaS10Tbl h442_st ((A0.setP 0 3).setS 1 2) d447 = true := rfl
private def d444_l2 : List DesubTree := d447 :: d444_l3
private theorem d444_l2_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 3) 1 T 2 d444_l2 = true := checkDesubChildren_cons_of d447_ok d444_l3_ok
private def d448 : DesubTree := (DG 0 0)
private theorem d448_ok : checkDesubTree certSigmaS10Tbl h442_st ((A0.setP 0 3).setS 1 1) d448 = true := rfl
private def d444_l1 : List DesubTree := d448 :: d444_l2
private theorem d444_l1_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 3) 1 T 1 d444_l1 = true := checkDesubChildren_cons_of d448_ok d444_l2_ok
private def d449 : DesubTree := (DG 0 0)
private theorem d449_ok : checkDesubTree certSigmaS10Tbl h442_st ((A0.setP 0 3).setS 1 0) d449 = true := rfl
private def d444_l0 : List DesubTree := d449 :: d444_l1
private theorem d444_l0_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 3) 1 T 0 d444_l0 = true := checkDesubChildren_cons_of d449_ok d444_l1_ok
private def d444 : DesubTree := BS 1 d444_l0
private theorem d444_ok : checkDesubTree certSigmaS10Tbl h442_st (A0.setP 0 3) d444 = true := checkDesubTree_branchS_of rfl d444_l0_ok
private def d443_l3 : List DesubTree := d444 :: d443_tl
private theorem d443_l3_ok : checkDesubChildren certSigmaS10Tbl h442_st A0 0 F 3 d443_l3 = true := checkDesubChildren_cons_of d444_ok d443_tl_ok
private def d450 : DesubTree := (DR 6)
private theorem d450_ok : checkDesubTree certSigmaS10Tbl h442_st (A0.setP 0 2) d450 = true := rfl
private def d443_l2 : List DesubTree := d450 :: d443_l3
private theorem d443_l2_ok : checkDesubChildren certSigmaS10Tbl h442_st A0 0 F 2 d443_l2 = true := checkDesubChildren_cons_of d450_ok d443_l3_ok
private def d451_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d451_tl_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 1) 1 T 4 d451_tl = true := rfl
private def d452 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d452_ok : checkDesubTree certSigmaS10Tbl h442_st ((A0.setP 0 1).setS 1 3) d452 = true := rfl
private def d451_l3 : List DesubTree := d452 :: d451_tl
private theorem d451_l3_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 1) 1 T 3 d451_l3 = true := checkDesubChildren_cons_of d452_ok d451_tl_ok
private def d453 : DesubTree := (DG 0 0)
private theorem d453_ok : checkDesubTree certSigmaS10Tbl h442_st ((A0.setP 0 1).setS 1 2) d453 = true := rfl
private def d451_l2 : List DesubTree := d453 :: d451_l3
private theorem d451_l2_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 1) 1 T 2 d451_l2 = true := checkDesubChildren_cons_of d453_ok d451_l3_ok
private def d454 : DesubTree := (DG 0 0)
private theorem d454_ok : checkDesubTree certSigmaS10Tbl h442_st ((A0.setP 0 1).setS 1 1) d454 = true := rfl
private def d451_l1 : List DesubTree := d454 :: d451_l2
private theorem d451_l1_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 1) 1 T 1 d451_l1 = true := checkDesubChildren_cons_of d454_ok d451_l2_ok
private def d455 : DesubTree := (DG 0 0)
private theorem d455_ok : checkDesubTree certSigmaS10Tbl h442_st ((A0.setP 0 1).setS 1 0) d455 = true := rfl
private def d451_l0 : List DesubTree := d455 :: d451_l1
private theorem d451_l0_ok : checkDesubChildren certSigmaS10Tbl h442_st (A0.setP 0 1) 1 T 0 d451_l0 = true := checkDesubChildren_cons_of d455_ok d451_l1_ok
private def d451 : DesubTree := BS 1 d451_l0
private theorem d451_ok : checkDesubTree certSigmaS10Tbl h442_st (A0.setP 0 1) d451 = true := checkDesubTree_branchS_of rfl d451_l0_ok
private def d443_l1 : List DesubTree := d451 :: d443_l2
private theorem d443_l1_ok : checkDesubChildren certSigmaS10Tbl h442_st A0 0 F 1 d443_l1 = true := checkDesubChildren_cons_of d451_ok d443_l2_ok
private def d456 : DesubTree := (DR 6)
private theorem d456_ok : checkDesubTree certSigmaS10Tbl h442_st (A0.setP 0 0) d456 = true := rfl
private def d443_l0 : List DesubTree := d456 :: d443_l1
private theorem d443_l0_ok : checkDesubChildren certSigmaS10Tbl h442_st A0 0 F 0 d443_l0 = true := checkDesubChildren_cons_of d456_ok d443_l1_ok
private def d443 : DesubTree := BP 0 d443_l0
private theorem d443_ok : checkDesubTree certSigmaS10Tbl h442_st A0 d443 = true := checkDesubTree_branchP_of rfl d443_l0_ok
private def h442 : HereWit := HD d443
private theorem h442_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F] h442 = true := checkHereWit_deadDesub_of (st' := h442_st) rfl d443_ok
private def h458_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [3] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T,F,F]] [] [])] 3)
private def d459_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d459_tl_ok : checkDesubChildren certSigmaS10Tbl h458_st A0 0 F 4 d459_tl = true := rfl
private def d460_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d460_tl_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 3) 1 T 5 d460_tl = true := rfl
private def d461 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d461_ok : checkDesubTree certSigmaS10Tbl h458_st ((A0.setP 0 3).setS 1 4) d461 = true := rfl
private def d460_l4 : List DesubTree := d461 :: d460_tl
private theorem d460_l4_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 3) 1 T 4 d460_l4 = true := checkDesubChildren_cons_of d461_ok d460_tl_ok
private def d462 : DesubTree := (DG 0 0)
private theorem d462_ok : checkDesubTree certSigmaS10Tbl h458_st ((A0.setP 0 3).setS 1 3) d462 = true := rfl
private def d460_l3 : List DesubTree := d462 :: d460_l4
private theorem d460_l3_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 3) 1 T 3 d460_l3 = true := checkDesubChildren_cons_of d462_ok d460_l4_ok
private def d463 : DesubTree := (DG 0 0)
private theorem d463_ok : checkDesubTree certSigmaS10Tbl h458_st ((A0.setP 0 3).setS 1 2) d463 = true := rfl
private def d460_l2 : List DesubTree := d463 :: d460_l3
private theorem d460_l2_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 3) 1 T 2 d460_l2 = true := checkDesubChildren_cons_of d463_ok d460_l3_ok
private def d464 : DesubTree := (DG 0 0)
private theorem d464_ok : checkDesubTree certSigmaS10Tbl h458_st ((A0.setP 0 3).setS 1 1) d464 = true := rfl
private def d460_l1 : List DesubTree := d464 :: d460_l2
private theorem d460_l1_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 3) 1 T 1 d460_l1 = true := checkDesubChildren_cons_of d464_ok d460_l2_ok
private def d465 : DesubTree := (DG 0 0)
private theorem d465_ok : checkDesubTree certSigmaS10Tbl h458_st ((A0.setP 0 3).setS 1 0) d465 = true := rfl
private def d460_l0 : List DesubTree := d465 :: d460_l1
private theorem d460_l0_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 3) 1 T 0 d460_l0 = true := checkDesubChildren_cons_of d465_ok d460_l1_ok
private def d460 : DesubTree := BS 1 d460_l0
private theorem d460_ok : checkDesubTree certSigmaS10Tbl h458_st (A0.setP 0 3) d460 = true := checkDesubTree_branchS_of rfl d460_l0_ok
private def d459_l3 : List DesubTree := d460 :: d459_tl
private theorem d459_l3_ok : checkDesubChildren certSigmaS10Tbl h458_st A0 0 F 3 d459_l3 = true := checkDesubChildren_cons_of d460_ok d459_tl_ok
private def d466 : DesubTree := (DR 6)
private theorem d466_ok : checkDesubTree certSigmaS10Tbl h458_st (A0.setP 0 2) d466 = true := rfl
private def d459_l2 : List DesubTree := d466 :: d459_l3
private theorem d459_l2_ok : checkDesubChildren certSigmaS10Tbl h458_st A0 0 F 2 d459_l2 = true := checkDesubChildren_cons_of d466_ok d459_l3_ok
private def d467_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d467_tl_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 1) 1 T 4 d467_tl = true := rfl
private def d468 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d468_ok : checkDesubTree certSigmaS10Tbl h458_st ((A0.setP 0 1).setS 1 3) d468 = true := rfl
private def d467_l3 : List DesubTree := d468 :: d467_tl
private theorem d467_l3_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 1) 1 T 3 d467_l3 = true := checkDesubChildren_cons_of d468_ok d467_tl_ok
private def d469 : DesubTree := (DG 0 0)
private theorem d469_ok : checkDesubTree certSigmaS10Tbl h458_st ((A0.setP 0 1).setS 1 2) d469 = true := rfl
private def d467_l2 : List DesubTree := d469 :: d467_l3
private theorem d467_l2_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 1) 1 T 2 d467_l2 = true := checkDesubChildren_cons_of d469_ok d467_l3_ok
private def d470 : DesubTree := (DG 0 0)
private theorem d470_ok : checkDesubTree certSigmaS10Tbl h458_st ((A0.setP 0 1).setS 1 1) d470 = true := rfl
private def d467_l1 : List DesubTree := d470 :: d467_l2
private theorem d467_l1_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 1) 1 T 1 d467_l1 = true := checkDesubChildren_cons_of d470_ok d467_l2_ok
private def d471 : DesubTree := (DG 0 0)
private theorem d471_ok : checkDesubTree certSigmaS10Tbl h458_st ((A0.setP 0 1).setS 1 0) d471 = true := rfl
private def d467_l0 : List DesubTree := d471 :: d467_l1
private theorem d467_l0_ok : checkDesubChildren certSigmaS10Tbl h458_st (A0.setP 0 1) 1 T 0 d467_l0 = true := checkDesubChildren_cons_of d471_ok d467_l1_ok
private def d467 : DesubTree := BS 1 d467_l0
private theorem d467_ok : checkDesubTree certSigmaS10Tbl h458_st (A0.setP 0 1) d467 = true := checkDesubTree_branchS_of rfl d467_l0_ok
private def d459_l1 : List DesubTree := d467 :: d459_l2
private theorem d459_l1_ok : checkDesubChildren certSigmaS10Tbl h458_st A0 0 F 1 d459_l1 = true := checkDesubChildren_cons_of d467_ok d459_l2_ok
private def d472 : DesubTree := (DR 6)
private theorem d472_ok : checkDesubTree certSigmaS10Tbl h458_st (A0.setP 0 0) d472 = true := rfl
private def d459_l0 : List DesubTree := d472 :: d459_l1
private theorem d459_l0_ok : checkDesubChildren certSigmaS10Tbl h458_st A0 0 F 0 d459_l0 = true := checkDesubChildren_cons_of d472_ok d459_l1_ok
private def d459 : DesubTree := BP 0 d459_l0
private theorem d459_ok : checkDesubTree certSigmaS10Tbl h458_st A0 d459 = true := checkDesubTree_branchP_of rfl d459_l0_ok
private def h458 : HereWit := HD d459
private theorem h458_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F] h458 = true := checkHereWit_deadDesub_of (st' := h458_st) rfl d459_ok
private def t473 : ShortTree := PF
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,F] t473 = true := rfl
private def h475 : HereWit := (HS (SW 511 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h475_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T] h475 = true := rfl
private def h477 : HereWit := (HS (SW 512 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h477_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F] h477 = true := rfl
private def h479_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [3] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T,F,F,T,F,F]] [] [])] 3)
private def d480_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d480_tl_ok : checkDesubChildren certSigmaS10Tbl h479_st A0 0 F 2 d480_tl = true := rfl
private def d481_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d481_tl_ok : checkDesubChildren certSigmaS10Tbl h479_st (A0.setP 0 1) 1 T 4 d481_tl = true := rfl
private def d482 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d482_ok : checkDesubTree certSigmaS10Tbl h479_st ((A0.setP 0 1).setS 1 3) d482 = true := rfl
private def d481_l3 : List DesubTree := d482 :: d481_tl
private theorem d481_l3_ok : checkDesubChildren certSigmaS10Tbl h479_st (A0.setP 0 1) 1 T 3 d481_l3 = true := checkDesubChildren_cons_of d482_ok d481_tl_ok
private def d483 : DesubTree := (DG 0 0)
private theorem d483_ok : checkDesubTree certSigmaS10Tbl h479_st ((A0.setP 0 1).setS 1 2) d483 = true := rfl
private def d481_l2 : List DesubTree := d483 :: d481_l3
private theorem d481_l2_ok : checkDesubChildren certSigmaS10Tbl h479_st (A0.setP 0 1) 1 T 2 d481_l2 = true := checkDesubChildren_cons_of d483_ok d481_l3_ok
private def d484 : DesubTree := (DG 0 0)
private theorem d484_ok : checkDesubTree certSigmaS10Tbl h479_st ((A0.setP 0 1).setS 1 1) d484 = true := rfl
private def d481_l1 : List DesubTree := d484 :: d481_l2
private theorem d481_l1_ok : checkDesubChildren certSigmaS10Tbl h479_st (A0.setP 0 1) 1 T 1 d481_l1 = true := checkDesubChildren_cons_of d484_ok d481_l2_ok
private def d485 : DesubTree := (DG 0 0)
private theorem d485_ok : checkDesubTree certSigmaS10Tbl h479_st ((A0.setP 0 1).setS 1 0) d485 = true := rfl
private def d481_l0 : List DesubTree := d485 :: d481_l1
private theorem d481_l0_ok : checkDesubChildren certSigmaS10Tbl h479_st (A0.setP 0 1) 1 T 0 d481_l0 = true := checkDesubChildren_cons_of d485_ok d481_l1_ok
private def d481 : DesubTree := BS 1 d481_l0
private theorem d481_ok : checkDesubTree certSigmaS10Tbl h479_st (A0.setP 0 1) d481 = true := checkDesubTree_branchS_of rfl d481_l0_ok
private def d480_l1 : List DesubTree := d481 :: d480_tl
private theorem d480_l1_ok : checkDesubChildren certSigmaS10Tbl h479_st A0 0 F 1 d480_l1 = true := checkDesubChildren_cons_of d481_ok d480_tl_ok
private def d486 : DesubTree := (DR 6)
private theorem d486_ok : checkDesubTree certSigmaS10Tbl h479_st (A0.setP 0 0) d486 = true := rfl
private def d480_l0 : List DesubTree := d486 :: d480_l1
private theorem d480_l0_ok : checkDesubChildren certSigmaS10Tbl h479_st A0 0 F 0 d480_l0 = true := checkDesubChildren_cons_of d486_ok d480_l1_ok
private def d480 : DesubTree := BP 0 d480_l0
private theorem d480_ok : checkDesubTree certSigmaS10Tbl h479_st A0 d480 = true := checkDesubTree_branchP_of rfl d480_l0_ok
private def h479 : HereWit := HD d480
private theorem h479_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,F] h479 = true := checkHereWit_deadDesub_of (st' := h479_st) rfl d480_ok
private def t487 : ShortTree := PF
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,F] t487 = true := rfl
private def h489_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [3] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T,F,F,T,F,F,T]] [] [])] 3)
private def d490_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d490_tl_ok : checkDesubChildren certSigmaS10Tbl h489_st A0 0 F 2 d490_tl = true := rfl
private def d491_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d491_tl_ok : checkDesubChildren certSigmaS10Tbl h489_st (A0.setP 0 1) 1 T 4 d491_tl = true := rfl
private def d492 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d492_ok : checkDesubTree certSigmaS10Tbl h489_st ((A0.setP 0 1).setS 1 3) d492 = true := rfl
private def d491_l3 : List DesubTree := d492 :: d491_tl
private theorem d491_l3_ok : checkDesubChildren certSigmaS10Tbl h489_st (A0.setP 0 1) 1 T 3 d491_l3 = true := checkDesubChildren_cons_of d492_ok d491_tl_ok
private def d493 : DesubTree := (DG 0 0)
private theorem d493_ok : checkDesubTree certSigmaS10Tbl h489_st ((A0.setP 0 1).setS 1 2) d493 = true := rfl
private def d491_l2 : List DesubTree := d493 :: d491_l3
private theorem d491_l2_ok : checkDesubChildren certSigmaS10Tbl h489_st (A0.setP 0 1) 1 T 2 d491_l2 = true := checkDesubChildren_cons_of d493_ok d491_l3_ok
private def d494 : DesubTree := (DG 0 0)
private theorem d494_ok : checkDesubTree certSigmaS10Tbl h489_st ((A0.setP 0 1).setS 1 1) d494 = true := rfl
private def d491_l1 : List DesubTree := d494 :: d491_l2
private theorem d491_l1_ok : checkDesubChildren certSigmaS10Tbl h489_st (A0.setP 0 1) 1 T 1 d491_l1 = true := checkDesubChildren_cons_of d494_ok d491_l2_ok
private def d495 : DesubTree := (DG 0 0)
private theorem d495_ok : checkDesubTree certSigmaS10Tbl h489_st ((A0.setP 0 1).setS 1 0) d495 = true := rfl
private def d491_l0 : List DesubTree := d495 :: d491_l1
private theorem d491_l0_ok : checkDesubChildren certSigmaS10Tbl h489_st (A0.setP 0 1) 1 T 0 d491_l0 = true := checkDesubChildren_cons_of d495_ok d491_l1_ok
private def d491 : DesubTree := BS 1 d491_l0
private theorem d491_ok : checkDesubTree certSigmaS10Tbl h489_st (A0.setP 0 1) d491 = true := checkDesubTree_branchS_of rfl d491_l0_ok
private def d490_l1 : List DesubTree := d491 :: d490_tl
private theorem d490_l1_ok : checkDesubChildren certSigmaS10Tbl h489_st A0 0 F 1 d490_l1 = true := checkDesubChildren_cons_of d491_ok d490_tl_ok
private def d496 : DesubTree := (DR 6)
private theorem d496_ok : checkDesubTree certSigmaS10Tbl h489_st (A0.setP 0 0) d496 = true := rfl
private def d490_l0 : List DesubTree := d496 :: d490_l1
private theorem d490_l0_ok : checkDesubChildren certSigmaS10Tbl h489_st A0 0 F 0 d490_l0 = true := checkDesubChildren_cons_of d496_ok d490_l1_ok
private def d490 : DesubTree := BP 0 d490_l0
private theorem d490_ok : checkDesubTree certSigmaS10Tbl h489_st A0 d490 = true := checkDesubTree_branchP_of rfl d490_l0_ok
private def h489 : HereWit := HD d490
private theorem h489_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,F,T] h489 = true := checkHereWit_deadDesub_of (st' := h489_st) rfl d490_ok
private def h498 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h498_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,F,T,F] h498 = true := rfl
private def t499 : ShortTree := PF
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T,F,F] t499 = true := rfl
private def h501_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [3] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T,F,F,T,F,F,T,F,T]] [] [])] 3)
private def d502_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d502_tl_ok : checkDesubChildren certSigmaS10Tbl h501_st A0 0 T 7 d502_tl = true := rfl
private def d503_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d503_tl_ok : checkDesubChildren certSigmaS10Tbl h501_st (A0.setS 0 6) 1 F 4 d503_tl = true := rfl
private def d504 : DesubTree := (DG 0 1)
private theorem d504_ok : checkDesubTree certSigmaS10Tbl h501_st ((A0.setS 0 6).setP 1 3) d504 = true := rfl
private def d503_l3 : List DesubTree := d504 :: d503_tl
private theorem d503_l3_ok : checkDesubChildren certSigmaS10Tbl h501_st (A0.setS 0 6) 1 F 3 d503_l3 = true := checkDesubChildren_cons_of d504_ok d503_tl_ok
private def d505 : DesubTree := (DG 0 1)
private theorem d505_ok : checkDesubTree certSigmaS10Tbl h501_st ((A0.setS 0 6).setP 1 2) d505 = true := rfl
private def d503_l2 : List DesubTree := d505 :: d503_l3
private theorem d503_l2_ok : checkDesubChildren certSigmaS10Tbl h501_st (A0.setS 0 6) 1 F 2 d503_l2 = true := checkDesubChildren_cons_of d505_ok d503_l3_ok
private def d506 : DesubTree := (DG 0 1)
private theorem d506_ok : checkDesubTree certSigmaS10Tbl h501_st ((A0.setS 0 6).setP 1 1) d506 = true := rfl
private def d503_l1 : List DesubTree := d506 :: d503_l2
private theorem d503_l1_ok : checkDesubChildren certSigmaS10Tbl h501_st (A0.setS 0 6) 1 F 1 d503_l1 = true := checkDesubChildren_cons_of d506_ok d503_l2_ok
private def d507 : DesubTree := (DG 0 1)
private theorem d507_ok : checkDesubTree certSigmaS10Tbl h501_st ((A0.setS 0 6).setP 1 0) d507 = true := rfl
private def d503_l0 : List DesubTree := d507 :: d503_l1
private theorem d503_l0_ok : checkDesubChildren certSigmaS10Tbl h501_st (A0.setS 0 6) 1 F 0 d503_l0 = true := checkDesubChildren_cons_of d507_ok d503_l1_ok
private def d503 : DesubTree := BP 1 d503_l0
private theorem d503_ok : checkDesubTree certSigmaS10Tbl h501_st (A0.setS 0 6) d503 = true := checkDesubTree_branchP_of rfl d503_l0_ok
private def d502_l6 : List DesubTree := d503 :: d502_tl
private theorem d502_l6_ok : checkDesubChildren certSigmaS10Tbl h501_st A0 0 T 6 d502_l6 = true := checkDesubChildren_cons_of d503_ok d502_tl_ok
private def d508 : DesubTree := (DL 6)
private theorem d508_ok : checkDesubTree certSigmaS10Tbl h501_st (A0.setS 0 5) d508 = true := rfl
private def d502_l5 : List DesubTree := d508 :: d502_l6
private theorem d502_l5_ok : checkDesubChildren certSigmaS10Tbl h501_st A0 0 T 5 d502_l5 = true := checkDesubChildren_cons_of d508_ok d502_l6_ok
private def d509 : DesubTree := (DL 6)
private theorem d509_ok : checkDesubTree certSigmaS10Tbl h501_st (A0.setS 0 4) d509 = true := rfl
private def d502_l4 : List DesubTree := d509 :: d502_l5
private theorem d502_l4_ok : checkDesubChildren certSigmaS10Tbl h501_st A0 0 T 4 d502_l4 = true := checkDesubChildren_cons_of d509_ok d502_l5_ok
private def d510 : DesubTree := (DL 6)
private theorem d510_ok : checkDesubTree certSigmaS10Tbl h501_st (A0.setS 0 3) d510 = true := rfl
private def d502_l3 : List DesubTree := d510 :: d502_l4
private theorem d502_l3_ok : checkDesubChildren certSigmaS10Tbl h501_st A0 0 T 3 d502_l3 = true := checkDesubChildren_cons_of d510_ok d502_l4_ok
private def d511 : DesubTree := (DL 6)
private theorem d511_ok : checkDesubTree certSigmaS10Tbl h501_st (A0.setS 0 2) d511 = true := rfl
private def d502_l2 : List DesubTree := d511 :: d502_l3
private theorem d502_l2_ok : checkDesubChildren certSigmaS10Tbl h501_st A0 0 T 2 d502_l2 = true := checkDesubChildren_cons_of d511_ok d502_l3_ok
private def d512 : DesubTree := (DL 6)
private theorem d512_ok : checkDesubTree certSigmaS10Tbl h501_st (A0.setS 0 1) d512 = true := rfl
private def d502_l1 : List DesubTree := d512 :: d502_l2
private theorem d502_l1_ok : checkDesubChildren certSigmaS10Tbl h501_st A0 0 T 1 d502_l1 = true := checkDesubChildren_cons_of d512_ok d502_l2_ok
private def d513 : DesubTree := (DL 6)
private theorem d513_ok : checkDesubTree certSigmaS10Tbl h501_st (A0.setS 0 0) d513 = true := rfl
private def d502_l0 : List DesubTree := d513 :: d502_l1
private theorem d502_l0_ok : checkDesubChildren certSigmaS10Tbl h501_st A0 0 T 0 d502_l0 = true := checkDesubChildren_cons_of d513_ok d502_l1_ok
private def d502 : DesubTree := BS 0 d502_l0
private theorem d502_ok : checkDesubTree certSigmaS10Tbl h501_st A0 d502 = true := checkDesubTree_branchS_of rfl d502_l0_ok
private def h501 : HereWit := HD d502
private theorem h501_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,F,T,F,T] h501 = true := checkHereWit_deadDesub_of (st' := h501_st) rfl d502_ok
private def t514 : ShortTree := PF
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T,F,T,F] t514 = true := rfl
private def t515 : ShortTree := (SL (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T,F,T,T] t515 = true := rfl
private def t500 : ShortTree := SN (some h501) t514 t515
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T,F,T] t500 = true := checkShortTree_node_of h501_ok t514_ok t515_ok
private def t497 : ShortTree := SN (some h498) t499 t500
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T,F] t497 = true := checkShortTree_node_of h498_ok t499_ok t500_ok
private def h517 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h517_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,F,T,T] h517 = true := rfl
private def h519 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h519_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,F,T,T,F] h519 = true := rfl
private def h521_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [3] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] [])] 3)
private def d522_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d522_tl_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 T 7 d522_tl = true := rfl
private def d523_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d523_tl_ok : checkDesubChildren certSigmaS10Tbl h521_st (A0.setS 0 6) 1 F 4 d523_tl = true := rfl
private def d524 : DesubTree := (DG 0 1)
private theorem d524_ok : checkDesubTree certSigmaS10Tbl h521_st ((A0.setS 0 6).setP 1 3) d524 = true := rfl
private def d523_l3 : List DesubTree := d524 :: d523_tl
private theorem d523_l3_ok : checkDesubChildren certSigmaS10Tbl h521_st (A0.setS 0 6) 1 F 3 d523_l3 = true := checkDesubChildren_cons_of d524_ok d523_tl_ok
private def d525 : DesubTree := (DG 0 1)
private theorem d525_ok : checkDesubTree certSigmaS10Tbl h521_st ((A0.setS 0 6).setP 1 2) d525 = true := rfl
private def d523_l2 : List DesubTree := d525 :: d523_l3
private theorem d523_l2_ok : checkDesubChildren certSigmaS10Tbl h521_st (A0.setS 0 6) 1 F 2 d523_l2 = true := checkDesubChildren_cons_of d525_ok d523_l3_ok
private def d526 : DesubTree := (DG 0 1)
private theorem d526_ok : checkDesubTree certSigmaS10Tbl h521_st ((A0.setS 0 6).setP 1 1) d526 = true := rfl
private def d523_l1 : List DesubTree := d526 :: d523_l2
private theorem d523_l1_ok : checkDesubChildren certSigmaS10Tbl h521_st (A0.setS 0 6) 1 F 1 d523_l1 = true := checkDesubChildren_cons_of d526_ok d523_l2_ok
private def d527 : DesubTree := (DG 0 1)
private theorem d527_ok : checkDesubTree certSigmaS10Tbl h521_st ((A0.setS 0 6).setP 1 0) d527 = true := rfl
private def d523_l0 : List DesubTree := d527 :: d523_l1
private theorem d523_l0_ok : checkDesubChildren certSigmaS10Tbl h521_st (A0.setS 0 6) 1 F 0 d523_l0 = true := checkDesubChildren_cons_of d527_ok d523_l1_ok
private def d523 : DesubTree := BP 1 d523_l0
private theorem d523_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setS 0 6) d523 = true := checkDesubTree_branchP_of rfl d523_l0_ok
private def d522_l6 : List DesubTree := d523 :: d522_tl
private theorem d522_l6_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 T 6 d522_l6 = true := checkDesubChildren_cons_of d523_ok d522_tl_ok
private def d528 : DesubTree := (DL 6)
private theorem d528_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setS 0 5) d528 = true := rfl
private def d522_l5 : List DesubTree := d528 :: d522_l6
private theorem d522_l5_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 T 5 d522_l5 = true := checkDesubChildren_cons_of d528_ok d522_l6_ok
private def d529 : DesubTree := (DL 6)
private theorem d529_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setS 0 4) d529 = true := rfl
private def d522_l4 : List DesubTree := d529 :: d522_l5
private theorem d522_l4_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 T 4 d522_l4 = true := checkDesubChildren_cons_of d529_ok d522_l5_ok
private def d530 : DesubTree := (DL 6)
private theorem d530_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setS 0 3) d530 = true := rfl
private def d522_l3 : List DesubTree := d530 :: d522_l4
private theorem d522_l3_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 T 3 d522_l3 = true := checkDesubChildren_cons_of d530_ok d522_l4_ok
private def d531 : DesubTree := (DL 6)
private theorem d531_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setS 0 2) d531 = true := rfl
private def d522_l2 : List DesubTree := d531 :: d522_l3
private theorem d522_l2_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 T 2 d522_l2 = true := checkDesubChildren_cons_of d531_ok d522_l3_ok
private def d532 : DesubTree := (DL 6)
private theorem d532_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setS 0 1) d532 = true := rfl
private def d522_l1 : List DesubTree := d532 :: d522_l2
private theorem d522_l1_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 T 1 d522_l1 = true := checkDesubChildren_cons_of d532_ok d522_l2_ok
private def d533 : DesubTree := (DL 6)
private theorem d533_ok : checkDesubTree certSigmaS10Tbl h521_st (A0.setS 0 0) d533 = true := rfl
private def d522_l0 : List DesubTree := d533 :: d522_l1
private theorem d522_l0_ok : checkDesubChildren certSigmaS10Tbl h521_st A0 0 T 0 d522_l0 = true := checkDesubChildren_cons_of d533_ok d522_l1_ok
private def d522 : DesubTree := BS 0 d522_l0
private theorem d522_ok : checkDesubTree certSigmaS10Tbl h521_st A0 d522 = true := checkDesubTree_branchS_of rfl d522_l0_ok
private def h521 : HereWit := HD d522
private theorem h521_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,F,T,T,F,F] h521 = true := checkHereWit_deadDesub_of (st' := h521_st) rfl d522_ok
private def t520 : ShortTree := SL h521
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T,T,F,F] t520 = true := checkShortTree_leaf_of rfl h521_ok
private def t534 : ShortTree := PF
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T,T,F,T] t534 = true := rfl
private def t518 : ShortTree := SN (some h519) t520 t534
private theorem t518_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T,T,F] t518 = true := checkShortTree_node_of h519_ok t520_ok t534_ok
private def t535 : ShortTree := PF
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T,T,T] t535 = true := rfl
private def t516 : ShortTree := SN (some h517) t518 t535
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T,T] t516 = true := checkShortTree_node_of h517_ok t518_ok t535_ok
private def t488 : ShortTree := SN (some h489) t497 t516
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F,T] t488 = true := checkShortTree_node_of h489_ok t497_ok t516_ok
private def t478 : ShortTree := SN (some h479) t487 t488
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,F] t478 = true := checkShortTree_node_of h479_ok t487_ok t488_ok
private def h537_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T]),(SF [3] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T,F,F,T,F,T]] [] [])] 3)
private def d538_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d538_tl_ok : checkDesubChildren certSigmaS10Tbl h537_st A0 0 T 7 d538_tl = true := rfl
private def d539_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d539_tl_ok : checkDesubChildren certSigmaS10Tbl h537_st (A0.setS 0 6) 1 F 4 d539_tl = true := rfl
private def d540 : DesubTree := (DG 0 1)
private theorem d540_ok : checkDesubTree certSigmaS10Tbl h537_st ((A0.setS 0 6).setP 1 3) d540 = true := rfl
private def d539_l3 : List DesubTree := d540 :: d539_tl
private theorem d539_l3_ok : checkDesubChildren certSigmaS10Tbl h537_st (A0.setS 0 6) 1 F 3 d539_l3 = true := checkDesubChildren_cons_of d540_ok d539_tl_ok
private def d541 : DesubTree := (DG 0 1)
private theorem d541_ok : checkDesubTree certSigmaS10Tbl h537_st ((A0.setS 0 6).setP 1 2) d541 = true := rfl
private def d539_l2 : List DesubTree := d541 :: d539_l3
private theorem d539_l2_ok : checkDesubChildren certSigmaS10Tbl h537_st (A0.setS 0 6) 1 F 2 d539_l2 = true := checkDesubChildren_cons_of d541_ok d539_l3_ok
private def d542 : DesubTree := (DG 0 1)
private theorem d542_ok : checkDesubTree certSigmaS10Tbl h537_st ((A0.setS 0 6).setP 1 1) d542 = true := rfl
private def d539_l1 : List DesubTree := d542 :: d539_l2
private theorem d539_l1_ok : checkDesubChildren certSigmaS10Tbl h537_st (A0.setS 0 6) 1 F 1 d539_l1 = true := checkDesubChildren_cons_of d542_ok d539_l2_ok
private def d543 : DesubTree := (DG 0 1)
private theorem d543_ok : checkDesubTree certSigmaS10Tbl h537_st ((A0.setS 0 6).setP 1 0) d543 = true := rfl
private def d539_l0 : List DesubTree := d543 :: d539_l1
private theorem d539_l0_ok : checkDesubChildren certSigmaS10Tbl h537_st (A0.setS 0 6) 1 F 0 d539_l0 = true := checkDesubChildren_cons_of d543_ok d539_l1_ok
private def d539 : DesubTree := BP 1 d539_l0
private theorem d539_ok : checkDesubTree certSigmaS10Tbl h537_st (A0.setS 0 6) d539 = true := checkDesubTree_branchP_of rfl d539_l0_ok
private def d538_l6 : List DesubTree := d539 :: d538_tl
private theorem d538_l6_ok : checkDesubChildren certSigmaS10Tbl h537_st A0 0 T 6 d538_l6 = true := checkDesubChildren_cons_of d539_ok d538_tl_ok
private def d544 : DesubTree := (DL 6)
private theorem d544_ok : checkDesubTree certSigmaS10Tbl h537_st (A0.setS 0 5) d544 = true := rfl
private def d538_l5 : List DesubTree := d544 :: d538_l6
private theorem d538_l5_ok : checkDesubChildren certSigmaS10Tbl h537_st A0 0 T 5 d538_l5 = true := checkDesubChildren_cons_of d544_ok d538_l6_ok
private def d545 : DesubTree := (DL 6)
private theorem d545_ok : checkDesubTree certSigmaS10Tbl h537_st (A0.setS 0 4) d545 = true := rfl
private def d538_l4 : List DesubTree := d545 :: d538_l5
private theorem d538_l4_ok : checkDesubChildren certSigmaS10Tbl h537_st A0 0 T 4 d538_l4 = true := checkDesubChildren_cons_of d545_ok d538_l5_ok
private def d546 : DesubTree := (DL 6)
private theorem d546_ok : checkDesubTree certSigmaS10Tbl h537_st (A0.setS 0 3) d546 = true := rfl
private def d538_l3 : List DesubTree := d546 :: d538_l4
private theorem d538_l3_ok : checkDesubChildren certSigmaS10Tbl h537_st A0 0 T 3 d538_l3 = true := checkDesubChildren_cons_of d546_ok d538_l4_ok
private def d547 : DesubTree := (DL 6)
private theorem d547_ok : checkDesubTree certSigmaS10Tbl h537_st (A0.setS 0 2) d547 = true := rfl
private def d538_l2 : List DesubTree := d547 :: d538_l3
private theorem d538_l2_ok : checkDesubChildren certSigmaS10Tbl h537_st A0 0 T 2 d538_l2 = true := checkDesubChildren_cons_of d547_ok d538_l3_ok
private def d548 : DesubTree := (DL 6)
private theorem d548_ok : checkDesubTree certSigmaS10Tbl h537_st (A0.setS 0 1) d548 = true := rfl
private def d538_l1 : List DesubTree := d548 :: d538_l2
private theorem d538_l1_ok : checkDesubChildren certSigmaS10Tbl h537_st A0 0 T 1 d538_l1 = true := checkDesubChildren_cons_of d548_ok d538_l2_ok
private def d549 : DesubTree := (DL 6)
private theorem d549_ok : checkDesubTree certSigmaS10Tbl h537_st (A0.setS 0 0) d549 = true := rfl
private def d538_l0 : List DesubTree := d549 :: d538_l1
private theorem d538_l0_ok : checkDesubChildren certSigmaS10Tbl h537_st A0 0 T 0 d538_l0 = true := checkDesubChildren_cons_of d549_ok d538_l1_ok
private def d538 : DesubTree := BS 0 d538_l0
private theorem d538_ok : checkDesubTree certSigmaS10Tbl h537_st A0 d538 = true := checkDesubTree_branchS_of rfl d538_l0_ok
private def h537 : HereWit := HD d538
private theorem h537_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,T] h537 = true := checkHereWit_deadDesub_of (st' := h537_st) rfl d538_ok
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,T,F] t550 = true := rfl
private def h552 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h552_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,T,T] h552 = true := rfl
private def h554 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h554_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,T,T,F] h554 = true := rfl
private def h556 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h556_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,F,T,T,F,F] h556 = true := rfl
private def t557 : ShortTree := PF
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,T,T,F,F,F] t557 = true := rfl
private def t558 : ShortTree := (SL (HS (SW 513 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,T,T,F,F,T] t558 = true := rfl
private def t555 : ShortTree := SN (some h556) t557 t558
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,T,T,F,F] t555 = true := checkShortTree_node_of h556_ok t557_ok t558_ok
private def t559 : ShortTree := PF
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,T,T,F,T] t559 = true := rfl
private def t553 : ShortTree := SN (some h554) t555 t559
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,T,T,F] t553 = true := checkShortTree_node_of h554_ok t555_ok t559_ok
private def t560 : ShortTree := PF
private theorem t560_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,T,T,T] t560 = true := rfl
private def t551 : ShortTree := SN (some h552) t553 t560
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,T,T] t551 = true := checkShortTree_node_of h552_ok t553_ok t560_ok
private def t536 : ShortTree := SN (some h537) t550 t551
private theorem t536_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F,T] t536 = true := checkShortTree_node_of h537_ok t550_ok t551_ok
private def t476 : ShortTree := SN (some h477) t478 t536
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,F] t476 = true := checkShortTree_node_of h477_ok t478_ok t536_ok
private def h562 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h562_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,T] h562 = true := rfl
private def h564 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h564_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,T,F] h564 = true := rfl
private def h566_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [3] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T,F,F,T,T,F,F]] [] [])] 3)
private def d567_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 T 7 d567_tl = true := rfl
private def d568_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d568_tl_ok : checkDesubChildren certSigmaS10Tbl h566_st (A0.setS 0 6) 1 F 4 d568_tl = true := rfl
private def d569 : DesubTree := (DG 0 1)
private theorem d569_ok : checkDesubTree certSigmaS10Tbl h566_st ((A0.setS 0 6).setP 1 3) d569 = true := rfl
private def d568_l3 : List DesubTree := d569 :: d568_tl
private theorem d568_l3_ok : checkDesubChildren certSigmaS10Tbl h566_st (A0.setS 0 6) 1 F 3 d568_l3 = true := checkDesubChildren_cons_of d569_ok d568_tl_ok
private def d570 : DesubTree := (DG 0 1)
private theorem d570_ok : checkDesubTree certSigmaS10Tbl h566_st ((A0.setS 0 6).setP 1 2) d570 = true := rfl
private def d568_l2 : List DesubTree := d570 :: d568_l3
private theorem d568_l2_ok : checkDesubChildren certSigmaS10Tbl h566_st (A0.setS 0 6) 1 F 2 d568_l2 = true := checkDesubChildren_cons_of d570_ok d568_l3_ok
private def d571 : DesubTree := (DG 0 1)
private theorem d571_ok : checkDesubTree certSigmaS10Tbl h566_st ((A0.setS 0 6).setP 1 1) d571 = true := rfl
private def d568_l1 : List DesubTree := d571 :: d568_l2
private theorem d568_l1_ok : checkDesubChildren certSigmaS10Tbl h566_st (A0.setS 0 6) 1 F 1 d568_l1 = true := checkDesubChildren_cons_of d571_ok d568_l2_ok
private def d572 : DesubTree := (DG 0 1)
private theorem d572_ok : checkDesubTree certSigmaS10Tbl h566_st ((A0.setS 0 6).setP 1 0) d572 = true := rfl
private def d568_l0 : List DesubTree := d572 :: d568_l1
private theorem d568_l0_ok : checkDesubChildren certSigmaS10Tbl h566_st (A0.setS 0 6) 1 F 0 d568_l0 = true := checkDesubChildren_cons_of d572_ok d568_l1_ok
private def d568 : DesubTree := BP 1 d568_l0
private theorem d568_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setS 0 6) d568 = true := checkDesubTree_branchP_of rfl d568_l0_ok
private def d567_l6 : List DesubTree := d568 :: d567_tl
private theorem d567_l6_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 T 6 d567_l6 = true := checkDesubChildren_cons_of d568_ok d567_tl_ok
private def d573 : DesubTree := (DL 6)
private theorem d573_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setS 0 5) d573 = true := rfl
private def d567_l5 : List DesubTree := d573 :: d567_l6
private theorem d567_l5_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 T 5 d567_l5 = true := checkDesubChildren_cons_of d573_ok d567_l6_ok
private def d574 : DesubTree := (DL 6)
private theorem d574_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setS 0 4) d574 = true := rfl
private def d567_l4 : List DesubTree := d574 :: d567_l5
private theorem d567_l4_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 T 4 d567_l4 = true := checkDesubChildren_cons_of d574_ok d567_l5_ok
private def d575 : DesubTree := (DL 6)
private theorem d575_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setS 0 3) d575 = true := rfl
private def d567_l3 : List DesubTree := d575 :: d567_l4
private theorem d567_l3_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 T 3 d567_l3 = true := checkDesubChildren_cons_of d575_ok d567_l4_ok
private def d576 : DesubTree := (DL 6)
private theorem d576_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setS 0 2) d576 = true := rfl
private def d567_l2 : List DesubTree := d576 :: d567_l3
private theorem d567_l2_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 T 2 d567_l2 = true := checkDesubChildren_cons_of d576_ok d567_l3_ok
private def d577 : DesubTree := (DL 6)
private theorem d577_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setS 0 1) d577 = true := rfl
private def d567_l1 : List DesubTree := d577 :: d567_l2
private theorem d567_l1_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 T 1 d567_l1 = true := checkDesubChildren_cons_of d577_ok d567_l2_ok
private def d578 : DesubTree := (DL 6)
private theorem d578_ok : checkDesubTree certSigmaS10Tbl h566_st (A0.setS 0 0) d578 = true := rfl
private def d567_l0 : List DesubTree := d578 :: d567_l1
private theorem d567_l0_ok : checkDesubChildren certSigmaS10Tbl h566_st A0 0 T 0 d567_l0 = true := checkDesubChildren_cons_of d578_ok d567_l1_ok
private def d567 : DesubTree := BS 0 d567_l0
private theorem d567_ok : checkDesubTree certSigmaS10Tbl h566_st A0 d567 = true := checkDesubTree_branchS_of rfl d567_l0_ok
private def h566 : HereWit := HD d567
private theorem h566_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,T,F,F] h566 = true := checkHereWit_deadDesub_of (st' := h566_st) rfl d567_ok
private def t579 : ShortTree := PF
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T,F,F,F] t579 = true := rfl
private def h581 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,T,F,F,T] h581 = true := rfl
private def h583_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [3] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T,F,F,T,T,F,F,T,F]] [] [])] 3)
private def d584_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d584_tl_ok : checkDesubChildren certSigmaS10Tbl h583_st A0 0 F 4 d584_tl = true := rfl
private def d585_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS10Tbl h583_st (A0.setP 0 3) 1 T 5 d585_tl = true := rfl
private def d586 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d586_ok : checkDesubTree certSigmaS10Tbl h583_st ((A0.setP 0 3).setS 1 4) d586 = true := rfl
private def d585_l4 : List DesubTree := d586 :: d585_tl
private theorem d585_l4_ok : checkDesubChildren certSigmaS10Tbl h583_st (A0.setP 0 3) 1 T 4 d585_l4 = true := checkDesubChildren_cons_of d586_ok d585_tl_ok
private def d587 : DesubTree := (DG 0 0)
private theorem d587_ok : checkDesubTree certSigmaS10Tbl h583_st ((A0.setP 0 3).setS 1 3) d587 = true := rfl
private def d585_l3 : List DesubTree := d587 :: d585_l4
private theorem d585_l3_ok : checkDesubChildren certSigmaS10Tbl h583_st (A0.setP 0 3) 1 T 3 d585_l3 = true := checkDesubChildren_cons_of d587_ok d585_l4_ok
private def d588 : DesubTree := (DG 0 0)
private theorem d588_ok : checkDesubTree certSigmaS10Tbl h583_st ((A0.setP 0 3).setS 1 2) d588 = true := rfl
private def d585_l2 : List DesubTree := d588 :: d585_l3
private theorem d585_l2_ok : checkDesubChildren certSigmaS10Tbl h583_st (A0.setP 0 3) 1 T 2 d585_l2 = true := checkDesubChildren_cons_of d588_ok d585_l3_ok
private def d589 : DesubTree := (DG 0 0)
private theorem d589_ok : checkDesubTree certSigmaS10Tbl h583_st ((A0.setP 0 3).setS 1 1) d589 = true := rfl
private def d585_l1 : List DesubTree := d589 :: d585_l2
private theorem d585_l1_ok : checkDesubChildren certSigmaS10Tbl h583_st (A0.setP 0 3) 1 T 1 d585_l1 = true := checkDesubChildren_cons_of d589_ok d585_l2_ok
private def d590 : DesubTree := (DG 0 0)
private theorem d590_ok : checkDesubTree certSigmaS10Tbl h583_st ((A0.setP 0 3).setS 1 0) d590 = true := rfl
private def d585_l0 : List DesubTree := d590 :: d585_l1
private theorem d585_l0_ok : checkDesubChildren certSigmaS10Tbl h583_st (A0.setP 0 3) 1 T 0 d585_l0 = true := checkDesubChildren_cons_of d590_ok d585_l1_ok
private def d585 : DesubTree := BS 1 d585_l0
private theorem d585_ok : checkDesubTree certSigmaS10Tbl h583_st (A0.setP 0 3) d585 = true := checkDesubTree_branchS_of rfl d585_l0_ok
private def d584_l3 : List DesubTree := d585 :: d584_tl
private theorem d584_l3_ok : checkDesubChildren certSigmaS10Tbl h583_st A0 0 F 3 d584_l3 = true := checkDesubChildren_cons_of d585_ok d584_tl_ok
private def d591 : DesubTree := (DR 6)
private theorem d591_ok : checkDesubTree certSigmaS10Tbl h583_st (A0.setP 0 2) d591 = true := rfl
private def d584_l2 : List DesubTree := d591 :: d584_l3
private theorem d584_l2_ok : checkDesubChildren certSigmaS10Tbl h583_st A0 0 F 2 d584_l2 = true := checkDesubChildren_cons_of d591_ok d584_l3_ok
private def d592 : DesubTree := (DR 6)
private theorem d592_ok : checkDesubTree certSigmaS10Tbl h583_st (A0.setP 0 1) d592 = true := rfl
private def d584_l1 : List DesubTree := d592 :: d584_l2
private theorem d584_l1_ok : checkDesubChildren certSigmaS10Tbl h583_st A0 0 F 1 d584_l1 = true := checkDesubChildren_cons_of d592_ok d584_l2_ok
private def d593 : DesubTree := (DR 6)
private theorem d593_ok : checkDesubTree certSigmaS10Tbl h583_st (A0.setP 0 0) d593 = true := rfl
private def d584_l0 : List DesubTree := d593 :: d584_l1
private theorem d584_l0_ok : checkDesubChildren certSigmaS10Tbl h583_st A0 0 F 0 d584_l0 = true := checkDesubChildren_cons_of d593_ok d584_l1_ok
private def d584 : DesubTree := BP 0 d584_l0
private theorem d584_ok : checkDesubTree certSigmaS10Tbl h583_st A0 d584 = true := checkDesubTree_branchP_of rfl d584_l0_ok
private def h583 : HereWit := HD d584
private theorem h583_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,T,F,F,T,F] h583 = true := checkHereWit_deadDesub_of (st' := h583_st) rfl d584_ok
private def h595_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [3] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [])] 3)
private def d596_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d596_tl_ok : checkDesubChildren certSigmaS10Tbl h595_st A0 0 F 4 d596_tl = true := rfl
private def d597_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d597_tl_ok : checkDesubChildren certSigmaS10Tbl h595_st (A0.setP 0 3) 1 T 5 d597_tl = true := rfl
private def d598 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d598_ok : checkDesubTree certSigmaS10Tbl h595_st ((A0.setP 0 3).setS 1 4) d598 = true := rfl
private def d597_l4 : List DesubTree := d598 :: d597_tl
private theorem d597_l4_ok : checkDesubChildren certSigmaS10Tbl h595_st (A0.setP 0 3) 1 T 4 d597_l4 = true := checkDesubChildren_cons_of d598_ok d597_tl_ok
private def d599 : DesubTree := (DG 0 0)
private theorem d599_ok : checkDesubTree certSigmaS10Tbl h595_st ((A0.setP 0 3).setS 1 3) d599 = true := rfl
private def d597_l3 : List DesubTree := d599 :: d597_l4
private theorem d597_l3_ok : checkDesubChildren certSigmaS10Tbl h595_st (A0.setP 0 3) 1 T 3 d597_l3 = true := checkDesubChildren_cons_of d599_ok d597_l4_ok
private def d600 : DesubTree := (DG 0 0)
private theorem d600_ok : checkDesubTree certSigmaS10Tbl h595_st ((A0.setP 0 3).setS 1 2) d600 = true := rfl
private def d597_l2 : List DesubTree := d600 :: d597_l3
private theorem d597_l2_ok : checkDesubChildren certSigmaS10Tbl h595_st (A0.setP 0 3) 1 T 2 d597_l2 = true := checkDesubChildren_cons_of d600_ok d597_l3_ok
private def d601 : DesubTree := (DG 0 0)
private theorem d601_ok : checkDesubTree certSigmaS10Tbl h595_st ((A0.setP 0 3).setS 1 1) d601 = true := rfl
private def d597_l1 : List DesubTree := d601 :: d597_l2
private theorem d597_l1_ok : checkDesubChildren certSigmaS10Tbl h595_st (A0.setP 0 3) 1 T 1 d597_l1 = true := checkDesubChildren_cons_of d601_ok d597_l2_ok
private def d602 : DesubTree := (DG 0 0)
private theorem d602_ok : checkDesubTree certSigmaS10Tbl h595_st ((A0.setP 0 3).setS 1 0) d602 = true := rfl
private def d597_l0 : List DesubTree := d602 :: d597_l1
private theorem d597_l0_ok : checkDesubChildren certSigmaS10Tbl h595_st (A0.setP 0 3) 1 T 0 d597_l0 = true := checkDesubChildren_cons_of d602_ok d597_l1_ok
private def d597 : DesubTree := BS 1 d597_l0
private theorem d597_ok : checkDesubTree certSigmaS10Tbl h595_st (A0.setP 0 3) d597 = true := checkDesubTree_branchS_of rfl d597_l0_ok
private def d596_l3 : List DesubTree := d597 :: d596_tl
private theorem d596_l3_ok : checkDesubChildren certSigmaS10Tbl h595_st A0 0 F 3 d596_l3 = true := checkDesubChildren_cons_of d597_ok d596_tl_ok
private def d603 : DesubTree := (DR 6)
private theorem d603_ok : checkDesubTree certSigmaS10Tbl h595_st (A0.setP 0 2) d603 = true := rfl
private def d596_l2 : List DesubTree := d603 :: d596_l3
private theorem d596_l2_ok : checkDesubChildren certSigmaS10Tbl h595_st A0 0 F 2 d596_l2 = true := checkDesubChildren_cons_of d603_ok d596_l3_ok
private def d604 : DesubTree := (DR 6)
private theorem d604_ok : checkDesubTree certSigmaS10Tbl h595_st (A0.setP 0 1) d604 = true := rfl
private def d596_l1 : List DesubTree := d604 :: d596_l2
private theorem d596_l1_ok : checkDesubChildren certSigmaS10Tbl h595_st A0 0 F 1 d596_l1 = true := checkDesubChildren_cons_of d604_ok d596_l2_ok
private def d605 : DesubTree := (DR 6)
private theorem d605_ok : checkDesubTree certSigmaS10Tbl h595_st (A0.setP 0 0) d605 = true := rfl
private def d596_l0 : List DesubTree := d605 :: d596_l1
private theorem d596_l0_ok : checkDesubChildren certSigmaS10Tbl h595_st A0 0 F 0 d596_l0 = true := checkDesubChildren_cons_of d605_ok d596_l1_ok
private def d596 : DesubTree := BP 0 d596_l0
private theorem d596_ok : checkDesubTree certSigmaS10Tbl h595_st A0 d596 = true := checkDesubTree_branchP_of rfl d596_l0_ok
private def h595 : HereWit := HD d596
private theorem h595_ok : checkHereWit certSigmaS10Tbl st_176 2 [F,T,T,F,F,T,T,F,F,T,F,F] h595 = true := checkHereWit_deadDesub_of (st' := h595_st) rfl d596_ok
private def t594 : ShortTree := SL h595
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T,F,F,T,F,F] t594 = true := checkShortTree_leaf_of rfl h595_ok
private def t606 : ShortTree := PF
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T,F,F,T,F,T] t606 = true := rfl
private def t582 : ShortTree := SN (some h583) t594 t606
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T,F,F,T,F] t582 = true := checkShortTree_node_of h583_ok t594_ok t606_ok
private def t607 : ShortTree := PF
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T,F,F,T,T] t607 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t607
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T,F,F,T] t580 = true := checkShortTree_node_of h581_ok t582_ok t607_ok
private def t565 : ShortTree := SN (some h566) t579 t580
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T,F,F] t565 = true := checkShortTree_node_of h566_ok t579_ok t580_ok
private def t608 : ShortTree := PF
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T,F,T] t608 = true := rfl
private def t563 : ShortTree := SN (some h564) t565 t608
private theorem t563_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T,F] t563 = true := checkShortTree_node_of h564_ok t565_ok t608_ok
private def t609 : ShortTree := PF
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T,T] t609 = true := rfl
private def t561 : ShortTree := SN (some h562) t563 t609
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T,T] t561 = true := checkShortTree_node_of h562_ok t563_ok t609_ok
private def t474 : ShortTree := SN (some h475) t476 t561
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F,T] t474 = true := checkShortTree_node_of h475_ok t476_ok t561_ok
private def t457 : ShortTree := SN (some h458) t473 t474
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,F] t457 = true := checkShortTree_node_of h458_ok t473_ok t474_ok
private def t610 : ShortTree := PF
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F,T] t610 = true := rfl
private def t441 : ShortTree := SN (some h442) t457 t610
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,F] t441 = true := checkShortTree_node_of h442_ok t457_ok t610_ok
private def t611 : ShortTree := PF
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T,T] t611 = true := rfl
private def t437 : ShortTree := SN (some h438) t441 t611
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T,T] t437 = true := checkShortTree_node_of h438_ok t441_ok t611_ok
private def t234 : ShortTree := SN (some h235) t250 t437
private theorem t234_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F,T] t234 = true := checkShortTree_node_of h235_ok t250_ok t437_ok
private def t1 : ShortTree := SN (some h2) t3 t234
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_176 2 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t234_ok
private def h613 : HereWit := (HS (SW 685 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))
private theorem h613_ok : checkHereWit certSigmaS10Tbl st_176 2 [T] h613 = true := rfl
private def h615_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F] [T,F]),(SF [3] [] [T,F] [T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F]] [] [])] 3)
private def d616_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]
private theorem d616_tl_ok : checkDesubChildren certSigmaS10Tbl h615_st A0 0 T 6 d616_tl = true := rfl
private def d617 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d617_ok : checkDesubTree certSigmaS10Tbl h615_st (A0.setS 0 5) d617 = true := rfl
private def d616_l5 : List DesubTree := d617 :: d616_tl
private theorem d616_l5_ok : checkDesubChildren certSigmaS10Tbl h615_st A0 0 T 5 d616_l5 = true := checkDesubChildren_cons_of d617_ok d616_tl_ok
private def d618 : DesubTree := (DL 6)
private theorem d618_ok : checkDesubTree certSigmaS10Tbl h615_st (A0.setS 0 4) d618 = true := rfl
private def d616_l4 : List DesubTree := d618 :: d616_l5
private theorem d616_l4_ok : checkDesubChildren certSigmaS10Tbl h615_st A0 0 T 4 d616_l4 = true := checkDesubChildren_cons_of d618_ok d616_l5_ok
private def d619 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d619_ok : checkDesubTree certSigmaS10Tbl h615_st (A0.setS 0 3) d619 = true := rfl
private def d616_l3 : List DesubTree := d619 :: d616_l4
private theorem d616_l3_ok : checkDesubChildren certSigmaS10Tbl h615_st A0 0 T 3 d616_l3 = true := checkDesubChildren_cons_of d619_ok d616_l4_ok
private def d620 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)])
private theorem d620_ok : checkDesubTree certSigmaS10Tbl h615_st (A0.setS 0 2) d620 = true := rfl
private def d616_l2 : List DesubTree := d620 :: d616_l3
private theorem d616_l2_ok : checkDesubChildren certSigmaS10Tbl h615_st A0 0 T 2 d616_l2 = true := checkDesubChildren_cons_of d620_ok d616_l3_ok
private def d621 : DesubTree := (DL 6)
private theorem d621_ok : checkDesubTree certSigmaS10Tbl h615_st (A0.setS 0 1) d621 = true := rfl
private def d616_l1 : List DesubTree := d621 :: d616_l2
private theorem d616_l1_ok : checkDesubChildren certSigmaS10Tbl h615_st A0 0 T 1 d616_l1 = true := checkDesubChildren_cons_of d621_ok d616_l2_ok
private def d622 : DesubTree := (DL 6)
private theorem d622_ok : checkDesubTree certSigmaS10Tbl h615_st (A0.setS 0 0) d622 = true := rfl
private def d616_l0 : List DesubTree := d622 :: d616_l1
private theorem d616_l0_ok : checkDesubChildren certSigmaS10Tbl h615_st A0 0 T 0 d616_l0 = true := checkDesubChildren_cons_of d622_ok d616_l1_ok
private def d616 : DesubTree := BS 0 d616_l0
private theorem d616_ok : checkDesubTree certSigmaS10Tbl h615_st A0 d616 = true := checkDesubTree_branchS_of rfl d616_l0_ok
private def h615 : HereWit := HD d616
private theorem h615_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F] h615 = true := checkHereWit_deadDesub_of (st' := h615_st) rfl d616_ok
private def h624_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F] [T,F,F]),(SF [3] [] [T,F,F] [T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F]] [] [])] 3)
private def d625_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d625_tl_ok : checkDesubChildren certSigmaS10Tbl h624_st A0 0 T 9 d625_tl = true := rfl
private def d626 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d626_ok : checkDesubTree certSigmaS10Tbl h624_st (A0.setS 0 8) d626 = true := rfl
private def d625_l8 : List DesubTree := d626 :: d625_tl
private theorem d625_l8_ok : checkDesubChildren certSigmaS10Tbl h624_st A0 0 T 8 d625_l8 = true := checkDesubChildren_cons_of d626_ok d625_tl_ok
private def d627 : DesubTree := (DL 6)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl h624_st (A0.setS 0 7) d627 = true := rfl
private def d625_l7 : List DesubTree := d627 :: d625_l8
private theorem d625_l7_ok : checkDesubChildren certSigmaS10Tbl h624_st A0 0 T 7 d625_l7 = true := checkDesubChildren_cons_of d627_ok d625_l8_ok
private def d628_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d628_tl_ok : checkDesubChildren certSigmaS10Tbl h624_st (A0.setS 0 6) 1 F 4 d628_tl = true := rfl
private def d629 : DesubTree := (DG 0 1)
private theorem d629_ok : checkDesubTree certSigmaS10Tbl h624_st ((A0.setS 0 6).setP 1 3) d629 = true := rfl
private def d628_l3 : List DesubTree := d629 :: d628_tl
private theorem d628_l3_ok : checkDesubChildren certSigmaS10Tbl h624_st (A0.setS 0 6) 1 F 3 d628_l3 = true := checkDesubChildren_cons_of d629_ok d628_tl_ok
private def d630 : DesubTree := (DG 0 1)
private theorem d630_ok : checkDesubTree certSigmaS10Tbl h624_st ((A0.setS 0 6).setP 1 2) d630 = true := rfl
private def d628_l2 : List DesubTree := d630 :: d628_l3
private theorem d628_l2_ok : checkDesubChildren certSigmaS10Tbl h624_st (A0.setS 0 6) 1 F 2 d628_l2 = true := checkDesubChildren_cons_of d630_ok d628_l3_ok
private def d631 : DesubTree := (DG 0 1)
private theorem d631_ok : checkDesubTree certSigmaS10Tbl h624_st ((A0.setS 0 6).setP 1 1) d631 = true := rfl
private def d628_l1 : List DesubTree := d631 :: d628_l2
private theorem d628_l1_ok : checkDesubChildren certSigmaS10Tbl h624_st (A0.setS 0 6) 1 F 1 d628_l1 = true := checkDesubChildren_cons_of d631_ok d628_l2_ok
private def d632 : DesubTree := (DG 0 1)
private theorem d632_ok : checkDesubTree certSigmaS10Tbl h624_st ((A0.setS 0 6).setP 1 0) d632 = true := rfl
private def d628_l0 : List DesubTree := d632 :: d628_l1
private theorem d628_l0_ok : checkDesubChildren certSigmaS10Tbl h624_st (A0.setS 0 6) 1 F 0 d628_l0 = true := checkDesubChildren_cons_of d632_ok d628_l1_ok
private def d628 : DesubTree := BP 1 d628_l0
private theorem d628_ok : checkDesubTree certSigmaS10Tbl h624_st (A0.setS 0 6) d628 = true := checkDesubTree_branchP_of rfl d628_l0_ok
private def d625_l6 : List DesubTree := d628 :: d625_l7
private theorem d625_l6_ok : checkDesubChildren certSigmaS10Tbl h624_st A0 0 T 6 d625_l6 = true := checkDesubChildren_cons_of d628_ok d625_l7_ok
private def d633 : DesubTree := (DL 6)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl h624_st (A0.setS 0 5) d633 = true := rfl
private def d625_l5 : List DesubTree := d633 :: d625_l6
private theorem d625_l5_ok : checkDesubChildren certSigmaS10Tbl h624_st A0 0 T 5 d625_l5 = true := checkDesubChildren_cons_of d633_ok d625_l6_ok
private def d634 : DesubTree := (DL 6)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl h624_st (A0.setS 0 4) d634 = true := rfl
private def d625_l4 : List DesubTree := d634 :: d625_l5
private theorem d625_l4_ok : checkDesubChildren certSigmaS10Tbl h624_st A0 0 T 4 d625_l4 = true := checkDesubChildren_cons_of d634_ok d625_l5_ok
private def d635 : DesubTree := (DL 6)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl h624_st (A0.setS 0 3) d635 = true := rfl
private def d625_l3 : List DesubTree := d635 :: d625_l4
private theorem d625_l3_ok : checkDesubChildren certSigmaS10Tbl h624_st A0 0 T 3 d625_l3 = true := checkDesubChildren_cons_of d635_ok d625_l4_ok
private def d636 : DesubTree := (DL 6)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl h624_st (A0.setS 0 2) d636 = true := rfl
private def d625_l2 : List DesubTree := d636 :: d625_l3
private theorem d625_l2_ok : checkDesubChildren certSigmaS10Tbl h624_st A0 0 T 2 d625_l2 = true := checkDesubChildren_cons_of d636_ok d625_l3_ok
private def d637 : DesubTree := (DL 6)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl h624_st (A0.setS 0 1) d637 = true := rfl
private def d625_l1 : List DesubTree := d637 :: d625_l2
private theorem d625_l1_ok : checkDesubChildren certSigmaS10Tbl h624_st A0 0 T 1 d625_l1 = true := checkDesubChildren_cons_of d637_ok d625_l2_ok
private def d638 : DesubTree := (DL 6)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl h624_st (A0.setS 0 0) d638 = true := rfl
private def d625_l0 : List DesubTree := d638 :: d625_l1
private theorem d625_l0_ok : checkDesubChildren certSigmaS10Tbl h624_st A0 0 T 0 d625_l0 = true := checkDesubChildren_cons_of d638_ok d625_l1_ok
private def d625 : DesubTree := BS 0 d625_l0
private theorem d625_ok : checkDesubTree certSigmaS10Tbl h624_st A0 d625 = true := checkDesubTree_branchS_of rfl d625_l0_ok
private def h624 : HereWit := HD d625
private theorem h624_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F] h624 = true := checkHereWit_deadDesub_of (st' := h624_st) rfl d625_ok
private def t639 : ShortTree := PF
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,F] t639 = true := rfl
private def h641_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T] [T,F,F,T]),(SF [3] [] [T,F,F,T] [T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T]] [] [])] 3)
private def d642_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6)]
private theorem d642_tl_ok : checkDesubChildren certSigmaS10Tbl h641_st A0 0 T 6 d642_tl = true := rfl
private def d643 : DesubTree := (DL 6)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl h641_st (A0.setS 0 5) d643 = true := rfl
private def d642_l5 : List DesubTree := d643 :: d642_tl
private theorem d642_l5_ok : checkDesubChildren certSigmaS10Tbl h641_st A0 0 T 5 d642_l5 = true := checkDesubChildren_cons_of d643_ok d642_tl_ok
private def d644 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d644_ok : checkDesubTree certSigmaS10Tbl h641_st (A0.setS 0 4) d644 = true := rfl
private def d642_l4 : List DesubTree := d644 :: d642_l5
private theorem d642_l4_ok : checkDesubChildren certSigmaS10Tbl h641_st A0 0 T 4 d642_l4 = true := checkDesubChildren_cons_of d644_ok d642_l5_ok
private def d645 : DesubTree := (DL 6)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl h641_st (A0.setS 0 3) d645 = true := rfl
private def d642_l3 : List DesubTree := d645 :: d642_l4
private theorem d642_l3_ok : checkDesubChildren certSigmaS10Tbl h641_st A0 0 T 3 d642_l3 = true := checkDesubChildren_cons_of d645_ok d642_l4_ok
private def d646 : DesubTree := (DL 6)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl h641_st (A0.setS 0 2) d646 = true := rfl
private def d642_l2 : List DesubTree := d646 :: d642_l3
private theorem d642_l2_ok : checkDesubChildren certSigmaS10Tbl h641_st A0 0 T 2 d642_l2 = true := checkDesubChildren_cons_of d646_ok d642_l3_ok
private def d647 : DesubTree := (DL 6)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl h641_st (A0.setS 0 1) d647 = true := rfl
private def d642_l1 : List DesubTree := d647 :: d642_l2
private theorem d642_l1_ok : checkDesubChildren certSigmaS10Tbl h641_st A0 0 T 1 d642_l1 = true := checkDesubChildren_cons_of d647_ok d642_l2_ok
private def d648 : DesubTree := (BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d648_ok : checkDesubTree certSigmaS10Tbl h641_st (A0.setS 0 0) d648 = true := rfl
private def d642_l0 : List DesubTree := d648 :: d642_l1
private theorem d642_l0_ok : checkDesubChildren certSigmaS10Tbl h641_st A0 0 T 0 d642_l0 = true := checkDesubChildren_cons_of d648_ok d642_l1_ok
private def d642 : DesubTree := BS 0 d642_l0
private theorem d642_ok : checkDesubTree certSigmaS10Tbl h641_st A0 d642 = true := checkDesubTree_branchS_of rfl d642_l0_ok
private def h641 : HereWit := HD d642
private theorem h641_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T] h641 = true := checkHereWit_deadDesub_of (st' := h641_st) rfl d642_ok
private def h650_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [3] [] [T,F,F,T,F] [T,F,F,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F]] [] [])] 3)
private def d651_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]
private theorem d651_tl_ok : checkDesubChildren certSigmaS10Tbl h650_st A0 0 T 6 d651_tl = true := rfl
private def d652 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d652_ok : checkDesubTree certSigmaS10Tbl h650_st (A0.setS 0 5) d652 = true := rfl
private def d651_l5 : List DesubTree := d652 :: d651_tl
private theorem d651_l5_ok : checkDesubChildren certSigmaS10Tbl h650_st A0 0 T 5 d651_l5 = true := checkDesubChildren_cons_of d652_ok d651_tl_ok
private def d653 : DesubTree := (DL 6)
private theorem d653_ok : checkDesubTree certSigmaS10Tbl h650_st (A0.setS 0 4) d653 = true := rfl
private def d651_l4 : List DesubTree := d653 :: d651_l5
private theorem d651_l4_ok : checkDesubChildren certSigmaS10Tbl h650_st A0 0 T 4 d651_l4 = true := checkDesubChildren_cons_of d653_ok d651_l5_ok
private def d654 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d654_ok : checkDesubTree certSigmaS10Tbl h650_st (A0.setS 0 3) d654 = true := rfl
private def d651_l3 : List DesubTree := d654 :: d651_l4
private theorem d651_l3_ok : checkDesubChildren certSigmaS10Tbl h650_st A0 0 T 3 d651_l3 = true := checkDesubChildren_cons_of d654_ok d651_l4_ok
private def d655 : DesubTree := (DL 6)
private theorem d655_ok : checkDesubTree certSigmaS10Tbl h650_st (A0.setS 0 2) d655 = true := rfl
private def d651_l2 : List DesubTree := d655 :: d651_l3
private theorem d651_l2_ok : checkDesubChildren certSigmaS10Tbl h650_st A0 0 T 2 d651_l2 = true := checkDesubChildren_cons_of d655_ok d651_l3_ok
private def d656 : DesubTree := (DL 6)
private theorem d656_ok : checkDesubTree certSigmaS10Tbl h650_st (A0.setS 0 1) d656 = true := rfl
private def d651_l1 : List DesubTree := d656 :: d651_l2
private theorem d651_l1_ok : checkDesubChildren certSigmaS10Tbl h650_st A0 0 T 1 d651_l1 = true := checkDesubChildren_cons_of d656_ok d651_l2_ok
private def d657 : DesubTree := (DL 6)
private theorem d657_ok : checkDesubTree certSigmaS10Tbl h650_st (A0.setS 0 0) d657 = true := rfl
private def d651_l0 : List DesubTree := d657 :: d651_l1
private theorem d651_l0_ok : checkDesubChildren certSigmaS10Tbl h650_st A0 0 T 0 d651_l0 = true := checkDesubChildren_cons_of d657_ok d651_l1_ok
private def d651 : DesubTree := BS 0 d651_l0
private theorem d651_ok : checkDesubTree certSigmaS10Tbl h650_st A0 d651 = true := checkDesubTree_branchS_of rfl d651_l0_ok
private def h650 : HereWit := HD d651
private theorem h650_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F] h650 = true := checkHereWit_deadDesub_of (st' := h650_st) rfl d651_ok
private def h659_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [3] [] [T,F,F,T,F,F] [T,F,F,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,F]] [] [])] 3)
private def d660_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d660_tl_ok : checkDesubChildren certSigmaS10Tbl h659_st A0 0 F 4 d660_tl = true := rfl
private def d661_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d661_tl_ok : checkDesubChildren certSigmaS10Tbl h659_st (A0.setP 0 3) 1 T 5 d661_tl = true := rfl
private def d662 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d662_ok : checkDesubTree certSigmaS10Tbl h659_st ((A0.setP 0 3).setS 1 4) d662 = true := rfl
private def d661_l4 : List DesubTree := d662 :: d661_tl
private theorem d661_l4_ok : checkDesubChildren certSigmaS10Tbl h659_st (A0.setP 0 3) 1 T 4 d661_l4 = true := checkDesubChildren_cons_of d662_ok d661_tl_ok
private def d663 : DesubTree := (DG 0 0)
private theorem d663_ok : checkDesubTree certSigmaS10Tbl h659_st ((A0.setP 0 3).setS 1 3) d663 = true := rfl
private def d661_l3 : List DesubTree := d663 :: d661_l4
private theorem d661_l3_ok : checkDesubChildren certSigmaS10Tbl h659_st (A0.setP 0 3) 1 T 3 d661_l3 = true := checkDesubChildren_cons_of d663_ok d661_l4_ok
private def d664 : DesubTree := (DG 0 0)
private theorem d664_ok : checkDesubTree certSigmaS10Tbl h659_st ((A0.setP 0 3).setS 1 2) d664 = true := rfl
private def d661_l2 : List DesubTree := d664 :: d661_l3
private theorem d661_l2_ok : checkDesubChildren certSigmaS10Tbl h659_st (A0.setP 0 3) 1 T 2 d661_l2 = true := checkDesubChildren_cons_of d664_ok d661_l3_ok
private def d665 : DesubTree := (DG 0 0)
private theorem d665_ok : checkDesubTree certSigmaS10Tbl h659_st ((A0.setP 0 3).setS 1 1) d665 = true := rfl
private def d661_l1 : List DesubTree := d665 :: d661_l2
private theorem d661_l1_ok : checkDesubChildren certSigmaS10Tbl h659_st (A0.setP 0 3) 1 T 1 d661_l1 = true := checkDesubChildren_cons_of d665_ok d661_l2_ok
private def d666 : DesubTree := (DG 0 0)
private theorem d666_ok : checkDesubTree certSigmaS10Tbl h659_st ((A0.setP 0 3).setS 1 0) d666 = true := rfl
private def d661_l0 : List DesubTree := d666 :: d661_l1
private theorem d661_l0_ok : checkDesubChildren certSigmaS10Tbl h659_st (A0.setP 0 3) 1 T 0 d661_l0 = true := checkDesubChildren_cons_of d666_ok d661_l1_ok
private def d661 : DesubTree := BS 1 d661_l0
private theorem d661_ok : checkDesubTree certSigmaS10Tbl h659_st (A0.setP 0 3) d661 = true := checkDesubTree_branchS_of rfl d661_l0_ok
private def d660_l3 : List DesubTree := d661 :: d660_tl
private theorem d660_l3_ok : checkDesubChildren certSigmaS10Tbl h659_st A0 0 F 3 d660_l3 = true := checkDesubChildren_cons_of d661_ok d660_tl_ok
private def d667 : DesubTree := (DR 6)
private theorem d667_ok : checkDesubTree certSigmaS10Tbl h659_st (A0.setP 0 2) d667 = true := rfl
private def d660_l2 : List DesubTree := d667 :: d660_l3
private theorem d660_l2_ok : checkDesubChildren certSigmaS10Tbl h659_st A0 0 F 2 d660_l2 = true := checkDesubChildren_cons_of d667_ok d660_l3_ok
private def d668 : DesubTree := (DR 6)
private theorem d668_ok : checkDesubTree certSigmaS10Tbl h659_st (A0.setP 0 1) d668 = true := rfl
private def d660_l1 : List DesubTree := d668 :: d660_l2
private theorem d660_l1_ok : checkDesubChildren certSigmaS10Tbl h659_st A0 0 F 1 d660_l1 = true := checkDesubChildren_cons_of d668_ok d660_l2_ok
private def d669 : DesubTree := (DR 6)
private theorem d669_ok : checkDesubTree certSigmaS10Tbl h659_st (A0.setP 0 0) d669 = true := rfl
private def d660_l0 : List DesubTree := d669 :: d660_l1
private theorem d660_l0_ok : checkDesubChildren certSigmaS10Tbl h659_st A0 0 F 0 d660_l0 = true := checkDesubChildren_cons_of d669_ok d660_l1_ok
private def d660 : DesubTree := BP 0 d660_l0
private theorem d660_ok : checkDesubTree certSigmaS10Tbl h659_st A0 d660 = true := checkDesubTree_branchP_of rfl d660_l0_ok
private def h659 : HereWit := HD d660
private theorem h659_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F] h659 = true := checkHereWit_deadDesub_of (st' := h659_st) rfl d660_ok
private def t670 : ShortTree := PF
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,F] t670 = true := rfl
private def h672 : HereWit := (HS (SW 514 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h672_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F,T] h672 = true := rfl
private def h674 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h674_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F,T,F] h674 = true := rfl
private def t675 : ShortTree := PF
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,F,F] t675 = true := rfl
private def h677_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [3] [] [T,F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,F,T,F,T]] [] [])] 3)
private def d678_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d678_tl_ok : checkDesubChildren certSigmaS10Tbl h677_st A0 0 T 7 d678_tl = true := rfl
private def d679_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d679_tl_ok : checkDesubChildren certSigmaS10Tbl h677_st (A0.setS 0 6) 1 F 4 d679_tl = true := rfl
private def d680 : DesubTree := (DG 0 1)
private theorem d680_ok : checkDesubTree certSigmaS10Tbl h677_st ((A0.setS 0 6).setP 1 3) d680 = true := rfl
private def d679_l3 : List DesubTree := d680 :: d679_tl
private theorem d679_l3_ok : checkDesubChildren certSigmaS10Tbl h677_st (A0.setS 0 6) 1 F 3 d679_l3 = true := checkDesubChildren_cons_of d680_ok d679_tl_ok
private def d681 : DesubTree := (DG 0 1)
private theorem d681_ok : checkDesubTree certSigmaS10Tbl h677_st ((A0.setS 0 6).setP 1 2) d681 = true := rfl
private def d679_l2 : List DesubTree := d681 :: d679_l3
private theorem d679_l2_ok : checkDesubChildren certSigmaS10Tbl h677_st (A0.setS 0 6) 1 F 2 d679_l2 = true := checkDesubChildren_cons_of d681_ok d679_l3_ok
private def d682 : DesubTree := (DG 0 1)
private theorem d682_ok : checkDesubTree certSigmaS10Tbl h677_st ((A0.setS 0 6).setP 1 1) d682 = true := rfl
private def d679_l1 : List DesubTree := d682 :: d679_l2
private theorem d679_l1_ok : checkDesubChildren certSigmaS10Tbl h677_st (A0.setS 0 6) 1 F 1 d679_l1 = true := checkDesubChildren_cons_of d682_ok d679_l2_ok
private def d683 : DesubTree := (DG 0 1)
private theorem d683_ok : checkDesubTree certSigmaS10Tbl h677_st ((A0.setS 0 6).setP 1 0) d683 = true := rfl
private def d679_l0 : List DesubTree := d683 :: d679_l1
private theorem d679_l0_ok : checkDesubChildren certSigmaS10Tbl h677_st (A0.setS 0 6) 1 F 0 d679_l0 = true := checkDesubChildren_cons_of d683_ok d679_l1_ok
private def d679 : DesubTree := BP 1 d679_l0
private theorem d679_ok : checkDesubTree certSigmaS10Tbl h677_st (A0.setS 0 6) d679 = true := checkDesubTree_branchP_of rfl d679_l0_ok
private def d678_l6 : List DesubTree := d679 :: d678_tl
private theorem d678_l6_ok : checkDesubChildren certSigmaS10Tbl h677_st A0 0 T 6 d678_l6 = true := checkDesubChildren_cons_of d679_ok d678_tl_ok
private def d684 : DesubTree := (DL 6)
private theorem d684_ok : checkDesubTree certSigmaS10Tbl h677_st (A0.setS 0 5) d684 = true := rfl
private def d678_l5 : List DesubTree := d684 :: d678_l6
private theorem d678_l5_ok : checkDesubChildren certSigmaS10Tbl h677_st A0 0 T 5 d678_l5 = true := checkDesubChildren_cons_of d684_ok d678_l6_ok
private def d685 : DesubTree := (DL 6)
private theorem d685_ok : checkDesubTree certSigmaS10Tbl h677_st (A0.setS 0 4) d685 = true := rfl
private def d678_l4 : List DesubTree := d685 :: d678_l5
private theorem d678_l4_ok : checkDesubChildren certSigmaS10Tbl h677_st A0 0 T 4 d678_l4 = true := checkDesubChildren_cons_of d685_ok d678_l5_ok
private def d686 : DesubTree := (DL 6)
private theorem d686_ok : checkDesubTree certSigmaS10Tbl h677_st (A0.setS 0 3) d686 = true := rfl
private def d678_l3 : List DesubTree := d686 :: d678_l4
private theorem d678_l3_ok : checkDesubChildren certSigmaS10Tbl h677_st A0 0 T 3 d678_l3 = true := checkDesubChildren_cons_of d686_ok d678_l4_ok
private def d687 : DesubTree := (DL 6)
private theorem d687_ok : checkDesubTree certSigmaS10Tbl h677_st (A0.setS 0 2) d687 = true := rfl
private def d678_l2 : List DesubTree := d687 :: d678_l3
private theorem d678_l2_ok : checkDesubChildren certSigmaS10Tbl h677_st A0 0 T 2 d678_l2 = true := checkDesubChildren_cons_of d687_ok d678_l3_ok
private def d688 : DesubTree := (DL 6)
private theorem d688_ok : checkDesubTree certSigmaS10Tbl h677_st (A0.setS 0 1) d688 = true := rfl
private def d678_l1 : List DesubTree := d688 :: d678_l2
private theorem d678_l1_ok : checkDesubChildren certSigmaS10Tbl h677_st A0 0 T 1 d678_l1 = true := checkDesubChildren_cons_of d688_ok d678_l2_ok
private def d689 : DesubTree := (DL 6)
private theorem d689_ok : checkDesubTree certSigmaS10Tbl h677_st (A0.setS 0 0) d689 = true := rfl
private def d678_l0 : List DesubTree := d689 :: d678_l1
private theorem d678_l0_ok : checkDesubChildren certSigmaS10Tbl h677_st A0 0 T 0 d678_l0 = true := checkDesubChildren_cons_of d689_ok d678_l1_ok
private def d678 : DesubTree := BS 0 d678_l0
private theorem d678_ok : checkDesubTree certSigmaS10Tbl h677_st A0 d678 = true := checkDesubTree_branchS_of rfl d678_l0_ok
private def h677 : HereWit := HD d678
private theorem h677_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F,T,F,T] h677 = true := checkHereWit_deadDesub_of (st' := h677_st) rfl d678_ok
private def t690 : ShortTree := PF
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,F,T,F] t690 = true := rfl
private def h692 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h692_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F,T,F,T,T] h692 = true := rfl
private def h694_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F]),(SF [3] [] [T,F,F,T,F,F,T,F,T,T,F] [T,F,F,T,F,F,T,F,T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,F,T,F,T,T,F]] [] [])] 3)
private def d695_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d695_tl_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 4 d695_tl = true := rfl
private def d696_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d696_tl_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 3) 1 T 5 d696_tl = true := rfl
private def d697 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d697_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setP 0 3).setS 1 4) d697 = true := rfl
private def d696_l4 : List DesubTree := d697 :: d696_tl
private theorem d696_l4_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 3) 1 T 4 d696_l4 = true := checkDesubChildren_cons_of d697_ok d696_tl_ok
private def d698 : DesubTree := (DG 0 0)
private theorem d698_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setP 0 3).setS 1 3) d698 = true := rfl
private def d696_l3 : List DesubTree := d698 :: d696_l4
private theorem d696_l3_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 3) 1 T 3 d696_l3 = true := checkDesubChildren_cons_of d698_ok d696_l4_ok
private def d699 : DesubTree := (DG 0 0)
private theorem d699_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setP 0 3).setS 1 2) d699 = true := rfl
private def d696_l2 : List DesubTree := d699 :: d696_l3
private theorem d696_l2_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 3) 1 T 2 d696_l2 = true := checkDesubChildren_cons_of d699_ok d696_l3_ok
private def d700 : DesubTree := (DG 0 0)
private theorem d700_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setP 0 3).setS 1 1) d700 = true := rfl
private def d696_l1 : List DesubTree := d700 :: d696_l2
private theorem d696_l1_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 3) 1 T 1 d696_l1 = true := checkDesubChildren_cons_of d700_ok d696_l2_ok
private def d701 : DesubTree := (DG 0 0)
private theorem d701_ok : checkDesubTree certSigmaS10Tbl h694_st ((A0.setP 0 3).setS 1 0) d701 = true := rfl
private def d696_l0 : List DesubTree := d701 :: d696_l1
private theorem d696_l0_ok : checkDesubChildren certSigmaS10Tbl h694_st (A0.setP 0 3) 1 T 0 d696_l0 = true := checkDesubChildren_cons_of d701_ok d696_l1_ok
private def d696 : DesubTree := BS 1 d696_l0
private theorem d696_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setP 0 3) d696 = true := checkDesubTree_branchS_of rfl d696_l0_ok
private def d695_l3 : List DesubTree := d696 :: d695_tl
private theorem d695_l3_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 3 d695_l3 = true := checkDesubChildren_cons_of d696_ok d695_tl_ok
private def d702 : DesubTree := (DR 6)
private theorem d702_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setP 0 2) d702 = true := rfl
private def d695_l2 : List DesubTree := d702 :: d695_l3
private theorem d695_l2_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 2 d695_l2 = true := checkDesubChildren_cons_of d702_ok d695_l3_ok
private def d703 : DesubTree := (DR 6)
private theorem d703_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setP 0 1) d703 = true := rfl
private def d695_l1 : List DesubTree := d703 :: d695_l2
private theorem d695_l1_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 1 d695_l1 = true := checkDesubChildren_cons_of d703_ok d695_l2_ok
private def d704 : DesubTree := (DR 6)
private theorem d704_ok : checkDesubTree certSigmaS10Tbl h694_st (A0.setP 0 0) d704 = true := rfl
private def d695_l0 : List DesubTree := d704 :: d695_l1
private theorem d695_l0_ok : checkDesubChildren certSigmaS10Tbl h694_st A0 0 F 0 d695_l0 = true := checkDesubChildren_cons_of d704_ok d695_l1_ok
private def d695 : DesubTree := BP 0 d695_l0
private theorem d695_ok : checkDesubTree certSigmaS10Tbl h694_st A0 d695 = true := checkDesubTree_branchP_of rfl d695_l0_ok
private def h694 : HereWit := HD d695
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F,T,F,T,T,F] h694 = true := checkHereWit_deadDesub_of (st' := h694_st) rfl d695_ok
private def h706_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [3] [] [T,F,F,T,F,F,T,F,T,T,F,F] [T,F,F,T,F,F,T,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] [])] 3)
private def d707_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d707_tl_ok : checkDesubChildren certSigmaS10Tbl h706_st A0 0 F 4 d707_tl = true := rfl
private def d708_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d708_tl_ok : checkDesubChildren certSigmaS10Tbl h706_st (A0.setP 0 3) 1 T 5 d708_tl = true := rfl
private def d709 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])])
private theorem d709_ok : checkDesubTree certSigmaS10Tbl h706_st ((A0.setP 0 3).setS 1 4) d709 = true := rfl
private def d708_l4 : List DesubTree := d709 :: d708_tl
private theorem d708_l4_ok : checkDesubChildren certSigmaS10Tbl h706_st (A0.setP 0 3) 1 T 4 d708_l4 = true := checkDesubChildren_cons_of d709_ok d708_tl_ok
private def d710 : DesubTree := (DG 0 0)
private theorem d710_ok : checkDesubTree certSigmaS10Tbl h706_st ((A0.setP 0 3).setS 1 3) d710 = true := rfl
private def d708_l3 : List DesubTree := d710 :: d708_l4
private theorem d708_l3_ok : checkDesubChildren certSigmaS10Tbl h706_st (A0.setP 0 3) 1 T 3 d708_l3 = true := checkDesubChildren_cons_of d710_ok d708_l4_ok
private def d711 : DesubTree := (DG 0 0)
private theorem d711_ok : checkDesubTree certSigmaS10Tbl h706_st ((A0.setP 0 3).setS 1 2) d711 = true := rfl
private def d708_l2 : List DesubTree := d711 :: d708_l3
private theorem d708_l2_ok : checkDesubChildren certSigmaS10Tbl h706_st (A0.setP 0 3) 1 T 2 d708_l2 = true := checkDesubChildren_cons_of d711_ok d708_l3_ok
private def d712 : DesubTree := (DG 0 0)
private theorem d712_ok : checkDesubTree certSigmaS10Tbl h706_st ((A0.setP 0 3).setS 1 1) d712 = true := rfl
private def d708_l1 : List DesubTree := d712 :: d708_l2
private theorem d708_l1_ok : checkDesubChildren certSigmaS10Tbl h706_st (A0.setP 0 3) 1 T 1 d708_l1 = true := checkDesubChildren_cons_of d712_ok d708_l2_ok
private def d713 : DesubTree := (DG 0 0)
private theorem d713_ok : checkDesubTree certSigmaS10Tbl h706_st ((A0.setP 0 3).setS 1 0) d713 = true := rfl
private def d708_l0 : List DesubTree := d713 :: d708_l1
private theorem d708_l0_ok : checkDesubChildren certSigmaS10Tbl h706_st (A0.setP 0 3) 1 T 0 d708_l0 = true := checkDesubChildren_cons_of d713_ok d708_l1_ok
private def d708 : DesubTree := BS 1 d708_l0
private theorem d708_ok : checkDesubTree certSigmaS10Tbl h706_st (A0.setP 0 3) d708 = true := checkDesubTree_branchS_of rfl d708_l0_ok
private def d707_l3 : List DesubTree := d708 :: d707_tl
private theorem d707_l3_ok : checkDesubChildren certSigmaS10Tbl h706_st A0 0 F 3 d707_l3 = true := checkDesubChildren_cons_of d708_ok d707_tl_ok
private def d714 : DesubTree := (DR 6)
private theorem d714_ok : checkDesubTree certSigmaS10Tbl h706_st (A0.setP 0 2) d714 = true := rfl
private def d707_l2 : List DesubTree := d714 :: d707_l3
private theorem d707_l2_ok : checkDesubChildren certSigmaS10Tbl h706_st A0 0 F 2 d707_l2 = true := checkDesubChildren_cons_of d714_ok d707_l3_ok
private def d715 : DesubTree := (DR 6)
private theorem d715_ok : checkDesubTree certSigmaS10Tbl h706_st (A0.setP 0 1) d715 = true := rfl
private def d707_l1 : List DesubTree := d715 :: d707_l2
private theorem d707_l1_ok : checkDesubChildren certSigmaS10Tbl h706_st A0 0 F 1 d707_l1 = true := checkDesubChildren_cons_of d715_ok d707_l2_ok
private def d716 : DesubTree := (DR 6)
private theorem d716_ok : checkDesubTree certSigmaS10Tbl h706_st (A0.setP 0 0) d716 = true := rfl
private def d707_l0 : List DesubTree := d716 :: d707_l1
private theorem d707_l0_ok : checkDesubChildren certSigmaS10Tbl h706_st A0 0 F 0 d707_l0 = true := checkDesubChildren_cons_of d716_ok d707_l1_ok
private def d707 : DesubTree := BP 0 d707_l0
private theorem d707_ok : checkDesubTree certSigmaS10Tbl h706_st A0 d707 = true := checkDesubTree_branchP_of rfl d707_l0_ok
private def h706 : HereWit := HD d707
private theorem h706_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F,T,F,T,T,F,F] h706 = true := checkHereWit_deadDesub_of (st' := h706_st) rfl d707_ok
private def t705 : ShortTree := SL h706
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,F,T,T,F,F] t705 = true := checkShortTree_leaf_of rfl h706_ok
private def t717 : ShortTree := PF
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,F,T,T,F,T] t717 = true := rfl
private def t693 : ShortTree := SN (some h694) t705 t717
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,F,T,T,F] t693 = true := checkShortTree_node_of h694_ok t705_ok t717_ok
private def t718 : ShortTree := PF
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,F,T,T,T] t718 = true := rfl
private def t691 : ShortTree := SN (some h692) t693 t718
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,F,T,T] t691 = true := checkShortTree_node_of h692_ok t693_ok t718_ok
private def t676 : ShortTree := SN (some h677) t690 t691
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,F,T] t676 = true := checkShortTree_node_of h677_ok t690_ok t691_ok
private def t673 : ShortTree := SN (some h674) t675 t676
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,F] t673 = true := checkShortTree_node_of h674_ok t675_ok t676_ok
private def h720 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h720_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F,T,T] h720 = true := rfl
private def h722 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h722_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F,T,T,F] h722 = true := rfl
private def h724_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,F,T,T,F,F] [T,F,F,T,F,F,T,T,F,F]),(SF [3] [] [T,F,F,T,F,F,T,T,F,F] [T,F,F,T,F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,F,T,T,F,F]] [] [])] 3)
private def d725_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d725_tl_ok : checkDesubChildren certSigmaS10Tbl h724_st A0 0 T 7 d725_tl = true := rfl
private def d726_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d726_tl_ok : checkDesubChildren certSigmaS10Tbl h724_st (A0.setS 0 6) 1 F 4 d726_tl = true := rfl
private def d727 : DesubTree := (DG 0 1)
private theorem d727_ok : checkDesubTree certSigmaS10Tbl h724_st ((A0.setS 0 6).setP 1 3) d727 = true := rfl
private def d726_l3 : List DesubTree := d727 :: d726_tl
private theorem d726_l3_ok : checkDesubChildren certSigmaS10Tbl h724_st (A0.setS 0 6) 1 F 3 d726_l3 = true := checkDesubChildren_cons_of d727_ok d726_tl_ok
private def d728 : DesubTree := (DG 0 1)
private theorem d728_ok : checkDesubTree certSigmaS10Tbl h724_st ((A0.setS 0 6).setP 1 2) d728 = true := rfl
private def d726_l2 : List DesubTree := d728 :: d726_l3
private theorem d726_l2_ok : checkDesubChildren certSigmaS10Tbl h724_st (A0.setS 0 6) 1 F 2 d726_l2 = true := checkDesubChildren_cons_of d728_ok d726_l3_ok
private def d729 : DesubTree := (DG 0 1)
private theorem d729_ok : checkDesubTree certSigmaS10Tbl h724_st ((A0.setS 0 6).setP 1 1) d729 = true := rfl
private def d726_l1 : List DesubTree := d729 :: d726_l2
private theorem d726_l1_ok : checkDesubChildren certSigmaS10Tbl h724_st (A0.setS 0 6) 1 F 1 d726_l1 = true := checkDesubChildren_cons_of d729_ok d726_l2_ok
private def d730 : DesubTree := (DG 0 1)
private theorem d730_ok : checkDesubTree certSigmaS10Tbl h724_st ((A0.setS 0 6).setP 1 0) d730 = true := rfl
private def d726_l0 : List DesubTree := d730 :: d726_l1
private theorem d726_l0_ok : checkDesubChildren certSigmaS10Tbl h724_st (A0.setS 0 6) 1 F 0 d726_l0 = true := checkDesubChildren_cons_of d730_ok d726_l1_ok
private def d726 : DesubTree := BP 1 d726_l0
private theorem d726_ok : checkDesubTree certSigmaS10Tbl h724_st (A0.setS 0 6) d726 = true := checkDesubTree_branchP_of rfl d726_l0_ok
private def d725_l6 : List DesubTree := d726 :: d725_tl
private theorem d725_l6_ok : checkDesubChildren certSigmaS10Tbl h724_st A0 0 T 6 d725_l6 = true := checkDesubChildren_cons_of d726_ok d725_tl_ok
private def d731 : DesubTree := (DL 6)
private theorem d731_ok : checkDesubTree certSigmaS10Tbl h724_st (A0.setS 0 5) d731 = true := rfl
private def d725_l5 : List DesubTree := d731 :: d725_l6
private theorem d725_l5_ok : checkDesubChildren certSigmaS10Tbl h724_st A0 0 T 5 d725_l5 = true := checkDesubChildren_cons_of d731_ok d725_l6_ok
private def d732 : DesubTree := (DL 6)
private theorem d732_ok : checkDesubTree certSigmaS10Tbl h724_st (A0.setS 0 4) d732 = true := rfl
private def d725_l4 : List DesubTree := d732 :: d725_l5
private theorem d725_l4_ok : checkDesubChildren certSigmaS10Tbl h724_st A0 0 T 4 d725_l4 = true := checkDesubChildren_cons_of d732_ok d725_l5_ok
private def d733 : DesubTree := (DL 6)
private theorem d733_ok : checkDesubTree certSigmaS10Tbl h724_st (A0.setS 0 3) d733 = true := rfl
private def d725_l3 : List DesubTree := d733 :: d725_l4
private theorem d725_l3_ok : checkDesubChildren certSigmaS10Tbl h724_st A0 0 T 3 d725_l3 = true := checkDesubChildren_cons_of d733_ok d725_l4_ok
private def d734 : DesubTree := (DL 6)
private theorem d734_ok : checkDesubTree certSigmaS10Tbl h724_st (A0.setS 0 2) d734 = true := rfl
private def d725_l2 : List DesubTree := d734 :: d725_l3
private theorem d725_l2_ok : checkDesubChildren certSigmaS10Tbl h724_st A0 0 T 2 d725_l2 = true := checkDesubChildren_cons_of d734_ok d725_l3_ok
private def d735 : DesubTree := (DL 6)
private theorem d735_ok : checkDesubTree certSigmaS10Tbl h724_st (A0.setS 0 1) d735 = true := rfl
private def d725_l1 : List DesubTree := d735 :: d725_l2
private theorem d725_l1_ok : checkDesubChildren certSigmaS10Tbl h724_st A0 0 T 1 d725_l1 = true := checkDesubChildren_cons_of d735_ok d725_l2_ok
private def d736 : DesubTree := (DL 6)
private theorem d736_ok : checkDesubTree certSigmaS10Tbl h724_st (A0.setS 0 0) d736 = true := rfl
private def d725_l0 : List DesubTree := d736 :: d725_l1
private theorem d725_l0_ok : checkDesubChildren certSigmaS10Tbl h724_st A0 0 T 0 d725_l0 = true := checkDesubChildren_cons_of d736_ok d725_l1_ok
private def d725 : DesubTree := BS 0 d725_l0
private theorem d725_ok : checkDesubTree certSigmaS10Tbl h724_st A0 d725 = true := checkDesubTree_branchS_of rfl d725_l0_ok
private def h724 : HereWit := HD d725
private theorem h724_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F,T,T,F,F] h724 = true := checkHereWit_deadDesub_of (st' := h724_st) rfl d725_ok
private def t737 : ShortTree := PF
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,T,F,F,F] t737 = true := rfl
private def h739 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h739_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,F,T,T,F,F,T] h739 = true := rfl
private def t740 : ShortTree := (SL (HD (BS 0 [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,T,F,F,T,F] t740 = true := rfl
private def t741 : ShortTree := PF
private theorem t741_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,T,F,F,T,T] t741 = true := rfl
private def t738 : ShortTree := SN (some h739) t740 t741
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,T,F,F,T] t738 = true := checkShortTree_node_of h739_ok t740_ok t741_ok
private def t723 : ShortTree := SN (some h724) t737 t738
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,T,F,F] t723 = true := checkShortTree_node_of h724_ok t737_ok t738_ok
private def t742 : ShortTree := PF
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,T,F,T] t742 = true := rfl
private def t721 : ShortTree := SN (some h722) t723 t742
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,T,F] t721 = true := checkShortTree_node_of h722_ok t723_ok t742_ok
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,T,T] t743 = true := rfl
private def t719 : ShortTree := SN (some h720) t721 t743
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T,T] t719 = true := checkShortTree_node_of h720_ok t721_ok t743_ok
private def t671 : ShortTree := SN (some h672) t673 t719
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F,T] t671 = true := checkShortTree_node_of h672_ok t673_ok t719_ok
private def t658 : ShortTree := SN (some h659) t670 t671
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,F] t658 = true := checkShortTree_node_of h659_ok t670_ok t671_ok
private def h745 : HereWit := (HS (SW 515 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h745_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,T] h745 = true := rfl
private def t746 : ShortTree := PF
private theorem t746_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,F] t746 = true := rfl
private def h748_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [3] [] [T,F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,T,T]] [] [])] 3)
private def d749_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d749_tl_ok : checkDesubChildren certSigmaS10Tbl h748_st A0 0 T 1 d749_tl = true := rfl
private def d750 : DesubTree := (BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d750_ok : checkDesubTree certSigmaS10Tbl h748_st (A0.setS 0 0) d750 = true := rfl
private def d749_l0 : List DesubTree := d750 :: d749_tl
private theorem d749_l0_ok : checkDesubChildren certSigmaS10Tbl h748_st A0 0 T 0 d749_l0 = true := checkDesubChildren_cons_of d750_ok d749_tl_ok
private def d749 : DesubTree := BS 0 d749_l0
private theorem d749_ok : checkDesubTree certSigmaS10Tbl h748_st A0 d749 = true := checkDesubTree_branchS_of rfl d749_l0_ok
private def h748 : HereWit := HD d749
private theorem h748_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,T,T] h748 = true := checkHereWit_deadDesub_of (st' := h748_st) rfl d749_ok
private def h752_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F]),(SF [3] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,T,T,F]] [] [])] 3)
private def d753_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d753_tl_ok : checkDesubChildren certSigmaS10Tbl h752_st A0 0 T 6 d753_tl = true := rfl
private def d754 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d754_ok : checkDesubTree certSigmaS10Tbl h752_st (A0.setS 0 5) d754 = true := rfl
private def d753_l5 : List DesubTree := d754 :: d753_tl
private theorem d753_l5_ok : checkDesubChildren certSigmaS10Tbl h752_st A0 0 T 5 d753_l5 = true := checkDesubChildren_cons_of d754_ok d753_tl_ok
private def d755 : DesubTree := (DL 6)
private theorem d755_ok : checkDesubTree certSigmaS10Tbl h752_st (A0.setS 0 4) d755 = true := rfl
private def d753_l4 : List DesubTree := d755 :: d753_l5
private theorem d753_l4_ok : checkDesubChildren certSigmaS10Tbl h752_st A0 0 T 4 d753_l4 = true := checkDesubChildren_cons_of d755_ok d753_l5_ok
private def d756 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d756_ok : checkDesubTree certSigmaS10Tbl h752_st (A0.setS 0 3) d756 = true := rfl
private def d753_l3 : List DesubTree := d756 :: d753_l4
private theorem d753_l3_ok : checkDesubChildren certSigmaS10Tbl h752_st A0 0 T 3 d753_l3 = true := checkDesubChildren_cons_of d756_ok d753_l4_ok
private def d757 : DesubTree := (DL 6)
private theorem d757_ok : checkDesubTree certSigmaS10Tbl h752_st (A0.setS 0 2) d757 = true := rfl
private def d753_l2 : List DesubTree := d757 :: d753_l3
private theorem d753_l2_ok : checkDesubChildren certSigmaS10Tbl h752_st A0 0 T 2 d753_l2 = true := checkDesubChildren_cons_of d757_ok d753_l3_ok
private def d758 : DesubTree := (DL 6)
private theorem d758_ok : checkDesubTree certSigmaS10Tbl h752_st (A0.setS 0 1) d758 = true := rfl
private def d753_l1 : List DesubTree := d758 :: d753_l2
private theorem d753_l1_ok : checkDesubChildren certSigmaS10Tbl h752_st A0 0 T 1 d753_l1 = true := checkDesubChildren_cons_of d758_ok d753_l2_ok
private def d759 : DesubTree := (DL 6)
private theorem d759_ok : checkDesubTree certSigmaS10Tbl h752_st (A0.setS 0 0) d759 = true := rfl
private def d753_l0 : List DesubTree := d759 :: d753_l1
private theorem d753_l0_ok : checkDesubChildren certSigmaS10Tbl h752_st A0 0 T 0 d753_l0 = true := checkDesubChildren_cons_of d759_ok d753_l1_ok
private def d753 : DesubTree := BS 0 d753_l0
private theorem d753_ok : checkDesubTree certSigmaS10Tbl h752_st A0 d753 = true := checkDesubTree_branchS_of rfl d753_l0_ok
private def h752 : HereWit := HD d753
private theorem h752_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,T,T,F] h752 = true := checkHereWit_deadDesub_of (st' := h752_st) rfl d753_ok
private def h761_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F]),(SF [3] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,T,T,F,F]] [] [])] 3)
private def d762_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d762_tl_ok : checkDesubChildren certSigmaS10Tbl h761_st A0 0 T 9 d762_tl = true := rfl
private def d763 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d763_ok : checkDesubTree certSigmaS10Tbl h761_st (A0.setS 0 8) d763 = true := rfl
private def d762_l8 : List DesubTree := d763 :: d762_tl
private theorem d762_l8_ok : checkDesubChildren certSigmaS10Tbl h761_st A0 0 T 8 d762_l8 = true := checkDesubChildren_cons_of d763_ok d762_tl_ok
private def d764 : DesubTree := (DL 6)
private theorem d764_ok : checkDesubTree certSigmaS10Tbl h761_st (A0.setS 0 7) d764 = true := rfl
private def d762_l7 : List DesubTree := d764 :: d762_l8
private theorem d762_l7_ok : checkDesubChildren certSigmaS10Tbl h761_st A0 0 T 7 d762_l7 = true := checkDesubChildren_cons_of d764_ok d762_l8_ok
private def d765 : DesubTree := (DL 6)
private theorem d765_ok : checkDesubTree certSigmaS10Tbl h761_st (A0.setS 0 6) d765 = true := rfl
private def d762_l6 : List DesubTree := d765 :: d762_l7
private theorem d762_l6_ok : checkDesubChildren certSigmaS10Tbl h761_st A0 0 T 6 d762_l6 = true := checkDesubChildren_cons_of d765_ok d762_l7_ok
private def d766 : DesubTree := (DL 6)
private theorem d766_ok : checkDesubTree certSigmaS10Tbl h761_st (A0.setS 0 5) d766 = true := rfl
private def d762_l5 : List DesubTree := d766 :: d762_l6
private theorem d762_l5_ok : checkDesubChildren certSigmaS10Tbl h761_st A0 0 T 5 d762_l5 = true := checkDesubChildren_cons_of d766_ok d762_l6_ok
private def d767 : DesubTree := (DL 6)
private theorem d767_ok : checkDesubTree certSigmaS10Tbl h761_st (A0.setS 0 4) d767 = true := rfl
private def d762_l4 : List DesubTree := d767 :: d762_l5
private theorem d762_l4_ok : checkDesubChildren certSigmaS10Tbl h761_st A0 0 T 4 d762_l4 = true := checkDesubChildren_cons_of d767_ok d762_l5_ok
private def d768 : DesubTree := (DL 6)
private theorem d768_ok : checkDesubTree certSigmaS10Tbl h761_st (A0.setS 0 3) d768 = true := rfl
private def d762_l3 : List DesubTree := d768 :: d762_l4
private theorem d762_l3_ok : checkDesubChildren certSigmaS10Tbl h761_st A0 0 T 3 d762_l3 = true := checkDesubChildren_cons_of d768_ok d762_l4_ok
private def d769 : DesubTree := (DL 6)
private theorem d769_ok : checkDesubTree certSigmaS10Tbl h761_st (A0.setS 0 2) d769 = true := rfl
private def d762_l2 : List DesubTree := d769 :: d762_l3
private theorem d762_l2_ok : checkDesubChildren certSigmaS10Tbl h761_st A0 0 T 2 d762_l2 = true := checkDesubChildren_cons_of d769_ok d762_l3_ok
private def d770 : DesubTree := (DL 6)
private theorem d770_ok : checkDesubTree certSigmaS10Tbl h761_st (A0.setS 0 1) d770 = true := rfl
private def d762_l1 : List DesubTree := d770 :: d762_l2
private theorem d762_l1_ok : checkDesubChildren certSigmaS10Tbl h761_st A0 0 T 1 d762_l1 = true := checkDesubChildren_cons_of d770_ok d762_l2_ok
private def d771 : DesubTree := (DL 6)
private theorem d771_ok : checkDesubTree certSigmaS10Tbl h761_st (A0.setS 0 0) d771 = true := rfl
private def d762_l0 : List DesubTree := d771 :: d762_l1
private theorem d762_l0_ok : checkDesubChildren certSigmaS10Tbl h761_st A0 0 T 0 d762_l0 = true := checkDesubChildren_cons_of d771_ok d762_l1_ok
private def d762 : DesubTree := BS 0 d762_l0
private theorem d762_ok : checkDesubTree certSigmaS10Tbl h761_st A0 d762 = true := checkDesubTree_branchS_of rfl d762_l0_ok
private def h761 : HereWit := HD d762
private theorem h761_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,T,T,F,F] h761 = true := checkHereWit_deadDesub_of (st' := h761_st) rfl d762_ok
private def t772 : ShortTree := PF
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F,F,F] t772 = true := rfl
private def h774_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [3] [] [T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,T,T,F,F,T]] [] [])] 3)
private def d775_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6)]
private theorem d775_tl_ok : checkDesubChildren certSigmaS10Tbl h774_st A0 0 T 6 d775_tl = true := rfl
private def d776 : DesubTree := (DL 6)
private theorem d776_ok : checkDesubTree certSigmaS10Tbl h774_st (A0.setS 0 5) d776 = true := rfl
private def d775_l5 : List DesubTree := d776 :: d775_tl
private theorem d775_l5_ok : checkDesubChildren certSigmaS10Tbl h774_st A0 0 T 5 d775_l5 = true := checkDesubChildren_cons_of d776_ok d775_tl_ok
private def d777 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d777_ok : checkDesubTree certSigmaS10Tbl h774_st (A0.setS 0 4) d777 = true := rfl
private def d775_l4 : List DesubTree := d777 :: d775_l5
private theorem d775_l4_ok : checkDesubChildren certSigmaS10Tbl h774_st A0 0 T 4 d775_l4 = true := checkDesubChildren_cons_of d777_ok d775_l5_ok
private def d778 : DesubTree := (DL 6)
private theorem d778_ok : checkDesubTree certSigmaS10Tbl h774_st (A0.setS 0 3) d778 = true := rfl
private def d775_l3 : List DesubTree := d778 :: d775_l4
private theorem d775_l3_ok : checkDesubChildren certSigmaS10Tbl h774_st A0 0 T 3 d775_l3 = true := checkDesubChildren_cons_of d778_ok d775_l4_ok
private def d779 : DesubTree := (DL 6)
private theorem d779_ok : checkDesubTree certSigmaS10Tbl h774_st (A0.setS 0 2) d779 = true := rfl
private def d775_l2 : List DesubTree := d779 :: d775_l3
private theorem d775_l2_ok : checkDesubChildren certSigmaS10Tbl h774_st A0 0 T 2 d775_l2 = true := checkDesubChildren_cons_of d779_ok d775_l3_ok
private def d780 : DesubTree := (DL 6)
private theorem d780_ok : checkDesubTree certSigmaS10Tbl h774_st (A0.setS 0 1) d780 = true := rfl
private def d775_l1 : List DesubTree := d780 :: d775_l2
private theorem d775_l1_ok : checkDesubChildren certSigmaS10Tbl h774_st A0 0 T 1 d775_l1 = true := checkDesubChildren_cons_of d780_ok d775_l2_ok
private def d781 : DesubTree := (DL 6)
private theorem d781_ok : checkDesubTree certSigmaS10Tbl h774_st (A0.setS 0 0) d781 = true := rfl
private def d775_l0 : List DesubTree := d781 :: d775_l1
private theorem d775_l0_ok : checkDesubChildren certSigmaS10Tbl h774_st A0 0 T 0 d775_l0 = true := checkDesubChildren_cons_of d781_ok d775_l1_ok
private def d775 : DesubTree := BS 0 d775_l0
private theorem d775_ok : checkDesubTree certSigmaS10Tbl h774_st A0 d775 = true := checkDesubTree_branchS_of rfl d775_l0_ok
private def h774 : HereWit := HD d775
private theorem h774_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,T,T,F,F,T] h774 = true := checkHereWit_deadDesub_of (st' := h774_st) rfl d775_ok
private def h783 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h783_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,T,T,F,F,T,F] h783 = true := rfl
private def t784 : ShortTree := PF
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F,F,T,F,F] t784 = true := rfl
private def t785 : ShortTree := (SL (HS (SW 516 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F,F,T,F,T] t785 = true := rfl
private def t782 : ShortTree := SN (some h783) t784 t785
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F,F,T,F] t782 = true := checkShortTree_node_of h783_ok t784_ok t785_ok
private def h787_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [3] [] [T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,T,T,F,F,T,T]] [] [])] 3)
private def d788_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d788_tl_ok : checkDesubChildren certSigmaS10Tbl h787_st A0 0 T 2 d788_tl = true := rfl
private def d789 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1)])
private theorem d789_ok : checkDesubTree certSigmaS10Tbl h787_st (A0.setS 0 1) d789 = true := rfl
private def d788_l1 : List DesubTree := d789 :: d788_tl
private theorem d788_l1_ok : checkDesubChildren certSigmaS10Tbl h787_st A0 0 T 1 d788_l1 = true := checkDesubChildren_cons_of d789_ok d788_tl_ok
private def d790 : DesubTree := (DL 6)
private theorem d790_ok : checkDesubTree certSigmaS10Tbl h787_st (A0.setS 0 0) d790 = true := rfl
private def d788_l0 : List DesubTree := d790 :: d788_l1
private theorem d788_l0_ok : checkDesubChildren certSigmaS10Tbl h787_st A0 0 T 0 d788_l0 = true := checkDesubChildren_cons_of d790_ok d788_l1_ok
private def d788 : DesubTree := BS 0 d788_l0
private theorem d788_ok : checkDesubTree certSigmaS10Tbl h787_st A0 d788 = true := checkDesubTree_branchS_of rfl d788_l0_ok
private def h787 : HereWit := HD d788
private theorem h787_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,T,T,F,F,T,T] h787 = true := checkHereWit_deadDesub_of (st' := h787_st) rfl d788_ok
private def h792_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F]),(SF [3] [] [T,F,F,T,F,T,T,F,F,T,T,F] [T,F,F,T,F,T,T,F,F,T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] [])] 3)
private def d793_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d793_tl_ok : checkDesubChildren certSigmaS10Tbl h792_st A0 0 T 3 d793_tl = true := rfl
private def d794 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1)])
private theorem d794_ok : checkDesubTree certSigmaS10Tbl h792_st (A0.setS 0 2) d794 = true := rfl
private def d793_l2 : List DesubTree := d794 :: d793_tl
private theorem d793_l2_ok : checkDesubChildren certSigmaS10Tbl h792_st A0 0 T 2 d793_l2 = true := checkDesubChildren_cons_of d794_ok d793_tl_ok
private def d795 : DesubTree := (DL 6)
private theorem d795_ok : checkDesubTree certSigmaS10Tbl h792_st (A0.setS 0 1) d795 = true := rfl
private def d793_l1 : List DesubTree := d795 :: d793_l2
private theorem d793_l1_ok : checkDesubChildren certSigmaS10Tbl h792_st A0 0 T 1 d793_l1 = true := checkDesubChildren_cons_of d795_ok d793_l2_ok
private def d796 : DesubTree := (DL 6)
private theorem d796_ok : checkDesubTree certSigmaS10Tbl h792_st (A0.setS 0 0) d796 = true := rfl
private def d793_l0 : List DesubTree := d796 :: d793_l1
private theorem d793_l0_ok : checkDesubChildren certSigmaS10Tbl h792_st A0 0 T 0 d793_l0 = true := checkDesubChildren_cons_of d796_ok d793_l1_ok
private def d793 : DesubTree := BS 0 d793_l0
private theorem d793_ok : checkDesubTree certSigmaS10Tbl h792_st A0 d793 = true := checkDesubTree_branchS_of rfl d793_l0_ok
private def h792 : HereWit := HD d793
private theorem h792_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,F,T,T,F,F,T,T,F] h792 = true := checkHereWit_deadDesub_of (st' := h792_st) rfl d793_ok
private def t791 : ShortTree := SL h792
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F,F,T,T,F] t791 = true := checkShortTree_leaf_of rfl h792_ok
private def t797 : ShortTree := PF
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F,F,T,T,T] t797 = true := rfl
private def t786 : ShortTree := SN (some h787) t791 t797
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F,F,T,T] t786 = true := checkShortTree_node_of h787_ok t791_ok t797_ok
private def t773 : ShortTree := SN (some h774) t782 t786
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F,F,T] t773 = true := checkShortTree_node_of h774_ok t782_ok t786_ok
private def t760 : ShortTree := SN (some h761) t772 t773
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F,F] t760 = true := checkShortTree_node_of h761_ok t772_ok t773_ok
private def t798 : ShortTree := PF
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F,T] t798 = true := rfl
private def t751 : ShortTree := SN (some h752) t760 t798
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,F] t751 = true := checkShortTree_node_of h752_ok t760_ok t798_ok
private def t799 : ShortTree := PF
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T,T] t799 = true := rfl
private def t747 : ShortTree := SN (some h748) t751 t799
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T,T] t747 = true := checkShortTree_node_of h748_ok t751_ok t799_ok
private def t744 : ShortTree := SN (some h745) t746 t747
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F,T] t744 = true := checkShortTree_node_of h745_ok t746_ok t747_ok
private def t649 : ShortTree := SN (some h650) t658 t744
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,F] t649 = true := checkShortTree_node_of h650_ok t658_ok t744_ok
private def h801_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,T] [T,F,F,T,T]),(SF [3] [] [T,F,F,T,T] [T,F,F,T,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,T]] [] [])] 3)
private def d802_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d802_tl_ok : checkDesubChildren certSigmaS10Tbl h801_st A0 0 T 2 d802_tl = true := rfl
private def d803 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1)])
private theorem d803_ok : checkDesubTree certSigmaS10Tbl h801_st (A0.setS 0 1) d803 = true := rfl
private def d802_l1 : List DesubTree := d803 :: d802_tl
private theorem d802_l1_ok : checkDesubChildren certSigmaS10Tbl h801_st A0 0 T 1 d802_l1 = true := checkDesubChildren_cons_of d803_ok d802_tl_ok
private def d804 : DesubTree := (DL 6)
private theorem d804_ok : checkDesubTree certSigmaS10Tbl h801_st (A0.setS 0 0) d804 = true := rfl
private def d802_l0 : List DesubTree := d804 :: d802_l1
private theorem d802_l0_ok : checkDesubChildren certSigmaS10Tbl h801_st A0 0 T 0 d802_l0 = true := checkDesubChildren_cons_of d804_ok d802_l1_ok
private def d802 : DesubTree := BS 0 d802_l0
private theorem d802_ok : checkDesubTree certSigmaS10Tbl h801_st A0 d802 = true := checkDesubTree_branchS_of rfl d802_l0_ok
private def h801 : HereWit := HD d802
private theorem h801_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,T] h801 = true := checkHereWit_deadDesub_of (st' := h801_st) rfl d802_ok
private def h806_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,T,F] [T,F,F,T,T,F]),(SF [3] [] [T,F,F,T,T,F] [T,F,F,T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,T,F]] [] [])] 3)
private def d807_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d807_tl_ok : checkDesubChildren certSigmaS10Tbl h806_st A0 0 T 3 d807_tl = true := rfl
private def d808 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1)])
private theorem d808_ok : checkDesubTree certSigmaS10Tbl h806_st (A0.setS 0 2) d808 = true := rfl
private def d807_l2 : List DesubTree := d808 :: d807_tl
private theorem d807_l2_ok : checkDesubChildren certSigmaS10Tbl h806_st A0 0 T 2 d807_l2 = true := checkDesubChildren_cons_of d808_ok d807_tl_ok
private def d809 : DesubTree := (DL 6)
private theorem d809_ok : checkDesubTree certSigmaS10Tbl h806_st (A0.setS 0 1) d809 = true := rfl
private def d807_l1 : List DesubTree := d809 :: d807_l2
private theorem d807_l1_ok : checkDesubChildren certSigmaS10Tbl h806_st A0 0 T 1 d807_l1 = true := checkDesubChildren_cons_of d809_ok d807_l2_ok
private def d810 : DesubTree := (DL 6)
private theorem d810_ok : checkDesubTree certSigmaS10Tbl h806_st (A0.setS 0 0) d810 = true := rfl
private def d807_l0 : List DesubTree := d810 :: d807_l1
private theorem d807_l0_ok : checkDesubChildren certSigmaS10Tbl h806_st A0 0 T 0 d807_l0 = true := checkDesubChildren_cons_of d810_ok d807_l1_ok
private def d807 : DesubTree := BS 0 d807_l0
private theorem d807_ok : checkDesubTree certSigmaS10Tbl h806_st A0 d807 = true := checkDesubTree_branchS_of rfl d807_l0_ok
private def h806 : HereWit := HD d807
private theorem h806_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,T,F] h806 = true := checkHereWit_deadDesub_of (st' := h806_st) rfl d807_ok
private def h812 : HereWit := (HS (SW 517 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h812_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,T,F,F] h812 = true := rfl
private def t813 : ShortTree := PF
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F,F] t813 = true := rfl
private def h815_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [3] [] [T,F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,T,F,F,T]] [] [])] 3)
private def d816_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d816_tl_ok : checkDesubChildren certSigmaS10Tbl h815_st A0 0 T 1 d816_tl = true := rfl
private def d817 : DesubTree := (BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d817_ok : checkDesubTree certSigmaS10Tbl h815_st (A0.setS 0 0) d817 = true := rfl
private def d816_l0 : List DesubTree := d817 :: d816_tl
private theorem d816_l0_ok : checkDesubChildren certSigmaS10Tbl h815_st A0 0 T 0 d816_l0 = true := checkDesubChildren_cons_of d817_ok d816_tl_ok
private def d816 : DesubTree := BS 0 d816_l0
private theorem d816_ok : checkDesubTree certSigmaS10Tbl h815_st A0 d816 = true := checkDesubTree_branchS_of rfl d816_l0_ok
private def h815 : HereWit := HD d816
private theorem h815_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,T,F,F,T] h815 = true := checkHereWit_deadDesub_of (st' := h815_st) rfl d816_ok
private def h819_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F]),(SF [3] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,T,F,F,T,F]] [] [])] 3)
private def d820_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d820_tl_ok : checkDesubChildren certSigmaS10Tbl h819_st A0 0 T 4 d820_tl = true := rfl
private def d821 : DesubTree := (BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d821_ok : checkDesubTree certSigmaS10Tbl h819_st (A0.setS 0 3) d821 = true := rfl
private def d820_l3 : List DesubTree := d821 :: d820_tl
private theorem d820_l3_ok : checkDesubChildren certSigmaS10Tbl h819_st A0 0 T 3 d820_l3 = true := checkDesubChildren_cons_of d821_ok d820_tl_ok
private def d822 : DesubTree := (DL 6)
private theorem d822_ok : checkDesubTree certSigmaS10Tbl h819_st (A0.setS 0 2) d822 = true := rfl
private def d820_l2 : List DesubTree := d822 :: d820_l3
private theorem d820_l2_ok : checkDesubChildren certSigmaS10Tbl h819_st A0 0 T 2 d820_l2 = true := checkDesubChildren_cons_of d822_ok d820_l3_ok
private def d823 : DesubTree := (DL 6)
private theorem d823_ok : checkDesubTree certSigmaS10Tbl h819_st (A0.setS 0 1) d823 = true := rfl
private def d820_l1 : List DesubTree := d823 :: d820_l2
private theorem d820_l1_ok : checkDesubChildren certSigmaS10Tbl h819_st A0 0 T 1 d820_l1 = true := checkDesubChildren_cons_of d823_ok d820_l2_ok
private def d824 : DesubTree := (DL 6)
private theorem d824_ok : checkDesubTree certSigmaS10Tbl h819_st (A0.setS 0 0) d824 = true := rfl
private def d820_l0 : List DesubTree := d824 :: d820_l1
private theorem d820_l0_ok : checkDesubChildren certSigmaS10Tbl h819_st A0 0 T 0 d820_l0 = true := checkDesubChildren_cons_of d824_ok d820_l1_ok
private def d820 : DesubTree := BS 0 d820_l0
private theorem d820_ok : checkDesubTree certSigmaS10Tbl h819_st A0 d820 = true := checkDesubTree_branchS_of rfl d820_l0_ok
private def h819 : HereWit := HD d820
private theorem h819_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,T,F,F,T,F] h819 = true := checkHereWit_deadDesub_of (st' := h819_st) rfl d820_ok
private def h826_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F]),(SF [3] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,T,F,F,T,F,F]] [] [])] 3)
private def d827_tl : List DesubTree := [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d827_tl_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 T 9 d827_tl = true := rfl
private def d828 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d828_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setS 0 8) d828 = true := rfl
private def d827_l8 : List DesubTree := d828 :: d827_tl
private theorem d827_l8_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 T 8 d827_l8 = true := checkDesubChildren_cons_of d828_ok d827_tl_ok
private def d829 : DesubTree := (DL 6)
private theorem d829_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setS 0 7) d829 = true := rfl
private def d827_l7 : List DesubTree := d829 :: d827_l8
private theorem d827_l7_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 T 7 d827_l7 = true := checkDesubChildren_cons_of d829_ok d827_l8_ok
private def d830 : DesubTree := (DL 6)
private theorem d830_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setS 0 6) d830 = true := rfl
private def d827_l6 : List DesubTree := d830 :: d827_l7
private theorem d827_l6_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 T 6 d827_l6 = true := checkDesubChildren_cons_of d830_ok d827_l7_ok
private def d831 : DesubTree := (DL 6)
private theorem d831_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setS 0 5) d831 = true := rfl
private def d827_l5 : List DesubTree := d831 :: d827_l6
private theorem d827_l5_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 T 5 d827_l5 = true := checkDesubChildren_cons_of d831_ok d827_l6_ok
private def d832 : DesubTree := (DL 6)
private theorem d832_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setS 0 4) d832 = true := rfl
private def d827_l4 : List DesubTree := d832 :: d827_l5
private theorem d827_l4_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 T 4 d827_l4 = true := checkDesubChildren_cons_of d832_ok d827_l5_ok
private def d833 : DesubTree := (DL 6)
private theorem d833_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setS 0 3) d833 = true := rfl
private def d827_l3 : List DesubTree := d833 :: d827_l4
private theorem d827_l3_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 T 3 d827_l3 = true := checkDesubChildren_cons_of d833_ok d827_l4_ok
private def d834 : DesubTree := (DL 6)
private theorem d834_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setS 0 2) d834 = true := rfl
private def d827_l2 : List DesubTree := d834 :: d827_l3
private theorem d827_l2_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 T 2 d827_l2 = true := checkDesubChildren_cons_of d834_ok d827_l3_ok
private def d835 : DesubTree := (DL 6)
private theorem d835_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setS 0 1) d835 = true := rfl
private def d827_l1 : List DesubTree := d835 :: d827_l2
private theorem d827_l1_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 T 1 d827_l1 = true := checkDesubChildren_cons_of d835_ok d827_l2_ok
private def d836 : DesubTree := (DL 6)
private theorem d836_ok : checkDesubTree certSigmaS10Tbl h826_st (A0.setS 0 0) d836 = true := rfl
private def d827_l0 : List DesubTree := d836 :: d827_l1
private theorem d827_l0_ok : checkDesubChildren certSigmaS10Tbl h826_st A0 0 T 0 d827_l0 = true := checkDesubChildren_cons_of d836_ok d827_l1_ok
private def d827 : DesubTree := BS 0 d827_l0
private theorem d827_ok : checkDesubTree certSigmaS10Tbl h826_st A0 d827 = true := checkDesubTree_branchS_of rfl d827_l0_ok
private def h826 : HereWit := HD d827
private theorem h826_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,T,F,F,T,F,F] h826 = true := checkHereWit_deadDesub_of (st' := h826_st) rfl d827_ok
private def t837 : ShortTree := PF
private theorem t837_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F,T,F,F,F] t837 = true := rfl
private def h839_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [3] [] [T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,T,F,F,T,F,F,T]] [] [])] 3)
private def d840_tl : List DesubTree := [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6)]
private theorem d840_tl_ok : checkDesubChildren certSigmaS10Tbl h839_st A0 0 T 5 d840_tl = true := rfl
private def d841 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d841_ok : checkDesubTree certSigmaS10Tbl h839_st (A0.setS 0 4) d841 = true := rfl
private def d840_l4 : List DesubTree := d841 :: d840_tl
private theorem d840_l4_ok : checkDesubChildren certSigmaS10Tbl h839_st A0 0 T 4 d840_l4 = true := checkDesubChildren_cons_of d841_ok d840_tl_ok
private def d842 : DesubTree := (DL 6)
private theorem d842_ok : checkDesubTree certSigmaS10Tbl h839_st (A0.setS 0 3) d842 = true := rfl
private def d840_l3 : List DesubTree := d842 :: d840_l4
private theorem d840_l3_ok : checkDesubChildren certSigmaS10Tbl h839_st A0 0 T 3 d840_l3 = true := checkDesubChildren_cons_of d842_ok d840_l4_ok
private def d843 : DesubTree := (DL 6)
private theorem d843_ok : checkDesubTree certSigmaS10Tbl h839_st (A0.setS 0 2) d843 = true := rfl
private def d840_l2 : List DesubTree := d843 :: d840_l3
private theorem d840_l2_ok : checkDesubChildren certSigmaS10Tbl h839_st A0 0 T 2 d840_l2 = true := checkDesubChildren_cons_of d843_ok d840_l3_ok
private def d844 : DesubTree := (DL 6)
private theorem d844_ok : checkDesubTree certSigmaS10Tbl h839_st (A0.setS 0 1) d844 = true := rfl
private def d840_l1 : List DesubTree := d844 :: d840_l2
private theorem d840_l1_ok : checkDesubChildren certSigmaS10Tbl h839_st A0 0 T 1 d840_l1 = true := checkDesubChildren_cons_of d844_ok d840_l2_ok
private def d845 : DesubTree := (DL 6)
private theorem d845_ok : checkDesubTree certSigmaS10Tbl h839_st (A0.setS 0 0) d845 = true := rfl
private def d840_l0 : List DesubTree := d845 :: d840_l1
private theorem d840_l0_ok : checkDesubChildren certSigmaS10Tbl h839_st A0 0 T 0 d840_l0 = true := checkDesubChildren_cons_of d845_ok d840_l1_ok
private def d840 : DesubTree := BS 0 d840_l0
private theorem d840_ok : checkDesubTree certSigmaS10Tbl h839_st A0 d840 = true := checkDesubTree_branchS_of rfl d840_l0_ok
private def h839 : HereWit := HD d840
private theorem h839_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,T,F,F,T,F,F,T] h839 = true := checkHereWit_deadDesub_of (st' := h839_st) rfl d840_ok
private def h847_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [3] [] [T,F,F,T,T,F,F,T,F,F,T,F] [T,F,F,T,T,F,F,T,F,F,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] [])] 3)
private def d848_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]
private theorem d848_tl_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 T 6 d848_tl = true := rfl
private def d849 : DesubTree := (DL 6)
private theorem d849_ok : checkDesubTree certSigmaS10Tbl h847_st (A0.setS 0 5) d849 = true := rfl
private def d848_l5 : List DesubTree := d849 :: d848_tl
private theorem d848_l5_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 T 5 d848_l5 = true := checkDesubChildren_cons_of d849_ok d848_tl_ok
private def d850 : DesubTree := (DL 6)
private theorem d850_ok : checkDesubTree certSigmaS10Tbl h847_st (A0.setS 0 4) d850 = true := rfl
private def d848_l4 : List DesubTree := d850 :: d848_l5
private theorem d848_l4_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 T 4 d848_l4 = true := checkDesubChildren_cons_of d850_ok d848_l5_ok
private def d851 : DesubTree := (DL 6)
private theorem d851_ok : checkDesubTree certSigmaS10Tbl h847_st (A0.setS 0 3) d851 = true := rfl
private def d848_l3 : List DesubTree := d851 :: d848_l4
private theorem d848_l3_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 T 3 d848_l3 = true := checkDesubChildren_cons_of d851_ok d848_l4_ok
private def d852 : DesubTree := (DL 6)
private theorem d852_ok : checkDesubTree certSigmaS10Tbl h847_st (A0.setS 0 2) d852 = true := rfl
private def d848_l2 : List DesubTree := d852 :: d848_l3
private theorem d848_l2_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 T 2 d848_l2 = true := checkDesubChildren_cons_of d852_ok d848_l3_ok
private def d853 : DesubTree := (DL 6)
private theorem d853_ok : checkDesubTree certSigmaS10Tbl h847_st (A0.setS 0 1) d853 = true := rfl
private def d848_l1 : List DesubTree := d853 :: d848_l2
private theorem d848_l1_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 T 1 d848_l1 = true := checkDesubChildren_cons_of d853_ok d848_l2_ok
private def d854 : DesubTree := (DL 6)
private theorem d854_ok : checkDesubTree certSigmaS10Tbl h847_st (A0.setS 0 0) d854 = true := rfl
private def d848_l0 : List DesubTree := d854 :: d848_l1
private theorem d848_l0_ok : checkDesubChildren certSigmaS10Tbl h847_st A0 0 T 0 d848_l0 = true := checkDesubChildren_cons_of d854_ok d848_l1_ok
private def d848 : DesubTree := BS 0 d848_l0
private theorem d848_ok : checkDesubTree certSigmaS10Tbl h847_st A0 d848 = true := checkDesubTree_branchS_of rfl d848_l0_ok
private def h847 : HereWit := HD d848
private theorem h847_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,F,T,T,F,F,T,F,F,T,F] h847 = true := checkHereWit_deadDesub_of (st' := h847_st) rfl d848_ok
private def t846 : ShortTree := SL h847
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F,T,F,F,T,F] t846 = true := checkShortTree_leaf_of rfl h847_ok
private def t855 : ShortTree := (SL (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t855_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F,T,F,F,T,T] t855 = true := rfl
private def t838 : ShortTree := SN (some h839) t846 t855
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F,T,F,F,T] t838 = true := checkShortTree_node_of h839_ok t846_ok t855_ok
private def t825 : ShortTree := SN (some h826) t837 t838
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F,T,F,F] t825 = true := checkShortTree_node_of h826_ok t837_ok t838_ok
private def t856 : ShortTree := PF
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F,T,F,T] t856 = true := rfl
private def t818 : ShortTree := SN (some h819) t825 t856
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F,T,F] t818 = true := checkShortTree_node_of h819_ok t825_ok t856_ok
private def t857 : ShortTree := PF
private theorem t857_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F,T,T] t857 = true := rfl
private def t814 : ShortTree := SN (some h815) t818 t857
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F,T] t814 = true := checkShortTree_node_of h815_ok t818_ok t857_ok
private def t811 : ShortTree := SN (some h812) t813 t814
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,F] t811 = true := checkShortTree_node_of h812_ok t813_ok t814_ok
private def t858 : ShortTree := PF
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F,T] t858 = true := rfl
private def t805 : ShortTree := SN (some h806) t811 t858
private theorem t805_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,F] t805 = true := checkShortTree_node_of h806_ok t811_ok t858_ok
private def t859 : ShortTree := PF
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T,T] t859 = true := rfl
private def t800 : ShortTree := SN (some h801) t805 t859
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T,T] t800 = true := checkShortTree_node_of h801_ok t805_ok t859_ok
private def t640 : ShortTree := SN (some h641) t649 t800
private theorem t640_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F,T] t640 = true := checkShortTree_node_of h641_ok t649_ok t800_ok
private def t623 : ShortTree := SN (some h624) t639 t640
private theorem t623_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,F] t623 = true := checkShortTree_node_of h624_ok t639_ok t640_ok
private def h861_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,T] [T,F,T]),(SF [3] [] [T,F,T] [T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,T]] [] [])] 3)
private def d862_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d862_tl_ok : checkDesubChildren certSigmaS10Tbl h861_st A0 0 T 7 d862_tl = true := rfl
private def d863_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d863_tl_ok : checkDesubChildren certSigmaS10Tbl h861_st (A0.setS 0 6) 1 F 4 d863_tl = true := rfl
private def d864 : DesubTree := (DG 0 1)
private theorem d864_ok : checkDesubTree certSigmaS10Tbl h861_st ((A0.setS 0 6).setP 1 3) d864 = true := rfl
private def d863_l3 : List DesubTree := d864 :: d863_tl
private theorem d863_l3_ok : checkDesubChildren certSigmaS10Tbl h861_st (A0.setS 0 6) 1 F 3 d863_l3 = true := checkDesubChildren_cons_of d864_ok d863_tl_ok
private def d865 : DesubTree := (DG 0 1)
private theorem d865_ok : checkDesubTree certSigmaS10Tbl h861_st ((A0.setS 0 6).setP 1 2) d865 = true := rfl
private def d863_l2 : List DesubTree := d865 :: d863_l3
private theorem d863_l2_ok : checkDesubChildren certSigmaS10Tbl h861_st (A0.setS 0 6) 1 F 2 d863_l2 = true := checkDesubChildren_cons_of d865_ok d863_l3_ok
private def d866 : DesubTree := (DG 0 1)
private theorem d866_ok : checkDesubTree certSigmaS10Tbl h861_st ((A0.setS 0 6).setP 1 1) d866 = true := rfl
private def d863_l1 : List DesubTree := d866 :: d863_l2
private theorem d863_l1_ok : checkDesubChildren certSigmaS10Tbl h861_st (A0.setS 0 6) 1 F 1 d863_l1 = true := checkDesubChildren_cons_of d866_ok d863_l2_ok
private def d867 : DesubTree := (DG 0 1)
private theorem d867_ok : checkDesubTree certSigmaS10Tbl h861_st ((A0.setS 0 6).setP 1 0) d867 = true := rfl
private def d863_l0 : List DesubTree := d867 :: d863_l1
private theorem d863_l0_ok : checkDesubChildren certSigmaS10Tbl h861_st (A0.setS 0 6) 1 F 0 d863_l0 = true := checkDesubChildren_cons_of d867_ok d863_l1_ok
private def d863 : DesubTree := BP 1 d863_l0
private theorem d863_ok : checkDesubTree certSigmaS10Tbl h861_st (A0.setS 0 6) d863 = true := checkDesubTree_branchP_of rfl d863_l0_ok
private def d862_l6 : List DesubTree := d863 :: d862_tl
private theorem d862_l6_ok : checkDesubChildren certSigmaS10Tbl h861_st A0 0 T 6 d862_l6 = true := checkDesubChildren_cons_of d863_ok d862_tl_ok
private def d868 : DesubTree := (DL 6)
private theorem d868_ok : checkDesubTree certSigmaS10Tbl h861_st (A0.setS 0 5) d868 = true := rfl
private def d862_l5 : List DesubTree := d868 :: d862_l6
private theorem d862_l5_ok : checkDesubChildren certSigmaS10Tbl h861_st A0 0 T 5 d862_l5 = true := checkDesubChildren_cons_of d868_ok d862_l6_ok
private def d869 : DesubTree := (DL 6)
private theorem d869_ok : checkDesubTree certSigmaS10Tbl h861_st (A0.setS 0 4) d869 = true := rfl
private def d862_l4 : List DesubTree := d869 :: d862_l5
private theorem d862_l4_ok : checkDesubChildren certSigmaS10Tbl h861_st A0 0 T 4 d862_l4 = true := checkDesubChildren_cons_of d869_ok d862_l5_ok
private def d870 : DesubTree := (DL 6)
private theorem d870_ok : checkDesubTree certSigmaS10Tbl h861_st (A0.setS 0 3) d870 = true := rfl
private def d862_l3 : List DesubTree := d870 :: d862_l4
private theorem d862_l3_ok : checkDesubChildren certSigmaS10Tbl h861_st A0 0 T 3 d862_l3 = true := checkDesubChildren_cons_of d870_ok d862_l4_ok
private def d871 : DesubTree := (DL 6)
private theorem d871_ok : checkDesubTree certSigmaS10Tbl h861_st (A0.setS 0 2) d871 = true := rfl
private def d862_l2 : List DesubTree := d871 :: d862_l3
private theorem d862_l2_ok : checkDesubChildren certSigmaS10Tbl h861_st A0 0 T 2 d862_l2 = true := checkDesubChildren_cons_of d871_ok d862_l3_ok
private def d872 : DesubTree := (DL 6)
private theorem d872_ok : checkDesubTree certSigmaS10Tbl h861_st (A0.setS 0 1) d872 = true := rfl
private def d862_l1 : List DesubTree := d872 :: d862_l2
private theorem d862_l1_ok : checkDesubChildren certSigmaS10Tbl h861_st A0 0 T 1 d862_l1 = true := checkDesubChildren_cons_of d872_ok d862_l2_ok
private def d873 : DesubTree := (DL 6)
private theorem d873_ok : checkDesubTree certSigmaS10Tbl h861_st (A0.setS 0 0) d873 = true := rfl
private def d862_l0 : List DesubTree := d873 :: d862_l1
private theorem d862_l0_ok : checkDesubChildren certSigmaS10Tbl h861_st A0 0 T 0 d862_l0 = true := checkDesubChildren_cons_of d873_ok d862_l1_ok
private def d862 : DesubTree := BS 0 d862_l0
private theorem d862_ok : checkDesubTree certSigmaS10Tbl h861_st A0 d862 = true := checkDesubTree_branchS_of rfl d862_l0_ok
private def h861 : HereWit := HD d862
private theorem h861_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T] h861 = true := checkHereWit_deadDesub_of (st' := h861_st) rfl d862_ok
private def t874 : ShortTree := PF
private theorem t874_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,F] t874 = true := rfl
private def h876 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h876_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T] h876 = true := rfl
private def h878_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [3] [] [T,F,T,T,F] [T,F,T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,T,T,F]] [] [])] 3)
private def d879_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d879_tl_ok : checkDesubChildren certSigmaS10Tbl h878_st A0 0 F 3 d879_tl = true := rfl
private def d880_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d880_tl_ok : checkDesubChildren certSigmaS10Tbl h878_st (A0.setP 0 2) 1 T 9 d880_tl = true := rfl
private def d881 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d881_ok : checkDesubTree certSigmaS10Tbl h878_st ((A0.setP 0 2).setS 1 8) d881 = true := rfl
private def d880_l8 : List DesubTree := d881 :: d880_tl
private theorem d880_l8_ok : checkDesubChildren certSigmaS10Tbl h878_st (A0.setP 0 2) 1 T 8 d880_l8 = true := checkDesubChildren_cons_of d881_ok d880_tl_ok
private def d882 : DesubTree := (DG 0 0)
private theorem d882_ok : checkDesubTree certSigmaS10Tbl h878_st ((A0.setP 0 2).setS 1 7) d882 = true := rfl
private def d880_l7 : List DesubTree := d882 :: d880_l8
private theorem d880_l7_ok : checkDesubChildren certSigmaS10Tbl h878_st (A0.setP 0 2) 1 T 7 d880_l7 = true := checkDesubChildren_cons_of d882_ok d880_l8_ok
private def d883 : DesubTree := (DG 0 0)
private theorem d883_ok : checkDesubTree certSigmaS10Tbl h878_st ((A0.setP 0 2).setS 1 6) d883 = true := rfl
private def d880_l6 : List DesubTree := d883 :: d880_l7
private theorem d880_l6_ok : checkDesubChildren certSigmaS10Tbl h878_st (A0.setP 0 2) 1 T 6 d880_l6 = true := checkDesubChildren_cons_of d883_ok d880_l7_ok
private def d884 : DesubTree := (DG 0 0)
private theorem d884_ok : checkDesubTree certSigmaS10Tbl h878_st ((A0.setP 0 2).setS 1 5) d884 = true := rfl
private def d880_l5 : List DesubTree := d884 :: d880_l6
private theorem d880_l5_ok : checkDesubChildren certSigmaS10Tbl h878_st (A0.setP 0 2) 1 T 5 d880_l5 = true := checkDesubChildren_cons_of d884_ok d880_l6_ok
private def d885 : DesubTree := (DG 0 0)
private theorem d885_ok : checkDesubTree certSigmaS10Tbl h878_st ((A0.setP 0 2).setS 1 4) d885 = true := rfl
private def d880_l4 : List DesubTree := d885 :: d880_l5
private theorem d880_l4_ok : checkDesubChildren certSigmaS10Tbl h878_st (A0.setP 0 2) 1 T 4 d880_l4 = true := checkDesubChildren_cons_of d885_ok d880_l5_ok
private def d886 : DesubTree := (DG 0 0)
private theorem d886_ok : checkDesubTree certSigmaS10Tbl h878_st ((A0.setP 0 2).setS 1 3) d886 = true := rfl
private def d880_l3 : List DesubTree := d886 :: d880_l4
private theorem d880_l3_ok : checkDesubChildren certSigmaS10Tbl h878_st (A0.setP 0 2) 1 T 3 d880_l3 = true := checkDesubChildren_cons_of d886_ok d880_l4_ok
private def d887 : DesubTree := (DG 0 0)
private theorem d887_ok : checkDesubTree certSigmaS10Tbl h878_st ((A0.setP 0 2).setS 1 2) d887 = true := rfl
private def d880_l2 : List DesubTree := d887 :: d880_l3
private theorem d880_l2_ok : checkDesubChildren certSigmaS10Tbl h878_st (A0.setP 0 2) 1 T 2 d880_l2 = true := checkDesubChildren_cons_of d887_ok d880_l3_ok
private def d888 : DesubTree := (DG 0 0)
private theorem d888_ok : checkDesubTree certSigmaS10Tbl h878_st ((A0.setP 0 2).setS 1 1) d888 = true := rfl
private def d880_l1 : List DesubTree := d888 :: d880_l2
private theorem d880_l1_ok : checkDesubChildren certSigmaS10Tbl h878_st (A0.setP 0 2) 1 T 1 d880_l1 = true := checkDesubChildren_cons_of d888_ok d880_l2_ok
private def d889 : DesubTree := (DG 0 0)
private theorem d889_ok : checkDesubTree certSigmaS10Tbl h878_st ((A0.setP 0 2).setS 1 0) d889 = true := rfl
private def d880_l0 : List DesubTree := d889 :: d880_l1
private theorem d880_l0_ok : checkDesubChildren certSigmaS10Tbl h878_st (A0.setP 0 2) 1 T 0 d880_l0 = true := checkDesubChildren_cons_of d889_ok d880_l1_ok
private def d880 : DesubTree := BS 1 d880_l0
private theorem d880_ok : checkDesubTree certSigmaS10Tbl h878_st (A0.setP 0 2) d880 = true := checkDesubTree_branchS_of rfl d880_l0_ok
private def d879_l2 : List DesubTree := d880 :: d879_tl
private theorem d879_l2_ok : checkDesubChildren certSigmaS10Tbl h878_st A0 0 F 2 d879_l2 = true := checkDesubChildren_cons_of d880_ok d879_tl_ok
private def d890 : DesubTree := (DR 6)
private theorem d890_ok : checkDesubTree certSigmaS10Tbl h878_st (A0.setP 0 1) d890 = true := rfl
private def d879_l1 : List DesubTree := d890 :: d879_l2
private theorem d879_l1_ok : checkDesubChildren certSigmaS10Tbl h878_st A0 0 F 1 d879_l1 = true := checkDesubChildren_cons_of d890_ok d879_l2_ok
private def d891 : DesubTree := (DR 6)
private theorem d891_ok : checkDesubTree certSigmaS10Tbl h878_st (A0.setP 0 0) d891 = true := rfl
private def d879_l0 : List DesubTree := d891 :: d879_l1
private theorem d879_l0_ok : checkDesubChildren certSigmaS10Tbl h878_st A0 0 F 0 d879_l0 = true := checkDesubChildren_cons_of d891_ok d879_l1_ok
private def d879 : DesubTree := BP 0 d879_l0
private theorem d879_ok : checkDesubTree certSigmaS10Tbl h878_st A0 d879 = true := checkDesubTree_branchP_of rfl d879_l0_ok
private def h878 : HereWit := HD d879
private theorem h878_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F] h878 = true := checkHereWit_deadDesub_of (st' := h878_st) rfl d879_ok
private def h893 : HereWit := (HS (SW 518 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h893_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F] h893 = true := rfl
private def t894 : ShortTree := PF
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,F] t894 = true := rfl
private def h896_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [3] [] [T,F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,T,T,F,F,T]] [] [])] 3)
private def d897_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d897_tl_ok : checkDesubChildren certSigmaS10Tbl h896_st A0 0 F 3 d897_tl = true := rfl
private def d898_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d898_tl_ok : checkDesubChildren certSigmaS10Tbl h896_st (A0.setP 0 2) 1 T 9 d898_tl = true := rfl
private def d899 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d899_ok : checkDesubTree certSigmaS10Tbl h896_st ((A0.setP 0 2).setS 1 8) d899 = true := rfl
private def d898_l8 : List DesubTree := d899 :: d898_tl
private theorem d898_l8_ok : checkDesubChildren certSigmaS10Tbl h896_st (A0.setP 0 2) 1 T 8 d898_l8 = true := checkDesubChildren_cons_of d899_ok d898_tl_ok
private def d900 : DesubTree := (DG 0 0)
private theorem d900_ok : checkDesubTree certSigmaS10Tbl h896_st ((A0.setP 0 2).setS 1 7) d900 = true := rfl
private def d898_l7 : List DesubTree := d900 :: d898_l8
private theorem d898_l7_ok : checkDesubChildren certSigmaS10Tbl h896_st (A0.setP 0 2) 1 T 7 d898_l7 = true := checkDesubChildren_cons_of d900_ok d898_l8_ok
private def d901 : DesubTree := (DG 0 0)
private theorem d901_ok : checkDesubTree certSigmaS10Tbl h896_st ((A0.setP 0 2).setS 1 6) d901 = true := rfl
private def d898_l6 : List DesubTree := d901 :: d898_l7
private theorem d898_l6_ok : checkDesubChildren certSigmaS10Tbl h896_st (A0.setP 0 2) 1 T 6 d898_l6 = true := checkDesubChildren_cons_of d901_ok d898_l7_ok
private def d902 : DesubTree := (DG 0 0)
private theorem d902_ok : checkDesubTree certSigmaS10Tbl h896_st ((A0.setP 0 2).setS 1 5) d902 = true := rfl
private def d898_l5 : List DesubTree := d902 :: d898_l6
private theorem d898_l5_ok : checkDesubChildren certSigmaS10Tbl h896_st (A0.setP 0 2) 1 T 5 d898_l5 = true := checkDesubChildren_cons_of d902_ok d898_l6_ok
private def d903 : DesubTree := (DG 0 0)
private theorem d903_ok : checkDesubTree certSigmaS10Tbl h896_st ((A0.setP 0 2).setS 1 4) d903 = true := rfl
private def d898_l4 : List DesubTree := d903 :: d898_l5
private theorem d898_l4_ok : checkDesubChildren certSigmaS10Tbl h896_st (A0.setP 0 2) 1 T 4 d898_l4 = true := checkDesubChildren_cons_of d903_ok d898_l5_ok
private def d904 : DesubTree := (DG 0 0)
private theorem d904_ok : checkDesubTree certSigmaS10Tbl h896_st ((A0.setP 0 2).setS 1 3) d904 = true := rfl
private def d898_l3 : List DesubTree := d904 :: d898_l4
private theorem d898_l3_ok : checkDesubChildren certSigmaS10Tbl h896_st (A0.setP 0 2) 1 T 3 d898_l3 = true := checkDesubChildren_cons_of d904_ok d898_l4_ok
private def d905 : DesubTree := (DG 0 0)
private theorem d905_ok : checkDesubTree certSigmaS10Tbl h896_st ((A0.setP 0 2).setS 1 2) d905 = true := rfl
private def d898_l2 : List DesubTree := d905 :: d898_l3
private theorem d898_l2_ok : checkDesubChildren certSigmaS10Tbl h896_st (A0.setP 0 2) 1 T 2 d898_l2 = true := checkDesubChildren_cons_of d905_ok d898_l3_ok
private def d906 : DesubTree := (DG 0 0)
private theorem d906_ok : checkDesubTree certSigmaS10Tbl h896_st ((A0.setP 0 2).setS 1 1) d906 = true := rfl
private def d898_l1 : List DesubTree := d906 :: d898_l2
private theorem d898_l1_ok : checkDesubChildren certSigmaS10Tbl h896_st (A0.setP 0 2) 1 T 1 d898_l1 = true := checkDesubChildren_cons_of d906_ok d898_l2_ok
private def d907 : DesubTree := (DG 0 0)
private theorem d907_ok : checkDesubTree certSigmaS10Tbl h896_st ((A0.setP 0 2).setS 1 0) d907 = true := rfl
private def d898_l0 : List DesubTree := d907 :: d898_l1
private theorem d898_l0_ok : checkDesubChildren certSigmaS10Tbl h896_st (A0.setP 0 2) 1 T 0 d898_l0 = true := checkDesubChildren_cons_of d907_ok d898_l1_ok
private def d898 : DesubTree := BS 1 d898_l0
private theorem d898_ok : checkDesubTree certSigmaS10Tbl h896_st (A0.setP 0 2) d898 = true := checkDesubTree_branchS_of rfl d898_l0_ok
private def d897_l2 : List DesubTree := d898 :: d897_tl
private theorem d897_l2_ok : checkDesubChildren certSigmaS10Tbl h896_st A0 0 F 2 d897_l2 = true := checkDesubChildren_cons_of d898_ok d897_tl_ok
private def d908 : DesubTree := (DR 6)
private theorem d908_ok : checkDesubTree certSigmaS10Tbl h896_st (A0.setP 0 1) d908 = true := rfl
private def d897_l1 : List DesubTree := d908 :: d897_l2
private theorem d897_l1_ok : checkDesubChildren certSigmaS10Tbl h896_st A0 0 F 1 d897_l1 = true := checkDesubChildren_cons_of d908_ok d897_l2_ok
private def d909 : DesubTree := (DR 6)
private theorem d909_ok : checkDesubTree certSigmaS10Tbl h896_st (A0.setP 0 0) d909 = true := rfl
private def d897_l0 : List DesubTree := d909 :: d897_l1
private theorem d897_l0_ok : checkDesubChildren certSigmaS10Tbl h896_st A0 0 F 0 d897_l0 = true := checkDesubChildren_cons_of d909_ok d897_l1_ok
private def d897 : DesubTree := BP 0 d897_l0
private theorem d897_ok : checkDesubTree certSigmaS10Tbl h896_st A0 d897 = true := checkDesubTree_branchP_of rfl d897_l0_ok
private def h896 : HereWit := HD d897
private theorem h896_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F,T] h896 = true := checkHereWit_deadDesub_of (st' := h896_st) rfl d897_ok
private def h911 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h911_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F,T,F] h911 = true := rfl
private def t912 : ShortTree := PF
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,F,F] t912 = true := rfl
private def h914_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [3] [] [T,F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,T,T,F,F,T,F,T]] [] [])] 3)
private def d915_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d915_tl_ok : checkDesubChildren certSigmaS10Tbl h914_st A0 0 T 7 d915_tl = true := rfl
private def d916_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d916_tl_ok : checkDesubChildren certSigmaS10Tbl h914_st (A0.setS 0 6) 1 F 4 d916_tl = true := rfl
private def d917 : DesubTree := (DG 0 1)
private theorem d917_ok : checkDesubTree certSigmaS10Tbl h914_st ((A0.setS 0 6).setP 1 3) d917 = true := rfl
private def d916_l3 : List DesubTree := d917 :: d916_tl
private theorem d916_l3_ok : checkDesubChildren certSigmaS10Tbl h914_st (A0.setS 0 6) 1 F 3 d916_l3 = true := checkDesubChildren_cons_of d917_ok d916_tl_ok
private def d918 : DesubTree := (DG 0 1)
private theorem d918_ok : checkDesubTree certSigmaS10Tbl h914_st ((A0.setS 0 6).setP 1 2) d918 = true := rfl
private def d916_l2 : List DesubTree := d918 :: d916_l3
private theorem d916_l2_ok : checkDesubChildren certSigmaS10Tbl h914_st (A0.setS 0 6) 1 F 2 d916_l2 = true := checkDesubChildren_cons_of d918_ok d916_l3_ok
private def d919 : DesubTree := (DG 0 1)
private theorem d919_ok : checkDesubTree certSigmaS10Tbl h914_st ((A0.setS 0 6).setP 1 1) d919 = true := rfl
private def d916_l1 : List DesubTree := d919 :: d916_l2
private theorem d916_l1_ok : checkDesubChildren certSigmaS10Tbl h914_st (A0.setS 0 6) 1 F 1 d916_l1 = true := checkDesubChildren_cons_of d919_ok d916_l2_ok
private def d920 : DesubTree := (DG 0 1)
private theorem d920_ok : checkDesubTree certSigmaS10Tbl h914_st ((A0.setS 0 6).setP 1 0) d920 = true := rfl
private def d916_l0 : List DesubTree := d920 :: d916_l1
private theorem d916_l0_ok : checkDesubChildren certSigmaS10Tbl h914_st (A0.setS 0 6) 1 F 0 d916_l0 = true := checkDesubChildren_cons_of d920_ok d916_l1_ok
private def d916 : DesubTree := BP 1 d916_l0
private theorem d916_ok : checkDesubTree certSigmaS10Tbl h914_st (A0.setS 0 6) d916 = true := checkDesubTree_branchP_of rfl d916_l0_ok
private def d915_l6 : List DesubTree := d916 :: d915_tl
private theorem d915_l6_ok : checkDesubChildren certSigmaS10Tbl h914_st A0 0 T 6 d915_l6 = true := checkDesubChildren_cons_of d916_ok d915_tl_ok
private def d921 : DesubTree := (DL 6)
private theorem d921_ok : checkDesubTree certSigmaS10Tbl h914_st (A0.setS 0 5) d921 = true := rfl
private def d915_l5 : List DesubTree := d921 :: d915_l6
private theorem d915_l5_ok : checkDesubChildren certSigmaS10Tbl h914_st A0 0 T 5 d915_l5 = true := checkDesubChildren_cons_of d921_ok d915_l6_ok
private def d922 : DesubTree := (DL 6)
private theorem d922_ok : checkDesubTree certSigmaS10Tbl h914_st (A0.setS 0 4) d922 = true := rfl
private def d915_l4 : List DesubTree := d922 :: d915_l5
private theorem d915_l4_ok : checkDesubChildren certSigmaS10Tbl h914_st A0 0 T 4 d915_l4 = true := checkDesubChildren_cons_of d922_ok d915_l5_ok
private def d923 : DesubTree := (DL 6)
private theorem d923_ok : checkDesubTree certSigmaS10Tbl h914_st (A0.setS 0 3) d923 = true := rfl
private def d915_l3 : List DesubTree := d923 :: d915_l4
private theorem d915_l3_ok : checkDesubChildren certSigmaS10Tbl h914_st A0 0 T 3 d915_l3 = true := checkDesubChildren_cons_of d923_ok d915_l4_ok
private def d924 : DesubTree := (DL 6)
private theorem d924_ok : checkDesubTree certSigmaS10Tbl h914_st (A0.setS 0 2) d924 = true := rfl
private def d915_l2 : List DesubTree := d924 :: d915_l3
private theorem d915_l2_ok : checkDesubChildren certSigmaS10Tbl h914_st A0 0 T 2 d915_l2 = true := checkDesubChildren_cons_of d924_ok d915_l3_ok
private def d925 : DesubTree := (DL 6)
private theorem d925_ok : checkDesubTree certSigmaS10Tbl h914_st (A0.setS 0 1) d925 = true := rfl
private def d915_l1 : List DesubTree := d925 :: d915_l2
private theorem d915_l1_ok : checkDesubChildren certSigmaS10Tbl h914_st A0 0 T 1 d915_l1 = true := checkDesubChildren_cons_of d925_ok d915_l2_ok
private def d926 : DesubTree := (DL 6)
private theorem d926_ok : checkDesubTree certSigmaS10Tbl h914_st (A0.setS 0 0) d926 = true := rfl
private def d915_l0 : List DesubTree := d926 :: d915_l1
private theorem d915_l0_ok : checkDesubChildren certSigmaS10Tbl h914_st A0 0 T 0 d915_l0 = true := checkDesubChildren_cons_of d926_ok d915_l1_ok
private def d915 : DesubTree := BS 0 d915_l0
private theorem d915_ok : checkDesubTree certSigmaS10Tbl h914_st A0 d915 = true := checkDesubTree_branchS_of rfl d915_l0_ok
private def h914 : HereWit := HD d915
private theorem h914_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F,T,F,T] h914 = true := checkHereWit_deadDesub_of (st' := h914_st) rfl d915_ok
private def t927 : ShortTree := PF
private theorem t927_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,F,T,F] t927 = true := rfl
private def h929 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h929_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F,T,F,T,T] h929 = true := rfl
private def h931 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h931_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F,T,F,T,T,F] h931 = true := rfl
private def t932 : ShortTree := (SL (HS (SW 519 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])))
private theorem t932_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,F,T,T,F,F] t932 = true := rfl
private def t933 : ShortTree := PF
private theorem t933_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,F,T,T,F,T] t933 = true := rfl
private def t930 : ShortTree := SN (some h931) t932 t933
private theorem t930_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,F,T,T,F] t930 = true := checkShortTree_node_of h931_ok t932_ok t933_ok
private def t934 : ShortTree := PF
private theorem t934_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,F,T,T,T] t934 = true := rfl
private def t928 : ShortTree := SN (some h929) t930 t934
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,F,T,T] t928 = true := checkShortTree_node_of h929_ok t930_ok t934_ok
private def t913 : ShortTree := SN (some h914) t927 t928
private theorem t913_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,F,T] t913 = true := checkShortTree_node_of h914_ok t927_ok t928_ok
private def t910 : ShortTree := SN (some h911) t912 t913
private theorem t910_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,F] t910 = true := checkShortTree_node_of h911_ok t912_ok t913_ok
private def h936 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h936_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F,T,T] h936 = true := rfl
private def h938 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h938_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F,T,T,F] h938 = true := rfl
private def h940_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F]),(SF [3] [] [T,F,T,T,F,F,T,T,F,F] [T,F,T,T,F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,T,T,F,F,T,T,F,F]] [] [])] 3)
private def d941_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d941_tl_ok : checkDesubChildren certSigmaS10Tbl h940_st A0 0 T 7 d941_tl = true := rfl
private def d942_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d942_tl_ok : checkDesubChildren certSigmaS10Tbl h940_st (A0.setS 0 6) 1 F 4 d942_tl = true := rfl
private def d943 : DesubTree := (DG 0 1)
private theorem d943_ok : checkDesubTree certSigmaS10Tbl h940_st ((A0.setS 0 6).setP 1 3) d943 = true := rfl
private def d942_l3 : List DesubTree := d943 :: d942_tl
private theorem d942_l3_ok : checkDesubChildren certSigmaS10Tbl h940_st (A0.setS 0 6) 1 F 3 d942_l3 = true := checkDesubChildren_cons_of d943_ok d942_tl_ok
private def d944 : DesubTree := (DG 0 1)
private theorem d944_ok : checkDesubTree certSigmaS10Tbl h940_st ((A0.setS 0 6).setP 1 2) d944 = true := rfl
private def d942_l2 : List DesubTree := d944 :: d942_l3
private theorem d942_l2_ok : checkDesubChildren certSigmaS10Tbl h940_st (A0.setS 0 6) 1 F 2 d942_l2 = true := checkDesubChildren_cons_of d944_ok d942_l3_ok
private def d945 : DesubTree := (DG 0 1)
private theorem d945_ok : checkDesubTree certSigmaS10Tbl h940_st ((A0.setS 0 6).setP 1 1) d945 = true := rfl
private def d942_l1 : List DesubTree := d945 :: d942_l2
private theorem d942_l1_ok : checkDesubChildren certSigmaS10Tbl h940_st (A0.setS 0 6) 1 F 1 d942_l1 = true := checkDesubChildren_cons_of d945_ok d942_l2_ok
private def d946 : DesubTree := (DG 0 1)
private theorem d946_ok : checkDesubTree certSigmaS10Tbl h940_st ((A0.setS 0 6).setP 1 0) d946 = true := rfl
private def d942_l0 : List DesubTree := d946 :: d942_l1
private theorem d942_l0_ok : checkDesubChildren certSigmaS10Tbl h940_st (A0.setS 0 6) 1 F 0 d942_l0 = true := checkDesubChildren_cons_of d946_ok d942_l1_ok
private def d942 : DesubTree := BP 1 d942_l0
private theorem d942_ok : checkDesubTree certSigmaS10Tbl h940_st (A0.setS 0 6) d942 = true := checkDesubTree_branchP_of rfl d942_l0_ok
private def d941_l6 : List DesubTree := d942 :: d941_tl
private theorem d941_l6_ok : checkDesubChildren certSigmaS10Tbl h940_st A0 0 T 6 d941_l6 = true := checkDesubChildren_cons_of d942_ok d941_tl_ok
private def d947 : DesubTree := (DL 6)
private theorem d947_ok : checkDesubTree certSigmaS10Tbl h940_st (A0.setS 0 5) d947 = true := rfl
private def d941_l5 : List DesubTree := d947 :: d941_l6
private theorem d941_l5_ok : checkDesubChildren certSigmaS10Tbl h940_st A0 0 T 5 d941_l5 = true := checkDesubChildren_cons_of d947_ok d941_l6_ok
private def d948 : DesubTree := (DL 6)
private theorem d948_ok : checkDesubTree certSigmaS10Tbl h940_st (A0.setS 0 4) d948 = true := rfl
private def d941_l4 : List DesubTree := d948 :: d941_l5
private theorem d941_l4_ok : checkDesubChildren certSigmaS10Tbl h940_st A0 0 T 4 d941_l4 = true := checkDesubChildren_cons_of d948_ok d941_l5_ok
private def d949 : DesubTree := (DL 6)
private theorem d949_ok : checkDesubTree certSigmaS10Tbl h940_st (A0.setS 0 3) d949 = true := rfl
private def d941_l3 : List DesubTree := d949 :: d941_l4
private theorem d941_l3_ok : checkDesubChildren certSigmaS10Tbl h940_st A0 0 T 3 d941_l3 = true := checkDesubChildren_cons_of d949_ok d941_l4_ok
private def d950 : DesubTree := (DL 6)
private theorem d950_ok : checkDesubTree certSigmaS10Tbl h940_st (A0.setS 0 2) d950 = true := rfl
private def d941_l2 : List DesubTree := d950 :: d941_l3
private theorem d941_l2_ok : checkDesubChildren certSigmaS10Tbl h940_st A0 0 T 2 d941_l2 = true := checkDesubChildren_cons_of d950_ok d941_l3_ok
private def d951 : DesubTree := (DL 6)
private theorem d951_ok : checkDesubTree certSigmaS10Tbl h940_st (A0.setS 0 1) d951 = true := rfl
private def d941_l1 : List DesubTree := d951 :: d941_l2
private theorem d941_l1_ok : checkDesubChildren certSigmaS10Tbl h940_st A0 0 T 1 d941_l1 = true := checkDesubChildren_cons_of d951_ok d941_l2_ok
private def d952 : DesubTree := (DL 6)
private theorem d952_ok : checkDesubTree certSigmaS10Tbl h940_st (A0.setS 0 0) d952 = true := rfl
private def d941_l0 : List DesubTree := d952 :: d941_l1
private theorem d941_l0_ok : checkDesubChildren certSigmaS10Tbl h940_st A0 0 T 0 d941_l0 = true := checkDesubChildren_cons_of d952_ok d941_l1_ok
private def d941 : DesubTree := BS 0 d941_l0
private theorem d941_ok : checkDesubTree certSigmaS10Tbl h940_st A0 d941 = true := checkDesubTree_branchS_of rfl d941_l0_ok
private def h940 : HereWit := HD d941
private theorem h940_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F,T,T,F,F] h940 = true := checkHereWit_deadDesub_of (st' := h940_st) rfl d941_ok
private def t953 : ShortTree := PF
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,T,F,F,F] t953 = true := rfl
private def h955 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h955_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F,T,T,F,F,T] h955 = true := rfl
private def h957_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [3] [] [T,F,T,T,F,F,T,T,F,F,T,F] [T,F,T,T,F,F,T,T,F,F,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] [])] 3)
private def d958_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d958_tl_ok : checkDesubChildren certSigmaS10Tbl h957_st A0 0 F 3 d958_tl = true := rfl
private def d959_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d959_tl_ok : checkDesubChildren certSigmaS10Tbl h957_st (A0.setP 0 2) 1 T 9 d959_tl = true := rfl
private def d960 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d960_ok : checkDesubTree certSigmaS10Tbl h957_st ((A0.setP 0 2).setS 1 8) d960 = true := rfl
private def d959_l8 : List DesubTree := d960 :: d959_tl
private theorem d959_l8_ok : checkDesubChildren certSigmaS10Tbl h957_st (A0.setP 0 2) 1 T 8 d959_l8 = true := checkDesubChildren_cons_of d960_ok d959_tl_ok
private def d961 : DesubTree := (DG 0 0)
private theorem d961_ok : checkDesubTree certSigmaS10Tbl h957_st ((A0.setP 0 2).setS 1 7) d961 = true := rfl
private def d959_l7 : List DesubTree := d961 :: d959_l8
private theorem d959_l7_ok : checkDesubChildren certSigmaS10Tbl h957_st (A0.setP 0 2) 1 T 7 d959_l7 = true := checkDesubChildren_cons_of d961_ok d959_l8_ok
private def d962 : DesubTree := (DG 0 0)
private theorem d962_ok : checkDesubTree certSigmaS10Tbl h957_st ((A0.setP 0 2).setS 1 6) d962 = true := rfl
private def d959_l6 : List DesubTree := d962 :: d959_l7
private theorem d959_l6_ok : checkDesubChildren certSigmaS10Tbl h957_st (A0.setP 0 2) 1 T 6 d959_l6 = true := checkDesubChildren_cons_of d962_ok d959_l7_ok
private def d963 : DesubTree := (DG 0 0)
private theorem d963_ok : checkDesubTree certSigmaS10Tbl h957_st ((A0.setP 0 2).setS 1 5) d963 = true := rfl
private def d959_l5 : List DesubTree := d963 :: d959_l6
private theorem d959_l5_ok : checkDesubChildren certSigmaS10Tbl h957_st (A0.setP 0 2) 1 T 5 d959_l5 = true := checkDesubChildren_cons_of d963_ok d959_l6_ok
private def d964 : DesubTree := (DG 0 0)
private theorem d964_ok : checkDesubTree certSigmaS10Tbl h957_st ((A0.setP 0 2).setS 1 4) d964 = true := rfl
private def d959_l4 : List DesubTree := d964 :: d959_l5
private theorem d959_l4_ok : checkDesubChildren certSigmaS10Tbl h957_st (A0.setP 0 2) 1 T 4 d959_l4 = true := checkDesubChildren_cons_of d964_ok d959_l5_ok
private def d965 : DesubTree := (DG 0 0)
private theorem d965_ok : checkDesubTree certSigmaS10Tbl h957_st ((A0.setP 0 2).setS 1 3) d965 = true := rfl
private def d959_l3 : List DesubTree := d965 :: d959_l4
private theorem d959_l3_ok : checkDesubChildren certSigmaS10Tbl h957_st (A0.setP 0 2) 1 T 3 d959_l3 = true := checkDesubChildren_cons_of d965_ok d959_l4_ok
private def d966 : DesubTree := (DG 0 0)
private theorem d966_ok : checkDesubTree certSigmaS10Tbl h957_st ((A0.setP 0 2).setS 1 2) d966 = true := rfl
private def d959_l2 : List DesubTree := d966 :: d959_l3
private theorem d959_l2_ok : checkDesubChildren certSigmaS10Tbl h957_st (A0.setP 0 2) 1 T 2 d959_l2 = true := checkDesubChildren_cons_of d966_ok d959_l3_ok
private def d967 : DesubTree := (DG 0 0)
private theorem d967_ok : checkDesubTree certSigmaS10Tbl h957_st ((A0.setP 0 2).setS 1 1) d967 = true := rfl
private def d959_l1 : List DesubTree := d967 :: d959_l2
private theorem d959_l1_ok : checkDesubChildren certSigmaS10Tbl h957_st (A0.setP 0 2) 1 T 1 d959_l1 = true := checkDesubChildren_cons_of d967_ok d959_l2_ok
private def d968 : DesubTree := (DG 0 0)
private theorem d968_ok : checkDesubTree certSigmaS10Tbl h957_st ((A0.setP 0 2).setS 1 0) d968 = true := rfl
private def d959_l0 : List DesubTree := d968 :: d959_l1
private theorem d959_l0_ok : checkDesubChildren certSigmaS10Tbl h957_st (A0.setP 0 2) 1 T 0 d959_l0 = true := checkDesubChildren_cons_of d968_ok d959_l1_ok
private def d959 : DesubTree := BS 1 d959_l0
private theorem d959_ok : checkDesubTree certSigmaS10Tbl h957_st (A0.setP 0 2) d959 = true := checkDesubTree_branchS_of rfl d959_l0_ok
private def d958_l2 : List DesubTree := d959 :: d958_tl
private theorem d958_l2_ok : checkDesubChildren certSigmaS10Tbl h957_st A0 0 F 2 d958_l2 = true := checkDesubChildren_cons_of d959_ok d958_tl_ok
private def d969 : DesubTree := (DR 6)
private theorem d969_ok : checkDesubTree certSigmaS10Tbl h957_st (A0.setP 0 1) d969 = true := rfl
private def d958_l1 : List DesubTree := d969 :: d958_l2
private theorem d958_l1_ok : checkDesubChildren certSigmaS10Tbl h957_st A0 0 F 1 d958_l1 = true := checkDesubChildren_cons_of d969_ok d958_l2_ok
private def d970 : DesubTree := (DR 6)
private theorem d970_ok : checkDesubTree certSigmaS10Tbl h957_st (A0.setP 0 0) d970 = true := rfl
private def d958_l0 : List DesubTree := d970 :: d958_l1
private theorem d958_l0_ok : checkDesubChildren certSigmaS10Tbl h957_st A0 0 F 0 d958_l0 = true := checkDesubChildren_cons_of d970_ok d958_l1_ok
private def d958 : DesubTree := BP 0 d958_l0
private theorem d958_ok : checkDesubTree certSigmaS10Tbl h957_st A0 d958 = true := checkDesubTree_branchP_of rfl d958_l0_ok
private def h957 : HereWit := HD d958
private theorem h957_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,F,T,T,F,F,T,T,F,F,T,F] h957 = true := checkHereWit_deadDesub_of (st' := h957_st) rfl d958_ok
private def t956 : ShortTree := SL h957
private theorem t956_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,T,F,F,T,F] t956 = true := checkShortTree_leaf_of rfl h957_ok
private def t971 : ShortTree := PF
private theorem t971_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,T,F,F,T,T] t971 = true := rfl
private def t954 : ShortTree := SN (some h955) t956 t971
private theorem t954_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,T,F,F,T] t954 = true := checkShortTree_node_of h955_ok t956_ok t971_ok
private def t939 : ShortTree := SN (some h940) t953 t954
private theorem t939_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,T,F,F] t939 = true := checkShortTree_node_of h940_ok t953_ok t954_ok
private def t972 : ShortTree := PF
private theorem t972_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,T,F,T] t972 = true := rfl
private def t937 : ShortTree := SN (some h938) t939 t972
private theorem t937_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,T,F] t937 = true := checkShortTree_node_of h938_ok t939_ok t972_ok
private def t973 : ShortTree := PF
private theorem t973_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,T,T] t973 = true := rfl
private def t935 : ShortTree := SN (some h936) t937 t973
private theorem t935_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T,T] t935 = true := checkShortTree_node_of h936_ok t937_ok t973_ok
private def t895 : ShortTree := SN (some h896) t910 t935
private theorem t895_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F,T] t895 = true := checkShortTree_node_of h896_ok t910_ok t935_ok
private def t892 : ShortTree := SN (some h893) t894 t895
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,F] t892 = true := checkShortTree_node_of h893_ok t894_ok t895_ok
private def t974 : ShortTree := PF
private theorem t974_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F,T] t974 = true := rfl
private def t877 : ShortTree := SN (some h878) t892 t974
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,F] t877 = true := checkShortTree_node_of h878_ok t892_ok t974_ok
private def t975 : ShortTree := PF
private theorem t975_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T,T] t975 = true := rfl
private def t875 : ShortTree := SN (some h876) t877 t975
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T,T] t875 = true := checkShortTree_node_of h876_ok t877_ok t975_ok
private def t860 : ShortTree := SN (some h861) t874 t875
private theorem t860_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F,T] t860 = true := checkShortTree_node_of h861_ok t874_ok t875_ok
private def t614 : ShortTree := SN (some h615) t623 t860
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,F] t614 = true := checkShortTree_node_of h615_ok t623_ok t860_ok
private def h977_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T] [T,T]),(SF [3] [] [T,T] [T,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T]] [] [])] 3)
private def d978_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d978_tl_ok : checkDesubChildren certSigmaS10Tbl h977_st A0 0 T 1 d978_tl = true := rfl
private def d979 : DesubTree := (BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d979_ok : checkDesubTree certSigmaS10Tbl h977_st (A0.setS 0 0) d979 = true := rfl
private def d978_l0 : List DesubTree := d979 :: d978_tl
private theorem d978_l0_ok : checkDesubChildren certSigmaS10Tbl h977_st A0 0 T 0 d978_l0 = true := checkDesubChildren_cons_of d979_ok d978_tl_ok
private def d978 : DesubTree := BS 0 d978_l0
private theorem d978_ok : checkDesubTree certSigmaS10Tbl h977_st A0 d978 = true := checkDesubTree_branchS_of rfl d978_l0_ok
private def h977 : HereWit := HD d978
private theorem h977_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T] h977 = true := checkHereWit_deadDesub_of (st' := h977_st) rfl d978_ok
private def h981_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F] [T,T,F]),(SF [3] [] [T,T,F] [T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F]] [] [])] 3)
private def d982_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d982_tl_ok : checkDesubChildren certSigmaS10Tbl h981_st A0 0 F 4 d982_tl = true := rfl
private def d983 : DesubTree := (DR 6)
private theorem d983_ok : checkDesubTree certSigmaS10Tbl h981_st (A0.setP 0 3) d983 = true := rfl
private def d982_l3 : List DesubTree := d983 :: d982_tl
private theorem d982_l3_ok : checkDesubChildren certSigmaS10Tbl h981_st A0 0 F 3 d982_l3 = true := checkDesubChildren_cons_of d983_ok d982_tl_ok
private def d984_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d984_tl_ok : checkDesubChildren certSigmaS10Tbl h981_st (A0.setP 0 2) 1 T 6 d984_tl = true := rfl
private def d985 : DesubTree := (DG 0 0)
private theorem d985_ok : checkDesubTree certSigmaS10Tbl h981_st ((A0.setP 0 2).setS 1 5) d985 = true := rfl
private def d984_l5 : List DesubTree := d985 :: d984_tl
private theorem d984_l5_ok : checkDesubChildren certSigmaS10Tbl h981_st (A0.setP 0 2) 1 T 5 d984_l5 = true := checkDesubChildren_cons_of d985_ok d984_tl_ok
private def d986 : DesubTree := (DG 0 0)
private theorem d986_ok : checkDesubTree certSigmaS10Tbl h981_st ((A0.setP 0 2).setS 1 4) d986 = true := rfl
private def d984_l4 : List DesubTree := d986 :: d984_l5
private theorem d984_l4_ok : checkDesubChildren certSigmaS10Tbl h981_st (A0.setP 0 2) 1 T 4 d984_l4 = true := checkDesubChildren_cons_of d986_ok d984_l5_ok
private def d987 : DesubTree := (DG 0 0)
private theorem d987_ok : checkDesubTree certSigmaS10Tbl h981_st ((A0.setP 0 2).setS 1 3) d987 = true := rfl
private def d984_l3 : List DesubTree := d987 :: d984_l4
private theorem d984_l3_ok : checkDesubChildren certSigmaS10Tbl h981_st (A0.setP 0 2) 1 T 3 d984_l3 = true := checkDesubChildren_cons_of d987_ok d984_l4_ok
private def d988 : DesubTree := (DG 0 0)
private theorem d988_ok : checkDesubTree certSigmaS10Tbl h981_st ((A0.setP 0 2).setS 1 2) d988 = true := rfl
private def d984_l2 : List DesubTree := d988 :: d984_l3
private theorem d984_l2_ok : checkDesubChildren certSigmaS10Tbl h981_st (A0.setP 0 2) 1 T 2 d984_l2 = true := checkDesubChildren_cons_of d988_ok d984_l3_ok
private def d989 : DesubTree := (DG 0 0)
private theorem d989_ok : checkDesubTree certSigmaS10Tbl h981_st ((A0.setP 0 2).setS 1 1) d989 = true := rfl
private def d984_l1 : List DesubTree := d989 :: d984_l2
private theorem d984_l1_ok : checkDesubChildren certSigmaS10Tbl h981_st (A0.setP 0 2) 1 T 1 d984_l1 = true := checkDesubChildren_cons_of d989_ok d984_l2_ok
private def d990 : DesubTree := (DG 0 0)
private theorem d990_ok : checkDesubTree certSigmaS10Tbl h981_st ((A0.setP 0 2).setS 1 0) d990 = true := rfl
private def d984_l0 : List DesubTree := d990 :: d984_l1
private theorem d984_l0_ok : checkDesubChildren certSigmaS10Tbl h981_st (A0.setP 0 2) 1 T 0 d984_l0 = true := checkDesubChildren_cons_of d990_ok d984_l1_ok
private def d984 : DesubTree := BS 1 d984_l0
private theorem d984_ok : checkDesubTree certSigmaS10Tbl h981_st (A0.setP 0 2) d984 = true := checkDesubTree_branchS_of rfl d984_l0_ok
private def d982_l2 : List DesubTree := d984 :: d982_l3
private theorem d982_l2_ok : checkDesubChildren certSigmaS10Tbl h981_st A0 0 F 2 d982_l2 = true := checkDesubChildren_cons_of d984_ok d982_l3_ok
private def d991 : DesubTree := (DR 6)
private theorem d991_ok : checkDesubTree certSigmaS10Tbl h981_st (A0.setP 0 1) d991 = true := rfl
private def d982_l1 : List DesubTree := d991 :: d982_l2
private theorem d982_l1_ok : checkDesubChildren certSigmaS10Tbl h981_st A0 0 F 1 d982_l1 = true := checkDesubChildren_cons_of d991_ok d982_l2_ok
private def d992 : DesubTree := (DR 6)
private theorem d992_ok : checkDesubTree certSigmaS10Tbl h981_st (A0.setP 0 0) d992 = true := rfl
private def d982_l0 : List DesubTree := d992 :: d982_l1
private theorem d982_l0_ok : checkDesubChildren certSigmaS10Tbl h981_st A0 0 F 0 d982_l0 = true := checkDesubChildren_cons_of d992_ok d982_l1_ok
private def d982 : DesubTree := BP 0 d982_l0
private theorem d982_ok : checkDesubTree certSigmaS10Tbl h981_st A0 d982 = true := checkDesubTree_branchP_of rfl d982_l0_ok
private def h981 : HereWit := HD d982
private theorem h981_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F] h981 = true := checkHereWit_deadDesub_of (st' := h981_st) rfl d982_ok
private def h994_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F] [T,T,F,F]),(SF [3] [] [T,T,F,F] [T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F]] [] [])] 3)
private def d995_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d995_tl_ok : checkDesubChildren certSigmaS10Tbl h994_st A0 0 F 4 d995_tl = true := rfl
private def d996 : DesubTree := (DR 6)
private theorem d996_ok : checkDesubTree certSigmaS10Tbl h994_st (A0.setP 0 3) d996 = true := rfl
private def d995_l3 : List DesubTree := d996 :: d995_tl
private theorem d995_l3_ok : checkDesubChildren certSigmaS10Tbl h994_st A0 0 F 3 d995_l3 = true := checkDesubChildren_cons_of d996_ok d995_tl_ok
private def d997_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d997_tl_ok : checkDesubChildren certSigmaS10Tbl h994_st (A0.setP 0 2) 1 T 6 d997_tl = true := rfl
private def d998 : DesubTree := (DG 0 0)
private theorem d998_ok : checkDesubTree certSigmaS10Tbl h994_st ((A0.setP 0 2).setS 1 5) d998 = true := rfl
private def d997_l5 : List DesubTree := d998 :: d997_tl
private theorem d997_l5_ok : checkDesubChildren certSigmaS10Tbl h994_st (A0.setP 0 2) 1 T 5 d997_l5 = true := checkDesubChildren_cons_of d998_ok d997_tl_ok
private def d999 : DesubTree := (DG 0 0)
private theorem d999_ok : checkDesubTree certSigmaS10Tbl h994_st ((A0.setP 0 2).setS 1 4) d999 = true := rfl
private def d997_l4 : List DesubTree := d999 :: d997_l5
private theorem d997_l4_ok : checkDesubChildren certSigmaS10Tbl h994_st (A0.setP 0 2) 1 T 4 d997_l4 = true := checkDesubChildren_cons_of d999_ok d997_l5_ok
private def d1000 : DesubTree := (DG 0 0)
private theorem d1000_ok : checkDesubTree certSigmaS10Tbl h994_st ((A0.setP 0 2).setS 1 3) d1000 = true := rfl
private def d997_l3 : List DesubTree := d1000 :: d997_l4
private theorem d997_l3_ok : checkDesubChildren certSigmaS10Tbl h994_st (A0.setP 0 2) 1 T 3 d997_l3 = true := checkDesubChildren_cons_of d1000_ok d997_l4_ok
private def d1001 : DesubTree := (DG 0 0)
private theorem d1001_ok : checkDesubTree certSigmaS10Tbl h994_st ((A0.setP 0 2).setS 1 2) d1001 = true := rfl
private def d997_l2 : List DesubTree := d1001 :: d997_l3
private theorem d997_l2_ok : checkDesubChildren certSigmaS10Tbl h994_st (A0.setP 0 2) 1 T 2 d997_l2 = true := checkDesubChildren_cons_of d1001_ok d997_l3_ok
private def d1002 : DesubTree := (DG 0 0)
private theorem d1002_ok : checkDesubTree certSigmaS10Tbl h994_st ((A0.setP 0 2).setS 1 1) d1002 = true := rfl
private def d997_l1 : List DesubTree := d1002 :: d997_l2
private theorem d997_l1_ok : checkDesubChildren certSigmaS10Tbl h994_st (A0.setP 0 2) 1 T 1 d997_l1 = true := checkDesubChildren_cons_of d1002_ok d997_l2_ok
private def d1003 : DesubTree := (DG 0 0)
private theorem d1003_ok : checkDesubTree certSigmaS10Tbl h994_st ((A0.setP 0 2).setS 1 0) d1003 = true := rfl
private def d997_l0 : List DesubTree := d1003 :: d997_l1
private theorem d997_l0_ok : checkDesubChildren certSigmaS10Tbl h994_st (A0.setP 0 2) 1 T 0 d997_l0 = true := checkDesubChildren_cons_of d1003_ok d997_l1_ok
private def d997 : DesubTree := BS 1 d997_l0
private theorem d997_ok : checkDesubTree certSigmaS10Tbl h994_st (A0.setP 0 2) d997 = true := checkDesubTree_branchS_of rfl d997_l0_ok
private def d995_l2 : List DesubTree := d997 :: d995_l3
private theorem d995_l2_ok : checkDesubChildren certSigmaS10Tbl h994_st A0 0 F 2 d995_l2 = true := checkDesubChildren_cons_of d997_ok d995_l3_ok
private def d1004 : DesubTree := (DR 6)
private theorem d1004_ok : checkDesubTree certSigmaS10Tbl h994_st (A0.setP 0 1) d1004 = true := rfl
private def d995_l1 : List DesubTree := d1004 :: d995_l2
private theorem d995_l1_ok : checkDesubChildren certSigmaS10Tbl h994_st A0 0 F 1 d995_l1 = true := checkDesubChildren_cons_of d1004_ok d995_l2_ok
private def d1005 : DesubTree := (DR 6)
private theorem d1005_ok : checkDesubTree certSigmaS10Tbl h994_st (A0.setP 0 0) d1005 = true := rfl
private def d995_l0 : List DesubTree := d1005 :: d995_l1
private theorem d995_l0_ok : checkDesubChildren certSigmaS10Tbl h994_st A0 0 F 0 d995_l0 = true := checkDesubChildren_cons_of d1005_ok d995_l1_ok
private def d995 : DesubTree := BP 0 d995_l0
private theorem d995_ok : checkDesubTree certSigmaS10Tbl h994_st A0 d995 = true := checkDesubTree_branchP_of rfl d995_l0_ok
private def h994 : HereWit := HD d995
private theorem h994_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F] h994 = true := checkHereWit_deadDesub_of (st' := h994_st) rfl d995_ok
private def t1006 : ShortTree := PF
private theorem t1006_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,F] t1006 = true := rfl
private def h1008_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [3] [] [T,T,F,F,T] [T,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F,T]] [] [])] 3)
private def d1009_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d1009_tl_ok : checkDesubChildren certSigmaS10Tbl h1008_st A0 0 F 4 d1009_tl = true := rfl
private def d1010 : DesubTree := (DR 6)
private theorem d1010_ok : checkDesubTree certSigmaS10Tbl h1008_st (A0.setP 0 3) d1010 = true := rfl
private def d1009_l3 : List DesubTree := d1010 :: d1009_tl
private theorem d1009_l3_ok : checkDesubChildren certSigmaS10Tbl h1008_st A0 0 F 3 d1009_l3 = true := checkDesubChildren_cons_of d1010_ok d1009_tl_ok
private def d1011_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BS 0 [(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(BS 0 [(BP 1 [(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1011_tl_ok : checkDesubChildren certSigmaS10Tbl h1008_st (A0.setP 0 2) 1 T 6 d1011_tl = true := rfl
private def d1012 : DesubTree := (DG 0 0)
private theorem d1012_ok : checkDesubTree certSigmaS10Tbl h1008_st ((A0.setP 0 2).setS 1 5) d1012 = true := rfl
private def d1011_l5 : List DesubTree := d1012 :: d1011_tl
private theorem d1011_l5_ok : checkDesubChildren certSigmaS10Tbl h1008_st (A0.setP 0 2) 1 T 5 d1011_l5 = true := checkDesubChildren_cons_of d1012_ok d1011_tl_ok
private def d1013 : DesubTree := (DG 0 0)
private theorem d1013_ok : checkDesubTree certSigmaS10Tbl h1008_st ((A0.setP 0 2).setS 1 4) d1013 = true := rfl
private def d1011_l4 : List DesubTree := d1013 :: d1011_l5
private theorem d1011_l4_ok : checkDesubChildren certSigmaS10Tbl h1008_st (A0.setP 0 2) 1 T 4 d1011_l4 = true := checkDesubChildren_cons_of d1013_ok d1011_l5_ok
private def d1014 : DesubTree := (DG 0 0)
private theorem d1014_ok : checkDesubTree certSigmaS10Tbl h1008_st ((A0.setP 0 2).setS 1 3) d1014 = true := rfl
private def d1011_l3 : List DesubTree := d1014 :: d1011_l4
private theorem d1011_l3_ok : checkDesubChildren certSigmaS10Tbl h1008_st (A0.setP 0 2) 1 T 3 d1011_l3 = true := checkDesubChildren_cons_of d1014_ok d1011_l4_ok
private def d1015 : DesubTree := (DG 0 0)
private theorem d1015_ok : checkDesubTree certSigmaS10Tbl h1008_st ((A0.setP 0 2).setS 1 2) d1015 = true := rfl
private def d1011_l2 : List DesubTree := d1015 :: d1011_l3
private theorem d1011_l2_ok : checkDesubChildren certSigmaS10Tbl h1008_st (A0.setP 0 2) 1 T 2 d1011_l2 = true := checkDesubChildren_cons_of d1015_ok d1011_l3_ok
private def d1016 : DesubTree := (DG 0 0)
private theorem d1016_ok : checkDesubTree certSigmaS10Tbl h1008_st ((A0.setP 0 2).setS 1 1) d1016 = true := rfl
private def d1011_l1 : List DesubTree := d1016 :: d1011_l2
private theorem d1011_l1_ok : checkDesubChildren certSigmaS10Tbl h1008_st (A0.setP 0 2) 1 T 1 d1011_l1 = true := checkDesubChildren_cons_of d1016_ok d1011_l2_ok
private def d1017 : DesubTree := (DG 0 0)
private theorem d1017_ok : checkDesubTree certSigmaS10Tbl h1008_st ((A0.setP 0 2).setS 1 0) d1017 = true := rfl
private def d1011_l0 : List DesubTree := d1017 :: d1011_l1
private theorem d1011_l0_ok : checkDesubChildren certSigmaS10Tbl h1008_st (A0.setP 0 2) 1 T 0 d1011_l0 = true := checkDesubChildren_cons_of d1017_ok d1011_l1_ok
private def d1011 : DesubTree := BS 1 d1011_l0
private theorem d1011_ok : checkDesubTree certSigmaS10Tbl h1008_st (A0.setP 0 2) d1011 = true := checkDesubTree_branchS_of rfl d1011_l0_ok
private def d1009_l2 : List DesubTree := d1011 :: d1009_l3
private theorem d1009_l2_ok : checkDesubChildren certSigmaS10Tbl h1008_st A0 0 F 2 d1009_l2 = true := checkDesubChildren_cons_of d1011_ok d1009_l3_ok
private def d1018 : DesubTree := (DR 6)
private theorem d1018_ok : checkDesubTree certSigmaS10Tbl h1008_st (A0.setP 0 1) d1018 = true := rfl
private def d1009_l1 : List DesubTree := d1018 :: d1009_l2
private theorem d1009_l1_ok : checkDesubChildren certSigmaS10Tbl h1008_st A0 0 F 1 d1009_l1 = true := checkDesubChildren_cons_of d1018_ok d1009_l2_ok
private def d1019 : DesubTree := (DR 6)
private theorem d1019_ok : checkDesubTree certSigmaS10Tbl h1008_st (A0.setP 0 0) d1019 = true := rfl
private def d1009_l0 : List DesubTree := d1019 :: d1009_l1
private theorem d1009_l0_ok : checkDesubChildren certSigmaS10Tbl h1008_st A0 0 F 0 d1009_l0 = true := checkDesubChildren_cons_of d1019_ok d1009_l1_ok
private def d1009 : DesubTree := BP 0 d1009_l0
private theorem d1009_ok : checkDesubTree certSigmaS10Tbl h1008_st A0 d1009 = true := checkDesubTree_branchP_of rfl d1009_l0_ok
private def h1008 : HereWit := HD d1009
private theorem h1008_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T] h1008 = true := checkHereWit_deadDesub_of (st' := h1008_st) rfl d1009_ok
private def h1021 : HereWit := (HS (SW 520 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h1021_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F] h1021 = true := rfl
private def h1023 : HereWit := (HS (SW 521 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))
private theorem h1023_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,F] h1023 = true := rfl
private def t1024 : ShortTree := PF
private theorem t1024_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,F] t1024 = true := rfl
private def h1026_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [3] [] [T,T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F,T,F,F,T]] [] [])] 3)
private def d1027_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d1027_tl_ok : checkDesubChildren certSigmaS10Tbl h1026_st A0 0 F 3 d1027_tl = true := rfl
private def d1028_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1028_tl_ok : checkDesubChildren certSigmaS10Tbl h1026_st (A0.setP 0 2) 1 T 9 d1028_tl = true := rfl
private def d1029 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1029_ok : checkDesubTree certSigmaS10Tbl h1026_st ((A0.setP 0 2).setS 1 8) d1029 = true := rfl
private def d1028_l8 : List DesubTree := d1029 :: d1028_tl
private theorem d1028_l8_ok : checkDesubChildren certSigmaS10Tbl h1026_st (A0.setP 0 2) 1 T 8 d1028_l8 = true := checkDesubChildren_cons_of d1029_ok d1028_tl_ok
private def d1030 : DesubTree := (DG 0 0)
private theorem d1030_ok : checkDesubTree certSigmaS10Tbl h1026_st ((A0.setP 0 2).setS 1 7) d1030 = true := rfl
private def d1028_l7 : List DesubTree := d1030 :: d1028_l8
private theorem d1028_l7_ok : checkDesubChildren certSigmaS10Tbl h1026_st (A0.setP 0 2) 1 T 7 d1028_l7 = true := checkDesubChildren_cons_of d1030_ok d1028_l8_ok
private def d1031 : DesubTree := (DG 0 0)
private theorem d1031_ok : checkDesubTree certSigmaS10Tbl h1026_st ((A0.setP 0 2).setS 1 6) d1031 = true := rfl
private def d1028_l6 : List DesubTree := d1031 :: d1028_l7
private theorem d1028_l6_ok : checkDesubChildren certSigmaS10Tbl h1026_st (A0.setP 0 2) 1 T 6 d1028_l6 = true := checkDesubChildren_cons_of d1031_ok d1028_l7_ok
private def d1032 : DesubTree := (DG 0 0)
private theorem d1032_ok : checkDesubTree certSigmaS10Tbl h1026_st ((A0.setP 0 2).setS 1 5) d1032 = true := rfl
private def d1028_l5 : List DesubTree := d1032 :: d1028_l6
private theorem d1028_l5_ok : checkDesubChildren certSigmaS10Tbl h1026_st (A0.setP 0 2) 1 T 5 d1028_l5 = true := checkDesubChildren_cons_of d1032_ok d1028_l6_ok
private def d1033 : DesubTree := (DG 0 0)
private theorem d1033_ok : checkDesubTree certSigmaS10Tbl h1026_st ((A0.setP 0 2).setS 1 4) d1033 = true := rfl
private def d1028_l4 : List DesubTree := d1033 :: d1028_l5
private theorem d1028_l4_ok : checkDesubChildren certSigmaS10Tbl h1026_st (A0.setP 0 2) 1 T 4 d1028_l4 = true := checkDesubChildren_cons_of d1033_ok d1028_l5_ok
private def d1034 : DesubTree := (DG 0 0)
private theorem d1034_ok : checkDesubTree certSigmaS10Tbl h1026_st ((A0.setP 0 2).setS 1 3) d1034 = true := rfl
private def d1028_l3 : List DesubTree := d1034 :: d1028_l4
private theorem d1028_l3_ok : checkDesubChildren certSigmaS10Tbl h1026_st (A0.setP 0 2) 1 T 3 d1028_l3 = true := checkDesubChildren_cons_of d1034_ok d1028_l4_ok
private def d1035 : DesubTree := (DG 0 0)
private theorem d1035_ok : checkDesubTree certSigmaS10Tbl h1026_st ((A0.setP 0 2).setS 1 2) d1035 = true := rfl
private def d1028_l2 : List DesubTree := d1035 :: d1028_l3
private theorem d1028_l2_ok : checkDesubChildren certSigmaS10Tbl h1026_st (A0.setP 0 2) 1 T 2 d1028_l2 = true := checkDesubChildren_cons_of d1035_ok d1028_l3_ok
private def d1036 : DesubTree := (DG 0 0)
private theorem d1036_ok : checkDesubTree certSigmaS10Tbl h1026_st ((A0.setP 0 2).setS 1 1) d1036 = true := rfl
private def d1028_l1 : List DesubTree := d1036 :: d1028_l2
private theorem d1028_l1_ok : checkDesubChildren certSigmaS10Tbl h1026_st (A0.setP 0 2) 1 T 1 d1028_l1 = true := checkDesubChildren_cons_of d1036_ok d1028_l2_ok
private def d1037 : DesubTree := (DG 0 0)
private theorem d1037_ok : checkDesubTree certSigmaS10Tbl h1026_st ((A0.setP 0 2).setS 1 0) d1037 = true := rfl
private def d1028_l0 : List DesubTree := d1037 :: d1028_l1
private theorem d1028_l0_ok : checkDesubChildren certSigmaS10Tbl h1026_st (A0.setP 0 2) 1 T 0 d1028_l0 = true := checkDesubChildren_cons_of d1037_ok d1028_l1_ok
private def d1028 : DesubTree := BS 1 d1028_l0
private theorem d1028_ok : checkDesubTree certSigmaS10Tbl h1026_st (A0.setP 0 2) d1028 = true := checkDesubTree_branchS_of rfl d1028_l0_ok
private def d1027_l2 : List DesubTree := d1028 :: d1027_tl
private theorem d1027_l2_ok : checkDesubChildren certSigmaS10Tbl h1026_st A0 0 F 2 d1027_l2 = true := checkDesubChildren_cons_of d1028_ok d1027_tl_ok
private def d1038 : DesubTree := (DR 6)
private theorem d1038_ok : checkDesubTree certSigmaS10Tbl h1026_st (A0.setP 0 1) d1038 = true := rfl
private def d1027_l1 : List DesubTree := d1038 :: d1027_l2
private theorem d1027_l1_ok : checkDesubChildren certSigmaS10Tbl h1026_st A0 0 F 1 d1027_l1 = true := checkDesubChildren_cons_of d1038_ok d1027_l2_ok
private def d1039 : DesubTree := (DR 6)
private theorem d1039_ok : checkDesubTree certSigmaS10Tbl h1026_st (A0.setP 0 0) d1039 = true := rfl
private def d1027_l0 : List DesubTree := d1039 :: d1027_l1
private theorem d1027_l0_ok : checkDesubChildren certSigmaS10Tbl h1026_st A0 0 F 0 d1027_l0 = true := checkDesubChildren_cons_of d1039_ok d1027_l1_ok
private def d1027 : DesubTree := BP 0 d1027_l0
private theorem d1027_ok : checkDesubTree certSigmaS10Tbl h1026_st A0 d1027 = true := checkDesubTree_branchP_of rfl d1027_l0_ok
private def h1026 : HereWit := HD d1027
private theorem h1026_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,F,T] h1026 = true := checkHereWit_deadDesub_of (st' := h1026_st) rfl d1027_ok
private def h1041 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h1041_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,F,T,F] h1041 = true := rfl
private def t1042 : ShortTree := PF
private theorem t1042_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,F,F] t1042 = true := rfl
private def h1044_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [3] [] [T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F,T,F,F,T,F,T]] [] [])] 3)
private def d1045_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d1045_tl_ok : checkDesubChildren certSigmaS10Tbl h1044_st A0 0 T 7 d1045_tl = true := rfl
private def d1046_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1046_tl_ok : checkDesubChildren certSigmaS10Tbl h1044_st (A0.setS 0 6) 1 F 4 d1046_tl = true := rfl
private def d1047 : DesubTree := (DG 0 1)
private theorem d1047_ok : checkDesubTree certSigmaS10Tbl h1044_st ((A0.setS 0 6).setP 1 3) d1047 = true := rfl
private def d1046_l3 : List DesubTree := d1047 :: d1046_tl
private theorem d1046_l3_ok : checkDesubChildren certSigmaS10Tbl h1044_st (A0.setS 0 6) 1 F 3 d1046_l3 = true := checkDesubChildren_cons_of d1047_ok d1046_tl_ok
private def d1048 : DesubTree := (DG 0 1)
private theorem d1048_ok : checkDesubTree certSigmaS10Tbl h1044_st ((A0.setS 0 6).setP 1 2) d1048 = true := rfl
private def d1046_l2 : List DesubTree := d1048 :: d1046_l3
private theorem d1046_l2_ok : checkDesubChildren certSigmaS10Tbl h1044_st (A0.setS 0 6) 1 F 2 d1046_l2 = true := checkDesubChildren_cons_of d1048_ok d1046_l3_ok
private def d1049 : DesubTree := (DG 0 1)
private theorem d1049_ok : checkDesubTree certSigmaS10Tbl h1044_st ((A0.setS 0 6).setP 1 1) d1049 = true := rfl
private def d1046_l1 : List DesubTree := d1049 :: d1046_l2
private theorem d1046_l1_ok : checkDesubChildren certSigmaS10Tbl h1044_st (A0.setS 0 6) 1 F 1 d1046_l1 = true := checkDesubChildren_cons_of d1049_ok d1046_l2_ok
private def d1050 : DesubTree := (DG 0 1)
private theorem d1050_ok : checkDesubTree certSigmaS10Tbl h1044_st ((A0.setS 0 6).setP 1 0) d1050 = true := rfl
private def d1046_l0 : List DesubTree := d1050 :: d1046_l1
private theorem d1046_l0_ok : checkDesubChildren certSigmaS10Tbl h1044_st (A0.setS 0 6) 1 F 0 d1046_l0 = true := checkDesubChildren_cons_of d1050_ok d1046_l1_ok
private def d1046 : DesubTree := BP 1 d1046_l0
private theorem d1046_ok : checkDesubTree certSigmaS10Tbl h1044_st (A0.setS 0 6) d1046 = true := checkDesubTree_branchP_of rfl d1046_l0_ok
private def d1045_l6 : List DesubTree := d1046 :: d1045_tl
private theorem d1045_l6_ok : checkDesubChildren certSigmaS10Tbl h1044_st A0 0 T 6 d1045_l6 = true := checkDesubChildren_cons_of d1046_ok d1045_tl_ok
private def d1051 : DesubTree := (DL 6)
private theorem d1051_ok : checkDesubTree certSigmaS10Tbl h1044_st (A0.setS 0 5) d1051 = true := rfl
private def d1045_l5 : List DesubTree := d1051 :: d1045_l6
private theorem d1045_l5_ok : checkDesubChildren certSigmaS10Tbl h1044_st A0 0 T 5 d1045_l5 = true := checkDesubChildren_cons_of d1051_ok d1045_l6_ok
private def d1052 : DesubTree := (DL 6)
private theorem d1052_ok : checkDesubTree certSigmaS10Tbl h1044_st (A0.setS 0 4) d1052 = true := rfl
private def d1045_l4 : List DesubTree := d1052 :: d1045_l5
private theorem d1045_l4_ok : checkDesubChildren certSigmaS10Tbl h1044_st A0 0 T 4 d1045_l4 = true := checkDesubChildren_cons_of d1052_ok d1045_l5_ok
private def d1053 : DesubTree := (DL 6)
private theorem d1053_ok : checkDesubTree certSigmaS10Tbl h1044_st (A0.setS 0 3) d1053 = true := rfl
private def d1045_l3 : List DesubTree := d1053 :: d1045_l4
private theorem d1045_l3_ok : checkDesubChildren certSigmaS10Tbl h1044_st A0 0 T 3 d1045_l3 = true := checkDesubChildren_cons_of d1053_ok d1045_l4_ok
private def d1054 : DesubTree := (DL 6)
private theorem d1054_ok : checkDesubTree certSigmaS10Tbl h1044_st (A0.setS 0 2) d1054 = true := rfl
private def d1045_l2 : List DesubTree := d1054 :: d1045_l3
private theorem d1045_l2_ok : checkDesubChildren certSigmaS10Tbl h1044_st A0 0 T 2 d1045_l2 = true := checkDesubChildren_cons_of d1054_ok d1045_l3_ok
private def d1055 : DesubTree := (DL 6)
private theorem d1055_ok : checkDesubTree certSigmaS10Tbl h1044_st (A0.setS 0 1) d1055 = true := rfl
private def d1045_l1 : List DesubTree := d1055 :: d1045_l2
private theorem d1045_l1_ok : checkDesubChildren certSigmaS10Tbl h1044_st A0 0 T 1 d1045_l1 = true := checkDesubChildren_cons_of d1055_ok d1045_l2_ok
private def d1056 : DesubTree := (DL 6)
private theorem d1056_ok : checkDesubTree certSigmaS10Tbl h1044_st (A0.setS 0 0) d1056 = true := rfl
private def d1045_l0 : List DesubTree := d1056 :: d1045_l1
private theorem d1045_l0_ok : checkDesubChildren certSigmaS10Tbl h1044_st A0 0 T 0 d1045_l0 = true := checkDesubChildren_cons_of d1056_ok d1045_l1_ok
private def d1045 : DesubTree := BS 0 d1045_l0
private theorem d1045_ok : checkDesubTree certSigmaS10Tbl h1044_st A0 d1045 = true := checkDesubTree_branchS_of rfl d1045_l0_ok
private def h1044 : HereWit := HD d1045
private theorem h1044_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,F,T,F,T] h1044 = true := checkHereWit_deadDesub_of (st' := h1044_st) rfl d1045_ok
private def t1057 : ShortTree := PF
private theorem t1057_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,F,T,F] t1057 = true := rfl
private def h1059 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h1059_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,F,T,F,T,T] h1059 = true := rfl
private def h1061_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [3] [] [T,T,F,F,T,F,F,T,F,T,T,F] [T,T,F,F,T,F,F,T,F,T,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] [])] 3)
private def d1062_tl : List DesubTree := [(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d1062_tl_ok : checkDesubChildren certSigmaS10Tbl h1061_st A0 0 F 3 d1062_tl = true := rfl
private def d1063_tl : List DesubTree := [(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1063_tl_ok : checkDesubChildren certSigmaS10Tbl h1061_st (A0.setP 0 2) 1 T 9 d1063_tl = true := rfl
private def d1064 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d1064_ok : checkDesubTree certSigmaS10Tbl h1061_st ((A0.setP 0 2).setS 1 8) d1064 = true := rfl
private def d1063_l8 : List DesubTree := d1064 :: d1063_tl
private theorem d1063_l8_ok : checkDesubChildren certSigmaS10Tbl h1061_st (A0.setP 0 2) 1 T 8 d1063_l8 = true := checkDesubChildren_cons_of d1064_ok d1063_tl_ok
private def d1065 : DesubTree := (DG 0 0)
private theorem d1065_ok : checkDesubTree certSigmaS10Tbl h1061_st ((A0.setP 0 2).setS 1 7) d1065 = true := rfl
private def d1063_l7 : List DesubTree := d1065 :: d1063_l8
private theorem d1063_l7_ok : checkDesubChildren certSigmaS10Tbl h1061_st (A0.setP 0 2) 1 T 7 d1063_l7 = true := checkDesubChildren_cons_of d1065_ok d1063_l8_ok
private def d1066 : DesubTree := (DG 0 0)
private theorem d1066_ok : checkDesubTree certSigmaS10Tbl h1061_st ((A0.setP 0 2).setS 1 6) d1066 = true := rfl
private def d1063_l6 : List DesubTree := d1066 :: d1063_l7
private theorem d1063_l6_ok : checkDesubChildren certSigmaS10Tbl h1061_st (A0.setP 0 2) 1 T 6 d1063_l6 = true := checkDesubChildren_cons_of d1066_ok d1063_l7_ok
private def d1067 : DesubTree := (DG 0 0)
private theorem d1067_ok : checkDesubTree certSigmaS10Tbl h1061_st ((A0.setP 0 2).setS 1 5) d1067 = true := rfl
private def d1063_l5 : List DesubTree := d1067 :: d1063_l6
private theorem d1063_l5_ok : checkDesubChildren certSigmaS10Tbl h1061_st (A0.setP 0 2) 1 T 5 d1063_l5 = true := checkDesubChildren_cons_of d1067_ok d1063_l6_ok
private def d1068 : DesubTree := (DG 0 0)
private theorem d1068_ok : checkDesubTree certSigmaS10Tbl h1061_st ((A0.setP 0 2).setS 1 4) d1068 = true := rfl
private def d1063_l4 : List DesubTree := d1068 :: d1063_l5
private theorem d1063_l4_ok : checkDesubChildren certSigmaS10Tbl h1061_st (A0.setP 0 2) 1 T 4 d1063_l4 = true := checkDesubChildren_cons_of d1068_ok d1063_l5_ok
private def d1069 : DesubTree := (DG 0 0)
private theorem d1069_ok : checkDesubTree certSigmaS10Tbl h1061_st ((A0.setP 0 2).setS 1 3) d1069 = true := rfl
private def d1063_l3 : List DesubTree := d1069 :: d1063_l4
private theorem d1063_l3_ok : checkDesubChildren certSigmaS10Tbl h1061_st (A0.setP 0 2) 1 T 3 d1063_l3 = true := checkDesubChildren_cons_of d1069_ok d1063_l4_ok
private def d1070 : DesubTree := (DG 0 0)
private theorem d1070_ok : checkDesubTree certSigmaS10Tbl h1061_st ((A0.setP 0 2).setS 1 2) d1070 = true := rfl
private def d1063_l2 : List DesubTree := d1070 :: d1063_l3
private theorem d1063_l2_ok : checkDesubChildren certSigmaS10Tbl h1061_st (A0.setP 0 2) 1 T 2 d1063_l2 = true := checkDesubChildren_cons_of d1070_ok d1063_l3_ok
private def d1071 : DesubTree := (DG 0 0)
private theorem d1071_ok : checkDesubTree certSigmaS10Tbl h1061_st ((A0.setP 0 2).setS 1 1) d1071 = true := rfl
private def d1063_l1 : List DesubTree := d1071 :: d1063_l2
private theorem d1063_l1_ok : checkDesubChildren certSigmaS10Tbl h1061_st (A0.setP 0 2) 1 T 1 d1063_l1 = true := checkDesubChildren_cons_of d1071_ok d1063_l2_ok
private def d1072 : DesubTree := (DG 0 0)
private theorem d1072_ok : checkDesubTree certSigmaS10Tbl h1061_st ((A0.setP 0 2).setS 1 0) d1072 = true := rfl
private def d1063_l0 : List DesubTree := d1072 :: d1063_l1
private theorem d1063_l0_ok : checkDesubChildren certSigmaS10Tbl h1061_st (A0.setP 0 2) 1 T 0 d1063_l0 = true := checkDesubChildren_cons_of d1072_ok d1063_l1_ok
private def d1063 : DesubTree := BS 1 d1063_l0
private theorem d1063_ok : checkDesubTree certSigmaS10Tbl h1061_st (A0.setP 0 2) d1063 = true := checkDesubTree_branchS_of rfl d1063_l0_ok
private def d1062_l2 : List DesubTree := d1063 :: d1062_tl
private theorem d1062_l2_ok : checkDesubChildren certSigmaS10Tbl h1061_st A0 0 F 2 d1062_l2 = true := checkDesubChildren_cons_of d1063_ok d1062_tl_ok
private def d1073 : DesubTree := (DR 6)
private theorem d1073_ok : checkDesubTree certSigmaS10Tbl h1061_st (A0.setP 0 1) d1073 = true := rfl
private def d1062_l1 : List DesubTree := d1073 :: d1062_l2
private theorem d1062_l1_ok : checkDesubChildren certSigmaS10Tbl h1061_st A0 0 F 1 d1062_l1 = true := checkDesubChildren_cons_of d1073_ok d1062_l2_ok
private def d1074 : DesubTree := (DR 6)
private theorem d1074_ok : checkDesubTree certSigmaS10Tbl h1061_st (A0.setP 0 0) d1074 = true := rfl
private def d1062_l0 : List DesubTree := d1074 :: d1062_l1
private theorem d1062_l0_ok : checkDesubChildren certSigmaS10Tbl h1061_st A0 0 F 0 d1062_l0 = true := checkDesubChildren_cons_of d1074_ok d1062_l1_ok
private def d1062 : DesubTree := BP 0 d1062_l0
private theorem d1062_ok : checkDesubTree certSigmaS10Tbl h1061_st A0 d1062 = true := checkDesubTree_branchP_of rfl d1062_l0_ok
private def h1061 : HereWit := HD d1062
private theorem h1061_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,F,T,F,T,T,F] h1061 = true := checkHereWit_deadDesub_of (st' := h1061_st) rfl d1062_ok
private def t1060 : ShortTree := SL h1061
private theorem t1060_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,F,T,T,F] t1060 = true := checkShortTree_leaf_of rfl h1061_ok
private def t1075 : ShortTree := PF
private theorem t1075_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,F,T,T,T] t1075 = true := rfl
private def t1058 : ShortTree := SN (some h1059) t1060 t1075
private theorem t1058_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,F,T,T] t1058 = true := checkShortTree_node_of h1059_ok t1060_ok t1075_ok
private def t1043 : ShortTree := SN (some h1044) t1057 t1058
private theorem t1043_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,F,T] t1043 = true := checkShortTree_node_of h1044_ok t1057_ok t1058_ok
private def t1040 : ShortTree := SN (some h1041) t1042 t1043
private theorem t1040_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,F] t1040 = true := checkShortTree_node_of h1041_ok t1042_ok t1043_ok
private def h1077 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h1077_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,F,T,T] h1077 = true := rfl
private def h1079 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h1079_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,F,T,T,F] h1079 = true := rfl
private def h1081_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F] [T,T,F,F,T,F,F,T,T,F,F]),(SF [3] [] [T,T,F,F,T,F,F,T,T,F,F] [T,T,F,F,T,F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F,T,F,F,T,T,F,F]] [] [])] 3)
private def d1082_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d1082_tl_ok : checkDesubChildren certSigmaS10Tbl h1081_st A0 0 T 7 d1082_tl = true := rfl
private def d1083_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1083_tl_ok : checkDesubChildren certSigmaS10Tbl h1081_st (A0.setS 0 6) 1 F 4 d1083_tl = true := rfl
private def d1084 : DesubTree := (DG 0 1)
private theorem d1084_ok : checkDesubTree certSigmaS10Tbl h1081_st ((A0.setS 0 6).setP 1 3) d1084 = true := rfl
private def d1083_l3 : List DesubTree := d1084 :: d1083_tl
private theorem d1083_l3_ok : checkDesubChildren certSigmaS10Tbl h1081_st (A0.setS 0 6) 1 F 3 d1083_l3 = true := checkDesubChildren_cons_of d1084_ok d1083_tl_ok
private def d1085 : DesubTree := (DG 0 1)
private theorem d1085_ok : checkDesubTree certSigmaS10Tbl h1081_st ((A0.setS 0 6).setP 1 2) d1085 = true := rfl
private def d1083_l2 : List DesubTree := d1085 :: d1083_l3
private theorem d1083_l2_ok : checkDesubChildren certSigmaS10Tbl h1081_st (A0.setS 0 6) 1 F 2 d1083_l2 = true := checkDesubChildren_cons_of d1085_ok d1083_l3_ok
private def d1086 : DesubTree := (DG 0 1)
private theorem d1086_ok : checkDesubTree certSigmaS10Tbl h1081_st ((A0.setS 0 6).setP 1 1) d1086 = true := rfl
private def d1083_l1 : List DesubTree := d1086 :: d1083_l2
private theorem d1083_l1_ok : checkDesubChildren certSigmaS10Tbl h1081_st (A0.setS 0 6) 1 F 1 d1083_l1 = true := checkDesubChildren_cons_of d1086_ok d1083_l2_ok
private def d1087 : DesubTree := (DG 0 1)
private theorem d1087_ok : checkDesubTree certSigmaS10Tbl h1081_st ((A0.setS 0 6).setP 1 0) d1087 = true := rfl
private def d1083_l0 : List DesubTree := d1087 :: d1083_l1
private theorem d1083_l0_ok : checkDesubChildren certSigmaS10Tbl h1081_st (A0.setS 0 6) 1 F 0 d1083_l0 = true := checkDesubChildren_cons_of d1087_ok d1083_l1_ok
private def d1083 : DesubTree := BP 1 d1083_l0
private theorem d1083_ok : checkDesubTree certSigmaS10Tbl h1081_st (A0.setS 0 6) d1083 = true := checkDesubTree_branchP_of rfl d1083_l0_ok
private def d1082_l6 : List DesubTree := d1083 :: d1082_tl
private theorem d1082_l6_ok : checkDesubChildren certSigmaS10Tbl h1081_st A0 0 T 6 d1082_l6 = true := checkDesubChildren_cons_of d1083_ok d1082_tl_ok
private def d1088 : DesubTree := (DL 6)
private theorem d1088_ok : checkDesubTree certSigmaS10Tbl h1081_st (A0.setS 0 5) d1088 = true := rfl
private def d1082_l5 : List DesubTree := d1088 :: d1082_l6
private theorem d1082_l5_ok : checkDesubChildren certSigmaS10Tbl h1081_st A0 0 T 5 d1082_l5 = true := checkDesubChildren_cons_of d1088_ok d1082_l6_ok
private def d1089 : DesubTree := (DL 6)
private theorem d1089_ok : checkDesubTree certSigmaS10Tbl h1081_st (A0.setS 0 4) d1089 = true := rfl
private def d1082_l4 : List DesubTree := d1089 :: d1082_l5
private theorem d1082_l4_ok : checkDesubChildren certSigmaS10Tbl h1081_st A0 0 T 4 d1082_l4 = true := checkDesubChildren_cons_of d1089_ok d1082_l5_ok
private def d1090 : DesubTree := (DL 6)
private theorem d1090_ok : checkDesubTree certSigmaS10Tbl h1081_st (A0.setS 0 3) d1090 = true := rfl
private def d1082_l3 : List DesubTree := d1090 :: d1082_l4
private theorem d1082_l3_ok : checkDesubChildren certSigmaS10Tbl h1081_st A0 0 T 3 d1082_l3 = true := checkDesubChildren_cons_of d1090_ok d1082_l4_ok
private def d1091 : DesubTree := (DL 6)
private theorem d1091_ok : checkDesubTree certSigmaS10Tbl h1081_st (A0.setS 0 2) d1091 = true := rfl
private def d1082_l2 : List DesubTree := d1091 :: d1082_l3
private theorem d1082_l2_ok : checkDesubChildren certSigmaS10Tbl h1081_st A0 0 T 2 d1082_l2 = true := checkDesubChildren_cons_of d1091_ok d1082_l3_ok
private def d1092 : DesubTree := (DL 6)
private theorem d1092_ok : checkDesubTree certSigmaS10Tbl h1081_st (A0.setS 0 1) d1092 = true := rfl
private def d1082_l1 : List DesubTree := d1092 :: d1082_l2
private theorem d1082_l1_ok : checkDesubChildren certSigmaS10Tbl h1081_st A0 0 T 1 d1082_l1 = true := checkDesubChildren_cons_of d1092_ok d1082_l2_ok
private def d1093 : DesubTree := (DL 6)
private theorem d1093_ok : checkDesubTree certSigmaS10Tbl h1081_st (A0.setS 0 0) d1093 = true := rfl
private def d1082_l0 : List DesubTree := d1093 :: d1082_l1
private theorem d1082_l0_ok : checkDesubChildren certSigmaS10Tbl h1081_st A0 0 T 0 d1082_l0 = true := checkDesubChildren_cons_of d1093_ok d1082_l1_ok
private def d1082 : DesubTree := BS 0 d1082_l0
private theorem d1082_ok : checkDesubTree certSigmaS10Tbl h1081_st A0 d1082 = true := checkDesubTree_branchS_of rfl d1082_l0_ok
private def h1081 : HereWit := HD d1082
private theorem h1081_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,F,T,T,F,F] h1081 = true := checkHereWit_deadDesub_of (st' := h1081_st) rfl d1082_ok
private def t1094 : ShortTree := PF
private theorem t1094_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,T,F,F,F] t1094 = true := rfl
private def t1095 : ShortTree := (SL (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t1095_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,T,F,F,T] t1095 = true := rfl
private def t1080 : ShortTree := SN (some h1081) t1094 t1095
private theorem t1080_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,T,F,F] t1080 = true := checkShortTree_node_of h1081_ok t1094_ok t1095_ok
private def t1096 : ShortTree := PF
private theorem t1096_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,T,F,T] t1096 = true := rfl
private def t1078 : ShortTree := SN (some h1079) t1080 t1096
private theorem t1078_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,T,F] t1078 = true := checkShortTree_node_of h1079_ok t1080_ok t1096_ok
private def t1097 : ShortTree := PF
private theorem t1097_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,T,T] t1097 = true := rfl
private def t1076 : ShortTree := SN (some h1077) t1078 t1097
private theorem t1076_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T,T] t1076 = true := checkShortTree_node_of h1077_ok t1078_ok t1097_ok
private def t1025 : ShortTree := SN (some h1026) t1040 t1076
private theorem t1025_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F,T] t1025 = true := checkShortTree_node_of h1026_ok t1040_ok t1076_ok
private def t1022 : ShortTree := SN (some h1023) t1024 t1025
private theorem t1022_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,F] t1022 = true := checkShortTree_node_of h1023_ok t1024_ok t1025_ok
private def h1099_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [3] [] [T,T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F,T,F,T]] [] [])] 3)
private def d1100_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d1100_tl_ok : checkDesubChildren certSigmaS10Tbl h1099_st A0 0 T 7 d1100_tl = true := rfl
private def d1101_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1101_tl_ok : checkDesubChildren certSigmaS10Tbl h1099_st (A0.setS 0 6) 1 F 4 d1101_tl = true := rfl
private def d1102 : DesubTree := (DG 0 1)
private theorem d1102_ok : checkDesubTree certSigmaS10Tbl h1099_st ((A0.setS 0 6).setP 1 3) d1102 = true := rfl
private def d1101_l3 : List DesubTree := d1102 :: d1101_tl
private theorem d1101_l3_ok : checkDesubChildren certSigmaS10Tbl h1099_st (A0.setS 0 6) 1 F 3 d1101_l3 = true := checkDesubChildren_cons_of d1102_ok d1101_tl_ok
private def d1103 : DesubTree := (DG 0 1)
private theorem d1103_ok : checkDesubTree certSigmaS10Tbl h1099_st ((A0.setS 0 6).setP 1 2) d1103 = true := rfl
private def d1101_l2 : List DesubTree := d1103 :: d1101_l3
private theorem d1101_l2_ok : checkDesubChildren certSigmaS10Tbl h1099_st (A0.setS 0 6) 1 F 2 d1101_l2 = true := checkDesubChildren_cons_of d1103_ok d1101_l3_ok
private def d1104 : DesubTree := (DG 0 1)
private theorem d1104_ok : checkDesubTree certSigmaS10Tbl h1099_st ((A0.setS 0 6).setP 1 1) d1104 = true := rfl
private def d1101_l1 : List DesubTree := d1104 :: d1101_l2
private theorem d1101_l1_ok : checkDesubChildren certSigmaS10Tbl h1099_st (A0.setS 0 6) 1 F 1 d1101_l1 = true := checkDesubChildren_cons_of d1104_ok d1101_l2_ok
private def d1105 : DesubTree := (DG 0 1)
private theorem d1105_ok : checkDesubTree certSigmaS10Tbl h1099_st ((A0.setS 0 6).setP 1 0) d1105 = true := rfl
private def d1101_l0 : List DesubTree := d1105 :: d1101_l1
private theorem d1101_l0_ok : checkDesubChildren certSigmaS10Tbl h1099_st (A0.setS 0 6) 1 F 0 d1101_l0 = true := checkDesubChildren_cons_of d1105_ok d1101_l1_ok
private def d1101 : DesubTree := BP 1 d1101_l0
private theorem d1101_ok : checkDesubTree certSigmaS10Tbl h1099_st (A0.setS 0 6) d1101 = true := checkDesubTree_branchP_of rfl d1101_l0_ok
private def d1100_l6 : List DesubTree := d1101 :: d1100_tl
private theorem d1100_l6_ok : checkDesubChildren certSigmaS10Tbl h1099_st A0 0 T 6 d1100_l6 = true := checkDesubChildren_cons_of d1101_ok d1100_tl_ok
private def d1106 : DesubTree := (DL 6)
private theorem d1106_ok : checkDesubTree certSigmaS10Tbl h1099_st (A0.setS 0 5) d1106 = true := rfl
private def d1100_l5 : List DesubTree := d1106 :: d1100_l6
private theorem d1100_l5_ok : checkDesubChildren certSigmaS10Tbl h1099_st A0 0 T 5 d1100_l5 = true := checkDesubChildren_cons_of d1106_ok d1100_l6_ok
private def d1107 : DesubTree := (DL 6)
private theorem d1107_ok : checkDesubTree certSigmaS10Tbl h1099_st (A0.setS 0 4) d1107 = true := rfl
private def d1100_l4 : List DesubTree := d1107 :: d1100_l5
private theorem d1100_l4_ok : checkDesubChildren certSigmaS10Tbl h1099_st A0 0 T 4 d1100_l4 = true := checkDesubChildren_cons_of d1107_ok d1100_l5_ok
private def d1108 : DesubTree := (DL 6)
private theorem d1108_ok : checkDesubTree certSigmaS10Tbl h1099_st (A0.setS 0 3) d1108 = true := rfl
private def d1100_l3 : List DesubTree := d1108 :: d1100_l4
private theorem d1100_l3_ok : checkDesubChildren certSigmaS10Tbl h1099_st A0 0 T 3 d1100_l3 = true := checkDesubChildren_cons_of d1108_ok d1100_l4_ok
private def d1109 : DesubTree := (DL 6)
private theorem d1109_ok : checkDesubTree certSigmaS10Tbl h1099_st (A0.setS 0 2) d1109 = true := rfl
private def d1100_l2 : List DesubTree := d1109 :: d1100_l3
private theorem d1100_l2_ok : checkDesubChildren certSigmaS10Tbl h1099_st A0 0 T 2 d1100_l2 = true := checkDesubChildren_cons_of d1109_ok d1100_l3_ok
private def d1110 : DesubTree := (DL 6)
private theorem d1110_ok : checkDesubTree certSigmaS10Tbl h1099_st (A0.setS 0 1) d1110 = true := rfl
private def d1100_l1 : List DesubTree := d1110 :: d1100_l2
private theorem d1100_l1_ok : checkDesubChildren certSigmaS10Tbl h1099_st A0 0 T 1 d1100_l1 = true := checkDesubChildren_cons_of d1110_ok d1100_l2_ok
private def d1111 : DesubTree := (DL 6)
private theorem d1111_ok : checkDesubTree certSigmaS10Tbl h1099_st (A0.setS 0 0) d1111 = true := rfl
private def d1100_l0 : List DesubTree := d1111 :: d1100_l1
private theorem d1100_l0_ok : checkDesubChildren certSigmaS10Tbl h1099_st A0 0 T 0 d1100_l0 = true := checkDesubChildren_cons_of d1111_ok d1100_l1_ok
private def d1100 : DesubTree := BS 0 d1100_l0
private theorem d1100_ok : checkDesubTree certSigmaS10Tbl h1099_st A0 d1100 = true := checkDesubTree_branchS_of rfl d1100_l0_ok
private def h1099 : HereWit := HD d1100
private theorem h1099_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,T] h1099 = true := checkHereWit_deadDesub_of (st' := h1099_st) rfl d1100_ok
private def t1112 : ShortTree := PF
private theorem t1112_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T,F] t1112 = true := rfl
private def h1114 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h1114_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,T,T] h1114 = true := rfl
private def h1116 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h1116_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,T,T,F] h1116 = true := rfl
private def h1118 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h1118_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,T,T,F,F] h1118 = true := rfl
private def t1119 : ShortTree := PF
private theorem t1119_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T,T,F,F,F] t1119 = true := rfl
private def h1121 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6)]))
private theorem h1121_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,F,T,T,F,F,T] h1121 = true := rfl
private def t1122 : ShortTree := PF
private theorem t1122_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T,T,F,F,T,F] t1122 = true := rfl
private def t1123 : ShortTree := (SL (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)])))
private theorem t1123_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T,T,F,F,T,T] t1123 = true := rfl
private def t1120 : ShortTree := SN (some h1121) t1122 t1123
private theorem t1120_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T,T,F,F,T] t1120 = true := checkShortTree_node_of h1121_ok t1122_ok t1123_ok
private def t1117 : ShortTree := SN (some h1118) t1119 t1120
private theorem t1117_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T,T,F,F] t1117 = true := checkShortTree_node_of h1118_ok t1119_ok t1120_ok
private def t1124 : ShortTree := PF
private theorem t1124_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T,T,F,T] t1124 = true := rfl
private def t1115 : ShortTree := SN (some h1116) t1117 t1124
private theorem t1115_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T,T,F] t1115 = true := checkShortTree_node_of h1116_ok t1117_ok t1124_ok
private def t1125 : ShortTree := PF
private theorem t1125_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T,T,T] t1125 = true := rfl
private def t1113 : ShortTree := SN (some h1114) t1115 t1125
private theorem t1113_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T,T] t1113 = true := checkShortTree_node_of h1114_ok t1115_ok t1125_ok
private def t1098 : ShortTree := SN (some h1099) t1112 t1113
private theorem t1098_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F,T] t1098 = true := checkShortTree_node_of h1099_ok t1112_ok t1113_ok
private def t1020 : ShortTree := SN (some h1021) t1022 t1098
private theorem t1020_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,F] t1020 = true := checkShortTree_node_of h1021_ok t1022_ok t1098_ok
private def h1127 : HereWit := (HD (BS 0 [(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h1127_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,T] h1127 = true := rfl
private def h1129 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h1129_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,T,F] h1129 = true := rfl
private def h1131_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [3] [] [T,T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F,T,T,F,F]] [] [])] 3)
private def d1132_tl : List DesubTree := [(DL 6),(DL 6),(DL 6),(DL 6)]
private theorem d1132_tl_ok : checkDesubChildren certSigmaS10Tbl h1131_st A0 0 T 7 d1132_tl = true := rfl
private def d1133_tl : List DesubTree := [(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d1133_tl_ok : checkDesubChildren certSigmaS10Tbl h1131_st (A0.setS 0 6) 1 F 4 d1133_tl = true := rfl
private def d1134 : DesubTree := (DG 0 1)
private theorem d1134_ok : checkDesubTree certSigmaS10Tbl h1131_st ((A0.setS 0 6).setP 1 3) d1134 = true := rfl
private def d1133_l3 : List DesubTree := d1134 :: d1133_tl
private theorem d1133_l3_ok : checkDesubChildren certSigmaS10Tbl h1131_st (A0.setS 0 6) 1 F 3 d1133_l3 = true := checkDesubChildren_cons_of d1134_ok d1133_tl_ok
private def d1135 : DesubTree := (DG 0 1)
private theorem d1135_ok : checkDesubTree certSigmaS10Tbl h1131_st ((A0.setS 0 6).setP 1 2) d1135 = true := rfl
private def d1133_l2 : List DesubTree := d1135 :: d1133_l3
private theorem d1133_l2_ok : checkDesubChildren certSigmaS10Tbl h1131_st (A0.setS 0 6) 1 F 2 d1133_l2 = true := checkDesubChildren_cons_of d1135_ok d1133_l3_ok
private def d1136 : DesubTree := (DG 0 1)
private theorem d1136_ok : checkDesubTree certSigmaS10Tbl h1131_st ((A0.setS 0 6).setP 1 1) d1136 = true := rfl
private def d1133_l1 : List DesubTree := d1136 :: d1133_l2
private theorem d1133_l1_ok : checkDesubChildren certSigmaS10Tbl h1131_st (A0.setS 0 6) 1 F 1 d1133_l1 = true := checkDesubChildren_cons_of d1136_ok d1133_l2_ok
private def d1137 : DesubTree := (DG 0 1)
private theorem d1137_ok : checkDesubTree certSigmaS10Tbl h1131_st ((A0.setS 0 6).setP 1 0) d1137 = true := rfl
private def d1133_l0 : List DesubTree := d1137 :: d1133_l1
private theorem d1133_l0_ok : checkDesubChildren certSigmaS10Tbl h1131_st (A0.setS 0 6) 1 F 0 d1133_l0 = true := checkDesubChildren_cons_of d1137_ok d1133_l1_ok
private def d1133 : DesubTree := BP 1 d1133_l0
private theorem d1133_ok : checkDesubTree certSigmaS10Tbl h1131_st (A0.setS 0 6) d1133 = true := checkDesubTree_branchP_of rfl d1133_l0_ok
private def d1132_l6 : List DesubTree := d1133 :: d1132_tl
private theorem d1132_l6_ok : checkDesubChildren certSigmaS10Tbl h1131_st A0 0 T 6 d1132_l6 = true := checkDesubChildren_cons_of d1133_ok d1132_tl_ok
private def d1138 : DesubTree := (DL 6)
private theorem d1138_ok : checkDesubTree certSigmaS10Tbl h1131_st (A0.setS 0 5) d1138 = true := rfl
private def d1132_l5 : List DesubTree := d1138 :: d1132_l6
private theorem d1132_l5_ok : checkDesubChildren certSigmaS10Tbl h1131_st A0 0 T 5 d1132_l5 = true := checkDesubChildren_cons_of d1138_ok d1132_l6_ok
private def d1139 : DesubTree := (DL 6)
private theorem d1139_ok : checkDesubTree certSigmaS10Tbl h1131_st (A0.setS 0 4) d1139 = true := rfl
private def d1132_l4 : List DesubTree := d1139 :: d1132_l5
private theorem d1132_l4_ok : checkDesubChildren certSigmaS10Tbl h1131_st A0 0 T 4 d1132_l4 = true := checkDesubChildren_cons_of d1139_ok d1132_l5_ok
private def d1140 : DesubTree := (DL 6)
private theorem d1140_ok : checkDesubTree certSigmaS10Tbl h1131_st (A0.setS 0 3) d1140 = true := rfl
private def d1132_l3 : List DesubTree := d1140 :: d1132_l4
private theorem d1132_l3_ok : checkDesubChildren certSigmaS10Tbl h1131_st A0 0 T 3 d1132_l3 = true := checkDesubChildren_cons_of d1140_ok d1132_l4_ok
private def d1141 : DesubTree := (DL 6)
private theorem d1141_ok : checkDesubTree certSigmaS10Tbl h1131_st (A0.setS 0 2) d1141 = true := rfl
private def d1132_l2 : List DesubTree := d1141 :: d1132_l3
private theorem d1132_l2_ok : checkDesubChildren certSigmaS10Tbl h1131_st A0 0 T 2 d1132_l2 = true := checkDesubChildren_cons_of d1141_ok d1132_l3_ok
private def d1142 : DesubTree := (DL 6)
private theorem d1142_ok : checkDesubTree certSigmaS10Tbl h1131_st (A0.setS 0 1) d1142 = true := rfl
private def d1132_l1 : List DesubTree := d1142 :: d1132_l2
private theorem d1132_l1_ok : checkDesubChildren certSigmaS10Tbl h1131_st A0 0 T 1 d1132_l1 = true := checkDesubChildren_cons_of d1142_ok d1132_l2_ok
private def d1143 : DesubTree := (DL 6)
private theorem d1143_ok : checkDesubTree certSigmaS10Tbl h1131_st (A0.setS 0 0) d1143 = true := rfl
private def d1132_l0 : List DesubTree := d1143 :: d1132_l1
private theorem d1132_l0_ok : checkDesubChildren certSigmaS10Tbl h1131_st A0 0 T 0 d1132_l0 = true := checkDesubChildren_cons_of d1143_ok d1132_l1_ok
private def d1132 : DesubTree := BS 0 d1132_l0
private theorem d1132_ok : checkDesubTree certSigmaS10Tbl h1131_st A0 d1132 = true := checkDesubTree_branchS_of rfl d1132_l0_ok
private def h1131 : HereWit := HD d1132
private theorem h1131_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,T,F,F] h1131 = true := checkHereWit_deadDesub_of (st' := h1131_st) rfl d1132_ok
private def t1144 : ShortTree := PF
private theorem t1144_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F,F,F] t1144 = true := rfl
private def h1146 : HereWit := (HD (BS 0 [(BP 1 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 4 0),(DG 0 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h1146_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,T,F,F,T] h1146 = true := rfl
private def h1148_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [3] [] [T,T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F,T,T,F,F,T,F]] [] [])] 3)
private def d1149_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d1149_tl_ok : checkDesubChildren certSigmaS10Tbl h1148_st A0 0 F 4 d1149_tl = true := rfl
private def d1150 : DesubTree := (DR 6)
private theorem d1150_ok : checkDesubTree certSigmaS10Tbl h1148_st (A0.setP 0 3) d1150 = true := rfl
private def d1149_l3 : List DesubTree := d1150 :: d1149_tl
private theorem d1149_l3_ok : checkDesubChildren certSigmaS10Tbl h1148_st A0 0 F 3 d1149_l3 = true := checkDesubChildren_cons_of d1150_ok d1149_tl_ok
private def d1151 : DesubTree := (DR 6)
private theorem d1151_ok : checkDesubTree certSigmaS10Tbl h1148_st (A0.setP 0 2) d1151 = true := rfl
private def d1149_l2 : List DesubTree := d1151 :: d1149_l3
private theorem d1149_l2_ok : checkDesubChildren certSigmaS10Tbl h1148_st A0 0 F 2 d1149_l2 = true := checkDesubChildren_cons_of d1151_ok d1149_l3_ok
private def d1152 : DesubTree := (DR 6)
private theorem d1152_ok : checkDesubTree certSigmaS10Tbl h1148_st (A0.setP 0 1) d1152 = true := rfl
private def d1149_l1 : List DesubTree := d1152 :: d1149_l2
private theorem d1149_l1_ok : checkDesubChildren certSigmaS10Tbl h1148_st A0 0 F 1 d1149_l1 = true := checkDesubChildren_cons_of d1152_ok d1149_l2_ok
private def d1153 : DesubTree := (DR 6)
private theorem d1153_ok : checkDesubTree certSigmaS10Tbl h1148_st (A0.setP 0 0) d1153 = true := rfl
private def d1149_l0 : List DesubTree := d1153 :: d1149_l1
private theorem d1149_l0_ok : checkDesubChildren certSigmaS10Tbl h1148_st A0 0 F 0 d1149_l0 = true := checkDesubChildren_cons_of d1153_ok d1149_l1_ok
private def d1149 : DesubTree := BP 0 d1149_l0
private theorem d1149_ok : checkDesubTree certSigmaS10Tbl h1148_st A0 d1149 = true := checkDesubTree_branchP_of rfl d1149_l0_ok
private def h1148 : HereWit := HD d1149
private theorem h1148_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,T,F,F,T,F] h1148 = true := checkHereWit_deadDesub_of (st' := h1148_st) rfl d1149_ok
private def h1155_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [3] [] [T,T,F,F,T,T,F,F,T,F,F] [T,T,F,F,T,T,F,F,T,F,F]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F,T,T,F,F,T,F,F]] [] [])] 3)
private def d1156_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d1156_tl_ok : checkDesubChildren certSigmaS10Tbl h1155_st A0 0 F 4 d1156_tl = true := rfl
private def d1157 : DesubTree := (DR 6)
private theorem d1157_ok : checkDesubTree certSigmaS10Tbl h1155_st (A0.setP 0 3) d1157 = true := rfl
private def d1156_l3 : List DesubTree := d1157 :: d1156_tl
private theorem d1156_l3_ok : checkDesubChildren certSigmaS10Tbl h1155_st A0 0 F 3 d1156_l3 = true := checkDesubChildren_cons_of d1157_ok d1156_tl_ok
private def d1158 : DesubTree := (DR 6)
private theorem d1158_ok : checkDesubTree certSigmaS10Tbl h1155_st (A0.setP 0 2) d1158 = true := rfl
private def d1156_l2 : List DesubTree := d1158 :: d1156_l3
private theorem d1156_l2_ok : checkDesubChildren certSigmaS10Tbl h1155_st A0 0 F 2 d1156_l2 = true := checkDesubChildren_cons_of d1158_ok d1156_l3_ok
private def d1159 : DesubTree := (DR 6)
private theorem d1159_ok : checkDesubTree certSigmaS10Tbl h1155_st (A0.setP 0 1) d1159 = true := rfl
private def d1156_l1 : List DesubTree := d1159 :: d1156_l2
private theorem d1156_l1_ok : checkDesubChildren certSigmaS10Tbl h1155_st A0 0 F 1 d1156_l1 = true := checkDesubChildren_cons_of d1159_ok d1156_l2_ok
private def d1160 : DesubTree := (DR 6)
private theorem d1160_ok : checkDesubTree certSigmaS10Tbl h1155_st (A0.setP 0 0) d1160 = true := rfl
private def d1156_l0 : List DesubTree := d1160 :: d1156_l1
private theorem d1156_l0_ok : checkDesubChildren certSigmaS10Tbl h1155_st A0 0 F 0 d1156_l0 = true := checkDesubChildren_cons_of d1160_ok d1156_l1_ok
private def d1156 : DesubTree := BP 0 d1156_l0
private theorem d1156_ok : checkDesubTree certSigmaS10Tbl h1155_st A0 d1156 = true := checkDesubTree_branchP_of rfl d1156_l0_ok
private def h1155 : HereWit := HD d1156
private theorem h1155_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,T,F,F,T,F,F] h1155 = true := checkHereWit_deadDesub_of (st' := h1155_st) rfl d1156_ok
private def t1161 : ShortTree := PF
private theorem t1161_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F,F,T,F,F,F] t1161 = true := rfl
private def h1163_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [3] [] [T,T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [3,1,3] [[],[]] [] []),(SF [3,3] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [])] 3)
private def d1164_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 4 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]
private theorem d1164_tl_ok : checkDesubChildren certSigmaS10Tbl h1163_st A0 0 F 4 d1164_tl = true := rfl
private def d1165 : DesubTree := (DR 6)
private theorem d1165_ok : checkDesubTree certSigmaS10Tbl h1163_st (A0.setP 0 3) d1165 = true := rfl
private def d1164_l3 : List DesubTree := d1165 :: d1164_tl
private theorem d1164_l3_ok : checkDesubChildren certSigmaS10Tbl h1163_st A0 0 F 3 d1164_l3 = true := checkDesubChildren_cons_of d1165_ok d1164_tl_ok
private def d1166 : DesubTree := (DR 6)
private theorem d1166_ok : checkDesubTree certSigmaS10Tbl h1163_st (A0.setP 0 2) d1166 = true := rfl
private def d1164_l2 : List DesubTree := d1166 :: d1164_l3
private theorem d1164_l2_ok : checkDesubChildren certSigmaS10Tbl h1163_st A0 0 F 2 d1164_l2 = true := checkDesubChildren_cons_of d1166_ok d1164_l3_ok
private def d1167 : DesubTree := (DR 6)
private theorem d1167_ok : checkDesubTree certSigmaS10Tbl h1163_st (A0.setP 0 1) d1167 = true := rfl
private def d1164_l1 : List DesubTree := d1167 :: d1164_l2
private theorem d1164_l1_ok : checkDesubChildren certSigmaS10Tbl h1163_st A0 0 F 1 d1164_l1 = true := checkDesubChildren_cons_of d1167_ok d1164_l2_ok
private def d1168 : DesubTree := (DR 6)
private theorem d1168_ok : checkDesubTree certSigmaS10Tbl h1163_st (A0.setP 0 0) d1168 = true := rfl
private def d1164_l0 : List DesubTree := d1168 :: d1164_l1
private theorem d1164_l0_ok : checkDesubChildren certSigmaS10Tbl h1163_st A0 0 F 0 d1164_l0 = true := checkDesubChildren_cons_of d1168_ok d1164_l1_ok
private def d1164 : DesubTree := BP 0 d1164_l0
private theorem d1164_ok : checkDesubTree certSigmaS10Tbl h1163_st A0 d1164 = true := checkDesubTree_branchP_of rfl d1164_l0_ok
private def h1163 : HereWit := HD d1164
private theorem h1163_ok : checkHereWit certSigmaS10Tbl st_176 2 [T,T,F,F,T,T,F,F,T,F,F,T] h1163 = true := checkHereWit_deadDesub_of (st' := h1163_st) rfl d1164_ok
private def t1162 : ShortTree := SL h1163
private theorem t1162_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F,F,T,F,F,T] t1162 = true := checkShortTree_leaf_of rfl h1163_ok
private def t1154 : ShortTree := SN (some h1155) t1161 t1162
private theorem t1154_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F,F,T,F,F] t1154 = true := checkShortTree_node_of h1155_ok t1161_ok t1162_ok
private def t1169 : ShortTree := PF
private theorem t1169_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F,F,T,F,T] t1169 = true := rfl
private def t1147 : ShortTree := SN (some h1148) t1154 t1169
private theorem t1147_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F,F,T,F] t1147 = true := checkShortTree_node_of h1148_ok t1154_ok t1169_ok
private def t1170 : ShortTree := PF
private theorem t1170_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F,F,T,T] t1170 = true := rfl
private def t1145 : ShortTree := SN (some h1146) t1147 t1170
private theorem t1145_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F,F,T] t1145 = true := checkShortTree_node_of h1146_ok t1147_ok t1170_ok
private def t1130 : ShortTree := SN (some h1131) t1144 t1145
private theorem t1130_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F,F] t1130 = true := checkShortTree_node_of h1131_ok t1144_ok t1145_ok
private def t1171 : ShortTree := PF
private theorem t1171_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F,T] t1171 = true := rfl
private def t1128 : ShortTree := SN (some h1129) t1130 t1171
private theorem t1128_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,F] t1128 = true := checkShortTree_node_of h1129_ok t1130_ok t1171_ok
private def t1172 : ShortTree := PF
private theorem t1172_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T,T] t1172 = true := rfl
private def t1126 : ShortTree := SN (some h1127) t1128 t1172
private theorem t1126_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T,T] t1126 = true := checkShortTree_node_of h1127_ok t1128_ok t1172_ok
private def t1007 : ShortTree := SN (some h1008) t1020 t1126
private theorem t1007_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F,T] t1007 = true := checkShortTree_node_of h1008_ok t1020_ok t1126_ok
private def t993 : ShortTree := SN (some h994) t1006 t1007
private theorem t993_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,F] t993 = true := checkShortTree_node_of h994_ok t1006_ok t1007_ok
private def t1173 : ShortTree := PF
private theorem t1173_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F,T] t1173 = true := rfl
private def t980 : ShortTree := SN (some h981) t993 t1173
private theorem t980_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,F] t980 = true := checkShortTree_node_of h981_ok t993_ok t1173_ok
private def t1174 : ShortTree := PF
private theorem t1174_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T,T] t1174 = true := rfl
private def t976 : ShortTree := SN (some h977) t980 t1174
private theorem t976_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T,T] t976 = true := checkShortTree_node_of h977_ok t980_ok t1174_ok
private def t612 : ShortTree := SN (some h613) t614 t976
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_176 2 T [T] t612 = true := checkShortTree_node_of h613_ok t614_ok t976_ok
private def t0 : ShortTree := SN none t1 t612
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_176 2 T [] t0 = true := checkShortTree_node_of rfl t1_ok t612_ok
private theorem st_176_ok : ∃ st mv, certSigmaS10Tbl.get 176 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_176) (mv := MF 2 T (LS (SW 503 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

theorem sigmaS10P2_ok :
    ∀ i, 176 ≤ i → i < 177 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  exact (by omega : 176 = i) ▸ st_176_ok

end SigmaS10P2

end XYXAvoid
