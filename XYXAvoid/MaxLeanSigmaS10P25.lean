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
# Pure-Kernel `W_sigma` Verification Part 25 for `S10` (states 2359..2428)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P25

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

private def st_2359 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[F],[F]] [F] [])] 7)
private def h2 : HereWit := (DF 2)
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F] h2 = true := rfl
private def t3 : ShortTree := (PR 2 2)
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F] t3 = true := rfl
private def h5_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [2] [] [F,T,F,F] [F,T,F])] 7)
private def d6_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d6_tl_ok : checkDesubChildren certSigmaS10Tbl h5_st A0 1 T 9 d6_tl = true := rfl
private def d7 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d7_ok : checkDesubTree certSigmaS10Tbl h5_st (A0.setS 1 8) d7 = true := rfl
private def d6_l8 : List DesubTree := d7 :: d6_tl
private theorem d6_l8_ok : checkDesubChildren certSigmaS10Tbl h5_st A0 1 T 8 d6_l8 = true := checkDesubChildren_cons_of d7_ok d6_tl_ok
private def d8 : DesubTree := (DL 3)
private theorem d8_ok : checkDesubTree certSigmaS10Tbl h5_st (A0.setS 1 7) d8 = true := rfl
private def d6_l7 : List DesubTree := d8 :: d6_l8
private theorem d6_l7_ok : checkDesubChildren certSigmaS10Tbl h5_st A0 1 T 7 d6_l7 = true := checkDesubChildren_cons_of d8_ok d6_l8_ok
private def d9 : DesubTree := (DL 8)
private theorem d9_ok : checkDesubTree certSigmaS10Tbl h5_st (A0.setS 1 6) d9 = true := rfl
private def d6_l6 : List DesubTree := d9 :: d6_l7
private theorem d6_l6_ok : checkDesubChildren certSigmaS10Tbl h5_st A0 1 T 6 d6_l6 = true := checkDesubChildren_cons_of d9_ok d6_l7_ok
private def d10 : DesubTree := (DL 8)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl h5_st (A0.setS 1 5) d10 = true := rfl
private def d6_l5 : List DesubTree := d10 :: d6_l6
private theorem d6_l5_ok : checkDesubChildren certSigmaS10Tbl h5_st A0 1 T 5 d6_l5 = true := checkDesubChildren_cons_of d10_ok d6_l6_ok
private def d11 : DesubTree := (DL 3)
private theorem d11_ok : checkDesubTree certSigmaS10Tbl h5_st (A0.setS 1 4) d11 = true := rfl
private def d6_l4 : List DesubTree := d11 :: d6_l5
private theorem d6_l4_ok : checkDesubChildren certSigmaS10Tbl h5_st A0 1 T 4 d6_l4 = true := checkDesubChildren_cons_of d11_ok d6_l5_ok
private def d12 : DesubTree := (DL 8)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl h5_st (A0.setS 1 3) d12 = true := rfl
private def d6_l3 : List DesubTree := d12 :: d6_l4
private theorem d6_l3_ok : checkDesubChildren certSigmaS10Tbl h5_st A0 1 T 3 d6_l3 = true := checkDesubChildren_cons_of d12_ok d6_l4_ok
private def d13 : DesubTree := (DL 8)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl h5_st (A0.setS 1 2) d13 = true := rfl
private def d6_l2 : List DesubTree := d13 :: d6_l3
private theorem d6_l2_ok : checkDesubChildren certSigmaS10Tbl h5_st A0 1 T 2 d6_l2 = true := checkDesubChildren_cons_of d13_ok d6_l3_ok
private def d14 : DesubTree := (DL 3)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl h5_st (A0.setS 1 1) d14 = true := rfl
private def d6_l1 : List DesubTree := d14 :: d6_l2
private theorem d6_l1_ok : checkDesubChildren certSigmaS10Tbl h5_st A0 1 T 1 d6_l1 = true := checkDesubChildren_cons_of d14_ok d6_l2_ok
private def d15 : DesubTree := (DL 3)
private theorem d15_ok : checkDesubTree certSigmaS10Tbl h5_st (A0.setS 1 0) d15 = true := rfl
private def d6_l0 : List DesubTree := d15 :: d6_l1
private theorem d6_l0_ok : checkDesubChildren certSigmaS10Tbl h5_st A0 1 T 0 d6_l0 = true := checkDesubChildren_cons_of d15_ok d6_l1_ok
private def d6 : DesubTree := BS 1 d6_l0
private theorem d6_ok : checkDesubTree certSigmaS10Tbl h5_st A0 d6 = true := checkDesubTree_branchS_of rfl d6_l0_ok
private def h5 : HereWit := HD d6
private theorem h5_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F] h5 = true := checkHereWit_deadDesub_of (st' := h5_st) rfl d6_ok
private def h17_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [2] [] [F,F,T,F,F] [F,F,T,F])] 7)
private def d18_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d18_tl_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 T 9 d18_tl = true := rfl
private def d19 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d19_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setS 1 8) d19 = true := rfl
private def d18_l8 : List DesubTree := d19 :: d18_tl
private theorem d18_l8_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 T 8 d18_l8 = true := checkDesubChildren_cons_of d19_ok d18_tl_ok
private def d20 : DesubTree := (DL 3)
private theorem d20_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setS 1 7) d20 = true := rfl
private def d18_l7 : List DesubTree := d20 :: d18_l8
private theorem d18_l7_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 T 7 d18_l7 = true := checkDesubChildren_cons_of d20_ok d18_l8_ok
private def d21 : DesubTree := (DL 8)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setS 1 6) d21 = true := rfl
private def d18_l6 : List DesubTree := d21 :: d18_l7
private theorem d18_l6_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 T 6 d18_l6 = true := checkDesubChildren_cons_of d21_ok d18_l7_ok
private def d22 : DesubTree := (DL 8)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setS 1 5) d22 = true := rfl
private def d18_l5 : List DesubTree := d22 :: d18_l6
private theorem d18_l5_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 T 5 d18_l5 = true := checkDesubChildren_cons_of d22_ok d18_l6_ok
private def d23 : DesubTree := (DL 3)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setS 1 4) d23 = true := rfl
private def d18_l4 : List DesubTree := d23 :: d18_l5
private theorem d18_l4_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 T 4 d18_l4 = true := checkDesubChildren_cons_of d23_ok d18_l5_ok
private def d24 : DesubTree := (DL 8)
private theorem d24_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setS 1 3) d24 = true := rfl
private def d18_l3 : List DesubTree := d24 :: d18_l4
private theorem d18_l3_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 T 3 d18_l3 = true := checkDesubChildren_cons_of d24_ok d18_l4_ok
private def d25 : DesubTree := (DL 8)
private theorem d25_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setS 1 2) d25 = true := rfl
private def d18_l2 : List DesubTree := d25 :: d18_l3
private theorem d18_l2_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 T 2 d18_l2 = true := checkDesubChildren_cons_of d25_ok d18_l3_ok
private def d26 : DesubTree := (DL 3)
private theorem d26_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setS 1 1) d26 = true := rfl
private def d18_l1 : List DesubTree := d26 :: d18_l2
private theorem d18_l1_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 T 1 d18_l1 = true := checkDesubChildren_cons_of d26_ok d18_l2_ok
private def d27 : DesubTree := (DL 3)
private theorem d27_ok : checkDesubTree certSigmaS10Tbl h17_st (A0.setS 1 0) d27 = true := rfl
private def d18_l0 : List DesubTree := d27 :: d18_l1
private theorem d18_l0_ok : checkDesubChildren certSigmaS10Tbl h17_st A0 1 T 0 d18_l0 = true := checkDesubChildren_cons_of d27_ok d18_l1_ok
private def d18 : DesubTree := BS 1 d18_l0
private theorem d18_ok : checkDesubTree certSigmaS10Tbl h17_st A0 d18 = true := checkDesubTree_branchS_of rfl d18_l0_ok
private def h17 : HereWit := HD d18
private theorem h17_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F] h17 = true := checkHereWit_deadDesub_of (st' := h17_st) rfl d18_ok
private def h29 : HereWit := (DF 2)
private theorem h29_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,F] h29 = true := rfl
private def t30 : ShortTree := PF
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,F] t30 = true := rfl
private def h32 : HereWit := (DF 2)
private theorem h32_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,F] h32 = true := rfl
private def t33 : ShortTree := (PR 2 2)
private theorem t33_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,F] t33 = true := rfl
private def h35 : HereWit := (HS (SW 2360 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h35_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,F] h35 = true := rfl
private def h37_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [2] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F])] 7)
private def d38_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d38_tl_ok : checkDesubChildren certSigmaS10Tbl h37_st A0 1 F 1 d38_tl = true := rfl
private def d39_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 5 0),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d39_tl_ok : checkDesubChildren certSigmaS10Tbl h37_st (A0.setP 1 0) 0 T 4 d39_tl = true := rfl
private def d40 : DesubTree := (BP 2 [(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 5 0),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d40_ok : checkDesubTree certSigmaS10Tbl h37_st ((A0.setP 1 0).setS 0 3) d40 = true := rfl
private def d39_l3 : List DesubTree := d40 :: d39_tl
private theorem d39_l3_ok : checkDesubChildren certSigmaS10Tbl h37_st (A0.setP 1 0) 0 T 3 d39_l3 = true := checkDesubChildren_cons_of d40_ok d39_tl_ok
private def d41 : DesubTree := (DG 0 1)
private theorem d41_ok : checkDesubTree certSigmaS10Tbl h37_st ((A0.setP 1 0).setS 0 2) d41 = true := rfl
private def d39_l2 : List DesubTree := d41 :: d39_l3
private theorem d39_l2_ok : checkDesubChildren certSigmaS10Tbl h37_st (A0.setP 1 0) 0 T 2 d39_l2 = true := checkDesubChildren_cons_of d41_ok d39_l3_ok
private def d42 : DesubTree := (DL 0)
private theorem d42_ok : checkDesubTree certSigmaS10Tbl h37_st ((A0.setP 1 0).setS 0 1) d42 = true := rfl
private def d39_l1 : List DesubTree := d42 :: d39_l2
private theorem d39_l1_ok : checkDesubChildren certSigmaS10Tbl h37_st (A0.setP 1 0) 0 T 1 d39_l1 = true := checkDesubChildren_cons_of d42_ok d39_l2_ok
private def d43 : DesubTree := (DL 0)
private theorem d43_ok : checkDesubTree certSigmaS10Tbl h37_st ((A0.setP 1 0).setS 0 0) d43 = true := rfl
private def d39_l0 : List DesubTree := d43 :: d39_l1
private theorem d39_l0_ok : checkDesubChildren certSigmaS10Tbl h37_st (A0.setP 1 0) 0 T 0 d39_l0 = true := checkDesubChildren_cons_of d43_ok d39_l1_ok
private def d39 : DesubTree := BS 0 d39_l0
private theorem d39_ok : checkDesubTree certSigmaS10Tbl h37_st (A0.setP 1 0) d39 = true := checkDesubTree_branchS_of rfl d39_l0_ok
private def d38_l0 : List DesubTree := d39 :: d38_tl
private theorem d38_l0_ok : checkDesubChildren certSigmaS10Tbl h37_st A0 1 F 0 d38_l0 = true := checkDesubChildren_cons_of d39_ok d38_tl_ok
private def d38 : DesubTree := BP 1 d38_l0
private theorem d38_ok : checkDesubTree certSigmaS10Tbl h37_st A0 d38 = true := checkDesubTree_branchP_of rfl d38_l0_ok
private def h37 : HereWit := HD d38
private theorem h37_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F,F,T,F] h37 = true := checkHereWit_deadDesub_of (st' := h37_st) rfl d38_ok
private def h45 : HereWit := (DF 2)
private theorem h45_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,T,F,F,T,F] h45 = true := rfl
private def t46 : ShortTree := PF
private theorem t46_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,T,F,F,T,F] t46 = true := rfl
private def h48 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8)]))
private theorem h48_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,T,F,F,T,F] h48 = true := rfl
private def h50 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8)]))
private theorem h50_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,F,T,T,F,F,T,F] h50 = true := rfl
private def t51 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,F,T,T,F,F,T,F] t51 = true := rfl
private def t52 : ShortTree := PF
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,F,T,T,F,F,T,F] t52 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t52
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,T,F,F,T,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t52_ok
private def h54 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h54_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,T,F,F,T,F] h54 = true := rfl
private def t55 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2361 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))))
private theorem t55_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,T,F,F,T,F] t55 = true := rfl
private def t56 : ShortTree := PF
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,T,F,F,T,F] t56 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t56
private theorem t53_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,T,F,F,T,F] t53 = true := checkShortTree_node_of h54_ok t55_ok t56_ok
private def t47 : ShortTree := SN (some h48) t49 t53
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,T,F,F,T,F] t47 = true := checkShortTree_node_of h48_ok t49_ok t53_ok
private def t44 : ShortTree := SN (some h45) t46 t47
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F,F,T,F] t44 = true := checkShortTree_node_of h45_ok t46_ok t47_ok
private def t57 : ShortTree := (PR 2 2)
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F,F,T,F] t57 = true := rfl
private def t36 : ShortTree := SN (some h37) t44 t57
private theorem t36_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,F] t36 = true := checkShortTree_node_of h37_ok t44_ok t57_ok
private def t58 : ShortTree := PF
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,F] t58 = true := rfl
private def t34 : ShortTree := SN (some h35) t36 t58
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,F] t34 = true := checkShortTree_node_of h35_ok t36_ok t58_ok
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,F] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F] t59 = true := rfl
private def t16 : ShortTree := SN (some h17) t28 t59
private theorem t16_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F] t16 = true := checkShortTree_node_of h17_ok t28_ok t59_ok
private def h61_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F]] [F] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F]),(SF [2] [] [F,T,T,F,F] [F,T,T,F])] 7)
private def d62_tl : List DesubTree := [(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d62_tl_ok : checkDesubChildren certSigmaS10Tbl h61_st A0 1 F 2 d62_tl = true := rfl
private def d63_tl : List DesubTree := [(DG 0 1),(DL 0),(BP 2 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d63_tl_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setP 1 1) 0 T 6 d63_tl = true := rfl
private def d64 : DesubTree := (DG 0 1)
private theorem d64_ok : checkDesubTree certSigmaS10Tbl h61_st ((A0.setP 1 1).setS 0 5) d64 = true := rfl
private def d63_l5 : List DesubTree := d64 :: d63_tl
private theorem d63_l5_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setP 1 1) 0 T 5 d63_l5 = true := checkDesubChildren_cons_of d64_ok d63_tl_ok
private def d65 : DesubTree := (DL 0)
private theorem d65_ok : checkDesubTree certSigmaS10Tbl h61_st ((A0.setP 1 1).setS 0 4) d65 = true := rfl
private def d63_l4 : List DesubTree := d65 :: d63_l5
private theorem d63_l4_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setP 1 1) 0 T 4 d63_l4 = true := checkDesubChildren_cons_of d65_ok d63_l5_ok
private def d66 : DesubTree := (DG 0 1)
private theorem d66_ok : checkDesubTree certSigmaS10Tbl h61_st ((A0.setP 1 1).setS 0 3) d66 = true := rfl
private def d63_l3 : List DesubTree := d66 :: d63_l4
private theorem d63_l3_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setP 1 1) 0 T 3 d63_l3 = true := checkDesubChildren_cons_of d66_ok d63_l4_ok
private def d67 : DesubTree := (DG 0 1)
private theorem d67_ok : checkDesubTree certSigmaS10Tbl h61_st ((A0.setP 1 1).setS 0 2) d67 = true := rfl
private def d63_l2 : List DesubTree := d67 :: d63_l3
private theorem d63_l2_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setP 1 1) 0 T 2 d63_l2 = true := checkDesubChildren_cons_of d67_ok d63_l3_ok
private def d68 : DesubTree := (DL 0)
private theorem d68_ok : checkDesubTree certSigmaS10Tbl h61_st ((A0.setP 1 1).setS 0 1) d68 = true := rfl
private def d63_l1 : List DesubTree := d68 :: d63_l2
private theorem d63_l1_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setP 1 1) 0 T 1 d63_l1 = true := checkDesubChildren_cons_of d68_ok d63_l2_ok
private def d69 : DesubTree := (DL 0)
private theorem d69_ok : checkDesubTree certSigmaS10Tbl h61_st ((A0.setP 1 1).setS 0 0) d69 = true := rfl
private def d63_l0 : List DesubTree := d69 :: d63_l1
private theorem d63_l0_ok : checkDesubChildren certSigmaS10Tbl h61_st (A0.setP 1 1) 0 T 0 d63_l0 = true := checkDesubChildren_cons_of d69_ok d63_l1_ok
private def d63 : DesubTree := BS 0 d63_l0
private theorem d63_ok : checkDesubTree certSigmaS10Tbl h61_st (A0.setP 1 1) d63 = true := checkDesubTree_branchS_of rfl d63_l0_ok
private def d62_l1 : List DesubTree := d63 :: d62_tl
private theorem d62_l1_ok : checkDesubChildren certSigmaS10Tbl h61_st A0 1 F 1 d62_l1 = true := checkDesubChildren_cons_of d63_ok d62_tl_ok
private def d70 : DesubTree := (DR 8)
private theorem d70_ok : checkDesubTree certSigmaS10Tbl h61_st (A0.setP 1 0) d70 = true := rfl
private def d62_l0 : List DesubTree := d70 :: d62_l1
private theorem d62_l0_ok : checkDesubChildren certSigmaS10Tbl h61_st A0 1 F 0 d62_l0 = true := checkDesubChildren_cons_of d70_ok d62_l1_ok
private def d62 : DesubTree := BP 1 d62_l0
private theorem d62_ok : checkDesubTree certSigmaS10Tbl h61_st A0 d62 = true := checkDesubTree_branchP_of rfl d62_l0_ok
private def h61 : HereWit := HD d62
private theorem h61_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F] h61 = true := checkHereWit_deadDesub_of (st' := h61_st) rfl d62_ok
private def h72 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h72_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F] h72 = true := rfl
private def h74 : HereWit := (DF 2)
private theorem h74_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,T,F] h74 = true := rfl
private def t75 : ShortTree := PF
private theorem t75_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,T,F] t75 = true := rfl
private def h77 : HereWit := (HS (SW 2362 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h77_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,T,F] h77 = true := rfl
private def h79 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h79_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,F,T,T,F] h79 = true := rfl
private def h81 : HereWit := (DF 2)
private theorem h81_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,F,F,T,T,F] h81 = true := rfl
private def t82 : ShortTree := PF
private theorem t82_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,F,F,T,T,F] t82 = true := rfl
private def h84 : HereWit := (DF 2)
private theorem h84_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,F,F,T,T,F] h84 = true := rfl
private def t85 : ShortTree := PF
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,F,F,T,T,F] t85 = true := rfl
private def h87 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h87_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,F,F,T,T,F] h87 = true := rfl
private def h89 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h89_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F,F,T,F,F,T,T,F] h89 = true := rfl
private def t90 : ShortTree := (SL (DF 2))
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F,F,T,F,F,T,T,F] t90 = true := rfl
private def t91 : ShortTree := PF
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F,F,T,F,F,T,T,F] t91 = true := rfl
private def t88 : ShortTree := SN (some h89) t90 t91
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,F,F,T,T,F] t88 = true := checkShortTree_node_of h89_ok t90_ok t91_ok
private def t92 : ShortTree := PF
private theorem t92_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,F,F,T,T,F] t92 = true := rfl
private def t86 : ShortTree := SN (some h87) t88 t92
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,F,F,T,T,F] t86 = true := checkShortTree_node_of h87_ok t88_ok t92_ok
private def t83 : ShortTree := SN (some h84) t85 t86
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,F,F,T,T,F] t83 = true := checkShortTree_node_of h84_ok t85_ok t86_ok
private def t80 : ShortTree := SN (some h81) t82 t83
private theorem t80_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,F,T,T,F] t80 = true := checkShortTree_node_of h81_ok t82_ok t83_ok
private def t93 : ShortTree := PF
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,F,T,T,F] t93 = true := rfl
private def t78 : ShortTree := SN (some h79) t80 t93
private theorem t78_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,T,F] t78 = true := checkShortTree_node_of h79_ok t80_ok t93_ok
private def h95 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h95_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,T,F] h95 = true := rfl
private def h97 : HereWit := (DF 2)
private theorem h97_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F,F,T,T,F] h97 = true := rfl
private def t98 : ShortTree := PF
private theorem t98_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F,F,T,T,F] t98 = true := rfl
private def h100 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h100_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,T,T,F,F,T,T,F] h100 = true := rfl
private def h102 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h102_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,T,T,F,F,T,T,F] h102 = true := rfl
private def t103 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2363 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))))
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,T,T,F,F,T,T,F] t103 = true := rfl
private def t104 : ShortTree := PF
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,T,T,F,F,T,T,F] t104 = true := rfl
private def t101 : ShortTree := SN (some h102) t103 t104
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,T,T,F,F,T,T,F] t101 = true := checkShortTree_node_of h102_ok t103_ok t104_ok
private def t105 : ShortTree := PF
private theorem t105_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,T,T,F,F,T,T,F] t105 = true := rfl
private def t99 : ShortTree := SN (some h100) t101 t105
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F,F,T,T,F] t99 = true := checkShortTree_node_of h100_ok t101_ok t105_ok
private def t96 : ShortTree := SN (some h97) t98 t99
private theorem t96_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,T,F] t96 = true := checkShortTree_node_of h97_ok t98_ok t99_ok
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,T,F] t106 = true := rfl
private def t94 : ShortTree := SN (some h95) t96 t106
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,T,F] t94 = true := checkShortTree_node_of h95_ok t96_ok t106_ok
private def t76 : ShortTree := SN (some h77) t78 t94
private theorem t76_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,T,F] t76 = true := checkShortTree_node_of h77_ok t78_ok t94_ok
private def t73 : ShortTree := SN (some h74) t75 t76
private theorem t73_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F] t73 = true := checkShortTree_node_of h74_ok t75_ok t76_ok
private def h108 : HereWit := (HS (SW 2364 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h108_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,T,T,F] h108 = true := rfl
private def h110_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [2] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F])] 7)
private def d111_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d111_tl_ok : checkDesubChildren certSigmaS10Tbl h110_st A0 1 F 1 d111_tl = true := rfl
private def d112_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 5 0),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d112_tl_ok : checkDesubChildren certSigmaS10Tbl h110_st (A0.setP 1 0) 0 T 4 d112_tl = true := rfl
private def d113 : DesubTree := (BP 2 [(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 5 0),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d113_ok : checkDesubTree certSigmaS10Tbl h110_st ((A0.setP 1 0).setS 0 3) d113 = true := rfl
private def d112_l3 : List DesubTree := d113 :: d112_tl
private theorem d112_l3_ok : checkDesubChildren certSigmaS10Tbl h110_st (A0.setP 1 0) 0 T 3 d112_l3 = true := checkDesubChildren_cons_of d113_ok d112_tl_ok
private def d114 : DesubTree := (DG 0 1)
private theorem d114_ok : checkDesubTree certSigmaS10Tbl h110_st ((A0.setP 1 0).setS 0 2) d114 = true := rfl
private def d112_l2 : List DesubTree := d114 :: d112_l3
private theorem d112_l2_ok : checkDesubChildren certSigmaS10Tbl h110_st (A0.setP 1 0) 0 T 2 d112_l2 = true := checkDesubChildren_cons_of d114_ok d112_l3_ok
private def d115 : DesubTree := (DL 0)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl h110_st ((A0.setP 1 0).setS 0 1) d115 = true := rfl
private def d112_l1 : List DesubTree := d115 :: d112_l2
private theorem d112_l1_ok : checkDesubChildren certSigmaS10Tbl h110_st (A0.setP 1 0) 0 T 1 d112_l1 = true := checkDesubChildren_cons_of d115_ok d112_l2_ok
private def d116 : DesubTree := (DL 0)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl h110_st ((A0.setP 1 0).setS 0 0) d116 = true := rfl
private def d112_l0 : List DesubTree := d116 :: d112_l1
private theorem d112_l0_ok : checkDesubChildren certSigmaS10Tbl h110_st (A0.setP 1 0) 0 T 0 d112_l0 = true := checkDesubChildren_cons_of d116_ok d112_l1_ok
private def d112 : DesubTree := BS 0 d112_l0
private theorem d112_ok : checkDesubTree certSigmaS10Tbl h110_st (A0.setP 1 0) d112 = true := checkDesubTree_branchS_of rfl d112_l0_ok
private def d111_l0 : List DesubTree := d112 :: d111_tl
private theorem d111_l0_ok : checkDesubChildren certSigmaS10Tbl h110_st A0 1 F 0 d111_l0 = true := checkDesubChildren_cons_of d112_ok d111_tl_ok
private def d111 : DesubTree := BP 1 d111_l0
private theorem d111_ok : checkDesubTree certSigmaS10Tbl h110_st A0 d111 = true := checkDesubTree_branchP_of rfl d111_l0_ok
private def h110 : HereWit := HD d111
private theorem h110_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,T,T,F] h110 = true := checkHereWit_deadDesub_of (st' := h110_st) rfl d111_ok
private def h118 : HereWit := (DF 2)
private theorem h118_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,F,T,T,F] h118 = true := rfl
private def t119 : ShortTree := PF
private theorem t119_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,F,T,T,F] t119 = true := rfl
private def h121 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 5 0),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8)]))
private theorem h121_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,F,T,T,F] h121 = true := rfl
private def h123 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8)]))
private theorem h123_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,F,T,F,T,T,F] h123 = true := rfl
private def t124 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 2365 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))))
private theorem t124_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,F,T,F,T,T,F] t124 = true := rfl
private def t125 : ShortTree := PF
private theorem t125_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,F,T,F,T,T,F] t125 = true := rfl
private def t122 : ShortTree := SN (some h123) t124 t125
private theorem t122_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,F,T,T,F] t122 = true := checkShortTree_node_of h123_ok t124_ok t125_ok
private def h127 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]))
private theorem h127_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,F,T,T,F] h127 = true := rfl
private def h129 : HereWit := (DF 2)
private theorem h129_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F,F,T,F,T,T,F] h129 = true := rfl
private def t130 : ShortTree := PF
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F,F,T,F,T,T,F] t130 = true := rfl
private def h132 : HereWit := (HS (SW 2366 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h132_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,T,T,F,F,T,F,T,T,F] h132 = true := rfl
private def t133 : ShortTree := (SL (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])])))
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,T,T,F,F,T,F,T,T,F] t133 = true := rfl
private def t134 : ShortTree := PF
private theorem t134_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,T,T,F,F,T,F,T,T,F] t134 = true := rfl
private def t131 : ShortTree := SN (some h132) t133 t134
private theorem t131_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F,F,T,F,T,T,F] t131 = true := checkShortTree_node_of h132_ok t133_ok t134_ok
private def t128 : ShortTree := SN (some h129) t130 t131
private theorem t128_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,F,T,T,F] t128 = true := checkShortTree_node_of h129_ok t130_ok t131_ok
private def t135 : ShortTree := PF
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,F,T,T,F] t135 = true := rfl
private def t126 : ShortTree := SN (some h127) t128 t135
private theorem t126_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,F,T,T,F] t126 = true := checkShortTree_node_of h127_ok t128_ok t135_ok
private def t120 : ShortTree := SN (some h121) t122 t126
private theorem t120_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,F,T,T,F] t120 = true := checkShortTree_node_of h121_ok t122_ok t126_ok
private def t117 : ShortTree := SN (some h118) t119 t120
private theorem t117_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,T,T,F] t117 = true := checkShortTree_node_of h118_ok t119_ok t120_ok
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,T,T,F] t136 = true := rfl
private def t109 : ShortTree := SN (some h110) t117 t136
private theorem t109_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,T,T,F] t109 = true := checkShortTree_node_of h110_ok t117_ok t136_ok
private def t137 : ShortTree := PF
private theorem t137_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,T,T,F] t137 = true := rfl
private def t107 : ShortTree := SN (some h108) t109 t137
private theorem t107_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F] t107 = true := checkShortTree_node_of h108_ok t109_ok t137_ok
private def t71 : ShortTree := SN (some h72) t73 t107
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F] t71 = true := checkShortTree_node_of h72_ok t73_ok t107_ok
private def t138 : ShortTree := PF
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F] t138 = true := rfl
private def t60 : ShortTree := SN (some h61) t71 t138
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F] t60 = true := checkShortTree_node_of h61_ok t71_ok t138_ok
private def t4 : ShortTree := SN (some h5) t16 t60
private theorem t4_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F] t4 = true := checkShortTree_node_of h5_ok t16_ok t60_ok
private def t1 : ShortTree := SN (some h2) t3 t4
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t4_ok
private def h140 : HereWit := (HS (SW 3622 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h140_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T] h140 = true := rfl
private def h142_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [2] [] [F,F,T,F] [F,F,T])] 7)
private def d143_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8)]
private theorem d143_tl_ok : checkDesubChildren certSigmaS10Tbl h142_st A0 1 F 1 d143_tl = true := rfl
private def d144_tl : List DesubTree := [(DL 0),(BP 2 [(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 5 0),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]
private theorem d144_tl_ok : checkDesubChildren certSigmaS10Tbl h142_st (A0.setP 1 0) 0 T 4 d144_tl = true := rfl
private def d145 : DesubTree := (BP 2 [(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 5 0),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])
private theorem d145_ok : checkDesubTree certSigmaS10Tbl h142_st ((A0.setP 1 0).setS 0 3) d145 = true := rfl
private def d144_l3 : List DesubTree := d145 :: d144_tl
private theorem d144_l3_ok : checkDesubChildren certSigmaS10Tbl h142_st (A0.setP 1 0) 0 T 3 d144_l3 = true := checkDesubChildren_cons_of d145_ok d144_tl_ok
private def d146 : DesubTree := (DG 0 1)
private theorem d146_ok : checkDesubTree certSigmaS10Tbl h142_st ((A0.setP 1 0).setS 0 2) d146 = true := rfl
private def d144_l2 : List DesubTree := d146 :: d144_l3
private theorem d144_l2_ok : checkDesubChildren certSigmaS10Tbl h142_st (A0.setP 1 0) 0 T 2 d144_l2 = true := checkDesubChildren_cons_of d146_ok d144_l3_ok
private def d147 : DesubTree := (DL 0)
private theorem d147_ok : checkDesubTree certSigmaS10Tbl h142_st ((A0.setP 1 0).setS 0 1) d147 = true := rfl
private def d144_l1 : List DesubTree := d147 :: d144_l2
private theorem d144_l1_ok : checkDesubChildren certSigmaS10Tbl h142_st (A0.setP 1 0) 0 T 1 d144_l1 = true := checkDesubChildren_cons_of d147_ok d144_l2_ok
private def d148 : DesubTree := (DL 0)
private theorem d148_ok : checkDesubTree certSigmaS10Tbl h142_st ((A0.setP 1 0).setS 0 0) d148 = true := rfl
private def d144_l0 : List DesubTree := d148 :: d144_l1
private theorem d144_l0_ok : checkDesubChildren certSigmaS10Tbl h142_st (A0.setP 1 0) 0 T 0 d144_l0 = true := checkDesubChildren_cons_of d148_ok d144_l1_ok
private def d144 : DesubTree := BS 0 d144_l0
private theorem d144_ok : checkDesubTree certSigmaS10Tbl h142_st (A0.setP 1 0) d144 = true := checkDesubTree_branchS_of rfl d144_l0_ok
private def d143_l0 : List DesubTree := d144 :: d143_tl
private theorem d143_l0_ok : checkDesubChildren certSigmaS10Tbl h142_st A0 1 F 0 d143_l0 = true := checkDesubChildren_cons_of d144_ok d143_tl_ok
private def d143 : DesubTree := BP 1 d143_l0
private theorem d143_ok : checkDesubTree certSigmaS10Tbl h142_st A0 d143 = true := checkDesubTree_branchP_of rfl d143_l0_ok
private def h142 : HereWit := HD d143
private theorem h142_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T] h142 = true := checkHereWit_deadDesub_of (st' := h142_st) rfl d143_ok
private def h150 : HereWit := (DF 2)
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T] h150 = true := rfl
private def t151 : ShortTree := PF
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T] t151 = true := rfl
private def h153 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h153_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T] h153 = true := rfl
private def h155 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h155_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,F,T] h155 = true := rfl
private def h157 : HereWit := (DF 2)
private theorem h157_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,F,F,T] h157 = true := rfl
private def t158 : ShortTree := PF
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,F,F,T] t158 = true := rfl
private def h160 : HereWit := (DF 2)
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,F,F,T] h160 = true := rfl
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,F,F,T] t161 = true := rfl
private def h163 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h163_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,F,F,T] h163 = true := rfl
private def h165 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h165_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F,F,T,F,F,T] h165 = true := rfl
private def h167 : HereWit := (DF 2)
private theorem h167_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,T,F,F,T,F,F,T] h167 = true := rfl
private def t168 : ShortTree := PF
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,T,F,F,T,F,F,T] t168 = true := rfl
private def h170 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h170_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,T,F,F,T,F,F,T] h170 = true := rfl
private def t171 : ShortTree := (SL (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)])))
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,T,F,F,T,F,F,T] t171 = true := rfl
private def t172 : ShortTree := (SL (HS (SW 2367 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t172_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,T,F,F,T,F,F,T] t172 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t172
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,T,F,F,T,F,F,T] t169 = true := checkShortTree_node_of h170_ok t171_ok t172_ok
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F,F,T,F,F,T] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F,F,T,F,F,T] t173 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t173
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,F,F,T] t164 = true := checkShortTree_node_of h165_ok t166_ok t173_ok
private def t174 : ShortTree := PF
private theorem t174_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,F,F,T] t174 = true := rfl
private def t162 : ShortTree := SN (some h163) t164 t174
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,F,F,T] t162 = true := checkShortTree_node_of h163_ok t164_ok t174_ok
private def t159 : ShortTree := SN (some h160) t161 t162
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,F,F,T] t159 = true := checkShortTree_node_of h160_ok t161_ok t162_ok
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,F,T] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,F,T] t175 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t175
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T] t154 = true := checkShortTree_node_of h155_ok t156_ok t175_ok
private def h177 : HereWit := (HS (SW 2368 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T] h177 = true := rfl
private def h179 : HereWit := (HS (SW 2369 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h179_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F,F,T] h179 = true := rfl
private def h181 : HereWit := (DF 2)
private theorem h181_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,T,F,F,T] h181 = true := rfl
private def t182 : ShortTree := PF
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,T,F,F,T] t182 = true := rfl
private def h184 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h184_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,T,F,F,T] h184 = true := rfl
private def h186 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h186_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,F,T,T,F,F,T] h186 = true := rfl
private def h188 : HereWit := (DF 2)
private theorem h188_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,F,F,T,T,F,F,T] h188 = true := rfl
private def t189 : ShortTree := PF
private theorem t189_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,F,F,T,T,F,F,T] t189 = true := rfl
private def h191 : HereWit := (DF 2)
private theorem h191_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,F,F,T,T,F,F,T] h191 = true := rfl
private def t192 : ShortTree := PF
private theorem t192_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,F,F,T,T,F,F,T] t192 = true := rfl
private def t193 : ShortTree := (SL (HD (BS 1 [(DL 3),(DL 3),(DL 8),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)])))
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,F,F,T,T,F,F,T] t193 = true := rfl
private def t190 : ShortTree := SN (some h191) t192 t193
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,F,F,T,T,F,F,T] t190 = true := checkShortTree_node_of h191_ok t192_ok t193_ok
private def t187 : ShortTree := SN (some h188) t189 t190
private theorem t187_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,F,T,T,F,F,T] t187 = true := checkShortTree_node_of h188_ok t189_ok t190_ok
private def t194 : ShortTree := PF
private theorem t194_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,F,T,T,F,F,T] t194 = true := rfl
private def t185 : ShortTree := SN (some h186) t187 t194
private theorem t185_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,T,F,F,T] t185 = true := checkShortTree_node_of h186_ok t187_ok t194_ok
private def h196 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h196_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,T,F,F,T] h196 = true := rfl
private def h198 : HereWit := (DF 2)
private theorem h198_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F,F,T,T,F,F,T] h198 = true := rfl
private def t199 : ShortTree := PF
private theorem t199_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F,F,T,T,F,F,T] t199 = true := rfl
private def h201_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T])] 7)
private def d202_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d202_tl_ok : checkDesubChildren certSigmaS10Tbl h201_st A0 1 F 2 d202_tl = true := rfl
private def d203_tl : List DesubTree := [(DG 0 1),(DL 0),(BP 2 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d203_tl_ok : checkDesubChildren certSigmaS10Tbl h201_st (A0.setP 1 1) 0 T 6 d203_tl = true := rfl
private def d204 : DesubTree := (DG 0 1)
private theorem d204_ok : checkDesubTree certSigmaS10Tbl h201_st ((A0.setP 1 1).setS 0 5) d204 = true := rfl
private def d203_l5 : List DesubTree := d204 :: d203_tl
private theorem d203_l5_ok : checkDesubChildren certSigmaS10Tbl h201_st (A0.setP 1 1) 0 T 5 d203_l5 = true := checkDesubChildren_cons_of d204_ok d203_tl_ok
private def d205 : DesubTree := (DL 0)
private theorem d205_ok : checkDesubTree certSigmaS10Tbl h201_st ((A0.setP 1 1).setS 0 4) d205 = true := rfl
private def d203_l4 : List DesubTree := d205 :: d203_l5
private theorem d203_l4_ok : checkDesubChildren certSigmaS10Tbl h201_st (A0.setP 1 1) 0 T 4 d203_l4 = true := checkDesubChildren_cons_of d205_ok d203_l5_ok
private def d206 : DesubTree := (DG 0 1)
private theorem d206_ok : checkDesubTree certSigmaS10Tbl h201_st ((A0.setP 1 1).setS 0 3) d206 = true := rfl
private def d203_l3 : List DesubTree := d206 :: d203_l4
private theorem d203_l3_ok : checkDesubChildren certSigmaS10Tbl h201_st (A0.setP 1 1) 0 T 3 d203_l3 = true := checkDesubChildren_cons_of d206_ok d203_l4_ok
private def d207 : DesubTree := (DG 0 1)
private theorem d207_ok : checkDesubTree certSigmaS10Tbl h201_st ((A0.setP 1 1).setS 0 2) d207 = true := rfl
private def d203_l2 : List DesubTree := d207 :: d203_l3
private theorem d203_l2_ok : checkDesubChildren certSigmaS10Tbl h201_st (A0.setP 1 1) 0 T 2 d203_l2 = true := checkDesubChildren_cons_of d207_ok d203_l3_ok
private def d208 : DesubTree := (DL 0)
private theorem d208_ok : checkDesubTree certSigmaS10Tbl h201_st ((A0.setP 1 1).setS 0 1) d208 = true := rfl
private def d203_l1 : List DesubTree := d208 :: d203_l2
private theorem d203_l1_ok : checkDesubChildren certSigmaS10Tbl h201_st (A0.setP 1 1) 0 T 1 d203_l1 = true := checkDesubChildren_cons_of d208_ok d203_l2_ok
private def d209 : DesubTree := (DL 0)
private theorem d209_ok : checkDesubTree certSigmaS10Tbl h201_st ((A0.setP 1 1).setS 0 0) d209 = true := rfl
private def d203_l0 : List DesubTree := d209 :: d203_l1
private theorem d203_l0_ok : checkDesubChildren certSigmaS10Tbl h201_st (A0.setP 1 1) 0 T 0 d203_l0 = true := checkDesubChildren_cons_of d209_ok d203_l1_ok
private def d203 : DesubTree := BS 0 d203_l0
private theorem d203_ok : checkDesubTree certSigmaS10Tbl h201_st (A0.setP 1 1) d203 = true := checkDesubTree_branchS_of rfl d203_l0_ok
private def d202_l1 : List DesubTree := d203 :: d202_tl
private theorem d202_l1_ok : checkDesubChildren certSigmaS10Tbl h201_st A0 1 F 1 d202_l1 = true := checkDesubChildren_cons_of d203_ok d202_tl_ok
private def d210 : DesubTree := (DR 8)
private theorem d210_ok : checkDesubTree certSigmaS10Tbl h201_st (A0.setP 1 0) d210 = true := rfl
private def d202_l0 : List DesubTree := d210 :: d202_l1
private theorem d202_l0_ok : checkDesubChildren certSigmaS10Tbl h201_st A0 1 F 0 d202_l0 = true := checkDesubChildren_cons_of d210_ok d202_l1_ok
private def d202 : DesubTree := BP 1 d202_l0
private theorem d202_ok : checkDesubTree certSigmaS10Tbl h201_st A0 d202 = true := checkDesubTree_branchP_of rfl d202_l0_ok
private def h201 : HereWit := HD d202
private theorem h201_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,T,T,F,F,T,T,F,F,T] h201 = true := checkHereWit_deadDesub_of (st' := h201_st) rfl d202_ok
private def t211 : ShortTree := (SL (HS (SW 2370 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t211_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,T,T,F,F,T,T,F,F,T] t211 = true := rfl
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,T,T,F,F,T,T,F,F,T] t212 = true := rfl
private def t200 : ShortTree := SN (some h201) t211 t212
private theorem t200_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F,F,T,T,F,F,T] t200 = true := checkShortTree_node_of h201_ok t211_ok t212_ok
private def t197 : ShortTree := SN (some h198) t199 t200
private theorem t197_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,T,F,F,T] t197 = true := checkShortTree_node_of h198_ok t199_ok t200_ok
private def t213 : ShortTree := PF
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,T,F,F,T] t213 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t213
private theorem t195_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,T,F,F,T] t195 = true := checkShortTree_node_of h196_ok t197_ok t213_ok
private def t183 : ShortTree := SN (some h184) t185 t195
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,T,F,F,T] t183 = true := checkShortTree_node_of h184_ok t185_ok t195_ok
private def t180 : ShortTree := SN (some h181) t182 t183
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F,F,T] t180 = true := checkShortTree_node_of h181_ok t182_ok t183_ok
private def h215 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h215_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,T,T,F,F,T] h215 = true := rfl
private def h217 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,T,T,F,F,T] h217 = true := rfl
private def h219 : HereWit := (DF 2)
private theorem h219_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,F,T,T,F,F,T] h219 = true := rfl
private def t220 : ShortTree := PF
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,F,T,T,F,F,T] t220 = true := rfl
private def h222 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h222_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,F,T,T,F,F,T] h222 = true := rfl
private def h224 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h224_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,F,T,F,T,T,F,F,T] h224 = true := rfl
private def t225 : ShortTree := (SL (DF 2))
private theorem t225_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,F,T,F,T,T,F,F,T] t225 = true := rfl
private def t226 : ShortTree := PF
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,F,T,F,T,T,F,F,T] t226 = true := rfl
private def t223 : ShortTree := SN (some h224) t225 t226
private theorem t223_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,F,T,T,F,F,T] t223 = true := checkShortTree_node_of h224_ok t225_ok t226_ok
private def t227 : ShortTree := (PR 2 2)
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,F,T,T,F,F,T] t227 = true := rfl
private def t221 : ShortTree := SN (some h222) t223 t227
private theorem t221_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,F,T,T,F,F,T] t221 = true := checkShortTree_node_of h222_ok t223_ok t227_ok
private def t218 : ShortTree := SN (some h219) t220 t221
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,T,T,F,F,T] t218 = true := checkShortTree_node_of h219_ok t220_ok t221_ok
private def t228 : ShortTree := PF
private theorem t228_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,T,T,F,F,T] t228 = true := rfl
private def t216 : ShortTree := SN (some h217) t218 t228
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,T,T,F,F,T] t216 = true := checkShortTree_node_of h217_ok t218_ok t228_ok
private def t229 : ShortTree := PF
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,T,T,F,F,T] t229 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t229
private theorem t214_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F,F,T] t214 = true := checkShortTree_node_of h215_ok t216_ok t229_ok
private def t178 : ShortTree := SN (some h179) t180 t214
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T] t178 = true := checkShortTree_node_of h179_ok t180_ok t214_ok
private def t230 : ShortTree := PF
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T] t230 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t230
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T] t176 = true := checkShortTree_node_of h177_ok t178_ok t230_ok
private def t152 : ShortTree := SN (some h153) t154 t176
private theorem t152_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T] t152 = true := checkShortTree_node_of h153_ok t154_ok t176_ok
private def t149 : ShortTree := SN (some h150) t151 t152
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T] t149 = true := checkShortTree_node_of h150_ok t151_ok t152_ok
private def t231 : ShortTree := (PR 2 2)
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T] t231 = true := rfl
private def t141 : ShortTree := SN (some h142) t149 t231
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T] t141 = true := checkShortTree_node_of h142_ok t149_ok t231_ok
private def h233_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F]] [F] []),(SF [1] [] [F,T,T,F] [F,T,T]),(SF [2] [] [F,T,T,F] [F,T,T])] 7)
private def d234_tl : List DesubTree := [(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d234_tl_ok : checkDesubChildren certSigmaS10Tbl h233_st A0 1 F 2 d234_tl = true := rfl
private def d235_tl : List DesubTree := [(DG 0 1),(DL 0),(BP 2 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d235_tl_ok : checkDesubChildren certSigmaS10Tbl h233_st (A0.setP 1 1) 0 T 6 d235_tl = true := rfl
private def d236 : DesubTree := (DG 0 1)
private theorem d236_ok : checkDesubTree certSigmaS10Tbl h233_st ((A0.setP 1 1).setS 0 5) d236 = true := rfl
private def d235_l5 : List DesubTree := d236 :: d235_tl
private theorem d235_l5_ok : checkDesubChildren certSigmaS10Tbl h233_st (A0.setP 1 1) 0 T 5 d235_l5 = true := checkDesubChildren_cons_of d236_ok d235_tl_ok
private def d237 : DesubTree := (DL 0)
private theorem d237_ok : checkDesubTree certSigmaS10Tbl h233_st ((A0.setP 1 1).setS 0 4) d237 = true := rfl
private def d235_l4 : List DesubTree := d237 :: d235_l5
private theorem d235_l4_ok : checkDesubChildren certSigmaS10Tbl h233_st (A0.setP 1 1) 0 T 4 d235_l4 = true := checkDesubChildren_cons_of d237_ok d235_l5_ok
private def d238 : DesubTree := (DG 0 1)
private theorem d238_ok : checkDesubTree certSigmaS10Tbl h233_st ((A0.setP 1 1).setS 0 3) d238 = true := rfl
private def d235_l3 : List DesubTree := d238 :: d235_l4
private theorem d235_l3_ok : checkDesubChildren certSigmaS10Tbl h233_st (A0.setP 1 1) 0 T 3 d235_l3 = true := checkDesubChildren_cons_of d238_ok d235_l4_ok
private def d239 : DesubTree := (DG 0 1)
private theorem d239_ok : checkDesubTree certSigmaS10Tbl h233_st ((A0.setP 1 1).setS 0 2) d239 = true := rfl
private def d235_l2 : List DesubTree := d239 :: d235_l3
private theorem d235_l2_ok : checkDesubChildren certSigmaS10Tbl h233_st (A0.setP 1 1) 0 T 2 d235_l2 = true := checkDesubChildren_cons_of d239_ok d235_l3_ok
private def d240 : DesubTree := (DL 0)
private theorem d240_ok : checkDesubTree certSigmaS10Tbl h233_st ((A0.setP 1 1).setS 0 1) d240 = true := rfl
private def d235_l1 : List DesubTree := d240 :: d235_l2
private theorem d235_l1_ok : checkDesubChildren certSigmaS10Tbl h233_st (A0.setP 1 1) 0 T 1 d235_l1 = true := checkDesubChildren_cons_of d240_ok d235_l2_ok
private def d241 : DesubTree := (DL 0)
private theorem d241_ok : checkDesubTree certSigmaS10Tbl h233_st ((A0.setP 1 1).setS 0 0) d241 = true := rfl
private def d235_l0 : List DesubTree := d241 :: d235_l1
private theorem d235_l0_ok : checkDesubChildren certSigmaS10Tbl h233_st (A0.setP 1 1) 0 T 0 d235_l0 = true := checkDesubChildren_cons_of d241_ok d235_l1_ok
private def d235 : DesubTree := BS 0 d235_l0
private theorem d235_ok : checkDesubTree certSigmaS10Tbl h233_st (A0.setP 1 1) d235 = true := checkDesubTree_branchS_of rfl d235_l0_ok
private def d234_l1 : List DesubTree := d235 :: d234_tl
private theorem d234_l1_ok : checkDesubChildren certSigmaS10Tbl h233_st A0 1 F 1 d234_l1 = true := checkDesubChildren_cons_of d235_ok d234_tl_ok
private def d242 : DesubTree := (DR 8)
private theorem d242_ok : checkDesubTree certSigmaS10Tbl h233_st (A0.setP 1 0) d242 = true := rfl
private def d234_l0 : List DesubTree := d242 :: d234_l1
private theorem d234_l0_ok : checkDesubChildren certSigmaS10Tbl h233_st A0 1 F 0 d234_l0 = true := checkDesubChildren_cons_of d242_ok d234_l1_ok
private def d234 : DesubTree := BP 1 d234_l0
private theorem d234_ok : checkDesubTree certSigmaS10Tbl h233_st A0 d234 = true := checkDesubTree_branchP_of rfl d234_l0_ok
private def h233 : HereWit := HD d234
private theorem h233_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T] h233 = true := checkHereWit_deadDesub_of (st' := h233_st) rfl d234_ok
private def h244 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h244_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T] h244 = true := rfl
private def h246 : HereWit := (DF 2)
private theorem h246_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,T] h246 = true := rfl
private def t247 : ShortTree := PF
private theorem t247_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,T] t247 = true := rfl
private def h249 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h249_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,T] h249 = true := rfl
private def h251 : HereWit := (HS (SW 2371 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h251_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,F,T,T] h251 = true := rfl
private def h253 : HereWit := (DF 2)
private theorem h253_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,F,F,T,T] h253 = true := rfl
private def t254 : ShortTree := PF
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,F,F,T,T] t254 = true := rfl
private def h256 : HereWit := (DF 2)
private theorem h256_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,F,F,T,T] h256 = true := rfl
private def t257 : ShortTree := PF
private theorem t257_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,F,F,T,T] t257 = true := rfl
private def h259 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h259_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,F,F,T,T] h259 = true := rfl
private def h261 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h261_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F,F,T,F,F,T,T] h261 = true := rfl
private def t262 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t262_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F,F,T,F,F,T,T] t262 = true := rfl
private def t263 : ShortTree := PF
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F,F,T,F,F,T,T] t263 = true := rfl
private def t260 : ShortTree := SN (some h261) t262 t263
private theorem t260_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,F,F,T,T] t260 = true := checkShortTree_node_of h261_ok t262_ok t263_ok
private def t264 : ShortTree := PF
private theorem t264_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,F,F,T,T] t264 = true := rfl
private def t258 : ShortTree := SN (some h259) t260 t264
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,F,F,T,T] t258 = true := checkShortTree_node_of h259_ok t260_ok t264_ok
private def t255 : ShortTree := SN (some h256) t257 t258
private theorem t255_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,F,F,T,T] t255 = true := checkShortTree_node_of h256_ok t257_ok t258_ok
private def t252 : ShortTree := SN (some h253) t254 t255
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,F,T,T] t252 = true := checkShortTree_node_of h253_ok t254_ok t255_ok
private def t265 : ShortTree := PF
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,F,T,T] t265 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t265
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t265_ok
private def h267 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h267_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,T] h267 = true := rfl
private def h269 : HereWit := (DF 2)
private theorem h269_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F,F,T,T] h269 = true := rfl
private def t270 : ShortTree := PF
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F,F,T,T] t270 = true := rfl
private def h272 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h272_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,T,T,F,F,T,T] h272 = true := rfl
private def h274 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h274_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,T,T,F,F,T,T] h274 = true := rfl
private def h276 : HereWit := (DF 2)
private theorem h276_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,F,T,T,F,F,T,T] h276 = true := rfl
private def t277 : ShortTree := PF
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,F,T,T,F,F,T,T] t277 = true := rfl
private def h279 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h279_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,F,T,T,F,F,T,T] h279 = true := rfl
private def t280 : ShortTree := (SL (HS (SW 2372 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,F,T,T,F,F,T,T] t280 = true := rfl
private def t281 : ShortTree := (SL (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)])))
private theorem t281_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,F,T,T,F,F,T,T] t281 = true := rfl
private def t278 : ShortTree := SN (some h279) t280 t281
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,F,T,T,F,F,T,T] t278 = true := checkShortTree_node_of h279_ok t280_ok t281_ok
private def t275 : ShortTree := SN (some h276) t277 t278
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,T,T,F,F,T,T] t275 = true := checkShortTree_node_of h276_ok t277_ok t278_ok
private def t282 : ShortTree := PF
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,T,T,F,F,T,T] t282 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t282
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,T,T,F,F,T,T] t273 = true := checkShortTree_node_of h274_ok t275_ok t282_ok
private def t283 : ShortTree := PF
private theorem t283_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,T,T,F,F,T,T] t283 = true := rfl
private def t271 : ShortTree := SN (some h272) t273 t283
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F,F,T,T] t271 = true := checkShortTree_node_of h272_ok t273_ok t283_ok
private def t268 : ShortTree := SN (some h269) t270 t271
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,T] t268 = true := checkShortTree_node_of h269_ok t270_ok t271_ok
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,T] t284 = true := rfl
private def t266 : ShortTree := SN (some h267) t268 t284
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,T] t266 = true := checkShortTree_node_of h267_ok t268_ok t284_ok
private def t248 : ShortTree := SN (some h249) t250 t266
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,T] t248 = true := checkShortTree_node_of h249_ok t250_ok t266_ok
private def t245 : ShortTree := SN (some h246) t247 t248
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T] t245 = true := checkShortTree_node_of h246_ok t247_ok t248_ok
private def h286_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F]] [F] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T])] 7)
private def d287_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d287_tl_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 F 2 d287_tl = true := rfl
private def d288_tl : List DesubTree := [(DG 0 1),(DL 0),(BP 2 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d288_tl_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setP 1 1) 0 T 6 d288_tl = true := rfl
private def d289 : DesubTree := (DG 0 1)
private theorem d289_ok : checkDesubTree certSigmaS10Tbl h286_st ((A0.setP 1 1).setS 0 5) d289 = true := rfl
private def d288_l5 : List DesubTree := d289 :: d288_tl
private theorem d288_l5_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setP 1 1) 0 T 5 d288_l5 = true := checkDesubChildren_cons_of d289_ok d288_tl_ok
private def d290 : DesubTree := (DL 0)
private theorem d290_ok : checkDesubTree certSigmaS10Tbl h286_st ((A0.setP 1 1).setS 0 4) d290 = true := rfl
private def d288_l4 : List DesubTree := d290 :: d288_l5
private theorem d288_l4_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setP 1 1) 0 T 4 d288_l4 = true := checkDesubChildren_cons_of d290_ok d288_l5_ok
private def d291 : DesubTree := (DG 0 1)
private theorem d291_ok : checkDesubTree certSigmaS10Tbl h286_st ((A0.setP 1 1).setS 0 3) d291 = true := rfl
private def d288_l3 : List DesubTree := d291 :: d288_l4
private theorem d288_l3_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setP 1 1) 0 T 3 d288_l3 = true := checkDesubChildren_cons_of d291_ok d288_l4_ok
private def d292 : DesubTree := (DG 0 1)
private theorem d292_ok : checkDesubTree certSigmaS10Tbl h286_st ((A0.setP 1 1).setS 0 2) d292 = true := rfl
private def d288_l2 : List DesubTree := d292 :: d288_l3
private theorem d288_l2_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setP 1 1) 0 T 2 d288_l2 = true := checkDesubChildren_cons_of d292_ok d288_l3_ok
private def d293 : DesubTree := (DL 0)
private theorem d293_ok : checkDesubTree certSigmaS10Tbl h286_st ((A0.setP 1 1).setS 0 1) d293 = true := rfl
private def d288_l1 : List DesubTree := d293 :: d288_l2
private theorem d288_l1_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setP 1 1) 0 T 1 d288_l1 = true := checkDesubChildren_cons_of d293_ok d288_l2_ok
private def d294 : DesubTree := (DL 0)
private theorem d294_ok : checkDesubTree certSigmaS10Tbl h286_st ((A0.setP 1 1).setS 0 0) d294 = true := rfl
private def d288_l0 : List DesubTree := d294 :: d288_l1
private theorem d288_l0_ok : checkDesubChildren certSigmaS10Tbl h286_st (A0.setP 1 1) 0 T 0 d288_l0 = true := checkDesubChildren_cons_of d294_ok d288_l1_ok
private def d288 : DesubTree := BS 0 d288_l0
private theorem d288_ok : checkDesubTree certSigmaS10Tbl h286_st (A0.setP 1 1) d288 = true := checkDesubTree_branchS_of rfl d288_l0_ok
private def d287_l1 : List DesubTree := d288 :: d287_tl
private theorem d287_l1_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 F 1 d287_l1 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d295 : DesubTree := (DR 8)
private theorem d295_ok : checkDesubTree certSigmaS10Tbl h286_st (A0.setP 1 0) d295 = true := rfl
private def d287_l0 : List DesubTree := d295 :: d287_l1
private theorem d287_l0_ok : checkDesubChildren certSigmaS10Tbl h286_st A0 1 F 0 d287_l0 = true := checkDesubChildren_cons_of d295_ok d287_l1_ok
private def d287 : DesubTree := BP 1 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS10Tbl h286_st A0 d287 = true := checkDesubTree_branchP_of rfl d287_l0_ok
private def h286 : HereWit := HD d287
private theorem h286_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,T,T] h286 = true := checkHereWit_deadDesub_of (st' := h286_st) rfl d287_ok
private def h297 : HereWit := (HS (SW 2373 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))
private theorem h297_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,T,T] h297 = true := rfl
private def h299 : HereWit := (DF 2)
private theorem h299_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,F,T,T] h299 = true := rfl
private def t300 : ShortTree := PF
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,F,T,T] t300 = true := rfl
private def h302 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 5 0),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1)]),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8)]))
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,F,T,T] h302 = true := rfl
private def h304 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 5 0),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 1 1),(DG 1 1)]),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8)]))
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,F,F,T,F,T,T] h304 = true := rfl
private def h306 : HereWit := (DF 2)
private theorem h306_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,F,T,F,F,T,F,T,T] h306 = true := rfl
private def t307 : ShortTree := PF
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,F,T,F,F,T,F,T,T] t307 = true := rfl
private def h309 : HereWit := (DF 2)
private theorem h309_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,F,T,F,F,T,F,T,T] h309 = true := rfl
private def t310 : ShortTree := PF
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,F,F,T,F,T,T] t310 = true := rfl
private def h312_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T])] 7)
private def d313_tl : List DesubTree := [(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]
private theorem d313_tl_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 1 F 2 d313_tl = true := rfl
private def d314_tl : List DesubTree := [(DG 0 1),(DL 0),(BP 2 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1),(BP 2 [(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 5 0),(DG 4 1),(DG 5 0)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]
private theorem d314_tl_ok : checkDesubChildren certSigmaS10Tbl h312_st (A0.setP 1 1) 0 T 6 d314_tl = true := rfl
private def d315 : DesubTree := (DG 0 1)
private theorem d315_ok : checkDesubTree certSigmaS10Tbl h312_st ((A0.setP 1 1).setS 0 5) d315 = true := rfl
private def d314_l5 : List DesubTree := d315 :: d314_tl
private theorem d314_l5_ok : checkDesubChildren certSigmaS10Tbl h312_st (A0.setP 1 1) 0 T 5 d314_l5 = true := checkDesubChildren_cons_of d315_ok d314_tl_ok
private def d316 : DesubTree := (DL 0)
private theorem d316_ok : checkDesubTree certSigmaS10Tbl h312_st ((A0.setP 1 1).setS 0 4) d316 = true := rfl
private def d314_l4 : List DesubTree := d316 :: d314_l5
private theorem d314_l4_ok : checkDesubChildren certSigmaS10Tbl h312_st (A0.setP 1 1) 0 T 4 d314_l4 = true := checkDesubChildren_cons_of d316_ok d314_l5_ok
private def d317 : DesubTree := (DG 0 1)
private theorem d317_ok : checkDesubTree certSigmaS10Tbl h312_st ((A0.setP 1 1).setS 0 3) d317 = true := rfl
private def d314_l3 : List DesubTree := d317 :: d314_l4
private theorem d314_l3_ok : checkDesubChildren certSigmaS10Tbl h312_st (A0.setP 1 1) 0 T 3 d314_l3 = true := checkDesubChildren_cons_of d317_ok d314_l4_ok
private def d318 : DesubTree := (DG 0 1)
private theorem d318_ok : checkDesubTree certSigmaS10Tbl h312_st ((A0.setP 1 1).setS 0 2) d318 = true := rfl
private def d314_l2 : List DesubTree := d318 :: d314_l3
private theorem d314_l2_ok : checkDesubChildren certSigmaS10Tbl h312_st (A0.setP 1 1) 0 T 2 d314_l2 = true := checkDesubChildren_cons_of d318_ok d314_l3_ok
private def d319 : DesubTree := (DL 0)
private theorem d319_ok : checkDesubTree certSigmaS10Tbl h312_st ((A0.setP 1 1).setS 0 1) d319 = true := rfl
private def d314_l1 : List DesubTree := d319 :: d314_l2
private theorem d314_l1_ok : checkDesubChildren certSigmaS10Tbl h312_st (A0.setP 1 1) 0 T 1 d314_l1 = true := checkDesubChildren_cons_of d319_ok d314_l2_ok
private def d320 : DesubTree := (DL 0)
private theorem d320_ok : checkDesubTree certSigmaS10Tbl h312_st ((A0.setP 1 1).setS 0 0) d320 = true := rfl
private def d314_l0 : List DesubTree := d320 :: d314_l1
private theorem d314_l0_ok : checkDesubChildren certSigmaS10Tbl h312_st (A0.setP 1 1) 0 T 0 d314_l0 = true := checkDesubChildren_cons_of d320_ok d314_l1_ok
private def d314 : DesubTree := BS 0 d314_l0
private theorem d314_ok : checkDesubTree certSigmaS10Tbl h312_st (A0.setP 1 1) d314 = true := checkDesubTree_branchS_of rfl d314_l0_ok
private def d313_l1 : List DesubTree := d314 :: d313_tl
private theorem d313_l1_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 1 F 1 d313_l1 = true := checkDesubChildren_cons_of d314_ok d313_tl_ok
private def d321 : DesubTree := (DR 8)
private theorem d321_ok : checkDesubTree certSigmaS10Tbl h312_st (A0.setP 1 0) d321 = true := rfl
private def d313_l0 : List DesubTree := d321 :: d313_l1
private theorem d313_l0_ok : checkDesubChildren certSigmaS10Tbl h312_st A0 1 F 0 d313_l0 = true := checkDesubChildren_cons_of d321_ok d313_l1_ok
private def d313 : DesubTree := BP 1 d313_l0
private theorem d313_ok : checkDesubTree certSigmaS10Tbl h312_st A0 d313 = true := checkDesubTree_branchP_of rfl d313_l0_ok
private def h312 : HereWit := HD d313
private theorem h312_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,F,F,T,F,T,T] h312 = true := checkHereWit_deadDesub_of (st' := h312_st) rfl d313_ok
private def t322 : ShortTree := (SL (HS (SW 2374 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,F,F,T,F,T,T] t322 = true := rfl
private def t323 : ShortTree := PF
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,F,F,T,F,T,T] t323 = true := rfl
private def t311 : ShortTree := SN (some h312) t322 t323
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,F,F,T,F,T,T] t311 = true := checkShortTree_node_of h312_ok t322_ok t323_ok
private def t308 : ShortTree := SN (some h309) t310 t311
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,F,F,T,F,T,T] t308 = true := checkShortTree_node_of h309_ok t310_ok t311_ok
private def t305 : ShortTree := SN (some h306) t307 t308
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,F,T,F,T,T] t305 = true := checkShortTree_node_of h306_ok t307_ok t308_ok
private def t324 : ShortTree := PF
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,F,T,F,T,T] t324 = true := rfl
private def t303 : ShortTree := SN (some h304) t305 t324
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,F,T,F,T,T] t303 = true := checkShortTree_node_of h304_ok t305_ok t324_ok
private def h326 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h326_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,T,F,F,T,F,T,T] h326 = true := rfl
private def h328 : HereWit := (DF 2)
private theorem h328_ok : checkHereWit certSigmaS10Tbl st_2359 3 [F,T,T,F,F,T,F,T,T] h328 = true := rfl
private def t329 : ShortTree := PF
private theorem t329_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,T,F,F,T,F,T,T] t329 = true := rfl
private def h331 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h331_ok : checkHereWit certSigmaS10Tbl st_2359 3 [T,F,T,T,F,F,T,F,T,T] h331 = true := rfl
private def t332 : ShortTree := (SN (some (HS (SW 2375 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (SL (DF 2)) PF)
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,T,T,F,F,T,F,T,T] t332 = true := rfl
private def t333 : ShortTree := PF
private theorem t333_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,T,T,F,F,T,F,T,T] t333 = true := rfl
private def t330 : ShortTree := SN (some h331) t332 t333
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T,F,F,T,F,T,T] t330 = true := checkShortTree_node_of h331_ok t332_ok t333_ok
private def t327 : ShortTree := SN (some h328) t329 t330
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T,F,F,T,F,T,T] t327 = true := checkShortTree_node_of h328_ok t329_ok t330_ok
private def t334 : ShortTree := PF
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T,F,F,T,F,T,T] t334 = true := rfl
private def t325 : ShortTree := SN (some h326) t327 t334
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,F,T,F,T,T] t325 = true := checkShortTree_node_of h326_ok t327_ok t334_ok
private def t301 : ShortTree := SN (some h302) t303 t325
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,F,T,F,T,T] t301 = true := checkShortTree_node_of h302_ok t303_ok t325_ok
private def t298 : ShortTree := SN (some h299) t300 t301
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,F,T,F,T,T] t298 = true := checkShortTree_node_of h299_ok t300_ok t301_ok
private def t335 : ShortTree := PF
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,F,T,T] t335 = true := rfl
private def t296 : ShortTree := SN (some h297) t298 t335
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,F,T,T] t296 = true := checkShortTree_node_of h297_ok t298_ok t335_ok
private def t336 : ShortTree := PF
private theorem t336_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,F,T,T] t336 = true := rfl
private def t285 : ShortTree := SN (some h286) t296 t336
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,F,T,T] t285 = true := checkShortTree_node_of h286_ok t296_ok t336_ok
private def t243 : ShortTree := SN (some h244) t245 t285
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [F,T,T] t243 = true := checkShortTree_node_of h244_ok t245_ok t285_ok
private def t337 : ShortTree := PF
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T,T] t337 = true := rfl
private def t232 : ShortTree := SN (some h233) t243 t337
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T,T] t232 = true := checkShortTree_node_of h233_ok t243_ok t337_ok
private def t139 : ShortTree := SN (some h140) t141 t232
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [T] t139 = true := checkShortTree_node_of h140_ok t141_ok t232_ok
private def t0 : ShortTree := SN none t1 t139
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_2359 3 F [] t0 = true := checkShortTree_node_of rfl t1_ok t139_ok
private theorem st_2359_ok : ∃ st mv, certSigmaS10Tbl.get 2359 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2359) (mv := MF 3 F (LS (SW 2834 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2360 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F]] [F] [])] 3)
private def h340 : HereWit := (DF 3)
private theorem h340_ok : checkHereWit certSigmaS10Tbl st_2360 2 [F] h340 = true := rfl
private def t341 : ShortTree := (PR 3 2)
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_2360 2 F [F,F] t341 = true := rfl
private def h343 : HereWit := (DF 7)
private theorem h343_ok : checkHereWit certSigmaS10Tbl st_2360 2 [T,F] h343 = true := rfl
private def t344 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF))) (PR 3 2)) PF))) PF)
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_2360 2 F [F,T,F] t344 = true := rfl
private def t345 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2836 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2837 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t345_ok : checkShortTree certSigmaS10Tbl st_2360 2 F [T,T,F] t345 = true := rfl
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_2360 2 F [T,F] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t339 : ShortTree := SN (some h340) t341 t342
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_2360 2 F [F] t339 = true := checkShortTree_node_of h340_ok t341_ok t342_ok
private def t346 : ShortTree := (PR 9 1)
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_2360 2 F [T] t346 = true := rfl
private def t338 : ShortTree := SN none t339 t346
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_2360 2 F [] t338 = true := checkShortTree_node_of rfl t339_ok t346_ok
private theorem st_2360_ok : ∃ st mv, certSigmaS10Tbl.get 2360 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2360) (mv := MF 2 F (LS (SW 2835 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t338) rfl (checkSigmaMove_freeze_of rfl rfl t338_ok)

private def st_2361 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def h349 : HereWit := (DF 3)
private theorem h349_ok : checkHereWit certSigmaS10Tbl st_2361 2 [F] h349 = true := rfl
private def t350 : ShortTree := (PR 3 2)
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_2361 2 F [F,F] t350 = true := rfl
private def h352 : HereWit := (DF 7)
private theorem h352_ok : checkHereWit certSigmaS10Tbl st_2361 2 [T,F] h352 = true := rfl
private def t353 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF))) (PR 3 2)) PF))) PF)
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_2361 2 F [F,T,F] t353 = true := rfl
private def t354 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2839 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2840 0 1 0 0 [0,1,3,2,7,4,5,6]))))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_2361 2 F [T,T,F] t354 = true := rfl
private def t351 : ShortTree := SN (some h352) t353 t354
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_2361 2 F [T,F] t351 = true := checkShortTree_node_of h352_ok t353_ok t354_ok
private def t348 : ShortTree := SN (some h349) t350 t351
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_2361 2 F [F] t348 = true := checkShortTree_node_of h349_ok t350_ok t351_ok
private def t355 : ShortTree := (PR 7 0)
private theorem t355_ok : checkShortTree certSigmaS10Tbl st_2361 2 F [T] t355 = true := rfl
private def t347 : ShortTree := SN none t348 t355
private theorem t347_ok : checkShortTree certSigmaS10Tbl st_2361 2 F [] t347 = true := checkShortTree_node_of rfl t348_ok t355_ok
private theorem st_2361_ok : ∃ st mv, certSigmaS10Tbl.get 2361 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2361) (mv := MF 2 F (LS (SW 2838 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t347) rfl (checkSigmaMove_freeze_of rfl rfl t347_ok)

private def sl0 : List SigmaMove := [
  (MF 2 T (LS (SW 2841 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) (PL 7 0))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2362 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 2842 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 3 1))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2363 sl1 = true := rfl

private def st_2364 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F]] [F] [])] 3)
private def h358 : HereWit := (DF 3)
private theorem h358_ok : checkHereWit certSigmaS10Tbl st_2364 2 [F] h358 = true := rfl
private def t359 : ShortTree := (PR 3 2)
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_2364 2 F [F,F] t359 = true := rfl
private def h361 : HereWit := (DF 7)
private theorem h361_ok : checkHereWit certSigmaS10Tbl st_2364 2 [T,F] h361 = true := rfl
private def t362 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2836 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2839 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF))) (PR 3 2)) PF))) PF)
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_2364 2 F [F,T,F] t362 = true := rfl
private def t363 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2844 0 1 0 0 [0,1,3,2,7,4,5,6]))))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_2364 2 F [T,T,F] t363 = true := rfl
private def t360 : ShortTree := SN (some h361) t362 t363
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_2364 2 F [T,F] t360 = true := checkShortTree_node_of h361_ok t362_ok t363_ok
private def t357 : ShortTree := SN (some h358) t359 t360
private theorem t357_ok : checkShortTree certSigmaS10Tbl st_2364 2 F [F] t357 = true := checkShortTree_node_of h358_ok t359_ok t360_ok
private def t364 : ShortTree := (PR 7 0)
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_2364 2 F [T] t364 = true := rfl
private def t356 : ShortTree := SN none t357 t364
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_2364 2 F [] t356 = true := checkShortTree_node_of rfl t357_ok t364_ok
private theorem st_2364_ok : ∃ st mv, certSigmaS10Tbl.get 2364 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2364) (mv := MF 2 F (LS (SW 2843 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t356) rfl (checkSigmaMove_freeze_of rfl rfl t356_ok)

private def st_2365 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def h367 : HereWit := (DF 3)
private theorem h367_ok : checkHereWit certSigmaS10Tbl st_2365 2 [F] h367 = true := rfl
private def t368 : ShortTree := (PR 3 2)
private theorem t368_ok : checkShortTree certSigmaS10Tbl st_2365 2 F [F,F] t368 = true := rfl
private def h370 : HereWit := (DF 7)
private theorem h370_ok : checkHereWit certSigmaS10Tbl st_2365 2 [T,F] h370 = true := rfl
private def t371 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2840 1 0 0 0 [7,6,5,4,0,2,3,1])))) PF))) (PR 3 2)) PF))) PF)
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_2365 2 F [F,T,F] t371 = true := rfl
private def t372 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2844 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_2365 2 F [T,T,F] t372 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_2365 2 F [T,F] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_2365 2 F [F] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t373 : ShortTree := (PR 7 0)
private theorem t373_ok : checkShortTree certSigmaS10Tbl st_2365 2 F [T] t373 = true := rfl
private def t365 : ShortTree := SN none t366 t373
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_2365 2 F [] t365 = true := checkShortTree_node_of rfl t366_ok t373_ok
private theorem st_2365_ok : ∃ st mv, certSigmaS10Tbl.get 2365 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2365) (mv := MF 2 F (LS (SW 2845 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t365) rfl (checkSigmaMove_freeze_of rfl rfl t365_ok)

private def st_2366 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def t375 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2837 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF))) (PR 3 2)) PF))) PF) (PR 7 0)))
private theorem t375_ok : checkShortTree certSigmaS10Tbl st_2366 2 F [F] t375 = true := rfl
private def t376 : ShortTree := (PR 7 0)
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_2366 2 F [T] t376 = true := rfl
private def t374 : ShortTree := SN none t375 t376
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_2366 2 F [] t374 = true := checkShortTree_node_of rfl t375_ok t376_ok
private theorem st_2366_ok : ∃ st mv, certSigmaS10Tbl.get 2366 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2366) (mv := MF 2 F (LS (SW 2846 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t374) rfl (checkSigmaMove_freeze_of rfl rfl t374_ok)

private def st_2367 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t377 : ShortTree := (SN none (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 9 1) (SN (some (HS (SW 2848 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 3 2))) PF) PF)) PF))) (PR 3 2)) (PR 7 0)))
private theorem t377_ok : checkShortTree certSigmaS10Tbl st_2367 2 F [] t377 = true := rfl
private theorem st_2367_ok : ∃ st mv, certSigmaS10Tbl.get 2367 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2367) (mv := MF 2 F (LS (SW 2847 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t377) rfl (checkSigmaMove_freeze_of rfl rfl t377_ok)

private def st_2368 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F]] [F] [])] 3)
private def h380 : HereWit := (DF 3)
private theorem h380_ok : checkHereWit certSigmaS10Tbl st_2368 2 [F] h380 = true := rfl
private def t381 : ShortTree := (PL 3 1)
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,F] t381 = true := rfl
private def h383 : HereWit := (DF 9)
private theorem h383_ok : checkHereWit certSigmaS10Tbl st_2368 2 [F,T] h383 = true := rfl
private def h385 : HereWit := (DF 7)
private theorem h385_ok : checkHereWit certSigmaS10Tbl st_2368 2 [F,T,F] h385 = true := rfl
private def t386 : ShortTree := (PL 7 0)
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,F] t386 = true := rfl
private def h388 : HereWit := (DF 3)
private theorem h388_ok : checkHereWit certSigmaS10Tbl st_2368 2 [F,T,F,T] h388 = true := rfl
private def t389 : ShortTree := PF
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T,F] t389 = true := rfl
private def h391 : HereWit := (DF 7)
private theorem h391_ok : checkHereWit certSigmaS10Tbl st_2368 2 [F,T,F,T,T] h391 = true := rfl
private def h393 : HereWit := (HD (BP 1 [(BS 1 [(DL 4),(DL 4),(DG 5 0),(DG 5 0),(DL 4),(DG 5 0),(DG 5 0),(DL 4),(DG 5 0),(DG 5 0),(DG 5 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h393_ok : checkHereWit certSigmaS10Tbl st_2368 2 [F,T,F,T,T,F] h393 = true := rfl
private def h395 : HereWit := (DF 3)
private theorem h395_ok : checkHereWit certSigmaS10Tbl st_2368 2 [F,T,F,T,T,F,F] h395 = true := rfl
private def t396 : ShortTree := PF
private theorem t396_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T,T,F,F,F] t396 = true := rfl
private def h398 : HereWit := (DF 9)
private theorem h398_ok : checkHereWit certSigmaS10Tbl st_2368 2 [F,T,F,T,T,F,F,T] h398 = true := rfl
private def t399 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HD (BS 1 [(DL 4),(DL 4),(DL 7),(DL 7),(DL 4),(DL 7),(DL 7),(DL 4),(DL 7),(DL 7),(BP 1 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)])]))) PF)))
private theorem t399_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T,T,F,F,T,F] t399 = true := rfl
private def t400 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)
private theorem t400_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T,T,F,F,T,T] t400 = true := rfl
private def t397 : ShortTree := SN (some h398) t399 t400
private theorem t397_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T,T,F,F,T] t397 = true := checkShortTree_node_of h398_ok t399_ok t400_ok
private def t394 : ShortTree := SN (some h395) t396 t397
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T,T,F,F] t394 = true := checkShortTree_node_of h395_ok t396_ok t397_ok
private def t401 : ShortTree := PF
private theorem t401_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T,T,F,T] t401 = true := rfl
private def t392 : ShortTree := SN (some h393) t394 t401
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T,T,F] t392 = true := checkShortTree_node_of h393_ok t394_ok t401_ok
private def t402 : ShortTree := PF
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T,T,T] t402 = true := rfl
private def t390 : ShortTree := SN (some h391) t392 t402
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T,T] t390 = true := checkShortTree_node_of h391_ok t392_ok t402_ok
private def t387 : ShortTree := SN (some h388) t389 t390
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F,T] t387 = true := checkShortTree_node_of h388_ok t389_ok t390_ok
private def t384 : ShortTree := SN (some h385) t386 t387
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,F] t384 = true := checkShortTree_node_of h385_ok t386_ok t387_ok
private def t403 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t403_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T,T] t403 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t403
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F,T] t382 = true := checkShortTree_node_of h383_ok t384_ok t403_ok
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [F] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t404 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HS (SW 2848 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) PF)) PF) PF))) PF) PF))
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [T] t404 = true := rfl
private def t378 : ShortTree := SN none t379 t404
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_2368 2 T [] t378 = true := checkShortTree_node_of rfl t379_ok t404_ok
private theorem st_2368_ok : ∃ st mv, certSigmaS10Tbl.get 2368 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2368) (mv := MF 2 T (LS (SW 2849 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t378) rfl (checkSigmaMove_freeze_of rfl rfl t378_ok)

private def st_2369 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F]] [F] [])] 3)
private def h407 : HereWit := (DF 3)
private theorem h407_ok : checkHereWit certSigmaS10Tbl st_2369 2 [F] h407 = true := rfl
private def t408 : ShortTree := (PL 3 1)
private theorem t408_ok : checkShortTree certSigmaS10Tbl st_2369 2 T [F,F] t408 = true := rfl
private def h410 : HereWit := (DF 7)
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_2369 2 [F,T] h410 = true := rfl
private def t411 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HS (SW 2851 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HS (SW 2852 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SL (DF 7)) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF))) PF) PF)))
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_2369 2 T [F,T,F] t411 = true := rfl
private def t412 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_2369 2 T [F,T,T] t412 = true := rfl
private def t409 : ShortTree := SN (some h410) t411 t412
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_2369 2 T [F,T] t409 = true := checkShortTree_node_of h410_ok t411_ok t412_ok
private def t406 : ShortTree := SN (some h407) t408 t409
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_2369 2 T [F] t406 = true := checkShortTree_node_of h407_ok t408_ok t409_ok
private def t413 : ShortTree := (PL 7 0)
private theorem t413_ok : checkShortTree certSigmaS10Tbl st_2369 2 T [T] t413 = true := rfl
private def t405 : ShortTree := SN none t406 t413
private theorem t405_ok : checkShortTree certSigmaS10Tbl st_2369 2 T [] t405 = true := checkShortTree_node_of rfl t406_ok t413_ok
private theorem st_2369_ok : ∃ st mv, certSigmaS10Tbl.get 2369 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2369) (mv := MF 2 T (LS (SW 2850 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t405) rfl (checkSigmaMove_freeze_of rfl rfl t405_ok)

private def st_2370 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def t415 : ShortTree := (PR 7 0)
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_2370 2 F [F] t415 = true := rfl
private def h417 : HereWit := (DF 7)
private theorem h417_ok : checkHereWit certSigmaS10Tbl st_2370 2 [T] h417 = true := rfl
private def t418 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) (PR 7 0)) PF))) (PR 3 2))
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_2370 2 F [F,T] t418 = true := rfl
private def t419 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (HS (SW 2854 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HS (SW 2855 0 1 0 0 [0,1,3,2,7,4,5,6]))) PF))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_2370 2 F [T,T] t419 = true := rfl
private def t416 : ShortTree := SN (some h417) t418 t419
private theorem t416_ok : checkShortTree certSigmaS10Tbl st_2370 2 F [T] t416 = true := checkShortTree_node_of h417_ok t418_ok t419_ok
private def t414 : ShortTree := SN none t415 t416
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_2370 2 F [] t414 = true := checkShortTree_node_of rfl t415_ok t416_ok
private theorem st_2370_ok : ∃ st mv, certSigmaS10Tbl.get 2370 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2370) (mv := MF 2 F (LS (SW 2853 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t414) rfl (checkSigmaMove_freeze_of rfl rfl t414_ok)

private def sl2 : List SigmaMove := [
  (MF 2 T (LS (SW 2856 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 7 0))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2371 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 2 T (LS (SW 2857 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2372 sl3 = true := rfl

private def st_2373 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F]] [F] [])] 3)
private def h422 : HereWit := (DF 3)
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_2373 2 [F] h422 = true := rfl
private def t423 : ShortTree := (PL 3 1)
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_2373 2 T [F,F] t423 = true := rfl
private def h425 : HereWit := (DF 7)
private theorem h425_ok : checkHereWit certSigmaS10Tbl st_2373 2 [F,T] h425 = true := rfl
private def t426 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2854 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) PF))) PF) PF)))
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_2373 2 T [F,T,F] t426 = true := rfl
private def t427 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2851 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2859 0 1 0 0 [0,1,3,2,7,4,5,6]))))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t427_ok : checkShortTree certSigmaS10Tbl st_2373 2 T [F,T,T] t427 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t427
private theorem t424_ok : checkShortTree certSigmaS10Tbl st_2373 2 T [F,T] t424 = true := checkShortTree_node_of h425_ok t426_ok t427_ok
private def t421 : ShortTree := SN (some h422) t423 t424
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_2373 2 T [F] t421 = true := checkShortTree_node_of h422_ok t423_ok t424_ok
private def t428 : ShortTree := (PL 7 0)
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_2373 2 T [T] t428 = true := rfl
private def t420 : ShortTree := SN none t421 t428
private theorem t420_ok : checkShortTree certSigmaS10Tbl st_2373 2 T [] t420 = true := checkShortTree_node_of rfl t421_ok t428_ok
private theorem st_2373_ok : ∃ st mv, certSigmaS10Tbl.get 2373 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2373) (mv := MF 2 T (LS (SW 2858 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t420) rfl (checkSigmaMove_freeze_of rfl rfl t420_ok)

private def st_2374 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def h431 : HereWit := (DF 3)
private theorem h431_ok : checkHereWit certSigmaS10Tbl st_2374 2 [F] h431 = true := rfl
private def t432 : ShortTree := (PL 3 1)
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_2374 2 T [F,F] t432 = true := rfl
private def h434 : HereWit := (DF 7)
private theorem h434_ok : checkHereWit certSigmaS10Tbl st_2374 2 [F,T] h434 = true := rfl
private def t435 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HS (SW 2859 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2855 1 0 0 0 [7,6,5,4,0,2,3,1])))) PF) PF))) PF) PF)))
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_2374 2 T [F,T,F] t435 = true := rfl
private def t436 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t436_ok : checkShortTree certSigmaS10Tbl st_2374 2 T [F,T,T] t436 = true := rfl
private def t433 : ShortTree := SN (some h434) t435 t436
private theorem t433_ok : checkShortTree certSigmaS10Tbl st_2374 2 T [F,T] t433 = true := checkShortTree_node_of h434_ok t435_ok t436_ok
private def t430 : ShortTree := SN (some h431) t432 t433
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_2374 2 T [F] t430 = true := checkShortTree_node_of h431_ok t432_ok t433_ok
private def t437 : ShortTree := (PL 7 0)
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_2374 2 T [T] t437 = true := rfl
private def t429 : ShortTree := SN none t430 t437
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_2374 2 T [] t429 = true := checkShortTree_node_of rfl t430_ok t437_ok
private theorem st_2374_ok : ∃ st mv, certSigmaS10Tbl.get 2374 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2374) (mv := MF 2 T (LS (SW 2860 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t429) rfl (checkSigmaMove_freeze_of rfl rfl t429_ok)

private def st_2375 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def t439 : ShortTree := (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2852 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)))
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_2375 2 T [F] t439 = true := rfl
private def t440 : ShortTree := (PL 7 0)
private theorem t440_ok : checkShortTree certSigmaS10Tbl st_2375 2 T [T] t440 = true := rfl
private def t438 : ShortTree := SN none t439 t440
private theorem t438_ok : checkShortTree certSigmaS10Tbl st_2375 2 T [] t438 = true := checkShortTree_node_of rfl t439_ok t440_ok
private theorem st_2375_ok : ∃ st mv, certSigmaS10Tbl.get 2375 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2375) (mv := MF 2 T (LS (SW 2861 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t438) rfl (checkSigmaMove_freeze_of rfl rfl t438_ok)

private def st_2376 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] [])] 3)
private def t442 : ShortTree := (PL 7 0)
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [F] t442 = true := rfl
private def h444 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7)]))
private theorem h444_ok : checkHereWit certSigmaS10Tbl st_2376 2 [T] h444 = true := rfl
private def h446 : HereWit := (DF 7)
private theorem h446_ok : checkHereWit certSigmaS10Tbl st_2376 2 [T,F] h446 = true := rfl
private def t447 : ShortTree := (PL 7 0)
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T,F,F] t447 = true := rfl
private def h449 : HereWit := (DF 3)
private theorem h449_ok : checkHereWit certSigmaS10Tbl st_2376 2 [T,F,T] h449 = true := rfl
private def t450 : ShortTree := PF
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T,F,T,F] t450 = true := rfl
private def h452 : HereWit := (DF 7)
private theorem h452_ok : checkHereWit certSigmaS10Tbl st_2376 2 [T,F,T,T] h452 = true := rfl
private def t453 : ShortTree := (SN (some (HS (SW 2391 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HS (SW 2399 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SL (DF 3)) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HS (SW 2863 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) PF)) PF) PF))) PF)
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T,F,T,T,F] t453 = true := rfl
private def t454 : ShortTree := PF
private theorem t454_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T,F,T,T,T] t454 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t454
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T,F,T,T] t451 = true := checkShortTree_node_of h452_ok t453_ok t454_ok
private def t448 : ShortTree := SN (some h449) t450 t451
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T,F,T] t448 = true := checkShortTree_node_of h449_ok t450_ok t451_ok
private def t445 : ShortTree := SN (some h446) t447 t448
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T,F] t445 = true := checkShortTree_node_of h446_ok t447_ok t448_ok
private def h456 : HereWit := (DF 7)
private theorem h456_ok : checkHereWit certSigmaS10Tbl st_2376 2 [T,T] h456 = true := rfl
private def t457 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7)]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) PF)
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T,T,F] t457 = true := rfl
private def t458 : ShortTree := PF
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T,T,T] t458 = true := rfl
private def t455 : ShortTree := SN (some h456) t457 t458
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T,T] t455 = true := checkShortTree_node_of h456_ok t457_ok t458_ok
private def t443 : ShortTree := SN (some h444) t445 t455
private theorem t443_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [T] t443 = true := checkShortTree_node_of h444_ok t445_ok t455_ok
private def t441 : ShortTree := SN none t442 t443
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_2376 2 T [] t441 = true := checkShortTree_node_of rfl t442_ok t443_ok
private theorem st_2376_ok : ∃ st mv, certSigmaS10Tbl.get 2376 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2376) (mv := MF 2 T (LS (SW 2862 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t441) rfl (checkSigmaMove_freeze_of rfl rfl t441_ok)

private def st_2377 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] [])] 1)
private def h461 : HereWit := (DF 3)
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_2377 1 [F] h461 = true := rfl
private def t462 : ShortTree := (PR 3 2)
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_2377 1 F [F,F] t462 = true := rfl
private def h464 : HereWit := (DF 4)
private theorem h464_ok : checkHereWit certSigmaS10Tbl st_2377 1 [T,F] h464 = true := rfl
private def t465 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2865 0 0 0 0 [4,0,1,3,2])))) PF))) (PR 3 2)) PF))) PF)
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_2377 1 F [F,T,F] t465 = true := rfl
private def t466 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t466_ok : checkShortTree certSigmaS10Tbl st_2377 1 F [T,T,F] t466 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t466
private theorem t463_ok : checkShortTree certSigmaS10Tbl st_2377 1 F [T,F] t463 = true := checkShortTree_node_of h464_ok t465_ok t466_ok
private def t460 : ShortTree := SN (some h461) t462 t463
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_2377 1 F [F] t460 = true := checkShortTree_node_of h461_ok t462_ok t463_ok
private def t467 : ShortTree := (PR 4 0)
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_2377 1 F [T] t467 = true := rfl
private def t459 : ShortTree := SN none t460 t467
private theorem t459_ok : checkShortTree certSigmaS10Tbl st_2377 1 F [] t459 = true := checkShortTree_node_of rfl t460_ok t467_ok
private theorem st_2377_ok : ∃ st mv, certSigmaS10Tbl.get 2377 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2377) (mv := MF 1 F (LS (SW 2864 1 0 0 0 [4,5,7,6,0,3,1,2])) t459) rfl (checkSigmaMove_freeze_of rfl rfl t459_ok)

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 2866 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) PF) PF))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2378 sl4 = true := rfl

private def st_2379 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] [])] 1)
private def h470 : HereWit := (DF 3)
private theorem h470_ok : checkHereWit certSigmaS10Tbl st_2379 1 [F] h470 = true := rfl
private def t471 : ShortTree := (PR 3 2)
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_2379 1 F [F,F] t471 = true := rfl
private def h473 : HereWit := (DF 4)
private theorem h473_ok : checkHereWit certSigmaS10Tbl st_2379 1 [T,F] h473 = true := rfl
private def t474 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2868 0 0 0 0 [0,4,1,3,2])))) PF))) (PR 3 2)) PF))) PF)
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_2379 1 F [F,T,F] t474 = true := rfl
private def t475 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_2379 1 F [T,T,F] t475 = true := rfl
private def t472 : ShortTree := SN (some h473) t474 t475
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_2379 1 F [T,F] t472 = true := checkShortTree_node_of h473_ok t474_ok t475_ok
private def t469 : ShortTree := SN (some h470) t471 t472
private theorem t469_ok : checkShortTree certSigmaS10Tbl st_2379 1 F [F] t469 = true := checkShortTree_node_of h470_ok t471_ok t472_ok
private def t476 : ShortTree := (PR 4 0)
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_2379 1 F [T] t476 = true := rfl
private def t468 : ShortTree := SN none t469 t476
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_2379 1 F [] t468 = true := checkShortTree_node_of rfl t469_ok t476_ok
private theorem st_2379_ok : ∃ st mv, certSigmaS10Tbl.get 2379 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2379) (mv := MF 1 F (LS (SW 2867 1 0 0 0 [4,5,7,6,0,1,3,2])) t468) rfl (checkSigmaMove_freeze_of rfl rfl t468_ok)

private def sl5 : List SigmaMove := [
  (MF 1 T (LS (SW 2869 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) PF) PF))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2380 sl5 = true := rfl

private def st_2381 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 3)
private def h479 : HereWit := (DF 3)
private theorem h479_ok : checkHereWit certSigmaS10Tbl st_2381 2 [F] h479 = true := rfl
private def t480 : ShortTree := (PR 3 2)
private theorem t480_ok : checkShortTree certSigmaS10Tbl st_2381 2 F [F,F] t480 = true := rfl
private def h482 : HereWit := (DF 7)
private theorem h482_ok : checkHereWit certSigmaS10Tbl st_2381 2 [T,F] h482 = true := rfl
private def t483 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF))) (PR 3 2)) PF))) PF)
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_2381 2 F [F,T,F] t483 = true := rfl
private def t484 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2871 1 0 0 0 [7,4,6,5,0,2,3,1]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2872 1 0 0 0 [4,7,6,5,0,2,1,3]))))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t484_ok : checkShortTree certSigmaS10Tbl st_2381 2 F [T,T,F] t484 = true := rfl
private def t481 : ShortTree := SN (some h482) t483 t484
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_2381 2 F [T,F] t481 = true := checkShortTree_node_of h482_ok t483_ok t484_ok
private def t478 : ShortTree := SN (some h479) t480 t481
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_2381 2 F [F] t478 = true := checkShortTree_node_of h479_ok t480_ok t481_ok
private def t485 : ShortTree := (PR 7 0)
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_2381 2 F [T] t485 = true := rfl
private def t477 : ShortTree := SN none t478 t485
private theorem t477_ok : checkShortTree certSigmaS10Tbl st_2381 2 F [] t477 = true := checkShortTree_node_of rfl t478_ok t485_ok
private theorem st_2381_ok : ∃ st mv, certSigmaS10Tbl.get 2381 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2381) (mv := MF 2 F (LS (SW 2870 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t477) rfl (checkSigmaMove_freeze_of rfl rfl t477_ok)

private def st_2382 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 1)
private def h488 : HereWit := (DF 4)
private theorem h488_ok : checkHereWit certSigmaS10Tbl st_2382 1 [F] h488 = true := rfl
private def t489 : ShortTree := (PR 4 2)
private theorem t489_ok : checkShortTree certSigmaS10Tbl st_2382 1 F [F,F] t489 = true := rfl
private def h491 : HereWit := (DF 5)
private theorem h491_ok : checkHereWit certSigmaS10Tbl st_2382 1 [T,F] h491 = true := rfl
private def t492 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 6))) PF))) (PR 4 2)) PF))) PF)
private theorem t492_ok : checkShortTree certSigmaS10Tbl st_2382 1 F [F,T,F] t492 = true := rfl
private def t493 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 2874 0 0 0 0 [0,1,2,3,4]))))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_2382 1 F [T,T,F] t493 = true := rfl
private def t490 : ShortTree := SN (some h491) t492 t493
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_2382 1 F [T,F] t490 = true := checkShortTree_node_of h491_ok t492_ok t493_ok
private def t487 : ShortTree := SN (some h488) t489 t490
private theorem t487_ok : checkShortTree certSigmaS10Tbl st_2382 1 F [F] t487 = true := checkShortTree_node_of h488_ok t489_ok t490_ok
private def t494 : ShortTree := (PR 5 0)
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_2382 1 F [T] t494 = true := rfl
private def t486 : ShortTree := SN none t487 t494
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_2382 1 F [] t486 = true := checkShortTree_node_of rfl t487_ok t494_ok
private theorem st_2382_ok : ∃ st mv, certSigmaS10Tbl.get 2382 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2382) (mv := MF 1 F (LS (SW 2873 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t486) rfl (checkSigmaMove_freeze_of rfl rfl t486_ok)

private def st_2383 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 1)
private def h497 : HereWit := (DF 4)
private theorem h497_ok : checkHereWit certSigmaS10Tbl st_2383 1 [F] h497 = true := rfl
private def t498 : ShortTree := (PR 4 2)
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_2383 1 F [F,F] t498 = true := rfl
private def h500 : HereWit := (DF 5)
private theorem h500_ok : checkHereWit certSigmaS10Tbl st_2383 1 [T,F] h500 = true := rfl
private def t501 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 5))) PF))) (PR 4 2)) PF))) PF)
private theorem t501_ok : checkShortTree certSigmaS10Tbl st_2383 1 F [F,T,F] t501 = true := rfl
private def t502 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (HS (SW 2876 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_2383 1 F [T,T,F] t502 = true := rfl
private def t499 : ShortTree := SN (some h500) t501 t502
private theorem t499_ok : checkShortTree certSigmaS10Tbl st_2383 1 F [T,F] t499 = true := checkShortTree_node_of h500_ok t501_ok t502_ok
private def t496 : ShortTree := SN (some h497) t498 t499
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_2383 1 F [F] t496 = true := checkShortTree_node_of h497_ok t498_ok t499_ok
private def t503 : ShortTree := (PR 5 0)
private theorem t503_ok : checkShortTree certSigmaS10Tbl st_2383 1 F [T] t503 = true := rfl
private def t495 : ShortTree := SN none t496 t503
private theorem t495_ok : checkShortTree certSigmaS10Tbl st_2383 1 F [] t495 = true := checkShortTree_node_of rfl t496_ok t503_ok
private theorem st_2383_ok : ∃ st mv, certSigmaS10Tbl.get 2383 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2383) (mv := MF 1 F (LS (SW 2875 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t495) rfl (checkSigmaMove_freeze_of rfl rfl t495_ok)

private def st_2384 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 1)
private def h506 : HereWit := (DF 3)
private theorem h506_ok : checkHereWit certSigmaS10Tbl st_2384 1 [F] h506 = true := rfl
private def t507 : ShortTree := (PR 3 2)
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_2384 1 F [F,F] t507 = true := rfl
private def h509 : HereWit := (DF 4)
private theorem h509_ok : checkHereWit certSigmaS10Tbl st_2384 1 [T,F] h509 = true := rfl
private def t510 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 5))) PF))) (PR 3 2)) PF))) PF)
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_2384 1 F [F,T,F] t510 = true := rfl
private def t511 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2387 0 0 0 0 [0,1,4,2,3]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_2384 1 F [T,T,F] t511 = true := rfl
private def t508 : ShortTree := SN (some h509) t510 t511
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_2384 1 F [T,F] t508 = true := checkShortTree_node_of h509_ok t510_ok t511_ok
private def t505 : ShortTree := SN (some h506) t507 t508
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_2384 1 F [F] t505 = true := checkShortTree_node_of h506_ok t507_ok t508_ok
private def t512 : ShortTree := (PR 4 0)
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_2384 1 F [T] t512 = true := rfl
private def t504 : ShortTree := SN none t505 t512
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_2384 1 F [] t504 = true := checkShortTree_node_of rfl t505_ok t512_ok
private theorem st_2384_ok : ∃ st mv, certSigmaS10Tbl.get 2384 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2384) (mv := MF 1 F (LS (SW 2877 0 1 0 0 [0,1,2,3,4,5,6,7])) t504) rfl (checkSigmaMove_freeze_of rfl rfl t504_ok)

private def st_2385 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 0)
private def h515 : HereWit := (DF 0)
private theorem h515_ok : checkHereWit certSigmaS10Tbl st_2385 0 [F] h515 = true := rfl
private def t516 : ShortTree := (PR 0 0)
private theorem t516_ok : checkShortTree certSigmaS10Tbl st_2385 0 F [F,F] t516 = true := rfl
private def h518 : HereWit := (DF 0)
private theorem h518_ok : checkHereWit certSigmaS10Tbl st_2385 0 [T,F] h518 = true := rfl
private def t519 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_2385 0 F [F,T,F] t519 = true := rfl
private def t520 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_2385 0 F [T,T,F] t520 = true := rfl
private def t517 : ShortTree := SN (some h518) t519 t520
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_2385 0 F [T,F] t517 = true := checkShortTree_node_of h518_ok t519_ok t520_ok
private def t514 : ShortTree := SN (some h515) t516 t517
private theorem t514_ok : checkShortTree certSigmaS10Tbl st_2385 0 F [F] t514 = true := checkShortTree_node_of h515_ok t516_ok t517_ok
private def t521 : ShortTree := (PR 0 0)
private theorem t521_ok : checkShortTree certSigmaS10Tbl st_2385 0 F [T] t521 = true := rfl
private def t513 : ShortTree := SN none t514 t521
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_2385 0 F [] t513 = true := checkShortTree_node_of rfl t514_ok t521_ok
private theorem st_2385_ok : ∃ st mv, certSigmaS10Tbl.get 2385 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2385) (mv := MF 0 F (LS (SW 2878 0 0 0 0 [0,1,2,3,4])) t513) rfl (checkSigmaMove_freeze_of rfl rfl t513_ok)

private def st_2386 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 1)
private def h524 : HereWit := (DF 3)
private theorem h524_ok : checkHereWit certSigmaS10Tbl st_2386 1 [F] h524 = true := rfl
private def t525 : ShortTree := (PR 3 2)
private theorem t525_ok : checkShortTree certSigmaS10Tbl st_2386 1 F [F,F] t525 = true := rfl
private def h527 : HereWit := (DF 4)
private theorem h527_ok : checkHereWit certSigmaS10Tbl st_2386 1 [T,F] h527 = true := rfl
private def t528 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 4))) PF))) (PR 3 2)) PF))) PF)
private theorem t528_ok : checkShortTree certSigmaS10Tbl st_2386 1 F [F,T,F] t528 = true := rfl
private def t529 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 2394 0 0 0 0 [4,0,1,3,2]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_2386 1 F [T,T,F] t529 = true := rfl
private def t526 : ShortTree := SN (some h527) t528 t529
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_2386 1 F [T,F] t526 = true := checkShortTree_node_of h527_ok t528_ok t529_ok
private def t523 : ShortTree := SN (some h524) t525 t526
private theorem t523_ok : checkShortTree certSigmaS10Tbl st_2386 1 F [F] t523 = true := checkShortTree_node_of h524_ok t525_ok t526_ok
private def t530 : ShortTree := (PR 4 0)
private theorem t530_ok : checkShortTree certSigmaS10Tbl st_2386 1 F [T] t530 = true := rfl
private def t522 : ShortTree := SN none t523 t530
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_2386 1 F [] t522 = true := checkShortTree_node_of rfl t523_ok t530_ok
private theorem st_2386_ok : ∃ st mv, certSigmaS10Tbl.get 2386 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2386) (mv := MF 1 F (LS (SW 2879 0 1 0 0 [0,1,2,3,4,5,6,7])) t522) rfl (checkSigmaMove_freeze_of rfl rfl t522_ok)

private def st_2387 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 0)
private def h533 : HereWit := (DF 0)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_2387 0 [F] h533 = true := rfl
private def t534 : ShortTree := (PR 0 0)
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_2387 0 F [F,F] t534 = true := rfl
private def h536 : HereWit := (DF 0)
private theorem h536_ok : checkHereWit certSigmaS10Tbl st_2387 0 [T,F] h536 = true := rfl
private def t537 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_2387 0 F [F,T,F] t537 = true := rfl
private def t538 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_2387 0 F [T,T,F] t538 = true := rfl
private def t535 : ShortTree := SN (some h536) t537 t538
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_2387 0 F [T,F] t535 = true := checkShortTree_node_of h536_ok t537_ok t538_ok
private def t532 : ShortTree := SN (some h533) t534 t535
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_2387 0 F [F] t532 = true := checkShortTree_node_of h533_ok t534_ok t535_ok
private def t539 : ShortTree := (PR 0 0)
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_2387 0 F [T] t539 = true := rfl
private def t531 : ShortTree := SN none t532 t539
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_2387 0 F [] t531 = true := checkShortTree_node_of rfl t532_ok t539_ok
private theorem st_2387_ok : ∃ st mv, certSigmaS10Tbl.get 2387 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2387) (mv := MF 0 F (LS (SW 2880 0 0 0 0 [0,1,2,3,4])) t531) rfl (checkSigmaMove_freeze_of rfl rfl t531_ok)

private def sl6 : List SigmaMove := [
  (MF 2 T (LS (SW 2881 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) (PL 7 0))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2388 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 2 T (LS (SW 2882 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 3 1))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2389 sl7 = true := rfl

private def st_2390 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F]] [F] [])] 3)
private def h542 : HereWit := (DF 3)
private theorem h542_ok : checkHereWit certSigmaS10Tbl st_2390 2 [F] h542 = true := rfl
private def t543 : ShortTree := (PR 3 2)
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_2390 2 F [F,F] t543 = true := rfl
private def h545 : HereWit := (DF 7)
private theorem h545_ok : checkHereWit certSigmaS10Tbl st_2390 2 [T,F] h545 = true := rfl
private def t546 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2884 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2885 1 0 0 0 [4,7,6,5,0,2,1,3])))) PF))) (PR 3 2)) PF))) PF)
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_2390 2 F [F,T,F] t546 = true := rfl
private def t547 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2886 1 0 0 0 [4,7,6,5,0,2,1,3]))))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t547_ok : checkShortTree certSigmaS10Tbl st_2390 2 F [T,T,F] t547 = true := rfl
private def t544 : ShortTree := SN (some h545) t546 t547
private theorem t544_ok : checkShortTree certSigmaS10Tbl st_2390 2 F [T,F] t544 = true := checkShortTree_node_of h545_ok t546_ok t547_ok
private def t541 : ShortTree := SN (some h542) t543 t544
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_2390 2 F [F] t541 = true := checkShortTree_node_of h542_ok t543_ok t544_ok
private def t548 : ShortTree := (PR 7 0)
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_2390 2 F [T] t548 = true := rfl
private def t540 : ShortTree := SN none t541 t548
private theorem t540_ok : checkShortTree certSigmaS10Tbl st_2390 2 F [] t540 = true := checkShortTree_node_of rfl t541_ok t548_ok
private theorem st_2390_ok : ∃ st mv, certSigmaS10Tbl.get 2390 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2390) (mv := MF 2 F (LS (SW 2883 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t540) rfl (checkSigmaMove_freeze_of rfl rfl t540_ok)

private def st_2391 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] [])] 1)
private def h551 : HereWit := (DF 4)
private theorem h551_ok : checkHereWit certSigmaS10Tbl st_2391 1 [F] h551 = true := rfl
private def t552 : ShortTree := (PR 4 2)
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_2391 1 F [F,F] t552 = true := rfl
private def h554 : HereWit := (DF 5)
private theorem h554_ok : checkHereWit certSigmaS10Tbl st_2391 1 [T,F] h554 = true := rfl
private def t555 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 8))) PF))) (PR 4 2)) PF))) PF)
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_2391 1 F [F,T,F] t555 = true := rfl
private def t556 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t556_ok : checkShortTree certSigmaS10Tbl st_2391 1 F [T,T,F] t556 = true := rfl
private def t553 : ShortTree := SN (some h554) t555 t556
private theorem t553_ok : checkShortTree certSigmaS10Tbl st_2391 1 F [T,F] t553 = true := checkShortTree_node_of h554_ok t555_ok t556_ok
private def t550 : ShortTree := SN (some h551) t552 t553
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_2391 1 F [F] t550 = true := checkShortTree_node_of h551_ok t552_ok t553_ok
private def t557 : ShortTree := (PR 5 0)
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_2391 1 F [T] t557 = true := rfl
private def t549 : ShortTree := SN none t550 t557
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_2391 1 F [] t549 = true := checkShortTree_node_of rfl t550_ok t557_ok
private theorem st_2391_ok : ∃ st mv, certSigmaS10Tbl.get 2391 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2391) (mv := MF 1 F (LS (SW 2887 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t549) rfl (checkSigmaMove_freeze_of rfl rfl t549_ok)

private def st_2392 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 1)
private def h560 : HereWit := (DF 4)
private theorem h560_ok : checkHereWit certSigmaS10Tbl st_2392 1 [F] h560 = true := rfl
private def t561 : ShortTree := (PR 4 2)
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_2392 1 F [F,F] t561 = true := rfl
private def h563 : HereWit := (DF 5)
private theorem h563_ok : checkHereWit certSigmaS10Tbl st_2392 1 [T,F] h563 = true := rfl
private def t564 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 8)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (HS (SW 2889 0 0 0 0 [0,1,2,4,3])))) PF))) (PR 4 2)) PF))) PF)
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_2392 1 F [F,T,F] t564 = true := rfl
private def t565 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_2392 1 F [T,T,F] t565 = true := rfl
private def t562 : ShortTree := SN (some h563) t564 t565
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_2392 1 F [T,F] t562 = true := checkShortTree_node_of h563_ok t564_ok t565_ok
private def t559 : ShortTree := SN (some h560) t561 t562
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_2392 1 F [F] t559 = true := checkShortTree_node_of h560_ok t561_ok t562_ok
private def t566 : ShortTree := (PR 5 0)
private theorem t566_ok : checkShortTree certSigmaS10Tbl st_2392 1 F [T] t566 = true := rfl
private def t558 : ShortTree := SN none t559 t566
private theorem t558_ok : checkShortTree certSigmaS10Tbl st_2392 1 F [] t558 = true := checkShortTree_node_of rfl t559_ok t566_ok
private theorem st_2392_ok : ∃ st mv, certSigmaS10Tbl.get 2392 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2392) (mv := MF 1 F (LS (SW 2888 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t558) rfl (checkSigmaMove_freeze_of rfl rfl t558_ok)

private def st_2393 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] [])] 1)
private def h569 : HereWit := (DF 3)
private theorem h569_ok : checkHereWit certSigmaS10Tbl st_2393 1 [F] h569 = true := rfl
private def t570 : ShortTree := (PR 3 2)
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_2393 1 F [F,F] t570 = true := rfl
private def h572 : HereWit := (DF 4)
private theorem h572_ok : checkHereWit certSigmaS10Tbl st_2393 1 [T,F] h572 = true := rfl
private def t573 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2891 0 0 0 0 [0,4,1,3,2]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2385 0 0 0 0 [0,4,1,3,2])))) PF))) (PR 3 2)) PF))) PF)
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_2393 1 F [F,T,F] t573 = true := rfl
private def t574 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t574_ok : checkShortTree certSigmaS10Tbl st_2393 1 F [T,T,F] t574 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t574
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_2393 1 F [T,F] t571 = true := checkShortTree_node_of h572_ok t573_ok t574_ok
private def t568 : ShortTree := SN (some h569) t570 t571
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_2393 1 F [F] t568 = true := checkShortTree_node_of h569_ok t570_ok t571_ok
private def t575 : ShortTree := (PR 4 0)
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_2393 1 F [T] t575 = true := rfl
private def t567 : ShortTree := SN none t568 t575
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_2393 1 F [] t567 = true := checkShortTree_node_of rfl t568_ok t575_ok
private theorem st_2393_ok : ∃ st mv, certSigmaS10Tbl.get 2393 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2393) (mv := MF 1 F (LS (SW 2890 1 0 0 0 [4,5,7,6,0,1,3,2])) t567) rfl (checkSigmaMove_freeze_of rfl rfl t567_ok)

private def st_2394 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 0)
private def h578 : HereWit := (DF 0)
private theorem h578_ok : checkHereWit certSigmaS10Tbl st_2394 0 [F] h578 = true := rfl
private def t579 : ShortTree := (PR 0 0)
private theorem t579_ok : checkShortTree certSigmaS10Tbl st_2394 0 F [F,F] t579 = true := rfl
private def h581 : HereWit := (DF 0)
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_2394 0 [T,F] h581 = true := rfl
private def t582 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_2394 0 F [F,T,F] t582 = true := rfl
private def t583 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t583_ok : checkShortTree certSigmaS10Tbl st_2394 0 F [T,T,F] t583 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_2394 0 F [T,F] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t577 : ShortTree := SN (some h578) t579 t580
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_2394 0 F [F] t577 = true := checkShortTree_node_of h578_ok t579_ok t580_ok
private def t584 : ShortTree := (PR 0 0)
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_2394 0 F [T] t584 = true := rfl
private def t576 : ShortTree := SN none t577 t584
private theorem t576_ok : checkShortTree certSigmaS10Tbl st_2394 0 F [] t576 = true := checkShortTree_node_of rfl t577_ok t584_ok
private theorem st_2394_ok : ∃ st mv, certSigmaS10Tbl.get 2394 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2394) (mv := MF 0 F (LS (SW 2892 0 0 0 0 [0,1,2,3,4])) t576) rfl (checkSigmaMove_freeze_of rfl rfl t576_ok)

private def st_2395 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] [])] 3)
private def h587 : HereWit := (DF 3)
private theorem h587_ok : checkHereWit certSigmaS10Tbl st_2395 2 [F] h587 = true := rfl
private def t588 : ShortTree := (PR 3 2)
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_2395 2 F [F,F] t588 = true := rfl
private def h590 : HereWit := (DF 7)
private theorem h590_ok : checkHereWit certSigmaS10Tbl st_2395 2 [T,F] h590 = true := rfl
private def t591 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2894 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2383 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF))) (PR 3 2)) PF))) PF)
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_2395 2 F [F,T,F] t591 = true := rfl
private def t592 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (HS (SW 2392 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) PF) PF)) PF)
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_2395 2 F [T,T,F] t592 = true := rfl
private def t589 : ShortTree := SN (some h590) t591 t592
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_2395 2 F [T,F] t589 = true := checkShortTree_node_of h590_ok t591_ok t592_ok
private def t586 : ShortTree := SN (some h587) t588 t589
private theorem t586_ok : checkShortTree certSigmaS10Tbl st_2395 2 F [F] t586 = true := checkShortTree_node_of h587_ok t588_ok t589_ok
private def t593 : ShortTree := (PR 7 0)
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_2395 2 F [T] t593 = true := rfl
private def t585 : ShortTree := SN none t586 t593
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_2395 2 F [] t585 = true := checkShortTree_node_of rfl t586_ok t593_ok
private theorem st_2395_ok : ∃ st mv, certSigmaS10Tbl.get 2395 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2395) (mv := MF 2 F (LS (SW 2893 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t585) rfl (checkSigmaMove_freeze_of rfl rfl t585_ok)

private def st_2396 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 1)
private def h596 : HereWit := (DF 3)
private theorem h596_ok : checkHereWit certSigmaS10Tbl st_2396 1 [F] h596 = true := rfl
private def t597 : ShortTree := (PR 3 2)
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_2396 1 F [F,F] t597 = true := rfl
private def h599 : HereWit := (DF 4)
private theorem h599_ok : checkHereWit certSigmaS10Tbl st_2396 1 [T,F] h599 = true := rfl
private def t600 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 4))) PF))) (PR 3 2)) PF))) PF)
private theorem t600_ok : checkShortTree certSigmaS10Tbl st_2396 1 F [F,T,F] t600 = true := rfl
private def t601 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 2889 0 0 0 0 [4,0,3,1,2]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_2396 1 F [T,T,F] t601 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t601
private theorem t598_ok : checkShortTree certSigmaS10Tbl st_2396 1 F [T,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t601_ok
private def t595 : ShortTree := SN (some h596) t597 t598
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_2396 1 F [F] t595 = true := checkShortTree_node_of h596_ok t597_ok t598_ok
private def t602 : ShortTree := (PR 4 0)
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_2396 1 F [T] t602 = true := rfl
private def t594 : ShortTree := SN none t595 t602
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_2396 1 F [] t594 = true := checkShortTree_node_of rfl t595_ok t602_ok
private theorem st_2396_ok : ∃ st mv, certSigmaS10Tbl.get 2396 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2396) (mv := MF 1 F (LS (SW 2895 1 0 0 0 [4,5,7,6,0,3,1,2])) t594) rfl (checkSigmaMove_freeze_of rfl rfl t594_ok)

private def st_2397 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] [])] 1)
private def h605 : HereWit := (DF 3)
private theorem h605_ok : checkHereWit certSigmaS10Tbl st_2397 1 [F] h605 = true := rfl
private def t606 : ShortTree := (PR 3 2)
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_2397 1 F [F,F] t606 = true := rfl
private def h608 : HereWit := (DF 4)
private theorem h608_ok : checkHereWit certSigmaS10Tbl st_2397 1 [T,F] h608 = true := rfl
private def t609 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2897 0 0 0 0 [4,0,1,3,2]))) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2876 0 0 0 0 [4,0,1,3,2])))) PF))) (PR 3 2)) PF))) PF)
private theorem t609_ok : checkShortTree certSigmaS10Tbl st_2397 1 F [F,T,F] t609 = true := rfl
private def t610 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_2397 1 F [T,T,F] t610 = true := rfl
private def t607 : ShortTree := SN (some h608) t609 t610
private theorem t607_ok : checkShortTree certSigmaS10Tbl st_2397 1 F [T,F] t607 = true := checkShortTree_node_of h608_ok t609_ok t610_ok
private def t604 : ShortTree := SN (some h605) t606 t607
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_2397 1 F [F] t604 = true := checkShortTree_node_of h605_ok t606_ok t607_ok
private def t611 : ShortTree := (PR 4 0)
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_2397 1 F [T] t611 = true := rfl
private def t603 : ShortTree := SN none t604 t611
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_2397 1 F [] t603 = true := checkShortTree_node_of rfl t604_ok t611_ok
private theorem st_2397_ok : ∃ st mv, certSigmaS10Tbl.get 2397 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2397) (mv := MF 1 F (LS (SW 2896 1 0 0 0 [4,5,7,6,0,3,1,2])) t603) rfl (checkSigmaMove_freeze_of rfl rfl t603_ok)

private def st_2398 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 3)
private def t613 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2899 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF))) (PR 3 2)) PF))) PF) (PR 7 0)))
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_2398 2 F [F] t613 = true := rfl
private def t614 : ShortTree := (PR 7 0)
private theorem t614_ok : checkShortTree certSigmaS10Tbl st_2398 2 F [T] t614 = true := rfl
private def t612 : ShortTree := SN none t613 t614
private theorem t612_ok : checkShortTree certSigmaS10Tbl st_2398 2 F [] t612 = true := checkShortTree_node_of rfl t613_ok t614_ok
private theorem st_2398_ok : ∃ st mv, certSigmaS10Tbl.get 2398 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2398) (mv := MF 2 F (LS (SW 2898 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t612) rfl (checkSigmaMove_freeze_of rfl rfl t612_ok)

private def sl8 : List SigmaMove := [
  (MF 1 T (LS (SW 2900 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) PF) PF))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS10Tbl 2399 sl8 = true := rfl

private def st_2400 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] [])] 3)
private def t616 : ShortTree := (PL 7 0)
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [F] t616 = true := rfl
private def h618 : HereWit := (DF 7)
private theorem h618_ok : checkHereWit certSigmaS10Tbl st_2400 2 [T] h618 = true := rfl
private def t619 : ShortTree := (PL 7 0)
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [T,F] t619 = true := rfl
private def h621 : HereWit := (DF 7)
private theorem h621_ok : checkHereWit certSigmaS10Tbl st_2400 2 [T,T] h621 = true := rfl
private def h623 : HereWit := (DF 7)
private theorem h623_ok : checkHereWit certSigmaS10Tbl st_2400 2 [T,T,F] h623 = true := rfl
private def h625 : HereWit := (DF 3)
private theorem h625_ok : checkHereWit certSigmaS10Tbl st_2400 2 [T,T,F,F] h625 = true := rfl
private def t626 : ShortTree := PF
private theorem t626_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [T,T,F,F,F] t626 = true := rfl
private def t627 : ShortTree := (SN (some (HS (SW 2902 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF))
private theorem t627_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [T,T,F,F,T] t627 = true := rfl
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [T,T,F,F] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def t628 : ShortTree := PF
private theorem t628_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [T,T,F,T] t628 = true := rfl
private def t622 : ShortTree := SN (some h623) t624 t628
private theorem t622_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [T,T,F] t622 = true := checkShortTree_node_of h623_ok t624_ok t628_ok
private def t629 : ShortTree := PF
private theorem t629_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [T,T,T] t629 = true := rfl
private def t620 : ShortTree := SN (some h621) t622 t629
private theorem t620_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [T,T] t620 = true := checkShortTree_node_of h621_ok t622_ok t629_ok
private def t617 : ShortTree := SN (some h618) t619 t620
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [T] t617 = true := checkShortTree_node_of h618_ok t619_ok t620_ok
private def t615 : ShortTree := SN none t616 t617
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_2400 2 T [] t615 = true := checkShortTree_node_of rfl t616_ok t617_ok
private theorem st_2400_ok : ∃ st mv, certSigmaS10Tbl.get 2400 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2400) (mv := MF 2 T (LS (SW 2901 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t615) rfl (checkSigmaMove_freeze_of rfl rfl t615_ok)

private def sl9 : List SigmaMove := [
  (MF 1 T (LS (SW 2903 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 5))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS10Tbl 2401 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 1 T (LS (SW 2904 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 5))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS10Tbl 2402 sl10 = true := rfl

private def st_2403 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] [])] 3)
private def h632 : HereWit := (DF 3)
private theorem h632_ok : checkHereWit certSigmaS10Tbl st_2403 2 [F] h632 = true := rfl
private def t633 : ShortTree := (PL 3 1)
private theorem t633_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,F] t633 = true := rfl
private def h635 : HereWit := (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h635_ok : checkHereWit certSigmaS10Tbl st_2403 2 [F,T] h635 = true := rfl
private def h637 : HereWit := (DF 7)
private theorem h637_ok : checkHereWit certSigmaS10Tbl st_2403 2 [F,T,F] h637 = true := rfl
private def t638 : ShortTree := (PL 7 0)
private theorem t638_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,F] t638 = true := rfl
private def h640 : HereWit := (DF 3)
private theorem h640_ok : checkHereWit certSigmaS10Tbl st_2403 2 [F,T,F,T] h640 = true := rfl
private def t641 : ShortTree := PF
private theorem t641_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T,F] t641 = true := rfl
private def h643 : HereWit := (DF 7)
private theorem h643_ok : checkHereWit certSigmaS10Tbl st_2403 2 [F,T,F,T,T] h643 = true := rfl
private def h645 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))
private theorem h645_ok : checkHereWit certSigmaS10Tbl st_2403 2 [F,T,F,T,T,F] h645 = true := rfl
private def h647 : HereWit := (DF 3)
private theorem h647_ok : checkHereWit certSigmaS10Tbl st_2403 2 [F,T,F,T,T,F,F] h647 = true := rfl
private def t648 : ShortTree := PF
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T,T,F,F,F] t648 = true := rfl
private def h650 : HereWit := (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h650_ok : checkHereWit certSigmaS10Tbl st_2403 2 [F,T,F,T,T,F,F,T] h650 = true := rfl
private def t651 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))) PF)))
private theorem t651_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T,T,F,F,T,F] t651 = true := rfl
private def t652 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T,T,F,F,T,T] t652 = true := rfl
private def t649 : ShortTree := SN (some h650) t651 t652
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T,T,F,F,T] t649 = true := checkShortTree_node_of h650_ok t651_ok t652_ok
private def t646 : ShortTree := SN (some h647) t648 t649
private theorem t646_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T,T,F,F] t646 = true := checkShortTree_node_of h647_ok t648_ok t649_ok
private def t653 : ShortTree := PF
private theorem t653_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T,T,F,T] t653 = true := rfl
private def t644 : ShortTree := SN (some h645) t646 t653
private theorem t644_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T,T,F] t644 = true := checkShortTree_node_of h645_ok t646_ok t653_ok
private def t654 : ShortTree := PF
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T,T,T] t654 = true := rfl
private def t642 : ShortTree := SN (some h643) t644 t654
private theorem t642_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T,T] t642 = true := checkShortTree_node_of h643_ok t644_ok t654_ok
private def t639 : ShortTree := SN (some h640) t641 t642
private theorem t639_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F,T] t639 = true := checkShortTree_node_of h640_ok t641_ok t642_ok
private def t636 : ShortTree := SN (some h637) t638 t639
private theorem t636_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,F] t636 = true := checkShortTree_node_of h637_ok t638_ok t639_ok
private def t655 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T,T] t655 = true := rfl
private def t634 : ShortTree := SN (some h635) t636 t655
private theorem t634_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F,T] t634 = true := checkShortTree_node_of h635_ok t636_ok t655_ok
private def t631 : ShortTree := SN (some h632) t633 t634
private theorem t631_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [F] t631 = true := checkShortTree_node_of h632_ok t633_ok t634_ok
private def h657 : HereWit := (DF 7)
private theorem h657_ok : checkHereWit certSigmaS10Tbl st_2403 2 [T] h657 = true := rfl
private def t658 : ShortTree := (PL 7 0)
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [T,F] t658 = true := rfl
private def h660 : HereWit := (DF 7)
private theorem h660_ok : checkHereWit certSigmaS10Tbl st_2403 2 [T,T] h660 = true := rfl
private def h662 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))
private theorem h662_ok : checkHereWit certSigmaS10Tbl st_2403 2 [T,T,F] h662 = true := rfl
private def t663 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))) (SN (some (DF 3)) PF (SL (HS (SW 2902 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF)) PF) PF)))
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [T,T,F,F] t663 = true := rfl
private def t664 : ShortTree := PF
private theorem t664_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [T,T,F,T] t664 = true := rfl
private def t661 : ShortTree := SN (some h662) t663 t664
private theorem t661_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [T,T,F] t661 = true := checkShortTree_node_of h662_ok t663_ok t664_ok
private def t665 : ShortTree := PF
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [T,T,T] t665 = true := rfl
private def t659 : ShortTree := SN (some h660) t661 t665
private theorem t659_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [T,T] t659 = true := checkShortTree_node_of h660_ok t661_ok t665_ok
private def t656 : ShortTree := SN (some h657) t658 t659
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [T] t656 = true := checkShortTree_node_of h657_ok t658_ok t659_ok
private def t630 : ShortTree := SN none t631 t656
private theorem t630_ok : checkShortTree certSigmaS10Tbl st_2403 2 T [] t630 = true := checkShortTree_node_of rfl t631_ok t656_ok
private theorem st_2403_ok : ∃ st mv, certSigmaS10Tbl.get 2403 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2403) (mv := MF 2 T (LS (SW 2905 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t630) rfl (checkSigmaMove_freeze_of rfl rfl t630_ok)

private def sl11 : List SigmaMove := [
  (MF 1 T (LS (SW 2906 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 5))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS10Tbl 2404 sl11 = true := rfl

private def st_2405 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] [])] 3)
private def h668 : HereWit := (DF 3)
private theorem h668_ok : checkHereWit certSigmaS10Tbl st_2405 2 [F] h668 = true := rfl
private def t669 : ShortTree := (PL 3 1)
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_2405 2 T [F,F] t669 = true := rfl
private def h671 : HereWit := (DF 7)
private theorem h671_ok : checkHereWit certSigmaS10Tbl st_2405 2 [F,T] h671 = true := rfl
private def h673 : HereWit := (DF 7)
private theorem h673_ok : checkHereWit certSigmaS10Tbl st_2405 2 [F,T,F] h673 = true := rfl
private def t674 : ShortTree := (PL 7 0)
private theorem t674_ok : checkShortTree certSigmaS10Tbl st_2405 2 T [F,T,F,F] t674 = true := rfl
private def t675 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2420 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HS (SW 2428 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SL (DF 7)) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2908 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF))) PF) PF))
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_2405 2 T [F,T,F,T] t675 = true := rfl
private def t672 : ShortTree := SN (some h673) t674 t675
private theorem t672_ok : checkShortTree certSigmaS10Tbl st_2405 2 T [F,T,F] t672 = true := checkShortTree_node_of h673_ok t674_ok t675_ok
private def t676 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (PL 7 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_2405 2 T [F,T,T] t676 = true := rfl
private def t670 : ShortTree := SN (some h671) t672 t676
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_2405 2 T [F,T] t670 = true := checkShortTree_node_of h671_ok t672_ok t676_ok
private def t667 : ShortTree := SN (some h668) t669 t670
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_2405 2 T [F] t667 = true := checkShortTree_node_of h668_ok t669_ok t670_ok
private def t677 : ShortTree := (PL 7 0)
private theorem t677_ok : checkShortTree certSigmaS10Tbl st_2405 2 T [T] t677 = true := rfl
private def t666 : ShortTree := SN none t667 t677
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_2405 2 T [] t666 = true := checkShortTree_node_of rfl t667_ok t677_ok
private theorem st_2405_ok : ∃ st mv, certSigmaS10Tbl.get 2405 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2405) (mv := MF 2 T (LS (SW 2907 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t666) rfl (checkSigmaMove_freeze_of rfl rfl t666_ok)

private def st_2406 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] [])] 1)
private def h680 : HereWit := (DF 3)
private theorem h680_ok : checkHereWit certSigmaS10Tbl st_2406 1 [F] h680 = true := rfl
private def t681 : ShortTree := (PL 3 1)
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_2406 1 T [F,F] t681 = true := rfl
private def h683 : HereWit := (DF 4)
private theorem h683_ok : checkHereWit certSigmaS10Tbl st_2406 1 [F,T] h683 = true := rfl
private def t684 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2910 0 0 0 0 [4,0,1,3,2])))) PF) PF))) PF) PF)))
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2406 1 T [F,T,F] t684 = true := rfl
private def t685 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_2406 1 T [F,T,T] t685 = true := rfl
private def t682 : ShortTree := SN (some h683) t684 t685
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_2406 1 T [F,T] t682 = true := checkShortTree_node_of h683_ok t684_ok t685_ok
private def t679 : ShortTree := SN (some h680) t681 t682
private theorem t679_ok : checkShortTree certSigmaS10Tbl st_2406 1 T [F] t679 = true := checkShortTree_node_of h680_ok t681_ok t682_ok
private def t686 : ShortTree := (PL 4 0)
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_2406 1 T [T] t686 = true := rfl
private def t678 : ShortTree := SN none t679 t686
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_2406 1 T [] t678 = true := checkShortTree_node_of rfl t679_ok t686_ok
private theorem st_2406_ok : ∃ st mv, certSigmaS10Tbl.get 2406 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2406) (mv := MF 1 T (LS (SW 2909 1 0 0 0 [4,5,7,6,0,3,1,2])) t678) rfl (checkSigmaMove_freeze_of rfl rfl t678_ok)

private def sl12 : List SigmaMove := [
  (MF 1 T (LS (SW 2911 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 4)))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF))) (PL 4 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS10Tbl 2407 sl12 = true := rfl

private def st_2408 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] [])] 1)
private def h689 : HereWit := (DF 3)
private theorem h689_ok : checkHereWit certSigmaS10Tbl st_2408 1 [F] h689 = true := rfl
private def t690 : ShortTree := (PL 3 1)
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_2408 1 T [F,F] t690 = true := rfl
private def h692 : HereWit := (DF 4)
private theorem h692_ok : checkHereWit certSigmaS10Tbl st_2408 1 [F,T] h692 = true := rfl
private def t693 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2913 0 0 0 0 [0,4,1,3,2])))) PF) PF))) PF) PF)))
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_2408 1 T [F,T,F] t693 = true := rfl
private def t694 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 5)))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t694_ok : checkShortTree certSigmaS10Tbl st_2408 1 T [F,T,T] t694 = true := rfl
private def t691 : ShortTree := SN (some h692) t693 t694
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_2408 1 T [F,T] t691 = true := checkShortTree_node_of h692_ok t693_ok t694_ok
private def t688 : ShortTree := SN (some h689) t690 t691
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_2408 1 T [F] t688 = true := checkShortTree_node_of h689_ok t690_ok t691_ok
private def t695 : ShortTree := (PL 4 0)
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_2408 1 T [T] t695 = true := rfl
private def t687 : ShortTree := SN none t688 t695
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_2408 1 T [] t687 = true := checkShortTree_node_of rfl t688_ok t695_ok
private theorem st_2408_ok : ∃ st mv, certSigmaS10Tbl.get 2408 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2408) (mv := MF 1 T (LS (SW 2912 1 0 0 0 [4,5,7,6,0,1,3,2])) t687) rfl (checkSigmaMove_freeze_of rfl rfl t687_ok)

private def sl13 : List SigmaMove := [
  (MF 1 T (LS (SW 2914 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 4)))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF))) (PL 4 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS10Tbl 2409 sl13 = true := rfl

private def st_2410 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 3)
private def t697 : ShortTree := (PR 7 0)
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_2410 2 F [F] t697 = true := rfl
private def h699 : HereWit := (DF 7)
private theorem h699_ok : checkHereWit certSigmaS10Tbl st_2410 2 [T] h699 = true := rfl
private def t700 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 7)) PF)) PF))) (PR 7 0)) PF))) (PR 3 2))
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_2410 2 F [F,T] t700 = true := rfl
private def t701 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (HS (SW 2916 1 0 0 0 [7,4,6,5,0,2,3,1]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (HS (SW 2917 1 0 0 0 [4,7,6,5,0,2,1,3]))) PF))) PF) (PR 7 0))) PF) PF)) PF)
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_2410 2 F [T,T] t701 = true := rfl
private def t698 : ShortTree := SN (some h699) t700 t701
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_2410 2 F [T] t698 = true := checkShortTree_node_of h699_ok t700_ok t701_ok
private def t696 : ShortTree := SN none t697 t698
private theorem t696_ok : checkShortTree certSigmaS10Tbl st_2410 2 F [] t696 = true := checkShortTree_node_of rfl t697_ok t698_ok
private theorem st_2410_ok : ∃ st mv, certSigmaS10Tbl.get 2410 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2410) (mv := MF 2 F (LS (SW 2915 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t696) rfl (checkSigmaMove_freeze_of rfl rfl t696_ok)

private def st_2411 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 1)
private def h704 : HereWit := (DF 4)
private theorem h704_ok : checkHereWit certSigmaS10Tbl st_2411 1 [F] h704 = true := rfl
private def t705 : ShortTree := (PL 4 1)
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_2411 1 T [F,F] t705 = true := rfl
private def h707 : HereWit := (DF 5)
private theorem h707_ok : checkHereWit certSigmaS10Tbl st_2411 1 [F,T] h707 = true := rfl
private def t708 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) PF) PF)))
private theorem t708_ok : checkShortTree certSigmaS10Tbl st_2411 1 T [F,T,F] t708 = true := rfl
private def t709 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 2919 0 0 0 0 [0,1,2,3,4]))))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF)
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_2411 1 T [F,T,T] t709 = true := rfl
private def t706 : ShortTree := SN (some h707) t708 t709
private theorem t706_ok : checkShortTree certSigmaS10Tbl st_2411 1 T [F,T] t706 = true := checkShortTree_node_of h707_ok t708_ok t709_ok
private def t703 : ShortTree := SN (some h704) t705 t706
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_2411 1 T [F] t703 = true := checkShortTree_node_of h704_ok t705_ok t706_ok
private def t710 : ShortTree := (PL 5 0)
private theorem t710_ok : checkShortTree certSigmaS10Tbl st_2411 1 T [T] t710 = true := rfl
private def t702 : ShortTree := SN none t703 t710
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_2411 1 T [] t702 = true := checkShortTree_node_of rfl t703_ok t710_ok
private theorem st_2411_ok : ∃ st mv, certSigmaS10Tbl.get 2411 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2411) (mv := MF 1 T (LS (SW 2918 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t702) rfl (checkSigmaMove_freeze_of rfl rfl t702_ok)

private def st_2412 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 1)
private def t712 : ShortTree := (PR 5 0)
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_2412 1 F [F] t712 = true := rfl
private def h714 : HereWit := (DF 5)
private theorem h714_ok : checkHereWit certSigmaS10Tbl st_2412 1 [T] h714 = true := rfl
private def t715 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) PF)) PF))) (PR 5 0)) PF))) (PR 4 2))
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_2412 1 F [F,T] t715 = true := rfl
private def t716 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (HS (SW 2921 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_2412 1 F [T,T] t716 = true := rfl
private def t713 : ShortTree := SN (some h714) t715 t716
private theorem t713_ok : checkShortTree certSigmaS10Tbl st_2412 1 F [T] t713 = true := checkShortTree_node_of h714_ok t715_ok t716_ok
private def t711 : ShortTree := SN none t712 t713
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_2412 1 F [] t711 = true := checkShortTree_node_of rfl t712_ok t713_ok
private theorem st_2412_ok : ∃ st mv, certSigmaS10Tbl.get 2412 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2412) (mv := MF 1 F (LS (SW 2920 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t711) rfl (checkSigmaMove_freeze_of rfl rfl t711_ok)

private def st_2413 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 1)
private def h719 : HereWit := (DF 3)
private theorem h719_ok : checkHereWit certSigmaS10Tbl st_2413 1 [F] h719 = true := rfl
private def t720 : ShortTree := (PL 3 1)
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_2413 1 T [F,F] t720 = true := rfl
private def h722 : HereWit := (DF 4)
private theorem h722_ok : checkHereWit certSigmaS10Tbl st_2413 1 [F,T] h722 = true := rfl
private def t723 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 5))) PF) PF))) PF) PF)))
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_2413 1 T [F,T,F] t723 = true := rfl
private def t724 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2416 0 0 0 0 [0,1,4,2,3]))))) (PL 5 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_2413 1 T [F,T,T] t724 = true := rfl
private def t721 : ShortTree := SN (some h722) t723 t724
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_2413 1 T [F,T] t721 = true := checkShortTree_node_of h722_ok t723_ok t724_ok
private def t718 : ShortTree := SN (some h719) t720 t721
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_2413 1 T [F] t718 = true := checkShortTree_node_of h719_ok t720_ok t721_ok
private def t725 : ShortTree := (PL 4 0)
private theorem t725_ok : checkShortTree certSigmaS10Tbl st_2413 1 T [T] t725 = true := rfl
private def t717 : ShortTree := SN none t718 t725
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_2413 1 T [] t717 = true := checkShortTree_node_of rfl t718_ok t725_ok
private theorem st_2413_ok : ∃ st mv, certSigmaS10Tbl.get 2413 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2413) (mv := MF 1 T (LS (SW 2922 0 1 0 0 [0,1,2,3,4,5,6,7])) t717) rfl (checkSigmaMove_freeze_of rfl rfl t717_ok)

private def st_2414 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def t727 : ShortTree := (PR 0 0)
private theorem t727_ok : checkShortTree certSigmaS10Tbl st_2414 0 F [F] t727 = true := rfl
private def h729 : HereWit := (DF 0)
private theorem h729_ok : checkHereWit certSigmaS10Tbl st_2414 0 [T] h729 = true := rfl
private def t730 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_2414 0 F [F,T] t730 = true := rfl
private def t731 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_2414 0 F [T,T] t731 = true := rfl
private def t728 : ShortTree := SN (some h729) t730 t731
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_2414 0 F [T] t728 = true := checkShortTree_node_of h729_ok t730_ok t731_ok
private def t726 : ShortTree := SN none t727 t728
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_2414 0 F [] t726 = true := checkShortTree_node_of rfl t727_ok t728_ok
private theorem st_2414_ok : ∃ st mv, certSigmaS10Tbl.get 2414 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2414) (mv := MF 0 F (LS (SW 2923 0 0 0 0 [0,1,2,3,4])) t726) rfl (checkSigmaMove_freeze_of rfl rfl t726_ok)

private def st_2415 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 1)
private def t733 : ShortTree := (PR 4 0)
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_2415 1 F [F] t733 = true := rfl
private def h735 : HereWit := (DF 4)
private theorem h735_ok : checkHereWit certSigmaS10Tbl st_2415 1 [T] h735 = true := rfl
private def t736 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 3 2))
private theorem t736_ok : checkShortTree certSigmaS10Tbl st_2415 1 F [F,T] t736 = true := rfl
private def t737 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 2423 0 0 0 0 [4,0,1,3,2]))) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_2415 1 F [T,T] t737 = true := rfl
private def t734 : ShortTree := SN (some h735) t736 t737
private theorem t734_ok : checkShortTree certSigmaS10Tbl st_2415 1 F [T] t734 = true := checkShortTree_node_of h735_ok t736_ok t737_ok
private def t732 : ShortTree := SN none t733 t734
private theorem t732_ok : checkShortTree certSigmaS10Tbl st_2415 1 F [] t732 = true := checkShortTree_node_of rfl t733_ok t734_ok
private theorem st_2415_ok : ∃ st mv, certSigmaS10Tbl.get 2415 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2415) (mv := MF 1 F (LS (SW 2924 0 1 0 0 [0,1,2,3,4,5,6,7])) t732) rfl (checkSigmaMove_freeze_of rfl rfl t732_ok)

private def st_2416 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 0)
private def t739 : ShortTree := (PR 0 0)
private theorem t739_ok : checkShortTree certSigmaS10Tbl st_2416 0 F [F] t739 = true := rfl
private def h741 : HereWit := (DF 0)
private theorem h741_ok : checkHereWit certSigmaS10Tbl st_2416 0 [T] h741 = true := rfl
private def t742 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_2416 0 F [F,T] t742 = true := rfl
private def t743 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t743_ok : checkShortTree certSigmaS10Tbl st_2416 0 F [T,T] t743 = true := rfl
private def t740 : ShortTree := SN (some h741) t742 t743
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_2416 0 F [T] t740 = true := checkShortTree_node_of h741_ok t742_ok t743_ok
private def t738 : ShortTree := SN none t739 t740
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_2416 0 F [] t738 = true := checkShortTree_node_of rfl t739_ok t740_ok
private theorem st_2416_ok : ∃ st mv, certSigmaS10Tbl.get 2416 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2416) (mv := MF 0 F (LS (SW 2925 0 0 0 0 [0,1,2,3,4])) t738) rfl (checkSigmaMove_freeze_of rfl rfl t738_ok)

private def sl14 : List SigmaMove := [
  (MF 2 T (LS (SW 2926 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SL (DF 3)) (PL 7 0))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS10Tbl 2417 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 2 T (LS (SW 2927 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF))) (PL 7 0)) (PL 7 0))) (PL 7 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS10Tbl 2418 sl15 = true := rfl

private def st_2419 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F]] [F] [])] 3)
private def h746 : HereWit := (DF 3)
private theorem h746_ok : checkHereWit certSigmaS10Tbl st_2419 2 [F] h746 = true := rfl
private def t747 : ShortTree := (PL 3 1)
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_2419 2 T [F,F] t747 = true := rfl
private def h749 : HereWit := (DF 7)
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_2419 2 [F,T] h749 = true := rfl
private def t750 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2929 1 0 0 0 [4,7,6,5,0,2,1,3])))) PF) PF))) PF) PF)))
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_2419 2 T [F,T,F] t750 = true := rfl
private def t751 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2930 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2931 1 0 0 0 [4,7,6,5,0,2,1,3]))))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_2419 2 T [F,T,T] t751 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t751
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_2419 2 T [F,T] t748 = true := checkShortTree_node_of h749_ok t750_ok t751_ok
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_2419 2 T [F] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def t752 : ShortTree := (PL 7 0)
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_2419 2 T [T] t752 = true := rfl
private def t744 : ShortTree := SN none t745 t752
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_2419 2 T [] t744 = true := checkShortTree_node_of rfl t745_ok t752_ok
private theorem st_2419_ok : ∃ st mv, certSigmaS10Tbl.get 2419 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2419) (mv := MF 2 T (LS (SW 2928 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t744) rfl (checkSigmaMove_freeze_of rfl rfl t744_ok)

private def st_2420 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] [])] 1)
private def h755 : HereWit := (DF 4)
private theorem h755_ok : checkHereWit certSigmaS10Tbl st_2420 1 [F] h755 = true := rfl
private def t756 : ShortTree := (PL 4 1)
private theorem t756_ok : checkShortTree certSigmaS10Tbl st_2420 1 T [F,F] t756 = true := rfl
private def h758 : HereWit := (DF 5)
private theorem h758_ok : checkHereWit certSigmaS10Tbl st_2420 1 [F,T] h758 = true := rfl
private def t759 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 8))) PF) PF))) PF) PF)))
private theorem t759_ok : checkShortTree certSigmaS10Tbl st_2420 1 T [F,T,F] t759 = true := rfl
private def t760 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF)
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_2420 1 T [F,T,T] t760 = true := rfl
private def t757 : ShortTree := SN (some h758) t759 t760
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_2420 1 T [F,T] t757 = true := checkShortTree_node_of h758_ok t759_ok t760_ok
private def t754 : ShortTree := SN (some h755) t756 t757
private theorem t754_ok : checkShortTree certSigmaS10Tbl st_2420 1 T [F] t754 = true := checkShortTree_node_of h755_ok t756_ok t757_ok
private def t761 : ShortTree := (PL 5 0)
private theorem t761_ok : checkShortTree certSigmaS10Tbl st_2420 1 T [T] t761 = true := rfl
private def t753 : ShortTree := SN none t754 t761
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_2420 1 T [] t753 = true := checkShortTree_node_of rfl t754_ok t761_ok
private theorem st_2420_ok : ∃ st mv, certSigmaS10Tbl.get 2420 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2420) (mv := MF 1 T (LS (SW 2932 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t753) rfl (checkSigmaMove_freeze_of rfl rfl t753_ok)

private def st_2421 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 1)
private def t763 : ShortTree := (PR 5 0)
private theorem t763_ok : checkShortTree certSigmaS10Tbl st_2421 1 F [F] t763 = true := rfl
private def h765 : HereWit := (DF 5)
private theorem h765_ok : checkHereWit certSigmaS10Tbl st_2421 1 [T] h765 = true := rfl
private def t766 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 8)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (HS (SW 2934 0 0 0 0 [0,1,2,4,3]))) PF)) PF))) (PR 5 0)) PF))) (PR 4 2))
private theorem t766_ok : checkShortTree certSigmaS10Tbl st_2421 1 F [F,T] t766 = true := rfl
private def t767 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_2421 1 F [T,T] t767 = true := rfl
private def t764 : ShortTree := SN (some h765) t766 t767
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_2421 1 F [T] t764 = true := checkShortTree_node_of h765_ok t766_ok t767_ok
private def t762 : ShortTree := SN none t763 t764
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_2421 1 F [] t762 = true := checkShortTree_node_of rfl t763_ok t764_ok
private theorem st_2421_ok : ∃ st mv, certSigmaS10Tbl.get 2421 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2421) (mv := MF 1 F (LS (SW 2933 0 1 0 0 [0,1,2,3,4,5,6,7,8])) t762) rfl (checkSigmaMove_freeze_of rfl rfl t762_ok)

private def st_2422 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] [])] 1)
private def t769 : ShortTree := (PR 4 0)
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_2422 1 F [F] t769 = true := rfl
private def h771 : HereWit := (DF 4)
private theorem h771_ok : checkHereWit certSigmaS10Tbl st_2422 1 [T] h771 = true := rfl
private def t772 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 2936 0 0 0 0 [0,4,1,3,2]))) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (HS (SW 2414 0 0 0 0 [0,4,1,3,2]))) PF)) PF))) (PR 4 0)) PF))) (PR 3 2))
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_2422 1 F [F,T] t772 = true := rfl
private def t773 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_2422 1 F [T,T] t773 = true := rfl
private def t770 : ShortTree := SN (some h771) t772 t773
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_2422 1 F [T] t770 = true := checkShortTree_node_of h771_ok t772_ok t773_ok
private def t768 : ShortTree := SN none t769 t770
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_2422 1 F [] t768 = true := checkShortTree_node_of rfl t769_ok t770_ok
private theorem st_2422_ok : ∃ st mv, certSigmaS10Tbl.get 2422 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2422) (mv := MF 1 F (LS (SW 2935 1 0 0 0 [4,5,7,6,0,1,3,2])) t768) rfl (checkSigmaMove_freeze_of rfl rfl t768_ok)

private def st_2423 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 0)
private def t775 : ShortTree := (PR 0 0)
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_2423 0 F [F] t775 = true := rfl
private def h777 : HereWit := (DF 0)
private theorem h777_ok : checkHereWit certSigmaS10Tbl st_2423 0 [T] h777 = true := rfl
private def t778 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_2423 0 F [F,T] t778 = true := rfl
private def t779 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_2423 0 F [T,T] t779 = true := rfl
private def t776 : ShortTree := SN (some h777) t778 t779
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_2423 0 F [T] t776 = true := checkShortTree_node_of h777_ok t778_ok t779_ok
private def t774 : ShortTree := SN none t775 t776
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_2423 0 F [] t774 = true := checkShortTree_node_of rfl t775_ok t776_ok
private theorem st_2423_ok : ∃ st mv, certSigmaS10Tbl.get 2423 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2423) (mv := MF 0 F (LS (SW 2937 0 0 0 0 [0,1,2,3,4])) t774) rfl (checkSigmaMove_freeze_of rfl rfl t774_ok)

private def st_2424 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] [])] 3)
private def h782 : HereWit := (DF 3)
private theorem h782_ok : checkHereWit certSigmaS10Tbl st_2424 2 [F] h782 = true := rfl
private def t783 : ShortTree := (PL 3 1)
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_2424 2 T [F,F] t783 = true := rfl
private def h785 : HereWit := (DF 7)
private theorem h785_ok : checkHereWit certSigmaS10Tbl st_2424 2 [F,T] h785 = true := rfl
private def t786 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (HS (SW 2421 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2412 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF))) PF) PF)))
private theorem t786_ok : checkShortTree certSigmaS10Tbl st_2424 2 T [F,T,F] t786 = true := rfl
private def t787 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2939 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_2424 2 T [F,T,T] t787 = true := rfl
private def t784 : ShortTree := SN (some h785) t786 t787
private theorem t784_ok : checkShortTree certSigmaS10Tbl st_2424 2 T [F,T] t784 = true := checkShortTree_node_of h785_ok t786_ok t787_ok
private def t781 : ShortTree := SN (some h782) t783 t784
private theorem t781_ok : checkShortTree certSigmaS10Tbl st_2424 2 T [F] t781 = true := checkShortTree_node_of h782_ok t783_ok t784_ok
private def t788 : ShortTree := (PL 7 0)
private theorem t788_ok : checkShortTree certSigmaS10Tbl st_2424 2 T [T] t788 = true := rfl
private def t780 : ShortTree := SN none t781 t788
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_2424 2 T [] t780 = true := checkShortTree_node_of rfl t781_ok t788_ok
private theorem st_2424_ok : ∃ st mv, certSigmaS10Tbl.get 2424 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2424) (mv := MF 2 T (LS (SW 2938 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t780) rfl (checkSigmaMove_freeze_of rfl rfl t780_ok)

private def st_2425 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] [])] 1)
private def t790 : ShortTree := (PR 4 0)
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_2425 1 F [F] t790 = true := rfl
private def h792 : HereWit := (DF 4)
private theorem h792_ok : checkHereWit certSigmaS10Tbl st_2425 1 [T] h792 = true := rfl
private def t793 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 2941 0 0 0 0 [4,0,1,3,2]))) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (HS (SW 2921 0 0 0 0 [4,0,1,3,2]))) PF)) PF))) (PR 4 0)) PF))) (PR 3 2))
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_2425 1 F [F,T] t793 = true := rfl
private def t794 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_2425 1 F [T,T] t794 = true := rfl
private def t791 : ShortTree := SN (some h792) t793 t794
private theorem t791_ok : checkShortTree certSigmaS10Tbl st_2425 1 F [T] t791 = true := checkShortTree_node_of h792_ok t793_ok t794_ok
private def t789 : ShortTree := SN none t790 t791
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_2425 1 F [] t789 = true := checkShortTree_node_of rfl t790_ok t791_ok
private theorem st_2425_ok : ∃ st mv, certSigmaS10Tbl.get 2425 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2425) (mv := MF 1 F (LS (SW 2940 1 0 0 0 [4,5,7,6,0,3,1,2])) t789) rfl (checkSigmaMove_freeze_of rfl rfl t789_ok)

private def st_2426 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 1)
private def t796 : ShortTree := (PR 4 0)
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_2426 1 F [F] t796 = true := rfl
private def h798 : HereWit := (DF 4)
private theorem h798_ok : checkHereWit certSigmaS10Tbl st_2426 1 [T] h798 = true := rfl
private def t799 : ShortTree := (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 3 2))
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_2426 1 F [F,T] t799 = true := rfl
private def t800 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 2934 0 0 0 0 [4,0,3,1,2]))) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF)
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_2426 1 F [T,T] t800 = true := rfl
private def t797 : ShortTree := SN (some h798) t799 t800
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_2426 1 F [T] t797 = true := checkShortTree_node_of h798_ok t799_ok t800_ok
private def t795 : ShortTree := SN none t796 t797
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_2426 1 F [] t795 = true := checkShortTree_node_of rfl t796_ok t797_ok
private theorem st_2426_ok : ∃ st mv, certSigmaS10Tbl.get 2426 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2426) (mv := MF 1 F (LS (SW 2942 1 0 0 0 [4,5,7,6,0,3,1,2])) t795) rfl (checkSigmaMove_freeze_of rfl rfl t795_ok)

private def st_2427 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 3)
private def t802 : ShortTree := (SN (some (DF 3)) (PL 3 1) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2944 1 0 0 0 [4,7,6,5,0,2,1,3]))) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)))
private theorem t802_ok : checkShortTree certSigmaS10Tbl st_2427 2 T [F] t802 = true := rfl
private def t803 : ShortTree := (PL 7 0)
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_2427 2 T [T] t803 = true := rfl
private def t801 : ShortTree := SN none t802 t803
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_2427 2 T [] t801 = true := checkShortTree_node_of rfl t802_ok t803_ok
private theorem st_2427_ok : ∃ st mv, certSigmaS10Tbl.get 2427 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2427) (mv := MF 2 T (LS (SW 2943 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t801) rfl (checkSigmaMove_freeze_of rfl rfl t801_ok)

private def sl16 : List SigmaMove := [
  (MF 1 T (LS (SW 2945 0 1 0 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 4)) (PL 4 1) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 5)))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF))) (PL 5 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS10Tbl 2428 sl16 = true := rfl

theorem sigmaS10P25_ok :
    ∀ i, 2359 ≤ i → i < 2429 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2394
  · 
    by_cases h1 : i < 2376
    · 
      by_cases h2 : i < 2367
      · 
        by_cases h3 : i < 2363
        · 
          by_cases h4 : i < 2361
          · 
            by_cases h5 : i < 2360
            · exact (by omega : 2359 = i) ▸ st_2359_ok
            · exact (by omega : 2360 = i) ▸ st_2360_ok
          · 
            by_cases h6 : i < 2362
            · exact (by omega : 2361 = i) ▸ st_2361_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2363; omega)
        · 
          by_cases h7 : i < 2365
          · 
            by_cases h8 : i < 2364
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2364; omega)
            · exact (by omega : 2364 = i) ▸ st_2364_ok
          · 
            by_cases h9 : i < 2366
            · exact (by omega : 2365 = i) ▸ st_2365_ok
            · exact (by omega : 2366 = i) ▸ st_2366_ok
      · 
        by_cases h10 : i < 2371
        · 
          by_cases h11 : i < 2369
          · 
            by_cases h12 : i < 2368
            · exact (by omega : 2367 = i) ▸ st_2367_ok
            · exact (by omega : 2368 = i) ▸ st_2368_ok
          · 
            by_cases h13 : i < 2370
            · exact (by omega : 2369 = i) ▸ st_2369_ok
            · exact (by omega : 2370 = i) ▸ st_2370_ok
        · 
          by_cases h14 : i < 2373
          · 
            by_cases h15 : i < 2372
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2372; omega)
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2373; omega)
          · 
            by_cases h16 : i < 2374
            · exact (by omega : 2373 = i) ▸ st_2373_ok
            · 
              by_cases h17 : i < 2375
              · exact (by omega : 2374 = i) ▸ st_2374_ok
              · exact (by omega : 2375 = i) ▸ st_2375_ok
    · 
      by_cases h18 : i < 2385
      · 
        by_cases h19 : i < 2380
        · 
          by_cases h20 : i < 2378
          · 
            by_cases h21 : i < 2377
            · exact (by omega : 2376 = i) ▸ st_2376_ok
            · exact (by omega : 2377 = i) ▸ st_2377_ok
          · 
            by_cases h22 : i < 2379
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2379; omega)
            · exact (by omega : 2379 = i) ▸ st_2379_ok
        · 
          by_cases h23 : i < 2382
          · 
            by_cases h24 : i < 2381
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2381; omega)
            · exact (by omega : 2381 = i) ▸ st_2381_ok
          · 
            by_cases h25 : i < 2383
            · exact (by omega : 2382 = i) ▸ st_2382_ok
            · 
              by_cases h26 : i < 2384
              · exact (by omega : 2383 = i) ▸ st_2383_ok
              · exact (by omega : 2384 = i) ▸ st_2384_ok
      · 
        by_cases h27 : i < 2389
        · 
          by_cases h28 : i < 2387
          · 
            by_cases h29 : i < 2386
            · exact (by omega : 2385 = i) ▸ st_2385_ok
            · exact (by omega : 2386 = i) ▸ st_2386_ok
          · 
            by_cases h30 : i < 2388
            · exact (by omega : 2387 = i) ▸ st_2387_ok
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2389; omega)
        · 
          by_cases h31 : i < 2391
          · 
            by_cases h32 : i < 2390
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2390; omega)
            · exact (by omega : 2390 = i) ▸ st_2390_ok
          · 
            by_cases h33 : i < 2392
            · exact (by omega : 2391 = i) ▸ st_2391_ok
            · 
              by_cases h34 : i < 2393
              · exact (by omega : 2392 = i) ▸ st_2392_ok
              · exact (by omega : 2393 = i) ▸ st_2393_ok
  · 
    by_cases h35 : i < 2411
    · 
      by_cases h36 : i < 2402
      · 
        by_cases h37 : i < 2398
        · 
          by_cases h38 : i < 2396
          · 
            by_cases h39 : i < 2395
            · exact (by omega : 2394 = i) ▸ st_2394_ok
            · exact (by omega : 2395 = i) ▸ st_2395_ok
          · 
            by_cases h40 : i < 2397
            · exact (by omega : 2396 = i) ▸ st_2396_ok
            · exact (by omega : 2397 = i) ▸ st_2397_ok
        · 
          by_cases h41 : i < 2400
          · 
            by_cases h42 : i < 2399
            · exact (by omega : 2398 = i) ▸ st_2398_ok
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 2400; omega)
          · 
            by_cases h43 : i < 2401
            · exact (by omega : 2400 = i) ▸ st_2400_ok
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 2402; omega)
      · 
        by_cases h44 : i < 2406
        · 
          by_cases h45 : i < 2404
          · 
            by_cases h46 : i < 2403
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 2403; omega)
            · exact (by omega : 2403 = i) ▸ st_2403_ok
          · 
            by_cases h47 : i < 2405
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 2405; omega)
            · exact (by omega : 2405 = i) ▸ st_2405_ok
        · 
          by_cases h48 : i < 2408
          · 
            by_cases h49 : i < 2407
            · exact (by omega : 2406 = i) ▸ st_2406_ok
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 2408; omega)
          · 
            by_cases h50 : i < 2409
            · exact (by omega : 2408 = i) ▸ st_2408_ok
            · 
              by_cases h51 : i < 2410
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 2410; omega)
              · exact (by omega : 2410 = i) ▸ st_2410_ok
    · 
      by_cases h52 : i < 2420
      · 
        by_cases h53 : i < 2415
        · 
          by_cases h54 : i < 2413
          · 
            by_cases h55 : i < 2412
            · exact (by omega : 2411 = i) ▸ st_2411_ok
            · exact (by omega : 2412 = i) ▸ st_2412_ok
          · 
            by_cases h56 : i < 2414
            · exact (by omega : 2413 = i) ▸ st_2413_ok
            · exact (by omega : 2414 = i) ▸ st_2414_ok
        · 
          by_cases h57 : i < 2417
          · 
            by_cases h58 : i < 2416
            · exact (by omega : 2415 = i) ▸ st_2415_ok
            · exact (by omega : 2416 = i) ▸ st_2416_ok
          · 
            by_cases h59 : i < 2418
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 2418; omega)
            · 
              by_cases h60 : i < 2419
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 2419; omega)
              · exact (by omega : 2419 = i) ▸ st_2419_ok
      · 
        by_cases h61 : i < 2424
        · 
          by_cases h62 : i < 2422
          · 
            by_cases h63 : i < 2421
            · exact (by omega : 2420 = i) ▸ st_2420_ok
            · exact (by omega : 2421 = i) ▸ st_2421_ok
          · 
            by_cases h64 : i < 2423
            · exact (by omega : 2422 = i) ▸ st_2422_ok
            · exact (by omega : 2423 = i) ▸ st_2423_ok
        · 
          by_cases h65 : i < 2426
          · 
            by_cases h66 : i < 2425
            · exact (by omega : 2424 = i) ▸ st_2424_ok
            · exact (by omega : 2425 = i) ▸ st_2425_ok
          · 
            by_cases h67 : i < 2427
            · exact (by omega : 2426 = i) ▸ st_2426_ok
            · 
              by_cases h68 : i < 2428
              · exact (by omega : 2427 = i) ▸ st_2427_ok
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 2429; omega)

end SigmaS10P25

end XYXAvoid
