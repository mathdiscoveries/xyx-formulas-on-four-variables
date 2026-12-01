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
# Pure-Kernel `W_sigma` Verification Part 26 for `S10` (states 2429..2487)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS10P26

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

private def st_2429 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 7)
private def h2 : HereWit := (HS (SW 3641 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h2_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F] h2 = true := rfl
private def h4 : HereWit := (DF 2)
private theorem h4_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,F] t5 = true := rfl
private def h7_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] []),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [2] [] [T,F,F,T,F] [T,F,F,T])] 7)
private def d8_tl : List DesubTree := [(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]
private theorem d8_tl_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 1 T 6 d8_tl = true := rfl
private def d9 : DesubTree := (BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d9_ok : checkDesubTree certSigmaS10Tbl h7_st (A0.setS 1 5) d9 = true := rfl
private def d8_l5 : List DesubTree := d9 :: d8_tl
private theorem d8_l5_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 1 T 5 d8_l5 = true := checkDesubChildren_cons_of d9_ok d8_tl_ok
private def d10 : DesubTree := (DL 3)
private theorem d10_ok : checkDesubTree certSigmaS10Tbl h7_st (A0.setS 1 4) d10 = true := rfl
private def d8_l4 : List DesubTree := d10 :: d8_l5
private theorem d8_l4_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 1 T 4 d8_l4 = true := checkDesubChildren_cons_of d10_ok d8_l5_ok
private def d11 : DesubTree := (BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d11_ok : checkDesubTree certSigmaS10Tbl h7_st (A0.setS 1 3) d11 = true := rfl
private def d8_l3 : List DesubTree := d11 :: d8_l4
private theorem d8_l3_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 1 T 3 d8_l3 = true := checkDesubChildren_cons_of d11_ok d8_l4_ok
private def d12 : DesubTree := (DL 8)
private theorem d12_ok : checkDesubTree certSigmaS10Tbl h7_st (A0.setS 1 2) d12 = true := rfl
private def d8_l2 : List DesubTree := d12 :: d8_l3
private theorem d8_l2_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 1 T 2 d8_l2 = true := checkDesubChildren_cons_of d12_ok d8_l3_ok
private def d13 : DesubTree := (DL 3)
private theorem d13_ok : checkDesubTree certSigmaS10Tbl h7_st (A0.setS 1 1) d13 = true := rfl
private def d8_l1 : List DesubTree := d13 :: d8_l2
private theorem d8_l1_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 1 T 1 d8_l1 = true := checkDesubChildren_cons_of d13_ok d8_l2_ok
private def d14 : DesubTree := (DL 3)
private theorem d14_ok : checkDesubTree certSigmaS10Tbl h7_st (A0.setS 1 0) d14 = true := rfl
private def d8_l0 : List DesubTree := d14 :: d8_l1
private theorem d8_l0_ok : checkDesubChildren certSigmaS10Tbl h7_st A0 1 T 0 d8_l0 = true := checkDesubChildren_cons_of d14_ok d8_l1_ok
private def d8 : DesubTree := BS 1 d8_l0
private theorem d8_ok : checkDesubTree certSigmaS10Tbl h7_st A0 d8 = true := checkDesubTree_branchS_of rfl d8_l0_ok
private def h7 : HereWit := HD d8
private theorem h7_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T] h7 = true := checkHereWit_deadDesub_of (st' := h7_st) rfl d8_ok
private def h16_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F]] [F] []),(SF [1] [] [T,F,F,T,F,F] [T,F,F,T,F]),(SF [2] [] [T,F,F,T,F,F] [T,F,F,T,F])] 7)
private def d17_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d17_tl_ok : checkDesubChildren certSigmaS10Tbl h16_st A0 1 T 9 d17_tl = true := rfl
private def d18 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d18_ok : checkDesubTree certSigmaS10Tbl h16_st (A0.setS 1 8) d18 = true := rfl
private def d17_l8 : List DesubTree := d18 :: d17_tl
private theorem d17_l8_ok : checkDesubChildren certSigmaS10Tbl h16_st A0 1 T 8 d17_l8 = true := checkDesubChildren_cons_of d18_ok d17_tl_ok
private def d19 : DesubTree := (DL 3)
private theorem d19_ok : checkDesubTree certSigmaS10Tbl h16_st (A0.setS 1 7) d19 = true := rfl
private def d17_l7 : List DesubTree := d19 :: d17_l8
private theorem d17_l7_ok : checkDesubChildren certSigmaS10Tbl h16_st A0 1 T 7 d17_l7 = true := checkDesubChildren_cons_of d19_ok d17_l8_ok
private def d20 : DesubTree := (DL 8)
private theorem d20_ok : checkDesubTree certSigmaS10Tbl h16_st (A0.setS 1 6) d20 = true := rfl
private def d17_l6 : List DesubTree := d20 :: d17_l7
private theorem d17_l6_ok : checkDesubChildren certSigmaS10Tbl h16_st A0 1 T 6 d17_l6 = true := checkDesubChildren_cons_of d20_ok d17_l7_ok
private def d21 : DesubTree := (DL 8)
private theorem d21_ok : checkDesubTree certSigmaS10Tbl h16_st (A0.setS 1 5) d21 = true := rfl
private def d17_l5 : List DesubTree := d21 :: d17_l6
private theorem d17_l5_ok : checkDesubChildren certSigmaS10Tbl h16_st A0 1 T 5 d17_l5 = true := checkDesubChildren_cons_of d21_ok d17_l6_ok
private def d22 : DesubTree := (DL 3)
private theorem d22_ok : checkDesubTree certSigmaS10Tbl h16_st (A0.setS 1 4) d22 = true := rfl
private def d17_l4 : List DesubTree := d22 :: d17_l5
private theorem d17_l4_ok : checkDesubChildren certSigmaS10Tbl h16_st A0 1 T 4 d17_l4 = true := checkDesubChildren_cons_of d22_ok d17_l5_ok
private def d23 : DesubTree := (DL 8)
private theorem d23_ok : checkDesubTree certSigmaS10Tbl h16_st (A0.setS 1 3) d23 = true := rfl
private def d17_l3 : List DesubTree := d23 :: d17_l4
private theorem d17_l3_ok : checkDesubChildren certSigmaS10Tbl h16_st A0 1 T 3 d17_l3 = true := checkDesubChildren_cons_of d23_ok d17_l4_ok
private def d24 : DesubTree := (DL 8)
private theorem d24_ok : checkDesubTree certSigmaS10Tbl h16_st (A0.setS 1 2) d24 = true := rfl
private def d17_l2 : List DesubTree := d24 :: d17_l3
private theorem d17_l2_ok : checkDesubChildren certSigmaS10Tbl h16_st A0 1 T 2 d17_l2 = true := checkDesubChildren_cons_of d24_ok d17_l3_ok
private def d25 : DesubTree := (DL 3)
private theorem d25_ok : checkDesubTree certSigmaS10Tbl h16_st (A0.setS 1 1) d25 = true := rfl
private def d17_l1 : List DesubTree := d25 :: d17_l2
private theorem d17_l1_ok : checkDesubChildren certSigmaS10Tbl h16_st A0 1 T 1 d17_l1 = true := checkDesubChildren_cons_of d25_ok d17_l2_ok
private def d26 : DesubTree := (DL 3)
private theorem d26_ok : checkDesubTree certSigmaS10Tbl h16_st (A0.setS 1 0) d26 = true := rfl
private def d17_l0 : List DesubTree := d26 :: d17_l1
private theorem d17_l0_ok : checkDesubChildren certSigmaS10Tbl h16_st A0 1 T 0 d17_l0 = true := checkDesubChildren_cons_of d26_ok d17_l1_ok
private def d17 : DesubTree := BS 1 d17_l0
private theorem d17_ok : checkDesubTree certSigmaS10Tbl h16_st A0 d17 = true := checkDesubTree_branchS_of rfl d17_l0_ok
private def h16 : HereWit := HD d17
private theorem h16_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F] h16 = true := checkHereWit_deadDesub_of (st' := h16_st) rfl d17_ok
private def h28 : HereWit := (DF 2)
private theorem h28_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F] h28 = true := rfl
private def t29 : ShortTree := PF
private theorem t29_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,F] t29 = true := rfl
private def h31 : HereWit := (HS (SW 2947 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem h31_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F,T] h31 = true := rfl
private def h33 : HereWit := (DF 2)
private theorem h33_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F,T,F] h33 = true := rfl
private def t34 : ShortTree := PF
private theorem t34_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,F,F] t34 = true := rfl
private def h36 : HereWit := (DF 2)
private theorem h36_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F,T,F,T] h36 = true := rfl
private def t37 : ShortTree := PF
private theorem t37_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,F,T,F] t37 = true := rfl
private def h39 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h39_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F,T,F,T,T] h39 = true := rfl
private def h41 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(BS 1 [(DL 3),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 4 1),(DL 3),(DG 4 1),(DG 5 0),(DG 4 1)]),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h41_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F,T,F,T,T,F] h41 = true := rfl
private def t42 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2948 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))))
private theorem t42_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,F,T,T,F,F] t42 = true := rfl
private def t43 : ShortTree := PF
private theorem t43_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,F,T,T,F,T] t43 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t43
private theorem t40_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,F,T,T,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t43_ok
private def t44 : ShortTree := PF
private theorem t44_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,F,T,T,T] t44 = true := rfl
private def t38 : ShortTree := SN (some h39) t40 t44
private theorem t38_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,F,T,T] t38 = true := checkShortTree_node_of h39_ok t40_ok t44_ok
private def t35 : ShortTree := SN (some h36) t37 t38
private theorem t35_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,F,T] t35 = true := checkShortTree_node_of h36_ok t37_ok t38_ok
private def t32 : ShortTree := SN (some h33) t34 t35
private theorem t32_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,F] t32 = true := checkShortTree_node_of h33_ok t34_ok t35_ok
private def h46 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h46_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F,T,T] h46 = true := rfl
private def h48 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h48_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F,T,T,F] h48 = true := rfl
private def h50 : HereWit := (DF 2)
private theorem h50_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F,T,T,F,F] h50 = true := rfl
private def t51 : ShortTree := PF
private theorem t51_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T,F,F,F] t51 = true := rfl
private def h53 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h53_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F,T,T,F,F,T] h53 = true := rfl
private def h55 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8)]))
private theorem h55_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,F,T,T,F,F,T,F] h55 = true := rfl
private def t56 : ShortTree := (SL (DF 2))
private theorem t56_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T,F,F,T,F,F] t56 = true := rfl
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T,F,F,T,F,T] t57 = true := rfl
private def t54 : ShortTree := SN (some h55) t56 t57
private theorem t54_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T,F,F,T,F] t54 = true := checkShortTree_node_of h55_ok t56_ok t57_ok
private def t58 : ShortTree := PF
private theorem t58_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T,F,F,T,T] t58 = true := rfl
private def t52 : ShortTree := SN (some h53) t54 t58
private theorem t52_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T,F,F,T] t52 = true := checkShortTree_node_of h53_ok t54_ok t58_ok
private def t49 : ShortTree := SN (some h50) t51 t52
private theorem t49_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T,F,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t52_ok
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T,F,T] t59 = true := rfl
private def t47 : ShortTree := SN (some h48) t49 t59
private theorem t47_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T,F] t47 = true := checkShortTree_node_of h48_ok t49_ok t59_ok
private def t60 : ShortTree := PF
private theorem t60_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T,T] t60 = true := rfl
private def t45 : ShortTree := SN (some h46) t47 t60
private theorem t45_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T,T] t45 = true := checkShortTree_node_of h46_ok t47_ok t60_ok
private def t30 : ShortTree := SN (some h31) t32 t45
private theorem t30_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F,T] t30 = true := checkShortTree_node_of h31_ok t32_ok t45_ok
private def t27 : ShortTree := SN (some h28) t29 t30
private theorem t27_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,F] t27 = true := checkShortTree_node_of h28_ok t29_ok t30_ok
private def h62 : HereWit := (DF 2)
private theorem h62_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,T] h62 = true := rfl
private def t63 : ShortTree := PF
private theorem t63_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,F] t63 = true := rfl
private def h65_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F]] [F] []),(SF [1] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T]),(SF [2] [] [T,F,F,T,F,T,T,F] [T,F,F,T,F,T,T])] 7)
private def d66_tl : List DesubTree := [(DL 3),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]
private theorem d66_tl_ok : checkDesubChildren certSigmaS10Tbl h65_st A0 1 T 4 d66_tl = true := rfl
private def d67 : DesubTree := (BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d67_ok : checkDesubTree certSigmaS10Tbl h65_st (A0.setS 1 3) d67 = true := rfl
private def d66_l3 : List DesubTree := d67 :: d66_tl
private theorem d66_l3_ok : checkDesubChildren certSigmaS10Tbl h65_st A0 1 T 3 d66_l3 = true := checkDesubChildren_cons_of d67_ok d66_tl_ok
private def d68 : DesubTree := (DL 8)
private theorem d68_ok : checkDesubTree certSigmaS10Tbl h65_st (A0.setS 1 2) d68 = true := rfl
private def d66_l2 : List DesubTree := d68 :: d66_l3
private theorem d66_l2_ok : checkDesubChildren certSigmaS10Tbl h65_st A0 1 T 2 d66_l2 = true := checkDesubChildren_cons_of d68_ok d66_l3_ok
private def d69 : DesubTree := (DL 3)
private theorem d69_ok : checkDesubTree certSigmaS10Tbl h65_st (A0.setS 1 1) d69 = true := rfl
private def d66_l1 : List DesubTree := d69 :: d66_l2
private theorem d66_l1_ok : checkDesubChildren certSigmaS10Tbl h65_st A0 1 T 1 d66_l1 = true := checkDesubChildren_cons_of d69_ok d66_l2_ok
private def d70 : DesubTree := (DL 3)
private theorem d70_ok : checkDesubTree certSigmaS10Tbl h65_st (A0.setS 1 0) d70 = true := rfl
private def d66_l0 : List DesubTree := d70 :: d66_l1
private theorem d66_l0_ok : checkDesubChildren certSigmaS10Tbl h65_st A0 1 T 0 d66_l0 = true := checkDesubChildren_cons_of d70_ok d66_l1_ok
private def d66 : DesubTree := BS 1 d66_l0
private theorem d66_ok : checkDesubTree certSigmaS10Tbl h65_st A0 d66 = true := checkDesubTree_branchS_of rfl d66_l0_ok
private def h65 : HereWit := HD d66
private theorem h65_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,T,T] h65 = true := checkHereWit_deadDesub_of (st' := h65_st) rfl d66_ok
private def h72_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F]] [F] []),(SF [1] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F]),(SF [2] [] [T,F,F,T,F,T,T,F,F] [T,F,F,T,F,T,T,F])] 7)
private def d73_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d73_tl_ok : checkDesubChildren certSigmaS10Tbl h72_st A0 1 T 9 d73_tl = true := rfl
private def d74 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d74_ok : checkDesubTree certSigmaS10Tbl h72_st (A0.setS 1 8) d74 = true := rfl
private def d73_l8 : List DesubTree := d74 :: d73_tl
private theorem d73_l8_ok : checkDesubChildren certSigmaS10Tbl h72_st A0 1 T 8 d73_l8 = true := checkDesubChildren_cons_of d74_ok d73_tl_ok
private def d75 : DesubTree := (DL 3)
private theorem d75_ok : checkDesubTree certSigmaS10Tbl h72_st (A0.setS 1 7) d75 = true := rfl
private def d73_l7 : List DesubTree := d75 :: d73_l8
private theorem d73_l7_ok : checkDesubChildren certSigmaS10Tbl h72_st A0 1 T 7 d73_l7 = true := checkDesubChildren_cons_of d75_ok d73_l8_ok
private def d76 : DesubTree := (DL 8)
private theorem d76_ok : checkDesubTree certSigmaS10Tbl h72_st (A0.setS 1 6) d76 = true := rfl
private def d73_l6 : List DesubTree := d76 :: d73_l7
private theorem d73_l6_ok : checkDesubChildren certSigmaS10Tbl h72_st A0 1 T 6 d73_l6 = true := checkDesubChildren_cons_of d76_ok d73_l7_ok
private def d77 : DesubTree := (DL 8)
private theorem d77_ok : checkDesubTree certSigmaS10Tbl h72_st (A0.setS 1 5) d77 = true := rfl
private def d73_l5 : List DesubTree := d77 :: d73_l6
private theorem d73_l5_ok : checkDesubChildren certSigmaS10Tbl h72_st A0 1 T 5 d73_l5 = true := checkDesubChildren_cons_of d77_ok d73_l6_ok
private def d78 : DesubTree := (DL 3)
private theorem d78_ok : checkDesubTree certSigmaS10Tbl h72_st (A0.setS 1 4) d78 = true := rfl
private def d73_l4 : List DesubTree := d78 :: d73_l5
private theorem d73_l4_ok : checkDesubChildren certSigmaS10Tbl h72_st A0 1 T 4 d73_l4 = true := checkDesubChildren_cons_of d78_ok d73_l5_ok
private def d79 : DesubTree := (DL 8)
private theorem d79_ok : checkDesubTree certSigmaS10Tbl h72_st (A0.setS 1 3) d79 = true := rfl
private def d73_l3 : List DesubTree := d79 :: d73_l4
private theorem d73_l3_ok : checkDesubChildren certSigmaS10Tbl h72_st A0 1 T 3 d73_l3 = true := checkDesubChildren_cons_of d79_ok d73_l4_ok
private def d80 : DesubTree := (DL 8)
private theorem d80_ok : checkDesubTree certSigmaS10Tbl h72_st (A0.setS 1 2) d80 = true := rfl
private def d73_l2 : List DesubTree := d80 :: d73_l3
private theorem d73_l2_ok : checkDesubChildren certSigmaS10Tbl h72_st A0 1 T 2 d73_l2 = true := checkDesubChildren_cons_of d80_ok d73_l3_ok
private def d81 : DesubTree := (DL 3)
private theorem d81_ok : checkDesubTree certSigmaS10Tbl h72_st (A0.setS 1 1) d81 = true := rfl
private def d73_l1 : List DesubTree := d81 :: d73_l2
private theorem d73_l1_ok : checkDesubChildren certSigmaS10Tbl h72_st A0 1 T 1 d73_l1 = true := checkDesubChildren_cons_of d81_ok d73_l2_ok
private def d82 : DesubTree := (DL 3)
private theorem d82_ok : checkDesubTree certSigmaS10Tbl h72_st (A0.setS 1 0) d82 = true := rfl
private def d73_l0 : List DesubTree := d82 :: d73_l1
private theorem d73_l0_ok : checkDesubChildren certSigmaS10Tbl h72_st A0 1 T 0 d73_l0 = true := checkDesubChildren_cons_of d82_ok d73_l1_ok
private def d73 : DesubTree := BS 1 d73_l0
private theorem d73_ok : checkDesubTree certSigmaS10Tbl h72_st A0 d73 = true := checkDesubTree_branchS_of rfl d73_l0_ok
private def h72 : HereWit := HD d73
private theorem h72_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,T,T,F] h72 = true := checkHereWit_deadDesub_of (st' := h72_st) rfl d73_ok
private def h84 : HereWit := (DF 2)
private theorem h84_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,T,T,F,F] h84 = true := rfl
private def t85 : ShortTree := PF
private theorem t85_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,F] t85 = true := rfl
private def h87 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h87_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,T,T,F,F,T] h87 = true := rfl
private def h89 : HereWit := (DF 2)
private theorem h89_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,T,T,F,F,T,F] h89 = true := rfl
private def t90 : ShortTree := PF
private theorem t90_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T,F,F] t90 = true := rfl
private def h92 : HereWit := (DF 2)
private theorem h92_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,T,T,F,F,T,F,T] h92 = true := rfl
private def t93 : ShortTree := PF
private theorem t93_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T,F,T,F] t93 = true := rfl
private def t94 : ShortTree := (SL (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)])))
private theorem t94_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T,F,T,T] t94 = true := rfl
private def t91 : ShortTree := SN (some h92) t93 t94
private theorem t91_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T,F,T] t91 = true := checkShortTree_node_of h92_ok t93_ok t94_ok
private def t88 : ShortTree := SN (some h89) t90 t91
private theorem t88_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T,F] t88 = true := checkShortTree_node_of h89_ok t90_ok t91_ok
private def h96 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h96_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,T,T,F,F,T,T] h96 = true := rfl
private def h98 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h98_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,F,T,T,F,F,T,T,F] h98 = true := rfl
private def t99 : ShortTree := (SL (DF 2))
private theorem t99_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T,T,F,F] t99 = true := rfl
private def t100 : ShortTree := PF
private theorem t100_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T,T,F,T] t100 = true := rfl
private def t97 : ShortTree := SN (some h98) t99 t100
private theorem t97_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T,T,F] t97 = true := checkShortTree_node_of h98_ok t99_ok t100_ok
private def t101 : ShortTree := PF
private theorem t101_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T,T,T] t101 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t101
private theorem t95_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t101_ok
private def t86 : ShortTree := SN (some h87) t88 t95
private theorem t86_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F,T] t86 = true := checkShortTree_node_of h87_ok t88_ok t95_ok
private def t83 : ShortTree := SN (some h84) t85 t86
private theorem t83_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,F] t83 = true := checkShortTree_node_of h84_ok t85_ok t86_ok
private def t102 : ShortTree := PF
private theorem t102_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F,T] t102 = true := rfl
private def t71 : ShortTree := SN (some h72) t83 t102
private theorem t71_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,F] t71 = true := checkShortTree_node_of h72_ok t83_ok t102_ok
private def t103 : ShortTree := PF
private theorem t103_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T,T] t103 = true := rfl
private def t64 : ShortTree := SN (some h65) t71 t103
private theorem t64_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T,T] t64 = true := checkShortTree_node_of h65_ok t71_ok t103_ok
private def t61 : ShortTree := SN (some h62) t63 t64
private theorem t61_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F,T] t61 = true := checkShortTree_node_of h62_ok t63_ok t64_ok
private def t15 : ShortTree := SN (some h16) t27 t61
private theorem t15_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,F] t15 = true := checkShortTree_node_of h16_ok t27_ok t61_ok
private def h105 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h105_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,T] h105 = true := rfl
private def h107 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h107_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,T,F] h107 = true := rfl
private def h109 : HereWit := (DF 2)
private theorem h109_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,T,F,F] h109 = true := rfl
private def t110 : ShortTree := PF
private theorem t110_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,F] t110 = true := rfl
private def h112_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F]] [F] []),(SF [1] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T]),(SF [2] [] [T,F,F,T,T,F,F,T,F] [T,F,F,T,T,F,F,T])] 7)
private def d113_tl : List DesubTree := [(DL 3),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]
private theorem d113_tl_ok : checkDesubChildren certSigmaS10Tbl h112_st A0 1 T 4 d113_tl = true := rfl
private def d114 : DesubTree := (BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d114_ok : checkDesubTree certSigmaS10Tbl h112_st (A0.setS 1 3) d114 = true := rfl
private def d113_l3 : List DesubTree := d114 :: d113_tl
private theorem d113_l3_ok : checkDesubChildren certSigmaS10Tbl h112_st A0 1 T 3 d113_l3 = true := checkDesubChildren_cons_of d114_ok d113_tl_ok
private def d115 : DesubTree := (DL 8)
private theorem d115_ok : checkDesubTree certSigmaS10Tbl h112_st (A0.setS 1 2) d115 = true := rfl
private def d113_l2 : List DesubTree := d115 :: d113_l3
private theorem d113_l2_ok : checkDesubChildren certSigmaS10Tbl h112_st A0 1 T 2 d113_l2 = true := checkDesubChildren_cons_of d115_ok d113_l3_ok
private def d116 : DesubTree := (DL 3)
private theorem d116_ok : checkDesubTree certSigmaS10Tbl h112_st (A0.setS 1 1) d116 = true := rfl
private def d113_l1 : List DesubTree := d116 :: d113_l2
private theorem d113_l1_ok : checkDesubChildren certSigmaS10Tbl h112_st A0 1 T 1 d113_l1 = true := checkDesubChildren_cons_of d116_ok d113_l2_ok
private def d117 : DesubTree := (DL 3)
private theorem d117_ok : checkDesubTree certSigmaS10Tbl h112_st (A0.setS 1 0) d117 = true := rfl
private def d113_l0 : List DesubTree := d117 :: d113_l1
private theorem d113_l0_ok : checkDesubChildren certSigmaS10Tbl h112_st A0 1 T 0 d113_l0 = true := checkDesubChildren_cons_of d117_ok d113_l1_ok
private def d113 : DesubTree := BS 1 d113_l0
private theorem d113_ok : checkDesubTree certSigmaS10Tbl h112_st A0 d113 = true := checkDesubTree_branchS_of rfl d113_l0_ok
private def h112 : HereWit := HD d113
private theorem h112_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,T,F,F,T] h112 = true := checkHereWit_deadDesub_of (st' := h112_st) rfl d113_ok
private def h119_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F] [T,F,F,T,T,F,F,T,F])] 7)
private def d120_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d120_tl_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 9 d120_tl = true := rfl
private def d121 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d121_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 8) d121 = true := rfl
private def d120_l8 : List DesubTree := d121 :: d120_tl
private theorem d120_l8_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 8 d120_l8 = true := checkDesubChildren_cons_of d121_ok d120_tl_ok
private def d122 : DesubTree := (DL 3)
private theorem d122_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 7) d122 = true := rfl
private def d120_l7 : List DesubTree := d122 :: d120_l8
private theorem d120_l7_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 7 d120_l7 = true := checkDesubChildren_cons_of d122_ok d120_l8_ok
private def d123 : DesubTree := (DL 8)
private theorem d123_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 6) d123 = true := rfl
private def d120_l6 : List DesubTree := d123 :: d120_l7
private theorem d120_l6_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 6 d120_l6 = true := checkDesubChildren_cons_of d123_ok d120_l7_ok
private def d124 : DesubTree := (DL 8)
private theorem d124_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 5) d124 = true := rfl
private def d120_l5 : List DesubTree := d124 :: d120_l6
private theorem d120_l5_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 5 d120_l5 = true := checkDesubChildren_cons_of d124_ok d120_l6_ok
private def d125 : DesubTree := (DL 3)
private theorem d125_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 4) d125 = true := rfl
private def d120_l4 : List DesubTree := d125 :: d120_l5
private theorem d120_l4_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 4 d120_l4 = true := checkDesubChildren_cons_of d125_ok d120_l5_ok
private def d126 : DesubTree := (DL 8)
private theorem d126_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 3) d126 = true := rfl
private def d120_l3 : List DesubTree := d126 :: d120_l4
private theorem d120_l3_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 3 d120_l3 = true := checkDesubChildren_cons_of d126_ok d120_l4_ok
private def d127 : DesubTree := (DL 8)
private theorem d127_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 2) d127 = true := rfl
private def d120_l2 : List DesubTree := d127 :: d120_l3
private theorem d120_l2_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 2 d120_l2 = true := checkDesubChildren_cons_of d127_ok d120_l3_ok
private def d128 : DesubTree := (DL 3)
private theorem d128_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 1) d128 = true := rfl
private def d120_l1 : List DesubTree := d128 :: d120_l2
private theorem d120_l1_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 1 d120_l1 = true := checkDesubChildren_cons_of d128_ok d120_l2_ok
private def d129 : DesubTree := (DL 3)
private theorem d129_ok : checkDesubTree certSigmaS10Tbl h119_st (A0.setS 1 0) d129 = true := rfl
private def d120_l0 : List DesubTree := d129 :: d120_l1
private theorem d120_l0_ok : checkDesubChildren certSigmaS10Tbl h119_st A0 1 T 0 d120_l0 = true := checkDesubChildren_cons_of d129_ok d120_l1_ok
private def d120 : DesubTree := BS 1 d120_l0
private theorem d120_ok : checkDesubTree certSigmaS10Tbl h119_st A0 d120 = true := checkDesubTree_branchS_of rfl d120_l0_ok
private def h119 : HereWit := HD d120
private theorem h119_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,T,F,F,T,F] h119 = true := checkHereWit_deadDesub_of (st' := h119_st) rfl d120_ok
private def h131 : HereWit := (DF 2)
private theorem h131_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,T,F,F,T,F,F] h131 = true := rfl
private def t132 : ShortTree := PF
private theorem t132_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T,F,F,F] t132 = true := rfl
private def h134 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h134_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,T,F,F,T,F,F,T] h134 = true := rfl
private def t135 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t135_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T,F,F,T,F] t135 = true := rfl
private def h137 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h137_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,F,T,T,F,F,T,F,F,T,T] h137 = true := rfl
private def t138 : ShortTree := (SL (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)])))
private theorem t138_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T,F,F,T,T,F] t138 = true := rfl
private def t139 : ShortTree := PF
private theorem t139_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T,F,F,T,T,T] t139 = true := rfl
private def t136 : ShortTree := SN (some h137) t138 t139
private theorem t136_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T,F,F,T,T] t136 = true := checkShortTree_node_of h137_ok t138_ok t139_ok
private def t133 : ShortTree := SN (some h134) t135 t136
private theorem t133_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T,F,F,T] t133 = true := checkShortTree_node_of h134_ok t135_ok t136_ok
private def t130 : ShortTree := SN (some h131) t132 t133
private theorem t130_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T,F,F] t130 = true := checkShortTree_node_of h131_ok t132_ok t133_ok
private def t140 : ShortTree := PF
private theorem t140_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T,F,T] t140 = true := rfl
private def t118 : ShortTree := SN (some h119) t130 t140
private theorem t118_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T,F] t118 = true := checkShortTree_node_of h119_ok t130_ok t140_ok
private def t141 : ShortTree := PF
private theorem t141_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T,T] t141 = true := rfl
private def t111 : ShortTree := SN (some h112) t118 t141
private theorem t111_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F,T] t111 = true := checkShortTree_node_of h112_ok t118_ok t141_ok
private def t108 : ShortTree := SN (some h109) t110 t111
private theorem t108_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,F] t108 = true := checkShortTree_node_of h109_ok t110_ok t111_ok
private def t142 : ShortTree := PF
private theorem t142_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F,T] t142 = true := rfl
private def t106 : ShortTree := SN (some h107) t108 t142
private theorem t106_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,F] t106 = true := checkShortTree_node_of h107_ok t108_ok t142_ok
private def t143 : ShortTree := PF
private theorem t143_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T,T] t143 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t143
private theorem t104_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T,T] t104 = true := checkShortTree_node_of h105_ok t106_ok t143_ok
private def t6 : ShortTree := SN (some h7) t15 t104
private theorem t6_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t15_ok t104_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h145 : HereWit := (DF 2)
private theorem h145_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T] h145 = true := rfl
private def t146 : ShortTree := (PL 2 1)
private theorem t146_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,F] t146 = true := rfl
private def h148 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h148_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T] h148 = true := rfl
private def h150 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h150_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F] h150 = true := rfl
private def h152 : HereWit := (DF 2)
private theorem h152_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F,F] h152 = true := rfl
private def t153 : ShortTree := PF
private theorem t153_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,F] t153 = true := rfl
private def h155 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h155_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F,F,T] h155 = true := rfl
private def h157 : HereWit := (DF 2)
private theorem h157_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F,F,T,F] h157 = true := rfl
private def t158 : ShortTree := (PL 2 1)
private theorem t158_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,F,F] t158 = true := rfl
private def h160 : HereWit := (DF 2)
private theorem h160_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F,F,T,F,T] h160 = true := rfl
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,F,T,F] t161 = true := rfl
private def h163 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h163_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F,F,T,F,T,T] h163 = true := rfl
private def h165 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]))
private theorem h165_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F,F,T,F,T,T,F] h165 = true := rfl
private def t166 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t166_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,F,T,T,F,F] t166 = true := rfl
private def t167 : ShortTree := PF
private theorem t167_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,F,T,T,F,T] t167 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t167
private theorem t164_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,F,T,T,F] t164 = true := checkShortTree_node_of h165_ok t166_ok t167_ok
private def t168 : ShortTree := PF
private theorem t168_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,F,T,T,T] t168 = true := rfl
private def t162 : ShortTree := SN (some h163) t164 t168
private theorem t162_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,F,T,T] t162 = true := checkShortTree_node_of h163_ok t164_ok t168_ok
private def t159 : ShortTree := SN (some h160) t161 t162
private theorem t159_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,F,T] t159 = true := checkShortTree_node_of h160_ok t161_ok t162_ok
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,F] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def h170 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h170_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F,F,T,T] h170 = true := rfl
private def h172 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h172_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F,F,T,T,F] h172 = true := rfl
private def h174 : HereWit := (DF 2)
private theorem h174_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F,F,T,T,F,F] h174 = true := rfl
private def t175 : ShortTree := PF
private theorem t175_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,T,F,F,F] t175 = true := rfl
private def h177 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h177_ok : checkHereWit certSigmaS10Tbl st_2429 3 [F,T,T,F,F,T,T,F,F,T] h177 = true := rfl
private def t178 : ShortTree := (SN (some (HD (BP 1 [(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))) (SL (DF 2)) PF)
private theorem t178_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,T,F,F,T,F] t178 = true := rfl
private def t179 : ShortTree := PF
private theorem t179_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,T,F,F,T,T] t179 = true := rfl
private def t176 : ShortTree := SN (some h177) t178 t179
private theorem t176_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,T,F,F,T] t176 = true := checkShortTree_node_of h177_ok t178_ok t179_ok
private def t173 : ShortTree := SN (some h174) t175 t176
private theorem t173_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,T,F,F] t173 = true := checkShortTree_node_of h174_ok t175_ok t176_ok
private def t180 : ShortTree := PF
private theorem t180_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,T,F,T] t180 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t180
private theorem t171_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,T,F] t171 = true := checkShortTree_node_of h172_ok t173_ok t180_ok
private def t181 : ShortTree := PF
private theorem t181_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,T,T] t181 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t181
private theorem t169_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T,T] t169 = true := checkShortTree_node_of h170_ok t171_ok t181_ok
private def t154 : ShortTree := SN (some h155) t156 t169
private theorem t154_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F,T] t154 = true := checkShortTree_node_of h155_ok t156_ok t169_ok
private def t151 : ShortTree := SN (some h152) t153 t154
private theorem t151_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,F] t151 = true := checkShortTree_node_of h152_ok t153_ok t154_ok
private def t182 : ShortTree := PF
private theorem t182_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F,T] t182 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t182
private theorem t149_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,F] t149 = true := checkShortTree_node_of h150_ok t151_ok t182_ok
private def t183 : ShortTree := PF
private theorem t183_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T,T] t183 = true := rfl
private def t147 : ShortTree := SN (some h148) t149 t183
private theorem t147_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T,T] t147 = true := checkShortTree_node_of h148_ok t149_ok t183_ok
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F,T] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t1 : ShortTree := SN (some h2) t3 t144
private theorem t1_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t144_ok
private def h185 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h185_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T] h185 = true := rfl
private def h187 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h187_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F] h187 = true := rfl
private def h189 : HereWit := (DF 2)
private theorem h189_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F] h189 = true := rfl
private def t190 : ShortTree := PF
private theorem t190_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,F] t190 = true := rfl
private def h192 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h192_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T] h192 = true := rfl
private def h194_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,2] [[T,T,F,F,T,F,F]] [F] []),(SF [1] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F]),(SF [2] [] [T,T,F,F,T,F,F] [T,T,F,F,T,F])] 7)
private def d195_tl : List DesubTree := [(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d195_tl_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 T 9 d195_tl = true := rfl
private def d196 : DesubTree := (BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d196_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setS 1 8) d196 = true := rfl
private def d195_l8 : List DesubTree := d196 :: d195_tl
private theorem d195_l8_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 T 8 d195_l8 = true := checkDesubChildren_cons_of d196_ok d195_tl_ok
private def d197 : DesubTree := (DL 3)
private theorem d197_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setS 1 7) d197 = true := rfl
private def d195_l7 : List DesubTree := d197 :: d195_l8
private theorem d195_l7_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 T 7 d195_l7 = true := checkDesubChildren_cons_of d197_ok d195_l8_ok
private def d198 : DesubTree := (DL 8)
private theorem d198_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setS 1 6) d198 = true := rfl
private def d195_l6 : List DesubTree := d198 :: d195_l7
private theorem d195_l6_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 T 6 d195_l6 = true := checkDesubChildren_cons_of d198_ok d195_l7_ok
private def d199 : DesubTree := (DL 8)
private theorem d199_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setS 1 5) d199 = true := rfl
private def d195_l5 : List DesubTree := d199 :: d195_l6
private theorem d195_l5_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 T 5 d195_l5 = true := checkDesubChildren_cons_of d199_ok d195_l6_ok
private def d200 : DesubTree := (DL 3)
private theorem d200_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setS 1 4) d200 = true := rfl
private def d195_l4 : List DesubTree := d200 :: d195_l5
private theorem d195_l4_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 T 4 d195_l4 = true := checkDesubChildren_cons_of d200_ok d195_l5_ok
private def d201 : DesubTree := (DL 8)
private theorem d201_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setS 1 3) d201 = true := rfl
private def d195_l3 : List DesubTree := d201 :: d195_l4
private theorem d195_l3_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 T 3 d195_l3 = true := checkDesubChildren_cons_of d201_ok d195_l4_ok
private def d202 : DesubTree := (DL 8)
private theorem d202_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setS 1 2) d202 = true := rfl
private def d195_l2 : List DesubTree := d202 :: d195_l3
private theorem d195_l2_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 T 2 d195_l2 = true := checkDesubChildren_cons_of d202_ok d195_l3_ok
private def d203 : DesubTree := (DL 3)
private theorem d203_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setS 1 1) d203 = true := rfl
private def d195_l1 : List DesubTree := d203 :: d195_l2
private theorem d195_l1_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 T 1 d195_l1 = true := checkDesubChildren_cons_of d203_ok d195_l2_ok
private def d204 : DesubTree := (DL 3)
private theorem d204_ok : checkDesubTree certSigmaS10Tbl h194_st (A0.setS 1 0) d204 = true := rfl
private def d195_l0 : List DesubTree := d204 :: d195_l1
private theorem d195_l0_ok : checkDesubChildren certSigmaS10Tbl h194_st A0 1 T 0 d195_l0 = true := checkDesubChildren_cons_of d204_ok d195_l1_ok
private def d195 : DesubTree := BS 1 d195_l0
private theorem d195_ok : checkDesubTree certSigmaS10Tbl h194_st A0 d195 = true := checkDesubTree_branchS_of rfl d195_l0_ok
private def h194 : HereWit := HD d195
private theorem h194_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F] h194 = true := checkHereWit_deadDesub_of (st' := h194_st) rfl d195_ok
private def h206 : HereWit := (DF 2)
private theorem h206_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,F] h206 = true := rfl
private def t207 : ShortTree := PF
private theorem t207_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,F] t207 = true := rfl
private def h209 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h209_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,F,T] h209 = true := rfl
private def h211 : HereWit := (DF 2)
private theorem h211_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,F,T,F] h211 = true := rfl
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,F,F] t212 = true := rfl
private def h214 : HereWit := (DF 2)
private theorem h214_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,F,T,F,T] h214 = true := rfl
private def t215 : ShortTree := PF
private theorem t215_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,F,T,F] t215 = true := rfl
private def h217 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h217_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,F,T,F,T,T] h217 = true := rfl
private def t218 : ShortTree := (SN (some (HD (BP 1 [(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8),(DR 8)]))) (SL (DF 2)) PF)
private theorem t218_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,F,T,T,F] t218 = true := rfl
private def t219 : ShortTree := PF
private theorem t219_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,F,T,T,T] t219 = true := rfl
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,F,T,T] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t213 : ShortTree := SN (some h214) t215 t216
private theorem t213_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,F,T] t213 = true := checkShortTree_node_of h214_ok t215_ok t216_ok
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def h221 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h221_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,F,T,T] h221 = true := rfl
private def h223 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h223_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,F,T,T,F] h223 = true := rfl
private def h225 : HereWit := (DF 2)
private theorem h225_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,F,T,T,F,F] h225 = true := rfl
private def t226 : ShortTree := PF
private theorem t226_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,T,F,F,F] t226 = true := rfl
private def h228 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h228_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,F,T,T,F,F,T] h228 = true := rfl
private def t229 : ShortTree := (SL (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DL 9)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 8)])))
private theorem t229_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,T,F,F,T,F] t229 = true := rfl
private def t230 : ShortTree := PF
private theorem t230_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,T,F,F,T,T] t230 = true := rfl
private def t227 : ShortTree := SN (some h228) t229 t230
private theorem t227_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,T,F,F,T] t227 = true := checkShortTree_node_of h228_ok t229_ok t230_ok
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,T,F,F] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t231 : ShortTree := PF
private theorem t231_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,T,F,T] t231 = true := rfl
private def t222 : ShortTree := SN (some h223) t224 t231
private theorem t222_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,T,F] t222 = true := checkShortTree_node_of h223_ok t224_ok t231_ok
private def t232 : ShortTree := PF
private theorem t232_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,T,T] t232 = true := rfl
private def t220 : ShortTree := SN (some h221) t222 t232
private theorem t220_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T,T] t220 = true := checkShortTree_node_of h221_ok t222_ok t232_ok
private def t208 : ShortTree := SN (some h209) t210 t220
private theorem t208_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F,T] t208 = true := checkShortTree_node_of h209_ok t210_ok t220_ok
private def t205 : ShortTree := SN (some h206) t207 t208
private theorem t205_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,F] t205 = true := checkShortTree_node_of h206_ok t207_ok t208_ok
private def h234 : HereWit := (DF 2)
private theorem h234_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,T] h234 = true := rfl
private def t235 : ShortTree := PF
private theorem t235_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,F] t235 = true := rfl
private def h237 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(BP 0 [(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h237_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,T,T] h237 = true := rfl
private def h239 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(BP 0 [(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DL 9),(DG 1 0),(BP 1 [(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]))
private theorem h239_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,T,T,F] h239 = true := rfl
private def h241 : HereWit := (DF 2)
private theorem h241_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,T,T,F,F] h241 = true := rfl
private def t242 : ShortTree := PF
private theorem t242_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T,F,F,F] t242 = true := rfl
private def h244 : HereWit := (DF 2)
private theorem h244_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,T,T,F,F,T] h244 = true := rfl
private def t245 : ShortTree := (PL 2 1)
private theorem t245_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T,F,F,T,F] t245 = true := rfl
private def h247 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h247_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,F,T,T,F,F,T,T] h247 = true := rfl
private def t248 : ShortTree := (SL (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)])))
private theorem t248_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T,F,F,T,T,F] t248 = true := rfl
private def t249 : ShortTree := PF
private theorem t249_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T,F,F,T,T,T] t249 = true := rfl
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T,F,F,T,T] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def t243 : ShortTree := SN (some h244) t245 t246
private theorem t243_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T,F,F,T] t243 = true := checkShortTree_node_of h244_ok t245_ok t246_ok
private def t240 : ShortTree := SN (some h241) t242 t243
private theorem t240_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T,F,F] t240 = true := checkShortTree_node_of h241_ok t242_ok t243_ok
private def t250 : ShortTree := PF
private theorem t250_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T,F,T] t250 = true := rfl
private def t238 : ShortTree := SN (some h239) t240 t250
private theorem t238_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T,F] t238 = true := checkShortTree_node_of h239_ok t240_ok t250_ok
private def t251 : ShortTree := PF
private theorem t251_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T,T] t251 = true := rfl
private def t236 : ShortTree := SN (some h237) t238 t251
private theorem t236_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T,T] t236 = true := checkShortTree_node_of h237_ok t238_ok t251_ok
private def t233 : ShortTree := SN (some h234) t235 t236
private theorem t233_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F,T] t233 = true := checkShortTree_node_of h234_ok t235_ok t236_ok
private def t193 : ShortTree := SN (some h194) t205 t233
private theorem t193_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,F] t193 = true := checkShortTree_node_of h194_ok t205_ok t233_ok
private def h253 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h253_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,T] h253 = true := rfl
private def h255 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0)]),(DL 3),(DL 8),(DL 8),(DL 8)]))
private theorem h255_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,T,F] h255 = true := rfl
private def h257 : HereWit := (DF 2)
private theorem h257_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,T,F,F] h257 = true := rfl
private def t258 : ShortTree := PF
private theorem t258_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F,F] t258 = true := rfl
private def h260 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h260_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,T,F,F,T] h260 = true := rfl
private def h262 : HereWit := (HD (BP 1 [(DR 8),(DR 8),(DR 8),(DR 8),(BS 0 [(DL 0),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DL 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 8),(DR 8),(DR 8),(DR 8)]))
private theorem h262_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,T,F,F,T,F] h262 = true := rfl
private def h264 : HereWit := (DF 2)
private theorem h264_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,T,F,F,T,F,F] h264 = true := rfl
private def t265 : ShortTree := PF
private theorem t265_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F,T,F,F,F] t265 = true := rfl
private def h267 : HereWit := (HD (BS 1 [(DL 3),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 8)]))
private theorem h267_ok : checkHereWit certSigmaS10Tbl st_2429 3 [T,F,F,T,T,F,F,T,F,F,T] h267 = true := rfl
private def t268 : ShortTree := (SL (DF 2))
private theorem t268_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t268 = true := rfl
private def t269 : ShortTree := (SL (HD (BS 1 [(DL 3),(DL 3),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BS 2 [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 5 0),(DG 4 0),(DG 4 0)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 0 0),(DG 0 0)]),(DL 8),(DL 3),(DL 8),(DL 8),(DL 3),(DL 8),(DL 8),(DL 8)])))
private theorem t269_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t269 = true := rfl
private def t266 : ShortTree := SN (some h267) t268 t269
private theorem t266_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F,T,F,F,T] t266 = true := checkShortTree_node_of h267_ok t268_ok t269_ok
private def t263 : ShortTree := SN (some h264) t265 t266
private theorem t263_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F,T,F,F] t263 = true := checkShortTree_node_of h264_ok t265_ok t266_ok
private def t270 : ShortTree := PF
private theorem t270_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F,T,F,T] t270 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t270
private theorem t261_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F,T,F] t261 = true := checkShortTree_node_of h262_ok t263_ok t270_ok
private def t271 : ShortTree := PF
private theorem t271_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F,T,T] t271 = true := rfl
private def t259 : ShortTree := SN (some h260) t261 t271
private theorem t259_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F,T] t259 = true := checkShortTree_node_of h260_ok t261_ok t271_ok
private def t256 : ShortTree := SN (some h257) t258 t259
private theorem t256_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,F] t256 = true := checkShortTree_node_of h257_ok t258_ok t259_ok
private def t272 : ShortTree := PF
private theorem t272_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F,T] t272 = true := rfl
private def t254 : ShortTree := SN (some h255) t256 t272
private theorem t254_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,F] t254 = true := checkShortTree_node_of h255_ok t256_ok t272_ok
private def t273 : ShortTree := PF
private theorem t273_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T,T] t273 = true := rfl
private def t252 : ShortTree := SN (some h253) t254 t273
private theorem t252_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T,T] t252 = true := checkShortTree_node_of h253_ok t254_ok t273_ok
private def t191 : ShortTree := SN (some h192) t193 t252
private theorem t191_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F,T] t191 = true := checkShortTree_node_of h192_ok t193_ok t252_ok
private def t188 : ShortTree := SN (some h189) t190 t191
private theorem t188_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,F] t188 = true := checkShortTree_node_of h189_ok t190_ok t191_ok
private def t274 : ShortTree := (PL 2 1)
private theorem t274_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F,T] t274 = true := rfl
private def t186 : ShortTree := SN (some h187) t188 t274
private theorem t186_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,F] t186 = true := checkShortTree_node_of h187_ok t188_ok t274_ok
private def t275 : ShortTree := (PL 2 1)
private theorem t275_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T,T] t275 = true := rfl
private def t184 : ShortTree := SN (some h185) t186 t275
private theorem t184_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [T] t184 = true := checkShortTree_node_of h185_ok t186_ok t275_ok
private def t0 : ShortTree := SN none t1 t184
private theorem t0_ok : checkShortTree certSigmaS10Tbl st_2429 3 T [] t0 = true := checkShortTree_node_of rfl t1_ok t184_ok
private theorem st_2429_ok : ∃ st mv, certSigmaS10Tbl.get 2429 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2429) (mv := MF 3 T (LS (SW 2946 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_2430 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [T] [])] 3)
private def t277 : ShortTree := (PL 7 0)
private theorem t277_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [F] t277 = true := rfl
private def h279 : HereWit := (DF 7)
private theorem h279_ok : checkHereWit certSigmaS10Tbl st_2430 2 [T] h279 = true := rfl
private def h281 : HereWit := (DF 9)
private theorem h281_ok : checkHereWit certSigmaS10Tbl st_2430 2 [T,F] h281 = true := rfl
private def h283 : HereWit := (DF 3)
private theorem h283_ok : checkHereWit certSigmaS10Tbl st_2430 2 [T,F,F] h283 = true := rfl
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T,F,F,F] t284 = true := rfl
private def h286 : HereWit := (DF 7)
private theorem h286_ok : checkHereWit certSigmaS10Tbl st_2430 2 [T,F,F,T] h286 = true := rfl
private def t287 : ShortTree := (PL 7 0)
private theorem t287_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T,F,F,T,F] t287 = true := rfl
private def h289 : HereWit := (DF 7)
private theorem h289_ok : checkHereWit certSigmaS10Tbl st_2430 2 [T,F,F,T,T] h289 = true := rfl
private def t290 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (HD (BS 1 [(DL 4),(DL 4),(DL 7),(DL 7),(DL 4),(DL 7),(DL 7),(DL 4),(DL 7),(BP 1 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DL 7)]))) (SL (DF 3)) (SL (DF 7)))) PF) PF)) PF)
private theorem t290_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T,F,F,T,T,F] t290 = true := rfl
private def t291 : ShortTree := PF
private theorem t291_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T,F,F,T,T,T] t291 = true := rfl
private def t288 : ShortTree := SN (some h289) t290 t291
private theorem t288_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T,F,F,T,T] t288 = true := checkShortTree_node_of h289_ok t290_ok t291_ok
private def t285 : ShortTree := SN (some h286) t287 t288
private theorem t285_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T,F,F,T] t285 = true := checkShortTree_node_of h286_ok t287_ok t288_ok
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T,F,F] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t292 : ShortTree := (PL 3 1)
private theorem t292_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T,F,T] t292 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t292
private theorem t280_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T,F] t280 = true := checkShortTree_node_of h281_ok t282_ok t292_ok
private def t293 : ShortTree := (PL 3 1)
private theorem t293_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T,T] t293 = true := rfl
private def t278 : ShortTree := SN (some h279) t280 t293
private theorem t278_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [T] t278 = true := checkShortTree_node_of h279_ok t280_ok t293_ok
private def t276 : ShortTree := SN none t277 t278
private theorem t276_ok : checkShortTree certSigmaS10Tbl st_2430 2 T [] t276 = true := checkShortTree_node_of rfl t277_ok t278_ok
private theorem st_2430_ok : ∃ st mv, certSigmaS10Tbl.get 2430 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2430) (mv := MF 2 T (LD (BS 2 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 1 [(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1)]),(DG 6 0),(DG 6 0),(DG 6 0),(DG 6 0)]),(DL 7),(DL 7),(DL 7),(DL 7)])) t276) rfl (checkSigmaMove_freeze_of rfl rfl t276_ok)

private def st_2431 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def t294 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2950 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0))
private theorem t294_ok : checkShortTree certSigmaS10Tbl st_2431 2 T [] t294 = true := rfl
private theorem st_2431_ok : ∃ st mv, certSigmaS10Tbl.get 2431 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2431) (mv := MF 2 T (LS (SW 2949 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t294) rfl (checkSigmaMove_freeze_of rfl rfl t294_ok)

private def st_2432 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 3)
private def h297 : HereWit := (DF 7)
private theorem h297_ok : checkHereWit certSigmaS10Tbl st_2432 2 [F] h297 = true := rfl
private def h299 : HereWit := (DF 3)
private theorem h299_ok : checkHereWit certSigmaS10Tbl st_2432 2 [F,F] h299 = true := rfl
private def t300 : ShortTree := PF
private theorem t300_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [F,F,F] t300 = true := rfl
private def h302 : HereWit := (DF 7)
private theorem h302_ok : checkHereWit certSigmaS10Tbl st_2432 2 [F,F,T] h302 = true := rfl
private def h304 : HereWit := (DF 9)
private theorem h304_ok : checkHereWit certSigmaS10Tbl st_2432 2 [F,F,T,F] h304 = true := rfl
private def t305 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2952 0 1 0 0 [0,1,3,2,7,4,5,6]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HS (SW 2953 0 1 0 0 [0,1,3,2,7,4,5,6])))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF)) PF) PF)))
private theorem t305_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [F,F,T,F,F] t305 = true := rfl
private def t306 : ShortTree := (PL 7 0)
private theorem t306_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [F,F,T,F,T] t306 = true := rfl
private def t303 : ShortTree := SN (some h304) t305 t306
private theorem t303_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [F,F,T,F] t303 = true := checkShortTree_node_of h304_ok t305_ok t306_ok
private def t307 : ShortTree := (PL 7 0)
private theorem t307_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [F,F,T,T] t307 = true := rfl
private def t301 : ShortTree := SN (some h302) t303 t307
private theorem t301_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [F,F,T] t301 = true := checkShortTree_node_of h302_ok t303_ok t307_ok
private def t298 : ShortTree := SN (some h299) t300 t301
private theorem t298_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [F,F] t298 = true := checkShortTree_node_of h299_ok t300_ok t301_ok
private def t308 : ShortTree := (PL 7 0)
private theorem t308_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [F,T] t308 = true := rfl
private def t296 : ShortTree := SN (some h297) t298 t308
private theorem t296_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [F] t296 = true := checkShortTree_node_of h297_ok t298_ok t308_ok
private def t309 : ShortTree := (PL 7 0)
private theorem t309_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [T] t309 = true := rfl
private def t295 : ShortTree := SN none t296 t309
private theorem t295_ok : checkShortTree certSigmaS10Tbl st_2432 2 T [] t295 = true := checkShortTree_node_of rfl t296_ok t309_ok
private theorem st_2432_ok : ∃ st mv, certSigmaS10Tbl.get 2432 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2432) (mv := MF 2 T (LS (SW 2951 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t295) rfl (checkSigmaMove_freeze_of rfl rfl t295_ok)

private def st_2433 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def t311 : ShortTree := (PL 7 0)
private theorem t311_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [F] t311 = true := rfl
private def h313 : HereWit := (DF 7)
private theorem h313_ok : checkHereWit certSigmaS10Tbl st_2433 2 [T] h313 = true := rfl
private def t314 : ShortTree := (PL 7 0)
private theorem t314_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [T,F] t314 = true := rfl
private def h316 : HereWit := (DF 6)
private theorem h316_ok : checkHereWit certSigmaS10Tbl st_2433 2 [T,T] h316 = true := rfl
private def h318 : HereWit := (DF 6)
private theorem h318_ok : checkHereWit certSigmaS10Tbl st_2433 2 [T,T,F] h318 = true := rfl
private def h320 : HereWit := (DF 3)
private theorem h320_ok : checkHereWit certSigmaS10Tbl st_2433 2 [T,T,F,F] h320 = true := rfl
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [T,T,F,F,F] t321 = true := rfl
private def t322 : ShortTree := (SN (some (HS (SW 2955 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 6)))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF))
private theorem t322_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [T,T,F,F,T] t322 = true := rfl
private def t319 : ShortTree := SN (some h320) t321 t322
private theorem t319_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [T,T,F,F] t319 = true := checkShortTree_node_of h320_ok t321_ok t322_ok
private def t323 : ShortTree := PF
private theorem t323_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [T,T,F,T] t323 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t323
private theorem t317_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [T,T,F] t317 = true := checkShortTree_node_of h318_ok t319_ok t323_ok
private def t324 : ShortTree := PF
private theorem t324_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [T,T,T] t324 = true := rfl
private def t315 : ShortTree := SN (some h316) t317 t324
private theorem t315_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [T,T] t315 = true := checkShortTree_node_of h316_ok t317_ok t324_ok
private def t312 : ShortTree := SN (some h313) t314 t315
private theorem t312_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [T] t312 = true := checkShortTree_node_of h313_ok t314_ok t315_ok
private def t310 : ShortTree := SN none t311 t312
private theorem t310_ok : checkShortTree certSigmaS10Tbl st_2433 2 T [] t310 = true := checkShortTree_node_of rfl t311_ok t312_ok
private theorem st_2433_ok : ∃ st mv, certSigmaS10Tbl.get 2433 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2433) (mv := MF 2 T (LS (SW 2954 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t310) rfl (checkSigmaMove_freeze_of rfl rfl t310_ok)

private def st_2434 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t325 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 2957 0 0 0 0 [4,0,3,1,2]))) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t325_ok : checkShortTree certSigmaS10Tbl st_2434 1 T [] t325 = true := rfl
private theorem st_2434_ok : ∃ st mv, certSigmaS10Tbl.get 2434 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2434) (mv := MF 1 T (LS (SW 2956 1 0 0 0 [4,5,7,6,0,3,1,2])) t325) rfl (checkSigmaMove_freeze_of rfl rfl t325_ok)

private def st_2435 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def t327 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (DF 6)) (PR 6 2) (PR 3 2)) PF))) PF) (PR 6 2)))
private theorem t327_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [F] t327 = true := rfl
private def h329 : HereWit := (DF 7)
private theorem h329_ok : checkHereWit certSigmaS10Tbl st_2435 2 [T] h329 = true := rfl
private def h331 : HereWit := (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h331_ok : checkHereWit certSigmaS10Tbl st_2435 2 [F,T] h331 = true := rfl
private def h333 : HereWit := (DF 3)
private theorem h333_ok : checkHereWit certSigmaS10Tbl st_2435 2 [F,F,T] h333 = true := rfl
private def t334 : ShortTree := PF
private theorem t334_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [F,F,F,T] t334 = true := rfl
private def h336 : HereWit := (DF 7)
private theorem h336_ok : checkHereWit certSigmaS10Tbl st_2435 2 [T,F,F,T] h336 = true := rfl
private def t337 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 6)) (PR 6 2) (SL (HS (SW 2955 0 1 0 0 [0,7,1,3,2,4,8,5,6]))))) PF) PF))) PF)
private theorem t337_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [F,T,F,F,T] t337 = true := rfl
private def t338 : ShortTree := (SN (some (DF 7)) (SN (some (DF 6)) (PR 6 2) (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 3 2))) PF) PF)) PF)
private theorem t338_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [T,T,F,F,T] t338 = true := rfl
private def t335 : ShortTree := SN (some h336) t337 t338
private theorem t335_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [T,F,F,T] t335 = true := checkShortTree_node_of h336_ok t337_ok t338_ok
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [F,F,T] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def t339 : ShortTree := (PR 3 2)
private theorem t339_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [T,F,T] t339 = true := rfl
private def t330 : ShortTree := SN (some h331) t332 t339
private theorem t330_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [F,T] t330 = true := checkShortTree_node_of h331_ok t332_ok t339_ok
private def t340 : ShortTree := (PR 6 2)
private theorem t340_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [T,T] t340 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t340
private theorem t328_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [T] t328 = true := checkShortTree_node_of h329_ok t330_ok t340_ok
private def t326 : ShortTree := SN none t327 t328
private theorem t326_ok : checkShortTree certSigmaS10Tbl st_2435 2 F [] t326 = true := checkShortTree_node_of rfl t327_ok t328_ok
private theorem st_2435_ok : ∃ st mv, certSigmaS10Tbl.get 2435 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2435) (mv := MF 2 F (LS (SW 2958 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t326) rfl (checkSigmaMove_freeze_of rfl rfl t326_ok)

private def sl0 : List SigmaMove := [
  (MF 1 T (LS (SW 2959 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS10Tbl 2436 sl0 = true := rfl

private def st_2437 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t341 : ShortTree := (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HS (SW 2957 0 0 0 0 [0,4,1,3,2])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t341_ok : checkShortTree certSigmaS10Tbl st_2437 1 T [] t341 = true := rfl
private theorem st_2437_ok : ∃ st mv, certSigmaS10Tbl.get 2437 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2437) (mv := MF 1 T (LS (SW 2960 1 0 0 0 [4,5,7,6,0,3,1,2])) t341) rfl (checkSigmaMove_freeze_of rfl rfl t341_ok)

private def st_2438 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 3)
private def t343 : ShortTree := (PL 7 0)
private theorem t343_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [F] t343 = true := rfl
private def h345 : HereWit := (DF 7)
private theorem h345_ok : checkHereWit certSigmaS10Tbl st_2438 2 [T] h345 = true := rfl
private def h347 : HereWit := (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h347_ok : checkHereWit certSigmaS10Tbl st_2438 2 [T,F] h347 = true := rfl
private def h349 : HereWit := (DF 3)
private theorem h349_ok : checkHereWit certSigmaS10Tbl st_2438 2 [T,F,F] h349 = true := rfl
private def t350 : ShortTree := PF
private theorem t350_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F,F,F] t350 = true := rfl
private def h352 : HereWit := (DF 7)
private theorem h352_ok : checkHereWit certSigmaS10Tbl st_2438 2 [T,F,F,T] h352 = true := rfl
private def t353 : ShortTree := (PL 7 0)
private theorem t353_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F,F,T,F] t353 = true := rfl
private def h355 : HereWit := (DF 7)
private theorem h355_ok : checkHereWit certSigmaS10Tbl st_2438 2 [T,F,F,T,T] h355 = true := rfl
private def h357 : HereWit := (DF 7)
private theorem h357_ok : checkHereWit certSigmaS10Tbl st_2438 2 [T,F,F,T,T,F] h357 = true := rfl
private def t358 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7)]))) (SL (DF 3)) (SL (DF 7)))) PF) PF))
private theorem t358_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F,F,T,T,F,F] t358 = true := rfl
private def t359 : ShortTree := PF
private theorem t359_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F,F,T,T,F,T] t359 = true := rfl
private def t356 : ShortTree := SN (some h357) t358 t359
private theorem t356_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F,F,T,T,F] t356 = true := checkShortTree_node_of h357_ok t358_ok t359_ok
private def t360 : ShortTree := PF
private theorem t360_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F,F,T,T,T] t360 = true := rfl
private def t354 : ShortTree := SN (some h355) t356 t360
private theorem t354_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F,F,T,T] t354 = true := checkShortTree_node_of h355_ok t356_ok t360_ok
private def t351 : ShortTree := SN (some h352) t353 t354
private theorem t351_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F,F,T] t351 = true := checkShortTree_node_of h352_ok t353_ok t354_ok
private def t348 : ShortTree := SN (some h349) t350 t351
private theorem t348_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F,F] t348 = true := checkShortTree_node_of h349_ok t350_ok t351_ok
private def t361 : ShortTree := (PL 3 1)
private theorem t361_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F,T] t361 = true := rfl
private def t346 : ShortTree := SN (some h347) t348 t361
private theorem t346_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,F] t346 = true := checkShortTree_node_of h347_ok t348_ok t361_ok
private def t362 : ShortTree := (PL 3 1)
private theorem t362_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T,T] t362 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t362
private theorem t344_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [T] t344 = true := checkShortTree_node_of h345_ok t346_ok t362_ok
private def t342 : ShortTree := SN none t343 t344
private theorem t342_ok : checkShortTree certSigmaS10Tbl st_2438 2 T [] t342 = true := checkShortTree_node_of rfl t343_ok t344_ok
private theorem st_2438_ok : ∃ st mv, certSigmaS10Tbl.get 2438 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2438) (mv := MF 2 T (LD (BS 2 [(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(DL 7),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 7),(DL 7),(DL 7),(DL 7)])) t342) rfl (checkSigmaMove_freeze_of rfl rfl t342_ok)

private def st_2439 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 3)
private def t363 : ShortTree := (SN none (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2962 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF))) (PL 7 0))) (PL 7 0)) (PL 7 0))) (PL 7 0)) (PL 7 0))
private theorem t363_ok : checkShortTree certSigmaS10Tbl st_2439 2 T [] t363 = true := rfl
private theorem st_2439_ok : ∃ st mv, certSigmaS10Tbl.get 2439 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2439) (mv := MF 2 T (LS (SW 2961 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t363) rfl (checkSigmaMove_freeze_of rfl rfl t363_ok)

private def st_2440 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] [])] 1)
private def t364 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HS (SW 2964 0 0 0 0 [0,4,1,2,3])))) PF) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t364_ok : checkShortTree certSigmaS10Tbl st_2440 1 T [] t364 = true := rfl
private theorem st_2440_ok : ∃ st mv, certSigmaS10Tbl.get 2440 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2440) (mv := MF 1 T (LS (SW 2963 1 0 0 0 [4,5,7,6,0,3,1,2])) t364) rfl (checkSigmaMove_freeze_of rfl rfl t364_ok)

private def st_2441 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] [])] 1)
private def t365 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HS (SW 2966 0 0 0 0 [0,1,4,2,3])))) PF) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t365_ok : checkShortTree certSigmaS10Tbl st_2441 1 T [] t365 = true := rfl
private theorem st_2441_ok : ∃ st mv, certSigmaS10Tbl.get 2441 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2441) (mv := MF 1 T (LS (SW 2965 0 1 0 0 [0,1,2,3,4,5,6,7])) t365) rfl (checkSigmaMove_freeze_of rfl rfl t365_ok)

private def st_2442 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] [])] 3)
private def h368 : HereWit := (DF 7)
private theorem h368_ok : checkHereWit certSigmaS10Tbl st_2442 2 [F] h368 = true := rfl
private def h370 : HereWit := (DF 3)
private theorem h370_ok : checkHereWit certSigmaS10Tbl st_2442 2 [F,F] h370 = true := rfl
private def t371 : ShortTree := PF
private theorem t371_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F,F] t371 = true := rfl
private def h373 : HereWit := (DF 7)
private theorem h373_ok : checkHereWit certSigmaS10Tbl st_2442 2 [F,F,T] h373 = true := rfl
private def h375 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))
private theorem h375_ok : checkHereWit certSigmaS10Tbl st_2442 2 [F,F,T,F] h375 = true := rfl
private def h377 : HereWit := (DF 3)
private theorem h377_ok : checkHereWit certSigmaS10Tbl st_2442 2 [F,F,T,F,F] h377 = true := rfl
private def t378 : ShortTree := PF
private theorem t378_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F,T,F,F,F] t378 = true := rfl
private def h380 : HereWit := (HS (SW 2968 0 1 0 0 [0,7,1,3,2,4,8,5,6]))
private theorem h380_ok : checkHereWit certSigmaS10Tbl st_2442 2 [F,F,T,F,F,T] h380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0)]))) (SN (some (DF 3)) PF (SL (HS (SW 2969 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF)))
private theorem t381_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F,T,F,F,T,F] t381 = true := rfl
private def t382 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) PF)) PF) PF)
private theorem t382_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F,T,F,F,T,T] t382 = true := rfl
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F,T,F,F,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t376 : ShortTree := SN (some h377) t378 t379
private theorem t376_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F,T,F,F] t376 = true := checkShortTree_node_of h377_ok t378_ok t379_ok
private def t383 : ShortTree := (PL 7 0)
private theorem t383_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F,T,F,T] t383 = true := rfl
private def t374 : ShortTree := SN (some h375) t376 t383
private theorem t374_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F,T,F] t374 = true := checkShortTree_node_of h375_ok t376_ok t383_ok
private def t384 : ShortTree := (PL 7 0)
private theorem t384_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F,T,T] t384 = true := rfl
private def t372 : ShortTree := SN (some h373) t374 t384
private theorem t372_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F,T] t372 = true := checkShortTree_node_of h373_ok t374_ok t384_ok
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,F] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t385 : ShortTree := (PL 7 0)
private theorem t385_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F,T] t385 = true := rfl
private def t367 : ShortTree := SN (some h368) t369 t385
private theorem t367_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [F] t367 = true := checkShortTree_node_of h368_ok t369_ok t385_ok
private def t386 : ShortTree := (PL 7 0)
private theorem t386_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [T] t386 = true := rfl
private def t366 : ShortTree := SN none t367 t386
private theorem t366_ok : checkShortTree certSigmaS10Tbl st_2442 2 T [] t366 = true := checkShortTree_node_of rfl t367_ok t386_ok
private theorem st_2442_ok : ∃ st mv, certSigmaS10Tbl.get 2442 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2442) (mv := MF 2 T (LS (SW 2967 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t366) rfl (checkSigmaMove_freeze_of rfl rfl t366_ok)

private def st_2443 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t387 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HS (SW 2971 0 0 0 0 [0,4,1,2,3])))) PF) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t387_ok : checkShortTree certSigmaS10Tbl st_2443 1 T [] t387 = true := rfl
private theorem st_2443_ok : ∃ st mv, certSigmaS10Tbl.get 2443 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2443) (mv := MF 1 T (LS (SW 2970 0 1 0 0 [0,1,2,3,4,5,6,7])) t387) rfl (checkSigmaMove_freeze_of rfl rfl t387_ok)

private def st_2444 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t388 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HS (SW 2973 0 0 0 0 [0,1,4,2,3])))) PF) PF))) (PL 5 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t388_ok : checkShortTree certSigmaS10Tbl st_2444 1 T [] t388 = true := rfl
private theorem st_2444_ok : ∃ st mv, certSigmaS10Tbl.get 2444 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2444) (mv := MF 1 T (LS (SW 2972 0 1 0 0 [0,1,2,3,4,5,6,7])) t388) rfl (checkSigmaMove_freeze_of rfl rfl t388_ok)

private def st_2445 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 7)
private def h391 : HereWit := (HS (SW 3700 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h391_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F] h391 = true := rfl
private def h393 : HereWit := (DF 2)
private theorem h393_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F] h393 = true := rfl
private def t394 : ShortTree := PF
private theorem t394_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,F] t394 = true := rfl
private def h396_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F,F,T,F]] [F] []),(SF [0] [] [T,F,F,T,F] [T,F,F,T]),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [2] [] [T,F,F,T,F] [T,F,F,T])] 7)
private def d397_tl : List DesubTree := [(DL 0),(BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]
private theorem d397_tl_ok : checkDesubChildren certSigmaS10Tbl h396_st A0 0 T 4 d397_tl = true := rfl
private def d398 : DesubTree := (BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d398_ok : checkDesubTree certSigmaS10Tbl h396_st (A0.setS 0 3) d398 = true := rfl
private def d397_l3 : List DesubTree := d398 :: d397_tl
private theorem d397_l3_ok : checkDesubChildren certSigmaS10Tbl h396_st A0 0 T 3 d397_l3 = true := checkDesubChildren_cons_of d398_ok d397_tl_ok
private def d399 : DesubTree := (DL 7)
private theorem d399_ok : checkDesubTree certSigmaS10Tbl h396_st (A0.setS 0 2) d399 = true := rfl
private def d397_l2 : List DesubTree := d399 :: d397_l3
private theorem d397_l2_ok : checkDesubChildren certSigmaS10Tbl h396_st A0 0 T 2 d397_l2 = true := checkDesubChildren_cons_of d399_ok d397_l3_ok
private def d400 : DesubTree := (DL 0)
private theorem d400_ok : checkDesubTree certSigmaS10Tbl h396_st (A0.setS 0 1) d400 = true := rfl
private def d397_l1 : List DesubTree := d400 :: d397_l2
private theorem d397_l1_ok : checkDesubChildren certSigmaS10Tbl h396_st A0 0 T 1 d397_l1 = true := checkDesubChildren_cons_of d400_ok d397_l2_ok
private def d401 : DesubTree := (DL 0)
private theorem d401_ok : checkDesubTree certSigmaS10Tbl h396_st (A0.setS 0 0) d401 = true := rfl
private def d397_l0 : List DesubTree := d401 :: d397_l1
private theorem d397_l0_ok : checkDesubChildren certSigmaS10Tbl h396_st A0 0 T 0 d397_l0 = true := checkDesubChildren_cons_of d401_ok d397_l1_ok
private def d397 : DesubTree := BS 0 d397_l0
private theorem d397_ok : checkDesubTree certSigmaS10Tbl h396_st A0 d397 = true := checkDesubTree_branchS_of rfl d397_l0_ok
private def h396 : HereWit := HD d397
private theorem h396_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T] h396 = true := checkHereWit_deadDesub_of (st' := h396_st) rfl d397_ok
private def h403 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h403_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F] h403 = true := rfl
private def h405 : HereWit := (DF 2)
private theorem h405_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,F] h405 = true := rfl
private def t406 : ShortTree := PF
private theorem t406_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,F] t406 = true := rfl
private def h408 : HereWit := (HS (SW 2975 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))
private theorem h408_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,F,T] h408 = true := rfl
private def h410 : HereWit := (DF 2)
private theorem h410_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,F,T,F] h410 = true := rfl
private def t411 : ShortTree := PF
private theorem t411_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,F,F] t411 = true := rfl
private def h413 : HereWit := (DF 2)
private theorem h413_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,F,T,F,T] h413 = true := rfl
private def t414 : ShortTree := PF
private theorem t414_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,F,T,F] t414 = true := rfl
private def h416 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h416_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,F,T,F,T,T] h416 = true := rfl
private def t417 : ShortTree := (SN (some (HD (BP 0 [(DR 7),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 8),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))) (SN (some (DF 2)) PF (SL (HS (SW 2976 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])))) PF)
private theorem t417_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,F,T,T,F] t417 = true := rfl
private def t418 : ShortTree := PF
private theorem t418_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,F,T,T,T] t418 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t418
private theorem t415_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,F,T,T] t415 = true := checkShortTree_node_of h416_ok t417_ok t418_ok
private def t412 : ShortTree := SN (some h413) t414 t415
private theorem t412_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,F,T] t412 = true := checkShortTree_node_of h413_ok t414_ok t415_ok
private def t409 : ShortTree := SN (some h410) t411 t412
private theorem t409_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,F] t409 = true := checkShortTree_node_of h410_ok t411_ok t412_ok
private def h420 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h420_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,F,T,T] h420 = true := rfl
private def h422 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h422_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,F,T,T,F] h422 = true := rfl
private def h424 : HereWit := (DF 2)
private theorem h424_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,F,T,T,F,F] h424 = true := rfl
private def t425 : ShortTree := PF
private theorem t425_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,T,F,F,F] t425 = true := rfl
private def h427 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h427_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,F,T,T,F,F,T] h427 = true := rfl
private def t428 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7)]))) (SL (DF 2)) PF)
private theorem t428_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,T,F,F,T,F] t428 = true := rfl
private def t429 : ShortTree := PF
private theorem t429_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,T,F,F,T,T] t429 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t429
private theorem t426_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,T,F,F,T] t426 = true := checkShortTree_node_of h427_ok t428_ok t429_ok
private def t423 : ShortTree := SN (some h424) t425 t426
private theorem t423_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,T,F,F] t423 = true := checkShortTree_node_of h424_ok t425_ok t426_ok
private def t430 : ShortTree := PF
private theorem t430_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,T,F,T] t430 = true := rfl
private def t421 : ShortTree := SN (some h422) t423 t430
private theorem t421_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,T,F] t421 = true := checkShortTree_node_of h422_ok t423_ok t430_ok
private def t431 : ShortTree := PF
private theorem t431_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,T,T] t431 = true := rfl
private def t419 : ShortTree := SN (some h420) t421 t431
private theorem t419_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T,T] t419 = true := checkShortTree_node_of h420_ok t421_ok t431_ok
private def t407 : ShortTree := SN (some h408) t409 t419
private theorem t407_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F,T] t407 = true := checkShortTree_node_of h408_ok t409_ok t419_ok
private def t404 : ShortTree := SN (some h405) t406 t407
private theorem t404_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,F] t404 = true := checkShortTree_node_of h405_ok t406_ok t407_ok
private def h433 : HereWit := (DF 2)
private theorem h433_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,T] h433 = true := rfl
private def t434 : ShortTree := PF
private theorem t434_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,F] t434 = true := rfl
private def h436 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h436_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,T,T] h436 = true := rfl
private def h438 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h438_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,T,T,F] h438 = true := rfl
private def h440 : HereWit := (DF 2)
private theorem h440_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,T,T,F,F] h440 = true := rfl
private def t441 : ShortTree := PF
private theorem t441_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T,F,F,F] t441 = true := rfl
private def h443 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h443_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,T,T,F,F,T] h443 = true := rfl
private def t444 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)])))))
private theorem t444_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T,F,F,T,F] t444 = true := rfl
private def h446 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h446_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,F,T,T,F,F,T,T] h446 = true := rfl
private def t447 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 7)]))) (SL (DF 2)) PF)
private theorem t447_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T,F,F,T,T,F] t447 = true := rfl
private def t448 : ShortTree := PF
private theorem t448_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T,F,F,T,T,T] t448 = true := rfl
private def t445 : ShortTree := SN (some h446) t447 t448
private theorem t445_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T,F,F,T,T] t445 = true := checkShortTree_node_of h446_ok t447_ok t448_ok
private def t442 : ShortTree := SN (some h443) t444 t445
private theorem t442_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T,F,F,T] t442 = true := checkShortTree_node_of h443_ok t444_ok t445_ok
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T,F,F] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t449 : ShortTree := PF
private theorem t449_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T,F,T] t449 = true := rfl
private def t437 : ShortTree := SN (some h438) t439 t449
private theorem t437_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T,F] t437 = true := checkShortTree_node_of h438_ok t439_ok t449_ok
private def t450 : ShortTree := PF
private theorem t450_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T,T] t450 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t450
private theorem t435_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T,T] t435 = true := checkShortTree_node_of h436_ok t437_ok t450_ok
private def t432 : ShortTree := SN (some h433) t434 t435
private theorem t432_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F,T] t432 = true := checkShortTree_node_of h433_ok t434_ok t435_ok
private def t402 : ShortTree := SN (some h403) t404 t432
private theorem t402_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,F] t402 = true := checkShortTree_node_of h403_ok t404_ok t432_ok
private def h452 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h452_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,T] h452 = true := rfl
private def h454 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h454_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,T,F] h454 = true := rfl
private def h456 : HereWit := (DF 2)
private theorem h456_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,T,F,F] h456 = true := rfl
private def t457 : ShortTree := PF
private theorem t457_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,F] t457 = true := rfl
private def h459 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h459_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,T,F,F,T] h459 = true := rfl
private def h461 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h461_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,T,F,F,T,F] h461 = true := rfl
private def h463 : HereWit := (DF 2)
private theorem h463_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,T,F,F,T,F,F] h463 = true := rfl
private def t464 : ShortTree := PF
private theorem t464_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T,F,F,F] t464 = true := rfl
private def h466 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h466_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,T,F,F,T,F,F,T] h466 = true := rfl
private def t467 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t467_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T,F,F,T,F] t467 = true := rfl
private def h469 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h469_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,F,T,T,F,F,T,F,F,T,T] h469 = true := rfl
private def t470 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 7)])))
private theorem t470_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T,F,F,T,T,F] t470 = true := rfl
private def t471 : ShortTree := PF
private theorem t471_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T,F,F,T,T,T] t471 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t471
private theorem t468_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T,F,F,T,T] t468 = true := checkShortTree_node_of h469_ok t470_ok t471_ok
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T,F,F,T] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t462 : ShortTree := SN (some h463) t464 t465
private theorem t462_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T,F,F] t462 = true := checkShortTree_node_of h463_ok t464_ok t465_ok
private def t472 : ShortTree := PF
private theorem t472_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T,F,T] t472 = true := rfl
private def t460 : ShortTree := SN (some h461) t462 t472
private theorem t460_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T,F] t460 = true := checkShortTree_node_of h461_ok t462_ok t472_ok
private def t473 : ShortTree := PF
private theorem t473_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T,T] t473 = true := rfl
private def t458 : ShortTree := SN (some h459) t460 t473
private theorem t458_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F,T] t458 = true := checkShortTree_node_of h459_ok t460_ok t473_ok
private def t455 : ShortTree := SN (some h456) t457 t458
private theorem t455_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,F] t455 = true := checkShortTree_node_of h456_ok t457_ok t458_ok
private def t474 : ShortTree := PF
private theorem t474_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F,T] t474 = true := rfl
private def t453 : ShortTree := SN (some h454) t455 t474
private theorem t453_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,F] t453 = true := checkShortTree_node_of h454_ok t455_ok t474_ok
private def t475 : ShortTree := PF
private theorem t475_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T,T] t475 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t475
private theorem t451_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T,T] t451 = true := checkShortTree_node_of h452_ok t453_ok t475_ok
private def t395 : ShortTree := SN (some h396) t402 t451
private theorem t395_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F,T] t395 = true := checkShortTree_node_of h396_ok t402_ok t451_ok
private def t392 : ShortTree := SN (some h393) t394 t395
private theorem t392_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,F] t392 = true := checkShortTree_node_of h393_ok t394_ok t395_ok
private def h477 : HereWit := (DF 2)
private theorem h477_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T] h477 = true := rfl
private def t478 : ShortTree := (PL 2 1)
private theorem t478_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,F] t478 = true := rfl
private def h480 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h480_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T] h480 = true := rfl
private def h482 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h482_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T,F] h482 = true := rfl
private def h484 : HereWit := (DF 2)
private theorem h484_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T,F,F] h484 = true := rfl
private def t485 : ShortTree := PF
private theorem t485_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,F] t485 = true := rfl
private def h487 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h487_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T,F,F,T] h487 = true := rfl
private def h489 : HereWit := (DF 2)
private theorem h489_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T,F,F,T,F] h489 = true := rfl
private def t490 : ShortTree := (PL 2 1)
private theorem t490_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,F,F] t490 = true := rfl
private def h492 : HereWit := (DF 2)
private theorem h492_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T,F,F,T,F,T] h492 = true := rfl
private def t493 : ShortTree := PF
private theorem t493_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,F,T,F] t493 = true := rfl
private def h495 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h495_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T,F,F,T,F,T,T] h495 = true := rfl
private def t496 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t496_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,F,T,T,F] t496 = true := rfl
private def t497 : ShortTree := PF
private theorem t497_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,F,T,T,T] t497 = true := rfl
private def t494 : ShortTree := SN (some h495) t496 t497
private theorem t494_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,F,T,T] t494 = true := checkShortTree_node_of h495_ok t496_ok t497_ok
private def t491 : ShortTree := SN (some h492) t493 t494
private theorem t491_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,F,T] t491 = true := checkShortTree_node_of h492_ok t493_ok t494_ok
private def t488 : ShortTree := SN (some h489) t490 t491
private theorem t488_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,F] t488 = true := checkShortTree_node_of h489_ok t490_ok t491_ok
private def h499 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h499_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T,F,F,T,T] h499 = true := rfl
private def h501 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h501_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T,F,F,T,T,F] h501 = true := rfl
private def h503 : HereWit := (DF 2)
private theorem h503_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T,F,F,T,T,F,F] h503 = true := rfl
private def t504 : ShortTree := PF
private theorem t504_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,T,F,F,F] t504 = true := rfl
private def h506 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h506_ok : checkHereWit certSigmaS10Tbl st_2445 3 [F,T,T,F,F,T,T,F,F,T] h506 = true := rfl
private def t507 : ShortTree := (SN (some (HD (BP 0 [(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))) (SL (DF 2)) PF)
private theorem t507_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,T,F,F,T,F] t507 = true := rfl
private def t508 : ShortTree := PF
private theorem t508_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,T,F,F,T,T] t508 = true := rfl
private def t505 : ShortTree := SN (some h506) t507 t508
private theorem t505_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,T,F,F,T] t505 = true := checkShortTree_node_of h506_ok t507_ok t508_ok
private def t502 : ShortTree := SN (some h503) t504 t505
private theorem t502_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,T,F,F] t502 = true := checkShortTree_node_of h503_ok t504_ok t505_ok
private def t509 : ShortTree := PF
private theorem t509_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,T,F,T] t509 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t509
private theorem t500_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,T,F] t500 = true := checkShortTree_node_of h501_ok t502_ok t509_ok
private def t510 : ShortTree := PF
private theorem t510_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,T,T] t510 = true := rfl
private def t498 : ShortTree := SN (some h499) t500 t510
private theorem t498_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T,T] t498 = true := checkShortTree_node_of h499_ok t500_ok t510_ok
private def t486 : ShortTree := SN (some h487) t488 t498
private theorem t486_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F,T] t486 = true := checkShortTree_node_of h487_ok t488_ok t498_ok
private def t483 : ShortTree := SN (some h484) t485 t486
private theorem t483_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,F] t483 = true := checkShortTree_node_of h484_ok t485_ok t486_ok
private def t511 : ShortTree := PF
private theorem t511_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F,T] t511 = true := rfl
private def t481 : ShortTree := SN (some h482) t483 t511
private theorem t481_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,F] t481 = true := checkShortTree_node_of h482_ok t483_ok t511_ok
private def t512 : ShortTree := PF
private theorem t512_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T,T] t512 = true := rfl
private def t479 : ShortTree := SN (some h480) t481 t512
private theorem t479_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T,T] t479 = true := checkShortTree_node_of h480_ok t481_ok t512_ok
private def t476 : ShortTree := SN (some h477) t478 t479
private theorem t476_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F,T] t476 = true := checkShortTree_node_of h477_ok t478_ok t479_ok
private def t390 : ShortTree := SN (some h391) t392 t476
private theorem t390_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [F] t390 = true := checkShortTree_node_of h391_ok t392_ok t476_ok
private def h514 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h514_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T] h514 = true := rfl
private def h516 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h516_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F] h516 = true := rfl
private def h518 : HereWit := (DF 2)
private theorem h518_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F] h518 = true := rfl
private def t519 : ShortTree := PF
private theorem t519_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,F] t519 = true := rfl
private def h521 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h521_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T] h521 = true := rfl
private def h523 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h523_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F] h523 = true := rfl
private def h525 : HereWit := (DF 2)
private theorem h525_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,F] h525 = true := rfl
private def t526 : ShortTree := PF
private theorem t526_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,F] t526 = true := rfl
private def h528 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h528_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,F,T] h528 = true := rfl
private def h530 : HereWit := (DF 2)
private theorem h530_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,F,T,F] h530 = true := rfl
private def t531 : ShortTree := PF
private theorem t531_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,F,F] t531 = true := rfl
private def h533 : HereWit := (DF 2)
private theorem h533_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,F,T,F,T] h533 = true := rfl
private def t534 : ShortTree := PF
private theorem t534_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,F,T,F] t534 = true := rfl
private def h536 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h536_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,F,T,F,T,T] h536 = true := rfl
private def t537 : ShortTree := (SN (some (HD (BP 0 [(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7),(DR 7)]))) (SL (DF 2)) PF)
private theorem t537_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,F,T,T,F] t537 = true := rfl
private def t538 : ShortTree := PF
private theorem t538_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,F,T,T,T] t538 = true := rfl
private def t535 : ShortTree := SN (some h536) t537 t538
private theorem t535_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,F,T,T] t535 = true := checkShortTree_node_of h536_ok t537_ok t538_ok
private def t532 : ShortTree := SN (some h533) t534 t535
private theorem t532_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,F,T] t532 = true := checkShortTree_node_of h533_ok t534_ok t535_ok
private def t529 : ShortTree := SN (some h530) t531 t532
private theorem t529_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,F] t529 = true := checkShortTree_node_of h530_ok t531_ok t532_ok
private def h540 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h540_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,F,T,T] h540 = true := rfl
private def h542 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h542_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,F,T,T,F] h542 = true := rfl
private def h544 : HereWit := (DF 2)
private theorem h544_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,F,T,T,F,F] h544 = true := rfl
private def t545 : ShortTree := PF
private theorem t545_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,T,F,F,F] t545 = true := rfl
private def h547 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h547_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,F,T,T,F,F,T] h547 = true := rfl
private def t548 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 7)])))
private theorem t548_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,T,F,F,T,F] t548 = true := rfl
private def t549 : ShortTree := PF
private theorem t549_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,T,F,F,T,T] t549 = true := rfl
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,T,F,F,T] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t543 : ShortTree := SN (some h544) t545 t546
private theorem t543_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,T,F,F] t543 = true := checkShortTree_node_of h544_ok t545_ok t546_ok
private def t550 : ShortTree := PF
private theorem t550_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,T,F,T] t550 = true := rfl
private def t541 : ShortTree := SN (some h542) t543 t550
private theorem t541_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,T,F] t541 = true := checkShortTree_node_of h542_ok t543_ok t550_ok
private def t551 : ShortTree := PF
private theorem t551_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,T,T] t551 = true := rfl
private def t539 : ShortTree := SN (some h540) t541 t551
private theorem t539_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T,T] t539 = true := checkShortTree_node_of h540_ok t541_ok t551_ok
private def t527 : ShortTree := SN (some h528) t529 t539
private theorem t527_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F,T] t527 = true := checkShortTree_node_of h528_ok t529_ok t539_ok
private def t524 : ShortTree := SN (some h525) t526 t527
private theorem t524_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,F] t524 = true := checkShortTree_node_of h525_ok t526_ok t527_ok
private def h553 : HereWit := (DF 2)
private theorem h553_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,T] h553 = true := rfl
private def t554 : ShortTree := PF
private theorem t554_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,F] t554 = true := rfl
private def h556 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(BP 1 [(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h556_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,T,T] h556 = true := rfl
private def h558 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(BP 1 [(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h558_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,T,T,F] h558 = true := rfl
private def h560 : HereWit := (DF 2)
private theorem h560_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,T,T,F,F] h560 = true := rfl
private def t561 : ShortTree := PF
private theorem t561_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T,F,F,F] t561 = true := rfl
private def h563 : HereWit := (DF 2)
private theorem h563_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,T,T,F,F,T] h563 = true := rfl
private def t564 : ShortTree := (PL 2 1)
private theorem t564_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T,F,F,T,F] t564 = true := rfl
private def h566 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h566_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,F,T,T,F,F,T,T] h566 = true := rfl
private def t567 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 7)])))
private theorem t567_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T,F,F,T,T,F] t567 = true := rfl
private def t568 : ShortTree := PF
private theorem t568_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T,F,F,T,T,T] t568 = true := rfl
private def t565 : ShortTree := SN (some h566) t567 t568
private theorem t565_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T,F,F,T,T] t565 = true := checkShortTree_node_of h566_ok t567_ok t568_ok
private def t562 : ShortTree := SN (some h563) t564 t565
private theorem t562_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T,F,F,T] t562 = true := checkShortTree_node_of h563_ok t564_ok t565_ok
private def t559 : ShortTree := SN (some h560) t561 t562
private theorem t559_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T,F,F] t559 = true := checkShortTree_node_of h560_ok t561_ok t562_ok
private def t569 : ShortTree := PF
private theorem t569_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T,F,T] t569 = true := rfl
private def t557 : ShortTree := SN (some h558) t559 t569
private theorem t557_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T,F] t557 = true := checkShortTree_node_of h558_ok t559_ok t569_ok
private def t570 : ShortTree := PF
private theorem t570_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T,T] t570 = true := rfl
private def t555 : ShortTree := SN (some h556) t557 t570
private theorem t555_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T,T] t555 = true := checkShortTree_node_of h556_ok t557_ok t570_ok
private def t552 : ShortTree := SN (some h553) t554 t555
private theorem t552_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F,T] t552 = true := checkShortTree_node_of h553_ok t554_ok t555_ok
private def t522 : ShortTree := SN (some h523) t524 t552
private theorem t522_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,F] t522 = true := checkShortTree_node_of h523_ok t524_ok t552_ok
private def h572 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h572_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,T] h572 = true := rfl
private def h574 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1)]),(DL 0),(DL 7),(DL 7),(DL 7)]))
private theorem h574_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,T,F] h574 = true := rfl
private def h576 : HereWit := (DF 2)
private theorem h576_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,T,F,F] h576 = true := rfl
private def t577 : ShortTree := PF
private theorem t577_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F,F] t577 = true := rfl
private def h579 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h579_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,T,F,F,T] h579 = true := rfl
private def h581 : HereWit := (HD (BP 0 [(DR 7),(DR 7),(DR 7),(DR 7),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 7),(DR 7),(DR 7),(DR 7)]))
private theorem h581_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,T,F,F,T,F] h581 = true := rfl
private def h583 : HereWit := (DF 2)
private theorem h583_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,T,F,F,T,F,F] h583 = true := rfl
private def t584 : ShortTree := PF
private theorem t584_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F,T,F,F,F] t584 = true := rfl
private def h586 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7)]))
private theorem h586_ok : checkHereWit certSigmaS10Tbl st_2445 3 [T,F,F,T,T,F,F,T,F,F,T] h586 = true := rfl
private def t587 : ShortTree := (SL (DF 2))
private theorem t587_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t587 = true := rfl
private def t588 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 7),(DL 7),(DL 7)])))
private theorem t588_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t588 = true := rfl
private def t585 : ShortTree := SN (some h586) t587 t588
private theorem t585_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F,T,F,F,T] t585 = true := checkShortTree_node_of h586_ok t587_ok t588_ok
private def t582 : ShortTree := SN (some h583) t584 t585
private theorem t582_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F,T,F,F] t582 = true := checkShortTree_node_of h583_ok t584_ok t585_ok
private def t589 : ShortTree := PF
private theorem t589_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F,T,F,T] t589 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t589
private theorem t580_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F,T,F] t580 = true := checkShortTree_node_of h581_ok t582_ok t589_ok
private def t590 : ShortTree := PF
private theorem t590_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F,T,T] t590 = true := rfl
private def t578 : ShortTree := SN (some h579) t580 t590
private theorem t578_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F,T] t578 = true := checkShortTree_node_of h579_ok t580_ok t590_ok
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,F] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def t591 : ShortTree := PF
private theorem t591_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F,T] t591 = true := rfl
private def t573 : ShortTree := SN (some h574) t575 t591
private theorem t573_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,F] t573 = true := checkShortTree_node_of h574_ok t575_ok t591_ok
private def t592 : ShortTree := PF
private theorem t592_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T,T] t592 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t592
private theorem t571_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T,T] t571 = true := checkShortTree_node_of h572_ok t573_ok t592_ok
private def t520 : ShortTree := SN (some h521) t522 t571
private theorem t520_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F,T] t520 = true := checkShortTree_node_of h521_ok t522_ok t571_ok
private def t517 : ShortTree := SN (some h518) t519 t520
private theorem t517_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,F] t517 = true := checkShortTree_node_of h518_ok t519_ok t520_ok
private def t593 : ShortTree := (PL 2 1)
private theorem t593_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F,T] t593 = true := rfl
private def t515 : ShortTree := SN (some h516) t517 t593
private theorem t515_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,F] t515 = true := checkShortTree_node_of h516_ok t517_ok t593_ok
private def t594 : ShortTree := (PL 2 1)
private theorem t594_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T,T] t594 = true := rfl
private def t513 : ShortTree := SN (some h514) t515 t594
private theorem t513_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [T] t513 = true := checkShortTree_node_of h514_ok t515_ok t594_ok
private def t389 : ShortTree := SN none t390 t513
private theorem t389_ok : checkShortTree certSigmaS10Tbl st_2445 3 T [] t389 = true := checkShortTree_node_of rfl t390_ok t513_ok
private theorem st_2445_ok : ∃ st mv, certSigmaS10Tbl.get 2445 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2445) (mv := MF 3 T (LS (SW 2974 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) t389) rfl (checkSigmaMove_freeze_of rfl rfl t389_ok)

private def st_2446 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [T] [])] 3)
private def t596 : ShortTree := (PL 6 0)
private theorem t596_ok : checkShortTree certSigmaS10Tbl st_2446 2 T [F] t596 = true := rfl
private def h598 : HereWit := (DF 6)
private theorem h598_ok : checkHereWit certSigmaS10Tbl st_2446 2 [T] h598 = true := rfl
private def h600 : HereWit := (DF 9)
private theorem h600_ok : checkHereWit certSigmaS10Tbl st_2446 2 [T,F] h600 = true := rfl
private def t601 : ShortTree := (SN (some (DF 5)) PF (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 6),(DL 0),(DL 6)]))) (SL (DF 5)) (SL (DF 6)))) PF) PF)) PF) PF)))
private theorem t601_ok : checkShortTree certSigmaS10Tbl st_2446 2 T [T,F,F] t601 = true := rfl
private def t602 : ShortTree := (PL 5 1)
private theorem t602_ok : checkShortTree certSigmaS10Tbl st_2446 2 T [T,F,T] t602 = true := rfl
private def t599 : ShortTree := SN (some h600) t601 t602
private theorem t599_ok : checkShortTree certSigmaS10Tbl st_2446 2 T [T,F] t599 = true := checkShortTree_node_of h600_ok t601_ok t602_ok
private def t603 : ShortTree := (PL 5 1)
private theorem t603_ok : checkShortTree certSigmaS10Tbl st_2446 2 T [T,T] t603 = true := rfl
private def t597 : ShortTree := SN (some h598) t599 t603
private theorem t597_ok : checkShortTree certSigmaS10Tbl st_2446 2 T [T] t597 = true := checkShortTree_node_of h598_ok t599_ok t603_ok
private def t595 : ShortTree := SN none t596 t597
private theorem t595_ok : checkShortTree certSigmaS10Tbl st_2446 2 T [] t595 = true := checkShortTree_node_of rfl t596_ok t597_ok
private theorem st_2446_ok : ∃ st mv, certSigmaS10Tbl.get 2446 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2446) (mv := MF 2 T (LD (BS 2 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 2 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0)]),(DL 6),(DL 6),(DL 6),(DL 6)])) t595) rfl (checkSigmaMove_freeze_of rfl rfl t595_ok)

private def st_2447 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def t604 : ShortTree := (SN none (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SL (HS (SW 2978 0 1 0 0 [0,6,1,2,7,3,4,5])))) PF) PF))) (PL 6 0))) (PL 6 0)) (PL 6 0))) (PL 6 0)) (PL 6 0))
private theorem t604_ok : checkShortTree certSigmaS10Tbl st_2447 2 T [] t604 = true := rfl
private theorem st_2447_ok : ∃ st mv, certSigmaS10Tbl.get 2447 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2447) (mv := MF 2 T (LS (SW 2977 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t604) rfl (checkSigmaMove_freeze_of rfl rfl t604_ok)

private def st_2448 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 3)
private def h607 : HereWit := (DF 6)
private theorem h607_ok : checkHereWit certSigmaS10Tbl st_2448 2 [F] h607 = true := rfl
private def h609 : HereWit := (DF 5)
private theorem h609_ok : checkHereWit certSigmaS10Tbl st_2448 2 [F,F] h609 = true := rfl
private def t610 : ShortTree := PF
private theorem t610_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [F,F,F] t610 = true := rfl
private def h612 : HereWit := (DF 6)
private theorem h612_ok : checkHereWit certSigmaS10Tbl st_2448 2 [F,F,T] h612 = true := rfl
private def h614 : HereWit := (DF 9)
private theorem h614_ok : checkHereWit certSigmaS10Tbl st_2448 2 [F,F,T,F] h614 = true := rfl
private def t615 : ShortTree := (SN (some (DF 5)) PF (SN (some (HS (SW 2980 0 1 0 0 [0,6,1,2,7,3,4,5]))) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SL (HS (SW 2981 0 1 0 0 [0,6,1,2,7,3,4,5])))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 5)) PF) PF)) PF) PF)))
private theorem t615_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [F,F,T,F,F] t615 = true := rfl
private def t616 : ShortTree := (PL 6 0)
private theorem t616_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [F,F,T,F,T] t616 = true := rfl
private def t613 : ShortTree := SN (some h614) t615 t616
private theorem t613_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [F,F,T,F] t613 = true := checkShortTree_node_of h614_ok t615_ok t616_ok
private def t617 : ShortTree := (PL 6 0)
private theorem t617_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [F,F,T,T] t617 = true := rfl
private def t611 : ShortTree := SN (some h612) t613 t617
private theorem t611_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [F,F,T] t611 = true := checkShortTree_node_of h612_ok t613_ok t617_ok
private def t608 : ShortTree := SN (some h609) t610 t611
private theorem t608_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [F,F] t608 = true := checkShortTree_node_of h609_ok t610_ok t611_ok
private def t618 : ShortTree := (PL 6 0)
private theorem t618_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [F,T] t618 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t618
private theorem t606_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [F] t606 = true := checkShortTree_node_of h607_ok t608_ok t618_ok
private def t619 : ShortTree := (PL 6 0)
private theorem t619_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [T] t619 = true := rfl
private def t605 : ShortTree := SN none t606 t619
private theorem t605_ok : checkShortTree certSigmaS10Tbl st_2448 2 T [] t605 = true := checkShortTree_node_of rfl t606_ok t619_ok
private theorem st_2448_ok : ∃ st mv, certSigmaS10Tbl.get 2448 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2448) (mv := MF 2 T (LS (SW 2979 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t605) rfl (checkSigmaMove_freeze_of rfl rfl t605_ok)

private def st_2449 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [T] [])] 3)
private def lst_2449 : SState := ⟨st_2449.frags, setBit4 st_2449.lmask 2⟩
private def d620_tl : List DesubTree := []
private theorem d620_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 11 d620_tl = true := rfl
private def d621_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d621_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2449 (A0.setS 0 10) 2 F 2 d621_tl = true := rfl
private def d622_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d622_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 10).setP 2 1) 1 T 6 d622_tl = true := rfl
private def d623 : DesubTree := (DL 4)
private theorem d623_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 10).setP 2 1).setS 1 5) d623 = true := rfl
private def d622_l5 : List DesubTree := d623 :: d622_tl
private theorem d622_l5_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 10).setP 2 1) 1 T 5 d622_l5 = true := checkDesubChildren_cons_of d623_ok d622_tl_ok
private def d624 : DesubTree := (DL 4)
private theorem d624_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 10).setP 2 1).setS 1 4) d624 = true := rfl
private def d622_l4 : List DesubTree := d624 :: d622_l5
private theorem d622_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 10).setP 2 1) 1 T 4 d622_l4 = true := checkDesubChildren_cons_of d624_ok d622_l5_ok
private def d625 : DesubTree := (DL 4)
private theorem d625_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 10).setP 2 1).setS 1 3) d625 = true := rfl
private def d622_l3 : List DesubTree := d625 :: d622_l4
private theorem d622_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 10).setP 2 1) 1 T 3 d622_l3 = true := checkDesubChildren_cons_of d625_ok d622_l4_ok
private def d626 : DesubTree := (DL 4)
private theorem d626_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 10).setP 2 1).setS 1 2) d626 = true := rfl
private def d622_l2 : List DesubTree := d626 :: d622_l3
private theorem d622_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 10).setP 2 1) 1 T 2 d622_l2 = true := checkDesubChildren_cons_of d626_ok d622_l3_ok
private def d627 : DesubTree := (DL 4)
private theorem d627_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 10).setP 2 1).setS 1 1) d627 = true := rfl
private def d622_l1 : List DesubTree := d627 :: d622_l2
private theorem d622_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 10).setP 2 1) 1 T 1 d622_l1 = true := checkDesubChildren_cons_of d627_ok d622_l2_ok
private def d628 : DesubTree := (DL 4)
private theorem d628_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 10).setP 2 1).setS 1 0) d628 = true := rfl
private def d622_l0 : List DesubTree := d628 :: d622_l1
private theorem d622_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 10).setP 2 1) 1 T 0 d622_l0 = true := checkDesubChildren_cons_of d628_ok d622_l1_ok
private def d622 : DesubTree := BS 1 d622_l0
private theorem d622_ok : checkDesubTree certSigmaS10Tbl lst_2449 ((A0.setS 0 10).setP 2 1) d622 = true := checkDesubTree_branchS_of rfl d622_l0_ok
private def d621_l1 : List DesubTree := d622 :: d621_tl
private theorem d621_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2449 (A0.setS 0 10) 2 F 1 d621_l1 = true := checkDesubChildren_cons_of d622_ok d621_tl_ok
private def d629 : DesubTree := (DG 3 1)
private theorem d629_ok : checkDesubTree certSigmaS10Tbl lst_2449 ((A0.setS 0 10).setP 2 0) d629 = true := rfl
private def d621_l0 : List DesubTree := d629 :: d621_l1
private theorem d621_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2449 (A0.setS 0 10) 2 F 0 d621_l0 = true := checkDesubChildren_cons_of d629_ok d621_l1_ok
private def d621 : DesubTree := BP 2 d621_l0
private theorem d621_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 10) d621 = true := checkDesubTree_branchP_of rfl d621_l0_ok
private def d620_l10 : List DesubTree := d621 :: d620_tl
private theorem d620_l10_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 10 d620_l10 = true := checkDesubChildren_cons_of d621_ok d620_tl_ok
private def d630 : DesubTree := (DL 0)
private theorem d630_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 9) d630 = true := rfl
private def d620_l9 : List DesubTree := d630 :: d620_l10
private theorem d620_l9_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 9 d620_l9 = true := checkDesubChildren_cons_of d630_ok d620_l10_ok
private def d631_tl : List DesubTree := [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]
private theorem d631_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2449 (A0.setS 0 8) 2 F 2 d631_tl = true := rfl
private def d632_tl : List DesubTree := [(DL 4),(DL 4),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(BP 0 [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]
private theorem d632_tl_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 8).setP 2 1) 1 T 6 d632_tl = true := rfl
private def d633 : DesubTree := (DL 4)
private theorem d633_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 8).setP 2 1).setS 1 5) d633 = true := rfl
private def d632_l5 : List DesubTree := d633 :: d632_tl
private theorem d632_l5_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 8).setP 2 1) 1 T 5 d632_l5 = true := checkDesubChildren_cons_of d633_ok d632_tl_ok
private def d634 : DesubTree := (DL 4)
private theorem d634_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 8).setP 2 1).setS 1 4) d634 = true := rfl
private def d632_l4 : List DesubTree := d634 :: d632_l5
private theorem d632_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 8).setP 2 1) 1 T 4 d632_l4 = true := checkDesubChildren_cons_of d634_ok d632_l5_ok
private def d635 : DesubTree := (DL 4)
private theorem d635_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 8).setP 2 1).setS 1 3) d635 = true := rfl
private def d632_l3 : List DesubTree := d635 :: d632_l4
private theorem d632_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 8).setP 2 1) 1 T 3 d632_l3 = true := checkDesubChildren_cons_of d635_ok d632_l4_ok
private def d636 : DesubTree := (DL 4)
private theorem d636_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 8).setP 2 1).setS 1 2) d636 = true := rfl
private def d632_l2 : List DesubTree := d636 :: d632_l3
private theorem d632_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 8).setP 2 1) 1 T 2 d632_l2 = true := checkDesubChildren_cons_of d636_ok d632_l3_ok
private def d637 : DesubTree := (DL 4)
private theorem d637_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 8).setP 2 1).setS 1 1) d637 = true := rfl
private def d632_l1 : List DesubTree := d637 :: d632_l2
private theorem d632_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 8).setP 2 1) 1 T 1 d632_l1 = true := checkDesubChildren_cons_of d637_ok d632_l2_ok
private def d638 : DesubTree := (DL 4)
private theorem d638_ok : checkDesubTree certSigmaS10Tbl lst_2449 (((A0.setS 0 8).setP 2 1).setS 1 0) d638 = true := rfl
private def d632_l0 : List DesubTree := d638 :: d632_l1
private theorem d632_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2449 ((A0.setS 0 8).setP 2 1) 1 T 0 d632_l0 = true := checkDesubChildren_cons_of d638_ok d632_l1_ok
private def d632 : DesubTree := BS 1 d632_l0
private theorem d632_ok : checkDesubTree certSigmaS10Tbl lst_2449 ((A0.setS 0 8).setP 2 1) d632 = true := checkDesubTree_branchS_of rfl d632_l0_ok
private def d631_l1 : List DesubTree := d632 :: d631_tl
private theorem d631_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2449 (A0.setS 0 8) 2 F 1 d631_l1 = true := checkDesubChildren_cons_of d632_ok d631_tl_ok
private def d639 : DesubTree := (DG 3 1)
private theorem d639_ok : checkDesubTree certSigmaS10Tbl lst_2449 ((A0.setS 0 8).setP 2 0) d639 = true := rfl
private def d631_l0 : List DesubTree := d639 :: d631_l1
private theorem d631_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2449 (A0.setS 0 8) 2 F 0 d631_l0 = true := checkDesubChildren_cons_of d639_ok d631_l1_ok
private def d631 : DesubTree := BP 2 d631_l0
private theorem d631_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 8) d631 = true := checkDesubTree_branchP_of rfl d631_l0_ok
private def d620_l8 : List DesubTree := d631 :: d620_l9
private theorem d620_l8_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 8 d620_l8 = true := checkDesubChildren_cons_of d631_ok d620_l9_ok
private def d640 : DesubTree := (DL 0)
private theorem d640_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 7) d640 = true := rfl
private def d620_l7 : List DesubTree := d640 :: d620_l8
private theorem d620_l7_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 7 d620_l7 = true := checkDesubChildren_cons_of d640_ok d620_l8_ok
private def d641 : DesubTree := (DL 0)
private theorem d641_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 6) d641 = true := rfl
private def d620_l6 : List DesubTree := d641 :: d620_l7
private theorem d620_l6_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 6 d620_l6 = true := checkDesubChildren_cons_of d641_ok d620_l7_ok
private def d642 : DesubTree := (DL 0)
private theorem d642_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 5) d642 = true := rfl
private def d620_l5 : List DesubTree := d642 :: d620_l6
private theorem d620_l5_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 5 d620_l5 = true := checkDesubChildren_cons_of d642_ok d620_l6_ok
private def d643 : DesubTree := (DL 0)
private theorem d643_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 4) d643 = true := rfl
private def d620_l4 : List DesubTree := d643 :: d620_l5
private theorem d620_l4_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 4 d620_l4 = true := checkDesubChildren_cons_of d643_ok d620_l5_ok
private def d644 : DesubTree := (DL 0)
private theorem d644_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 3) d644 = true := rfl
private def d620_l3 : List DesubTree := d644 :: d620_l4
private theorem d620_l3_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 3 d620_l3 = true := checkDesubChildren_cons_of d644_ok d620_l4_ok
private def d645 : DesubTree := (DL 0)
private theorem d645_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 2) d645 = true := rfl
private def d620_l2 : List DesubTree := d645 :: d620_l3
private theorem d620_l2_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 2 d620_l2 = true := checkDesubChildren_cons_of d645_ok d620_l3_ok
private def d646 : DesubTree := (DL 0)
private theorem d646_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 1) d646 = true := rfl
private def d620_l1 : List DesubTree := d646 :: d620_l2
private theorem d620_l1_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 1 d620_l1 = true := checkDesubChildren_cons_of d646_ok d620_l2_ok
private def d647 : DesubTree := (DL 0)
private theorem d647_ok : checkDesubTree certSigmaS10Tbl lst_2449 (A0.setS 0 0) d647 = true := rfl
private def d620_l0 : List DesubTree := d647 :: d620_l1
private theorem d620_l0_ok : checkDesubChildren certSigmaS10Tbl lst_2449 A0 0 T 0 d620_l0 = true := checkDesubChildren_cons_of d647_ok d620_l1_ok
private def d620 : DesubTree := BS 0 d620_l0
private theorem d620_ok : checkDesubTree certSigmaS10Tbl lst_2449 A0 d620 = true := checkDesubTree_branchS_of rfl d620_l0_ok
private def t649 : ShortTree := (PL 9 1)
private theorem t649_ok : checkShortTree certSigmaS10Tbl st_2449 2 T [F] t649 = true := rfl
private def h651 : HereWit := (DF 9)
private theorem h651_ok : checkHereWit certSigmaS10Tbl st_2449 2 [T] h651 = true := rfl
private def h653 : HereWit := (DF 9)
private theorem h653_ok : checkHereWit certSigmaS10Tbl st_2449 2 [T,F] h653 = true := rfl
private def t654 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 9)) (PL 9 1) (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7)]))) (SL (DF 3)) (SL (DF 9)))) PF) PF)) PF) PF)))
private theorem t654_ok : checkShortTree certSigmaS10Tbl st_2449 2 T [T,F,F] t654 = true := rfl
private def t655 : ShortTree := (PL 3 1)
private theorem t655_ok : checkShortTree certSigmaS10Tbl st_2449 2 T [T,F,T] t655 = true := rfl
private def t652 : ShortTree := SN (some h653) t654 t655
private theorem t652_ok : checkShortTree certSigmaS10Tbl st_2449 2 T [T,F] t652 = true := checkShortTree_node_of h653_ok t654_ok t655_ok
private def t656 : ShortTree := (PL 3 1)
private theorem t656_ok : checkShortTree certSigmaS10Tbl st_2449 2 T [T,T] t656 = true := rfl
private def t650 : ShortTree := SN (some h651) t652 t656
private theorem t650_ok : checkShortTree certSigmaS10Tbl st_2449 2 T [T] t650 = true := checkShortTree_node_of h651_ok t652_ok t656_ok
private def t648 : ShortTree := SN none t649 t650
private theorem t648_ok : checkShortTree certSigmaS10Tbl st_2449 2 T [] t648 = true := checkShortTree_node_of rfl t649_ok t650_ok
private theorem st_2449_ok : ∃ st mv, certSigmaS10Tbl.get 2449 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2449) (mv := MF 2 T (LD d620) t648) rfl (checkSigmaMove_freeze_of rfl d620_ok t648_ok)

private def st_2450 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def h659 : HereWit := (DF 9)
private theorem h659_ok : checkHereWit certSigmaS10Tbl st_2450 2 [F] h659 = true := rfl
private def h661 : HereWit := (DF 3)
private theorem h661_ok : checkHereWit certSigmaS10Tbl st_2450 2 [F,F] h661 = true := rfl
private def t662 : ShortTree := PF
private theorem t662_ok : checkShortTree certSigmaS10Tbl st_2450 2 T [F,F,F] t662 = true := rfl
private def h664 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
private theorem h664_ok : checkHereWit certSigmaS10Tbl st_2450 2 [F,F,T] h664 = true := rfl
private def t665 : ShortTree := (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (HS (SW 2983 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HS (SW 2962 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF))) (PL 9 1))) (PL 9 1))
private theorem t665_ok : checkShortTree certSigmaS10Tbl st_2450 2 T [F,F,T,F] t665 = true := rfl
private def t666 : ShortTree := (PL 9 1)
private theorem t666_ok : checkShortTree certSigmaS10Tbl st_2450 2 T [F,F,T,T] t666 = true := rfl
private def t663 : ShortTree := SN (some h664) t665 t666
private theorem t663_ok : checkShortTree certSigmaS10Tbl st_2450 2 T [F,F,T] t663 = true := checkShortTree_node_of h664_ok t665_ok t666_ok
private def t660 : ShortTree := SN (some h661) t662 t663
private theorem t660_ok : checkShortTree certSigmaS10Tbl st_2450 2 T [F,F] t660 = true := checkShortTree_node_of h661_ok t662_ok t663_ok
private def t667 : ShortTree := (PL 9 1)
private theorem t667_ok : checkShortTree certSigmaS10Tbl st_2450 2 T [F,T] t667 = true := rfl
private def t658 : ShortTree := SN (some h659) t660 t667
private theorem t658_ok : checkShortTree certSigmaS10Tbl st_2450 2 T [F] t658 = true := checkShortTree_node_of h659_ok t660_ok t667_ok
private def t668 : ShortTree := (PL 9 1)
private theorem t668_ok : checkShortTree certSigmaS10Tbl st_2450 2 T [T] t668 = true := rfl
private def t657 : ShortTree := SN none t658 t668
private theorem t657_ok : checkShortTree certSigmaS10Tbl st_2450 2 T [] t657 = true := checkShortTree_node_of rfl t658_ok t668_ok
private theorem st_2450_ok : ∃ st mv, certSigmaS10Tbl.get 2450 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2450) (mv := MF 2 T (LS (SW 2982 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t657) rfl (checkSigmaMove_freeze_of rfl rfl t657_ok)

private def st_2451 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t669 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (HS (SW 2985 0 0 0 0 [0,4,1,2,3]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (HS (SW 2964 0 0 0 0 [0,4,1,2,3])))) PF) PF))) (PL 7 1))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t669_ok : checkShortTree certSigmaS10Tbl st_2451 1 T [] t669 = true := rfl
private theorem st_2451_ok : ∃ st mv, certSigmaS10Tbl.get 2451 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2451) (mv := MF 1 T (LS (SW 2984 1 0 0 0 [4,6,7,5,0,3,1,2])) t669) rfl (checkSigmaMove_freeze_of rfl rfl t669_ok)

private def st_2452 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 3)
private def h672 : HereWit := (DF 9)
private theorem h672_ok : checkHereWit certSigmaS10Tbl st_2452 2 [F] h672 = true := rfl
private def h674 : HereWit := (DF 3)
private theorem h674_ok : checkHereWit certSigmaS10Tbl st_2452 2 [F,F] h674 = true := rfl
private def t675 : ShortTree := PF
private theorem t675_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [F,F,F] t675 = true := rfl
private def h677 : HereWit := (HD (BP 0 [(DR 0),(DR 7),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h677_ok : checkHereWit certSigmaS10Tbl st_2452 2 [F,F,T] h677 = true := rfl
private def h679 : HereWit := (DF 9)
private theorem h679_ok : checkHereWit certSigmaS10Tbl st_2452 2 [F,F,T,F] h679 = true := rfl
private def t680 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2968 0 1 0 0 [0,7,1,3,2,4,8,5,6]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SL (HS (SW 2969 0 1 0 0 [0,7,1,3,2,4,8,5,6])))) PF) PF))) (SN (some (DF 9)) (SN (some (DF 9)) (SN (some (DF 3)) PF (SN (some (DF 9)) (SN (some (DF 9)) (SL (DF 3)) PF) PF)) PF) PF)))
private theorem t680_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [F,F,T,F,F] t680 = true := rfl
private def t681 : ShortTree := (PL 9 1)
private theorem t681_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [F,F,T,F,T] t681 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t681
private theorem t678_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [F,F,T,F] t678 = true := checkShortTree_node_of h679_ok t680_ok t681_ok
private def t682 : ShortTree := (PL 9 1)
private theorem t682_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [F,F,T,T] t682 = true := rfl
private def t676 : ShortTree := SN (some h677) t678 t682
private theorem t676_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [F,F,T] t676 = true := checkShortTree_node_of h677_ok t678_ok t682_ok
private def t673 : ShortTree := SN (some h674) t675 t676
private theorem t673_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [F,F] t673 = true := checkShortTree_node_of h674_ok t675_ok t676_ok
private def t683 : ShortTree := (PL 9 1)
private theorem t683_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [F,T] t683 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t683
private theorem t671_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [F] t671 = true := checkShortTree_node_of h672_ok t673_ok t683_ok
private def t684 : ShortTree := (PL 9 1)
private theorem t684_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [T] t684 = true := rfl
private def t670 : ShortTree := SN none t671 t684
private theorem t670_ok : checkShortTree certSigmaS10Tbl st_2452 2 T [] t670 = true := checkShortTree_node_of rfl t671_ok t684_ok
private theorem st_2452_ok : ∃ st mv, certSigmaS10Tbl.get 2452 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2452) (mv := MF 2 T (LS (SW 2986 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) t670) rfl (checkSigmaMove_freeze_of rfl rfl t670_ok)

private def st_2453 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t685 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2971 0 0 0 0 [0,4,1,2,3])))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t685_ok : checkShortTree certSigmaS10Tbl st_2453 1 T [] t685 = true := rfl
private theorem st_2453_ok : ∃ st mv, certSigmaS10Tbl.get 2453 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2453) (mv := MF 1 T (LS (SW 2987 0 1 0 0 [0,1,2,3,4,5,6,7])) t685) rfl (checkSigmaMove_freeze_of rfl rfl t685_ok)

private def st_2454 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def t687 : ShortTree := (PL 7 0)
private theorem t687_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [F] t687 = true := rfl
private def h689 : HereWit := (DF 7)
private theorem h689_ok : checkHereWit certSigmaS10Tbl st_2454 2 [T] h689 = true := rfl
private def t690 : ShortTree := (PL 7 0)
private theorem t690_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [T,F] t690 = true := rfl
private def h692 : HereWit := (DF 6)
private theorem h692_ok : checkHereWit certSigmaS10Tbl st_2454 2 [T,T] h692 = true := rfl
private def h694 : HereWit := (DF 6)
private theorem h694_ok : checkHereWit certSigmaS10Tbl st_2454 2 [T,T,F] h694 = true := rfl
private def h696 : HereWit := (DF 2)
private theorem h696_ok : checkHereWit certSigmaS10Tbl st_2454 2 [T,T,F,F] h696 = true := rfl
private def t697 : ShortTree := PF
private theorem t697_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [T,T,F,F,F] t697 = true := rfl
private def t698 : ShortTree := (SN (some (HS (SW 2989 0 1 0 0 [7,0,2,1,8,3,4,6,5]))) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 6)))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (DF 7))) PF) PF)) PF) PF))
private theorem t698_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [T,T,F,F,T] t698 = true := rfl
private def t695 : ShortTree := SN (some h696) t697 t698
private theorem t695_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [T,T,F,F] t695 = true := checkShortTree_node_of h696_ok t697_ok t698_ok
private def t699 : ShortTree := PF
private theorem t699_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [T,T,F,T] t699 = true := rfl
private def t693 : ShortTree := SN (some h694) t695 t699
private theorem t693_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [T,T,F] t693 = true := checkShortTree_node_of h694_ok t695_ok t699_ok
private def t700 : ShortTree := PF
private theorem t700_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [T,T,T] t700 = true := rfl
private def t691 : ShortTree := SN (some h692) t693 t700
private theorem t691_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [T,T] t691 = true := checkShortTree_node_of h692_ok t693_ok t700_ok
private def t688 : ShortTree := SN (some h689) t690 t691
private theorem t688_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [T] t688 = true := checkShortTree_node_of h689_ok t690_ok t691_ok
private def t686 : ShortTree := SN none t687 t688
private theorem t686_ok : checkShortTree certSigmaS10Tbl st_2454 2 T [] t686 = true := checkShortTree_node_of rfl t687_ok t688_ok
private theorem st_2454_ok : ∃ st mv, certSigmaS10Tbl.get 2454 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2454) (mv := MF 2 T (LS (SW 2988 0 2 1 0 [0,1,2,7,8,9,3,4,6,5])) t686) rfl (checkSigmaMove_freeze_of rfl rfl t686_ok)

private def st_2455 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t701 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (HS (SW 2991 0 0 0 0 [4,0,1,3,2]))) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t701_ok : checkShortTree certSigmaS10Tbl st_2455 1 T [] t701 = true := rfl
private theorem st_2455_ok : ∃ st mv, certSigmaS10Tbl.get 2455 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2455) (mv := MF 1 T (LS (SW 2990 0 1 0 0 [0,1,2,3,4,5,6,7])) t701) rfl (checkSigmaMove_freeze_of rfl rfl t701_ok)

private def st_2456 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t702 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SL (HS (SW 2973 0 0 0 0 [0,1,4,2,3])))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t702_ok : checkShortTree certSigmaS10Tbl st_2456 1 T [] t702 = true := rfl
private theorem st_2456_ok : ∃ st mv, certSigmaS10Tbl.get 2456 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2456) (mv := MF 1 T (LS (SW 2992 0 1 0 0 [0,1,2,3,4,5,6,7])) t702) rfl (checkSigmaMove_freeze_of rfl rfl t702_ok)

private def st_2457 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def t704 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 7)) (SN (some (DF 6)) (PR 6 2) (PR 2 2)) PF))) PF) (PR 6 2)))
private theorem t704_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [F] t704 = true := rfl
private def h706 : HereWit := (DF 7)
private theorem h706_ok : checkHereWit certSigmaS10Tbl st_2457 2 [T] h706 = true := rfl
private def h708 : HereWit := (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h708_ok : checkHereWit certSigmaS10Tbl st_2457 2 [F,T] h708 = true := rfl
private def h710 : HereWit := (DF 2)
private theorem h710_ok : checkHereWit certSigmaS10Tbl st_2457 2 [F,F,T] h710 = true := rfl
private def t711 : ShortTree := PF
private theorem t711_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [F,F,F,T] t711 = true := rfl
private def h713 : HereWit := (DF 7)
private theorem h713_ok : checkHereWit certSigmaS10Tbl st_2457 2 [T,F,F,T] h713 = true := rfl
private def t714 : ShortTree := (SN (some (DF 7)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 2)) PF (SN (some (DF 6)) (PR 6 2) (SL (HS (SW 2989 0 1 0 0 [0,7,1,2,3,8,4,5,6]))))) PF) PF))) PF)
private theorem t714_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [F,T,F,F,T] t714 = true := rfl
private def t715 : ShortTree := (SN (some (DF 7)) (SN (some (DF 6)) (PR 6 2) (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 2)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t715_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [T,T,F,F,T] t715 = true := rfl
private def t712 : ShortTree := SN (some h713) t714 t715
private theorem t712_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [T,F,F,T] t712 = true := checkShortTree_node_of h713_ok t714_ok t715_ok
private def t709 : ShortTree := SN (some h710) t711 t712
private theorem t709_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [F,F,T] t709 = true := checkShortTree_node_of h710_ok t711_ok t712_ok
private def t716 : ShortTree := (PR 2 2)
private theorem t716_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [T,F,T] t716 = true := rfl
private def t707 : ShortTree := SN (some h708) t709 t716
private theorem t707_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [F,T] t707 = true := checkShortTree_node_of h708_ok t709_ok t716_ok
private def t717 : ShortTree := (PR 6 2)
private theorem t717_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [T,T] t717 = true := rfl
private def t705 : ShortTree := SN (some h706) t707 t717
private theorem t705_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [T] t705 = true := checkShortTree_node_of h706_ok t707_ok t717_ok
private def t703 : ShortTree := SN none t704 t705
private theorem t703_ok : checkShortTree certSigmaS10Tbl st_2457 2 F [] t703 = true := checkShortTree_node_of rfl t704_ok t705_ok
private theorem st_2457_ok : ∃ st mv, certSigmaS10Tbl.get 2457 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2457) (mv := MF 2 F (LS (SW 2993 0 2 1 0 [0,1,2,7,8,9,3,4,6,5])) t703) rfl (checkSigmaMove_freeze_of rfl rfl t703_ok)

private def sl1 : List SigmaMove := [
  (MF 1 T (LS (SW 2994 0 1 0 0 [0,1,2,3,4,5,6,7])) (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (DF 7))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS10Tbl 2458 sl1 = true := rfl

private def st_2459 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t718 : ShortTree := (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SL (HS (SW 2991 0 0 0 0 [0,4,1,2,3])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t718_ok : checkShortTree certSigmaS10Tbl st_2459 1 T [] t718 = true := rfl
private theorem st_2459_ok : ∃ st mv, certSigmaS10Tbl.get 2459 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2459) (mv := MF 1 T (LS (SW 2995 0 1 0 0 [0,1,2,3,4,5,6,7])) t718) rfl (checkSigmaMove_freeze_of rfl rfl t718_ok)

private def st_2460 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t719 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (HS (SW 2997 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (HS (SW 2966 0 0 0 0 [0,1,4,2,3])))) PF) PF))) (PL 7 1))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t719_ok : checkShortTree certSigmaS10Tbl st_2460 1 T [] t719 = true := rfl
private theorem st_2460_ok : ∃ st mv, certSigmaS10Tbl.get 2460 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2460) (mv := MF 1 T (LS (SW 2996 0 1 0 0 [0,1,2,3,4,5,6,7])) t719) rfl (checkSigmaMove_freeze_of rfl rfl t719_ok)

private def st_2461 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[T],[F]] [F] [])] 7)
private def h722 : HereWit := (DF 4)
private theorem h722_ok : checkHereWit certSigmaS10Tbl st_2461 3 [F] h722 = true := rfl
private def t723 : ShortTree := (PR 4 2)
private theorem t723_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,F] t723 = true := rfl
private def h725 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h725_ok : checkHereWit certSigmaS10Tbl st_2461 3 [T,F] h725 = true := rfl
private def h727 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h727_ok : checkHereWit certSigmaS10Tbl st_2461 3 [F,T,F] h727 = true := rfl
private def t728 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) (PR 2 2) (PR 4 2)) PF)))
private theorem t728_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,F,T,F] t728 = true := rfl
private def t729 : ShortTree := PF
private theorem t729_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,F,T,F] t729 = true := rfl
private def t726 : ShortTree := SN (some h727) t728 t729
private theorem t726_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,T,F] t726 = true := checkShortTree_node_of h727_ok t728_ok t729_ok
private def t730 : ShortTree := (PR 2 2)
private theorem t730_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,T,F] t730 = true := rfl
private def t724 : ShortTree := SN (some h725) t726 t730
private theorem t724_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,F] t724 = true := checkShortTree_node_of h725_ok t726_ok t730_ok
private def t721 : ShortTree := SN (some h722) t723 t724
private theorem t721_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F] t721 = true := checkShortTree_node_of h722_ok t723_ok t724_ok
private def h732 : HereWit := (HS (SW 3659 1 2 0 0 [8,4,3,9,6,5,7,0,1,2]))
private theorem h732_ok : checkHereWit certSigmaS10Tbl st_2461 3 [T] h732 = true := rfl
private def h734 : HereWit := (HD (BS 0 [(DL 7),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h734_ok : checkHereWit certSigmaS10Tbl st_2461 3 [F,T] h734 = true := rfl
private def h736 : HereWit := (DF 2)
private theorem h736_ok : checkHereWit certSigmaS10Tbl st_2461 3 [F,F,T] h736 = true := rfl
private def t737 : ShortTree := PF
private theorem t737_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,F,F,T] t737 = true := rfl
private def h739 : HereWit := (HD (BS 0 [(DL 7),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h739_ok : checkHereWit certSigmaS10Tbl st_2461 3 [T,F,F,T] h739 = true := rfl
private def h741 : HereWit := (HD (BS 0 [(DL 7),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h741_ok : checkHereWit certSigmaS10Tbl st_2461 3 [F,T,F,F,T] h741 = true := rfl
private def h743 : HereWit := (DF 2)
private theorem h743_ok : checkHereWit certSigmaS10Tbl st_2461 3 [F,F,T,F,F,T] h743 = true := rfl
private def t744 : ShortTree := PF
private theorem t744_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,F,F,T,F,F,T] t744 = true := rfl
private def h746 : HereWit := (DF 2)
private theorem h746_ok : checkHereWit certSigmaS10Tbl st_2461 3 [T,F,F,T,F,F,T] h746 = true := rfl
private def t747 : ShortTree := PF
private theorem t747_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,T,F,F,T,F,F,T] t747 = true := rfl
private def h749 : HereWit := (HD (BS 0 [(DL 7),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h749_ok : checkHereWit certSigmaS10Tbl st_2461 3 [T,T,F,F,T,F,F,T] h749 = true := rfl
private def t750 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HS (SW 2999 1 2 0 0 [8,4,3,9,6,5,7,0,1,2]))))) PF)
private theorem t750_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,T,T,F,F,T,F,F,T] t750 = true := rfl
private def t751 : ShortTree := PF
private theorem t751_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,T,T,F,F,T,F,F,T] t751 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t751
private theorem t748_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,T,F,F,T,F,F,T] t748 = true := checkShortTree_node_of h749_ok t750_ok t751_ok
private def t745 : ShortTree := SN (some h746) t747 t748
private theorem t745_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,F,F,T,F,F,T] t745 = true := checkShortTree_node_of h746_ok t747_ok t748_ok
private def t742 : ShortTree := SN (some h743) t744 t745
private theorem t742_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,F,T,F,F,T] t742 = true := checkShortTree_node_of h743_ok t744_ok t745_ok
private def t752 : ShortTree := PF
private theorem t752_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,F,T,F,F,T] t752 = true := rfl
private def t740 : ShortTree := SN (some h741) t742 t752
private theorem t740_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,T,F,F,T] t740 = true := checkShortTree_node_of h741_ok t742_ok t752_ok
private def h754 : HereWit := (HS (SW 3000 1 2 0 0 [8,4,3,9,6,5,7,0,1,2]))
private theorem h754_ok : checkHereWit certSigmaS10Tbl st_2461 3 [T,T,F,F,T] h754 = true := rfl
private def h756 : HereWit := (DF 2)
private theorem h756_ok : checkHereWit certSigmaS10Tbl st_2461 3 [F,T,T,F,F,T] h756 = true := rfl
private def t757 : ShortTree := (PR 2 2)
private theorem t757_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,F,T,T,F,F,T] t757 = true := rfl
private def h759 : HereWit := (HD (BS 0 [(DL 7),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h759_ok : checkHereWit certSigmaS10Tbl st_2461 3 [T,F,T,T,F,F,T] h759 = true := rfl
private def h761 : HereWit := (HD (BS 0 [(DL 7),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h761_ok : checkHereWit certSigmaS10Tbl st_2461 3 [F,T,F,T,T,F,F,T] h761 = true := rfl
private def h763 : HereWit := (DF 2)
private theorem h763_ok : checkHereWit certSigmaS10Tbl st_2461 3 [F,F,T,F,T,T,F,F,T] h763 = true := rfl
private def t764 : ShortTree := PF
private theorem t764_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,F,F,T,F,T,T,F,F,T] t764 = true := rfl
private def h766 : HereWit := (HD (BS 0 [(DL 7),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h766_ok : checkHereWit certSigmaS10Tbl st_2461 3 [T,F,F,T,F,T,T,F,F,T] h766 = true := rfl
private def t767 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(BP 2 [(DG 1 1),(DG 1 1),(DG 1 1),(DR 9),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SL (DF 2)) PF)
private theorem t767_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,T,F,F,T,F,T,T,F,F,T] t767 = true := rfl
private def t768 : ShortTree := (PR 4 2)
private theorem t768_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,T,F,F,T,F,T,T,F,F,T] t768 = true := rfl
private def t765 : ShortTree := SN (some h766) t767 t768
private theorem t765_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,F,F,T,F,T,T,F,F,T] t765 = true := checkShortTree_node_of h766_ok t767_ok t768_ok
private def t762 : ShortTree := SN (some h763) t764 t765
private theorem t762_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,F,T,F,T,T,F,F,T] t762 = true := checkShortTree_node_of h763_ok t764_ok t765_ok
private def t769 : ShortTree := PF
private theorem t769_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,F,T,F,T,T,F,F,T] t769 = true := rfl
private def t760 : ShortTree := SN (some h761) t762 t769
private theorem t760_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,T,F,T,T,F,F,T] t760 = true := checkShortTree_node_of h761_ok t762_ok t769_ok
private def t770 : ShortTree := PF
private theorem t770_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,T,F,T,T,F,F,T] t770 = true := rfl
private def t758 : ShortTree := SN (some h759) t760 t770
private theorem t758_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,F,T,T,F,F,T] t758 = true := checkShortTree_node_of h759_ok t760_ok t770_ok
private def t755 : ShortTree := SN (some h756) t757 t758
private theorem t755_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,T,T,F,F,T] t755 = true := checkShortTree_node_of h756_ok t757_ok t758_ok
private def t771 : ShortTree := PF
private theorem t771_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,T,T,F,F,T] t771 = true := rfl
private def t753 : ShortTree := SN (some h754) t755 t771
private theorem t753_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,T,F,F,T] t753 = true := checkShortTree_node_of h754_ok t755_ok t771_ok
private def t738 : ShortTree := SN (some h739) t740 t753
private theorem t738_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,F,F,T] t738 = true := checkShortTree_node_of h739_ok t740_ok t753_ok
private def t735 : ShortTree := SN (some h736) t737 t738
private theorem t735_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,F,T] t735 = true := checkShortTree_node_of h736_ok t737_ok t738_ok
private def t772 : ShortTree := (PR 4 2)
private theorem t772_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,F,T] t772 = true := rfl
private def t733 : ShortTree := SN (some h734) t735 t772
private theorem t733_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [F,T] t733 = true := checkShortTree_node_of h734_ok t735_ok t772_ok
private def t773 : ShortTree := (PR 2 2)
private theorem t773_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T,T] t773 = true := rfl
private def t731 : ShortTree := SN (some h732) t733 t773
private theorem t731_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [T] t731 = true := checkShortTree_node_of h732_ok t733_ok t773_ok
private def t720 : ShortTree := SN none t721 t731
private theorem t720_ok : checkShortTree certSigmaS10Tbl st_2461 3 F [] t720 = true := checkShortTree_node_of rfl t721_ok t731_ok
private theorem st_2461_ok : ∃ st mv, certSigmaS10Tbl.get 2461 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2461) (mv := MF 3 F (LS (SW 2998 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) t720) rfl (checkSigmaMove_freeze_of rfl rfl t720_ok)

private def st_2462 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t774 : ShortTree := (SN none (PR 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 9 1) (SN (some (HS (SW 3002 0 1 0 0 [6,0,1,2,7,3,5,4]))) (SN (some (DF 5)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 5)) PF) (PR 6 0))) PF) PF)) PF))) (PR 6 0)) (PR 5 2)))
private theorem t774_ok : checkShortTree certSigmaS10Tbl st_2462 2 F [] t774 = true := rfl
private theorem st_2462_ok : ∃ st mv, certSigmaS10Tbl.get 2462 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2462) (mv := MF 2 F (LS (SW 3001 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t774) rfl (checkSigmaMove_freeze_of rfl rfl t774_ok)

private def st_2463 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F]] [F] [])] 3)
private def t776 : ShortTree := (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 5)) (PR 5 2) (PR 6 0)) PF))) PF) (PR 5 2)))
private theorem t776_ok : checkShortTree certSigmaS10Tbl st_2463 2 F [F] t776 = true := rfl
private def t777 : ShortTree := (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 2) (SL (HS (SW 3004 0 1 0 0 [0,6,1,2,7,3,4,5]))))) PF) PF))) PF) (PR 9 1))) (PR 6 0)) (PR 5 2))
private theorem t777_ok : checkShortTree certSigmaS10Tbl st_2463 2 F [T] t777 = true := rfl
private def t775 : ShortTree := SN none t776 t777
private theorem t775_ok : checkShortTree certSigmaS10Tbl st_2463 2 F [] t775 = true := checkShortTree_node_of rfl t776_ok t777_ok
private theorem st_2463_ok : ∃ st mv, certSigmaS10Tbl.get 2463 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2463) (mv := MF 2 F (LS (SW 3003 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) t775) rfl (checkSigmaMove_freeze_of rfl rfl t775_ok)

private def st_2464 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def t779 : ShortTree := (PL 7 0)
private theorem t779_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [F] t779 = true := rfl
private def h781 : HereWit := (DF 7)
private theorem h781_ok : checkHereWit certSigmaS10Tbl st_2464 2 [T] h781 = true := rfl
private def t782 : ShortTree := (PL 7 0)
private theorem t782_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T,F] t782 = true := rfl
private def h784 : HereWit := (DF 6)
private theorem h784_ok : checkHereWit certSigmaS10Tbl st_2464 2 [T,T] h784 = true := rfl
private def h786 : HereWit := (DF 6)
private theorem h786_ok : checkHereWit certSigmaS10Tbl st_2464 2 [T,T,F] h786 = true := rfl
private def h788 : HereWit := (DF 3)
private theorem h788_ok : checkHereWit certSigmaS10Tbl st_2464 2 [T,T,F,F] h788 = true := rfl
private def t789 : ShortTree := PF
private theorem t789_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T,T,F,F,F] t789 = true := rfl
private def h791 : HereWit := (HS (SW 3006 0 1 0 0 [7,0,3,1,2,8,4,6,5]))
private theorem h791_ok : checkHereWit certSigmaS10Tbl st_2464 2 [T,T,F,F,T] h791 = true := rfl
private def t792 : ShortTree := (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 6)))) PF) PF)))
private theorem t792_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T,T,F,F,T,F] t792 = true := rfl
private def t793 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (HS (SW 3007 0 1 0 0 [7,0,3,1,2,8,4,6,5])))) PF) PF)) PF) PF)
private theorem t793_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T,T,F,F,T,T] t793 = true := rfl
private def t790 : ShortTree := SN (some h791) t792 t793
private theorem t790_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T,T,F,F,T] t790 = true := checkShortTree_node_of h791_ok t792_ok t793_ok
private def t787 : ShortTree := SN (some h788) t789 t790
private theorem t787_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T,T,F,F] t787 = true := checkShortTree_node_of h788_ok t789_ok t790_ok
private def t794 : ShortTree := PF
private theorem t794_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T,T,F,T] t794 = true := rfl
private def t785 : ShortTree := SN (some h786) t787 t794
private theorem t785_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T,T,F] t785 = true := checkShortTree_node_of h786_ok t787_ok t794_ok
private def t795 : ShortTree := PF
private theorem t795_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T,T,T] t795 = true := rfl
private def t783 : ShortTree := SN (some h784) t785 t795
private theorem t783_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T,T] t783 = true := checkShortTree_node_of h784_ok t785_ok t795_ok
private def t780 : ShortTree := SN (some h781) t782 t783
private theorem t780_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [T] t780 = true := checkShortTree_node_of h781_ok t782_ok t783_ok
private def t778 : ShortTree := SN none t779 t780
private theorem t778_ok : checkShortTree certSigmaS10Tbl st_2464 2 T [] t778 = true := checkShortTree_node_of rfl t779_ok t780_ok
private theorem st_2464_ok : ∃ st mv, certSigmaS10Tbl.get 2464 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2464) (mv := MF 2 T (LS (SW 3005 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) t778) rfl (checkSigmaMove_freeze_of rfl rfl t778_ok)

private def st_2465 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] [])] 1)
private def t796 : ShortTree := (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3009 0 0 0 0 [0,4,1,3,2])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t796_ok : checkShortTree certSigmaS10Tbl st_2465 1 T [] t796 = true := rfl
private theorem st_2465_ok : ∃ st mv, certSigmaS10Tbl.get 2465 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2465) (mv := MF 1 T (LS (SW 3008 1 0 0 0 [4,5,7,6,0,1,3,2])) t796) rfl (checkSigmaMove_freeze_of rfl rfl t796_ok)

private def st_2466 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t797 : ShortTree := (SN none (PL 6 0) (SN (some (DF 6)) (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (HS (SW 3011 0 1 0 0 [6,0,2,1,7,3,4,5]))) (PL 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (HS (SW 3012 0 1 0 0 [6,0,2,1,7,3,4,5])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t797_ok : checkShortTree certSigmaS10Tbl st_2466 2 T [] t797 = true := rfl
private theorem st_2466_ok : ∃ st mv, certSigmaS10Tbl.get 2466 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2466) (mv := MF 2 T (LS (SW 3010 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) t797) rfl (checkSigmaMove_freeze_of rfl rfl t797_ok)

private def st_2467 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t798 : ShortTree := (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (HS (SW 3014 0 0 0 0 [0,4,1,2,3])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t798_ok : checkShortTree certSigmaS10Tbl st_2467 1 T [] t798 = true := rfl
private theorem st_2467_ok : ∃ st mv, certSigmaS10Tbl.get 2467 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2467) (mv := MF 1 T (LS (SW 3013 1 0 0 0 [4,5,7,8,6,0,1,2,3])) t798) rfl (checkSigmaMove_freeze_of rfl rfl t798_ok)

private def sl2 : List SigmaMove := [
  (MF 1 F (LS (SW 3015 1 0 0 0 [4,5,7,8,6,0,1,2,3])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 7 1) (SN (some (HS (SW 3016 0 0 0 0 [4,0,1,2,3]))) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 5 0) (PR 4 0))) PF) PF)) PF))) (PR 4 0)) (PR 4 0))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS10Tbl 2468 sl2 = true := rfl

private def st_2469 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t800 : ShortTree := (PL 9 1)
private theorem t800_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [F] t800 = true := rfl
private def h802 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
private theorem h802_ok : checkHereWit certSigmaS10Tbl st_2469 2 [T] h802 = true := rfl
private def t803 : ShortTree := (PL 9 1)
private theorem t803_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [T,F] t803 = true := rfl
private def h805 : HereWit := (DF 6)
private theorem h805_ok : checkHereWit certSigmaS10Tbl st_2469 2 [T,T] h805 = true := rfl
private def h807 : HereWit := (DF 6)
private theorem h807_ok : checkHereWit certSigmaS10Tbl st_2469 2 [T,T,F] h807 = true := rfl
private def h809 : HereWit := (DF 2)
private theorem h809_ok : checkHereWit certSigmaS10Tbl st_2469 2 [T,T,F,F] h809 = true := rfl
private def t810 : ShortTree := PF
private theorem t810_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [T,T,F,F,F] t810 = true := rfl
private def t811 : ShortTree := (SN (some (HS (SW 3018 0 1 0 0 [7,0,2,1,8,3,4,6,5]))) (SN (some (DF 9)) (PL 9 1) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 6)))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (DF 9))) PF) PF)) PF) PF))
private theorem t811_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [T,T,F,F,T] t811 = true := rfl
private def t808 : ShortTree := SN (some h809) t810 t811
private theorem t808_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [T,T,F,F] t808 = true := checkShortTree_node_of h809_ok t810_ok t811_ok
private def t812 : ShortTree := PF
private theorem t812_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [T,T,F,T] t812 = true := rfl
private def t806 : ShortTree := SN (some h807) t808 t812
private theorem t806_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [T,T,F] t806 = true := checkShortTree_node_of h807_ok t808_ok t812_ok
private def t813 : ShortTree := PF
private theorem t813_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [T,T,T] t813 = true := rfl
private def t804 : ShortTree := SN (some h805) t806 t813
private theorem t804_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [T,T] t804 = true := checkShortTree_node_of h805_ok t806_ok t813_ok
private def t801 : ShortTree := SN (some h802) t803 t804
private theorem t801_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [T] t801 = true := checkShortTree_node_of h802_ok t803_ok t804_ok
private def t799 : ShortTree := SN none t800 t801
private theorem t799_ok : checkShortTree certSigmaS10Tbl st_2469 2 T [] t799 = true := checkShortTree_node_of rfl t800_ok t801_ok
private theorem st_2469_ok : ∃ st mv, certSigmaS10Tbl.get 2469 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2469) (mv := MF 2 T (LS (SW 3017 0 2 1 0 [0,1,2,7,9,8,3,4,6,5])) t799) rfl (checkSigmaMove_freeze_of rfl rfl t799_ok)

private def sl3 : List SigmaMove := [
  (MF 1 T (LS (SW 3019 1 0 0 0 [4,6,7,5,0,3,1,2])) (SN none (PL 7 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 7))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS10Tbl 2470 sl3 = true := rfl

private def st_2471 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t815 : ShortTree := (PL 9 1)
private theorem t815_ok : checkShortTree certSigmaS10Tbl st_2471 2 T [F] t815 = true := rfl
private def h817 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
private theorem h817_ok : checkHereWit certSigmaS10Tbl st_2471 2 [T] h817 = true := rfl
private def t818 : ShortTree := (PL 9 1)
private theorem t818_ok : checkShortTree certSigmaS10Tbl st_2471 2 T [T,F] t818 = true := rfl
private def t819 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (HS (SW 2514 1 0 0 0 [8,3,6,5,4,7,0,2,1]))) (PL 9 1) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (HS (SW 2515 1 0 0 0 [8,3,6,5,4,7,0,2,1])))) PF) PF)) PF) PF))) PF) PF)
private theorem t819_ok : checkShortTree certSigmaS10Tbl st_2471 2 T [T,T] t819 = true := rfl
private def t816 : ShortTree := SN (some h817) t818 t819
private theorem t816_ok : checkShortTree certSigmaS10Tbl st_2471 2 T [T] t816 = true := checkShortTree_node_of h817_ok t818_ok t819_ok
private def t814 : ShortTree := SN none t815 t816
private theorem t814_ok : checkShortTree certSigmaS10Tbl st_2471 2 T [] t814 = true := checkShortTree_node_of rfl t815_ok t816_ok
private theorem st_2471_ok : ∃ st mv, certSigmaS10Tbl.get 2471 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2471) (mv := MF 2 T (LS (SW 3020 0 2 1 0 [0,1,2,7,9,8,3,4,6,5])) t814) rfl (checkSigmaMove_freeze_of rfl rfl t814_ok)

private def st_2472 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t820 : ShortTree := (SN none (PL 7 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3022 0 0 0 0 [4,0,1,3,2])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t820_ok : checkShortTree certSigmaS10Tbl st_2472 1 T [] t820 = true := rfl
private theorem st_2472_ok : ∃ st mv, certSigmaS10Tbl.get 2472 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2472) (mv := MF 1 T (LS (SW 3021 1 0 0 0 [4,6,7,5,0,3,1,2])) t820) rfl (checkSigmaMove_freeze_of rfl rfl t820_ok)

private def sl4 : List SigmaMove := [
  (MF 1 F (LS (SW 3023 1 0 0 0 [4,6,7,5,0,3,1,2])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 6 1) (SN (some (HS (SW 3024 0 0 0 0 [4,0,3,1,2]))) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 7 1) (PR 4 0))) PF) PF)) PF))) (PR 4 0)) (PR 3 2))))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS10Tbl 2473 sl4 = true := rfl

private def st_2474 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,3,2] [[F],[T]] [T] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,1,3] [[F],[F]] [F] []),(SF [3,2,3] [[T],[F]] [F] [])] 7)
private def h823 : HereWit := (DF 4)
private theorem h823_ok : checkHereWit certSigmaS10Tbl st_2474 3 [F] h823 = true := rfl
private def t824 : ShortTree := (PR 4 2)
private theorem t824_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,F] t824 = true := rfl
private def h826 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h826_ok : checkHereWit certSigmaS10Tbl st_2474 3 [T,F] h826 = true := rfl
private def h828 : HereWit := (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h828_ok : checkHereWit certSigmaS10Tbl st_2474 3 [F,T,F] h828 = true := rfl
private def t829 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (HD (BS 0 [(DL 7),(DL 7),(DL 0),(DL 0),(DL 7),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 6)) (PR 6 2) (PR 4 2)) PF)))
private theorem t829_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,F,T,F] t829 = true := rfl
private def t830 : ShortTree := PF
private theorem t830_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,F,T,F] t830 = true := rfl
private def t827 : ShortTree := SN (some h828) t829 t830
private theorem t827_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,T,F] t827 = true := checkShortTree_node_of h828_ok t829_ok t830_ok
private def t831 : ShortTree := (PR 6 2)
private theorem t831_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,T,F] t831 = true := rfl
private def t825 : ShortTree := SN (some h826) t827 t831
private theorem t825_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,F] t825 = true := checkShortTree_node_of h826_ok t827_ok t831_ok
private def t822 : ShortTree := SN (some h823) t824 t825
private theorem t822_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F] t822 = true := checkShortTree_node_of h823_ok t824_ok t825_ok
private def h833 : HereWit := (HS (SW 3658 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))
private theorem h833_ok : checkHereWit certSigmaS10Tbl st_2474 3 [T] h833 = true := rfl
private def h835 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h835_ok : checkHereWit certSigmaS10Tbl st_2474 3 [F,T] h835 = true := rfl
private def h837 : HereWit := (DF 4)
private theorem h837_ok : checkHereWit certSigmaS10Tbl st_2474 3 [F,F,T] h837 = true := rfl
private def t838 : ShortTree := PF
private theorem t838_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,F,F,T] t838 = true := rfl
private def h840 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h840_ok : checkHereWit certSigmaS10Tbl st_2474 3 [T,F,F,T] h840 = true := rfl
private def h842 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h842_ok : checkHereWit certSigmaS10Tbl st_2474 3 [F,T,F,F,T] h842 = true := rfl
private def h844 : HereWit := (DF 4)
private theorem h844_ok : checkHereWit certSigmaS10Tbl st_2474 3 [F,F,T,F,F,T] h844 = true := rfl
private def t845 : ShortTree := PF
private theorem t845_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,F,F,T,F,F,T] t845 = true := rfl
private def h847 : HereWit := (DF 4)
private theorem h847_ok : checkHereWit certSigmaS10Tbl st_2474 3 [T,F,F,T,F,F,T] h847 = true := rfl
private def t848 : ShortTree := PF
private theorem t848_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,T,F,F,T,F,F,T] t848 = true := rfl
private def h850 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h850_ok : checkHereWit certSigmaS10Tbl st_2474 3 [T,T,F,F,T,F,F,T] h850 = true := rfl
private def t851 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) PF (SN (some (DF 6)) (PR 6 2) (SL (HS (SW 2475 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))))) PF)
private theorem t851_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,T,T,F,F,T,F,F,T] t851 = true := rfl
private def t852 : ShortTree := PF
private theorem t852_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,T,T,F,F,T,F,F,T] t852 = true := rfl
private def t849 : ShortTree := SN (some h850) t851 t852
private theorem t849_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,T,F,F,T,F,F,T] t849 = true := checkShortTree_node_of h850_ok t851_ok t852_ok
private def t846 : ShortTree := SN (some h847) t848 t849
private theorem t846_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,F,F,T,F,F,T] t846 = true := checkShortTree_node_of h847_ok t848_ok t849_ok
private def t843 : ShortTree := SN (some h844) t845 t846
private theorem t843_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,F,T,F,F,T] t843 = true := checkShortTree_node_of h844_ok t845_ok t846_ok
private def t853 : ShortTree := PF
private theorem t853_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,F,T,F,F,T] t853 = true := rfl
private def t841 : ShortTree := SN (some h842) t843 t853
private theorem t841_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,T,F,F,T] t841 = true := checkShortTree_node_of h842_ok t843_ok t853_ok
private def h855 : HereWit := (HS (SW 2476 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))
private theorem h855_ok : checkHereWit certSigmaS10Tbl st_2474 3 [T,T,F,F,T] h855 = true := rfl
private def h857 : HereWit := (DF 6)
private theorem h857_ok : checkHereWit certSigmaS10Tbl st_2474 3 [F,T,T,F,F,T] h857 = true := rfl
private def t858 : ShortTree := (PR 6 2)
private theorem t858_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,F,T,T,F,F,T] t858 = true := rfl
private def h860 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h860_ok : checkHereWit certSigmaS10Tbl st_2474 3 [T,F,T,T,F,F,T] h860 = true := rfl
private def h862 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h862_ok : checkHereWit certSigmaS10Tbl st_2474 3 [F,T,F,T,T,F,F,T] h862 = true := rfl
private def h864 : HereWit := (DF 4)
private theorem h864_ok : checkHereWit certSigmaS10Tbl st_2474 3 [F,F,T,F,T,T,F,F,T] h864 = true := rfl
private def t865 : ShortTree := PF
private theorem t865_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,F,F,T,F,T,T,F,F,T] t865 = true := rfl
private def h867 : HereWit := (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))
private theorem h867_ok : checkHereWit certSigmaS10Tbl st_2474 3 [T,F,F,T,F,T,T,F,F,T] h867 = true := rfl
private def t868 : ShortTree := (SN (some (HD (BS 0 [(DL 7),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 8),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 7),(DL 0),(DL 7),(DL 7),(DL 0),(DL 0),(DL 0)]))) (SL (DF 4)) PF)
private theorem t868_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,T,F,F,T,F,T,T,F,F,T] t868 = true := rfl
private def t869 : ShortTree := (PR 4 2)
private theorem t869_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,T,F,F,T,F,T,T,F,F,T] t869 = true := rfl
private def t866 : ShortTree := SN (some h867) t868 t869
private theorem t866_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,F,F,T,F,T,T,F,F,T] t866 = true := checkShortTree_node_of h867_ok t868_ok t869_ok
private def t863 : ShortTree := SN (some h864) t865 t866
private theorem t863_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,F,T,F,T,T,F,F,T] t863 = true := checkShortTree_node_of h864_ok t865_ok t866_ok
private def t870 : ShortTree := PF
private theorem t870_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,F,T,F,T,T,F,F,T] t870 = true := rfl
private def t861 : ShortTree := SN (some h862) t863 t870
private theorem t861_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,T,F,T,T,F,F,T] t861 = true := checkShortTree_node_of h862_ok t863_ok t870_ok
private def t871 : ShortTree := PF
private theorem t871_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,T,F,T,T,F,F,T] t871 = true := rfl
private def t859 : ShortTree := SN (some h860) t861 t871
private theorem t859_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,F,T,T,F,F,T] t859 = true := checkShortTree_node_of h860_ok t861_ok t871_ok
private def t856 : ShortTree := SN (some h857) t858 t859
private theorem t856_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,T,T,F,F,T] t856 = true := checkShortTree_node_of h857_ok t858_ok t859_ok
private def t872 : ShortTree := PF
private theorem t872_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,T,T,F,F,T] t872 = true := rfl
private def t854 : ShortTree := SN (some h855) t856 t872
private theorem t854_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,T,F,F,T] t854 = true := checkShortTree_node_of h855_ok t856_ok t872_ok
private def t839 : ShortTree := SN (some h840) t841 t854
private theorem t839_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,F,F,T] t839 = true := checkShortTree_node_of h840_ok t841_ok t854_ok
private def t836 : ShortTree := SN (some h837) t838 t839
private theorem t836_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,F,T] t836 = true := checkShortTree_node_of h837_ok t838_ok t839_ok
private def t873 : ShortTree := (PR 4 2)
private theorem t873_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,F,T] t873 = true := rfl
private def t834 : ShortTree := SN (some h835) t836 t873
private theorem t834_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [F,T] t834 = true := checkShortTree_node_of h835_ok t836_ok t873_ok
private def t874 : ShortTree := (PR 6 2)
private theorem t874_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T,T] t874 = true := rfl
private def t832 : ShortTree := SN (some h833) t834 t874
private theorem t832_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [T] t832 = true := checkShortTree_node_of h833_ok t834_ok t874_ok
private def t821 : ShortTree := SN none t822 t832
private theorem t821_ok : checkShortTree certSigmaS10Tbl st_2474 3 F [] t821 = true := checkShortTree_node_of rfl t822_ok t832_ok
private theorem st_2474_ok : ∃ st mv, certSigmaS10Tbl.get 2474 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2474) (mv := MF 3 F (LS (SW 3025 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) t821) rfl (checkSigmaMove_freeze_of rfl rfl t821_ok)

private def st_2475 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t875 : ShortTree := (SN none (PR 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 9 1) (SN (some (HS (SW 3027 1 0 0 0 [7,3,5,4,6,0,2,1]))) (SN (some (DF 5)) (PR 5 2) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SL (DF 5)) PF) (PR 6 0))) PF) PF)) PF))) (PR 6 0)) (PR 5 2)))
private theorem t875_ok : checkShortTree certSigmaS10Tbl st_2475 2 F [] t875 = true := rfl
private theorem st_2475_ok : ∃ st mv, certSigmaS10Tbl.get 2475 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2475) (mv := MF 2 F (LS (SW 3026 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) t875) rfl (checkSigmaMove_freeze_of rfl rfl t875_ok)

private def st_2476 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F]] [F] [])] 3)
private def t877 : ShortTree := (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 6)) (PR 6 0) (SN (some (DF 6)) (SN (some (DF 5)) (PR 5 2) (PR 6 0)) PF))) PF) (PR 5 2)))
private theorem t877_ok : checkShortTree certSigmaS10Tbl st_2476 2 F [F] t877 = true := rfl
private def t878 : ShortTree := (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 5)) PF (SN (some (DF 5)) PF (SN (some (DF 6)) (SN (some (DF 9)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PR 5 2) (SL (HS (SW 3027 0 1 0 0 [0,6,1,2,3,7,4,5]))))) PF) PF))) PF) (PR 9 1))) (PR 6 0)) (PR 5 2))
private theorem t878_ok : checkShortTree certSigmaS10Tbl st_2476 2 F [T] t878 = true := rfl
private def t876 : ShortTree := SN none t877 t878
private theorem t876_ok : checkShortTree certSigmaS10Tbl st_2476 2 F [] t876 = true := checkShortTree_node_of rfl t877_ok t878_ok
private theorem st_2476_ok : ∃ st mv, certSigmaS10Tbl.get 2476 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2476) (mv := MF 2 F (LS (SW 3028 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) t876) rfl (checkSigmaMove_freeze_of rfl rfl t876_ok)

private def st_2477 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t880 : ShortTree := (PL 9 1)
private theorem t880_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [F] t880 = true := rfl
private def h882 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
private theorem h882_ok : checkHereWit certSigmaS10Tbl st_2477 2 [T] h882 = true := rfl
private def t883 : ShortTree := (PL 9 1)
private theorem t883_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [T,F] t883 = true := rfl
private def h885 : HereWit := (DF 6)
private theorem h885_ok : checkHereWit certSigmaS10Tbl st_2477 2 [T,T] h885 = true := rfl
private def h887 : HereWit := (DF 6)
private theorem h887_ok : checkHereWit certSigmaS10Tbl st_2477 2 [T,T,F] h887 = true := rfl
private def h889 : HereWit := (DF 3)
private theorem h889_ok : checkHereWit certSigmaS10Tbl st_2477 2 [T,T,F,F] h889 = true := rfl
private def t890 : ShortTree := PF
private theorem t890_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [T,T,F,F,F] t890 = true := rfl
private def t891 : ShortTree := (SN (some (HS (SW 3006 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 9)) (PL 9 1) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 6)))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF)) PF) PF))
private theorem t891_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [T,T,F,F,T] t891 = true := rfl
private def t888 : ShortTree := SN (some h889) t890 t891
private theorem t888_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [T,T,F,F] t888 = true := checkShortTree_node_of h889_ok t890_ok t891_ok
private def t892 : ShortTree := PF
private theorem t892_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [T,T,F,T] t892 = true := rfl
private def t886 : ShortTree := SN (some h887) t888 t892
private theorem t886_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [T,T,F] t886 = true := checkShortTree_node_of h887_ok t888_ok t892_ok
private def t893 : ShortTree := PF
private theorem t893_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [T,T,T] t893 = true := rfl
private def t884 : ShortTree := SN (some h885) t886 t893
private theorem t884_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [T,T] t884 = true := checkShortTree_node_of h885_ok t886_ok t893_ok
private def t881 : ShortTree := SN (some h882) t883 t884
private theorem t881_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [T] t881 = true := checkShortTree_node_of h882_ok t883_ok t884_ok
private def t879 : ShortTree := SN none t880 t881
private theorem t879_ok : checkShortTree certSigmaS10Tbl st_2477 2 T [] t879 = true := checkShortTree_node_of rfl t880_ok t881_ok
private theorem st_2477_ok : ∃ st mv, certSigmaS10Tbl.get 2477 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2477) (mv := MF 2 T (LS (SW 3029 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t879) rfl (checkSigmaMove_freeze_of rfl rfl t879_ok)

private def sl5 : List SigmaMove := [
  (MF 1 T (LS (SW 3030 1 0 0 0 [4,6,7,5,0,1,3,2])) (SN none (PL 7 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 7))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS10Tbl 2478 sl5 = true := rfl

private def st_2479 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t895 : ShortTree := (PL 9 1)
private theorem t895_ok : checkShortTree certSigmaS10Tbl st_2479 2 T [F] t895 = true := rfl
private def h897 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0)]))
private theorem h897_ok : checkHereWit certSigmaS10Tbl st_2479 2 [T] h897 = true := rfl
private def t898 : ShortTree := (PL 9 1)
private theorem t898_ok : checkShortTree certSigmaS10Tbl st_2479 2 T [T,F] t898 = true := rfl
private def t899 : ShortTree := (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (HS (SW 2467 1 0 0 0 [8,4,6,5,7,0,2,3,1]))) (PL 9 1) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (HS (SW 2468 1 0 0 0 [8,4,6,5,7,0,2,3,1])))) PF) PF)) PF) PF))) PF) PF)
private theorem t899_ok : checkShortTree certSigmaS10Tbl st_2479 2 T [T,T] t899 = true := rfl
private def t896 : ShortTree := SN (some h897) t898 t899
private theorem t896_ok : checkShortTree certSigmaS10Tbl st_2479 2 T [T] t896 = true := checkShortTree_node_of h897_ok t898_ok t899_ok
private def t894 : ShortTree := SN none t895 t896
private theorem t894_ok : checkShortTree certSigmaS10Tbl st_2479 2 T [] t894 = true := checkShortTree_node_of rfl t895_ok t896_ok
private theorem st_2479_ok : ∃ st mv, certSigmaS10Tbl.get 2479 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2479) (mv := MF 2 T (LS (SW 3031 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t894) rfl (checkSigmaMove_freeze_of rfl rfl t894_ok)

private def st_2480 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 1)
private def t900 : ShortTree := (SN none (PL 7 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (HS (SW 3016 0 0 0 0 [0,4,1,3,2])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t900_ok : checkShortTree certSigmaS10Tbl st_2480 1 T [] t900 = true := rfl
private theorem st_2480_ok : ∃ st mv, certSigmaS10Tbl.get 2480 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2480) (mv := MF 1 T (LS (SW 3032 1 0 0 0 [4,6,7,5,0,1,3,2])) t900) rfl (checkSigmaMove_freeze_of rfl rfl t900_ok)

private def sl6 : List SigmaMove := [
  (MF 1 F (LS (SW 3033 1 0 0 0 [4,6,7,5,0,1,3,2])) (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 6 1) (SN (some (HS (SW 3014 0 0 0 0 [4,0,1,3,2]))) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 3)) PF (SN (some (DF 4)) (PR 7 1) (PR 4 0))) PF) PF)) PF))) (PR 4 0)) (PR 3 2))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS10Tbl 2481 sl6 = true := rfl

private def st_2482 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[F],[T]] [T] []),(SF [3,0,3] [[T],[F]] [F] []),(SF [3,2,3] [[T],[F]] [F] [])] 7)
private def h903 : HereWit := (DF 5)
private theorem h903_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F] h903 = true := rfl
private def t904 : ShortTree := (PR 5 2)
private theorem t904_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F] t904 = true := rfl
private def h906 : HereWit := (HD (BS 0 [(DL 8),(DL 8),(DL 0),(DL 0),(DL 8),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h906_ok : checkHereWit certSigmaS10Tbl st_2482 3 [T,F] h906 = true := rfl
private def h908 : HereWit := (HD (BS 0 [(DL 8),(DL 8),(DL 0),(DL 0),(DL 8),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h908_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,T,F] h908 = true := rfl
private def h910 : HereWit := (DF 2)
private theorem h910_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,F,T,F] h910 = true := rfl
private def t911 : ShortTree := PF
private theorem t911_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,F,T,F] t911 = true := rfl
private def h913 : HereWit := (DF 5)
private theorem h913_ok : checkHereWit certSigmaS10Tbl st_2482 3 [T,F,F,T,F] h913 = true := rfl
private def t914 : ShortTree := (PR 5 2)
private theorem t914_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,T,F,F,T,F] t914 = true := rfl
private def h916 : HereWit := (HD (BS 0 [(DL 8),(DL 8),(DL 0),(DL 0),(DL 8),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h916_ok : checkHereWit certSigmaS10Tbl st_2482 3 [T,T,F,F,T,F] h916 = true := rfl
private def t917 : ShortTree := (SN (some (DF 2)) (PR 2 2) (PR 5 2))
private theorem t917_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,T,T,F,F,T,F] t917 = true := rfl
private def t918 : ShortTree := PF
private theorem t918_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,T,T,F,F,T,F] t918 = true := rfl
private def t915 : ShortTree := SN (some h916) t917 t918
private theorem t915_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,T,F,F,T,F] t915 = true := checkShortTree_node_of h916_ok t917_ok t918_ok
private def t912 : ShortTree := SN (some h913) t914 t915
private theorem t912_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,F,T,F] t912 = true := checkShortTree_node_of h913_ok t914_ok t915_ok
private def t909 : ShortTree := SN (some h910) t911 t912
private theorem t909_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,T,F] t909 = true := checkShortTree_node_of h910_ok t911_ok t912_ok
private def t919 : ShortTree := PF
private theorem t919_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,T,F] t919 = true := rfl
private def t907 : ShortTree := SN (some h908) t909 t919
private theorem t907_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,T,F] t907 = true := checkShortTree_node_of h908_ok t909_ok t919_ok
private def t920 : ShortTree := (PR 2 2)
private theorem t920_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,T,F] t920 = true := rfl
private def t905 : ShortTree := SN (some h906) t907 t920
private theorem t905_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F] t905 = true := checkShortTree_node_of h906_ok t907_ok t920_ok
private def t902 : ShortTree := SN (some h903) t904 t905
private theorem t902_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F] t902 = true := checkShortTree_node_of h903_ok t904_ok t905_ok
private def h922 : HereWit := (HS (SW 3628 0 1 2 0 [8,2,0,1,3,5,4,9,6,7]))
private theorem h922_ok : checkHereWit certSigmaS10Tbl st_2482 3 [T] h922 = true := rfl
private def h924 : HereWit := (HD (BS 0 [(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 8),(DL 0),(DL 8),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h924_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,T] h924 = true := rfl
private def h926 : HereWit := (DF 2)
private theorem h926_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,F,T] h926 = true := rfl
private def t927 : ShortTree := PF
private theorem t927_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,F,T] t927 = true := rfl
private def h929 : HereWit := (HD (BS 0 [(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 8),(DL 0),(DL 8),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h929_ok : checkHereWit certSigmaS10Tbl st_2482 3 [T,F,F,T] h929 = true := rfl
private def h931 : HereWit := (HD (BS 0 [(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 8),(DL 0),(DL 8),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h931_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,T,F,F,T] h931 = true := rfl
private def h933 : HereWit := (DF 2)
private theorem h933_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,F,T,F,F,T] h933 = true := rfl
private def t934 : ShortTree := PF
private theorem t934_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,F,T,F,F,T] t934 = true := rfl
private def h936 : HereWit := (DF 2)
private theorem h936_ok : checkHereWit certSigmaS10Tbl st_2482 3 [T,F,F,T,F,F,T] h936 = true := rfl
private def t937 : ShortTree := PF
private theorem t937_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,T,F,F,T,F,F,T] t937 = true := rfl
private def h939 : HereWit := (HD (BS 0 [(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 8),(DL 0),(DL 8),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h939_ok : checkHereWit certSigmaS10Tbl st_2482 3 [T,T,F,F,T,F,F,T] h939 = true := rfl
private def h941 : HereWit := (HD (BS 0 [(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 8),(DL 0),(DL 8),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h941_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,T,T,F,F,T,F,F,T] h941 = true := rfl
private def t942 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HS (SW 3035 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])))))
private theorem t942_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,T,T,F,F,T,F,F,T] t942 = true := rfl
private def t943 : ShortTree := PF
private theorem t943_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,T,T,F,F,T,F,F,T] t943 = true := rfl
private def t940 : ShortTree := SN (some h941) t942 t943
private theorem t940_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,T,T,F,F,T,F,F,T] t940 = true := checkShortTree_node_of h941_ok t942_ok t943_ok
private def t944 : ShortTree := PF
private theorem t944_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,T,T,F,F,T,F,F,T] t944 = true := rfl
private def t938 : ShortTree := SN (some h939) t940 t944
private theorem t938_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,T,F,F,T,F,F,T] t938 = true := checkShortTree_node_of h939_ok t940_ok t944_ok
private def t935 : ShortTree := SN (some h936) t937 t938
private theorem t935_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,F,T,F,F,T] t935 = true := checkShortTree_node_of h936_ok t937_ok t938_ok
private def t932 : ShortTree := SN (some h933) t934 t935
private theorem t932_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,T,F,F,T] t932 = true := checkShortTree_node_of h933_ok t934_ok t935_ok
private def t945 : ShortTree := PF
private theorem t945_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,T,F,F,T] t945 = true := rfl
private def t930 : ShortTree := SN (some h931) t932 t945
private theorem t930_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,T,F,F,T] t930 = true := checkShortTree_node_of h931_ok t932_ok t945_ok
private def h947 : HereWit := (HS (SW 3036 0 1 2 0 [8,2,0,1,3,5,4,9,6,7]))
private theorem h947_ok : checkHereWit certSigmaS10Tbl st_2482 3 [T,T,F,F,T] h947 = true := rfl
private def h949 : HereWit := (DF 2)
private theorem h949_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,T,T,F,F,T] h949 = true := rfl
private def t950 : ShortTree := (PR 2 2)
private theorem t950_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,T,T,F,F,T] t950 = true := rfl
private def h952 : HereWit := (HD (BS 0 [(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 8),(DL 0),(DL 8),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h952_ok : checkHereWit certSigmaS10Tbl st_2482 3 [T,F,T,T,F,F,T] h952 = true := rfl
private def h954 : HereWit := (HD (BS 0 [(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 8),(DL 0),(DL 8),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h954_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,T,F,T,T,F,F,T] h954 = true := rfl
private def h956 : HereWit := (DF 2)
private theorem h956_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,F,T,F,T,T,F,F,T] h956 = true := rfl
private def t957 : ShortTree := PF
private theorem t957_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,F,T,F,T,T,F,F,T] t957 = true := rfl
private def h959 : HereWit := (HD (BS 0 [(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 8),(DL 0),(DL 8),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h959_ok : checkHereWit certSigmaS10Tbl st_2482 3 [T,F,F,T,F,T,T,F,F,T] h959 = true := rfl
private def h961 : HereWit := (HD (BS 0 [(DL 8),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 8),(DL 0),(DL 8),(DL 8),(DL 0),(DL 0),(DL 0)]))
private theorem h961_ok : checkHereWit certSigmaS10Tbl st_2482 3 [F,T,F,F,T,F,T,T,F,F,T] h961 = true := rfl
private def t962 : ShortTree := (SL (DF 2))
private theorem t962_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,T,F,F,T,F,T,T,F,F,T] t962 = true := rfl
private def t963 : ShortTree := PF
private theorem t963_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,T,F,F,T,F,T,T,F,F,T] t963 = true := rfl
private def t960 : ShortTree := SN (some h961) t962 t963
private theorem t960_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,T,F,F,T,F,T,T,F,F,T] t960 = true := checkShortTree_node_of h961_ok t962_ok t963_ok
private def t964 : ShortTree := (PR 5 2)
private theorem t964_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,T,F,F,T,F,T,T,F,F,T] t964 = true := rfl
private def t958 : ShortTree := SN (some h959) t960 t964
private theorem t958_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,F,T,F,T,T,F,F,T] t958 = true := checkShortTree_node_of h959_ok t960_ok t964_ok
private def t955 : ShortTree := SN (some h956) t957 t958
private theorem t955_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,T,F,T,T,F,F,T] t955 = true := checkShortTree_node_of h956_ok t957_ok t958_ok
private def t965 : ShortTree := PF
private theorem t965_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,T,F,T,T,F,F,T] t965 = true := rfl
private def t953 : ShortTree := SN (some h954) t955 t965
private theorem t953_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,T,F,T,T,F,F,T] t953 = true := checkShortTree_node_of h954_ok t955_ok t965_ok
private def t966 : ShortTree := PF
private theorem t966_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,T,F,T,T,F,F,T] t966 = true := rfl
private def t951 : ShortTree := SN (some h952) t953 t966
private theorem t951_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,T,T,F,F,T] t951 = true := checkShortTree_node_of h952_ok t953_ok t966_ok
private def t948 : ShortTree := SN (some h949) t950 t951
private theorem t948_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,T,T,F,F,T] t948 = true := checkShortTree_node_of h949_ok t950_ok t951_ok
private def t967 : ShortTree := PF
private theorem t967_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,T,T,F,F,T] t967 = true := rfl
private def t946 : ShortTree := SN (some h947) t948 t967
private theorem t946_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,T,F,F,T] t946 = true := checkShortTree_node_of h947_ok t948_ok t967_ok
private def t928 : ShortTree := SN (some h929) t930 t946
private theorem t928_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,F,T] t928 = true := checkShortTree_node_of h929_ok t930_ok t946_ok
private def t925 : ShortTree := SN (some h926) t927 t928
private theorem t925_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,F,T] t925 = true := checkShortTree_node_of h926_ok t927_ok t928_ok
private def t968 : ShortTree := (PR 5 2)
private theorem t968_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,F,T] t968 = true := rfl
private def t923 : ShortTree := SN (some h924) t925 t968
private theorem t923_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [F,T] t923 = true := checkShortTree_node_of h924_ok t925_ok t968_ok
private def t969 : ShortTree := (PR 2 2)
private theorem t969_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T,T] t969 = true := rfl
private def t921 : ShortTree := SN (some h922) t923 t969
private theorem t921_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [T] t921 = true := checkShortTree_node_of h922_ok t923_ok t969_ok
private def t901 : ShortTree := SN none t902 t921
private theorem t901_ok : checkShortTree certSigmaS10Tbl st_2482 3 F [] t901 = true := checkShortTree_node_of rfl t902_ok t921_ok
private theorem st_2482_ok : ∃ st mv, certSigmaS10Tbl.get 2482 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2482) (mv := MF 3 F (LS (SW 3034 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) t901) rfl (checkSigmaMove_freeze_of rfl rfl t901_ok)

private def st_2483 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def t971 : ShortTree := (PL 7 0)
private theorem t971_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [F] t971 = true := rfl
private def h973 : HereWit := (DF 7)
private theorem h973_ok : checkHereWit certSigmaS10Tbl st_2483 2 [T] h973 = true := rfl
private def t974 : ShortTree := (PL 7 0)
private theorem t974_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [T,F] t974 = true := rfl
private def h976 : HereWit := (DF 3)
private theorem h976_ok : checkHereWit certSigmaS10Tbl st_2483 2 [T,T] h976 = true := rfl
private def h978 : HereWit := (DF 3)
private theorem h978_ok : checkHereWit certSigmaS10Tbl st_2483 2 [T,T,F] h978 = true := rfl
private def h980 : HereWit := (DF 7)
private theorem h980_ok : checkHereWit certSigmaS10Tbl st_2483 2 [T,T,F,F] h980 = true := rfl
private def t981 : ShortTree := PF
private theorem t981_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [T,T,F,F,F] t981 = true := rfl
private def t982 : ShortTree := (SN (some (HS (SW 3038 0 1 0 0 [7,0,3,1,2,8,4,6,5]))) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SL (DF 3)))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) PF)) PF) PF))
private theorem t982_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [T,T,F,F,T] t982 = true := rfl
private def t979 : ShortTree := SN (some h980) t981 t982
private theorem t979_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [T,T,F,F] t979 = true := checkShortTree_node_of h980_ok t981_ok t982_ok
private def t983 : ShortTree := PF
private theorem t983_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [T,T,F,T] t983 = true := rfl
private def t977 : ShortTree := SN (some h978) t979 t983
private theorem t977_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [T,T,F] t977 = true := checkShortTree_node_of h978_ok t979_ok t983_ok
private def t984 : ShortTree := PF
private theorem t984_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [T,T,T] t984 = true := rfl
private def t975 : ShortTree := SN (some h976) t977 t984
private theorem t975_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [T,T] t975 = true := checkShortTree_node_of h976_ok t977_ok t984_ok
private def t972 : ShortTree := SN (some h973) t974 t975
private theorem t972_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [T] t972 = true := checkShortTree_node_of h973_ok t974_ok t975_ok
private def t970 : ShortTree := SN none t971 t972
private theorem t970_ok : checkShortTree certSigmaS10Tbl st_2483 2 T [] t970 = true := checkShortTree_node_of rfl t971_ok t972_ok
private theorem st_2483_ok : ∃ st mv, certSigmaS10Tbl.get 2483 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2483) (mv := MF 2 T (LS (SW 3037 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t970) rfl (checkSigmaMove_freeze_of rfl rfl t970_ok)

private def st_2484 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [F] []),(SF [2,1,2] [[T],[F]] [F] [])] 3)
private def t986 : ShortTree := (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 0) (SN (some (DF 7)) (SN (some (DF 3)) (PR 3 2) (PR 7 0)) PF))) PF) (PR 3 2)))
private theorem t986_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [F] t986 = true := rfl
private def h988 : HereWit := (DF 7)
private theorem h988_ok : checkHereWit certSigmaS10Tbl st_2484 2 [T] h988 = true := rfl
private def h990 : HereWit := (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h990_ok : checkHereWit certSigmaS10Tbl st_2484 2 [F,T] h990 = true := rfl
private def h992 : HereWit := (DF 3)
private theorem h992_ok : checkHereWit certSigmaS10Tbl st_2484 2 [F,F,T] h992 = true := rfl
private def t993 : ShortTree := PF
private theorem t993_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [F,F,F,T] t993 = true := rfl
private def h995 : HereWit := (DF 7)
private theorem h995_ok : checkHereWit certSigmaS10Tbl st_2484 2 [T,F,F,T] h995 = true := rfl
private def t996 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SL (HS (SW 3038 0 1 0 0 [0,7,1,3,2,4,8,5,6]))))) PF) PF))) PF)
private theorem t996_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [F,T,F,F,T] t996 = true := rfl
private def t997 : ShortTree := (SN (some (DF 7)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 7)) (SN (some (HD (BP 0 [(DR 0),(DR 7),(DR 0),(DR 7),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SL (DF 3)) PF) (PR 7 0))) PF) PF)) PF)
private theorem t997_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [T,T,F,F,T] t997 = true := rfl
private def t994 : ShortTree := SN (some h995) t996 t997
private theorem t994_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [T,F,F,T] t994 = true := checkShortTree_node_of h995_ok t996_ok t997_ok
private def t991 : ShortTree := SN (some h992) t993 t994
private theorem t991_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [F,F,T] t991 = true := checkShortTree_node_of h992_ok t993_ok t994_ok
private def t998 : ShortTree := (PR 7 0)
private theorem t998_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [T,F,T] t998 = true := rfl
private def t989 : ShortTree := SN (some h990) t991 t998
private theorem t989_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [F,T] t989 = true := checkShortTree_node_of h990_ok t991_ok t998_ok
private def t999 : ShortTree := (PR 3 2)
private theorem t999_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [T,T] t999 = true := rfl
private def t987 : ShortTree := SN (some h988) t989 t999
private theorem t987_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [T] t987 = true := checkShortTree_node_of h988_ok t989_ok t999_ok
private def t985 : ShortTree := SN none t986 t987
private theorem t985_ok : checkShortTree certSigmaS10Tbl st_2484 2 F [] t985 = true := checkShortTree_node_of rfl t986_ok t987_ok
private theorem st_2484_ok : ∃ st mv, certSigmaS10Tbl.get 2484 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2484) (mv := MF 2 F (LS (SW 3039 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) t985) rfl (checkSigmaMove_freeze_of rfl rfl t985_ok)

private def st_2485 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [F] [])] 3)
private def t1001 : ShortTree := (PL 7 0)
private theorem t1001_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [F] t1001 = true := rfl
private def h1003 : HereWit := (DF 7)
private theorem h1003_ok : checkHereWit certSigmaS10Tbl st_2485 2 [T] h1003 = true := rfl
private def t1004 : ShortTree := (PL 7 0)
private theorem t1004_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [T,F] t1004 = true := rfl
private def h1006 : HereWit := (DF 6)
private theorem h1006_ok : checkHereWit certSigmaS10Tbl st_2485 2 [T,T] h1006 = true := rfl
private def h1008 : HereWit := (DF 6)
private theorem h1008_ok : checkHereWit certSigmaS10Tbl st_2485 2 [T,T,F] h1008 = true := rfl
private def h1010 : HereWit := (DF 3)
private theorem h1010_ok : checkHereWit certSigmaS10Tbl st_2485 2 [T,T,F,F] h1010 = true := rfl
private def t1011 : ShortTree := PF
private theorem t1011_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [T,T,F,F,F] t1011 = true := rfl
private def t1012 : ShortTree := (SN (some (HS (SW 3041 1 0 0 0 [7,6,5,4,0,2,3,1]))) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 6)))) PF) PF))) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (DF 9))) PF) PF)) PF) PF))
private theorem t1012_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [T,T,F,F,T] t1012 = true := rfl
private def t1009 : ShortTree := SN (some h1010) t1011 t1012
private theorem t1009_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [T,T,F,F] t1009 = true := checkShortTree_node_of h1010_ok t1011_ok t1012_ok
private def t1013 : ShortTree := PF
private theorem t1013_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [T,T,F,T] t1013 = true := rfl
private def t1007 : ShortTree := SN (some h1008) t1009 t1013
private theorem t1007_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [T,T,F] t1007 = true := checkShortTree_node_of h1008_ok t1009_ok t1013_ok
private def t1014 : ShortTree := PF
private theorem t1014_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [T,T,T] t1014 = true := rfl
private def t1005 : ShortTree := SN (some h1006) t1007 t1014
private theorem t1005_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [T,T] t1005 = true := checkShortTree_node_of h1006_ok t1007_ok t1014_ok
private def t1002 : ShortTree := SN (some h1003) t1004 t1005
private theorem t1002_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [T] t1002 = true := checkShortTree_node_of h1003_ok t1004_ok t1005_ok
private def t1000 : ShortTree := SN none t1001 t1002
private theorem t1000_ok : checkShortTree certSigmaS10Tbl st_2485 2 T [] t1000 = true := checkShortTree_node_of rfl t1001_ok t1002_ok
private theorem st_2485_ok : ∃ st mv, certSigmaS10Tbl.get 2485 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2485) (mv := MF 2 T (LS (SW 3040 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t1000) rfl (checkSigmaMove_freeze_of rfl rfl t1000_ok)

private def sl7 : List SigmaMove := [
  (MF 1 T (LS (SW 3042 1 0 0 0 [4,5,7,6,0,3,1,2])) (SN none (PL 5 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 4)) PF (SL (DF 7))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS10Tbl 2486 sl7 = true := rfl

private def st_2487 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [2,1,2] [[T],[F]] [F] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 3)
private def t1015 : ShortTree := (SN none (PL 7 0) (SN (some (DF 7)) (PL 7 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (HS (SW 3044 1 0 0 0 [7,6,5,4,0,2,3,1]))) (PL 7 0) (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SN (some (DF 6)) (SN (some (DF 6)) (SN (some (DF 3)) PF (SL (HS (SW 3045 1 0 0 0 [7,6,5,4,0,2,3,1])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t1015_ok : checkShortTree certSigmaS10Tbl st_2487 2 T [] t1015 = true := rfl
private theorem st_2487_ok : ∃ st mv, certSigmaS10Tbl.get 2487 = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2487) (mv := MF 2 T (LS (SW 3043 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) t1015) rfl (checkSigmaMove_freeze_of rfl rfl t1015_ok)

theorem sigmaS10P26_ok :
    ∀ i, 2429 ≤ i → i < 2488 →
      ∃ st mv, certSigmaS10Tbl.get i = some st ∧ checkSigmaMove certSigmaS10Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 2458
  · 
    by_cases h1 : i < 2443
    · 
      by_cases h2 : i < 2436
      · 
        by_cases h3 : i < 2432
        · 
          by_cases h4 : i < 2430
          · exact (by omega : 2429 = i) ▸ st_2429_ok
          · 
            by_cases h5 : i < 2431
            · exact (by omega : 2430 = i) ▸ st_2430_ok
            · exact (by omega : 2431 = i) ▸ st_2431_ok
        · 
          by_cases h6 : i < 2434
          · 
            by_cases h7 : i < 2433
            · exact (by omega : 2432 = i) ▸ st_2432_ok
            · exact (by omega : 2433 = i) ▸ st_2433_ok
          · 
            by_cases h8 : i < 2435
            · exact (by omega : 2434 = i) ▸ st_2434_ok
            · exact (by omega : 2435 = i) ▸ st_2435_ok
      · 
        by_cases h9 : i < 2439
        · 
          by_cases h10 : i < 2437
          · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 2437; omega)
          · 
            by_cases h11 : i < 2438
            · exact (by omega : 2437 = i) ▸ st_2437_ok
            · exact (by omega : 2438 = i) ▸ st_2438_ok
        · 
          by_cases h12 : i < 2441
          · 
            by_cases h13 : i < 2440
            · exact (by omega : 2439 = i) ▸ st_2439_ok
            · exact (by omega : 2440 = i) ▸ st_2440_ok
          · 
            by_cases h14 : i < 2442
            · exact (by omega : 2441 = i) ▸ st_2441_ok
            · exact (by omega : 2442 = i) ▸ st_2442_ok
    · 
      by_cases h15 : i < 2450
      · 
        by_cases h16 : i < 2446
        · 
          by_cases h17 : i < 2444
          · exact (by omega : 2443 = i) ▸ st_2443_ok
          · 
            by_cases h18 : i < 2445
            · exact (by omega : 2444 = i) ▸ st_2444_ok
            · exact (by omega : 2445 = i) ▸ st_2445_ok
        · 
          by_cases h19 : i < 2448
          · 
            by_cases h20 : i < 2447
            · exact (by omega : 2446 = i) ▸ st_2446_ok
            · exact (by omega : 2447 = i) ▸ st_2447_ok
          · 
            by_cases h21 : i < 2449
            · exact (by omega : 2448 = i) ▸ st_2448_ok
            · exact (by omega : 2449 = i) ▸ st_2449_ok
      · 
        by_cases h22 : i < 2454
        · 
          by_cases h23 : i < 2452
          · 
            by_cases h24 : i < 2451
            · exact (by omega : 2450 = i) ▸ st_2450_ok
            · exact (by omega : 2451 = i) ▸ st_2451_ok
          · 
            by_cases h25 : i < 2453
            · exact (by omega : 2452 = i) ▸ st_2452_ok
            · exact (by omega : 2453 = i) ▸ st_2453_ok
        · 
          by_cases h26 : i < 2456
          · 
            by_cases h27 : i < 2455
            · exact (by omega : 2454 = i) ▸ st_2454_ok
            · exact (by omega : 2455 = i) ▸ st_2455_ok
          · 
            by_cases h28 : i < 2457
            · exact (by omega : 2456 = i) ▸ st_2456_ok
            · exact (by omega : 2457 = i) ▸ st_2457_ok
  · 
    by_cases h29 : i < 2473
    · 
      by_cases h30 : i < 2465
      · 
        by_cases h31 : i < 2461
        · 
          by_cases h32 : i < 2459
          · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 2459; omega)
          · 
            by_cases h33 : i < 2460
            · exact (by omega : 2459 = i) ▸ st_2459_ok
            · exact (by omega : 2460 = i) ▸ st_2460_ok
        · 
          by_cases h34 : i < 2463
          · 
            by_cases h35 : i < 2462
            · exact (by omega : 2461 = i) ▸ st_2461_ok
            · exact (by omega : 2462 = i) ▸ st_2462_ok
          · 
            by_cases h36 : i < 2464
            · exact (by omega : 2463 = i) ▸ st_2463_ok
            · exact (by omega : 2464 = i) ▸ st_2464_ok
      · 
        by_cases h37 : i < 2469
        · 
          by_cases h38 : i < 2467
          · 
            by_cases h39 : i < 2466
            · exact (by omega : 2465 = i) ▸ st_2465_ok
            · exact (by omega : 2466 = i) ▸ st_2466_ok
          · 
            by_cases h40 : i < 2468
            · exact (by omega : 2467 = i) ▸ st_2467_ok
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 2469; omega)
        · 
          by_cases h41 : i < 2471
          · 
            by_cases h42 : i < 2470
            · exact (by omega : 2469 = i) ▸ st_2469_ok
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 2471; omega)
          · 
            by_cases h43 : i < 2472
            · exact (by omega : 2471 = i) ▸ st_2471_ok
            · exact (by omega : 2472 = i) ▸ st_2472_ok
    · 
      by_cases h44 : i < 2480
      · 
        by_cases h45 : i < 2476
        · 
          by_cases h46 : i < 2474
          · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 2474; omega)
          · 
            by_cases h47 : i < 2475
            · exact (by omega : 2474 = i) ▸ st_2474_ok
            · exact (by omega : 2475 = i) ▸ st_2475_ok
        · 
          by_cases h48 : i < 2478
          · 
            by_cases h49 : i < 2477
            · exact (by omega : 2476 = i) ▸ st_2476_ok
            · exact (by omega : 2477 = i) ▸ st_2477_ok
          · 
            by_cases h50 : i < 2479
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 2479; omega)
            · exact (by omega : 2479 = i) ▸ st_2479_ok
      · 
        by_cases h51 : i < 2484
        · 
          by_cases h52 : i < 2482
          · 
            by_cases h53 : i < 2481
            · exact (by omega : 2480 = i) ▸ st_2480_ok
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 2482; omega)
          · 
            by_cases h54 : i < 2483
            · exact (by omega : 2482 = i) ▸ st_2482_ok
            · exact (by omega : 2483 = i) ▸ st_2483_ok
        · 
          by_cases h55 : i < 2486
          · 
            by_cases h56 : i < 2485
            · exact (by omega : 2484 = i) ▸ st_2484_ok
            · exact (by omega : 2485 = i) ▸ st_2485_ok
          · 
            by_cases h57 : i < 2487
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 2487; omega)
            · exact (by omega : 2487 = i) ▸ st_2487_ok

end SigmaS10P26

end XYXAvoid
